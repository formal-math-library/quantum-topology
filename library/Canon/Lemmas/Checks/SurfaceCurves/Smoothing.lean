/-
Every multicurve of an oriented surface is isotopic to a smooth one.
-/
import Canon.Lemmas.Checks.SurfaceCurves.BoundaryDiscs
import Canon.Lemmas.Checks.SurfaceCurves.EmbeddedCircle
import Canon.Lemmas.Checks.SurfaceCurves.SmoothIsotopic
import Canon.Lemmas.Manifold.InwardPush
import Canon.Lemmas.MarkedSurface.Moves.EdgeArms
import Canon.Lemmas.Surface.CurveSmoothing
import Canon.Lemmas.Surface.IntersectionOpens
import Canon.Lemmas.Surface.SmoothMulticurveEssential

/-!
# Smoothing multicurves

Two definitions describe the isotopy classes of links without trivial components in a surface, on
page 9 of Przytycki (Fundamentals of Kauffman bracket skein modules).  `Surface.MulticurveClass`
takes embedded circles, which may run along the boundary, up to isotopy through embeddings;
`Surface.SmoothMulticurveClass` takes smooth curves in the interior up to smooth isotopy of the
surface.  This file proves that the classes are the same on every oriented surface, compact or
not, with or without boundary.

The curves are first pushed into the interior.  Each of them then lies in an open annulus which is
disjoint from the other annuli and diffeomorphic to `Circle × ℝ`, and there it is isotopic to the
core, as is every essential curve of the punctured plane.

## Main statements

* `Checks.isotopicB_range`, `Checks.isotopicB_iUnion_range`: continuous families of injective maps
  are isotopies.
* `Checks.isContractibleCurve_of_isotopicB`: curves isotopic to contractible ones are contractible.
* `Checks.exists_isotopic_core`: an embedded circle is isotopic to the core of a smooth annulus.
* `Checks.isotopicWithCompactSupport_iUnion`: isotopies in disjoint open subsets make one isotopy.
* `Checks.exists_isSmoothSimpleClosedCurve_isotopic`: disjoint simple closed curves in the interior
  are isotopic to smooth ones, one by one and all together.
* `Checks.exists_isSmoothMulticurve_isotopicB`: every multicurve is isotopic to a smooth one.
* `Checks.exists_equiv_multicurveClass`: the two sets of isotopy classes correspond.
-/

open scoped Manifold ContDiff
open Set Function Topology TopologicalSpace Surface

noncomputable section

namespace Checks

/-- A continuous family of injective maps of a compact space moves the first image isotopically
onto the last one. -/
theorem isotopicB_range {K X : Type*} [TopologicalSpace K] [CompactSpace K] [TopologicalSpace X]
    [T2Space X] {H : unitInterval × K → X} (hH : Continuous H)
    (hi : ∀ t, Injective fun k => H (t, k)) :
    IsotopicB (range fun k => H (0, k)) (range fun k => H (1, k)) := by
  have he : ∀ t, IsEmbedding fun k => H (t, k) := fun t =>
    ((hH.comp (by fun_prop : Continuous fun k => (t, k))).isClosedEmbedding (hi t)).isEmbedding
  let e : K ≃ₜ range fun k => H (0, k) := (he 0).toHomeomorph
  refine ⟨fun p => H (p.1, e.symm p.2), by fun_prop, fun t => (he t).comp e.symm.isEmbedding,
    fun x => congrArg Subtype.val (e.apply_symm_apply x), ?_⟩
  exact e.symm.surjective.range_comp fun k => H (1, k)

/-- Finitely many continuous families of circles, embedded and disjoint at every time, move the
first union isotopically onto the last one. -/
theorem isotopicB_iUnion_range {X : Type*} [TopologicalSpace X] [T2Space X] {n : ℕ}
    {H : Fin n → unitInterval × Circle → X} (hH : ∀ i, Continuous (H i))
    (hi : ∀ i t, Injective fun z => H i (t, z))
    (hd : ∀ t i i' z z', H i (t, z) = H i' (t, z') → i = i') :
    IsotopicB (⋃ i, range fun z => H i (0, z)) (⋃ i, range fun z => H i (1, z)) := by
  have h := isotopicB_range (K := Fin n × Circle) (H := fun q => H q.2.1 (q.1, q.2.2))
    ((continuous_prod_of_discrete_left (f := fun q : Fin n × unitInterval × Circle =>
      H q.1 q.2).2 hH).comp (by fun_prop :
        Continuous fun q : unitInterval × Fin n × Circle => (q.2.1, q.1, q.2.2)))
    fun t k k' h => by
      have h1 := hd t _ _ _ _ h
      obtain ⟨i, z⟩ := k
      obtain ⟨i', z'⟩ := k'
      obtain rfl : i = i' := h1
      exact Prod.ext rfl (hi i t h)
  have hr : ∀ t, (range fun k : Fin n × Circle => H k.1 (t, k.2)) =
      ⋃ i, range fun z => H i (t, z) := fun t => by
    ext x
    simp
  rwa [hr, hr] at h

/-- A curve isotopic to a contractible one is contractible. -/
theorem isContractibleCurve_of_isotopicB {X : Type*} [TopologicalSpace X] {C D : Set X}
    (hC : IsContractibleCurve C) (h : IsotopicB C D) : IsContractibleCurve D := by
  obtain ⟨γ, hγ, rfl, x, hx⟩ := hC
  obtain ⟨F, hF, hemb, h0, rfl⟩ := h
  let r : Circle ≃ₜ range γ := hγ.toHomeomorph
  refine ⟨⟨fun z => F (1, r z), by fun_prop⟩, (hemb 1).comp r.isEmbedding,
    r.surjective.range_comp fun y => F (1, y), x, .trans (.symm ⟨?_⟩) hx⟩
  exact
    { toFun := fun p => F (p.1, r p.2)
      continuous_toFun := by fun_prop
      map_zero_left := fun z => h0 _
      map_one_left := fun z => rfl }

/-- An embedded circle of an oriented surface without boundary is isotopic to the core of a smoothly
embedded open annulus. -/
theorem exists_isotopic_core {V : Type*} [TopologicalSpace V] [T2Space V]
    [ChartedSpace (EuclideanHalfSpace 2) V] [IsManifold (𝓡∂ 2) ∞ V]
    [BoundarylessManifold (𝓡∂ 2) V] (o : Manifold.Orientation (𝓡∂ 2) V) {C : Set V}
    (hC : IsSimpleClosedCurve C) :
    ∃ (U : Opens V) (Ψ : (Circle × ℝ) ≃ₘ^∞⟮(𝓡 1).prod 𝓘(ℝ, ℝ), 𝓡∂ 2⟯ U),
      IsotopicWithCompactSupport C (range fun z : Circle => (Ψ (z, 0) : V)) := by
  obtain ⟨γ, hγ, rfl⟩ := hC
  obtain ⟨b, hb, hb0⟩ := FiniteOrderSimple.exists_collar o (γ₀ := ⟨γ, hγ.continuous⟩) hγ
  obtain ⟨U, Ψ, e, he⟩ := FiniteOrderSimple.exists_smooth_annulus_of_isOpenEmbedding o hb
  refine ⟨U, Ψ, ?_⟩
  -- polar coordinates take the core to the unit circle
  let p : Circle × ℝ ≃ₜ {z : ℂ // z ≠ 0} := Manifold3.StandardTorus.polar
  let f : {z : ℂ // z ≠ 0} ≃ₜ {z : ℂ // z ≠ 0} := p.symm.trans (e.trans p)
  let Q : Set {z : ℂ // z ≠ 0} := {x | ‖(x : ℂ)‖ = 1}
  have hQ : Q = range fun z : Circle => p (z, 0) := by
    ext x
    constructor
    · intro hx
      refine ⟨(p.symm x).1, p.symm.injective (Prod.ext (by simp) ?_)⟩
      simp only [Homeomorph.symm_apply_apply]
      show 0 = Real.log ‖(x : ℂ)‖
      rw [show ‖(x : ℂ)‖ = 1 from hx, Real.log_one]
    · rintro ⟨z, rfl⟩
      show ‖(Real.exp 0 : ℂ) * (z : ℂ)‖ = 1
      rw [Real.exp_zero, Complex.ofReal_one, one_mul, Circle.norm_coe]
  have hfQ : f '' Q = range fun z : Circle => p (e (z, 0)) := by
    rw [hQ, ← range_comp]
    exact congrArg range (funext fun z => by simp [f])
  have h0 : IsEmbedding fun z : Circle => (z, (0 : ℝ)) :=
    .of_comp (by fun_prop) continuous_fst IsEmbedding.id
  have hc : IsSimpleClosedCurve (f '' Q) :=
    ⟨_, (p.isEmbedding.comp e.isEmbedding).comp h0, hfQ.symm⟩
  have hin := zero_mem_inside_of_not_boundsDisk hc fun h =>
    not_isContractibleCurve_punctured_plane_unit_circle
      ((boundsDisk_image_homeomorph f Q).1 h).isContractibleCurve
  -- the isotopy of the punctured plane onto the unit circle is one of the annulus
  have h := (isotopicWithCompactSupport_unitCircle (isJordanCurve_image_val hc)
    hin).image_of_isOpenEmbedding (U.isOpen.isOpenEmbedding_subtypeVal.comp
      (Ψ.toHomeomorph.isOpenEmbedding.comp p.symm.isOpenEmbedding))
  rw [hfQ, show {z : {z : ℂ // z ≠ 0} | ‖(z : ℂ)‖ = 1} = _ from hQ, ← range_comp, ← range_comp] at h
  convert h using 2
  · exact funext fun z => ((hb0 z).symm.trans (he _).symm).trans (by simp)
  · exact funext fun z => by simp

/-- Isotopies in disjoint open subsets make one isotopy of the space. -/
theorem isotopicWithCompactSupport_iUnion {X : Type*} [TopologicalSpace X] [T2Space X] {ι : Type*}
    [Finite ι] {V : ι → Opens X} (hV : Pairwise (Disjoint on fun i => (V i : Set X)))
    {K K' : ∀ i, Set (V i)} (h : ∀ i, IsotopicWithCompactSupport (K i) (K' i)) :
    IsotopicWithCompactSupport (⋃ i, Subtype.val '' K i) (⋃ i, Subtype.val '' K' i) := by
  classical
  have := Fintype.ofFinite ι
  suffices h : ∀ A : Finset ι, IsotopicWithCompactSupport (⋃ i, Subtype.val '' K i)
      (⋃ i, Subtype.val '' if i ∈ A then K' i else K i) by simpa using h Finset.univ
  intro A
  induction A using Finset.induction_on with
  | empty => simpa using .refl _
  | @insert a A ha ih =>
    let P : Set X := ⋃ i ∈ ({a}ᶜ : Set ι), Subtype.val '' if i ∈ A then K' i else K i
    have hP : Disjoint P (V a : Set X) := by
      refine disjoint_iUnion₂_left.2 fun i hi => (hV hi).mono_left ?_
      rintro _ ⟨x, -, rfl⟩
      exact x.2
    have hU : ∀ (B : Finset ι) (Q : Set (V a)), (∀ i ≠ a, i ∈ B ↔ i ∈ A) →
        (if a ∈ B then K' a else K a) = Q →
        (⋃ i, Subtype.val '' if i ∈ B then K' i else K i) = Subtype.val '' Q ∪ P := by
      rintro B _ hB rfl
      rw [← biUnion_univ, ← union_compl_self {a}, biUnion_union, biUnion_singleton]
      exact congrArg _ (iUnion₂_congr fun i hi => by simp only [hB i hi])
    rw [hU A (K a) (fun i _ => Iff.rfl) (if_neg ha)] at ih
    rw [hU (insert a A) (K' a) (fun i hi => by simp [hi]) (if_pos (Finset.mem_insert_self a A))]
    exact ih.trans ((h a).image_opens_union hP)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S]

/-- The core of a smoothly embedded open annulus in the interior is a smooth simple closed
curve. -/
private theorem isSmoothSimpleClosedCurve_core {V : Opens S}
    (hV : ∀ x ∈ V, (𝓡∂ 2).IsInteriorPoint x) {U : Opens V}
    (Ψ : (Circle × ℝ) ≃ₘ^∞⟮(𝓡 1).prod 𝓘(ℝ, ℝ), 𝓡∂ 2⟯ U) :
    IsSmoothSimpleClosedCurve (range fun z : Circle => ((Ψ (z, 0) : V) : S)) := by
  have hc := contMDiff_level Ψ 0
  have hf : ContMDiff (𝓡 1) (𝓡∂ 2) ∞ fun z : Circle => ((Ψ (z, 0) : V) : S) :=
    contMDiff_subtype_val.comp hc
  have hfi : Injective fun z : Circle => ((Ψ (z, 0) : V) : S) := fun z w h =>
    congrArg Prod.fst (Ψ.injective (Subtype.ext (Subtype.ext h)))
  have hfn : ∀ z : Circle, (𝓡∂ 2).IsInteriorPoint ((Ψ (z, 0) : V) : S) := fun z => hV _ (Ψ _).1.2
  have hd : ∀ z : Circle, Injective (mfderiv (𝓡 1) (𝓡∂ 2) (fun z => ((Ψ (z, 0) : V) : S)) z) :=
    fun z => by
    have h1 : mfderiv (𝓡 1) (𝓡∂ 2) ((Subtype.val : V → S) ∘ fun z => (Ψ (z, 0) : V)) z = _ :=
      mfderiv_comp z ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
        (hc.mdifferentiableAt (by simp))
    rw [Manifold.mfderiv_opens_subtype_val] at h1
    exact (congrArg (fun A : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) =>
      Injective A) h1).mpr (injective_mfderiv_level Ψ 0 z)
  refine isSmoothSimpleClosedCurve_iff_isSmoothEmbedding.2 ⟨_, ⟨?_,
    (hf.continuous.isClosedEmbedding hfi).isEmbedding⟩, hfn, rfl⟩
  have him : Manifold.IsImmersionOfComplement (EuclideanSpace ℝ (Fin 1)) (𝓡 1) (𝓡∂ 2) ∞
      fun z : Circle => ((Ψ (z, 0) : V) : S) := fun z =>
    isImmersionAtOfComplement_of_isInteriorPoint (by simp) (by simp) hf (hfn z) (hd z)
  exact him.isImmersion

/-- **Smoothing in the interior.**  Disjoint simple closed curves in the interior of an oriented
surface are isotopic to smooth ones, one by one and all together. -/
theorem exists_isSmoothSimpleClosedCurve_isotopic (o : Manifold.Orientation (𝓡∂ 2) S) {n : ℕ}
    {c : Fin n → Set S} (hc : ∀ i, IsSimpleClosedCurve (c i))
    (hi : ∀ i, c i ⊆ (𝓡∂ 2).interior S) (hd : Pairwise (Disjoint on c)) :
    ∃ D : Fin n → Set S, (∀ i, IsSmoothSimpleClosedCurve (D i)) ∧ Pairwise (Disjoint on D) ∧
      (∀ i, IsotopicWithCompactSupport (c i) (D i)) ∧
      IsotopicWithCompactSupport (⋃ i, c i) (⋃ i, D i) := by
  -- disjoint open surfaces around the curves
  obtain ⟨G, hG, hcG, hGG⟩ := MarkedSurface.exists_isOpen_pairwise_disjoint_of_isCompact
    (fun i => (hc i).isCompact) fun i j hij => hd hij
  let V : Fin n → Opens S := fun i => ⟨G i ∩ (𝓡∂ 2).interior S,
    (hG i).inter ((𝓡∂ 2).isOpen_interior (M := S) (n := ∞) (by simp))⟩
  have hcV : ∀ i, c i ⊆ V i := fun i => subset_inter (hcG i) (hi i)
  have h : ∀ i, ∃ D' : Set (V i), IsSmoothSimpleClosedCurve (Subtype.val '' D' : Set S) ∧
      IsotopicWithCompactSupport (Subtype.val ⁻¹' c i) D' := fun i => by
    have hVi : ∀ x ∈ V i, (𝓡∂ 2).IsInteriorPoint x := fun x hx => hx.2
    have : BoundarylessManifold (𝓡∂ 2) (V i) :=
      ⟨fun x => ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val.2 (hVi x x.2)⟩
    obtain ⟨γ, hγ, hγc⟩ := hc i
    have hγV : ∀ z, γ z ∈ V i := fun z => hcV i (hγc ▸ mem_range_self z)
    obtain ⟨U, Ψ, h⟩ := exists_isotopic_core (o.restrictOpens (V i)) (C := Subtype.val ⁻¹' c i)
      ⟨_, hγ.codRestrict _ hγV, by rw [← hγc]; ext x; simp [Subtype.ext_iff]⟩
    refine ⟨_, ?_, h⟩
    rw [← range_comp]
    exact isSmoothSimpleClosedCurve_core hVi Ψ
  choose D hD hcD using h
  have hVV : Pairwise (Disjoint on fun i => (V i : Set S)) := fun i j hij =>
    (hGG i j hij).mono inter_subset_left inter_subset_left
  have himg : ∀ i, Subtype.val '' (Subtype.val ⁻¹' c i : Set (V i)) = c i := fun i =>
    image_preimage_eq_of_subset (by rw [Subtype.range_coe]; exact hcV i)
  refine ⟨fun i => Subtype.val '' D i, hD, fun i j hij => (hVV hij).mono ?_ ?_, fun i => ?_, ?_⟩
  · rintro _ ⟨x, -, rfl⟩
    exact x.2
  · rintro _ ⟨x, -, rfl⟩
    exact x.2
  · exact himg i ▸ (hcD i).image_of_isOpenEmbedding (V i).isOpen.isOpenEmbedding_subtypeVal
  · simpa only [himg] using isotopicWithCompactSupport_iUnion hVV hcD

/-- **Smoothing.**  Every multicurve of an oriented surface, which may run along the boundary, is
isotopic to a smooth multicurve. -/
theorem exists_isSmoothMulticurve_isotopicB (o : Manifold.Orientation (𝓡∂ 2) S) {C : Set S}
    (hC : IsMulticurve C) : ∃ D, IsSmoothMulticurve D ∧ IsotopicB C D := by
  obtain ⟨n, c, hc, hcd, rfl⟩ := hC
  choose γ hγ hγc using fun i => (hc i).1
  -- push the curves into the interior
  obtain ⟨φ, hφ, hφ0, hφi, hφK⟩ := Manifold.exists_inward_push (I := 𝓡∂ 2)
    (isCompact_iUnion fun i => isCompact_range (hγ i).continuous)
  have hφc : Continuous fun p : ℝ × S => φ p.1 p.2 := hφ.continuous
  let P : Fin n → unitInterval × Circle → S := fun i q => φ q.1 (γ i q.2)
  have hP : ∀ i, Continuous (P i) := fun i => hφc.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk ((hγ i).continuous.comp continuous_snd))
  have hPi : ∀ i t, Injective fun z => P i (t, z) := fun i t => (hφi t).1.comp (hγ i).injective
  have hPd : ∀ t i i' z z', P i (t, z) = P i' (t, z') → i = i' := fun t i i' z z' h => by
    by_contra hne
    have h1 : γ i z = γ i' z' := (hφi t).1 h
    exact (hcd hne).le_bot ⟨hγc i ▸ mem_range_self z, h1 ▸ hγc i' ▸ mem_range_self z'⟩
  have hP0 : ∀ i, (range fun z => P i (0, z)) = c i := fun i =>
    (congrArg range (funext fun z => hφ0 _)).trans (hγc i)
  obtain ⟨D, hD, hDd, hiso, hU⟩ := exists_isSmoothSimpleClosedCurve_isotopic o
    (c := fun i => range fun z => P i (1, z))
    (fun i => ⟨_, (((hP i).comp (.prodMk_right 1)).isClosedEmbedding (hPi i 1)).isEmbedding, rfl⟩)
    (fun i => range_subset_iff.2 fun z => hφK 1 one_pos _ (mem_iUnion.2 ⟨i, mem_range_self z⟩))
    fun i i' hne => disjoint_left.2 (by
      rintro _ ⟨z, rfl⟩ ⟨z', hz'⟩
      exact hne (hPd 1 i i' z z' hz'.symm))
  refine ⟨⋃ i, D i, ⟨n, D, fun i => ⟨hD i, fun hdisc => (hc i).2 ?_⟩, hDd, rfl⟩, ?_⟩
  · have h := isotopicB_range (hP i) (hPi i)
    rw [hP0] at h
    exact boundsDisk_iff_isContractibleCurve.2 (isContractibleCurve_of_isotopicB
      hdisc.isContractibleCurve (h.trans (.of_ambientIsotopic (hiso i).ambientIsotopic)).symm)
  · have h := isotopicB_iUnion_range hP hPi hPd
    simp only [hP0] at h
    exact h.trans (.of_ambientIsotopic hU.ambientIsotopic)

/-- **The classes of smooth multicurves are the classes of multicurves.**  On an oriented surface
the isotopy classes of smooth multicurves, up to smooth isotopy of the surface, correspond to the
isotopy classes of topological multicurves, up to isotopy through embeddings: a class of smooth
multicurves goes to the class of its members. -/
theorem exists_equiv_multicurveClass (o : Manifold.Orientation (𝓡∂ 2) S) :
    ∃ e : SmoothMulticurveClass S ≃ MulticurveClass S, ∀ (C : Set S) (h : IsSmoothMulticurve C),
      e (.mk C h) = .mk C (h.isMulticurve o) := by
  let f : SmoothMulticurveClass S → MulticurveClass S :=
    Quot.map (fun C => ⟨C.1, C.2.isMulticurve o⟩) fun _ _ h => h.isotopic
  refine ⟨Equiv.ofBijective f ⟨?_, ?_⟩, fun C h => rfl⟩
  · rintro ⟨C, hC⟩ ⟨D, hD⟩ h
    exact Quot.sound ((smoothIsotopic_iff_isotopicB o hC hD).2
      ((MulticurveClass.mk_eq_mk_iff (hC.isMulticurve o) (hD.isMulticurve o)).1 h))
  · rintro ⟨C, hC⟩
    obtain ⟨D, hD, h⟩ := exists_isSmoothMulticurve_isotopicB o hC
    exact ⟨.mk D hD, (MulticurveClass.mk_eq_mk_iff (hD.isMulticurve o) hC).2 h.symm⟩

end Checks
