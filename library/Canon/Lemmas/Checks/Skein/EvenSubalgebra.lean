/-
The even skeins of a surface form a subalgebra.
-/
import Canon.Skein.Even
import Canon.Lemmas.Checks.SurfaceCurves.ModTwoDegree
import Canon.Lemmas.Skein.Centre.WildSets
import Canon.Lemmas.Skein.ChebyshevFrobenius.Generators
import Canon.Lemmas.Skein.SqrtSignTwist
import Canon.Lemmas.Surface.FiniteOrderSimple.CollarSmoothing
import Canon.Lemmas.Surface.NormalCurve.Loop
import Canon.Lemmas.Surface.SmoothMulticurveEssential

/-!
# The even skeins form a subalgebra

`Skein.evenSubmodule` is the span of the classes of the even diagrams in the skein algebra of a
surface.  Part (a) of Proposition 3.3 on page 13 of Frohman, Kania-Bartoszynska and Lê (Unicity for
representations) says that it is closed under the product.  This file proves it for every
oriented surface without boundary, over every commutative ring and at every parameter.

The proof replaces the source's homology classes by signs.  A map of the surface to the circle
gives every framed link of the thickened surface a sign, which is the same on the three links of a
skein triple and is multiplicative for the stacking product (`Skein.FramedLink.sqrtSign`).  So the
combinations of links of sign `1` form a subalgebra.  For the map which collapses a collar of a
simple closed curve, the sign of a multicurve is the parity of its intersection number with the
curve; since the multicurves form a basis of the skein algebra, the even skeins are the common part
of these subalgebras.

## Main statements

* `Checks.isEvenDiagram_iff_forall_even_degree`: the even diagrams in terms of degrees.
* `Checks.mem_evenSubmodule_iff`: the even skeins in terms of signs.
* `Checks.mul_mem_evenSubmodule`, `Checks.exists_subalgebra_toSubmodule_eq_evenSubmodule`: the even
  skeins form a subalgebra.
-/

open Set Function Topology Surface Skein
open scoped Manifold ContDiff

noncomputable section

namespace Checks

/-- For a continuous function without zeros, the skein module is graded by the sign of framed
links: leaving out the links of sign `-1` is a linear map. -/
theorem exists_projection_sqrtSign {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M] (o : Manifold.Orientation I M) (R : Type*)
    [CommRing R] (A : Rˣ) {u : M → ℂ} (hu : Continuous u) (hne : ∀ x, u x ≠ 0) :
    ∃ π : SkeinModule o R A →ₗ[R] SkeinModule o R A, ∀ L : FramedLink I M,
      π (SkeinModule.mk o R A L) = if L.sqrtSign u = 1 then SkeinModule.mk o R A L else 0 := by
  refine ⟨SkeinModule.lift o R A
    (fun L => if L.sqrtSign u = 1 then SkeinModule.mk o R A L else 0) (fun L L' h => ?_)
    (fun Lp L0 Li h => ?_) (fun L L' h => ?_), SkeinModule.lift_mk o R A _ _ _ _⟩
  · simp only [h.sqrtSign_eq hu hne, SkeinModule.mk_eq_of_isotopic o R A h]
  · obtain ⟨h0, hi⟩ := h.sqrtSign_eq hu hne
    simp only [h0, hi]
    split_ifs
    · exact SkeinModule.mk_skeinTriple o R A h
    · simp
  · simp only [h.sqrtSign_eq hu hne]
    split_ifs
    · exact SkeinModule.mk_trivialUnion o R A h
    · simp

/-- The sign of the vertical framed link over a system of disjoint simple closed curves is `1`
exactly if the sum of the degrees along the curves is even. -/
theorem sqrtSign_eq_one_iff_even_degree {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
    [ChartedSpace H F] [T2Space F] (f : C(F, Circle)) {n : ℕ} {γ : Fin n → C(Circle, F)}
    (hγ : ∀ i, Injective (γ i)) (hd : Pairwise (onFun Disjoint fun i => range (γ i)))
    {L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (hL : (L : Set (F × ℝ)) = (⋃ i, range (γ i)) ×ˢ Icc (-1 : ℝ) 1) :
    L.sqrtSign (fun p => ((f p.1 : Circle) : ℂ)) = 1 ↔
      Even (∑ i, Circle.degree (f.comp (γ i))) := by
  classical
  rw [L.sqrtSign_eq_prod_range (fun x => ((f x : Circle) : ℂ)) hd hL]
  have h : ∀ s : Finset (Fin n),
      ∏ i ∈ s, pieceSign (fun x => ((f x : Circle) : ℂ)) (range (γ i)) =
        if Even (∑ i ∈ s, Circle.degree (f.comp (γ i))) then 1 else -1 := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | insert i s hi ih =>
      have h1 : pieceSign (fun x => ((f x : Circle) : ℂ)) (range (γ i)) =
          if Even (Circle.degree (f.comp (γ i))) then 1 else -1 := by
        have h2 := SqrtSection.hasSqrtOn_range_iff_even_degree f (γ i) (hγ i)
        split_ifs with he
        · exact pieceSign_of_hasSqrtOn (h2.2 he)
        · exact pieceSign_of_not_hasSqrtOn fun hs => he (h2.1 hs)
      rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, h1]
      by_cases h3 : Even (Circle.degree (f.comp (γ i))) <;>
        by_cases h4 : Even (∑ j ∈ s, Circle.degree (f.comp (γ j))) <;>
          simp only [Int.even_add, h3, h4] <;> simp
  rw [h]
  split_ifs with he
  · simp [he]
  · simp [he]

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] [BoundarylessManifold (𝓡∂ 2) F]

/-- **Even diagrams by degrees.**  A multicurve of an oriented surface without boundary is an even
diagram exactly if, for every simple closed curve `δ` and every map `f` to the circle that
collapses a collar of `δ`, the degrees of `f` along the curves have an even sum. -/
theorem isEvenDiagram_iff_forall_even_degree (o : Manifold.Orientation (𝓡∂ 2) F) {n : ℕ}
    {γ : Fin n → C(Circle, F)} (hγ : ∀ i, Injective (γ i))
    (hd : Pairwise (onFun Disjoint fun i => range (γ i)))
    (hα : IsMulticurve (⋃ i, range (γ i))) :
    IsEvenDiagram (⋃ i, range (γ i)) ↔ ∀ (δ : C(Circle, F)) (f : C(F, Circle)), Injective δ →
      range δ = f ⁻¹' {1} → (∀ p ∈ range δ, ∀ U ∈ 𝓝 p,
        (∃ x ∈ U, 0 < ((f x : Circle) : ℂ).im) ∧ ∃ x ∈ U, ((f x : Circle) : ℂ).im < 0) →
      Even (∑ i, Circle.degree (f.comp (γ i))) := by
  have hX : ∀ x : F, ∃ e : OpenPartialHomeomorph F ℂ, x ∈ e.source := fun x =>
    ⟨Manifold.planarChart (𝓡∂ 2) x, Manifold.mem_planarChart_source.2
      ⟨mem_chart_source _ x, BoundarylessManifold.isInteriorPoint⟩⟩
  have key : ∀ (δ : C(Circle, F)) (f : C(F, Circle)), Injective δ → range δ = f ⁻¹' {1} →
      (∀ p ∈ range δ, ∀ U ∈ 𝓝 p,
        (∃ x ∈ U, 0 < ((f x : Circle) : ℂ).im) ∧ ∃ x ∈ U, ((f x : Circle) : ℂ).im < 0) →
      ∃ m : ℕ, geometricIntersection (⋃ i, range (γ i)) (range δ) = m ∧
        Even ((m : ℤ) + ∑ i, Circle.degree (f.comp (γ i))) := fun δ f hδ hf hfs =>
    exists_geometricIntersection_eq_and_even hγ hd (fun p hp => hα.planarAt hX hp)
      (fun p hp => IsSimpleClosedCurve.planarAt hX
        ⟨δ, (δ.continuous.isClosedEmbedding hδ).isEmbedding, rfl⟩ hp) hf hfs
  constructor
  · intro he δ f hδ hf hfs
    obtain ⟨m, hm, hm'⟩ := key δ f hδ hf hfs
    obtain ⟨k, hk, hk'⟩ := he.2 (range δ)
      ⟨δ, (δ.continuous.isClosedEmbedding hδ).isEmbedding, rfl⟩
    obtain rfl : k = m := by exact_mod_cast hk'.symm.trans hm
    exact (Int.even_add.1 hm').1 (by exact_mod_cast hk)
  · intro h
    refine ⟨hα, ?_⟩
    rintro _ ⟨δ, hδ, rfl⟩
    obtain ⟨b, hb, hb0⟩ := FiniteOrderSimple.exists_collar o (γ₀ := ⟨δ, hδ.continuous⟩) hδ
    obtain ⟨f, hf, hfs⟩ := exists_collapse_of_isOpenEmbedding hb
    simp only [hb0] at hf hfs
    obtain ⟨m, hm, hm'⟩ := key ⟨δ, hδ.continuous⟩ f hδ.injective hf hfs
    exact ⟨m, by exact_mod_cast (Int.even_add.1 hm').2 (h _ f hδ.injective hf hfs), hm⟩

omit [BoundarylessManifold (𝓡∂ 2) F] in
/-- A system of disjoint smooth simple closed curves is parametrised by circles, and the vertical
bands over it form a framed link. -/
theorem exists_circles_and_framedLink {n : ℕ} {c : Fin n → ℝ → F}
    (hc : ∀ i, KCF.IsLoop (𝓡∂ 2) (c i)) (hd : Pairwise (onFun Disjoint fun i => range (c i))) :
    ∃ γ : Fin n → C(Circle, F), (∀ i, Injective (γ i)) ∧ (∀ i, range (γ i) = range (c i)) ∧
      ∃ L : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (F × ℝ),
        (L : Set (F × ℝ)) = (⋃ i, range (γ i)) ×ˢ Icc (-1 : ℝ) 1 := by
  choose γ hγ _ _ hr using fun i => exists_circle_of_periodic (hc i).contMDiff (hc i).periodic
    (hc i).mfderiv_ne_zero (hc i).eq_add_int
  refine ⟨γ, hγ, hr, ?_⟩
  simp only [hr]
  refine exists_framedLink_iUnion_range_prod_Icc (fun i => (hc i).contMDiff)
    (fun i => (hc i).periodic) (fun i => (hc i).mfderiv_ne_zero) (fun i j t t' h => ?_)
    (fun i => (hc i).isInteriorPoint) (by norm_num)
  obtain rfl : i = j := by
    by_contra hij
    exact Set.disjoint_left.1 (hd hij) (mem_range_self t) (h ▸ mem_range_self t')
  exact ⟨rfl, (hc i).eq_add_int t t' h⟩

/-- **The even skeins by signs.**  An element of the skein algebra of an oriented surface without
boundary is an even skein exactly if, for every map to the circle that collapses a collar of a
simple closed curve, it is a linear combination of framed links of sign `1`. -/
theorem mem_evenSubmodule_iff (o : Manifold.Orientation (𝓡∂ 2) F) (R : Type*) [CommRing R] (A : Rˣ)
    (x : SkeinAlgebra o R A) :
    x ∈ evenSubmodule o R A ↔ ∀ (δ : C(Circle, F)) (f : C(F, Circle)), Injective δ →
      range δ = f ⁻¹' {1} → (∀ p ∈ range δ, ∀ U ∈ 𝓝 p,
        (∃ x ∈ U, 0 < ((f x : Circle) : ℂ).im) ∧ ∃ x ∈ U, ((f x : Circle) : ℂ).im < 0) →
      x ∈ Submodule.span R (SkeinModule.mk (thickenedOrientation o) R A ''
        {L | L.sqrtSign (fun p => ((f p.1 : Circle) : ℂ)) = 1}) := by
  classical
  constructor
  · intro hx δ f hδ hf hfs
    refine Submodule.span_le.2 ?_ hx
    rintro _ ⟨α, hα, rfl⟩
    refine Submodule.subset_span ?_
    rcases curveClass_eq_one_or_exists_isLoop o R A α with h1 | ⟨n, c, hc, hd, hU⟩
    · exact ⟨∅, FramedLink.sqrtSign_empty _, h1.symm⟩
    · rw [inwardCopy_of_boundaryless] at hU
      obtain ⟨γ, hγ, hr, L, hL⟩ := exists_circles_and_framedLink hc hd
      have hαγ : α = ⋃ i, range (γ i) := by simp only [hr, hU]
      have hdγ : Pairwise (onFun Disjoint fun i => range (γ i)) := by simpa only [hr] using hd
      subst hαγ
      exact ⟨L, (sqrtSign_eq_one_iff_even_degree f hγ hdγ hL).2
        ((isEvenDiagram_iff_forall_even_degree o hγ hdγ hα.1).1 hα δ f hδ hf hfs),
        (curveClass_eq_mk_of_coe_eq o R A hL).symm⟩
  · intro hx
    obtain ⟨b, hb⟩ := exists_basis_curveClass_smoothMulticurveClass o R A
    -- each basis vector is given by the vertical link over a multicurve
    have hcl : ∀ a : SmoothMulticurveClass F, ∃ (n : ℕ) (γ : Fin n → C(Circle, F))
        (L : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (F × ℝ)), (∀ i, Injective (γ i)) ∧
        Pairwise (onFun Disjoint fun i => range (γ i)) ∧ IsMulticurve (⋃ i, range (γ i)) ∧
        (L : Set (F × ℝ)) = (⋃ i, range (γ i)) ×ˢ Icc (-1 : ℝ) 1 ∧
        b a = curveClass o R A (⋃ i, range (γ i)) := fun a => by
      obtain ⟨C, hC⟩ := a.exists_mem
      have hCs := SmoothMulticurveClass.isSmoothMulticurve_of_mem hC
      obtain ⟨n, c, hc, rfl⟩ := hCs.exists_isCurveSystem
      obtain ⟨γ, hγ, hr, L, hL⟩ := exists_circles_and_framedLink hc.isLoop
        hc.pairwise_disjoint_range
      refine ⟨n, γ, L, hγ, ?_, ?_, hL, ?_⟩
      · simpa only [hr] using hc.pairwise_disjoint_range
      · simpa only [hr] using hCs.isMulticurve o
      · simpa only [hr] using hb a _ hC
    choose n γ L hγ hd hm hL hbL using hcl
    have hbL' : ∀ a, b a = SkeinModule.mk (thickenedOrientation o) R A (L a) := fun a =>
      (hbL a).trans (curveClass_eq_mk_of_coe_eq o R A (hL a))
    have hsupp : ↑(b.repr x).support ⊆ {a | IsEvenDiagram (⋃ i, range (γ a i))} := by
      intro a ha
      refine (isEvenDiagram_iff_forall_even_degree o (hγ a) (hd a) (hm a)).2
        fun δ f hδ hf hfs => ?_
      by_contra hodd
      have hne : (L a).sqrtSign (fun p => ((f p.1 : Circle) : ℂ)) ≠ 1 := fun h =>
        hodd ((sqrtSign_eq_one_iff_even_degree f (hγ a) (hd a) (hL a)).1 h)
      obtain ⟨π, hπ⟩ := exists_projection_sqrtSign (thickenedOrientation o) R A
        (u := fun p : F × ℝ => ((f p.1 : Circle) : ℂ))
        (continuous_subtype_val.comp (f.continuous.comp continuous_fst))
        fun p => Circle.coe_ne_zero _
      have h1 : π x = x := by
        refine LinearMap.eqOn_span (g := LinearMap.id) ?_ (hx δ f hδ hf hfs)
        rintro _ ⟨K, hK, rfl⟩
        exact (hπ K).trans (if_pos hK)
      have h2 : (b.coord a).comp π = 0 := b.ext fun a' => by
        rw [LinearMap.comp_apply, hbL', hπ]
        split_ifs with h
        · have haa : a' ≠ a := fun h' => hne (h' ▸ h)
          rw [← hbL', Module.Basis.coord_apply, b.repr_self, Finsupp.single_eq_of_ne' haa]
          rfl
        · simp
      refine Finsupp.mem_support_iff.1 ha ?_
      rw [← b.coord_apply, ← h1]
      exact LinearMap.congr_fun h2 x
    refine Submodule.span_mono ?_ (b.mem_span_image.2 hsupp)
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨_, ha, (hbL a).symm⟩

/-- On an oriented surface without boundary the product of two even skeins is an even skein. -/
theorem mul_mem_evenSubmodule (o : Manifold.Orientation (𝓡∂ 2) F) (R : Type*) [CommRing R] (A : Rˣ)
    {x y : SkeinAlgebra o R A} (hx : x ∈ evenSubmodule o R A) (hy : y ∈ evenSubmodule o R A) :
    x * y ∈ evenSubmodule o R A := by
  rw [mem_evenSubmodule_iff] at hx hy ⊢
  intro δ f hδ hf hfs
  have h := Submodule.mul_mem_mul (hx δ f hδ hf hfs) (hy δ f hδ hf hfs)
  rw [Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_, ⟨K, hK, rfl⟩, _, ⟨L, hL, rfl⟩, rfl⟩
  refine ⟨K.stack L, ?_, (SkeinAlgebra.mk_mul_mk o R A K L).symm⟩
  show (K.stack L).sqrtSign (fun p => ((f p.1 : Circle) : ℂ)) = 1
  rw [FramedLink.sqrtSign_stack (u₀ := fun x => ((f x : Circle) : ℂ)),
    show K.sqrtSign (fun p => ((f p.1 : Circle) : ℂ)) = 1 from hK,
    show L.sqrtSign (fun p => ((f p.1 : Circle) : ℂ)) = 1 from hL, one_mul]

/-- **The even skeins form a subalgebra** of the skein algebra of an oriented surface without
boundary: the subspace spanned by the even diagrams carries one. -/
theorem exists_subalgebra_toSubmodule_eq_evenSubmodule (o : Manifold.Orientation (𝓡∂ 2) F)
    (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ S : Subalgebra R (SkeinAlgebra o R A), Subalgebra.toSubmodule S = evenSubmodule o R A :=
  ⟨(evenSubmodule o R A).toSubalgebra
    ((mem_evenSubmodule_iff o R A 1).2 fun _ _ _ _ _ =>
      Submodule.subset_span ⟨∅, FramedLink.sqrtSign_empty _, rfl⟩)
    fun _ _ => mul_mem_evenSubmodule o R A, Submodule.toSubalgebra_toSubmodule _ _ _⟩

end Checks
