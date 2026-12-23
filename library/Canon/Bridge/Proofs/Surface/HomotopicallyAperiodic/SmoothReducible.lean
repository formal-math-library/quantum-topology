/-
Reducible classes of homeomorphisms are reducible classes of diffeomorphisms.
-/
import Canon.Bridge.Proofs.MullerBasisProof.HalfDisc.Loop
import Canon.Bridge.Proofs.Surface.CutSystem.Curves
import Canon.Bridge.Proofs.Surface.PunctureNormal.Extension
import Canon.Bridge.Proofs.Surface.DehnNielsenBaer.Inner
import Canon.Bridge.Proofs.Surface.ToHomeoMod
import Canon.Lemmas.Knot.TubeCone
import Canon.Lemmas.Surface.NielsenThurston
import Canon.Lemmas.SurfaceDiagram.Image
import Canon.Surface.NielsenThurstonTypes
import Canon.Surface.NielsenThurstonTypes.Proofs.ClosedReduction.Isotopy
import Canon.Surface.NielsenThurstonTypes.Proofs.Reducible.CurveMotion

/-!
# Smooth reduction systems

A diffeomorphism of a punctured surface whose class of homeomorphisms keeps an essential
multicurve up to isotopy is smoothly isotopic to a diffeomorphism which maps a system of smooth
essential curves onto itself.

Route: the curves are smoothed by an ambient isotopy; the diffeomorphism carries each smooth
curve to one freely homotopic to another of them, so a smooth isotopy of the surface carries the
image of the system back onto it
(`FurtherProofs.CurveIsotopy.smoothIsotopic_of_forall_not_loopHomotopic`).

## Main results

* `Surface.exists_perm_curveHomotopic_of_isotopicB`: an isotopy of unions matches the curves.
* `Surface.isReducible_of_isReducibleClass`: the reduction.
-/

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Surface

/-- A simple closed curve inside finitely many disjoint ones is one of them. -/
theorem exists_eq_of_subset_iUnion {X : Type*} [TopologicalSpace X] [T2Space X] {n : ℕ}
    {C : Fin n → Set X} (hC : ∀ i, IsSimpleClosedCurve (C i)) (hd : Pairwise (Disjoint on C))
    {D : Set X} (hD : IsSimpleClosedCurve D) (h : D ⊆ ⋃ i, C i) : ∃ j, D = C j := by
  obtain ⟨γ, hγ, rfl⟩ := id hD
  obtain ⟨j, hj⟩ := mem_iUnion.1 (h (mem_range_self 1))
  refine ⟨j, Annulus.eq_of_subset (hC j) hD ?_⟩
  obtain hl | hr := isPreconnected_iff_subset_of_disjoint_closed.1
    (isPreconnected_range hγ.continuous) (C j) (⋃ i ∈ ({j}ᶜ : Set (Fin n)), C i)
    (hC j).isCompact.isClosed
    ((toFinite _).isClosed_biUnion fun i _ => (hC i).isCompact.isClosed)
    (h.trans (iUnion_subset fun i => if hi : i = j then hi ▸ subset_union_left
      else (subset_biUnion_of_mem (u := C) (show i ∈ ({j}ᶜ : Set (Fin n)) from hi)).trans
        subset_union_right))
    (eq_empty_of_forall_notMem fun y hy => by
      obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.1 hy.2.2
      exact disjoint_left.1 (hd hi) hyi hy.2.1)
  · exact hl
  · obtain ⟨i, hi, hi'⟩ := mem_iUnion₂.1 (hr (mem_range_self 1))
    exact absurd hj (disjoint_left.1 (hd hi) hi')

/-- An isotopy of the union of finitely many disjoint curves, moved by a homeomorphism, back onto
the union matches the curves by a permutation, up to free homotopy. -/
theorem exists_perm_curveHomotopic_of_isotopicB {X : Type*} [TopologicalSpace X] [T2Space X]
    {n : ℕ} {C : Fin n → Set X} (hC : ∀ i, IsSimpleClosedCurve (C i))
    (hd : Pairwise (Disjoint on C)) (φ : X ≃ₜ X) (h : IsotopicB (φ '' ⋃ i, C i) (⋃ i, C i)) :
    ∃ τ : Equiv.Perm (Fin n), ∀ i, CurveHomotopic (φ '' C i) (C (τ i)) := by
  obtain ⟨F, hF, hemb, h0, h1⟩ := h
  have hsub : ∀ i, φ '' C i ⊆ φ '' ⋃ j, C j := fun i => image_mono (subset_iUnion C i)
  have hsc : ∀ i, IsSimpleClosedCurve (φ '' C i) := fun i =>
    (isSimpleClosedCurve_image_homeomorph φ _).2 (hC i)
  let D : Fin n → Set X := fun i => range fun x : φ '' C i => F (1, ⟨x, hsub i x.2⟩)
  have hiso : ∀ i, IsotopicB (φ '' C i) (D i) := fun i =>
    ⟨fun p => F (p.1, ⟨p.2, hsub i p.2.2⟩), by fun_prop,
      fun t => (hemb t).comp (IsEmbedding.inclusion (hsub i)), fun x => h0 _, rfl⟩
  have hD : ∀ i, ∃ j, D i = C j := fun i =>
    exists_eq_of_subset_iUnion hC hd ((hiso i).isSimpleClosedCurve (hsc i))
      (range_subset_iff.2 fun x => h1.subset (mem_range_self _))
  choose τ hτ using hD
  have hinj : Injective τ := fun i j hij => by
    by_contra hne
    obtain ⟨γ, -, hγ⟩ := (hiso i).isSimpleClosedCurve (hsc i)
    obtain ⟨x, -⟩ : γ 1 ∈ D i := hγ ▸ mem_range_self 1
    have hx : F (1, ⟨x, hsub i x.2⟩) ∈ D j := by
      rw [hτ j, ← hij, ← hτ i]
      exact mem_range_self x
    obtain ⟨y, hy⟩ := hx
    have hxy : (y : X) = x := congrArg Subtype.val ((hemb 1).injective hy)
    exact disjoint_left.1 ((disjoint_image_iff φ.injective).2 (hd hne)) x.2 (hxy ▸ y.2)
  refine ⟨Equiv.ofBijective τ (Finite.injective_iff_bijective.1 hinj), fun i => ?_⟩
  exact CurveHomotopic.of_isotopicB (hsc i) (hτ i ▸ hiso i)

/-- Homotopic homeomorphisms move a curve to freely homotopic curves. -/
theorem CurveHomotopic.image_of_homotopic {X : Type*} [TopologicalSpace X] {C : Set X}
    (hC : IsSimpleClosedCurve C) {f g : X ≃ₜ X}
    (h : (f : C(X, X)).Homotopic (g : C(X, X))) : CurveHomotopic (f '' C) (g '' C) := by
  obtain ⟨γ, hγ, rfl⟩ := hC
  let γ' : C(Circle, X) := ⟨γ, hγ.continuous⟩
  exact ⟨(f : C(X, X)).comp γ', (g : C(X, X)).comp γ', f.isEmbedding.comp hγ, range_comp f γ,
    g.isEmbedding.comp hγ, range_comp g γ, h.comp (.refl γ')⟩

variable {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) N] [IsManifold (𝓡 2) ∞ N] {U : Opens N}

/-- **Smooth reduction.**  A diffeomorphism of an open part of a closed oriented surface whose
class of homeomorphisms is reducible has a reducible class of diffeomorphisms. -/
theorem isReducible_of_isReducibleClass (oU : Manifold.Orientation (𝓡 2) U)
    (ψ : diffeoGroup oU (∅ : Set U))
    (h : IsReducibleClass (toHomeoMod oU (QuotientGroup.mk ψ))) :
    Mod.IsReducible (QuotientGroup.mk ψ : Mod oU (∅ : Set U)) := by
  have : SecondCountableTopology N :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) N
  obtain ⟨φ, hφ, 𝒞, ⟨hne, hfin, hess, hpw⟩, hiso⟩ := h
  rw [toHomeoMod_mk] at hφ
  have hhom : (φ.1 : C(U, U)).Homotopic ((ψ : U ≃ₜ U) : C(U, U)) :=
    (HomeoMod.mk_eq_mk_iff.1 hφ).homotopic
  -- the curves, numbered
  obtain ⟨m, e, heinj, rfl⟩ : ∃ (m : ℕ) (e : Fin m → Set U), Injective e ∧ range e = 𝒞 := by
    have := hfin.to_subtype
    obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin 𝒞
    exact ⟨m, Subtype.val ∘ e.symm, Subtype.val_injective.comp e.symm.injective, by
      rw [range_comp, e.symm.range_eq_univ, image_univ, Subtype.range_coe]⟩
  have hm : m ≠ 0 := by
    rintro rfl
    exact hne.ne_empty (range_eq_empty e)
  have hCe : ∀ i, IsEssentialCurve (e i) := fun i => hess _ (mem_range_self i)
  have hd : Pairwise (Disjoint on e) := fun i j hij =>
    (hpw (mem_range_self i) (mem_range_self j) (heinj.ne hij)).1
  rw [sUnion_range] at hiso
  obtain ⟨τ, hτ⟩ := exists_perm_curveHomotopic_of_isotopicB (fun i => (hCe i).1) hd φ.1 hiso
  -- smooth curves in their classes
  obtain ⟨x, G, hG, hG0, hx⟩ := exists_smooth_family U (fun i => (hCe i).1) hd
  have hxe : ∀ i, IsEssentialCurve (x i).range := fun i => hx i ▸ (hCe i).image (G 1)
  have hxd : Pairwise fun i j => Disjoint (x i).range (x j).range := fun i j hij => by
    show Disjoint (x i).range (x j).range
    rw [← hx i, ← hx j]
    exact (disjoint_image_iff (G 1).injective).2 (hd hij)
  have hxC : ∀ i, CurveHomotopic (e i) (x i).range := fun i =>
    hx i ▸ CurveHomotopic.of_isotopy hG hG0 (hCe i).1
  have hmove : ∀ i, CurveHomotopic ((ψ : U ≃ₜ U) '' (x i).range) (x (τ i)).range := fun i =>
    ((hxC i).image (ψ : U ≃ₜ U).isEmbedding).symm.trans
      (((CurveHomotopic.image_of_homotopic (hCe i).1 hhom).symm.trans (hτ i)).trans (hxC (τ i)))
  -- the surface over the half-plane
  obtain ⟨M, _, _, _, o', Φ, -⟩ :=
    Manifold.exists_overHalfSpace (m := 2) finrank_euclideanSpace_fin oU
  have : T2Space M := Φ.toHomeomorph.t2Space
  have : SecondCountableTopology M := Φ.toHomeomorph.symm.secondCountableTopology
  have : BoundarylessManifold (𝓡∂ 2) M := ⟨fun p =>
    ((Φ.symm.isLocalDiffeomorph p).isInteriorPoint_iff (by simp)).2
      BoundarylessManifold.isInteriorPoint⟩
  have hnc : ∀ i, ¬ IsContractibleCurve (x i).range := fun i hc => (hxe i).2.1 <| by
    have :=
      (CurveSystem.isContractibleCurve_image_homeomorph hc Φ.toHomeomorph).boundsDisk_halfSpace
    exact (boundsDisk_image_homeomorph Φ.toHomeomorph _).1 this
  let ψd : U ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ U :=
    { toEquiv := (ψ : U ≃ₜ U).toEquiv
      contMDiff_toFun := contMDiff_of_mem_diffeoGroup ψ.2
      contMDiff_invFun := contMDiff_symm_of_mem_diffeoGroup ψ.2 }
  choose c hc hcr hct using fun i => exists_circleParam (x i)
  choose ε hε hH using fun i => exists_loopHomotopic_of_curveHomotopic (hmove i)
    (c := ((ψ : U ≃ₜ U) : C(U, U)).comp (c i)) (d := c (τ i))
    ((ψ : U ≃ₜ U).isEmbedding.comp (hc i))
    (by rw [ContinuousMap.coe_comp, range_comp, hcr]; rfl) (hc _) (hcr _)
  have hγ : IsCurveSystem fun i t => Φ ((ψ : U ≃ₜ U) ((x i).toFun t)) := by
    have := Canon.isCurveSystem_comp (ψd.trans Φ) hxd (δ := fun _ => 1)
      fun _ => .inl rfl
    simp only [one_mul] at this
    exact this
  have hγ' : IsCurveSystem fun i t => Φ ((x (τ i)).toFun (ε i * t)) :=
    Canon.isCurveSystem_comp Φ (z := fun i => x (τ i))
      (fun i j hij => hxd (τ.injective.ne hij)) hε
  obtain ⟨-, Ψ, h1, h0, him⟩ :=
    FurtherProofs.CurveIsotopy.smoothIsotopic_of_forall_not_loopHomotopic o' hγ hγ'
    (fun i z hz => hnc i ⟨c i, hc i, hcr i, (ψ : U ≃ₜ U).symm (Φ.symm z), by
      refine (hz.comp ((ψ : U ≃ₜ U).symm.continuous.comp Φ.symm.continuous)).homotopic
        (c := c i) (c' := ContinuousMap.const _ _) (fun s => ?_) fun s => rfl
      simp [hct]⟩)
    fun i => by
      have := (hH i).comp Φ.continuous
      simpa [comp_def, hct] using this
  -- the smooth isotopy of the surface, as a motion through diffeomorphisms
  let K : ℝ → U ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ U := fun t =>
    Φ.trans ((Skein.SurfaceDiagram.timeDiffeo Ψ h1 t).trans Φ.symm)
  have hKapp : ∀ t p, K t p = Φ.symm (Ψ (t, Φ p)).2 := fun t p => rfl
  have hKs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun q : ℝ × U => K q.1 q.2 :=
    Φ.symm.contMDiff.comp (contMDiff_snd.comp
      (Ψ.contMDiff.comp (contMDiff_fst.prodMk (Φ.contMDiff.comp contMDiff_snd))))
  have hK0 : K 0 = Diffeomorph.refl (𝓡 2) U ∞ := Diffeomorph.ext fun p => by
    rw [hKapp, h0]
    exact Φ.symm_apply_apply p
  have hKm : ∀ t, (K t).toHomeomorph * (ψ : U ≃ₜ U) ∈ diffeoGroup oU (∅ : Set U) := fun t =>
    mul_mem (mem_diffeoGroup_empty (K t).contMDiff (K t).symm.contMDiff
      (oU.preserves_of_diffeomorph_family K hKs hK0 t)) ψ.2
  let g : diffeoGroup oU (∅ : Set U) := ⟨_, hKm 1⟩
  refine ⟨g, (Mod.mk_eq_mk_iff.2 ⟨fun t => (K t).toHomeomorph * (ψ : U ≃ₜ U), hKm,
    hKs.comp (contMDiff_fst.prodMk ((contMDiff_of_mem_diffeoGroup ψ.2).comp contMDiff_snd)),
    Homeomorph.ext fun p => by
      show K 0 _ = _
      rw [hK0]
      rfl, rfl⟩).symm, ⋃ i, (x i).range, ?_, ?_⟩
  · -- the curves form an essential system
    have hint : (𝓡 2).interior U = univ := ModelWithCorners.interior_eq_univ
    let j : U ≃ₜ ↥((𝓡 2).interior U \ (∅ : Set U)) :=
      ((Homeomorph.setCongr (by rw [hint, sdiff_empty])).trans (Homeomorph.Set.univ U)).symm
    have hj : ∀ s : Set U,
        ((↑) ⁻¹' s : Set ↥((𝓡 2).interior U \ (∅ : Set U))) = j '' s := fun s => by
      ext z
      exact ⟨fun hz => ⟨z.1, hz, Subtype.ext rfl⟩, fun ⟨w, hw, hwz⟩ => hwz ▸ hw⟩
    refine isEssentialCurveSystem_iUnion hm (fun i => (x i).range) (fun i => ?_)
      (fun i => by simp [hint]) hxd
    rw [hj]
    exact ⟨(isSimpleClosedCurve_image_homeomorph j _).2 (hxe i).1,
      fun hh => hnc i ((CurveSystem.isContractibleCurve_image_homeomorph_iff j _).1 hh),
      fun hh => (hxe i).2.2 ((EssentialCurve.isPeripheralLoop_image_homeomorph_iff j _).1 hh)⟩
  · have hy : ∀ i, range (fun t => Φ ((x (τ i)).toFun (ε i * t))) = Φ '' (x (τ i)).range :=
      fun i => (x (τ i)).range_comp_mul Φ (hε i)
    have hx' : ∀ i, range (fun t => Φ ((ψ : U ≃ₜ U) ((x i).toFun t))) =
        Φ '' ((ψ : U ≃ₜ U) '' (x i).range) := fun i => by
      rw [← image_comp, Canon.SimpleClosedCurve.range, ← range_comp]
      rfl
    simp only [hy, hx', ← image_iUnion] at him
    rw [τ.surjective.iUnion_comp fun i => (x i).range] at him
    have := congrArg (Φ.symm '' ·) him
    simp only [image_image, Φ.symm_apply_apply, image_id'] at this
    exact this

end Surface
