/-
The smoothed boundary of a manifold in two pieces, and its invariant.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Components.Split
import Canon.Lemmas.Braid.ClosureSurgery
import Canon.Lemmas.Manifold.OpensDiffeomorph
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.ReshetikhinTuraev.Invariant
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.BoundarySmoothing

/-!
# Smoothings and invariants of the pieces

A smoothing of the boundary of a manifold in two pieces cuts the smooth manifold into two open
and closed parts that smooth the boundaries of the pieces, and its invariant is the product of
theirs.

## Main results

* `Canon.ShadowRow.IsSplit.exists_isBoundarySmoothing`: the smoothing of a piece.
* `Canon.ShadowRow.isInvariant_mul_of_opens`: the invariant of two complementary parts.
-/

open Set Geometry Geometry.SimplicialComplex Canon.GluingSpines CategoryTheory MonoidalCategory
  TensorCat
open scoped Manifold ContDiff Topology

noncomputable section

namespace Canon.ShadowRow

universe w v u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {W : SimplicialComplex ℝ E} {A B : Set E} {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) 1 M]

/-- **The smoothing of a piece.**  The part of a smoothing over a piece smooths its boundary. -/
theorem IsSplit.exists_isBoundarySmoothing (hsp : IsSplit W.space A B)
    {oW : W.Orientation (n + 1)} {o : Manifold.Orientation (𝓡 n) M}
    {h : (W.boundary (n + 1)).space ≃ₜ M} (hs : oW.IsBoundarySmoothing h o)
    (U : TopologicalSpace.Opens M) (hU : ∀ x, h x ∈ U ↔ (x : E) ∈ A) :
    ∃ h' : ((restrict W A).boundary (n + 1)).space ≃ₜ U,
      (restrictOrientation oW A).IsBoundarySmoothing h' (o.restrictOpens U) := by
  have hspace : ((restrict W A).boundary (n + 1)).space = (W.boundary (n + 1)).space ∩ A :=
    hsp.space_boundary
  have hin : ∀ x : ((restrict W A).boundary (n + 1)).space,
      (x : E) ∈ (W.boundary (n + 1)).space ∧ (x : E) ∈ A := fun x => hspace.subset x.2
  have hout : ∀ y : U, (h.symm y : E) ∈ ((restrict W A).boundary (n + 1)).space := fun y =>
    hspace.superset ⟨(h.symm y).2, (hU _).1 (by rw [h.apply_symm_apply]; exact y.2)⟩
  let h' : ((restrict W A).boundary (n + 1)).space ≃ₜ U :=
    { toFun := fun x => ⟨h ⟨x, (hin x).1⟩, (hU _).2 (hin x).2⟩
      invFun := fun y => ⟨h.symm y, hout y⟩
      left_inv := fun x => Subtype.ext (by simp)
      right_inv := fun y => Subtype.ext (by simp)
      continuous_toFun := (h.continuous.comp
        (continuous_subtype_val.subtype_mk fun x => (hin x).1)).subtype_mk _
      continuous_invFun := ((continuous_subtype_val.comp h.symm.continuous).comp
        continuous_subtype_val).subtype_mk _ }
  obtain ⟨hn, hloc⟩ := hs
  refine ⟨h', hn, fun a u hu hau x hx => ?_⟩
  have hu' : (W.boundary (n + 1)).IsOrderedFace u :=
    ⟨hu.1, (hsp.faces_boundary.subset hu.2).1⟩
  have hau' : W.IsOrderedFace (Fin.cons a u : Fin (n + 2) → E) := ⟨hau.1, hau.2.1⟩
  obtain ⟨g, N, hN, hgs, hg, b, hb, hbo⟩ := hloc a u hu' hau' ⟨x, (hin x).1⟩ hx
  refine ⟨g, N, hN, hgs, fun y hy => ?_, b, hb, ?_⟩
  · obtain ⟨hy1, hy2⟩ := hg ⟨y, (hin y).1⟩ hy
    refine ⟨?_, hy2⟩
    rw [extChartAt_source, TopologicalSpace.Opens.chartAt_eq,
      OpenPartialHomeomorph.subtypeRestr_source]
    rw [extChartAt_source] at hy1
    exact hy1
  · rw [restrictOrientation_apply oW hau]
    exact hbo

section Components

variable {M : Type*} [TopologicalSpace M] {U : TopologicalSpace.Opens M}

/-- Points of an open and closed part are in one component of it when they are in one of the
space. -/
theorem mk_val_eq_mk_val_iff (hU : IsClopen (U : Set M)) {x y : U} :
    ConnectedComponents.mk (x : M) = ConnectedComponents.mk (y : M) ↔
      ConnectedComponents.mk x = ConnectedComponents.mk y := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [ConnectedComponents.coe_eq_coe'] at h ⊢
    have hs : connectedComponent (y : M) ⊆ U := hU.connectedComponent_subset y.2
    have hp : IsPreconnected ((↑) ⁻¹' connectedComponent (y : M) : Set U) := by
      rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
      convert isPreconnected_connectedComponent (x := (y : M))
      exact Set.ext fun a => ⟨fun ⟨b, hb, hba⟩ => hba ▸ hb, fun ha => ⟨⟨a, hs ha⟩, ha, rfl⟩⟩
    exact hp.subset_connectedComponent mem_connectedComponent h
  · simpa [Continuous.connectedComponentsMap_mk] using
      congrArg (continuous_subtype_val (p := (· ∈ U))).connectedComponentsMap h

end Components

section Invariant

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k}

/-- A component of an open and closed part is one of the manifold, with its surgery values. -/
theorem exists_isSurgeryValue {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) {U : TopologicalSpace.Opens M}
    (hU : IsClopen (U : Set M)) (x : U) {U₀ : TopologicalSpace.Opens U}
    (hU₀ : (U₀ : Set U) = ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk x}) {z : k}
    (hz : ReshetikhinTuraev.IsInvariant.IsSurgeryValue k θ D U₀
      ((o.restrictOpens U).restrictOpens U₀) z) :
    ∃ U' : TopologicalSpace.Opens M,
      (U' : Set M) = ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk (x : M)} ∧
        ReshetikhinTuraev.IsInvariant.IsSurgeryValue k θ D U' (o.restrictOpens U') z := by
  let U' : TopologicalSpace.Opens M :=
    ⟨(↑) '' (U₀ : Set U), U.isOpen.isOpenMap_subtype_val _ U₀.isOpen⟩
  obtain ⟨Φ, hΦ⟩ := Manifold.exists_diffeomorph_opens (I := 𝓡 3) (J := 𝓡 3) (n := ∞)
    (j := (Subtype.val : U → M)) (V := U₀)
    (U := U') (fun y _ => Manifold.isLocalDiffeomorph_subtype_val U y)
    Subtype.val_injective.injOn rfl
  have hpres : ((o.restrictOpens U).restrictOpens U₀).Preserves (o.restrictOpens U') Φ :=
    Manifold.Orientation.preserves_restrictOpens_of_comp hΦ
      (fun v => Φ.mdifferentiable (by simp) v)
      (fun y _ =>
        (Manifold.isLocalDiffeomorph_subtype_val (I := 𝓡 3) (n := ∞) U y).mdifferentiableAt
          (by simp))
      fun y _ => o.restrictOpens_preserves U y
  obtain ⟨n, w, hw, hv⟩ := hz
  refine ⟨U', ?_, n, w, hw.of_diffeomorphic ⟨Φ, hpres⟩, hv⟩
  refine Set.ext fun y => ⟨?_, fun hy => ?_⟩
  · rintro ⟨y, hy, rfl⟩
    exact (mk_val_eq_mk_val_iff hU).2 (hU₀.subset hy)
  · have hyU : y ∈ (U : Set M) :=
      hU.connectedComponent_subset x.2 (ConnectedComponents.coe_eq_coe'.1 hy)
    exact ⟨⟨y, hyU⟩, hU₀.superset ((mk_val_eq_mk_val_iff hU).1 hy), rfl⟩

/-- **The invariant of two complementary parts** of a closed manifold is the product of theirs. -/
theorem isInvariant_mul_of_opens {M : Type} [TopologicalSpace M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) (U V : TopologicalSpace.Opens M)
    (hUV : (V : Set M) = (U : Set M)ᶜ) {z z' : k}
    (hU : ReshetikhinTuraev.IsInvariant k θ D U (o.restrictOpens U) z)
    (hV : ReshetikhinTuraev.IsInvariant k θ D V (o.restrictOpens V) z') :
    ReshetikhinTuraev.IsInvariant k θ D M o (z * z') := by
  obtain ⟨hC, hD, hE, -, τ, hτ, rfl⟩ := hU
  obtain ⟨-, -, -, -, τ', hτ', rfl⟩ := hV
  have hUc : IsClopen (U : Set M) :=
    ⟨⟨hUV ▸ V.isOpen⟩, U.isOpen⟩
  have hVc : IsClopen (V : Set M) := hUV ▸ hUc.compl
  let e₀ : ConnectedComponents U ⊕ ConnectedComponents V → ConnectedComponents M :=
    Sum.elim continuous_subtype_val.connectedComponentsMap
      continuous_subtype_val.connectedComponentsMap
  have hbij : Function.Bijective e₀ := by
    have hsep : ∀ (a : U) (b : V),
        ConnectedComponents.mk (a : M) ≠ ConnectedComponents.mk (b : M) := fun a b h =>
      (hUV.subset b.2)
        (hUc.connectedComponent_subset a.2 (ConnectedComponents.coe_eq_coe'.1 h.symm))
    constructor
    · rintro (a | a) (b | b) h <;> obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe a <;>
        obtain ⟨b, rfl⟩ := ConnectedComponents.surjective_coe b
      · exact congrArg Sum.inl ((mk_val_eq_mk_val_iff hUc).1 h)
      · exact absurd h (hsep a b)
      · exact absurd h.symm (hsep b a)
      · exact congrArg Sum.inr ((mk_val_eq_mk_val_iff hVc).1 h)
    · intro c
      obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
      by_cases hy : y ∈ U
      · exact ⟨.inl (ConnectedComponents.mk ⟨y, hy⟩), rfl⟩
      · exact ⟨.inr (ConnectedComponents.mk ⟨y, hUV.superset hy⟩), rfl⟩
  let e := Equiv.ofBijective e₀ hbij
  refine ⟨hC, hD, hE, inferInstance, fun c => Sum.elim τ τ' (e.symm c), fun c => ?_, ?_⟩
  · obtain ⟨s, rfl⟩ := e.surjective c
    simp only [e.symm_apply_apply]
    obtain a | a := s <;> obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
    · obtain ⟨U₀, hU₀, hval⟩ := hτ (ConnectedComponents.mk x)
      exact exists_isSurgeryValue k o hUc x hU₀ hval
    · obtain ⟨U₀, hU₀, hval⟩ := hτ' (ConnectedComponents.mk x)
      exact exists_isSurgeryValue k o hVc x hU₀ hval
  · have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
    have : CompactSpace (ConnectedComponents M) := inferInstance
    have : Finite (ConnectedComponents M) := finite_of_compact_of_discrete
    have : Finite (ConnectedComponents U ⊕ ConnectedComponents V) := Finite.of_equiv _ e.symm
    have : Finite (ConnectedComponents U) :=
      Finite.of_injective _ (Sum.inl_injective (β := ConnectedComponents V))
    have : Finite (ConnectedComponents V) :=
      Finite.of_injective _ (Sum.inr_injective (α := ConnectedComponents U))
    let _ := Fintype.ofFinite (ConnectedComponents M)
    let _ := Fintype.ofFinite (ConnectedComponents U)
    let _ := Fintype.ofFinite (ConnectedComponents V)
    rw [finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype,
      ← e.prod_comp, Fintype.prod_sum_type]
    simp

end Invariant

end Canon.ShadowRow

end
