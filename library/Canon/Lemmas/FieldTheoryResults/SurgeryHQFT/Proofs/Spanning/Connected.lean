/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.ClosedValue
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Unique.Determined

/-!
# Vectors of fillings span as soon as they span on connected surfaces

An open and closed part of an X-manifold is an X-manifold, and the X-manifold is the disjoint
union of the part and of its complement.  So vectors related to fillings, kept by disjoint unions,
span every space as soon as they span those of the connected X-surfaces and of the empty one.

## Main definitions

* `FieldTheoryResults.SurgeryHQFT.restrictManifold`, `FieldTheoryResults.SurgeryHQFT.restrictUnion`: parts of
  X-manifolds and their unions.

## Main results

* `FieldTheoryResults.SurgeryHQFT.span_related_eq_top`: the reduction to surfaces without two components.
* `FieldTheoryResults.SurgeryHQFT.span_related_eq_top_of_connected`: the reduction to connected surfaces.
-/

open Set Topology CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT FieldTheoryResults.HQFTUnique
open scoped Manifold ContDiff TensorProduct

universe w w' v' v u

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

section Restrict

variable {X : Type v'} [TopologicalSpace X] {x : X} {n : ℕ} (M : XManifold.{0} X x n)
  (V : TopologicalSpace.Opens M.M) (hV : IsClosed (V : Set M.M))

/-- An open and closed part of an X-manifold. -/
def restrictManifold : XManifold.{0} X x n where
  M := ↥V
  compactSpace := isCompact_iff_compactSpace.1 hV.isCompact
  orientation :=
    { sign := fun y => M.orientation.sign y.1
      eventually_coherent := fun y₀ => by
        filter_upwards [continuous_subtype_val.continuousAt.eventually
          (M.orientation.eventually_coherent y₀.1),
          continuous_subtype_val.continuousAt.eventually
            (chart_source_mem_nhds (EuclideanSpace ℝ (Fin n)) y₀.1)] with y hy hsrc
        rw [tangentCoordChange_val V y₀ y hsrc]
        exact hy }
  basepoints := Subtype.val ⁻¹' M.basepoints
  existsUnique_basepoint := fun m => by
    have hval : IsOpenEmbedding (Subtype.val : ↥V → M.M) := V.2.isOpenEmbedding_subtypeVal
    have hsub : connectedComponent (m : M.M) ⊆ (V : Set M.M) :=
      IsClopen.connectedComponent_subset ⟨hV, V.2⟩ m.2
    have hcomp : ∀ p : ↥V, p ∈ connectedComponent m ↔ (p : M.M) ∈ connectedComponent (m : M.M) :=
      fun p => ⟨fun hp => (isPreconnected_connectedComponent.image _
          continuous_subtype_val.continuousOn).subset_connectedComponent
            ⟨m, mem_connectedComponent, rfl⟩ ⟨p, hp, rfl⟩,
        fun hp => (isPreconnected_connectedComponent.preimage_of_isOpenMap Subtype.val_injective
          hval.isOpenMap (hsub.trans Subtype.range_coe.ge)).subset_connectedComponent
            mem_connectedComponent hp⟩
    obtain ⟨p, ⟨hp, hpc⟩, hu⟩ := M.existsUnique_basepoint (m : M.M)
    exact ⟨⟨p, hsub hpc⟩, ⟨hp, (hcomp _).2 hpc⟩,
      fun q hq => Subtype.ext (hu q ⟨hq.1, (hcomp q).1 hq.2⟩)⟩
  charMap := M.charMap.comp ⟨Subtype.val, continuous_subtype_val⟩
  charMap_basepoint := fun p hp => M.charMap_basepoint p hp

/-- The inclusion of a part preserves the chart signs. -/
theorem isPreserving_restrictManifold_val :
    (restrictManifold M V hV).orientation.IsPreserving M.orientation
      (Subtype.val : ↥V → M.M) := fun y => by
  refine ((restrictManifold M V hV).orientation.preservesAt_toOrientation_iff
    M.orientation y).1 ?_
  exact M.orientation.toOrientation.restrictOpens_preserves V y

/-- **An X-manifold is the disjoint union of an open and closed part and of its complement.** -/
def restrictUnion : (restrictManifold M V hV).DisjointUnion
    (restrictManifold M ⟨(V : Set M.M)ᶜ, hV.isOpen_compl⟩ (isClosed_compl_iff.2 V.2)) M where
  i := Subtype.val
  j := Subtype.val
  isLocalDiffeomorph_i := Manifold.isLocalDiffeomorph_subtype_val V
  isLocalDiffeomorph_j :=
    Manifold.isLocalDiffeomorph_subtype_val ⟨(V : Set M.M)ᶜ, hV.isOpen_compl⟩
  injective_i := Subtype.val_injective
  injective_j := Subtype.val_injective
  isPreserving_i := isPreserving_restrictManifold_val M V hV
  isPreserving_j := isPreserving_restrictManifold_val M _ _
  isCompl_range := (congrArg₂ IsCompl (Subtype.range_coe (s := (V : Set M.M)))
    (Subtype.range_coe (s := (V : Set M.M)ᶜ))).mpr isCompl_compl
  basepoints := by
    ext p
    refine ⟨fun hp => ?_, ?_⟩
    · by_cases h : p ∈ V
      exacts [Or.inl ⟨⟨p, h⟩, hp, rfl⟩, Or.inr ⟨⟨p, h⟩, hp, rfl⟩]
    · rintro (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) <;> exact hq
  charMap_i _ := rfl
  charMap_j _ := rfl

end Restrict

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {H : HQFT.{0} X x 2 k}

/-- **Related vectors that are kept by disjoint unions span every space as soon as they span the
spaces of the connected X-surfaces and of the empty one.** -/
theorem span_related_eq_top (R : ∀ P : Filling S φ, H.space P.surface → Prop)
    (hunion : ∀ (P P' Q : Filling S φ) (D₀ : XCobordism.DisjointUnion P.bare P'.bare Q.bare)
      (D₁ : XManifold.DisjointUnion P.surface P'.surface Q.surface)
      (F : P.GraphImage Q D₀.i) (F' : P'.GraphImage Q D₀.j),
      (∀ m, D₁.i m = D₀.base₁.i m) → (∀ m, D₁.j m = D₀.base₁.j m) →
      IsCompl (range F.index) (range F'.index) →
      ∀ y y', R P y → R P' y' → R Q ((H.tensorIso D₁).symm (y ⊗ₜ y')))
    (hconn : ∀ M : XManifold.{0} X x 2, PreconnectedSpace M.M → Submodule.span k
      {y | ∃ (P : Filling S φ) (z : H.space P.surface) (e : P.surface.XHomeomorph M),
        R P z ∧ y = H.act e z} = ⊤)
    (M : XManifold.{0} X x 2) : Submodule.span k
      {y | ∃ (P : Filling S φ) (z : H.space P.surface) (e : P.surface.XHomeomorph M),
        R P z ∧ y = H.act e z} = ⊤ := by
  let s : ∀ N : XManifold.{0} X x 2, Set (H.space N) := fun N =>
    {y | ∃ (P : Filling S φ) (z : H.space P.surface) (e : P.surface.XHomeomorph N),
      R P z ∧ y = H.act e z}
  suffices h : ∀ (c : ℕ) (N : XManifold.{0} X x 2), Nat.card (ConnectedComponents N.M) = c →
      Submodule.span k (s N) = ⊤ from h _ M rfl
  intro c
  induction c using Nat.strong_induction_on with | _ c ih => ?_
  intro N hc
  by_cases hN : PreconnectedSpace N.M
  · exact hconn N hN
  obtain ⟨p, q, hq⟩ : ∃ p q : N.M, q ∉ connectedComponent p := by
    by_contra hall
    push Not at hall
    rcases isEmpty_or_nonempty N.M with h | ⟨⟨p⟩⟩
    · exact hN ⟨(eq_empty_of_isEmpty (univ : Set N.M)) ▸ isPreconnected_empty⟩
    · exact hN ⟨(eq_univ_of_forall fun q => hall p q : connectedComponent p = univ) ▸
        isPreconnected_connectedComponent⟩
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) N.M
  have : DiscreteTopology (ConnectedComponents N.M) :=
    ConnectedComponents.discreteTopology_iff.2 fun _ => isOpen_connectedComponent
  have : Finite (ConnectedComponents N.M) := finite_of_compact_of_discrete
  let V : TopologicalSpace.Opens N.M := ⟨connectedComponent p, isOpen_connectedComponent⟩
  have hV : IsClosed (V : Set N.M) := isClosed_connectedComponent
  let D := restrictUnion N V hV
  have hcard : ∀ (U : TopologicalSpace.Opens N.M) (hU : IsClosed (U : Set N.M)) (b : N.M),
      b ∉ U → Nat.card (ConnectedComponents (restrictManifold N U hU).M) < c := fun U hU b hb =>
    hc ▸ card_connectedComponents_piece_lt U.2.isOpenEmbedding_subtypeVal
      (Subtype.range_coe.symm ▸ hU) (fun h => hb (Subtype.range_coe.le h))
  have h₁ := ih _ (hcard V hV q hq) (restrictManifold N V hV) rfl
  have h₂ := ih _ (hcard _ (isClosed_compl_iff.2 V.2) p fun h =>
    (show p ∉ connectedComponent p from h) mem_connectedComponent)
    (restrictManifold N ⟨(V : Set N.M)ᶜ, hV.isOpen_compl⟩ (isClosed_compl_iff.2 V.2)) rfl
  refine Submodule.eq_top_iff'.2 fun y => ?_
  rw [← (H.tensorIso D).symm_apply_apply y]
  generalize H.tensorIso D y = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add t t' ht ht' => simpa using Submodule.add_mem _ ht ht'
  | tmul a b =>
    have ha : a ∈ Submodule.span k (s (restrictManifold N V hV)) := h₁ ▸ Submodule.mem_top
    have hb : b ∈ Submodule.span k (s (restrictManifold N ⟨(V : Set N.M)ᶜ, hV.isOpen_compl⟩
      (isClosed_compl_iff.2 V.2))) := h₂ ▸ Submodule.mem_top
    refine Submodule.span_induction (p := fun a _ => (H.tensorIso D).symm (a ⊗ₜ b) ∈ _)
      ?_ (by simp) (fun a a' _ _ ha ha' => ?_) (fun r a _ ha => ?_) ha
    rotate_left
    · simpa [TensorProduct.add_tmul] using Submodule.add_mem _ ha ha'
    · simpa [← TensorProduct.smul_tmul'] using Submodule.smul_mem _ r ha
    rintro a ⟨P, z, e, hz, rfl⟩
    refine Submodule.span_induction (p := fun b _ => (H.tensorIso D).symm (H.act e z ⊗ₜ b) ∈ _)
      ?_ (by simp) (fun b b' _ _ hb hb' => ?_) (fun r b _ hb => ?_) hb
    rotate_left
    · simpa [TensorProduct.tmul_add] using Submodule.add_mem _ hb hb'
    · simpa [TensorProduct.tmul_smul] using Submodule.smul_mem _ r hb
    rintro b ⟨P', z', e', hz', rfl⟩
    obtain ⟨Q, D₀, D₁, F, F', hi, hj, hcompl⟩ := exists_filling_sum P P'
    obtain ⟨g, hgi, hgj⟩ := exists_xHomeomorph_of_unions D₁ D e e'
    refine Submodule.subset_span ⟨Q, _, g, hunion P P' Q D₀ D₁ F F' hi hj hcompl z z' hz hz', ?_⟩
    refine (LinearEquiv.symm_apply_eq _).2 ?_
    refine Eq.trans ?_ (LinearMap.congr_fun (H.tensorIso_natural D₁ D e e' g hgi hgj) _).symm
    simp

/-- **Related vectors span every space as soon as they span those of the connected X-surfaces**,
the empty filling being related to a vector of value `1`. -/
theorem span_related_eq_top_of_connected (R : ∀ P : Filling S φ, H.space P.surface → Prop)
    (hexists : ∀ P, ∃ y, R P y)
    (hunion : ∀ (P P' Q : Filling S φ) (D₀ : XCobordism.DisjointUnion P.bare P'.bare Q.bare)
      (D₁ : XManifold.DisjointUnion P.surface P'.surface Q.surface)
      (F : P.GraphImage Q D₀.i) (F' : P'.GraphImage Q D₀.j),
      (∀ m, D₁.i m = D₀.base₁.i m) → (∀ m, D₁.j m = D₀.base₁.j m) →
      IsCompl (range F.index) (range F'.index) →
      ∀ y y', R P y → R P' y' → R Q ((H.tensorIso D₁).symm (y ⊗ₜ y')))
    (hempty : ∀ (P : Filling S φ) (h : IsEmpty P.surface.M), IsEmpty P.bare.W → ∀ y, R P y →
      H.unitIso P.surface h y = 1)
    (hconn : ∀ M : XManifold.{0} X x 2, ConnectedSpace M.M → Submodule.span k
      {y | ∃ (P : Filling S φ) (z : H.space P.surface) (e : P.surface.XHomeomorph M),
        R P z ∧ y = H.act e z} = ⊤)
    (M : XManifold.{0} X x 2) : Submodule.span k
      {y | ∃ (P : Filling S φ) (z : H.space P.surface) (e : P.surface.XHomeomorph M),
        R P z ∧ y = H.act e z} = ⊤ := by
  refine span_related_eq_top R hunion (fun N hN => ?_) M
  rcases isEmpty_or_nonempty N.M with h | h
  · obtain ⟨z, hz⟩ := hexists (unitFilling S φ)
    have hP : IsEmpty (unitFilling S φ).surface.M := inferInstance
    let D : (unitFilling S φ).surface.DisjointUnion (unitFilling S φ).surface N :=
      { i := fun m => hP.elim m
        j := fun m => hP.elim m
        isLocalDiffeomorph_i := fun m => hP.elim m
        isLocalDiffeomorph_j := fun m => hP.elim m
        injective_i := fun m => hP.elim m
        injective_j := fun m => hP.elim m
        isPreserving_i := fun m => hP.elim m
        isPreserving_j := fun m => hP.elim m
        isCompl_range := ⟨disjoint_left.2 fun y => h.elim y,
          codisjoint_iff.2 (eq_univ_of_forall fun y => h.elim y)⟩
        basepoints := Set.ext fun y => h.elim y
        charMap_i := fun m => hP.elim m
        charMap_j := fun m => hP.elim m }
    obtain ⟨e, -⟩ := exists_xHomeomorph_of_union_isEmpty D hP
    have h1 : H.unitIso N h (H.act e z) = 1 :=
      (unitIso_act H e hP h z).trans (hempty _ hP inferInstance z hz)
    refine Submodule.eq_top_iff'.2 fun y => ?_
    have hy : y = H.unitIso N h y • H.act e z :=
      (H.unitIso N h).injective (by rw [map_smul, h1, smul_eq_mul, mul_one])
    rw [hy]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, z, e, hz, rfl⟩)
  · exact hconn N { toPreconnectedSpace := hN, toNonempty := h }

end FieldTheoryResults.SurgeryHQFT

end
