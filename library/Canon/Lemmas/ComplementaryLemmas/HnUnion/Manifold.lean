import Canon.Lemmas.ComplementaryLemmas.HnUnion.Metric
import Canon.Lemmas.Manifold.FramingSum
import Canon.Lemmas.Topology.FiberBundle.DisjointUnion

/-!
# The disjoint union of two `Hₙ`-manifolds

The frames and the principal bundles of two `Hₙ`-manifolds make up those of their disjoint union,
which is an `Hₙ`-manifold.

## Main definitions

* `ComplementaryLemmas.HnUnion.extendHomeomorph`: the bundle of a disjoint union with extended group.
* `ComplementaryLemmas.HnUnion.frameHomeomorph`: the frames of a disjoint union.
* `ComplementaryLemmas.HnUnion.union`: the disjoint union of two `Hₙ`-manifolds.
-/

open Set Function Topology Manifold Bundle
open scoped ContDiff

noncomputable section

universe u

namespace ComplementaryLemmas.HnUnion

section Extend

variable {G K : Type*} [Group G] [TopologicalSpace G] [Group K] [TopologicalSpace K]
  (ρ : G →ₜ* K) {B B' : Type*} [TopologicalSpace B] [TopologicalSpace B']
  (P : PrincipalBundle.{u} G B) (P' : PrincipalBundle.{u} G B')

open FurtherTheory PrincipalBundle

/-- Extending the group of a disjoint union. -/
def extendHomeomorph :
    P.extendGroup ρ ⊕ P'.extendGroup ρ ≃ₜ (sumBundle P P').extendGroup ρ where
  toFun := Sum.elim
    (Quot.map (Prod.map Sum.inl id) (by rintro _ _ ⟨h, rfl⟩; exact ⟨h, rfl⟩))
    (Quot.map (Prod.map Sum.inr id) (by rintro _ _ ⟨h, rfl⟩; exact ⟨h, rfl⟩))
  invFun := Quot.lift
    (fun z ↦ Sum.elim (fun p ↦ .inl (extendGroup.mk ρ (p, z.2)))
      (fun p ↦ .inr (extendGroup.mk ρ (p, z.2))) z.1) (by
        rintro ⟨p | p, k⟩ _ ⟨h, rfl⟩
        · exact congrArg Sum.inl (Quot.sound ⟨h, rfl⟩)
        · exact congrArg Sum.inr (Quot.sound ⟨h, rfl⟩))
  left_inv := by rintro (⟨⟨p, k⟩⟩ | ⟨⟨p, k⟩⟩) <;> rfl
  right_inv := by rintro ⟨⟨p | p, k⟩⟩ <;> rfl
  continuous_toFun := continuous_sum_dom.2
    ⟨continuous_quot_lift _ (continuous_quot_mk.comp (continuous_inl.prodMap continuous_id)),
      continuous_quot_lift _ (continuous_quot_mk.comp (continuous_inr.prodMap continuous_id))⟩
  continuous_invFun := continuous_quot_lift _ (Manifold.continuous_sum_prod_dom
    (continuous_inl.comp continuous_quot_mk) (continuous_inr.comp continuous_quot_mk))

variable {ρ P P'}

/-- The point of the base under a point of a disjoint union. -/
theorem proj_extendHomeomorph (z : P.extendGroup ρ ⊕ P'.extendGroup ρ) :
    extendGroup.proj (extendHomeomorph ρ P P' z) = z.map extendGroup.proj extendGroup.proj := by
  rcases z with ⟨⟨p, k⟩⟩ | ⟨⟨p, k⟩⟩ <;> rfl

/-- The action on a disjoint union. -/
theorem extendHomeomorph_smul (z : P.extendGroup ρ ⊕ P'.extendGroup ρ) (a : K) :
    (extendHomeomorph ρ P P' z).smul a = extendHomeomorph ρ P P' (z.map (·.smul a) (·.smul a)) := by
  rcases z with ⟨⟨p, k⟩⟩ | ⟨⟨p, k⟩⟩ <;> rfl

end Extend

section Sum

variable {n : ℕ} {G : Type u} [Group G] [TopologicalSpace G]
  {ρ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ}
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H}
  (X X' : HnManifold.{u} I ρ)

attribute [local instance] HnManifold.topologicalSpace HnManifold.chartedSpace
  HnManifold.isManifold HnManifold.riemannianBundle HnManifold.isContMDiffRiemannianBundle
  HnManifold.isContinuousRiemannianBundle

/-- The metric on the disjoint union of two Riemannian manifolds. -/
@[reducible] def riemannianBundle :
    RiemannianBundle (fun x : X.carrier ⊕ X'.carrier ↦ TangentSpace I x) :=
  ⟨metric X.riemannianBundle.g X'.riemannianBundle.g⟩

attribute [local instance] riemannianBundle

/-- The metric on the disjoint union is smooth. -/
theorem isContMDiffRiemannianBundle :
    IsContMDiffRiemannianBundle I ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : X.carrier ⊕ X'.carrier ↦ TangentSpace I x) := by
  obtain ⟨g, hg, h⟩ := X.isContMDiffRiemannianBundle.exists_contMDiff
  obtain ⟨g', hg', h'⟩ := X'.isContMDiffRiemannianBundle.exists_contMDiff
  let α : ∀ x : X.carrier ⊕ X'.carrier, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ
    | .inl x => g x
    | .inr x => g' x
  refine ⟨α, contMDiff_sum hg hg' (fun _ ↦ rfl) fun _ ↦ rfl, ?_⟩
  rintro (x | x)
  · exact h x
  · exact h' x

/-- The metric on the disjoint union is continuous. -/
theorem isContinuousRiemannianBundle :
    IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
      (fun x : X.carrier ⊕ X'.carrier ↦ TangentSpace I x) :=
  let ⟨g, hg, h⟩ := (isContMDiffRiemannianBundle X X').exists_contMDiff
  ⟨g, hg.continuous, h⟩

attribute [local instance] isContinuousRiemannianBundle

/-- The frames of a disjoint union. -/
def frameSum : OrthonormalFrameBundle I X.carrier ⊕ OrthonormalFrameBundle I X'.carrier ≃
    OrthonormalFrameBundle I (X.carrier ⊕ X'.carrier) where
  toFun
    | .inl b => ⟨.inl b.proj, b.frame⟩
    | .inr b => ⟨.inr b.proj, b.frame⟩
  invFun
    | ⟨.inl x, e⟩ => .inl ⟨x, e⟩
    | ⟨.inr x, e⟩ => .inr ⟨x, e⟩
  left_inv := by rintro (b | b) <;> rfl
  right_inv := by rintro ⟨x | x, e⟩ <;> rfl

/-- The frames of a disjoint union form the disjoint union of the spaces of frames. -/
def frameHomeomorph : OrthonormalFrameBundle I X.carrier ⊕ OrthonormalFrameBundle I X'.carrier ≃ₜ
    OrthonormalFrameBundle I (X.carrier ⊕ X'.carrier) :=
  have h : IsOpenEmbedding fun b : OrthonormalFrameBundle I X.carrier ↦ frameSum X X' (.inl b) :=
    isOpenEmbedding_frame (j := Sum.inl) .inl (fun _ ↦ rfl) (fun _ _ ↦ rfl)
      ((frameSum X X').injective.comp Sum.inl_injective) (by
        rintro ⟨_, e⟩ ⟨x, rfl⟩
        exact ⟨⟨x, e⟩, rfl⟩)
  have h' : IsOpenEmbedding fun b : OrthonormalFrameBundle I X'.carrier ↦ frameSum X X' (.inr b) :=
    isOpenEmbedding_frame (j := Sum.inr) .inr (fun _ ↦ rfl) (fun _ _ ↦ rfl)
      ((frameSum X X').injective.comp Sum.inr_injective) (by
        rintro ⟨_, e⟩ ⟨x, rfl⟩
        exact ⟨⟨x, e⟩, rfl⟩)
  (frameSum X X').toHomeomorphOfContinuousOpen
    (continuous_sum_dom.2 ⟨h.continuous, h'.continuous⟩)
    (isOpenMap_sum.2 ⟨h.isOpenMap, h'.isOpenMap⟩)

open FurtherTheory

/-- The disjoint union of two `Hₙ`-manifolds. -/
def union : HnManifold.{u} I ρ where
  carrier := X.carrier ⊕ X'.carrier
  riemannianBundle := riemannianBundle X X'
  isContMDiffRiemannianBundle := isContMDiffRiemannianBundle X X'
  isContinuousRiemannianBundle := isContinuousRiemannianBundle X X'
  hnStructure :=
    { bundle := sumBundle X.hnStructure.bundle X'.hnStructure.bundle
      θ := (frameHomeomorph X X').symm.trans
        ((X.hnStructure.θ.sumCongr X'.hnStructure.θ).trans (extendHomeomorph ρ _ _))
      proj_θ := by
        rintro ⟨x | x, e⟩
        · exact (proj_extendHomeomorph (.inl (X.hnStructure.θ ⟨x, e⟩))).trans
            (congrArg Sum.inl (X.hnStructure.proj_θ ⟨x, e⟩))
        · exact (proj_extendHomeomorph (.inr (X'.hnStructure.θ ⟨x, e⟩))).trans
            (congrArg Sum.inr (X'.hnStructure.proj_θ ⟨x, e⟩))
      θ_smul := by
        rintro ⟨x | x, e⟩ A
        · exact (congrArg (extendHomeomorph ρ _ _ ∘ Sum.inl) (X.hnStructure.θ_smul ⟨x, e⟩ A)).trans
            (extendHomeomorph_smul (.inl (X.hnStructure.θ ⟨x, e⟩)) A).symm
        · exact (congrArg (extendHomeomorph ρ _ _ ∘ Sum.inr) (X'.hnStructure.θ_smul ⟨x, e⟩ A)).trans
            (extendHomeomorph_smul (.inr (X'.hnStructure.θ ⟨x, e⟩)) A).symm }

end Sum

end ComplementaryLemmas.HnUnion
