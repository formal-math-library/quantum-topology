/-
The closed manifold glued from two bordered manifolds is the quotient of their disjoint union.
-/
import Canon.Lemmas.BorderedFloer.Gluing.Conjugation
import Canon.Lemmas.Topology.GluedSpace

/-!
# The glued manifold as a quotient

Two bordered three-manifolds with the boundaries `F(-Z)` and `F(Z)` are glued by identifying the
boundaries along the parametrisations.  The closed manifolds that `BorderedFloer.IsBorderedGluing`
calls glued from them are the ones which are this quotient of the disjoint union.

## Main results

* `BorderedFloer.isBorderedGluing_iff_gluedSpace`: the glued manifolds are the quotients.
* `BorderedFloer.IsBorderedGluing.exists_homeomorph`: they are homeomorphic to one another.
-/

open scoped Manifold ContDiff
open BorderedFloer.PointedMatchedCircle Topology

namespace BorderedFloer

variable {k : ℕ} {Z : PointedMatchedCircle k}
  {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanHalfSpace 3) Y]
  [IsManifold (𝓡∂ 3) ∞ Y]
  {Y' : Type*} [TopologicalSpace Y'] [T2Space Y'] [ChartedSpace (EuclideanHalfSpace 3) Y']
  [IsManifold (𝓡∂ 3) ∞ Y']
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]
  {o : Manifold.Orientation (𝓡∂ 3) Y} {φ : Z.reverse.Surface → Y}
  {o' : Manifold.Orientation (𝓡∂ 3) Y'} {φ' : Z.Surface → Y'}
  {oM : Manifold.Orientation (𝓡 3) M} {j : Y → M} {j' : Y' → M}
  {oN : Manifold.Orientation (𝓡 3) N} {i : Y → N} {i' : Y' → N}

/-- The boundary is a closed subspace of a bordered manifold. -/
theorem IsBorderedManifold.isClosedEmbedding (h : IsBorderedManifold Z o' φ') :
    IsClosedEmbedding φ' := by
  have : CompactSpace Z.Surface := Quot.compactSpace
  exact h.isEmbedding_boundary.1.continuous.isClosedEmbedding h.isEmbedding_boundary.1.injective

/-- **The glued manifold is the quotient** of the disjoint union of the bordered manifolds `Y` and
`Y'` that identifies `φ(x̄)` with `φ'(x)`: a closed manifold is glued from them by `j` and `j'`
exactly when a homeomorphism from this quotient restricts to `j` and `j'`, and these are smooth and
preserve orientation on the interiors. -/
theorem isBorderedGluing_iff_gluedSpace :
    IsBorderedGluing o φ o' φ' oM j j' ↔
      (IsBorderedManifold Z.reverse o φ ∧ IsBorderedManifold Z o' φ') ∧
        (∃ h : GluedSpace (φ ∘ Surface.conj Z) φ' ≃ₜ M,
          h ∘ GluedSpace.inl _ _ = j ∧ h ∘ GluedSpace.inr _ _ = j') ∧
        (∀ a, (𝓡∂ 3).IsInteriorPoint a →
          ContMDiffAt (𝓡∂ 3) (𝓡 3) ∞ j a ∧ o.PreservesAt oM j a) ∧
        ∀ a, (𝓡∂ 3).IsInteriorPoint a →
          ContMDiffAt (𝓡∂ 3) (𝓡 3) ∞ j' a ∧ o'.PreservesAt oM j' a := by
  obtain ⟨c, hc⟩ := Gluing.conj_homeomorph Z
  have hφ : IsBorderedManifold Z.reverse o φ → IsClosedEmbedding (φ ∘ Surface.conj Z) := fun h =>
    hc ▸ h.isClosedEmbedding.comp c.isClosedEmbedding
  constructor
  · intro h
    have := h.bordered.1.compactSpace
    have := h.bordered.2.compactSpace
    have := h.t2Space
    have hs : ∀ x, j ((φ ∘ Surface.conj Z) x) = j' (φ' x) := fun x => (h.eq_iff _ _).2 ⟨x, rfl, rfl⟩
    have hcont := GluedSpace.continuous_desc hs h.isEmbedding_left.continuous
      h.isEmbedding_right.continuous
    have hbij : Function.Bijective (GluedSpace.desc j j' hs) := by
      constructor
      · intro p q hpq
        rcases GluedSpace.exists_inl_or_inr p with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
          rcases GluedSpace.exists_inl_or_inr q with ⟨b, rfl⟩ | ⟨b, rfl⟩
        · exact congrArg _ (h.isEmbedding_left.injective hpq)
        · obtain ⟨x, rfl, rfl⟩ := (h.eq_iff _ _).1 hpq
          exact GluedSpace.inl_seam x
        · obtain ⟨x, rfl, rfl⟩ := (h.eq_iff _ _).1 hpq.symm
          exact (GluedSpace.inl_seam x).symm
        · exact congrArg _ (h.isEmbedding_right.injective hpq)
      · intro m
        rcases h.union_eq_univ.ge (Set.mem_univ m) with ⟨a, rfl⟩ | ⟨b, rfl⟩
        exacts [⟨GluedSpace.inl _ _ a, rfl⟩, ⟨GluedSpace.inr _ _ b, rfl⟩]
    exact ⟨h.bordered, ⟨hcont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hbij), rfl, rfl⟩,
      h.left_interior, h.right_interior⟩
  · rintro ⟨hb, ⟨h, rfl, rfl⟩, hl, hr⟩
    have := hb.1.compactSpace
    have := hb.2.compactSpace
    have ha := hφ hb.1
    have hb' := hb.2.isClosedEmbedding
    have := GluedSpace.t2Space ha hb'
    exact
      { bordered := hb
        compactSpace := h.compactSpace
        t2Space := h.t2Space
        isEmbedding_left := h.isEmbedding.comp (GluedSpace.isClosedEmbedding_inl ha hb').isEmbedding
        isEmbedding_right :=
          h.isEmbedding.comp (GluedSpace.isClosedEmbedding_inr ha hb').isEmbedding
        union_eq_univ := Set.eq_univ_of_forall fun m => by
          obtain ⟨p, rfl⟩ := h.surjective m
          rcases GluedSpace.exists_inl_or_inr p with ⟨a, rfl⟩ | ⟨b, rfl⟩
          exacts [Or.inl ⟨a, rfl⟩, Or.inr ⟨b, rfl⟩]
        eq_iff := fun a b => h.injective.eq_iff.trans
          (GluedSpace.inl_eq_inr_iff ha.injective hb'.injective)
        left_interior := hl
        right_interior := hr }

/-- **The glued manifold is unique**: two closed manifolds glued from the same bordered manifolds
are homeomorphic by a map which is compatible with the inclusions of the pieces. -/
theorem IsBorderedGluing.exists_homeomorph (h : IsBorderedGluing o φ o' φ' oM j j')
    (h' : IsBorderedGluing o φ o' φ' oN i i') : ∃ e : M ≃ₜ N, e ∘ j = i ∧ e ∘ j' = i' := by
  obtain ⟨-, ⟨f, rfl, rfl⟩, -⟩ := isBorderedGluing_iff_gluedSpace.1 h
  obtain ⟨-, ⟨g, rfl, rfl⟩, -⟩ := isBorderedGluing_iff_gluedSpace.1 h'
  exact ⟨f.symm.trans g, funext fun a => congrArg g (f.symm_apply_apply _),
    funext fun a => congrArg g (f.symm_apply_apply _)⟩

end BorderedFloer
