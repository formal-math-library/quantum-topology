import Canon.Bridge.Proofs.Knot.Link
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TurnedFieldCrossing

/-!
# The degree of a turn read on any cylinder

The degree of the turn from a field towards another, defined by the straight prism over a
two-chain, is read by every three-chain with the boundary of a cylinder over that chain, up to
chains off the zeros, as the multiple of the positive tetrahedron it gives off the origin.

## Main results

* `Export.TurnDegree.isNullAway_iff`
* `Export.TurnDegree.isCylinder_prismChain`
* `Export.TurnDegree.degree_eq_neg_sum`
-/

noncomputable section

open Set
open scoped Manifold

namespace Export.TurnDegree

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {E C : Set E3} {v w : E3 → E3} {ρ : E3 → ℝ}

/-- The slice of the cylinder at a height. -/
def slice (E : Set E3) (h : ℝ) : C(↥E, ↥E × ℝ) :=
  (ContinuousMap.id ↥E).prodMk (ContinuousMap.const _ h)

/-- The part of the cylinder over the complement of the zeros. -/
def offZeros (E C : Set E3) : Set (↥E × ℝ) := (((↑) : E → E3) ⁻¹' C)ᶜ ×ˢ univ

/-- A three-chain of the cylinder bounding the two ends of a two-chain up to chains over the
complement of the zeros. -/
def IsCylinder (C : Set E3) (S : Canon.singularChains ↥E 2)
    (P : Canon.singularChains (↥E × ℝ) 3) : Prop :=
  Canon.singularBoundary (↥E × ℝ) 2 P -
      (Canon.pushChain (slice E 1) 2 S - Canon.pushChain (slice E 0) 2 S) ∈
    Canon.chainsWithin (offZeros E C) 2

variable {S : Canon.singularChains ↥E 2}

/-- The straight prism is a cylinder. -/
theorem isCylinder_prismChain (hS : Canon.IsCycleAway (((↑) : E → E3) ⁻¹' C) S) :
    IsCylinder C S (Canon.prismChain ↥E 1 2 S) := by
  rw [IsCylinder, Canon.singularBoundary_prismChain, slice, slice, sub_right_comm, sub_self,
    zero_sub]
  exact neg_mem (Canon.prismChain_mem_chainsWithin 1 (Canon.isCycleAway_succ.1 hS))

/-- A cylinder cycle off the zeros is taken by the turn to a chain of degree zero. -/
theorem chainDegree_map_eq_zero (h : Canon.FieldDegree.IsTurn E C v w ρ)
    {Z : Canon.singularChains (↥E × ℝ) 3}
    (hZ : Canon.singularBoundary (↥E × ℝ) 2 Z ∈ Canon.chainsWithin (offZeros E C) 2) :
    Canon.FieldDegree.chainDegree 0 (Canon.pushChain h.map 3 Z) = 0 := by
  let G : C((↥E × ℝ) × ℝ, E3) :=
    h.map.comp ⟨fun q => (q.1.1, q.1.2 * q.2), by fun_prop⟩
  have hG : ∀ q : (↥E × ℝ) × ℝ, q.1 ∈ offZeros E C → G q ≠ 0 := fun q hq =>
    h.map_ne_zero hq.1
  have h0 : ∀ q : ↥E × ℝ, G (q, 0) ≠ 0 := fun q => by
    show h.map (q.1, q.2 * 0) ≠ 0
    rw [mul_zero, h.map_zero_right]
    exact h.ne_zero _ q.1.2
  refine Canon.FieldDegree.chainDegree_eq_zero_of_isNullAway
    ⟨Canon.pushChain G 4 (Canon.prismChain (↥E × ℝ) 1 3 Z), ?_⟩
  rw [← Canon.pushChain_singularBoundary, Canon.singularBoundary_prismChain, map_sub, map_sub,
    ← Canon.pushChain_comp, ← Canon.pushChain_comp]
  have e : G.comp ((ContinuousMap.id (↥E × ℝ)).prodMk (ContinuousMap.const _ (1 : ℝ))) = h.map :=
    ContinuousMap.ext fun q => congrArg h.map (Prod.ext rfl (mul_one q.2))
  rw [e, sub_sub, ← sub_add, sub_self, zero_add]
  exact add_mem (Canon.pushChain_mem _ (fun q => h0 q) Z)
    (Canon.pushChain_mem_chainsWithin G (fun q hq => hG q hq.1)
      (Canon.prismChain_mem_chainsWithin 1 hZ))

/-- On a cylinder, the turn is a multiple of the positive tetrahedron off the origin exactly for
the degree of the turn. -/
theorem isNullAway_iff (h : Canon.FieldDegree.IsTurn E C v w ρ)
    (hS : Canon.IsCycleAway (((↑) : E → E3) ⁻¹' C) S) {P : Canon.singularChains (↥E × ℝ) 3}
    (hP : IsCylinder C S P) (d : ℤ) :
    Canon.IsNullAway ({0} : Set E3)
        (Canon.pushChain h.map 3 P - d • Canon.FieldDegree.tetrahedron) ↔
      d = h.degree S := by
  set Q := Canon.prismChain ↥E 1 2 S
  have hZ : Canon.singularBoundary (↥E × ℝ) 2 (P - Q) ∈
      Canon.chainsWithin (offZeros E C) 2 := by
    have := sub_mem hP (isCylinder_prismChain hS)
    rwa [sub_sub_sub_cancel_right, ← map_sub] at this
  have hcQ := h.isCycleAway_pushChain_prismChain hS
  have hcZ : Canon.IsCycleAway ({0} : Set E3) (Canon.pushChain h.map 3 (P - Q)) := by
    rw [Canon.isCycleAway_succ, ← Canon.pushChain_singularBoundary]
    exact Canon.pushChain_mem_chainsWithin _ h.map_mapsTo hZ
  have hsum : Canon.pushChain h.map 3 P =
      Canon.pushChain h.map 3 (P - Q) + Canon.pushChain h.map 3 Q := by
    rw [← map_add, sub_add_cancel]
  have hcP : Canon.IsCycleAway ({0} : Set E3) (Canon.pushChain h.map 3 P) := by
    rw [hsum, Canon.IsCycleAway, map_add]
    exact add_mem hcZ hcQ
  have hdeg : Canon.FieldDegree.chainDegree 0 (Canon.pushChain h.map 3 P) = h.degree S := by
    rw [hsum, Canon.FieldDegree.chainDegree_add hcZ hcQ, chainDegree_map_eq_zero h hZ, zero_add]
    rfl
  have hτ := Canon.FieldDegree.isCycleAway_tetrahedron.zsmul d
  constructor
  · intro hd
    rw [← hdeg, Canon.FieldDegree.chainDegree_eq_of_isNullAway hcP hτ hd,
      Canon.FieldDegree.chainDegree_zsmul Canon.FieldDegree.isCycleAway_tetrahedron,
      Canon.FieldDegree.chainDegree_tetrahedron, mul_one]
  · rintro rfl
    rw [← hdeg]
    exact Canon.FieldDegree.isNullAway_sub_zsmul_tetrahedron hcP

/-- The triple product is the determinant of the matrix with the vectors as rows. -/
theorem tripleProduct_eq_det (a b c : E3) :
    Canon.tripleProduct a b c = (Matrix.of ![a.ofLp, b.ofLp, c.ofLp]).det := by
  simp [Canon.tripleProduct, Matrix.det_fin_three]

variable {n : ℕ}

/-- The degree of a turn is minus the sum of the linking values of the boundary, for a link of
period `2π`. -/
theorem degree_eq_neg_sum {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (h : Canon.FieldDegree.IsTurn E L.toPeriodOne.image v w ρ) (hE : IsOpen E)
    (hLE : L.carrier ⊆ E) (hw : ∀ j t, w (L j t) = 0)
    (hnd : ∀ j t, ∃ D : E3 →L[ℝ] E3, HasFDerivAt w D (L j t) ∧ ∀ a b,
      0 < (Matrix.of ![(deriv (L j) t).ofLp, a.ofLp, b.ofLp]).det →
        0 < (Matrix.of ![(v (L j t)).ofLp, (D a).ofLp, (D b).ofLp]).det)
    (S : Canon.singularChains ↥E 2) {y : Canon.singularChains ↥L.toPeriodOne.complement 1}
    (hy : Canon.pushChain (Canon.subtypeInclusion L.toPeriodOne.complement) 1 y =
      Canon.pushChain (Canon.subtypeInclusion E) 1 (Canon.singularBoundary ↥E 1 S)) :
    h.degree S = -∑ j : Fin n, Canon.evalChain (L.toPeriodOne.linkingCocycle j)
      (Canon.pushChain L.toPeriodOne.complementMap 1 y) := by
  refine h.degree_eq_neg_sum_linkingCocycle hE (by rwa [Knot.Link.image_toPeriodOne])
    (fun j t => hw j _) (fun j t => ?_) S hy
  obtain ⟨D, hD, hpos⟩ := hnd j (2 * Real.pi * t)
  refine ⟨D, hD, fun a b hab => ?_⟩
  rw [tripleProduct_eq_det] at hab ⊢
  refine hpos a b ?_
  have e : deriv (L.toPeriodOne.curve j) t =
      (2 * Real.pi) • deriv (L j) (2 * Real.pi * t) :=
    Knot.Link.deriv_curve_comp_const_mul (L j) _ t
  rw [e] at hab
  have hs : (Matrix.of ![((2 * Real.pi) • deriv (L j) (2 * Real.pi * t)).ofLp,
        a.ofLp, b.ofLp]).det =
      2 * Real.pi * (Matrix.of ![(deriv (L j) (2 * Real.pi * t)).ofLp, a.ofLp, b.ofLp]).det := by
    simp [Matrix.det_fin_three]
    ring
  rw [hs] at hab
  exact (mul_pos_iff_of_pos_left (by positivity)).1 hab

/-- The boundary of a two-chain, carried off the link, is a cycle there. -/
theorem boundary_cycle {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {S : Canon.singularChains ↥E 2} {y : Canon.singularChains ↥L.toPeriodOne.complement 1}
    (hy : Canon.pushChain (Canon.subtypeInclusion L.toPeriodOne.complement) 1 y =
      Canon.pushChain (Canon.subtypeInclusion E) 1 (Canon.singularBoundary ↥E 1 S)) :
    Canon.singularBoundary _ 0 y = 0 :=
  Canon.pushChain_subtypeInclusion_injective _ (by
    rw [Canon.pushChain_singularBoundary, hy, ← Canon.pushChain_singularBoundary,
      Canon.singularBoundary_boundary, map_zero, map_zero])

/-- A two-chain whose boundary is carried off the link is a cycle away from it. -/
theorem isCycleAway {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {S : Canon.singularChains ↥E 2} {y : Canon.singularChains ↥L.toPeriodOne.complement 1}
    (hy : Canon.pushChain (Canon.subtypeInclusion L.toPeriodOne.complement) 1 y =
      Canon.pushChain (Canon.subtypeInclusion E) 1 (Canon.singularBoundary ↥E 1 S)) :
    Canon.IsCycleAway (((↑) : E → E3) ⁻¹' L.toPeriodOne.image) S := by
  have hm : Canon.pushChain (Canon.subtypeInclusion E) 1 (Canon.singularBoundary ↥E 1 S) ∈
      Canon.chainsWithin (L.toPeriodOne.image)ᶜ 1 :=
    hy ▸ Canon.pushChain_mem _ (fun p => p.2) y
  have := Canon.chainRestriction_mem_preimage (U := E) hm
  rw [Canon.chainRestriction_pushChain, preimage_compl] at this
  exact (Canon.isCycleAway_succ (z := S)).2 this

end Export.TurnDegree

end
