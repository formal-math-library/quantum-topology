/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Present.BlackboardSurgery
import Canon.Lemmas.Knot.SumPrinciple.GermNormalisation
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Proofs.Present.BoxLoop

/-!
# Drawings of closed fillings without coupons

A closed connected filling without coupons is surgery on a closed braid with blackboard framing.
An isotopy of space changes the timing of the strands to that of a drawing, and the surgery map
follows it.

## Main results

* `FieldTheoryResults.SurgeryHQFT.exists_isotopy_drawnLoop_of_isClosedBraidFrom`: a closed braid is
  isotopic to the drawn one.
* `FieldTheoryResults.SurgeryHQFT.exists_graphBraid_of_coupons_eq_zero`: the drawing of a filling without
  coupons.
-/

open Set Filter CategoryTheory TensorCat DefectTQFT HQFT
open scoped Manifold ContDiff Topology

universe w w' v' v u

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

open Braid Braid.ClosedBraid IsotopyExtension Orbifold

/-- A closed braid is moved to the drawn closed braid of its word by an isotopy of space. -/
theorem exists_isotopy_drawnLoop_of_isClosedBraidFrom {n m : ℕ}
    {w : List (Fin (n - 1) × Bool)} {f : Fin m → Fin n}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} (hL : IsClosedBraidFrom w f L) :
    ∃ ψ : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), IsAmbientIsotopyRel ∅ ψ ∧
      ∀ c t, ψ 1 (L c t) = drawnLoop w (f c) t := by
  have hpos : ∀ k : Fin n, 0 < (n : ℝ) - k.val := fun k => by
    have : (k.val : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
    linarith
  -- no strand meets the rectangle of no squares at the radius `0`
  have hoff : ∀ k : Fin n, ((n : ℝ) - k.val, (0 : ℝ)) ∉ holedPage 0 0 := fun k h => by
    have h' := h.1.1.2
    linarith [hpos k]
  have hdraw := (restHomotopic_drawnPoint w hoff).symm
  have hrest : ∀ {r z : Fin n → ℝ → ℝ}, IsConfLoop (strandPerm w) r z →
      IsStanding 0 (Fin.elim0 : Fin 0 → Fin n) (Real.pi / 2) r z := fun hc θ _ =>
    ⟨fun j => j.elim0, fun b _ h => by linarith [hc.pos b θ, h.1.2]⟩
  obtain ⟨ψ, hψ, -, hψL⟩ := exists_isotopy_of_restHomotopic (by norm_num) hdraw
    (hrest hdraw.symm.right.1) (hrest hdraw.right.1) hL.1
  refine ⟨ψ, hψ, fun c t => ?_⟩
  rw [hL.2 c t]
  exact hψL c t

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- A closed connected filling without coupons is presented by a drawn closed braid with blackboard
framing. -/
theorem exists_graphBraid_of_coupons_eq_zero (P : Filling S φ) (hP : P.graph.coupons = 0)
    (h : IsEmpty P.surface.M) (hc : ConnectedSpace P.bare.W) :
    ∃ Q : GraphBraid P, Q.IsExact := by
  have : IsEmpty (Fin P.graph.coupons) := by rw [hP]; infer_instance
  have : IsEmpty P.graph.Arc := ⟨fun a => isEmptyElim a.1⟩
  have : IsEmpty P.bare.base₀.M := P.isEmpty₀
  have : IsEmpty P.bare.base₁.M := h
  have : BoundarylessManifold (𝓡∂ (2 + 1)) P.bare.W :=
    ModelWithCorners.Boundaryless.of_boundary_eq_empty
      (by rw [← P.bare.range_union, range_eq_empty, range_eq_empty, union_empty])
  -- surgery on a closed braid, over the model without boundary
  set o := P.bare.orientation.toOrientation
  let Φ := Manifold.OverEuclidean.diffeomorph (2 + 1) P.bare.W ∞
  have hΦ : o.Preserves (Manifold.OverEuclidean.orientation (2 + 1) o) Φ :=
    Manifold.ModelChange.preserves_equiv _ _ _
  obtain ⟨n, w, m, g, L, T, σ, hL, hlk, hσ⟩ := exists_closedBraid_isSurgeryMap
    (M := Manifold.OverEuclidean (2 + 1) P.bare.W) (Manifold.OverEuclidean.orientation (2 + 1) o)
  obtain ⟨ψ, hψ, hψL⟩ := exists_isotopy_drawnLoop_of_isClosedBraidFrom hL
  obtain ⟨_, -, hinv, -⟩ := (hψ.2.2 1).1
  obtain ⟨L', T', σ', hL', hlk', hσ'⟩ := exists_isSurgeryMap_moved hσ
    (hψ.1.comp (contDiff_const.prodMk contDiff_id)) hinv.injective (hψ.det_pos 1)
  refine ⟨{
    slots := n
    components := m
    word := w
    first := 0
    first_add_ports := by simp [Filling.ports]
    slot := isEmptyElim
    slot_eq := isEmptyElim
    turns := isEmptyElim
    turns_pos := isEmptyElim
    turns_end := isEmptyElim
    turns_between := isEmptyElim
    componentSlot := g
    componentSlot_off := fun _ a => isEmptyElim a
    componentSlot_unique := fun c c' hcc => (hL.1 (g c')).unique hcc (Equiv.Perm.SameCycle.refl _ _)
    cover := fun i => Or.inr (hL.1 i).exists
    link := L'
    link_eq := fun c t => (hL' c t).trans (hψL c t)
    tube := T'
    surgery := fun y => Φ.symm (σ' y)
    isSurgeryMap := hσ'.comp_diffeomorph Φ.symm hΦ.diffeomorph_symm
    coupon_eq := isEmptyElim
    arc := isEmptyElim
    isSpaceBox_arc := isEmptyElim
    arc_eq := isEmptyElim }, fun c => (hlk' c).trans (hlk c), isEmptyElim⟩

end FieldTheoryResults.SurgeryHQFT

end
