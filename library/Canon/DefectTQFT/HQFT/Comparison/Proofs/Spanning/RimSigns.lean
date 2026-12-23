/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Assembly.Relation
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Rim.Weight
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Spanning.SideCone
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Spanning.SlotGerm

/-!
# The signs of an exterior system at the rim

An exterior lies on the outer side of the boxes of the graph, which keep the standard orientation
of space.  So its oriented systems leave the copy of the rectangle of a coupon towards the inputs
by the triangles that turn with the page, left of and above the slits, and the copy towards the
outputs by the others.

## Main results

* `FurtherProofs.HQFTComparison.ExteriorSystem.outgoing_rimFace`: the signs.
-/

open Set Function CategoryTheory MonoidalCategory TensorCat HQFT HQFT.StateSum DefectTQFT
  DefectTQFT.SurgeryHQFT FieldTheoryResults.RimSystem FieldTheoryResults.SurgeryHQFT HQFTExterior FieldTheoryResults.CutExterior
open scoped Manifold ContDiff Topology

universe w w' v' v u v₁ u₁

noncomputable section

namespace FurtherProofs.HQFTComparison

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  {S : BraidedGCrossed k G B} {φ : FundamentalGroup.Concat X x ≃* G}
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C] {γ : Grading G C} {R : Reps k γ}
  {P : Filling S φ} {r : GraphRim P R}

/-- **The sign of a free face on a copy of the rectangle of a coupon.** -/
theorem ExteriorSystem.outgoing_rimFace (E : ExteriorSystem r) (c : Fin P.graph.coupons)
    (b : Bool) (j : Fin (P.graph.size c)) (m : Fin 4) {a : Fin E.system.card × Fin 4}
    (ha : E.system.mate a = none)
    (he : ∀ q, E.exterior.place (FieldTheoryResults.Orbifold.faceMapping E.system a q) =
      rimSheet P.graph c b (stdFace (P.graph.size_pos c) (cellTriangle j m) q)) :
    E.system.outgoing a = (decide ((m : ℕ) < 2) != b) := by
  obtain ⟨q₀, F, hq₀, hev, hd, hdet, h₁, h₂, h₃⟩ := exists_stdFace_germ (P.graph.size_pos c) j m
  let o : C(stdSimplex ℝ (Fin 3), ℂ) :=
    ⟨fun q => (stdFace (P.graph.size_pos c) (cellTriangle j m) q : ℂ) - (j : ℕ),
      (continuous_subtype_val.comp (stdFace _ _).continuous).sub continuous_const⟩
  have hF : ∀ᶠ q in 𝓝 q₀, o q = F ⟨q 1, q 2⟩ := hev.mono fun q hq => by
    simp only [o, ContinuousMap.coe_mk, hq, add_sub_cancel_left]
  set u₀ : ℂ := ⟨q₀ 1, q₀ 2⟩
  have hre : (F u₀).re ≠ 0 := fun e => by
    rw [e, abs_zero] at h₃
    exact h₃.not_ge (abs_nonneg _)
  obtain ⟨σ, hσ, hσre⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 < σ * (F u₀).re := by
    rcases hre.lt_or_gt with h | h
    · exact ⟨-1, Or.inr rfl, by linarith⟩
    · exact ⟨1, Or.inl rfl, by linarith⟩
  have ho : F u₀ ∈ besideAxis σ := ⟨h₁, h₂, h₃, hσre⟩
  have hnear : ∀ᶠ q in 𝓝 q₀, o q ∈ besideAxis σ :=
    o.continuous.continuousAt.eventually_mem
      (hF.self_of_nhds.symm ▸ (isOpen_besideAxis σ).mem_nhds ho)
  have hdet₀ : (fderiv ℝ F u₀).det ≠ 0 := fun e => by simp [e] at hdet
  rw [outgoing_eq_of_side E.exterior E.isOriented ha (sideArc P.graph c b j) hσ b hq₀ o
    (fun q => he q ▸ (HQFTExterior.isCompact_graphBody P.graph).isClosed.frontier_subset
      (rimSheet_mem_frontier P.graph c b _))
    (hnear.mono fun q hq => ?_) hF hd ho hdet₀]
  · show decide (0 < sheetSign b * (fderiv ℝ F u₀).det) = _
    by_cases hm : (m : ℕ) < 2
    · rw [if_pos hm, one_mul] at hdet
      cases b <;> simp [sheetSign, hm, hdet, hdet.le]
    · rw [if_neg hm, neg_one_mul, neg_pos] at hdet
      cases b <;> simp [sheetSign, hm, hdet, hdet.le]
  · rw [he q, ← tubeBox_eq_sideBox hσ b hq]
    exact rimPoint_of_tube P.graph c b hq.2.1.le

end FurtherProofs.HQFTComparison

end
