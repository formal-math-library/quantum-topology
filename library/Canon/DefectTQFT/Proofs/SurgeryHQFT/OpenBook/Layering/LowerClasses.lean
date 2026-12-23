/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Layering.Classes

/-!
# The classes of edges of a layering at the lower diagonals

Every flip removes the class of its lower diagonal, and distinct flips remove distinct classes.
The classes off the binding are as many as the flips, so in the glued system the lower diagonals
run once through them, as the upper diagonals do: the two products over the flips agree.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.Layering.lowerDiagCentre`: the middle of a lower diagonal.
* `DefectTQFT.SurgeryHQFT.OpenBook.Layering.lowerDiagDegree`: its degree.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.Layering.prod_lowerDiagDegree`: the products agree.
-/

open Set Function

universe w w'

noncomputable section

namespace DefectTQFT

namespace SurgeryHQFT.OpenBook.Layering

open TetraSystem

variable {Y M : Type} [TopologicalSpace Y] [TopologicalSpace M] {U : Set Y} {μ : Y → Y}
  (L : Layering Y U μ) {f : C(Y × Icc (0 : ℝ) 1, M)} (hf : IsBookMap U μ f)

/-- The middle of the lower diagonal of a flip. -/
def lowerDiagCentre (k : Fin L.flips) : M :=
  L.cellMap hf k (edgeMiddle (L.order k 1) (L.order k 3))

/-- The middle of the lower diagonal is inside the quadrilateral, on the lower faces. -/
theorem proj_lowerDiag (k : Fin L.flips) :
    proj (L.order k) (L.ratios k) (edgeMiddle (L.order k 1) (L.order k 3)) ∈ innerSquare ∧
      level (L.order k) (edgeMiddle (L.order k 1) (L.order k 3)) = 0 := by
  have hval : ∀ i, edgeMiddle (L.order k 1) (L.order k 3) (L.order k i) =
      if i = 1 ∨ i = 3 then 1 / 2 else 0 := fun i => by
    rw [edgeMiddle_apply ((L.order k).injective.ne (by decide))]
    simp only [(L.order k).injective.eq_iff]
  have hhigh : 0 < highWeight (L.order k) (L.ratios k)
      (edgeMiddle (L.order k 1) (L.order k 3)) := by
    refine lt_min ?_ ?_ <;> simp [scaled, hval, (L.ratios k).pos]
  have hlow : lowWeight (L.order k) (L.ratios k) (edgeMiddle (L.order k 1) (L.order k 3)) = 0 :=
    le_antisymm ((min_le_left _ _).trans_eq ((scaled_eq_zero_iff _ _ _).2 (by simp [hval])))
      (lowWeight_nonneg _ _ _)
  have hin := (proj_mem_innerSquare (L.order k) (L.ratios k) _).2
    (add_pos_of_nonneg_of_pos hlow.ge hhigh)
  exact ⟨hin, (level_eq_zero_iff _ _ _ hin).2 hlow⟩

/-- The point and the height of the middle of a lower diagonal. -/
theorem exists_lowerDiagCentre_point (k : Fin L.flips) :
    ∃ (p : Y) (t : Icc (0 : ℝ) 1), p ∈ U ∧ p ∈ L.quad k '' innerSquare ∧
      (t : ℝ) = L.height k p ∧ L.lowerDiagCentre hf k = f (p, t) := by
  obtain ⟨hin, hl⟩ := L.proj_lowerDiag k
  refine ⟨_, L.cellHeight k _, L.quad_mem k _ hin, ⟨_, hin, rfl⟩, ?_, rfl⟩
  show L.height k _ + level _ _ * _ = _
  rw [hl, zero_mul, add_zero]

include hf in
/-- Distinct flips remove distinct classes. -/
theorem lowerDiagCentre_injective : Injective (L.lowerDiagCentre hf) := by
  intro k j e
  obtain ⟨p, t, hp, hq, ht, ek⟩ := L.exists_lowerDiagCentre_point hf k
  obtain ⟨p', t', hp', hq', ht', ej⟩ := L.exists_lowerDiagCentre_point hf j
  have hk := (L.height_lt_succ_iff k _ hp).2 hq
  have hj := (L.height_lt_succ_iff j _ hp').2 hq'
  have h1 := (L.height_mem (show k.val + 1 ≤ L.flips from k.isLt) p).2
  have h1' := (L.height_mem (show j.val + 1 ≤ L.flips from j.isLt) p').2
  rw [ek, ej] at e
  rcases (hf.eq_iff p hp p' t t').1 e with ⟨rfl, rfl⟩ | ⟨h, -⟩ | ⟨-, h, -⟩
  · rcases lt_trichotomy k j with hkj | hkj | hkj
    · linarith [L.height_mono (show k.val + 1 ≤ j from hkj) j.isLt.le p]
    · exact hkj
    · linarith [L.height_mono (show j.val + 1 ≤ k from hkj) k.isLt.le p]
  · linarith
  · linarith

include hf in
/-- The middles of the lower diagonals are off the binding. -/
theorem lowerDiagCentre_notMem (k : Fin L.flips) :
    L.lowerDiagCentre hf k ∉ f '' (Uᶜ ×ˢ univ) := by
  obtain ⟨p, t, hp, -, -, ek⟩ := L.exists_lowerDiagCentre_point hf k
  rintro ⟨⟨p', t'⟩, ⟨hp', -⟩, e⟩
  rw [ek, hf.collapse p' hp' t' 0] at e
  rcases (hf.eq_iff p hp p' t 0).1 e.symm with ⟨rfl, -⟩ | ⟨-, -, h⟩ | ⟨-, h, -⟩
  · exact hp' hp
  · exact hp' (h ▸ hf.mapsTo hp)
  · exact zero_ne_one h

variable [T2Space M] {G : Type w'} [Group G] (ρ : PathDegree M G)

/-- The degree of the lower diagonal of a flip, its ends in increasing order. -/
def lowerDiagDegree (k : Fin L.flips) : G :=
  ρ.deg ((L.system hf).edge k (min (L.order k 1) (L.order k 3)) (max (L.order k 1) (L.order k 3)))

include hf in
/-- **The lower diagonals run through the classes off the binding as the upper ones do**: the
products of a value of the degrees over either agree. -/
theorem prod_lowerDiagDegree (hgl : (L.system hf).IsGlued) {κ : Type w} [CommMonoid κ]
    (g : G → κ) :
    ∏ k, g (L.lowerDiagDegree hf ρ k) = ∏ k, g (L.diagDegree hf ρ k) := by
  have hlow : ∀ k, min (L.order k 1) (L.order k 3) < max (L.order k 1) (L.order k 3) := fun k =>
    min_lt_max.2 ((L.order k).injective.ne (by decide))
  have hup : ∀ k, min (L.order k 0) (L.order k 2) < max (L.order k 0) (L.order k 2) := fun k =>
    min_lt_max.2 ((L.order k).injective.ne (by decide))
  have hlc : ∀ k : Fin L.flips, (L.system hf).edgeCentre k (min (L.order k 1) (L.order k 3))
      (max (L.order k 1) (L.order k 3)) = L.lowerDiagCentre hf k := fun k => by
    rcases le_total (L.order k 1) (L.order k 3) with h | h
    · rw [min_eq_left h, max_eq_right h]; rfl
    · rw [min_eq_right h, max_eq_left h]
      exact congrArg (L.cellMap hf k) (edgeMiddle_comm _ _)
  have huc : ∀ k : Fin L.flips, (L.system hf).edgeCentre k (min (L.order k 0) (L.order k 2))
      (max (L.order k 0) (L.order k 2)) = L.diagCentre hf k := fun k => by
    rcases le_total (L.order k 0) (L.order k 2) with h | h
    · rw [min_eq_left h, max_eq_right h]; rfl
    · rw [min_eq_right h, max_eq_left h]
      exact congrArg (L.cellMap hf k) (edgeMiddle_comm _ _)
  -- the flip that creates the class that a flip removes
  choose σ hσ using fun k => L.exists_diagCentre_eq hf hgl (hlow k)
    ((hlc k).symm ▸ L.lowerDiagCentre_notMem hf k)
  have hinj : Injective σ := fun k j e => L.lowerDiagCentre_injective hf <| by
    rw [← hlc k, ← hlc j, ← hσ k, ← hσ j, e]
  refine Fintype.prod_bijective σ (Finite.injective_iff_bijective.1 hinj) _ _ fun k => ?_
  calc g (L.lowerDiagDegree hf ρ k)
      = ρ.centreValue (L.system hf) g ((L.system hf).edgeCentre k
          (min (L.order k 1) (L.order k 3)) (max (L.order k 1) (L.order k 3))) :=
        (ρ.centreValue_eq g hgl (hlow k)).symm
    _ = ρ.centreValue (L.system hf) g ((L.system hf).edgeCentre (σ k)
          (min (L.order (σ k) 0) (L.order (σ k) 2)) (max (L.order (σ k) 0) (L.order (σ k) 2))) := by
        rw [huc, hσ]
    _ = g (L.diagDegree hf ρ (σ k)) := ρ.centreValue_eq g hgl (hup (σ k))

end SurgeryHQFT.OpenBook.Layering

end DefectTQFT

end
