/-
The dimensions of the spaces of a modular functor on two labels.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.VacuaValues
import Canon.Lemmas.FurtherProofs.LevelVacua.Dimension.Surfaces

/-!
# Modular functors with the fusion rules of the group of order two

Let a modular functor have two labels, `0` and `b`, and let its space vanish at the sphere with
three points of label `b`.  Then its space at a connected surface of genus `g` has dimension `2 ^ g`
if the number of points of label `b` is even, and vanishes otherwise.  The vacua of `sl(2)` at level
one are of this kind.

## Main results

* `Checks.TwoLabels.finrank_obj`: the dimensions.
* `Checks.TwoLabels.finrank_obj_levelOne`: the vacua of `sl(2)` at level one.
-/

noncomputable section

open BordismB BordismB.MarkedSurface FarTopology.ConformalBlocks LevelVacua Module
open ModularFunctor (LabelSet)

namespace Checks.TwoLabels

section

variable {Λ : Type} [LabelSet Λ] {b : Λ} (hb : b ≠ LabelSet.one) (h : ∀ μ, μ = LabelSet.one ∨ μ = b)
include hb h

/-- The second label is its own dual. -/
theorem dual_eq : LabelSet.dual b = b :=
  (h _).resolve_left fun h' => hb (by rw [← LabelSet.dual_dual b, h', LabelSet.dual_one])

variable [Fintype Λ] [DecidableEq Λ]

omit hb in
/-- There are two labels. -/
theorem univ_eq : (Finset.univ : Finset Λ) = {LabelSet.one, b} :=
  Finset.ext fun μ => by simp [h μ]

variable {V : BordismB.ModularFunctor Λ}

/-- Only the points with the second label count. -/
theorem prod_fusionMatrix {n : ℕ} (l : Fin n → Λ) :
    (List.ofFn fun j => fusionMatrix V (l j)).prod =
      fusionMatrix V b ^ (Finset.univ.filter fun j => l j = b).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, ih, Fin.card_filter_univ_succ]
    obtain h0 | h0 := h (l 0)
    · rw [h0, fusionMatrix_one, one_mul, if_neg hb.symm]
    · rw [h0, if_pos rfl, pow_succ']

variable (hV : sphereRank V ![b, b, b] = 0)
include hV

/-- The fusion matrix of the second label exchanges the labels. -/
theorem fusionMatrix_apply (x z : Λ) : fusionMatrix V b x z = if x = z then 0 else 1 := by
  obtain rfl | rfl := h x
  · rw [fusionMatrix_one_apply]
    obtain rfl | rfl := h z <;> simp [hb.symm]
  · obtain rfl | rfl := h z
    · simp [fusionMatrix_apply_one, dual_eq hb h, hb]
    · rw [if_pos rfl, ← hV]
      exact congrArg (fun y => sphereRank V ![z, z, y]) (dual_eq hb h)

/-- The second label has order two. -/
theorem fusionMatrix_mul_self : fusionMatrix V b * fusionMatrix V b = 1 := by
  ext x z
  rw [Matrix.mul_apply, univ_eq h, Finset.sum_pair hb.symm]
  simp only [fusionMatrix_apply hb h hV, Matrix.one_apply]
  obtain rfl | rfl := h x <;> obtain rfl | rfl := h z <;> simp [hb, hb.symm]

/-- **The dimension of the space of a connected surface** of genus `g`. -/
theorem finrank_obj {X : MarkedSurface} {g : ℕ} (hX : Surface.IsOfType X.surface.carrier g 0 0)
    (l : X.points → Λ) : finrank ℂ (V.obj (Labeled.mk X l)) =
      if Even (Nat.card {x // l x = b}) then 2 ^ g else 0 := by
  have e : Fin (Fintype.card X.points) ≃ X.points := (Fintype.equivFin _).symm
  have hc : Nat.card {x // l x = b} = (Finset.univ.filter fun j => l (e j) = b).card := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (e.subtypeEquiv fun _ => Iff.rfl).symm
  have hN : ∑ μ, fusionMatrix V μ * fusionMatrix V (LabelSet.dual μ) = 2 • 1 := by
    rw [univ_eq h, Finset.sum_pair hb.symm, dual_eq hb h, LabelSet.dual_one, fusionMatrix_one,
      fusionMatrix_mul_self hb h hV, one_mul, two_smul]
  rw [finrank_obj_of_isOfType V hX e, hN, prod_fusionMatrix hb h fun j => l (e j), hc]
  generalize Finset.card _ = k
  rw [smul_pow, one_pow, smul_one_mul, Matrix.smul_apply, smul_eq_mul]
  obtain ⟨m, rfl | rfl⟩ := k.even_or_odd'
  · rw [pow_mul, pow_two, fusionMatrix_mul_self hb h hV]
    simp
  · rw [pow_succ, pow_mul, pow_two, fusionMatrix_mul_self hb h hV, one_pow, one_mul,
      fusionMatrix_apply hb h hV]
    simp

end

open VacuaValues (levelOneBox)

/-- **The vacua of `sl(2)` at level one** on a connected surface of genus `g`. -/
theorem finrank_obj_levelOne {V : BordismB.ModularFunctor (LevelLabel (le_rfl : 2 ≤ 2) 1)}
    (hV : IsVacuaModularFunctor V) {X : MarkedSurface} {g : ℕ}
    (hX : Surface.IsOfType X.surface.carrier g 0 0)
    (l : X.points → LevelLabel (le_rfl : 2 ≤ 2) 1) : finrank ℂ (V.obj (Labeled.mk X l)) =
      if Even (Nat.card {x // l x = levelOneBox}) then 2 ^ g else 0 := by
  classical
  cases nonempty_fintype (LevelLabel (le_rfl : 2 ≤ 2) 1)
  have hb : levelOneBox ≠ LabelSet.one := fun h =>
    one_ne_zero (congrFun (congrArg Subtype.val h) 0)
  refine finrank_obj hb (fun μ => ?_) ?_ hX l
  · obtain ⟨b, -, h⟩ := (Nat.card_eq_two_iff' LabelSet.one).1
      (VacuaClass.natCard_levelLabel.trans (by decide) : Nat.card (LevelLabel le_rfl 1) = 2)
    exact or_iff_not_imp_left.2 fun hμ => (h μ hμ).trans (h _ hb).symm
  · have he := (standardNumbering 3).injective
    have hl : ∀ j, (![levelOneBox, levelOneBox, levelOneBox] j).weight.1 = fun _ => 1 := fun j => by
      fin_cases j <;> rfl
    refine (VacuaValues.finrank_obj_sphere_three_boxes_two hV _ (standardNumbering 3 0)
      (standardNumbering 3 1) (standardNumbering 3 2) (he.ne (by decide)) (he.ne (by decide))
      (he.ne (by decide)) (fun w => ?_) (hl _) (hl _)).1 (hl _)
    obtain ⟨j, rfl⟩ := (standardNumbering 3).surjective w
    fin_cases j <;> simp

end Checks.TwoLabels

end
