import Canon.CobordismSingularities.Structured.Proofs.Excision.Comparison.MovedMembers
import Canon.CobordismSingularities.Structured.Proofs.Excision.ConfigSplit
import Canon.CobordismSingularities.Structured.Proofs.Excision.EncodeWalls
import Canon.CobordismSingularities.Structured.Proofs.Excision.NestedWalls
import Canon.CobordismSingularities.Structured.Proofs.Excision.ProductValues

/-!
# Walls over moved points

Where the moves are products over the point `x` of the stratum below, the moved vector of a wall
is a combination of the moved vectors of the stratum plus a vector in the coordinates of the link.
So the walls composed with the moves are wall maps, they are translated where the given ones are,
and moved values over points of links are values over the moved points.

## Main results

* `CobordismSingularities.Structured.Excision.isWalls_moveRep`: moved walls are wall maps.
* `CobordismSingularities.Structured.Excision.eq_zero_of_radial_moveRep`: zero on the radial
  vector.
* `CobordismSingularities.Structured.Excision.isTranslated_moveRep`: moved walls near corners.
* `CobordismSingularities.Structured.Excision.isOver_moveRep`: moved values over points of links.
-/

open Set Canon Canon.Bordism
open scoped Topology

noncomputable section

namespace CobordismSingularities.Structured.Excision

variable {n k c : ℕ}

/-! ### Combinations with the radial vector -/

/-- The radial components of components in a box. -/
def radialPart (c : ℕ) (a : Fin n → ℝ) : ℝ :=
  ∑ d : Fin n, if (d : ℕ) + 1 = c then a d else 0

/-- Combinations with the radial vector put in. -/
theorem boxComb_withRadial {v : Fin n → Ambient n} (hv : ∀ d : Fin n, n - c ≤ d → v d = 0)
    (a : Fin n → ℝ) : boxComb c (withRadial k c v) a =
      boxComb c v a + radialPart c a • ((Pi.single (radialCoord k (c - 1)) 1, 0) : Ambient n) := by
  rw [radialPart, Finset.sum_smul, boxComb, boxComb, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  unfold boxFrame withRadial
  by_cases hd : c ≤ (d : ℕ)
  · rw [if_pos hd, if_pos hd, if_neg (show ¬ (d : ℕ) + 1 = c by omega), zero_smul, add_zero,
      if_neg (show ((⟨d - c, by omega⟩ : Fin n) : ℕ) ≠ n - c by
        have := d.isLt
        simp only [ne_eq]
        omega)]
  · rw [if_neg hd, if_neg hd]
    by_cases hd' : (d : ℕ) + 1 = c
    · rw [dif_pos hd', dif_pos hd', if_pos rfl, if_pos hd', hv _ le_rfl, smul_zero, zero_add]
    · rw [dif_neg hd', dif_neg hd', if_neg hd', zero_smul, add_zero]

/-- Combinations of vectors in some coordinates are in these coordinates. -/
theorem boxComb_apply_eq_zero {v : Fin n → Ambient n} {p : ℕ} (hv : ∀ d, (v d).1 p = 0)
    (a : Fin n → ℝ) : (boxComb c v a).1 p = 0 := by
  rw [boxComb, Prod.fst_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun d _ ↦ ?_
  unfold boxFrame
  split_ifs <;> simp [hv]

variable {X : ConfigShape n k} {i : Fin k} {β : StratumRep X i.succ} {x : Ambient n}
  {ψ : ℕ → Ambient n → Ambient n} {D : ℕ → Ambient n → Ambient n →ₗ[ℝ] Ambient n} {ε : ℝ}

/-- The vector at a point of a wall over `x` of an offset and a vector of the link. -/
def wallVector (β : StratumRep X i.succ) (V : ℕ → ℝ) (U : Ambient n) : Ambient n :=
  (V, 0) + boxComb i.succ (withRadial k i.succ β.vec) U.2

/-- What moves over the point `x` with representative `β` use: the point, its vectors and their
moves are in the coordinates of the stratum, and at the points of the walls the moves are products
and in the coordinates of their strata. -/
structure IsMovedAt (β : StratumRep X i.succ) (ψ : ℕ → Ambient n → Ambient n)
    (D : ℕ → Ambient n → Ambient n →ₗ[ℝ] Ambient n) (ε : ℝ) (x : Ambient n) : Prop where
  vec_zero : ∀ d : Fin n, n - (i.succ : ℕ) ≤ d → β.vec d = 0
  point_support : ∀ p ∉ stratumCoords k ((i : ℕ) + 1), x.1 p = 0
  vec_support : ∀ d, ∀ p ∉ stratumCoords k ((i : ℕ) + 1), (β.vec d).1 p = 0
  move_support : ∀ p ∉ stratumCoords k ((i : ℕ) + 1),
    (ψ i.succ x).1 p = 0 ∧ ∀ u, (D i.succ x u).1 p = 0
  wall_support : ∀ j, ∀ w ∈ β.walls j, ∀ p ∉ stratumCoords k j,
    (ψ j (w.2.1 + x.1, x.2)).1 p = 0 ∧ ∀ u, (D j (w.2.1 + x.1, x.2) u).1 p = 0
  product : ∀ j, ∀ w ∈ β.walls j, IsProductMove i ψ D ε j (w.2.1 + x.1, x.2)

namespace IsMovedAt

variable (h : IsMovedAt β ψ D ε x) (hβ : IsWalls i β)
include h

/-- Moved vectors of the stratum with the radial vector. -/
theorem boxComb_moved (a : Fin n → ℝ) :
    boxComb i.succ (withRadial k i.succ fun d ↦ D i.succ x (β.vec d)) a =
      D i.succ x (boxComb i.succ β.vec a) +
        radialPart i.succ a • ((Pi.single (radialCoord k i) 1, 0) : Ambient n) := by
  rw [boxComb_withRadial (v := fun d ↦ D i.succ x (β.vec d))
    (fun d hd ↦ by rw [h.vec_zero d hd, map_zero]), map_boxComb]
  simp

/-- The combination with the radial vector. -/
theorem boxComb_radial (a : Fin n → ℝ) :
    boxComb i.succ (withRadial k i.succ β.vec) a = boxComb i.succ β.vec a +
      radialPart i.succ a • ((Pi.single (radialCoord k i) 1, 0) : Ambient n) := by
  rw [boxComb_withRadial h.vec_zero]
  simp

include hβ

/-- The point below a point of a wall. -/
theorem belowPoint_wall {j : ℕ} {w : ((ℕ → ℝ) × Ambient n) × ((ℕ → ℝ) × (ℕ → ℝ))}
    (hw : w ∈ β.walls j) : belowPoint n k ((i : ℕ) + 1) (w.2.1 + x.1, x.2) = x := by
  refine Prod.ext (funext fun p ↦ ?_) rfl
  show (stratumCoords k ((i : ℕ) + 1)).indicator (w.2.1 + x.1) p = x.1 p
  by_cases hp : p ∈ stratumCoords k ((i : ℕ) + 1)
  · rw [indicator_of_mem hp, Pi.add_apply,
      (hβ.support j w hw p fun ⟨q, hq⟩ ↦
        linkCoord_notMem_stratumCoords i.isLt (Nat.lt_succ_self _) q (hq ▸ hp)).1, zero_add]
  · rw [indicator_of_notMem hp, h.point_support p hp]

/-- The vector below a vector of a wall. -/
theorem belowPoint_wallVector {j : ℕ} {e pt V : ℕ → ℝ} {U : Ambient n}
    (hw : ((e, U), (pt, V)) ∈ β.walls j) :
    belowPoint n k ((i : ℕ) + 1) (wallVector β V U) = boxComb i.succ β.vec U.2 := by
  rw [wallVector, h.boxComb_radial]
  refine Prod.ext (funext fun p ↦ ?_) ?_
  · show (stratumCoords k ((i : ℕ) + 1)).indicator
      (V + ((boxComb i.succ β.vec U.2).1 +
        radialPart i.succ U.2 • (Pi.single (radialCoord k i) 1 : ℕ → ℝ))) p = _
    by_cases hp : p ∈ stratumCoords k ((i : ℕ) + 1)
    · have hne : p ≠ radialCoord k i := fun e ↦
        CobordismSingularities.Excision.radialCoord_notMem i (e ▸ hp)
      have hV : V p = 0 :=
        (hβ.support j _ hw p fun ⟨q, hq⟩ ↦
          linkCoord_notMem_stratumCoords i.isLt (Nat.lt_succ_self _) q (hq ▸ hp)).2
      rw [indicator_of_mem hp]
      simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hne, smul_zero, add_zero, hV,
        zero_add]
    · rw [indicator_of_notMem hp, boxComb_apply_eq_zero fun d ↦ h.vec_support d p hp]
  · show (0 : Fin n → ℝ) + ((boxComb i.succ β.vec U.2).2 + radialPart i.succ U.2 • 0) = _
    simp

/-- **The moved vector of a wall**: a combination of the moved vectors of the stratum with the
radial vector, and a vector in the coordinates of the link. -/
theorem map_wallVector {j : ℕ} {e pt V : ℕ → ℝ} {U : Ambient n}
    (hw : ((e, U), (pt, V)) ∈ β.walls j) :
    D j (pt + x.1, x.2) (wallVector β V U) =
      ((D j (pt + x.1, x.2) (wallVector β V U) -
          boxComb i.succ (withRadial k i.succ fun d ↦ D i.succ x (β.vec d)) U.2).1, 0) +
        boxComb i.succ (withRadial k i.succ fun d ↦ D i.succ x (β.vec d)) U.2 := by
  have hb := congrArg Prod.snd ((h.product j _ hw).below_map (wallVector β V U))
  rw [h.belowPoint_wallVector hβ hw, h.belowPoint_wall hβ hw] at hb
  refine Prod.ext (sub_add_cancel _ _).symm ?_
  show (D j (pt + x.1, x.2) (wallVector β V U)).2 = 0 + (boxComb _ _ U.2).2
  rw [h.boxComb_moved, zero_add]
  refine hb.trans ?_
  show (D i.succ x (boxComb i.succ β.vec U.2)).2 =
    (D i.succ x (boxComb i.succ β.vec U.2)).2 + radialPart i.succ U.2 • (0 : Fin n → ℝ)
  rw [smul_zero, add_zero]

/-- Off the coordinates of the link the moved point of a wall is the moved point, and the moved
vector the combination of the moved vectors. -/
theorem eq_off_link {j : ℕ} {e pt V : ℕ → ℝ} {U : Ambient n}
    (hw : ((e, U), (pt, V)) ∈ β.walls j) {p : ℕ} (hp : p ∉ range (linkCoord k i)) :
    (ψ j (pt + x.1, x.2)).1 p = (ψ i.succ x).1 p ∧
      (D j (pt + x.1, x.2) (wallVector β V U)).1 p =
        (boxComb i.succ (withRadial k i.succ fun d ↦ D i.succ x (β.vec d)) U.2).1 p := by
  have hm := h.product j _ hw
  rw [h.boxComb_moved]
  by_cases hc : p ∈ stratumCoords k ((i : ℕ) + 1)
  · have hne : p ≠ radialCoord k i := fun e ↦
      CobordismSingularities.Excision.radialCoord_notMem i (e ▸ hc)
    constructor
    · have h₁ := congrFun (congrArg Prod.fst hm.below) p
      rw [h.belowPoint_wall hβ hw] at h₁
      exact (indicator_of_mem hc _).symm.trans h₁
    · have h₁ := congrFun (congrArg Prod.fst (hm.below_map (wallVector β V U))) p
      rw [h.belowPoint_wallVector hβ hw, h.belowPoint_wall hβ hw] at h₁
      refine ((indicator_of_mem hc _).symm.trans h₁).trans ?_
      simp [Pi.single_eq_of_ne hne]
  obtain ⟨hψ, hD⟩ := h.move_support p hc
  simp only [Fin.val_succ] at hψ hD
  by_cases hr : p = radialCoord k i
  · subst hr
    refine ⟨by rw [Fin.val_succ, hψ]; exact hm.radial, (hm.radial_map _).trans ?_⟩
    have hV : V (radialCoord k i) = 0 := (hβ.support j _ hw _ hp).2
    rw [wallVector, h.boxComb_radial]
    simp [hV, boxComb_apply_eq_zero fun d ↦ h.vec_support d _ hc, hD]
  · have hj : p ∉ stratumCoords k j := fun hpj ↦
      (mem_stratumCoords_cases i.isLt hpj).elim hc fun h' ↦ h'.elim hr hp
    obtain ⟨hψj, hDj⟩ := h.wall_support j _ hw p hj
    refine ⟨by rw [Fin.val_succ, hψ]; exact hψj, (hDj _).trans ?_⟩
    simp [Pi.single_eq_of_ne hr, hD]

end IsMovedAt

/-- Vectors of a wall are linear in the offset and the vector. -/
theorem wallVector_smul_add (β : StratumRep X i.succ) (b : ℝ) (V V' : ℕ → ℝ) (U U' : Ambient n) :
    wallVector β (b • V + V') (b • U + U') = b • wallVector β V U + wallVector β V' U' := by
  show ((b • V + V', 0) : Ambient n) +
      boxCombₗ i.succ (withRadial k i.succ β.vec) (b • U.2 + U'.2) =
    b • ((V, 0) + boxCombₗ i.succ (withRadial k i.succ β.vec) U.2) +
      ((V', 0) + boxCombₗ i.succ (withRadial k i.succ β.vec) U'.2)
  rw [map_add, map_smul, smul_add,
    show ((b • V + V', 0) : Ambient n) = b • (V, 0) + (V', 0) from Prod.ext rfl (by simp)]
  abel

/-- The moved walls over a point, read. -/
theorem mem_moveRep_walls_iff {j : ℕ} {e : ℕ → ℝ} {U : Ambient n} {o : (ℕ → ℝ) × (ℕ → ℝ)} :
    ((e, U), o) ∈ (moveRep k ψ D x β).walls j ↔ ∃ pt V, ((e, U), (pt, V)) ∈ β.walls j ∧
      o = ((ψ j (pt + x.1, x.2)).1 - (ψ i.succ x).1,
        (D j (pt + x.1, x.2) (wallVector β V U) -
          boxComb i.succ (withRadial k i.succ fun d ↦ D i.succ x (β.vec d)) U.2).1) := by
  constructor
  · rintro ⟨⟨⟨e', U'⟩, pt, V⟩, hw, he⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (congrArg Prod.fst he : (e', U') = (e, U))
    exact ⟨pt, V, hw, (congrArg Prod.snd he).symm⟩
  · rintro ⟨pt, V, hw, rfl⟩
    exact ⟨_, hw, rfl⟩

/-- **Moved walls are wall maps**, when the moves are injective on the points and vectors of the
walls. -/
theorem isWalls_moveRep (hβ : IsWalls i β) (h : IsMovedAt β ψ D ε x)
    (hψ : ∀ j, ∀ w ∈ β.walls j, ∀ w' ∈ β.walls j,
      ψ j (w.2.1 + x.1, x.2) = ψ j (w'.2.1 + x.1, x.2) → w.2.1 = w'.2.1)
    (hD : ∀ j, ∀ w ∈ β.walls j, ∀ w' ∈ β.walls j, w.2.1 = w'.2.1 →
      D j (w.2.1 + x.1, x.2) (wallVector β w.2.2 w.1.2) =
        D j (w.2.1 + x.1, x.2) (wallVector β w'.2.2 w'.1.2) →
      wallVector β w.2.2 w.1.2 = wallVector β w'.2.2 w'.1.2) :
    IsWalls i (moveRep k ψ D x β) := by
  have hlin : ∀ j e U U' pt V V' (b : ℝ), ((e, U), (pt, V)) ∈ β.walls j →
      ((e, U'), (pt, V')) ∈ β.walls j → ((e, b • U + U'), (pt, b • V + V')) ∈ β.walls j :=
    fun j e U U' pt V V' b hw hw' ↦
      hβ.add_mem j e _ _ pt _ _ (hβ.smul_mem j e U pt V b hw) hw'
  have hnew : ∀ j e U U' o V V' (b : ℝ), ((e, U), (o, V)) ∈ (moveRep k ψ D x β).walls j →
      ((e, U'), (o, V')) ∈ (moveRep k ψ D x β).walls j →
        ((e, b • U + U'), (o, b • V + V')) ∈ (moveRep k ψ D x β).walls j := by
    intro j e U U' o V V' b hw hw'
    obtain ⟨pt, W, hW, he⟩ := mem_moveRep_walls_iff.1 hw
    obtain ⟨pt', W', hW', he'⟩ := mem_moveRep_walls_iff.1 hw'
    obtain rfl := hβ.point_eq j e U U' pt pt' W W' hW hW'
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 he
    obtain rfl : V' = _ := congrArg Prod.snd he'
    refine mem_moveRep_walls_iff.2 ⟨pt, _, hlin j e U U' pt W W' b hW hW', Prod.ext rfl ?_⟩
    show _ = (D j (pt + x.1, x.2) (wallVector β (b • W + W') (b • U + U')) -
      boxCombₗ i.succ (withRadial k i.succ fun d ↦ D i.succ x (β.vec d)) (b • U.2 + U'.2)).1
    rw [wallVector_smul_add, map_add, map_smul, map_add, map_smul]
    show b • (_ - _) + (_ - _) = _
    have hL : ∀ a, boxCombₗ i.succ (withRadial k i.succ fun d ↦ D i.succ x (β.vec d)) a =
        boxComb i.succ (withRadial k i.succ fun d ↦ D i.succ x (β.vec d)) a := fun _ ↦ rfl
    simp only [hL, Prod.fst_sub, Prod.fst_add, Prod.smul_fst, smul_sub]
    abel
  refine ⟨?_, ?_, fun j e U ↦ ?_, fun j hj ↦ ?_, fun j e U U' o V V' hw hw' ↦ ?_,
    fun j e U o V b hw ↦ ?_, fun j e U U' o o' V V' hw hw' ↦ ?_, ?_⟩
  · rintro j ⟨⟨e, U⟩, o⟩ hw ⟨⟨e', U'⟩, o'⟩ hw' he
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 he
    obtain ⟨pt, W, hW, ho⟩ := mem_moveRep_walls_iff.1 hw
    obtain ⟨pt', W', hW', ho'⟩ := mem_moveRep_walls_iff.1 hw'
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (hβ.unique j _ hW _ hW' rfl)
    exact ho.trans ho'.symm
  · rintro j ⟨⟨e, U⟩, o⟩ hw ⟨⟨e', U'⟩, o'⟩ hw' ho hU
    obtain rfl : o = o' := ho
    change U.2 = U'.2 at hU
    obtain ⟨pt, W, hW, he⟩ := mem_moveRep_walls_iff.1 hw
    obtain ⟨pt', W', hW', he'⟩ := mem_moveRep_walls_iff.1 hw'
    have hpt : pt = pt' := by
      refine hψ j _ hW _ hW' (Prod.ext (sub_left_injective (congrArg Prod.fst (he.symm.trans he')))
        ?_)
      have h₁ := congrArg Prod.snd (h.product j _ hW).below
      have h₂ := congrArg Prod.snd (h.product j _ hW').below
      rw [h.belowPoint_wall hβ hW] at h₁
      rw [h.belowPoint_wall hβ hW'] at h₂
      exact h₁.trans h₂.symm
    subst hpt
    have hoff := congrArg Prod.snd (he.symm.trans he')
    simp only at hoff
    rw [← hU] at hoff
    have hvec : wallVector β W U = wallVector β W' U' := by
      refine hD j _ hW _ hW' rfl ?_
      show D j (pt + x.1, x.2) _ = D j (pt + x.1, x.2) _
      rw [h.map_wallVector hβ hW, h.map_wallVector hβ hW', ← hU, hoff]
    obtain rfl : W = W' := by simpa [wallVector, hU] using hvec
    exact (hβ.injective j ((e, U), (pt, W)) hW ((e', U'), (pt, W)) hW' rfl hU :)
  · refine Iff.trans ⟨fun ⟨o, hw⟩ ↦ ?_, fun ⟨o, hw⟩ ↦ ?_⟩ (hβ.domain j e U)
    · obtain ⟨pt, W, hW, -⟩ := mem_moveRep_walls_iff.1 hw
      exact ⟨(pt, W), hW⟩
    · exact ⟨_, mem_moveRep_walls_iff.2 ⟨o.1, o.2, hw, rfl⟩⟩
  · show _ '' β.walls j = ∅
    rw [hβ.empty j hj, image_empty]
  · simpa using hnew j e U U' o V V' 1 hw hw'
  · simpa [sub_smul] using hnew j e U U o V V (b - 1) hw hw
  · obtain ⟨pt, W, hW, he⟩ := mem_moveRep_walls_iff.1 hw
    obtain ⟨pt', W', hW', he'⟩ := mem_moveRep_walls_iff.1 hw'
    obtain rfl := hβ.point_eq j e U U' pt pt' W W' hW hW'
    exact (congrArg Prod.fst he :).trans (congrArg Prod.fst he' :).symm
  · rintro j ⟨⟨e, U⟩, o⟩ hw p hp
    obtain ⟨pt, W, hW, rfl⟩ := mem_moveRep_walls_iff.1 hw
    obtain ⟨h₁, h₂⟩ := h.eq_off_link hβ hW hp
    exact ⟨sub_eq_zero.2 h₁, sub_eq_zero.2 h₂⟩

/-- **Moved walls are zero on the radial vector.** -/
theorem eq_zero_of_radial_moveRep (h : IsMovedAt β ψ D ε x)
    (hrad : ∀ j e pt V (a : Fin n → ℝ), (∀ d : Fin n, (d : ℕ) ≠ i → a d = 0) →
      ((e, (0, a)), (pt, V)) ∈ β.walls j → V = 0)
    {j : ℕ} {e o V : ℕ → ℝ} {a : Fin n → ℝ} (ha : ∀ d : Fin n, (d : ℕ) ≠ i → a d = 0)
    (hw : ((e, (0, a)), (o, V)) ∈ (moveRep k ψ D x β).walls j) : V = 0 := by
  obtain ⟨pt, W, hW, he⟩ := mem_moveRep_walls_iff.1 hw
  obtain rfl := hrad j e pt W a ha hW
  have hb : boxComb i.succ β.vec a = 0 := by
    refine Finset.sum_eq_zero fun d _ ↦ ?_
    unfold boxFrame
    by_cases hd : (i.succ : ℕ) ≤ d
    · rw [ha d (by simp at hd; omega), zero_smul]
    · rw [if_neg hd]
      split_ifs
      · rw [h.vec_zero _ le_rfl, smul_zero]
      · exact smul_zero _
  refine (congrArg Prod.snd he :).trans ?_
  show (D j (pt + x.1, x.2) ((0 : Ambient n) + boxComb i.succ (withRadial k i.succ β.vec) a) -
    boxComb i.succ (withRadial k i.succ fun d ↦ D i.succ x (β.vec d)) a).1 = 0
  rw [h.boxComb_moved, h.boxComb_radial, hb, zero_add, zero_add, map_zero, zero_add, map_smul,
    (h.product j _ hW).map_radial, sub_self]
  rfl

/-- **Moved walls near corners** are translated where the moves are products in the band of the
corner. -/
theorem isTranslated_moveRep {i' : Fin (i : ℕ)} {c δ : ℝ} (ht : IsTranslated i i' c β)
    (hδ : ∀ j : ℕ, j ≤ (i' : ℕ) → ∀ w ∈ β.walls j, w.1.1 (radialCoord i i') = 0 →
      IsProductMove (i'.castLE i.isLt.le) ψ D δ j (w.2.1 + x.1, x.2)) :
    IsTranslated i i' (min c δ) (moveRep k ψ D x β) := by
  intro j hj e U o V hw he a b ha hlt
  obtain ⟨pt, W, hW, ho⟩ := mem_moveRep_walls_iff.1 hw
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 ho
  have hm := hδ j hj _ hW he
  have hψ := hm.move_add a ha (hlt.trans_le (min_le_right _ _))
  have hD := hm.map_add a ha (hlt.trans_le (min_le_right _ _))
  simp only [Fin.val_castLE, ← add_assoc] at hψ hD
  refine mem_moveRep_walls_iff.2
    ⟨_, _, ht j hj e U pt W hW he a b ha (hlt.trans_le (min_le_left _ _)), Prod.ext ?_ ?_⟩
  · show _ = (ψ j (Pi.single (radialCoord k i') a + pt + x.1, x.2)).1 - (ψ i.succ x).1
    rw [hψ]
    exact (add_sub_assoc _ _ _).symm
  · show _ = (D j (Pi.single (radialCoord k i') a + pt + x.1, x.2)
      (wallVector β (Pi.single (radialCoord k i') b + W)
        ((Pi.single (radialCoord i i') b, 0) + U)) - boxComb i.succ _ ((0 : Fin n → ℝ) + U.2)).1
    have hvec : wallVector β (Pi.single (radialCoord k i') b + W)
        ((Pi.single (radialCoord i i') b, 0) + U) =
        b • ((Pi.single (radialCoord k i') 1, 0) : Ambient n) + wallVector β W U := by
      show ((Pi.single (radialCoord k i') b + W, 0) : Ambient n) +
        boxComb i.succ _ ((0 : Fin n → ℝ) + U.2) = _
      rw [zero_add, wallVector, ← add_assoc]
      refine congrArg (· + _) (Prod.ext ?_ (by simp))
      show _ = b • (Pi.single (radialCoord k i') 1 : ℕ → ℝ) + W
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    have hrad := hm.map_radial
    simp only [Fin.val_castLE] at hrad
    rw [hD, hvec, map_add, map_smul, hrad, zero_add]
    show _ = b • (Pi.single (radialCoord k i') 1 : ℕ → ℝ) + _ - _
    rw [← Pi.single_smul, smul_eq_mul, mul_one, add_sub_assoc]
    rfl

/-! ### Moved values over points of links -/

variable {Q : Type} {j : ℕ} {e pt : ℕ → ℝ} {r r' : Rep Q n j}

/-- The combinations of the vectors over a point of a link. -/
theorem IsOver.exists_boxComb (hβ : IsWalls i β) (h : IsOver (β.addRadial k) e r pt r')
    (a : Fin n → ℝ) :
    ∃ V, ((e, boxComb j r.vec a), (pt, V)) ∈ β.walls j ∧
      boxComb j r'.vec a = wallVector β V (boxComb j r.vec a) := by
  refine (hβ.addRadial k).exists_sum h.offset Finset.univ a fun d _ ↦ ?_
  unfold boxFrame
  by_cases hd : j ≤ (d : ℕ)
  · rw [if_pos hd, if_pos hd]
    exact h.vec _
  · rw [if_neg hd, if_neg hd]
    split_ifs
    · exact h.vec _
    · refine ⟨0, h.offset, ?_⟩
      show (0 : Ambient n) = 0 + boxCombₗ i.succ _ 0
      rw [map_zero, add_zero]

/-- **Moved values over points of links.**  A value over a point of a link at the height `a`
below the width moves to the value over the moved point, if the moves at the points of its walls
fix its radial vector. -/
theorem isOver_moveRep (hβ : IsWalls i β) (h : IsMovedAt β ψ D ε x)
    (hov : IsOver (β.addRadial k) e r pt r') (hr : ∀ d : Fin n, n - j ≤ d → r.vec d = 0) {a : ℝ}
    (ha : 0 ≤ a) (haε : a < ε)
    (hfix : 0 < j → ∀ j' : ℕ, ∀ w ∈ r'.walls j',
      D j' (w.2.1 + (pt + (Pi.single (radialCoord k i) a + x.1)), x.2)
        ((Pi.single (radialCoord k (j - 1)) 1, 0) : Ambient n) =
        (Pi.single (radialCoord k (j - 1)) 1, 0)) :
    IsOver ((moveRep k ψ D x β).addRadial k) e r ((ψ j (pt + x.1, x.2)).1 - (ψ i.succ x).1)
      (moveRep k ψ D (pt + (Pi.single (radialCoord k i) a + x.1), x.2) r') := by
  have hz : ∀ p : ℕ → ℝ, p + (Pi.single (radialCoord k i) a + x.1) =
      Pi.single (radialCoord k i) a + (p + x.1) := fun p ↦ by abel
  have hψD : ∀ j', ∀ w ∈ β.walls j',
      ψ j' (Pi.single (radialCoord k i) a + (w.2.1 + x.1), x.2) =
        (Pi.single (radialCoord k i) a + (ψ j' (w.2.1 + x.1, x.2)).1,
          (ψ j' (w.2.1 + x.1, x.2)).2) ∧
      D j' (Pi.single (radialCoord k i) a + (w.2.1 + x.1), x.2) = D j' (w.2.1 + x.1, x.2) :=
    fun j' w hw ↦ ⟨(h.product j' w hw).move_add a ha haε, (h.product j' w hw).map_add a ha haε⟩
  refine ⟨mem_moveRep_walls_iff.2 ⟨pt, 0, hov.offset, Prod.ext rfl ?_⟩, hov.frame, fun d ↦ ?_, ?_⟩
  · show (0 : ℕ → ℝ) = (D j (pt + x.1, x.2)
      ((0 : Ambient n) + boxCombₗ i.succ (withRadial k i.succ β.vec) 0) -
        boxCombₗ i.succ (withRadial k i.succ fun d ↦ D i.succ x (β.vec d)) 0).1
    simp
  · obtain ⟨V, hV, he⟩ := hov.vec d
    refine ⟨_, mem_moveRep_walls_iff.2 ⟨pt, V, hV, rfl⟩, ?_⟩
    show D j (pt + (Pi.single (radialCoord k i) a + x.1), x.2) (r'.vec d) = _
    rw [hz, (hψD j _ hV).2, he]
    exact h.map_wallVector hβ hV
  have hr' : ∀ d : Fin n, n - j ≤ d → r'.vec d = 0 := fun d hd ↦ by
    obtain ⟨V, hV, he⟩ := hov.vec d
    rw [hr d hd] at hV he
    obtain rfl := hβ.snd_eq_zero hV
    rw [he]
    show (0 : Ambient n) + boxCombₗ i.succ _ 0 = 0
    simp
  funext j'
  ext ⟨⟨e', U⟩, O⟩
  obtain ⟨Vb, hVb, hbox⟩ := hov.exists_boxComb hβ U.2
  set z : Ambient n := (pt + (Pi.single (radialCoord k i) a + x.1), x.2) with hzdef
  -- both sides see the moved points and vectors of the two walls
  have key : ∀ (p u pt₁ V₁ : ℕ → ℝ),
      ((e + p, (u, 0) + boxComb j r.vec U.2), (pt₁, V₁)) ∈ β.walls j' →
      ((e', U), (pt₁ - pt, V₁ - Vb)) ∈ r'.walls j' →
      ((ψ j' (pt₁ - pt + z.1, z.2)).1 - (ψ j z).1,
        (D j' (pt₁ - pt + z.1, z.2) (((V₁ - Vb, 0) : Ambient n) +
            boxComb j (withRadial k j r'.vec) U.2) -
          boxComb j (withRadial k j fun d ↦ D j z (r'.vec d)) U.2).1) =
      (((ψ j' (pt₁ + x.1, x.2)).1 - (ψ i.succ x).1) - ((ψ j (pt + x.1, x.2)).1 - (ψ i.succ x).1),
        (D j' (pt₁ + x.1, x.2) (wallVector β V₁ ((u, 0) + boxComb j r.vec U.2)) -
            boxComb i.succ (withRadial k i.succ fun d ↦ D i.succ x (β.vec d))
              ((u, 0) + boxComb j r.vec U.2).2).1 -
          (D j (pt + x.1, x.2) (wallVector β Vb (boxComb j r.vec U.2)) -
            boxComb i.succ (withRadial k i.succ fun d ↦ D i.succ x (β.vec d))
              (boxComb j r.vec U.2).2).1) := by
    intro p u pt₁ V₁ hw₁ hw'
    have h₁ : pt₁ - pt + z.1 = Pi.single (radialCoord k i) a + (pt₁ + x.1) := by
      simp only [hzdef]
      abel
    have h₀ : z = (Pi.single (radialCoord k i) a + (pt + x.1), x.2) := Prod.ext (hz pt) rfl
    have hb : ((u, (0 : Fin n → ℝ)) + boxComb j r.vec U.2).2 = (boxComb j r.vec U.2).2 := zero_add _
    refine Prod.ext ?_ ?_
    · show (ψ j' _).1 - (ψ j z).1 = _
      rw [h₁, h₀, (hψD j' _ hw₁).1, (hψD j _ hVb).1]
      simp [sub_sub_sub_cancel_right]
    · show (D j' _ _ - _).1 = _
      -- the radial vector of the point over the link cancels
      have hrad : (radialPart j U.2) • D j' (pt₁ - pt + z.1, z.2)
          ((Pi.single (radialCoord k (j - 1)) 1, 0) : Ambient n) =
          radialPart j U.2 • ((Pi.single (radialCoord k (j - 1)) 1, 0) : Ambient n) := by
        rcases Nat.eq_zero_or_pos j with hj | hj
        · simp [hj, radialPart]
        · rw [hfix hj j' _ hw']
      rw [boxComb_withRadial (v := fun d ↦ D j z (r'.vec d))
          (fun d hd ↦ by rw [hr' d hd, map_zero]), map_boxComb, boxComb_withRadial hr',
        ← add_assoc ((V₁ - Vb, 0) : Ambient n), map_add (D j' _) _ (_ • _), map_smul, hrad,
        add_sub_add_right_eq_sub, hbox, h₁, h₀, (hψD j' _ hw₁).2, (hψD j _ hVb).2]
      have hsum : ((V₁ - Vb, 0) : Ambient n) + wallVector β Vb (boxComb j r.vec U.2) =
          wallVector β V₁ ((u, 0) + boxComb j r.vec U.2) := by
        rw [wallVector, wallVector, hb, ← add_assoc]
        exact congrArg (· + _) (Prod.ext (sub_add_cancel _ _) (add_zero _))
      rw [hsum, hb, Prod.fst_sub, Prod.fst_sub, Prod.fst_sub]
      exact (sub_sub_sub_cancel_right _ _ _).symm
  constructor
  · rintro ⟨⟨⟨e₁, U₁⟩, pq, W⟩, hw', he⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (congrArg Prod.fst he : (e₁, U₁) = (e', U))
    obtain rfl := (congrArg Prod.snd he :)
    have hmem := hw'
    rw [hov.walls] at hmem
    obtain ⟨p, u, pt₀, V₀, pt₁, V₁, hr₁, h₀, h₁, ho⟩ := hmem
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (hβ.unique j _ h₀ _ hVb rfl)
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 ho
    exact ⟨p, u, _, _, _, _, hr₁, mem_moveRep_walls_iff.2 ⟨_, _, hVb, rfl⟩,
      mem_moveRep_walls_iff.2 ⟨_, _, h₁, rfl⟩, key p u pt₁ V₁ h₁ hw'⟩
  · rintro ⟨p, u, o₀, W₀, o₁, W₁, hr₁, h₀, h₁, ho⟩
    obtain ⟨pt₀, V₀, h₀', ho₀⟩ := mem_moveRep_walls_iff.1 h₀
    obtain ⟨pt₁, V₁, h₁', ho₁⟩ := mem_moveRep_walls_iff.1 h₁
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (hβ.unique j _ hVb _ h₀' rfl)
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 ho₀
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 ho₁
    have hmem : ((e', U), (pt₁ - pt, V₁ - Vb)) ∈ r'.walls j' := by
      rw [hov.walls]
      exact ⟨p, u, _, _, _, _, hr₁, hVb, h₁', rfl⟩
    exact ⟨((e', U), (pt₁ - pt, V₁ - Vb)), hmem,
      Prod.ext rfl ((key p u pt₁ V₁ h₁' hmem).trans (ho :).symm)⟩

end CobordismSingularities.Structured.Excision
