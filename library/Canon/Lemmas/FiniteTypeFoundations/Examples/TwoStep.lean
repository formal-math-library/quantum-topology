/-
A filtered nilpotent group of class two, for tests of graded Lie rings.
-/
import Canon.GroupTheory.Congruence.Filtration
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Tactic.Ring

/-!
# A filtered group with a non-zero bracket

The set `ℤ² × ℤ` with the product twisted by the cocycle `(u, v) ↦ u₁ v₂` is a group of class
two.  With the congruences "equal in `ℤ²`" in degree `2` and equality beyond, its graded Lie
ring has `ℤ²` in degree `1`, `ℤ` in degree `2`, and the bracket is the determinant.
-/

noncomputable section

namespace FiniteTypeFoundations.TwoStep

/-- The elements `(u, t)` with `u` in `ℤ²` and `t` central. -/
@[ext] structure Elt where
  /-- The image in the abelianisation. -/
  base : ℤ × ℤ
  /-- The central coordinate. -/
  centre : ℤ

/-- The group law with the cocycle `u₁ v₂`. -/
instance : Group Elt where
  mul x y := ⟨x.base + y.base, x.centre + y.centre + x.base.1 * y.base.2⟩
  one := ⟨0, 0⟩
  inv x := ⟨-x.base, -x.centre + x.base.1 * x.base.2⟩
  mul_assoc x y z := Elt.ext (add_assoc _ _ _) <| by
    change x.centre + y.centre + x.base.1 * y.base.2 + z.centre +
        (x.base.1 + y.base.1) * z.base.2 =
      x.centre + (y.centre + z.centre + y.base.1 * z.base.2) +
        x.base.1 * (y.base.2 + z.base.2)
    ring
  one_mul x := Elt.ext (zero_add _) <| by
    change 0 + x.centre + 0 * x.base.2 = x.centre
    ring
  mul_one x := Elt.ext (add_zero _) <| by
    change x.centre + 0 + x.base.1 * 0 = x.centre
    ring
  inv_mul_cancel x := Elt.ext (neg_add_cancel _) <| by
    change -x.centre + x.base.1 * x.base.2 + x.centre + -x.base.1 * x.base.2 = 0
    ring

/-- The projection to `ℤ²`. -/
def toBase : Elt →* Multiplicative (ℤ × ℤ) where
  toFun x := Multiplicative.ofAdd x.base
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Everything in degree `1`, equality of projections in degree `2`, equality beyond. -/
def level (k : ℕ) : Con Elt :=
  if k ≤ 1 then ⊤ else if k = 2 then Con.ker toBase else ⊥

theorem level_two {x y : Elt} : level 2 x y ↔ x.base = y.base := by
  rw [level, if_neg (by omega), if_pos rfl, Con.ker_rel]
  exact Multiplicative.ofAdd.injective.eq_iff

theorem level_of_three_le {k : ℕ} (hk : 3 ≤ k) {x y : Elt} : level k x y ↔ x = y := by
  rw [level, if_neg (by omega), if_neg (by omega)]
  rfl

/-- An element that projects to `0` is central. -/
theorem comm_of_base_eq_zero {x : Elt} (h : x.base = 0) (y : Elt) : x * y = y * x := by
  refine Elt.ext (add_comm _ _) ?_
  change x.centre + y.centre + x.base.1 * y.base.2 = y.centre + x.centre + y.base.1 * x.base.2
  rw [h]
  simp only [Prod.fst_zero, Prod.snd_zero]
  ring

/-- The filtered group. -/
def filtration : CongruenceFiltration Elt where
  rel := level
  rel_zero := if_pos (Nat.zero_le 1)
  rel_antitone := antitone_nat_of_succ_le fun k => by
    unfold level
    split_ifs <;> first | exact le_rfl | exact le_top | exact bot_le | omega
  isUnit _ x := Group.isUnit x
  rel_mul_comm i j x y hx hy := by
    by_cases h : i + j = 0
    · have hi : i = 0 := by omega
      have hj : j = 0 := by omega
      subst hi hj
      exact level_two.2 (add_comm x.base y.base)
    · have hb : ∀ {l : ℕ} {z : Elt}, 2 ≤ l → level l z 1 → z.base = 0 := fun {l z} hl hz => by
        rcases hl.eq_or_lt with rfl | hl
        · exact level_two.1 hz
        · rw [(level_of_three_le hl).1 hz]
          rfl
      refine (level_of_three_le (by omega)).2 ?_
      rcases Nat.eq_zero_or_pos i with hi | hi
      · exact (comm_of_base_eq_zero (hb (by omega) hy) x).symm
      · exact comm_of_base_eq_zero (hb (by omega) hx) y

/-- The generator `(1, 0)`. -/
def gen₁ : Elt := ⟨(1, 0), 0⟩

/-- The generator `(0, 1)`. -/
def gen₂ : Elt := ⟨(0, 1), 0⟩

/-- The generator of the centre. -/
def genCentre : Elt := ⟨0, 1⟩

theorem rel_one (x : Elt) : filtration.rel ((1 : ℕ+) : ℕ) x 1 := by
  change level 1 x 1
  rw [level, if_pos le_rfl]
  trivial

theorem rel_two_genCentre : filtration.rel ((2 : ℕ+) : ℕ) genCentre 1 :=
  level_two.2 rfl

theorem commutator_gen : genCentre * (gen₂ * gen₁) = gen₁ * gen₂ :=
  Elt.ext (by decide) (by decide)

end FiniteTypeFoundations.TwoStep

end
