import Canon.AlgebraicTopology.StableHomotopy.Smash
import Canon.Other.Proofs.Lemmas.StableHomotopy.CubeSymmetry
import Mathlib.Topology.CompactOpen

/-!
# The quarter turn of a square of coordinates

The homotopy that exchanges a suspension coordinate with a loop coordinate: turn the square of the
two coordinates of the source through a growing angle and the two coordinates of the target back.
At a quarter turn the two sign changes cancel.

## Main definitions

* `CobordismProgram.SphereGamma.turn`, `turnBack`: the growing turn and its inverse.
* `CobordismProgram.SphereGamma.suspended`: the spectrum `E ∧ S¹`.
* `CobordismProgram.SphereGamma.turnValue`: the target's share of the homotopy.
-/

open CategoryTheory
open scoped unitInterval Topology

namespace CobordismProgram.SphereGamma

open Canon.StableHomotopy (squareTurn continuous_squareTurn max_abs_squareTurn squareTurn_zero
  squareTurn_quarter)

/-- A turn by an angle is undone by the opposite one. -/
theorem squareTurn_neg_squareTurn (θ u v : ℝ) :
    squareTurn (-θ) (squareTurn θ u v).1 (squareTurn θ u v).2 = (u, v) := by
  by_cases h : u = 0 ∧ v = 0
  · simp [squareTurn, h.1, h.2]
  · set u' := Real.cos θ * u - Real.sin θ * v with hu'
    set v' := Real.sin θ * u + Real.cos θ * v with hv'
    have h₁ : Real.cos θ * u' + Real.sin θ * v' = u := by
      linear_combination u * Real.sin_sq_add_cos_sq θ
    have h₂ : -(Real.sin θ) * u' + Real.cos θ * v' = v := by
      linear_combination v * Real.sin_sq_add_cos_sq θ
    have hM : 0 < max |u| |v| := by
      rcases not_and_or.1 h with hu | hv
      exacts [lt_max_of_lt_left (abs_pos.2 hu), lt_max_of_lt_right (abs_pos.2 hv)]
    have hN : 0 < max |u'| |v'| := by
      by_contra hle
      simp only [not_lt, max_le_iff, abs_nonpos_iff] at hle
      exact h ⟨by rw [← h₁, hle.1, hle.2]; ring, by rw [← h₂, hle.1, hle.2]; ring⟩
    have hk := max_abs_squareTurn θ u v
    simp only [squareTurn, Real.cos_neg, Real.sin_neg] at hk ⊢
    rw [hk]
    set k := max |u| |v| / max |u'| |v'| with hk'
    have hkpos : 0 < k := div_pos hM hN
    have e₁ : Real.cos θ * (k * u') - -Real.sin θ * (k * v') = k * u := by
      linear_combination k * h₁
    have e₂ : -Real.sin θ * (k * u') + Real.cos θ * (k * v') = k * v := by
      linear_combination k * h₂
    rw [e₁, e₂, abs_mul, abs_mul, abs_of_pos hkpos, ← mul_max_of_nonneg _ _ hkpos.le]
    refine Prod.ext ?_ ?_ <;> field_simp

/-- A point of the unit square in centred coordinates, turned. -/
noncomputable def turnSquare (θ : ℝ) (a : I × I) : I × I :=
  (Set.projIcc 0 1 zero_le_one (((squareTurn θ (2 * a.1 - 1) (2 * a.2 - 1)).1 + 1) / 2),
    Set.projIcc 0 1 zero_le_one (((squareTurn θ (2 * a.1 - 1) (2 * a.2 - 1)).2 + 1) / 2))

/-- The turn of the square is jointly continuous. -/
theorem continuous_turnSquare : Continuous fun p : ℝ × (I × I) => turnSquare p.1 p.2 := by
  have h : Continuous fun p : ℝ × (I × I) =>
      squareTurn p.1 (2 * (p.2.1 : ℝ) - 1) (2 * (p.2.2 : ℝ) - 1) :=
    continuous_squareTurn.comp (f := fun p : ℝ × (I × I) =>
      (p.1, 2 * (p.2.1 : ℝ) - 1, 2 * (p.2.2 : ℝ) - 1)) (by fun_prop)
  exact (continuous_projIcc.comp ((h.fst.add continuous_const).div_const 2)).prodMk
    (continuous_projIcc.comp ((h.snd.add continuous_const).div_const 2))

/-- A coordinate of the unit interval in centred coordinates has absolute value at most one. -/
theorem abs_centred_le (a : I) : |2 * (a : ℝ) - 1| ≤ 1 :=
  abs_le.2 ⟨by linarith [a.2.1], by linarith [a.2.2]⟩

/-- The turned coordinates, read without clipping. -/
theorem coe_turnSquare (θ : ℝ) (a : I × I) :
    ((turnSquare θ a).1 : ℝ) = ((squareTurn θ (2 * a.1 - 1) (2 * a.2 - 1)).1 + 1) / 2 ∧
      ((turnSquare θ a).2 : ℝ) = ((squareTurn θ (2 * a.1 - 1) (2 * a.2 - 1)).2 + 1) / 2 := by
  have h := max_abs_squareTurn θ (2 * (a.1 : ℝ) - 1) (2 * a.2 - 1)
  have hb : max |2 * (a.1 : ℝ) - 1| |2 * (a.2 : ℝ) - 1| ≤ 1 :=
    max_le (abs_centred_le _) (abs_centred_le _)
  rw [← h, max_le_iff, abs_le, abs_le] at hb
  constructor <;>
  · simp only [turnSquare]
    rw [Set.projIcc_of_mem]
    constructor <;> linarith [hb.1.1, hb.1.2, hb.2.1, hb.2.2]

/-- Turning back undoes the turn. -/
theorem turnSquare_neg_turnSquare (θ : ℝ) (a : I × I) :
    turnSquare (-θ) (turnSquare θ a) = a := by
  obtain ⟨h₁, h₂⟩ := coe_turnSquare θ a
  obtain ⟨g₁, g₂⟩ := coe_turnSquare (-θ) (turnSquare θ a)
  have e₁ : 2 * ((turnSquare θ a).1 : ℝ) - 1 =
      (squareTurn θ (2 * a.1 - 1) (2 * a.2 - 1)).1 := by rw [h₁]; ring
  have e₂ : 2 * ((turnSquare θ a).2 : ℝ) - 1 =
      (squareTurn θ (2 * a.1 - 1) (2 * a.2 - 1)).2 := by rw [h₂]; ring
  rw [e₁, e₂, squareTurn_neg_squareTurn] at g₁ g₂
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · rw [g₁]; ring
  · rw [g₂]; ring

/-- A point of the square on its boundary. -/
def OnEdge (a : I × I) : Prop :=
  (a.1 = 0 ∨ a.1 = 1) ∨ a.2 = 0 ∨ a.2 = 1

/-- A coordinate is at an end exactly when its centred absolute value is one. -/
theorem eq_zero_or_one_iff (a : I) : (a = 0 ∨ a = 1) ↔ |2 * (a : ℝ) - 1| = 1 := by
  constructor
  · rintro (rfl | rfl) <;> norm_num
  · intro h
    rcases abs_eq zero_le_one |>.1 h with h | h
    · exact Or.inr (Subtype.ext (by simpa using (by linarith : (a : ℝ) = 1)))
    · exact Or.inl (Subtype.ext (by simpa using (by linarith : (a : ℝ) = 0)))

/-- The boundary of the square in centred coordinates. -/
theorem onEdge_iff (a : I × I) :
    OnEdge a ↔ max |2 * (a.1 : ℝ) - 1| |2 * (a.2 : ℝ) - 1| = 1 := by
  rw [OnEdge, eq_zero_or_one_iff, eq_zero_or_one_iff]
  constructor
  · rintro (h | h)
    · rw [h, max_eq_left (abs_centred_le _)]
    · rw [h, max_eq_right (abs_centred_le _)]
  · intro h
    rcases max_choice |2 * (a.1 : ℝ) - 1| |2 * (a.2 : ℝ) - 1| with e | e <;> rw [e] at h
    exacts [Or.inl h, Or.inr h]

/-- Turns keep the boundary of the square. -/
theorem onEdge_turnSquare (θ : ℝ) {a : I × I} (h : OnEdge a) : OnEdge (turnSquare θ a) := by
  obtain ⟨h₁, h₂⟩ := coe_turnSquare θ a
  rw [onEdge_iff] at h ⊢
  rw [h₁, h₂]
  convert (max_abs_squareTurn θ (2 * (a.1 : ℝ) - 1) (2 * a.2 - 1)).trans h using 3 <;> ring

/-- The turn through the angle `s · π / 2`. -/
noncomputable def turn : C(I × (I × I), I × I) :=
  ⟨fun r => turnSquare ((r.1 : ℝ) * (Real.pi / 2)) r.2,
    continuous_turnSquare.comp (f := fun r : I × (I × I) => ((r.1 : ℝ) * (Real.pi / 2), r.2))
      (by fun_prop)⟩

/-- The inverse of `turn`. -/
noncomputable def turnBack : C(I × (I × I), I × I) :=
  ⟨fun r => turnSquare (-((r.1 : ℝ) * (Real.pi / 2))) r.2,
    continuous_turnSquare.comp (f := fun r : I × (I × I) => (-((r.1 : ℝ) * (Real.pi / 2)), r.2))
      (by fun_prop)⟩

/-- Turning back undoes the turn. -/
theorem turnBack_turn (s : I) (a : I × I) : turnBack (s, turn (s, a)) = a :=
  turnSquare_neg_turnSquare _ a

/-- The turn keeps the edges. -/
theorem onEdge_turn (s : I) {a : I × I} (h : OnEdge a) : OnEdge (turn (s, a)) :=
  onEdge_turnSquare _ h

/-- Turning back keeps the edges. -/
theorem onEdge_turnBack (s : I) {a : I × I} (h : OnEdge a) : OnEdge (turnBack (s, a)) :=
  onEdge_turnSquare _ h

/-- The turn starts at the identity. -/
theorem turn_zero (a : I × I) : turn (0, a) = a := by
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_) <;>
    simp [turn, turnSquare, squareTurn_zero, Set.projIcc_of_mem _ a.1.2,
      Set.projIcc_of_mem _ a.2.2]

/-- A quarter turn sends `(t, u)` to `(1 - u, t)`. -/
theorem turn_one (t u : I) : turn (1, (t, u)) = (σ u, t) := by
  obtain ⟨h₁, h₂⟩ := coe_turnSquare (Real.pi / 2) (t, u)
  rw [squareTurn_quarter] at h₁ h₂
  have e : turn (1, (t, u)) = turnSquare (Real.pi / 2) (t, u) := by simp [turn]
  rw [e]
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · rw [h₁, unitInterval.coe_symm_eq]; ring
  · rw [h₂]; ring

/-- Turning back starts at the identity. -/
theorem turnBack_zero (a : I × I) : turnBack (0, a) = a := by
  conv_lhs => rw [← turn_zero a]
  exact turnBack_turn 0 a

/-- A quarter turn back sends `(1 - u, t)` to `(t, u)`. -/
theorem turnBack_one (a v : I) : turnBack (1, (a, v)) = (v, σ a) := by
  have h := turnBack_turn 1 (v, σ a)
  rwa [turn_one, unitInterval.symm_symm] at h

open SequentialSpectrum

variable (E : SequentialSpectrum.{0})

/-- The spectrum `E ∧ S¹`, the circle being the interval with its ends collapsed. -/
abbrev suspended : SequentialSpectrum.{0} :=
  E.smashPair I ({0, 1} : Set I) 0

/-- The class of a pair in a level of `E ∧ S¹`. -/
abbrev suspendedMk (n : ℕ) (x : E.space n) (u : I) : (suspended E).space n :=
  Quot.mk _ (x, u)

/-- The class of a point and a coordinate is continuous in both. -/
theorem continuous_suspendedMk (n : ℕ) :
    Continuous fun r : E.space n × I => suspendedMk E n r.1 r.2 :=
  continuous_quot_mk

/-- The class over the base point is the base point. -/
theorem suspendedMk_base (n : ℕ) (u : I) :
    suspendedMk E n (E.base n) u = (suspended E).base n :=
  E.smashSpace_eq_base 0 (Or.inl rfl)

/-- The class at an end of the interval is the base point. -/
theorem suspendedMk_end (n : ℕ) (x : E.space n) {u : I} (h : u = 0 ∨ u = 1) :
    suspendedMk E n x u = (suspended E).base n :=
  E.smashSpace_eq_base 0 (Or.inr h)

/-- A suspension whose two new coordinates are on the boundary of the square is the base point. -/
theorem suspendedMk_structMap_of_onEdge (n : ℕ) (x : E.space n) {a : I × I} (h : OnEdge a) :
    suspendedMk E (n + 1) (E.structMap n (a.1, x)) a.2 = (suspended E).base (n + 1) := by
  rcases h with h | h
  · rcases h with h | h <;> rw [h]
    exacts [by rw [E.structMap_zero, suspendedMk_base], by rw [E.structMap_one, suspendedMk_base]]
  · exact suspendedMk_end E _ _ h

/-- The target's share of the exchange: suspend along the turned back pair of coordinates. -/
noncomputable def turnValue (n : ℕ) :
    C((I × I) × (suspended E).space n, (suspended E).space (n + 1)) :=
  ⟨fun r => Quot.lift
      (fun q : E.space n × I =>
        suspendedMk E (n + 1) (E.structMap n ((turnBack (r.1.1, (r.1.2, q.2))).1, q.1))
          (turnBack (r.1.1, (r.1.2, q.2))).2)
      (fun q q' hq => by
        have key : ∀ q : E.space n × I, E.IsCollapsed I ({0, 1} : Set I) n q →
            suspendedMk E (n + 1) (E.structMap n ((turnBack (r.1.1, (r.1.2, q.2))).1, q.1))
              (turnBack (r.1.1, (r.1.2, q.2))).2 = (suspended E).base (n + 1) := by
          rintro ⟨x, v⟩ (rfl | hv)
          · rw [E.structMap_base, suspendedMk_base]
          · exact suspendedMk_structMap_of_onEdge E n x (onEdge_turnBack _ (Or.inr hv))
        exact (key q hq.1).trans (key q' hq.2).symm) r.2,
    isQuotientMap_quot_mk.continuous_lift_prod_right ((continuous_suspendedMk E (n + 1)).comp
      (f := fun r : (I × I) × (E.space n × I) =>
        (E.structMap n ((turnBack (r.1.1, (r.1.2, r.2.2))).1, r.2.1),
          (turnBack (r.1.1, (r.1.2, r.2.2))).2)) (by
        have hb : Continuous fun r : (I × I) × (E.space n × I) =>
            turnBack (r.1.1, (r.1.2, r.2.2)) :=
          (map_continuous turnBack).comp (f := fun r : (I × I) × (E.space n × I) =>
            (r.1.1, (r.1.2, r.2.2))) (by fun_prop)
        exact ((map_continuous (E.structMap n)).comp
          (hb.fst.prodMk (continuous_fst.comp continuous_snd))).prodMk hb.snd))⟩

/-- The turned value on a represented point. -/
@[simp]
theorem turnValue_mk (n : ℕ) (s a : I) (x : E.space n) (v : I) :
    turnValue E n ((s, a), suspendedMk E n x v) =
      suspendedMk E (n + 1) (E.structMap n ((turnBack (s, (a, v))).1, x))
        (turnBack (s, (a, v))).2 :=
  rfl

end CobordismProgram.SphereGamma
