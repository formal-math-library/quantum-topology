/-
A homeomorphism of the cube which fixes its boundary and moves its middle.
-/
import Canon.Lemmas.FiniteTypeFoundations.BottomTopTangle.Trivial

/-!
# The cube pushed aside

Moving every point along the second axis by an amount vanishing on the boundary gives a
homeomorphism of the cube relative to the boundary which moves the unknotted components.

## Main results

* `FiniteTypeFoundations.exists_pushAside`.
-/

open Set Topology Metric

noncomputable section

namespace FiniteTypeFoundations

/-- The cube pushed aside along the second axis, the boundary kept. -/
def pushAsidePoint (q : Space) : Space :=
  !₂[q 0, q 1 + (1 - q 0 ^ 2) * (1 - q 2 ^ 2) / 4 * (1 - q 1 ^ 2), q 2]

theorem pushAside_amount {q : Space} (hq : q ∈ standardCube) :
    (1 - q 0 ^ 2) * (1 - q 2 ^ 2) / 4 ∈ Icc (0 : ℝ) (1 / 4) := by
  obtain ⟨h0, -, h2⟩ := hq
  have a := (sq_le_one_iff_abs_le_one (q 0)).2 h0
  have b := (sq_le_one_iff_abs_le_one (q 2)).2 h2
  exact ⟨by have := mul_nonneg (sub_nonneg.2 a) (sub_nonneg.2 b); linarith,
    by nlinarith [sq_nonneg (q 0), sq_nonneg (q 2)]⟩

/-- The homeomorphism of the cube pushing it aside. -/
theorem exists_pushAside : ∃ h : ↥standardCube ≃ₜ ↥standardCube,
    (∀ q, (h q : Space) = pushAsidePoint q) ∧ ∀ p, h (cubeParam p) = cubeParam p := by
  have hmem : ∀ q : ↥standardCube, pushAsidePoint q ∈ standardCube := fun q => by
    obtain ⟨h0, h1⟩ := pushAside_amount q.2
    have hy := abs_le.1 q.2.2.1
    refine ⟨by simpa [pushAsidePoint] using q.2.1, ?_, by simpa [pushAsidePoint] using q.2.2.2⟩
    simp only [pushAsidePoint, PiLp.toLp_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [abs_le]
    have ha := mul_nonneg (mul_nonneg h0 (sub_nonneg.2 hy.2)) (by linarith : (0 : ℝ) ≤ 1 + (q : Space) 1)
    have hb := mul_le_mul_of_nonneg_right h1 (mul_nonneg (sub_nonneg.2 hy.2) (by linarith : (0 : ℝ) ≤ 1 + (q : Space) 1))
    constructor <;> nlinarith [mul_nonneg (sub_nonneg.2 hy.2) (by linarith : (0 : ℝ) ≤ 2 - (q : Space) 1)]
  let f : ↥standardCube → ↥standardCube := fun q => ⟨_, hmem q⟩
  have hinj : Function.Injective f := fun p q e => by
    have e' : pushAsidePoint p = pushAsidePoint q := congrArg Subtype.val e
    have e0 := congrArg (fun x : Space => x 0) e'
    have e1 := congrArg (fun x : Space => x 1) e'
    have e2 := congrArg (fun x : Space => x 2) e'
    simp [pushAsidePoint] at e0 e1 e2
    obtain ⟨h0, h1⟩ := pushAside_amount q.2
    have hp := abs_le.1 p.2.2.1
    have hq := abs_le.1 q.2.2.1
    rw [e0, e2] at e1
    have : (p : Space) 1 = (q : Space) 1 := by
      generalize (1 - (q : Space) 0 ^ 2) * (1 - (q : Space) 2 ^ 2) / 4 = a at h0 h1 e1
      have key : ((p : Space) 1 - (q : Space) 1) * (1 - a * ((p : Space) 1 + (q : Space) 1)) = 0 := by
        linear_combination e1
      have hpos : 0 < 1 - a * ((p : Space) 1 + (q : Space) 1) := by
        nlinarith [mul_nonneg h0 (by linarith : (0 : ℝ) ≤ 2 - ((p : Space) 1 + (q : Space) 1))]
      exact sub_eq_zero.1 ((mul_eq_zero.1 key).resolve_right hpos.ne')
    exact Subtype.ext (PiLp.ext fun i => by fin_cases i <;> assumption)
  have hsurj : Function.Surjective f := fun q => by
    obtain ⟨y, hy, e⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1)
      (f := fun y => y + (1 - (q : Space) 0 ^ 2) * (1 - (q : Space) 2 ^ 2) / 4 * (1 - y ^ 2))
      (by fun_prop) (show (q : Space) 1 ∈ Icc _ _ by
        norm_num; exact abs_le.1 q.2.2.1)
    refine ⟨⟨!₂[(q : Space) 0, y, (q : Space) 2], by simpa using q.2.1, by simpa using abs_le.2 hy,
      by simpa using q.2.2.2⟩, Subtype.ext (PiLp.ext fun i => ?_)⟩
    fin_cases i <;> simp [f, pushAsidePoint] <;> exact e
  have hc : Continuous f :=
    Continuous.subtype_mk (by unfold pushAsidePoint; fun_prop) _
  refine ⟨hc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hinj, hsurj⟩), fun q => rfl,
    fun p => Subtype.ext (PiLp.ext fun i => ?_)⟩
  obtain ⟨-, hp⟩ := mem_modelSurface_zero.1 p.2
  fin_cases i
  · rfl
  · show (p : Space) 1 + _ = (p : Space) 1
    have hm := (mem_modelSurface_zero.1 p.2).1
    have e : |(p : Space) 0| = 1 ∨ |(p : Space) 1| = 1 ∨ |(p : Space) 2| = 1 := by
      by_contra hne
      push Not at hne
      exact hp ⟨lt_of_le_of_ne hm.1 hne.1, lt_of_le_of_ne hm.2.1 hne.2.1,
        lt_of_le_of_ne hm.2.2 hne.2.2⟩
    rcases e with h | h | h <;>
      simp [cubeParam, inclusion,
        (sq_abs _).symm.trans ((congrArg (· ^ 2) h).trans (one_pow 2))]
  · rfl

end FiniteTypeFoundations

end
