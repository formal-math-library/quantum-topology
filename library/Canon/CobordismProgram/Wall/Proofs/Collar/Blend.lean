import Canon.CobordismProgram.Wall.Proofs.Collar.Germ
import Canon.CobordismLow.Structured.Proofs.Generic.Move
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Perturbations which keep a collar

In finitely many coordinates the move onto the wall along the collar sends `(x, t)` to `x` with
its first position zero and `t` with its last time lowered by `x₀²`.  A map blended near the wall
with its values there, without first position, is constant along the collar in a band around the
wall, so as a perturbation it keeps collars.  Away from a twice wider band it is the map itself.

## Main definitions

* `CobordismProgram.Collar.collarPoint`: the move onto the wall in finitely many coordinates.
* `CobordismProgram.Collar.flatten`: a vector without its first position.
* `CobordismProgram.Collar.collarCutoff a`, `collarBlend a`: the blend.

## Main results

* `CobordismProgram.Collar.collarBlend_of_abs_le`: near the wall the blend is constant along the
  collar.
* `CobordismProgram.Collar.contDiff_collarBlend`: blends of smooth spaces of maps are smooth.
-/

open Set Canon Canon.Bordism
open scoped ContDiff

noncomputable section

namespace CobordismProgram.Collar

variable {M n K : ℕ}

/-- The move of a point onto the wall along the collar, in finitely many coordinates. -/
def collarPoint (x : (Fin (M + 1) → ℝ) × (Fin (n + 1) → ℝ)) :
    (Fin (M + 1) → ℝ) × (Fin (n + 1) → ℝ) :=
  (Function.update x.1 0 0, Function.update x.2 (Fin.last n) (x.2 (Fin.last n) - x.1 0 ^ 2))

/-- A vector without its first position. -/
def flatten : ((Fin (M + 1) → ℝ) × (Fin (n + 1) → ℝ)) →ₗ[ℝ]
    ((Fin (M + 1) → ℝ) × (Fin (n + 1) → ℝ)) where
  toFun v := (Function.update v.1 0 0, v.2)
  map_add' v w := by
    refine Prod.ext ?_ rfl
    funext i
    rcases eq_or_ne i 0 with rfl | hi
    · simp
    · simp [hi]
  map_smul' r v := by
    refine Prod.ext ?_ rfl
    funext i
    rcases eq_or_ne i 0 with rfl | hi
    · simp
    · simp [hi]

/-- The cut-off of a band: one for first positions at most `a`, zero from twice that on. -/
def collarCutoff (a y : ℝ) : ℝ :=
  Real.smoothTransition (2 - y ^ 2 / a ^ 2)

/-- A map blended near the wall with its values on the wall. -/
def collarBlend (a : ℝ) :
    (((Fin (M + 1) → ℝ) × (Fin (n + 1) → ℝ)) → (Fin (M + 1) → ℝ) × (Fin (n + 1) → ℝ)) →ₗ[ℝ]
      (((Fin (M + 1) → ℝ) × (Fin (n + 1) → ℝ)) → (Fin (M + 1) → ℝ) × (Fin (n + 1) → ℝ)) where
  toFun g x := collarCutoff a (x.1 0) • flatten (g (collarPoint x)) +
    (1 - collarCutoff a (x.1 0)) • g x
  map_add' g h := by
    funext x
    simp only [Pi.add_apply, map_add, smul_add]
    abel
  map_smul' r g := by
    funext x
    simp only [Pi.smul_apply, map_smul, smul_add, RingHom.id_apply, smul_comm r]

/-- The move onto the wall in finitely many coordinates is the move onto the wall. -/
theorem collarShear_inclLinear (x : (Fin (M + 1) → ℝ) × (Fin (n + 1) → ℝ)) :
    collarShear n (inclLinear (n + 1) (M + 1) x) =
      inclLinear (n + 1) (M + 1) (collarPoint x) := by
  have hfst : ∀ (v : (Fin (M + 1) → ℝ) × (Fin (n + 1) → ℝ)) (i : ℕ),
      (inclLinear (n + 1) (M + 1) v).1 i = if h : i < M + 1 then v.1 ⟨i, h⟩ else 0 := fun v i ↦ by
    by_cases h : i ≤ M <;> simp [inclLinear, h]
  refine Prod.ext (funext fun i ↦ ?_) ?_
  · change Function.update (inclLinear (n + 1) (M + 1) x).1 0 0 i =
      (inclLinear (n + 1) (M + 1) (collarPoint x)).1 i
    rcases eq_or_ne i 0 with rfl | hi
    · simp [hfst, collarPoint]
    · rw [Function.update_of_ne hi, hfst, hfst]
      split_ifs with h
      · exact (Function.update_of_ne (fun e ↦ hi (congrArg Fin.val e)) _ _).symm
      · rfl
  · simp [collarShear, collarPoint, inclLinear]

/-- The band cut-off is one in the band. -/
theorem collarCutoff_of_abs_le {a y : ℝ} (h : |y| ≤ a) : collarCutoff a y = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have h₂ : y ^ 2 ≤ a ^ 2 := sq_le_sq' (by linarith [abs_le.1 h]) (le_of_abs_le h)
  have := div_le_one_of_le₀ h₂ (sq_nonneg a)
  linarith

/-- The band cut-off is zero away from the twice wider band. -/
theorem collarCutoff_of_le_abs {a y : ℝ} (ha : 0 < a) (h : 2 * a ≤ |y|) :
    collarCutoff a y = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have h₂ : 2 * a ^ 2 ≤ y ^ 2 := by
    rw [← sq_abs y]
    nlinarith
  have := (le_div_iff₀ (pow_pos ha 2)).2 h₂
  linarith

/-- Near the wall the blend takes the values on the wall, without first position. -/
theorem collarBlend_of_abs_le {a : ℝ}
    (g : ((Fin (M + 1) → ℝ) × (Fin (n + 1) → ℝ)) → (Fin (M + 1) → ℝ) × (Fin (n + 1) → ℝ))
    {x : (Fin (M + 1) → ℝ) × (Fin (n + 1) → ℝ)} (h : |x.1 0| ≤ a) :
    collarBlend a g x = flatten (g (collarPoint x)) := by
  simp [collarBlend, collarCutoff_of_abs_le h]

/-- The move onto the wall is smooth. -/
theorem contDiff_collarPoint :
    ContDiff ℝ ∞ (collarPoint : (Fin (M + 1) → ℝ) × (Fin (n + 1) → ℝ) → _) := by
  refine (contDiff_pi.2 fun i ↦ ?_).prodMk (contDiff_pi.2 fun j ↦ ?_)
  · rcases eq_or_ne i 0 with rfl | hi
    · simp only [Function.update_self]
      exact contDiff_const
    · simp only [Function.update_of_ne hi]
      exact ((contDiff_apply ℝ ℝ i).comp contDiff_fst)
  · rcases eq_or_ne j (Fin.last n) with rfl | hj
    · simp only [Function.update_self]
      exact ((contDiff_apply ℝ ℝ _).comp contDiff_snd).sub
        (((contDiff_apply ℝ ℝ _).comp contDiff_fst).pow 2)
    · simp only [Function.update_of_ne hj]
      exact ((contDiff_apply ℝ ℝ j).comp contDiff_snd)

/-- Blends of a smooth space of maps form a smooth space of maps. -/
theorem contDiff_collarBlend (a : ℝ)
    (ev : (Fin K → ℝ) →ₗ[ℝ] ((Fin (M + 1) → ℝ) × (Fin (n + 1) → ℝ)) →
      (Fin (M + 1) → ℝ) × (Fin (n + 1) → ℝ))
    (hev : ContDiff ℝ ∞
      fun z : (Fin K → ℝ) × ((Fin (M + 1) → ℝ) × (Fin (n + 1) → ℝ)) ↦ ev z.1 z.2) :
    ContDiff ℝ ∞ fun z : (Fin K → ℝ) × ((Fin (M + 1) → ℝ) × (Fin (n + 1) → ℝ)) ↦
      (collarBlend a ∘ₗ ev) z.1 z.2 := by
  have hc : ContDiff ℝ ∞ fun z : (Fin K → ℝ) × ((Fin (M + 1) → ℝ) × (Fin (n + 1) → ℝ)) ↦
      collarCutoff a (z.2.1 0) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub
      ((((contDiff_apply ℝ ℝ 0).comp (contDiff_fst.comp contDiff_snd)).pow 2).div_const _))
  exact (hc.smul ((flatten.toContinuousLinearMap.contDiff).comp
    (hev.comp (contDiff_fst.prodMk (contDiff_collarPoint.comp contDiff_snd))))).add
      ((contDiff_const.sub hc).smul hev)

end CobordismProgram.Collar
