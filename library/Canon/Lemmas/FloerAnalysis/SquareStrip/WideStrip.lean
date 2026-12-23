/-
Smooth functions on a wide strip as square integrable paths.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.StripTerms
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.StripWalls

/-!
# Operators on a wide strip

An operator `d/dt - i d/ds + S` on the strip `[0, 1] × ℝ` is continued to a wider strip, with walls
in the layers off `[0, 1] × ℝ`. We write it for smooth functions on the plane, and as an operator on
square integrable paths.

## Main definitions

* `FloerAnalysis.IsPlanePath f u`: the path `u` is given by the function `f` on the plane.
* `FloerAnalysis.IsStripTest α β a`: smooth functions that are real on the edges.
* `FloerAnalysis.wideOperator S m c`: the operator on the wide strip.
* `FloerAnalysis.pageStripTerm α β S`: the potential `S` as a term of operators on paths.
* `FloerAnalysis.HasBarriers`: walls with barriers.
* `FloerAnalysis.cutStrip η τ a`: functions that are cut off behind the edges.
-/

open MeasureTheory Set Complex
open scoped BoundedContinuousFunction ContDiff
open FurtherProofs.InstantonKnot (SquarePaths wallField)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FloerAnalysis

variable {d : ℕ} {α β : ℝ}

/-- The path `u` of functions on `[α, β]` is given by the function `f` on the plane. -/
def IsPlanePath (f : ℂ → EuclideanSpace ℂ (Fin d)) (u : SquarePaths (IntervalFunctions d α β)) :
    Prop :=
  ∀ᵐ t, u t =ᵐ[volume.restrict (Icc α β)] fun s => f ⟨s, t⟩

/-- Smooth functions on the plane with compact support that are real on the edges of the strip
`[α, β] × ℝ`. -/
structure IsStripTest (α β : ℝ) (a : ℂ → EuclideanSpace ℂ (Fin d)) : Prop where
  contDiff : ContDiff ℝ ∞ a
  hasCompactSupport : HasCompactSupport a
  left (t : ℝ) : conjVector d (a ⟨α, t⟩) = a ⟨α, t⟩
  right (t : ℝ) : conjVector d (a ⟨β, t⟩) = a ⟨β, t⟩

variable (S : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d))

/-- The term of order zero of the operator on the wide strip: the potential `S` on `[0, 1] × ℝ`, and
the walls with the coefficients `m` and `c`. -/
def wideField (m c : Fin d → ℝ × ℝ →ᵇ ℝ) (z : ℂ) :
    EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d) :=
  {z : ℂ | z.re ∈ Icc 0 1}.indicator (fun z => S (z.re, z.im)) z + wallField m c (z.re, z.im)

/-- **The operator on the wide strip**, for functions on the plane. -/
def wideOperator (m c : Fin d → ℝ × ℝ →ᵇ ℝ) (a : ℂ → EuclideanSpace ℂ (Fin d)) (z : ℂ) :
    EuclideanSpace ℂ (Fin d) :=
  fderiv ℝ a z I - I • fderiv ℝ a z 1 + wideField S m c z (a z)

/-- The size of the potential at one time, on the wide strip. -/
private theorem norm_comp_sliceTerm_le (t : ℝ) :
    ‖(changeInterval 0 1 α β : IntervalFunctions d 0 1 →L[ℝ] _) ∘L sliceTerm 0 1 S t ∘L
      changeInterval α β 0 1‖ ≤ ‖S‖ := by
  have h1 : ‖sliceTerm 0 1 S t‖ ≤ ‖S‖ :=
    norm_fibreMul_restrict_le (norm_nonneg S) fun s _ => S.norm_coe_le_norm (s, t)
  have h2 : ‖sliceTerm 0 1 S t ∘L (changeInterval α β 0 1 : IntervalFunctions d α β →L[ℝ] _)‖ ≤
      ‖S‖ * 1 := (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul h1 norm_changeInterval_le (norm_nonneg _) (norm_nonneg S))
  have h3 := (ContinuousLinearMap.opNorm_comp_le
    (changeInterval 0 1 α β : IntervalFunctions d 0 1 →L[ℝ] _) _).trans
      (mul_le_mul norm_changeInterval_le h2 (norm_nonneg _) zero_le_one)
  rwa [one_mul, mul_one] at h3

variable (α β) in
/-- The potential `S` on `[0, 1] × ℝ` as a term of operators on `[α, β] × ℝ`, where the mass of the
interval is taken off. -/
def pageStripTerm : ℝ →ᵇ IntervalFunctions d α β →L[ℝ] IntervalFunctions d α β :=
  .ofNormedAddCommGroup (fun t => changeInterval 0 1 α β ∘L sliceTerm 0 1 S t ∘L
      changeInterval α β 0 1 - intervalMass α β • .id ℝ (IntervalFunctions d α β))
    (by fun_prop) (‖S‖ + |intervalMass α β|) fun t =>
      (norm_sub_le _ _).trans (add_le_add (norm_comp_sliceTerm_le S t)
        ((norm_smul_le _ _).trans (mul_le_of_le_one_right (abs_nonneg _)
          ContinuousLinearMap.norm_id_le)))

theorem pageStripTerm_apply (t : ℝ) : pageStripTerm α β S t =
    changeInterval 0 1 α β ∘L sliceTerm 0 1 S t ∘L changeInterval α β 0 1 -
      intervalMass α β • .id ℝ (IntervalFunctions d α β) := rfl

/-- Behind the edges of the strip `[0, 1] × ℝ` the walls with the coefficients `m` have barriers of
height `h`. For the component `j` they are between `q j` and `q' j`, and they begin after `p j`. The
values at `false` belong to the left side, the values at `true` to the right side. -/
structure HasBarriers (r α β h : ℝ) (m c : Fin d → ℝ × ℝ →ᵇ ℝ) (p q q' : Fin d → Bool → ℝ) :
    Prop where
  left (j : Fin d) : α ≤ q' j false - r ∧ q' j false ≤ q j false ∧ q j false < p j false ∧
    p j false ≤ 0
  right (j : Fin d) : 1 ≤ p j true ∧ p j true < q j true ∧ q j true ≤ q' j true ∧
    q' j true + r ≤ β
  exists_left (j : Fin d) : ∃ w : ℝ → ℝ, Continuous w ∧ (∀ s, 1 ≤ w s) ∧
    h ≤ ∫ s in q' j false..q j false, w s ∧
    ∀ s ∈ Icc α (q j false), ∀ t, w s ≤ m j (s, t) ∧ c j (s, t) = 0
  exists_right (j : Fin d) : ∃ w : ℝ → ℝ, Continuous w ∧ (∀ s, 1 ≤ w s) ∧
    h ≤ ∫ s in q j true..q' j true, w s ∧
    ∀ s ∈ Icc (q j true) β, ∀ t, w s ≤ -m j (s, t) ∧ c j (s, t) = 0

/-- The function `a` on the plane, cut off by `τ`, and by functions `η j` of the real part, one for
each component. -/
def cutStrip (η : Fin d → ℝ → ℝ) (τ : ℂ → ℝ) (a : ℂ → EuclideanSpace ℂ (Fin d)) (z : ℂ) :
    EuclideanSpace ℂ (Fin d) :=
  .toLp 2 fun j => (η j z.re * τ z) • a z j

end FloerAnalysis
