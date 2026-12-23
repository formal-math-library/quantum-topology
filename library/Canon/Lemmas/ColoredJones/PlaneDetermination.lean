/-
Determinations on the plane with an affine logarithm of the longitude.
-/
import Canon.ColoredJones.NonperturbativeRecursion
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Determinations on the plane

On the plane with `m = exp z` and `ℓ = exp (a z + b)` the point over `u` is `u` and the branch of
`log ℓ` is `a z + b`.
-/

noncomputable section

open Set Complex TopologicalRecursion
open scoped Real

namespace ColoredJones

/-- Every point of the plane is regular for `log exp`. -/
theorem mem_logRegularSet_exp_plane (z : ℂ) : z ∈ logRegularSet Complex.exp := by
  show AnalyticAt ℂ (Complex.exp ∘ (chartAt ℂ z).symm) (chartAt ℂ z z) ∧ _
  simp only [chartAt_self_eq, OpenPartialHomeomorph.refl_apply, OpenPartialHomeomorph.refl_symm,
    Function.comp_id, id_eq]
  exact ⟨analyticAt_cexp, Complex.exp_ne_zero _, by simp⟩

/-- The determination on the whole plane with `v = a z + b`. -/
def affineDetermination (a b : ℂ) :
    Determination Complex.exp (fun z => Complex.exp (a * z + b)) where
  sheet := univ
  isOpen_sheet := isOpen_univ
  isSimplyConnected_sheet := by
    have := (convex_univ : Convex ℝ (univ : Set ℂ)).contractibleSpace univ_nonempty
    rw [IsSimplyConnected]
    exact SimplyConnectedSpace.ofContractible _
  sheet_regular z _ := mem_logRegularSet_exp_plane z
  logL z := a * z + b
  continuousOn_logL := ((continuous_const.mul continuous_id).add continuous_const).continuousOn
  exp_logL _ _ := rfl
  range := univ
  isOpen_range := isOpen_univ
  isConnected_range := isConnected_univ
  point := id
  continuousOn_point := continuousOn_id
  point_mem u _ := ⟨mem_univ _, rfl⟩

/-- The same determination for the values of `u` near `0` only. -/
def affineDeterminationNearZero (a b : ℂ) :
    Determination Complex.exp (fun z => Complex.exp (a * z + b)) :=
  { affineDetermination a b with
    range := Metric.ball 0 1
    isOpen_range := Metric.isOpen_ball
    isConnected_range := (convex_ball _ _).isConnected ⟨0, Metric.mem_ball_self one_pos⟩
    continuousOn_point := continuousOn_id
    point_mem := fun _ _ => ⟨mem_univ _, rfl⟩ }

/-- The function whose `i/2` multiple has derivative `a u + b` and which vanishes at `iπ`. -/
def affinePotential (a b u : ℂ) : ℂ :=
  -I * (a * u ^ 2 + 2 * b * u - a * ((π : ℂ) * I) ^ 2 - 2 * b * ((π : ℂ) * I))

end ColoredJones

end
