/-
The cocycle of turns of a map to the circle.
-/
import Canon.Lemmas.EulerStructure.DifferenceClass.SphereCocycle
import Canon.Lemmas.Checks.Manifold3.CollarChain
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# The cocycle of turns

A map to the circle has on every singular edge an integral number of turns, once the arguments of
its ends are taken off.

## Main results

* `Checks.SurfaceDuality.factorCochain_eq`: the turns read on a lift to the line.
* `Checks.SurfaceDuality.singularCoboundary_factorCochain`: the turns are a cocycle.
* `Checks.SurfaceDuality.factorCochain_eq_singularCoboundary_side`: the turns in the collar of a
  surface on which the map passes through `-1`.
-/

open AlgebraicTopology Set Topology SingularSimplex SpinorCocycle CategoryTheory Simplicial Opposite
open scoped Real

noncomputable section

namespace Checks.SurfaceDuality

variable {X : Type} [TopologicalSpace X]

/-- The turns of a map to the circle on an edge are read on any lift to the line. -/
theorem factorCochain_eq (f : C(X, Circle)) {σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌}
    {F : stdSimplex ℝ (Fin 2) → ℝ} (hF : Continuous F)
    (h : ∀ t, Circle.exp (F t) = f (toMap σ t)) {k : ℤ}
    (hk : F (stdSimplex.vertex 1) - F (stdSimplex.vertex 0) =
      Complex.arg (f (toMap σ (stdSimplex.vertex 1))) -
        Complex.arg (f (toMap σ (stdSimplex.vertex 0))) + k * (2 * π)) :
    factorCochain (fun y => (f y : ℂ)) σ = k := by
  have : PreconnectedSpace (stdSimplex ℝ (Fin 2)) :=
    Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin 2)).isPreconnected
  have hf : Continuous ((fun y => (f y : ℂ)) ∘ toMap σ) :=
    continuous_subtype_val.comp (f.continuous.comp (toMap σ).continuous)
  have he : ∀ t, Complex.exp ((F t : ℂ) * Complex.I) = ((fun y => (f y : ℂ)) ∘ toMap σ) t :=
    fun t => by
      rw [← Circle.coe_exp, h]
      rfl
  apply Int.cast_injective (α := ℝ)
  rw [cast_factorCochain hf fun t => Circle.coe_ne_zero _, logTurn_eq (by fun_prop) he]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
    Complex.I_re, mul_zero, add_zero, hk]
  have := Real.pi_ne_zero
  field_simp
  ring

/-- A map of a standard simplex to the circle lifts to the line. -/
theorem exists_lift {n : ℕ} (f : C(stdSimplex ℝ (Fin (n + 1)), Circle)) :
    ∃ F : stdSimplex ℝ (Fin (n + 1)) → ℝ, Continuous F ∧ ∀ t, Circle.exp (F t) = f t := by
  obtain ⟨l, hl, hle⟩ := exists_log (n := n) (f := fun t => (f t : ℂ))
    (continuous_subtype_val.comp f.continuous) fun t => Circle.coe_ne_zero _
  refine ⟨fun t => (l t).im, Complex.continuous_im.comp hl, fun t => Subtype.ext ?_⟩
  have hn : (l t).re = 0 := by
    have := congrArg (fun z : ℂ => ‖z‖) (hle t)
    simpa [Complex.norm_exp, Circle.norm_coe, Real.exp_eq_one_iff] using this
  rw [← hle t, Circle.coe_exp]
  congr 1
  exact Complex.ext (by simpa using hn.symm) (by simp)

/-- The turns of a map to the circle are a cocycle. -/
theorem singularCoboundary_factorCochain (f : C(X, Circle)) :
    singularCoboundary ℤ X ℤ 1 (factorCochain fun y => (f y : ℂ)) = 0 := by
  funext σ
  obtain ⟨F, hF, hFe⟩ := exists_lift (f.comp (toMap σ))
  have hk : ∀ i : Fin 3, ∃ k : ℤ, F (stdSimplex.vertex i) =
      Complex.arg (f (toMap σ (stdSimplex.vertex i))) + k * (2 * π) := fun i => by
    have h := (hFe (stdSimplex.vertex i)).trans (Circle.exp_arg _).symm
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h
    exact ⟨k, hk⟩
  choose k hk using hk
  have hv : ∀ (i : Fin 3) (m : Fin 2),
      stdFace i (stdSimplex.vertex m) = stdSimplex.vertex (i.succAbove m) :=
    fun i m => stdSimplex.map_vertex _ _
  have key : ∀ i : Fin 3, factorCochain (fun y => (f y : ℂ))
      ((TopCat.toSSet.obj (TopCat.of X)).δ i σ) = k (i.succAbove 1) - k (i.succAbove 0) := by
    intro i
    refine factorCochain_eq f (F := F ∘ stdFace i) (hF.comp (stdFace i).continuous) (fun t => ?_) ?_
    · rw [toMap_δ_eq]
      exact hFe _
    · simp only [Function.comp_apply, toMap_δ_eq, ContinuousMap.comp_apply, hv, hk]
      push_cast
      ring
  show ∑ i : Fin 3, ((-1) ^ (i : ℕ) : ℤ) • factorCochain (fun y => (f y : ℂ))
    ((TopCat.toSSet.obj (TopCat.of X)).δ i σ) = 0
  simp only [key, Fin.sum_univ_three, smul_eq_mul,
    show (0 : Fin 3).succAbove 0 = 1 by decide, show (0 : Fin 3).succAbove 1 = 2 by decide,
    show (1 : Fin 3).succAbove 0 = 0 by decide, show (1 : Fin 3).succAbove 1 = 2 by decide,
    show (2 : Fin 3).succAbove 0 = 0 by decide, show (2 : Fin 3).succAbove 1 = 1 by decide,
    Fin.val_zero, Fin.val_one, Fin.val_two]
  ring

/-- There are no turns on the edges on which the map to the circle avoids `-1`. -/
theorem factorCochain_eq_zero (f : C(X, Circle)) {σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌}
    (h : ∀ t, f (toMap σ t) ≠ Circle.exp π) : factorCochain (fun y => (f y : ℂ)) σ = 0 := by
  refine factorCochain_eq f (F := fun t => Complex.arg (f (toMap σ t)))
    (continuous_iff_continuousAt.2 fun t => ?_) (fun t => Circle.exp_arg _) (by simp)
  have hs : ((f (toMap σ t) : Circle) : ℂ) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff_arg.2 ⟨fun ha => h t (by rw [← ha, Circle.exp_arg]),
      Circle.coe_ne_zero _⟩
  exact (Complex.continuousAt_arg hs).comp
    (f := fun t => ((f (toMap σ t) : Circle) : ℂ)) (by fun_prop)

/-- In the collar of a surface on which the map to the circle passes through `-1` the turns are the
passages from below to above. -/
theorem factorCochain_eq_singularCoboundary_side {S : Type} [TopologicalSpace S]
    (f : C(S × ℝ, Circle)) (hf : ∀ s r, f (s, r) = Circle.exp (π + 2 * Real.arctan r)) :
    factorCochain (fun y => (f y : ℂ)) = singularCoboundary ℤ (S × ℝ) ℤ 0 (side S) := by
  have harg : ∀ p : S × ℝ, Complex.arg (f p) =
      π + 2 * Real.arctan p.2 - (if 0 < p.2 then 1 else 0 : ℤ) * (2 * π) := fun p => by
    rw [show f p = _ from hf p.1 p.2]
    have h1 := Real.neg_pi_div_two_lt_arctan p.2
    have h2 := Real.arctan_lt_pi_div_two p.2
    split_ifs with h
    · have h3 := Real.arctan_pos.2 h
      rw [show π + 2 * Real.arctan p.2 = (2 * Real.arctan p.2 - π) + 2 * π by ring, Circle.exp_add,
        Circle.exp_two_pi, mul_one, Circle.arg_exp (by linarith) (by linarith)]
      push_cast
      ring
    · have h3 : Real.arctan p.2 ≤ 0 := not_lt.1 fun h' => h (Real.arctan_pos.1 h')
      rw [Circle.arg_exp (by linarith) (by linarith)]
      simp
  funext σ
  have hv : ∀ i : Fin 2, side S ((TopCat.toSSet.obj (TopCat.of (S × ℝ))).δ i σ) =
      if 0 < (toMap σ (stdSimplex.vertex (i.succAbove 0))).2 then 1 else 0 := fun i => by
    rw [side, toMap_δ_eq, ContinuousMap.comp_apply,
      show stdFace i (stdSimplex.vertex 0) = stdSimplex.vertex (i.succAbove 0) from
        stdSimplex.map_vertex _ _]
  refine factorCochain_eq f (F := fun t => π + 2 * Real.arctan (toMap σ t).2) (by fun_prop)
    (fun t => (hf _ _).symm) ?_
  rw [singularCoboundary_apply_eq_sum, Fin.sum_univ_two, hv, hv, harg, harg]
  simp only [show (0 : Fin 2).succAbove 0 = 1 by decide, show (1 : Fin 2).succAbove 0 = 0 by decide]
  generalize (if 0 < (toMap σ (stdSimplex.vertex 0)).2 then 1 else 0 : ℤ) = a
  generalize (if 0 < (toMap σ (stdSimplex.vertex 1)).2 then 1 else 0 : ℤ) = b
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_one_smul]
  push_cast
  ring

end Checks.SurfaceDuality
