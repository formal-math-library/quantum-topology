import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.Intrinsic
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.Moving
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.Normal

/-!
# Straight folds with two critical points descend

Where the fold is straight with two critical points in each member, the curvature is negative at
the lower one and positive at the upper one, the lower one lies on the fold over the box and the
values descend somewhere on it.  So the families of such data have charts oriented by the frames
along whose folds the critical values descend somewhere in each member.

## Main results

* `CobordismLow.Sites.curvature_of_two_critical`: the curvatures at the two points.
* `CobordismLow.Sites.IsStraightFold.lowerCritical_mem_span`, `exists_mem_spanFold_descent`.
* `CobordismLow.Sites.BirthData.exists_isPositive_descent`: their charts descend somewhere in
  each member.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow.DimensionTwo.Framed

open CobordismLow.Opens (fieldBord)
open scoped ContDiff

noncomputable section

namespace CobordismLow.Sites

section OneFunction

variable {f : ℝ → ℝ} {c₁ c₂ : ℝ} (hf : ContDiff ℝ 3 f) (h3 : ∀ x, 0 < iteratedDeriv 3 f x)
include hf h3

/-- The curvature is negative at the lower of two critical points and positive at the upper. -/
theorem curvature_of_two_critical (hc : c₁ < c₂) (h₁ : deriv f c₁ = 0) (h₂ : deriv f c₂ = 0) :
    iteratedDeriv 2 f c₁ < 0 ∧ 0 < iteratedDeriv 2 f c₂ := by
  have hd : Differentiable ℝ (iteratedDeriv 2 f) :=
    hf.differentiable_iteratedDeriv 2 (by norm_num)
  have hmono : StrictMono (iteratedDeriv 2 f) := strictMono_of_deriv_pos fun x ↦ by
    rw [← iteratedDeriv_succ]
    exact h3 x
  have hd₁ : Differentiable ℝ (deriv f) := by
    simpa [iteratedDeriv_one] using hf.differentiable_iteratedDeriv 1 (by norm_num)
  have e : ∀ x, deriv (deriv f) x = iteratedDeriv 2 f x := fun x ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  obtain ⟨ξ, hξ, eξ⟩ := exists_deriv_eq_zero hc hd₁.continuous.continuousOn (h₁.trans h₂.symm)
  rw [e] at eξ
  exact ⟨eξ ▸ hmono hξ.1, eξ ▸ hmono hξ.2⟩

end OneFunction

namespace IsStraightFold

variable {P : Type} [TopologicalSpace P] {k : Fin 2 → ℕ} {D : MovingGrid P k} {μ : ℝ × P → ℝ}
  {p q : C(P, ℝ)} (h : IsStraightFold D μ p q) (h2 : HasTwoCriticalPoints μ p q)
include h h2

/-- The lower critical point is on the fold over the box. -/
theorem lowerCritical_mem_span (s : P) :
    ![h.lowerCritical h2 s, μ (h.lowerCritical h2 s, s)] ∈ D.span s := by
  obtain ⟨hp, hc, hq, e₁, -⟩ := h.critical_spec h2 s
  intro i
  fin_cases i
  · exact ⟨(h.inside s).1.trans hp, (hc.trans hq).trans (h.inside s).2.2⟩
  · exact h.window s _ ⟨hp.le, (hc.trans hq).le⟩ e₁

/-- The values descend somewhere on the fold over the box. -/
theorem exists_mem_spanFold_descent (s : P) :
    ∃ x ∈ spanFold D μ s, deriv (fun y ↦ μ (y, s)) x < 0 := by
  obtain ⟨hp, hc, hq, e₁, e₂⟩ := h.critical_spec h2 s
  obtain ⟨hx₁, hx₂⟩ := h.tiltPoint_mem h2 s
  have hf := h.contDiff s
  have hneg := fun y hy ↦ deriv_neg_of_mem_Ioo (x := y) hf (h.third s) hc e₁ e₂ hy
  have hanti : StrictAntiOn (fun y ↦ μ (y, s))
      (Icc (h.lowerCritical h2 s) (h.upperCritical h2 s)) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) hf.continuous.continuousOn fun y hy ↦
      hneg y (by rwa [interior_Icc] at hy)
  exact ⟨h.tiltPoint s, Fin.forall_fin_two.2
    ⟨⟨(h.inside s).1.trans (hp.trans hx₁), (hx₂.trans hq).trans (h.inside s).2.2⟩,
      (h.window s _ ⟨(hp.trans hc).le, hq.le⟩ e₂).1.trans
        (hanti ⟨hx₁.le, hx₂.le⟩ (right_mem_Icc.2 hc.le) hx₂),
      (hanti (left_mem_Icc.2 hc.le) ⟨hx₁.le, hx₂.le⟩ hx₁).trans
        (h.window s _ ⟨hp.le, (hc.trans hq).le⟩ e₁).2⟩,
    hneg _ ⟨hx₁, hx₂⟩⟩

end IsStraightFold

namespace BirthData

variable {P : Type} [TopologicalSpace P] [T2Space P] {d : Local.Index 2} {n : ℕ}
  (g : C(Canon.TopologicalSimplex n, P)) {ε : ℝ}
  (X : BirthData P (fun i ↦ (d.2.unop i).len) (Bridge.toCanonGamma.obj d.1).card ε)
  {p q : C(P, ℝ)} (h : IsStraightFold X.grid X.profile p q)
  (h2 : HasTwoCriticalPoints X.profile p q)
include h h2

/-- With two critical points in each member the family has a chart oriented by the frames along
whose fold the critical values descend somewhere in each member. -/
theorem exists_isPositive_descent :
    ∃ C : BirthChart ε (X.family (a := ⦋n⦌) g), C.IsPositive ∧
      ∀ s, ∃ x ∈ C.foldSet s, deriv (fun y ↦ C.profile (y, s)) x < 0 := by
  obtain ⟨C, hC⟩ := (X.chart (a := ⦋n⦌) g).exists_isPositive
  refine ⟨C, hC, fun s ↦ ?_⟩
  obtain ⟨x, hspan, hneg⟩ := h.exists_mem_spanFold_descent h2 (g s)
  have hx : x ∈ (X.chart (a := ⦋n⦌) g).foldSet s := by
    refine ⟨rfl, ?_⟩
    simpa [foldTimes, spanFold] using hspan
  obtain ⟨hx', -, hd⟩ := (X.chart (a := ⦋n⦌) g).fold_eq C hx
  refine ⟨x, hx', ?_⟩
  have := hd 1
  rw [iteratedDeriv_one, iteratedDeriv_one] at this
  exact this.trans_lt hneg

end BirthData

end CobordismLow.Sites
