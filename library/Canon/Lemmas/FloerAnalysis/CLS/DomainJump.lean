/-
The jumps of the domain of a class of Whitney disks across the curves.
-/
import Canon.Lemmas.FloerAnalysis.CLS.Domain
import Canon.Lemmas.FloerAnalysis.CLS.Jump

/-!
# The jumps of a domain

The domain of a class is the winding of a representative about the divisors, so the jump formula
says how it changes across the curves.  Each curve is passed as often as the boundary angles of
the representative on its arc say.

## Main results

* `FloerAnalysis.hasWindingAt_of_isDomain`: a domain is the winding of every representative.
* `FloerAnalysis.exists_boundary_jumps`: every class has boundary angles, beginning at its first
  generator and ending at its second, that give the jumps of its domain.
-/

open Set Metric HeegaardFloer
open scoped Real

noncomputable section

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {x y : SymmetricProductSpace S d}

/-- Off the curves a domain is the winding of every representative. -/
theorem hasWindingAt_of_isDomain {a b : Fin d → Set S}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : IsWhitneyDisk (torus a) (torus b) x y u) {f : S → ℤ}
    (hf : IsDomain a b (Quot.mk _ ⟨u, hu⟩) f) {w : S} (hwa : ∀ k, w ∉ a k) (hwb : ∀ k, w ∉ b k) :
    HasWindingAt w u (f w) := by
  refine (CLS.hasClassMultiplicity_iff_hasWindingAt hwa hwb hu).1 ((hf w ?_ (f w)).2 rfl)
  simp only [offCurves, curveUnion, mem_compl_iff, mem_union, mem_iUnion, not_or, not_exists]
  exact ⟨hwa, hwb⟩

/-- Every class has boundary angles `s k → t k` on the curves `a k` from `x` to `y` and `s' k → t' k`
on the curves `b k` from `y` to `x`, such that its domain jumps by their passages. -/
theorem exists_boundary_jumps {a b : Fin d → Circle → S} (ha : CurveFamily.IsCurveFamily a)
    (hb : CurveFamily.IsCurveFamily b)
    {φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x y} {f : S → ℤ}
    (hf : IsDomain (range ∘ a) (range ∘ b) φ f) :
    ∃ s t s' t' : Fin d → ℝ,
      SymmetricProductSpace.mk (fun k => a k (Circle.exp (s k))) = x ∧
      SymmetricProductSpace.mk (fun k => a k (Circle.exp (t k))) = y ∧
      SymmetricProductSpace.mk (fun k => b k (Circle.exp (s' k))) = y ∧
      SymmetricProductSpace.mk (fun k => b k (Circle.exp (t' k))) = x ∧
      (∀ k θ, (∀ j, a k (Circle.exp θ) ∉ range (b j)) →
        HasJump f (a k) θ (crossCount θ (s k) (t k))) ∧
      ∀ k θ, (∀ j, b k (Circle.exp θ) ∉ range (a j)) →
        HasJump f (b k) θ (crossCount θ (s' k) (t' k)) := by
  obtain ⟨⟨u, hu⟩, rfl⟩ := Quot.exists_rep φ
  have hball : ∀ t : ℝ, Complex.exp (t * Complex.I) ∈ closedBall (0 : ℂ) 1 := fun t =>
    mem_closedBall_zero_iff.2 (Complex.norm_exp_ofReal_mul_I t).le
  have harcA : ∀ t ∈ Icc (-(π / 2)) (π / 2),
      diskExtension u (Complex.exp (t * Complex.I)) ∈ torus (range ∘ a) := fun t ht => by
    rw [diskExtension, dif_pos (hball t)]
    refine hu.2.2.1 ⟨_, hball t⟩ (Complex.norm_exp_ofReal_mul_I t) ?_
    rw [Complex.exp_ofReal_mul_I_re]
    exact Real.cos_nonneg_of_mem_Icc ht
  have harcB : ∀ t ∈ Icc (π / 2) (3 * π / 2),
      diskExtension u (Complex.exp (t * Complex.I)) ∈ torus (range ∘ b) := fun t ht => by
    rw [diskExtension, dif_pos (hball t)]
    refine hu.2.2.2 ⟨_, hball t⟩ (Complex.norm_exp_ofReal_mul_I t) ?_
    rw [Complex.exp_ofReal_mul_I_re]
    exact Real.cos_nonpos_of_pi_div_two_le_of_le ht.1 (by linarith [ht.2])
  obtain ⟨va, hva⟩ := exists_isBoundaryLift ha harcA
  obtain ⟨vb, hvb⟩ := exists_isBoundaryLift hb harcB
  have hπ := ModelDisk.neg_pi_div_two_le_pi_div_two
  have hπ' := ModelDisk.pi_div_two_le_three_pi_div_two
  have hI : diskExtension u Complex.I = y := by
    rw [diskExtension, dif_pos (by simp)]
    exact hu.2.1 _ rfl
  have hmI : diskExtension u (-Complex.I) = x := by
    rw [diskExtension, dif_pos (by simp)]
    exact hu.1 _ rfl
  refine ⟨fun k => va k (-(π / 2)), fun k => va k (π / 2), fun k => vb k (π / 2),
    fun k => vb k (3 * π / 2), ?_, ?_, ?_, ?_, fun k θ h => ?_, fun k θ h => ?_⟩
  · rw [hva.2 _ (left_mem_Icc.2 hπ), ModelDisk.exp_neg_pi_div_two_mul_I, hmI]
  · rw [hva.2 _ (right_mem_Icc.2 hπ), ModelDisk.exp_pi_div_two_mul_I', hI]
  · rw [hvb.2 _ (left_mem_Icc.2 hπ'), ModelDisk.exp_pi_div_two_mul_I', hI]
  · rw [hvb.2 _ (right_mem_Icc.2 hπ'), ModelDisk.exp_three_pi_div_two_mul_I, hmI]
  · exact hasJump_lower ha hb hu hva
      (fun w hwa hwb => hasWindingAt_of_isDomain hu hf hwa hwb) k θ h
  · exact hasJump_upper ha hb hu hvb
      (fun w hwa hwb => hasWindingAt_of_isDomain hu hf hwa hwb) k θ h

end FloerAnalysis
