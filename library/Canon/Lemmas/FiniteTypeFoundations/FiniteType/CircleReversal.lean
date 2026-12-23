/-
The direction of the circles of a surgery presentation.
-/
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.WordMoves
import Canon.Lemmas.Tangle.FramedReverse

/-!
# The direction of the circles of a surgery presentation

A tube around a circle run backwards is the tube with the parameter negated and the disc
reflected in the direction of the framing; surgery along it is the same surgery.

## Main results

* `FiniteTypeFoundations.IsSurgeryOn.reverse_circles`
* `FiniteTypeFoundations.IsPresentedClass.reverse_circles`
-/

open Set Complex ComplexConjugate
open scoped ContDiff

noncomputable section

namespace FiniteTypeFoundations

variable {g f k : ℕ}

/-- A tube parameter run backwards or kept. -/
private def turn : Bool → ℝ × ℂ →L[ℝ] ℝ × ℂ
  | false => ContinuousLinearMap.id ℝ _
  | true => (-ContinuousLinearMap.id ℝ ℝ).prodMap conjCLE.toContinuousLinearMap

private theorem turn_apply (b : Bool) (p : ℝ × ℂ) :
    turn b p = (TangleB.negParam b p.1, if b then conj p.2 else p.2) := by
  cases b <;> rfl

private theorem turn_turn (b : Bool) (p : ℝ × ℂ) : turn b (turn b p) = p := by
  cases b <;> simp [turn_apply, TangleB.negParam]

private theorem norm_snd_turn (b : Bool) (p : ℝ × ℂ) : ‖(turn b p).2‖ = ‖p.2‖ := by
  cases b <;> simp [turn_apply]

private theorem isTubeAlong_turn {γ v : ℝ → Space} {J : ℝ × ℂ → Space}
    (h : IsTubeAlong γ v univ J) (b : Bool) :
    IsTubeAlong (fun t => γ (TangleB.negParam b t)) (fun t => v (TangleB.negParam b t)) univ
      (fun p => J (turn b p)) := by
  cases b
  · exact h
  refine ⟨h.1.comp (turn true).contDiff, fun t _ => ?_⟩
  obtain ⟨h0, c, d, hc, hd⟩ := h.2 (-t) (mem_univ _)
  refine ⟨by simpa [turn_apply, TangleB.negParam] using h0, c, -d, hc, ?_⟩
  have hJ : DifferentiableAt ℝ J (turn true (t, 0)) :=
    (h.1.differentiable (by simp)).differentiableAt
  rw [show (fun p => J (turn true p)) = J ∘ turn true from rfl,
    fderiv_comp _ hJ (turn true).differentiableAt, ContinuousLinearMap.fderiv]
  have hp : turn true (t, 0) = (-t, 0) := by simp [turn_apply, TangleB.negParam]
  have hv : turn true (0, 1) = (0, 1) := by simp [turn_apply, TangleB.negParam]
  have hg : deriv (fun t => γ (TangleB.negParam true t)) t = -deriv γ (-t) :=
    deriv_comp_neg γ t
  rw [ContinuousLinearMap.comp_apply, hp, hv, hd, hg]
  simp [TangleB.negParam]

/-- **Surgery does not see the direction of the circles.** -/
theorem IsSurgeryOn.reverse_circles {T : FramedTangleB (g + f) k}
    {B : BottomTopTangle g f} (hT : IsSurgeryOn T B) (r : Fin k → Bool) :
    IsSurgeryOn (T.reverse (fun _ => false) r) B := by
  obtain ⟨K, J, ⟨hK, hJ, hend, hin, hJin, hKinj, hJinj, hKJ⟩, h, ν, hinj, hνinj, hcov, hmeet,
    hparam, htube, hglue⟩ := hT
  let J' : Fin k → ℝ × ℂ → Space := fun j p => J j (turn (r j) p)
  have hper : ∀ j t w, ‖w‖ ≤ 2 → J' j (t + 1, w) = J' j (t, w) := fun j t w hw => by
    have hn : ‖if r j then conj w else w‖ ≤ 2 := by cases r j <;> simpa using hw
    simp only [J', turn_apply]
    cases hb : r j
    · exact (hJin j t w hw).2
    · have e : -(t + 1) + 1 = -t := by ring
      have := (hJin j (-(t + 1)) (conj w) (by simpa using hw)).2
      rw [e] at this
      simpa [TangleB.negParam] using this.symm
  have hext : cubeExterior J' = cubeExterior J := by
    unfold cubeExterior
    congr 1
    refine iUnion_congr fun j => Set.ext fun q => ⟨?_, ?_⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨turn (r j) p, (norm_snd_turn _ p).trans_lt hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨turn (r j) p, (norm_snd_turn _ p).trans_lt hp, congrArg (J j) (turn_turn _ p)⟩
  let e : C(cubeExterior J', cubeExterior J) :=
    ⟨Set.inclusion hext.le, continuous_inclusion hext.le⟩
  let flip : Fin k → Circle × Metric.closedBall (0 : ℂ) 1 →
      Circle × Metric.closedBall (0 : ℂ) 1 := fun j p =>
    if r j then (p.1⁻¹, ⟨conj (p.2 : ℂ), by
      rw [mem_closedBall_zero_iff, norm_conj]; exact mem_closedBall_zero_iff.1 p.2.2⟩) else p
  have hflipc : ∀ j, Continuous (flip j) := fun j => by
    simp only [flip]
    cases r j
    · exact continuous_id
    · exact (continuous_fst.inv).prodMk
        ((Complex.continuous_conj.comp (continuous_subtype_val.comp continuous_snd)).subtype_mk _)
  have hflip : ∀ j p, flip j (flip j p) = p := fun j p => by
    simp only [flip]
    cases r j <;> simp
  refine ⟨K, J', ⟨hK, fun j => isTubeAlong_turn (hJ j) (r j), hend, hin, fun j t w hw => ⟨?_, ?_⟩,
    hKinj, ?_, ?_⟩, h.comp e, fun j => (ν j).comp ⟨flip j, hflipc j⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hJin j _ _ ((norm_snd_turn (r j) (t, w)).trans_le hw)).1
  · exact hper j t w hw
  · -- distinct points of the reversed tubes
    let g : Bool → ℝ → ℝ := fun b t => if b then (if t = 0 then 0 else 1 - t) else t
    have hg : ∀ b, ∀ t ∈ Ico (0 : ℝ) 1, g b t ∈ Ico (0 : ℝ) 1 := fun b t ht => by
      obtain ⟨h0, h1⟩ := ht
      simp only [g]
      split_ifs with hb h
      · exact ⟨le_rfl, one_pos⟩
      · exact ⟨by linarith, by linarith [lt_of_le_of_ne h0 (Ne.symm h)]⟩
      · exact ⟨h0, h1⟩
    have hval : ∀ j t w, t ∈ Ico (0 : ℝ) 1 → ‖w‖ ≤ 2 →
        J' j (t, w) = J j (g (r j) t, (turn (r j) (t, w)).2) := fun j t w ht hw => by
      simp only [J', turn_apply, g]
      cases r j
      · simp [TangleB.negParam]
      · rcases eq_or_ne t 0 with rfl | h
        · simp [TangleB.negParam]
        · have := (hJin j (-t) (conj w) (by simpa using hw)).2
          simp [TangleB.negParam, h, ← this, neg_add_eq_sub]
    rintro ⟨j, t, w⟩ ⟨ht, hw⟩ ⟨j', t', w'⟩ ⟨ht', hw'⟩ heq
    have := @hJinj (j, g (r j) t, (turn (r j) (t, w)).2)
      ⟨hg _ t ht, (norm_snd_turn _ _).trans_le hw⟩
      (j', g (r j') t', (turn (r j') (t', w')).2) ⟨hg _ t' ht', (norm_snd_turn _ _).trans_le hw'⟩
      (((hval j t w ht hw).symm.trans heq).trans (hval j' t' w' ht' hw'))
    simp only [Prod.mk.injEq] at this
    obtain ⟨rfl, e1, e2⟩ := this
    simp only [g, turn_apply] at e1 e2
    obtain rfl : t = t' := by
      cases hb : r j <;> simp only [hb, if_true, Bool.false_eq_true, if_false] at e1
      · exact e1
      · split_ifs at e1 <;> linarith [ht.1, ht'.1, ht.2, ht'.2]
    obtain rfl : w = w' := by
      cases hb : r j
      · simpa [hb] using e2
      · exact (starRingEnd ℂ).injective (by simpa [hb] using e2)
    rfl
  · intro a j t w t' w' ht hw hw'
    exact hKJ a j t w _ _ ht hw ((norm_snd_turn (r j) (t', w')).trans_le hw')
  · exact hinj.comp (Set.inclusion_injective hext.le)
  · rintro ⟨j, p⟩ ⟨j', p'⟩ hpp
    have := @hνinj (j, flip j p) (j', flip j' p') hpp
    simp only [Prod.mk.injEq] at this
    obtain ⟨rfl, e'⟩ := this
    rw [← hflip j p, e', hflip]
  · rw [← hcov]
    congr 1
    · exact Function.Surjective.range_comp (fun q => ⟨⟨q, hext.ge q.2⟩, rfl⟩) h
    · exact iUnion_congr fun j => Function.Surjective.range_comp
        (fun p => ⟨flip j p, hflip j p⟩) (ν j)
  · intro q j p hq
    have := hmeet _ j _ hq
    cases hb : r j <;> simpa [flip, hb] using this
  · exact fun q q' hq => hparam (e q) q' hq
  · exact fun q a p hq => htube (e q) a p hq
  · intro q j t θ hq
    simp only [J', turn_apply] at hq
    cases hb : r j
    · simp only [hb] at hq
      simpa [flip, hb] using hglue (e q) j t θ hq
    · have hexp : conj (Circle.exp θ : ℂ) = (Circle.exp (-θ) : ℂ) := by
        rw [Circle.exp_neg, Circle.coe_inv_eq_conj]
      simp only [hb, if_true, hexp, TangleB.negParam] at hq
      refine (hglue (e q) j (-t) (-θ) hq).trans ?_
      show ν j _ = ν j (flip j _)
      congr 1
      simp only [flip, hb, if_true]
      refine Prod.ext (Circle.exp_neg θ) (Subtype.ext ?_)
      show (Circle.exp (2 * Real.pi * -t) : ℂ) = conj (Circle.exp (2 * Real.pi * t) : ℂ)
      rw [mul_neg, Circle.exp_neg, Circle.coe_inv_eq_conj]

/-- **A presented class does not see the direction of the circles.** -/
theorem IsPresentedClass.reverse_circles {S : FramedTangleB (g + f) k} {x : CobordismClass g f}
    (h : IsPresentedClass S x) (r : Fin k → Bool) :
    IsPresentedClass (S.reverse (fun _ => false) r) x :=
  let ⟨B, M, hS, hM, hx⟩ := h
  ⟨B, M, hS.reverse_circles r, hM, hx⟩

end FiniteTypeFoundations

end
