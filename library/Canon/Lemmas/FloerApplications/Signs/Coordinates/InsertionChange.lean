/-
Insertions of zeros read through changes of frame that are real on the edges.
-/
import Canon.Lemmas.FloerApplications.Signs.Coordinates.RealChange
import Canon.Lemmas.FloerApplications.Signs.Stabilisation.BlockSignSystem

/-!
# Insertions and real changes

Two changes of frame that agree on the edges and at the left end carry an insertion of zeros to
one between the changed normal forms.  So normalised systems of signs differ through both by the
same sign.

## Main results

* `FarFloer.Signs.isInsertion_change`: the insertion after the changes.
* `FarFloer.Signs.hasChangeSign_iff_of_isInsertion`: the signs before and after.
-/

open Set HeegaardFloer SingularInstanton FloerAnalysis FloerAnalysis.Orientation
open scoped ContDiff

noncomputable section

namespace FarFloer.Signs

variable {d n : ℕ} {a b a' b' : Fin d → ℝ}
  {E₁ E₂ S S₁ S' S₁' M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {l r r₁ : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {p : Fin n → ℝ × ℝ}
  {v : Fin n → (Fin d → ℂ) →L[ℝ] ℂ}

/-- The inverse of a change intertwines the other way. -/
theorem intertwines_inverse (h₂ : IsRealChange E₂ l r₁) (hi : Intertwines S₁' S₁ E₂) :
    Intertwines S₁ S₁' fun q => Ring.inverse (E₂ q) := by
  have hc : ∀ q ∈ strip, Commute (Ring.inverse (E₂ q)) (Gauge.mulI d) := fun q hq =>
    commute_inverse (h₂.commute q hq) (h₂.isUnit q hq)
  refine ⟨h₂.contDiffOn_inverse, hc, fun q hq => ?_⟩
  have hu := h₂.isUnit q hq
  have e := dbarField_mul hq h₂.contDiffOn_inverse h₂.contDiffOn (hc q hq)
  have h0 : dbarField (fun x => Ring.inverse (E₂ x) * E₂ x) q = 0 := by
    have h1 : EqOn (fun x => Ring.inverse (E₂ x) * E₂ x) (fun _ => 1) strip := fun x hx =>
      Ring.inverse_mul_cancel _ (h₂.isUnit x hx)
    simp [dbarField, fderivWithin_congr h1 (h1 hq)]
  rw [h0] at e
  have h3 : Ring.inverse (E₂ q) * (dbarField E₂ q + S₁ q * E₂ q) = S₁' q := by
    rw [hi.eq q hq, ← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul]
  refine hu.mul_right_cancel ?_
  rw [add_mul, mul_assoc, mul_assoc, Ring.inverse_mul_cancel _ hu, mul_one, ← h3, mul_add,
    ← add_assoc, ← e, zero_add]

/-- **An insertion read through changes** that agree on the edges and at the left end. -/
theorem isInsertion_change (h : IsInsertion a b S S₁ M p v) (h₁ : IsRealChange E₁ l r)
    (h₂ : IsRealChange E₂ l r₁)
    (hr : ∀ s ∈ Icc (0 : ℝ) 1, r₁ s * zeroRotation d n s = zeroRotation d n s * r s)
    (he : ∀ q ∈ strip, q.1 = 0 ∨ q.1 = 1 → E₁ q = E₂ q) (hS' : IsPotential a' b' S')
    (hS₁' : IsPotential a' (shiftEnd n b') S₁') (hi : Intertwines S' S E₁)
    (hi₁ : Intertwines S₁' S₁ E₂) :
    IsInsertion a' b' S' S₁' (fun q => Ring.inverse (E₂ q) * M q * E₁ q) p
      fun k => (v k).comp (E₂ (p k)) := by
  have hps : ∀ k, p k ∈ strip := fun k => ⟨Ioo_subset_Icc_self (h.interior k).1, mem_univ _⟩
  have hI := (hi.comp h.intertwines).comp (intertwines_inverse h₂ hi₁)
  have hM : (fun q => Ring.inverse (E₂ q) * M q * E₁ q) =
      fun q => Ring.inverse (E₂ q) * (M q * E₁ q) := funext fun q => mul_assoc _ _ _
  rw [← hM] at hI
  have hcancel : ∀ q ∈ strip, ∀ w, E₂ q (Ring.inverse (E₂ q) w) = w := fun q hq w =>
    DFunLike.congr_fun (Ring.mul_inverse_cancel _ (h₂.isUnit q hq)) w
  refine
    { potential := hS'
      potential' := hS₁'
      contDiffOn := hI.contDiffOn
      map_smul_I := fun q hq => commute_mulI_iff.1 (hI.commute q hq)
      edges := fun t => ?_
      left := ?_
      right := ?_
      injective := h.injective
      interior := h.interior
      bijective := fun q hq hqp => ?_
      surjective := fun k => (h.surjective k).comp
        (ContinuousLinearMap.isUnit_iff_bijective.1 (h₂.isUnit _ (hps k))).2
      eq_zero_iff := fun k w => ?_
      simpleZero := fun k => ?_
      apply_smul_I := fun k w => ?_
      operator_comp := fun ξ hξ => hI.operator_comp (hξ.1.2.1.differentiableOn (by simp)) }
  · have h0 : ((0, t) : ℝ × ℝ) ∈ strip := ⟨left_mem_Icc.2 zero_le_one, mem_univ _⟩
    have h1 : ((1, t) : ℝ × ℝ) ∈ strip := ⟨right_mem_Icc.2 zero_le_one, mem_univ _⟩
    simp only [(h.edges t).1, (h.edges t).2, he _ h0 (Or.inl rfl), he _ h1 (Or.inr rfl),
      ← ContinuousLinearMap.one_def, mul_one, Ring.inverse_mul_cancel _ (h₂.isUnit _ h0),
      Ring.inverse_mul_cancel _ (h₂.isUnit _ h1), and_self]
  · refine ((((h₂.left.inverse h₂.isUnit_left).mul h.endLimit_left).mul
      h₁.left).congr_limit fun s hs => ?_).convergesAtEnd
    rw [zeroRotation_zero, mul_one, Ring.inverse_mul_cancel _ (h₂.isUnit_left s hs)]
    rfl
  · refine ((((h₂.right.inverse h₂.isUnit_right).mul h.endLimit_right).mul
      h₁.right).congr_limit fun s hs => ?_).convergesAtEnd
    rw [mul_assoc, ← hr s hs, ← mul_assoc, Ring.inverse_mul_cancel _ (h₂.isUnit_right s hs),
      one_mul]
  · exact ContinuousLinearMap.isUnit_iff_bijective.1 (((h₂.isUnit q hq).ringInverse.mul
      (h.isUnit hq hqp)).mul (h₁.isUnit q hq))
  · show v k (E₂ (p k) w) = 0 ↔ _
    rw [h.eq_zero_iff]
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨Ring.inverse (E₁ (p k)) x, ?_⟩
      show Ring.inverse (E₂ (p k)) (M (p k) (E₁ (p k) (Ring.inverse (E₁ (p k)) x))) = w
      rw [show E₁ (p k) (Ring.inverse (E₁ (p k)) x) = x from
        DFunLike.congr_fun (Ring.mul_inverse_cancel _ (h₁.isUnit _ (hps k))) x, hx]
      exact DFunLike.congr_fun (Ring.inverse_mul_cancel _ (h₂.isUnit _ (hps k))) w
    · rintro ⟨x, rfl⟩
      exact ⟨E₁ (p k) x, (hcancel _ (hps k) _).symm⟩
  · obtain ⟨w, hw, hw₁, hw₂⟩ := h.simpleZero k
    set x := Ring.inverse (E₁ (p k)) w
    have hx : E₁ (p k) x = w :=
      DFunLike.congr_fun (Ring.mul_inverse_cancel _ (h₁.isUnit _ (hps k))) w
    have hd : ∀ {A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}, ContDiffOn ℝ ∞ A strip →
        DifferentiableWithinAt ℝ A strip (p k) := fun hA =>
      (hA _ (hps k)).differentiableWithinAt (by simp)
    have hU := uniqueDiffOn_strip _ (hps k)
    have e : ∀ z : ℝ × ℝ, v k (E₂ (p k) (fderivWithin ℝ
        (fun q => Ring.inverse (E₂ q) * M q * E₁ q) strip (p k) z x)) =
          v k (fderivWithin ℝ M strip (p k) z w) := fun z => by
      rw [hM, fderivWithin_fun_mul' hU (hd h₂.contDiffOn_inverse)
          (hd (h.contDiffOn.mul h₁.contDiffOn)),
        fderivWithin_fun_mul' hU (hd h.contDiffOn) (hd h₁.contDiffOn)]
      show v k (E₂ (p k) (Ring.inverse (E₂ (p k)) (M (p k) (fderivWithin ℝ E₁ strip (p k) z x) +
          fderivWithin ℝ M strip (p k) z (E₁ (p k) x)) +
        fderivWithin ℝ (fun q => Ring.inverse (E₂ q)) strip (p k) z (M (p k) (E₁ (p k) x)))) = _
      rw [hx, hw, map_zero, add_zero, hcancel _ (hps k), map_add,
        (h.eq_zero_iff k _).2 ⟨_, rfl⟩, zero_add]
    refine ⟨x, ?_, ?_, ?_⟩
    · show Ring.inverse (E₂ (p k)) (M (p k) (E₁ (p k) x)) = 0
      rw [hx, hw, map_zero]
    · exact (e _).trans_ne hw₁
    · exact (e _).trans (hw₂.trans (congrArg _ (e _).symm))
  · show v k (E₂ (p k) (Complex.I • w)) = _
    rw [commute_mulI_iff.1 (h₂.commute _ (hps k)), h.apply_smul_I]
    rfl

/-- The border after an insertion, read through the changes. -/
theorem changeBorder_sphereSumBorder (h₁ : IsRealChange E₁ l r) {f : StripBorder d}
    (hψ : ∀ j, f.ψ j ∈ stripTargets d) (Q : (ℝ × ℝ → Fin d → ℂ) → Fin f.n → ℝ) :
    changeBorder E₂ (fun q => Ring.inverse (E₂ q)) (StripRep.sphereSumBorder f M Q p v) =
      StripRep.sphereSumBorder (changeBorder E₁ (fun q => Ring.inverse (E₁ q)) f)
        (fun q => Ring.inverse (E₂ q) * M q * E₁ q) (fun u => Q (fieldMul E₂ u)) p
        fun k => (v k).comp (E₂ (p k)) := by
  obtain ⟨m₀, n₀, ψ, Q₀, A⟩ := f
  replace hψ : ∀ j, ψ j ∈ stripTargets d := hψ
  refine (transport_append _ _ _ _).trans (congrArg₂ Border.append ?_ ?_)
  · have e : (fun j => fieldMul (fun q => Ring.inverse (E₂ q)) fun q => M q (ψ j q)) =
        fun j q => (Ring.inverse (E₂ q) * M q * E₁ q) (Ring.inverse (E₁ q) (ψ j q)) :=
      funext fun j => funext fun q => by
        by_cases hq : q ∈ strip
        · show _ = Ring.inverse (E₂ q) (M q (E₁ q (Ring.inverse (E₁ q) (ψ j q))))
          rw [show E₁ q (Ring.inverse (E₁ q) (ψ j q)) = ψ j q from
            DFunLike.congr_fun (Ring.mul_inverse_cancel _ (h₁.isUnit q hq)) _]
          rfl
        · simp [(hψ j).1 q hq]
    exact congrArg (fun φ => (⟨m₀, n₀, φ, fun u => Q (fieldMul E₂ u), A⟩ : StripBorder d)) e
  · have e : ∀ j : Fin (0 * 2), False := fun j => absurd j.isLt (by simp)
    refine Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq (Prod.ext
      (funext fun j => (e j).elim) rfl))))

variable {sgn sgn' : (Fin d → ℝ) → (Fin d → ℝ) →
  (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}

/-- **Insertions keep the sign of a change.**  Normalised systems of signs differ by the same sign
before and after an insertion. -/
theorem hasChangeSign_iff_of_isInsertion (hs : IsSignSystem sgn) (hn : IsNormalised sgn)
    (hs' : IsSignSystem sgn') (hn' : IsNormalised sgn') (ha : IsGeneric a) (hb : IsGeneric b)
    (ha' : IsGeneric a') (hb' : IsGeneric b') (h : IsInsertion a b S S₁ M p v)
    (h₁ : IsRealChange E₁ l r) (h₂ : IsRealChange E₂ l r₁)
    (hr : ∀ s ∈ Icc (0 : ℝ) 1, r₁ s * zeroRotation d n s = zeroRotation d n s * r s)
    (he : ∀ q ∈ strip, q.1 = 0 ∨ q.1 = 1 → E₁ q = E₂ q) (hS' : IsPotential a' b' S')
    (hS₁' : IsPotential a' (shiftEnd n b') S₁') (hi : Intertwines S' S E₁)
    (hi₁ : Intertwines S₁' S₁ E₂) (η : ℤ) :
    HasChangeSign a b a' b' E₁ (sgn a b) (sgn' a' b') η ↔
      HasChangeSign a (shiftEnd n b) a' (shiftEnd n b') E₂ (sgn a (shiftEnd n b))
        (sgn' a' (shiftEnd n b')) η := by
  obtain ⟨f, Q, hf, hQ⟩ := h.exists_framing_isLift ha hb
  have hg := h.isFraming_of_isLift ha hb hf hQ
  have e : sgn a (shiftEnd n b) S₁ (StripRep.sphereSumBorder f M Q p v) = sgn a b S f :=
    (hn a b ha hb n _ _ _ _ _ h f Q hf hQ).trans (one_mul _)
  have hlift : IsLift (fun q => Ring.inverse (E₂ q) * M q * E₁ q)
      (changeBorder E₁ (fun q => Ring.inverse (E₁ q)) f) (fun u => Q (fieldMul E₂ u)) := by
    refine ⟨fun i => ?_, fun ξ hξ => ?_⟩
    · obtain ⟨x, ℓ, hx, hl⟩ := hQ.mem i
      exact ⟨x, ℓ.comp (E₂ x), hx, funext fun u => congrFun hl (fieldMul E₂ u)⟩
    · refine Eq.trans (congrArg Q (funext fun q => ?_))
        (hQ.eq (fieldMul E₁ ξ) (h₁.change.bijOn_back.mapsTo hξ))
      show E₂ q (Ring.inverse (E₂ q) (M q (E₁ q (ξ q)))) = M q (E₁ q (ξ q))
      by_cases hq : q ∈ strip
      · exact DFunLike.congr_fun (Ring.mul_inverse_cancel _ (h₂.isUnit q hq)) _
      · simp [hξ.1.1 q hq]
  have e' : sgn' a' (shiftEnd n b') S₁' (changeBorder E₂ (fun q => Ring.inverse (E₂ q))
      (StripRep.sphereSumBorder f M Q p v)) =
        sgn' a' b' S' (changeBorder E₁ (fun q => Ring.inverse (E₁ q)) f) := by
    rw [changeBorder_sphereSumBorder h₁ hf.1 Q]
    exact (hn' a' b' ha' hb' n _ _ _ _ _ (isInsertion_change h h₁ h₂ hr he hS' hS₁' hi hi₁) _ _
      (h₁.isModelFraming ha hb h.potential hi hf) hlift).trans (one_mul _)
  have hbn := isGeneric_shiftEnd (n : ℤ) hb
  have hbn' := isGeneric_shiftEnd (n : ℤ) hb'
  constructor
  · intro hη
    refine h₂.hasChangeSign_of_eq ha hbn h.potential' ha' hbn' hS₁' hi₁
      (hs.isModelSign a _ ha hbn) (hs'.isModelSign a' _ ha' hbn') hg ?_
    rw [e', e]
    exact hη S S' f h.potential hS' hi hf
  · intro hη
    refine h₁.hasChangeSign_of_eq ha hb h.potential ha' hb' hS' hi
      (hs.isModelSign a b ha hb) (hs'.isModelSign a' b' ha' hb') hf ?_
    rw [← e', ← e]
    exact hη S₁ S₁' _ h.potential' hS₁' hi₁ hg

end FarFloer.Signs

end
