/-
The signs of insertions of zeros.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Insertion.Compose
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Insertion.Factor
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Insertion.NormalSign

/-!
# The signs of insertions of zeros

For given ends and orientations one sign serves all insertions of one zero, as each is the
normal insertion between two changes of frame.  An insertion of `n` zeros is a chain of `n`
insertions of one, so it has the product of their signs.  A normal insertion between potentials
constant near the ends, with a framing that it carries over, exists.

## Main results

* `FloerAnalysis.Orientation.exists_sign_insertion`: one sign for all insertions of one zero.
* `FloerAnalysis.Orientation.sign_insertion_eq_pow`: the sign of an insertion of `n` zeros.
* `FloerAnalysis.Orientation.exists_static_insertion`: an insertion with constant ends.
-/

open Set HeegaardFloer SingularInstanton

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ} {a b : Fin d → ℝ}

/-- Forms that correspond through an insertion and occur in a framing after it form a lift. -/
theorem isLift_of_isFraming {n : ℕ} {D' : (ℝ × ℝ → Fin d → ℂ) → ℝ × ℝ → Fin d → ℂ}
    {M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {p : Fin n → ℝ × ℝ} {v : Fin n → (Fin d → ℂ) →L[ℝ] ℂ} {f : StripBorder d}
    {Q : (ℝ × ℝ → Fin d → ℂ) → Fin f.n → ℝ}
    (hQ : ∀ ξ ∈ stripSections d, Q (fun q => M q (ξ q)) = f.Q ξ)
    (hg : (StripRep.sphereSumBorder f M Q p v).IsFraming D' (stripSections d) (stripTargets d)
      (stripForms d)) : IsLift M f Q :=
  ⟨fun i => by
    have h := hg.2.1 (Fin.castAdd (n * 2) i)
    simp only [sphereSumBorder_Q_left] at h
    exact h, hQ⟩

/-- An insertion of `n + 1` zeros has the product of the sign of the normal insertion and that
of the insertions of `n` zeros that follow. -/
theorem IsInsertion.isInsertionSign_step [NeZero d] {n : ℕ}
    {S S' M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {p : Fin (n + 1) → ℝ × ℝ}
    {v : Fin (n + 1) → (Fin d → ℂ) →L[ℝ] ℂ} (h : IsInsertion a b S S' M p v) (ha : IsGeneric a)
    (hb : IsGeneric b)
    {sgn₀ sgn₁ sgn₂ : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}
    (hs₀ : IsModelSign a b sgn₀) (hs₁ : IsModelSign a (shiftEnd ((1 : ℕ) : ℤ) b) sgn₁)
    (hs₂ : IsModelSign a (shiftEnd ((n + 1 : ℕ) : ℤ) b) sgn₂) {η θ : ℤ}
    (hη : ∀ (p : ℝ × ℝ) (S S' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
      (v : Fin 1 → (Fin d → ℂ) →L[ℝ] ℂ),
      IsInsertion a b S S' (normalField d p) (fun _ => p) v →
        IsInsertionSign sgn₀ sgn₁ S S' (normalField d p) (fun _ => p) v η)
    (hθ : ∀ (S S' M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (p : Fin n → ℝ × ℝ)
      (v : Fin n → (Fin d → ℂ) →L[ℝ] ℂ),
      IsInsertion a (shiftEnd ((1 : ℕ) : ℤ) b) S S' M p v →
        IsInsertionSign sgn₁ sgn₂ S S' M p v θ) :
    IsInsertionSign sgn₀ sgn₂ S S' M p v (θ * η) := by
  obtain ⟨H, A, S₀, S₁, v₁, hH, hD, hA, hM, hv⟩ := h.exists_factor
  refine (hH.comp_isChange hD).isInsertionSign_comp hA h ha hb hM (Nat.add_comm 1 n)
    (fun k => congrArg p (Fin.ext (Nat.lt_one_iff.1 k.2))) (fun k => congrArg p (Fin.ext ?_))
    (fun k w => ?_) (fun k => congrArg v (Fin.ext ?_)) hs₀ hs₂
    (hH.isInsertionSign_comp_isChange hD ha hb hs₀ hs₁ (hη _ _ _ _ hD))
    (hθ _ _ _ _ _ hA)
  · exact Nat.add_comm 1 (k : ℕ)
  · rw [show Fin.cast (Nat.add_comm 1 n) (Fin.castAdd n k) = 0 from
      Fin.ext (Nat.lt_one_iff.1 k.2)]
    exact hv w
  · exact Nat.add_comm 1 (k : ℕ)

/-- **One sign for all insertions of one zero with given ends.** -/
theorem exists_sign_insertion (ha : IsGeneric a) (hb : IsGeneric b)
    {sgn sgn' : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}
    (hs : IsModelSign a b sgn) (hs' : IsModelSign a (shiftEnd 1 b) sgn') :
    ∃ η : ℤ, (η = 1 ∨ η = -1) ∧
      ∀ (S S' M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (p : Fin 1 → ℝ × ℝ)
        (v : Fin 1 → (Fin d → ℂ) →L[ℝ] ℂ), IsInsertion a b S S' M p v →
        ∀ (f : StripBorder d) (Q : (ℝ × ℝ → Fin d → ℂ) → Fin f.n → ℝ),
          (∀ ξ ∈ stripSections d, Q (fun q => M q (ξ q)) = f.Q ξ) → IsModelFraming f S →
          IsModelFraming (StripRep.sphereSumBorder f M Q p v) S' →
            sgn' S' (StripRep.sphereSumBorder f M Q p v) = η * sgn S f := by
  rcases eq_or_ne d 0 with hd | hd
  · exact ⟨1, Or.inl rfl, fun S S' M p v h => absurd hd (h.eq_zero_or.resolve_left one_ne_zero)⟩
  have := NeZero.mk hd
  have hs₁ : IsModelSign a (shiftEnd ((1 : ℕ) : ℤ) b) sgn' := by rwa [Nat.cast_one]
  obtain ⟨η, hη1, hη⟩ := exists_sign_normal ha hb hs hs₁
  refine ⟨η, hη1, fun S S' M p v h f Q hQ hf hg => ?_⟩
  have key := h.isInsertionSign_step ha hb hs hs₁ hs₁ hη (θ := 1) fun S S' M p v hA =>
    hA.isInsertionSign_one ha (isGeneric_shiftEnd _ hb) hs₁
  rw [one_mul] at key
  exact key f Q hf (isLift_of_isFraming hQ hg)

/-- **The sign of an insertion of `n` zeros.**  When `η` serves all insertions of one zero from
every shift of the ends, insertions of `n` zeros have the sign `η ^ n`. -/
theorem sign_insertion_eq_pow (ha : IsGeneric a) (hb : IsGeneric b)
    {sgn : ℤ → (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}
    (hs : ∀ k, IsModelSign a (shiftEnd k b) (sgn k)) {η : ℤ}
    (hη : ∀ (k : ℤ) (S S' M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (p : Fin 1 → ℝ × ℝ)
        (v : Fin 1 → (Fin d → ℂ) →L[ℝ] ℂ), IsInsertion a (shiftEnd k b) S S' M p v →
        ∀ (f : StripBorder d) (Q : (ℝ × ℝ → Fin d → ℂ) → Fin f.n → ℝ),
          (∀ ξ ∈ stripSections d, Q (fun q => M q (ξ q)) = f.Q ξ) → IsModelFraming f S →
          IsModelFraming (StripRep.sphereSumBorder f M Q p v) S' →
            sgn (k + 1) S' (StripRep.sphereSumBorder f M Q p v) = η * sgn k S f)
    {n : ℕ} {S S' M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {p : Fin n → ℝ × ℝ}
    {v : Fin n → (Fin d → ℂ) →L[ℝ] ℂ} (h : IsInsertion a b S S' M p v) {f : StripBorder d}
    {Q : (ℝ × ℝ → Fin d → ℂ) → Fin f.n → ℝ}
    (hQ : ∀ ξ ∈ stripSections d, Q (fun q => M q (ξ q)) = f.Q ξ) (hf : IsModelFraming f S)
    (hg : IsModelFraming (StripRep.sphereSumBorder f M Q p v) S') :
    sgn n S' (StripRep.sphereSumBorder f M Q p v) = η ^ n * sgn 0 S f := by
  suffices key : ∀ (n : ℕ) (k : ℤ) (S S' M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
      (p : Fin n → ℝ × ℝ) (v : Fin n → (Fin d → ℂ) →L[ℝ] ℂ),
      IsInsertion a (shiftEnd k b) S S' M p v →
        IsInsertionSign (sgn k) (sgn (k + n)) S S' M p v (η ^ n) by
    have e := key n 0 S S' M p v (by rwa [shiftEnd_zero]) f Q hf (isLift_of_isFraming hQ hg)
    rwa [zero_add] at e
  intro n
  induction n with
  | zero =>
    intro k S S' M p v h
    rw [Nat.cast_zero, add_zero, pow_zero]
    exact h.isInsertionSign_one ha (isGeneric_shiftEnd _ hb) (hs k)
  | succ n ih =>
    intro k S S' M p v h
    have := NeZero.mk (h.eq_zero_or.resolve_left (Nat.succ_ne_zero n))
    have hbk := isGeneric_shiftEnd k hb
    have e1 : shiftEnd ((1 : ℕ) : ℤ) (shiftEnd k b) = shiftEnd (k + 1) b := by
      rw [shiftEnd_shiftEnd, Nat.cast_one, add_comm]
    have e2 : shiftEnd ((n + 1 : ℕ) : ℤ) (shiftEnd k b) = shiftEnd (k + ((n + 1 : ℕ) : ℤ)) b := by
      rw [shiftEnd_shiftEnd, add_comm]
    rw [pow_succ]
    refine h.isInsertionSign_step ha hbk (hs k) (e1 ▸ hs (k + 1)) (e2 ▸ hs _)
      (fun q T T' u hD g R hg hR => ?_) (fun T T' A q u hA => ?_)
    · exact hη k T T' _ _ u hD g R hR.eq hg (hD.isFraming_of_isLift ha hbk hg hR)
    · rw [show k + ((n + 1 : ℕ) : ℤ) = k + 1 + (n : ℤ) by push_cast; ring]
      exact ih (k + 1) T T' A q u (e1 ▸ hA)

/-- **An insertion of one zero with constant ends,** and a framing that it carries over. -/
theorem exists_static_insertion [NeZero d] (ha : IsGeneric a) (hb : IsGeneric b) :
    ∃ (R : ℝ) (S S' M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (p : Fin 1 → ℝ × ℝ)
      (v : Fin 1 → (Fin d → ℂ) →L[ℝ] ℂ) (f : StripBorder d)
      (Q : (ℝ × ℝ → Fin d → ℂ) → Fin f.n → ℝ),
      IsInsertion a b S S' M p v ∧ IsStatic a b R S ∧ IsStatic a (shiftEnd 1 b) R S' ∧
      (∀ s t : ℝ, t ≤ -R → M (s, t) = ContinuousLinearMap.id ℝ _) ∧
      (∀ s t : ℝ, R ≤ t → M (s, t) = TR.endRotation (shiftEnd (-1) (0 : Fin d → ℝ)) s) ∧
      (∀ ξ ∈ stripSections d, Q (fun q => M q (ξ q)) = f.Q ξ) ∧ IsModelFraming f S ∧
      IsModelFraming (StripRep.sphereSumBorder f M Q p v) S' := by
  have h0 : ((1 / 2, 0) : ℝ × ℝ).1 ∈ Ioo (0 : ℝ) 1 := by norm_num
  have h := isInsertion_normal a b h0
  obtain ⟨f, q, ℓ, hf, hq⟩ := exists_framing_avoiding ha hb h.potential
    (finite_range fun _ : Fin 1 => ((1 / 2, 0) : ℝ × ℝ))
  have hQ := h.isLift_liftForms hq
  have hstd := (isPotential_stdPotential a b).2
  refine ⟨3, _, _, _, _, _, f, _, h, fun s t => ⟨fun ht => (hstd s t).1 (by linarith),
    fun ht => (hstd s t).2 (by linarith)⟩, fun s t => ⟨fun ht => ?_, fun ht => ?_⟩,
    fun s t ht => (normal_of_lt a b ?_).1, fun s t ht => ?_, hQ.eq, hf,
    h.isFraming_of_isLift ha hb hf hQ⟩
  · rw [(normal_of_lt a b (show (s, t).2 - 0 < -2 by simp; linarith)).2]
    exact (hstd s t).1 (by linarith)
  · rw [(normal_of_gt a b (show 2 < (s, t).2 - 0 by simp; linarith)).2,
      (hstd s t).2 (by linarith)]
    refine ContinuousLinearMap.ext fun w => funext fun k => ?_
    simp only [add_apply, Pi.add_apply, diagI, CR.diagTerm_apply, firstEntry_apply, shiftEnd]
    by_cases hk : k = 0
    · subst hk
      simp
      ring
    · rw [if_neg hk, if_neg fun h0 => hk (Fin.ext (by simpa using h0)), add_zero]
  · show (s, t).2 - 0 < -2
    simp
    linarith
  · rw [(normal_of_gt a b (show 2 < (s, t).2 - 0 by simp; linarith)).1]
    simp [zeroRotation]

end FloerAnalysis.Orientation
