/-
A system of orientations that the three gluings multiply is invariant under the turns.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.GlueSignBasic
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.TriangleParity
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.TurnRotation
import Canon.Lemmas.FloerApplications.Signs.Triangle.Rotation.CornerSign
import Canon.Lemmas.FloerApplications.Signs.Triangle.Rotation.SideSign

/-!
# The turns of a multiplicative system

The orientations read through the square of the automorphism differ from the given ones by a sign.
It does not change with a shift of the middle end, by the gluing at the middle corner, nor with a
shift of the first end, by the gluings at the two outer corners and the half turn of a normalised
system on the strip.  So both turns have the sign one.

## Main results

* `FarFloer.Signs.isTriangleSignSystem_of_gluing`: the turn laws of a multiplicative system.
-/

open Set HeegaardFloer SingularInstanton FloerAnalysis.Orientation
open FloerAnalysis.StripTurn (turn turn_turn)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ}

/-- Orientations read through the automorphism. -/
def rotateSign (τ : SignFunction d) : SignFunction d := fun S f =>
  τ (rotatePotential S) (f.transport (rotateChange d).out (rotateChange d).back)

/-- Orientations read on the half turned strip. -/
def flipSign (τ : SignFunction d) : SignFunction d := fun S f =>
  τ (flipField S) (f.transport (flipOut d) (flipBack d))

/-- Two half turns change no potential. -/
theorem flipField_flipField (S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
    flipField (flipField S) = S :=
  funext fun q => by simp [flipField, turn_turn]

/-- Two half turns change no border. -/
theorem transport_flip_flip (f : StripBorder d) :
    (f.transport (flipOut d) (flipBack d)).transport (flipOut d) (flipBack d) = f := by
  obtain ⟨n, n', ψ, Q, M⟩ := f
  refine congrArg₂ (fun a b => (⟨n, n', a, b, M⟩ : StripBorder d)) (funext fun j => ?_)
    (funext fun u => congrArg Q (flipBack_flipBack u))
  show flipOut d (flipOut d (ψ j)) = ψ j
  simp [flipOut, flipBack_flipBack]

/-- The half turn on normal forms with ends one turn apart, read at the far side. -/
theorem flipSign_shiftEnd_one {s : (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}
    (hs : IsSignSystem s)
    (hins : ∀ a b, IsGeneric a → IsGeneric b →
      ∀ (n : ℕ) (S S' M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (p : Fin n → ℝ × ℝ)
        (v : Fin n → (Fin d → ℂ) →L[ℝ] ℂ), IsInsertion a b S S' M p v →
        IsInsertionSign (s a b) (s a (shiftEnd n b)) S S' M p v 1)
    {a : Fin d → ℝ} (ha : IsGeneric a) {S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {f : StripBorder d} (hS : IsPotential (-shiftEnd 1 a) (-a) S) (hf : IsModelFraming f S) :
    s (-shiftEnd 1 a) (-a) S f = flipSign (s a (shiftEnd 1 a)) S f := by
  have hS' : IsPotential a (shiftEnd 1 a) (flipField S) := by simpa using isPotential_flip hS
  have hf' : IsModelFraming (f.transport (flipOut d) (flipBack d)) (flipField S) :=
    (flipChange d).isFraming ⟨((stripModel d).realises _ _ S (isGeneric_neg (ha.shiftEnd 1))
      (isGeneric_neg ha) hS).isLinearMap,
      fun u hu => ((stripModel d).realises _ _ S (isGeneric_neg (ha.shiftEnd 1))
        (isGeneric_neg ha) hS).mapsTo ⟨u, hu⟩, fun _ hu => modelOperator_flip hu⟩ hf
  have e := sign_flip_shiftEnd_one hs hins ha hS' hf'
  rw [flipField_flipField, transport_flip_flip] at e
  exact e

variable {s : (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}
  {sgn : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}

/-- Read through the automorphism three times orientations are the given ones. -/
theorem rotateSign_three {a b c : Fin d → ℝ} {τ : SignFunction d} (ha : IsGeneric a)
    (hb : IsGeneric b) (hc : IsGeneric c) (h : IsTriangleModelSign a b c τ)
    {S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {f : StripBorder d}
    (hS : IsTrianglePotential a b c S) (hf : IsTriangleFraming f S) :
    rotateSign (rotateSign (rotateSign τ)) S f = τ S f := by
  show τ _ _ = τ S f
  rw [rotate_border_three hf.1 hf.2.1]
  exact h.congr ha hb hc hS (rotatePotential_three S) hf

/-- The opposite of an exact turn is exact. -/
theorem IsExactTurn.neg {φ : ℝ × ℝ → ℝ} {l m r : ℤ × ℤ} {R : ℝ} (h : IsExactTurn φ l m r R) :
    IsExactTurn (fun p => -φ p) (-l) (-m) (-r) R :=
  ⟨by simpa using h.toIsTurnPhase.combination h.toIsTurnPhase (-1) 0, h.nonneg,
    fun p hp ht => by simp [h.exact_left p hp ht]; ring,
    fun q hq ht => by simp [h.exact_corner q hq ht]; ring,
    fun p hp ht => by simp [h.exact_right p hp ht]; ring⟩

/-- **The turn laws of a multiplicative system.** -/
theorem isTriangleSignSystem_of_gluing (hs : IsSignSystem s)
    (hins : ∀ a b, IsGeneric a → IsGeneric b →
      ∀ (n : ℕ) (S S' M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (p : Fin n → ℝ × ℝ)
        (v : Fin n → (Fin d → ℂ) →L[ℝ] ℂ), IsInsertion a b S S' M p v →
        IsInsertionSign (s a b) (s a (shiftEnd n b)) S S' M p v 1)
    (hsgn : IsTriangleModelSigns sgn)
    (hin : ∀ a' a b c, IsGeneric a' → IsGeneric a → IsGeneric b → IsGeneric c →
      IsIncomingSign a' a b c (s a' a) (sgn a b c) (sgn a' b c) 1)
    (hout : ∀ a b c c', IsGeneric a → IsGeneric b → IsGeneric c → IsGeneric c' →
      IsOutgoingSign a b c c' (sgn a b c) (s c c') (sgn a b c') 1)
    (hcor : ∀ b' b a c, IsGeneric b' → IsGeneric b → IsGeneric a → IsGeneric c →
      IsCornerSign b' b a c (s b' b) (sgn a b c) (sgn a b' c) 1) :
    IsTriangleSignSystem s sgn := by
  have htwo : ∀ a b c, IsGeneric a → IsGeneric b → IsGeneric c →
      IsTriangleModelSign a b c (rotateSign (rotateSign (sgn b (-c) (-a)))) := by
    intro a b c ha hb hc
    have h₁ : IsTriangleModelSign (-c) a (-b) (rotateSign (sgn b (-c) (-a))) :=
      IsTriangleModelSign.rotate (by
        simpa using hsgn b (-c) (-a) hb (isGeneric_neg hc) (isGeneric_neg ha))
    exact h₁.rotate
  choose! ρ hρ using fun a b c (ha : IsGeneric a) (hb : IsGeneric b) (hc : IsGeneric c) =>
    (hsgn a b c ha hb hc).exists_eq_mul ha hb hc (htwo a b c ha hb hc)
  have hmiddle : ∀ a b c, IsGeneric a → IsGeneric b → IsGeneric c →
      ρ a (shiftEnd 1 b) c = ρ a b c := by
    intro a b c ha hb hc
    have hb' := hb.shiftEnd 1
    have h₁ : IsCornerSign (shiftEnd 1 b) b a c _ (rotateSign (rotateSign (sgn b (-c) (-a))))
        (rotateSign (rotateSign (sgn (shiftEnd 1 b) (-c) (-a)))) _ :=
      (hin _ b _ _ hb' hb (isGeneric_neg hc) (isGeneric_neg ha)).isCornerSign ha hb hb' hc
        (hsgn _ _ _ hb (isGeneric_neg hc) (isGeneric_neg ha))
        (hsgn _ _ _ hb' (isGeneric_neg hc) (isGeneric_neg ha))
    have h₂ := (hcor _ b a c hb' hb ha hc).scale (hρ a b c ha hb hc).1
      (τ := rotateSign (rotateSign (sgn b (-c) (-a))))
      (τ' := rotateSign (rotateSign (sgn (shiftEnd 1 b) (-c) (-a))))
      (μ' := ρ a (shiftEnd 1 b) c) (hρ a b c ha hb hc).2 (hρ a _ c ha hb' hc).2
    have e := h₁.unique h₂ hb' hb ha hc (hs.isModelSign _ b hb' hb) (htwo a b c ha hb hc)
    simp only [endParity_shiftEnd, CharTwo.add_self_eq_zero, ZMod.val_zero, mul_zero, pow_zero,
      mul_one] at e
    rcases (hρ a b c ha hb hc).1 with h | h <;> rw [h] at e ⊢ <;> linarith
  have hfirst : ∀ a b c, IsGeneric a → IsGeneric b → IsGeneric c →
      ρ (shiftEnd 1 a) b c = ρ a b c := by
    intro a b c ha hb hc
    have ha' := ha.shiftEnd 1
    obtain ⟨I, hI⟩ := exists_triangleParity (d := d)
    have h₁ := (hin a _ b c ha ha' hb hc).scale (hρ _ b c ha' hb hc).1
      (τ := rotateSign (rotateSign (sgn b (-c) (-shiftEnd 1 a))))
      (τ' := rotateSign (rotateSign (sgn b (-c) (-a)))) (μ' := ρ a b c)
      (hρ _ b c ha' hb hc).2 (hρ a b c ha hb hc).2
    rw [mul_one] at h₁
    have hA := isGeneric_neg ha'
    have hA' := isGeneric_neg ha
    have h₂ : IsOutgoingSign b (-c) (-shiftEnd 1 a) (-a)
        (rotateSign (rotateSign (rotateSign (sgn b (-c) (-shiftEnd 1 a)))))
        (flipSign (s a (shiftEnd 1 a)))
        (rotateSign (rotateSign (rotateSign (sgn b (-c) (-a))))) _ :=
      IsIncomingSign.rotate (s := s a (shiftEnd 1 a))
        (τ₀ := rotateSign (rotateSign (sgn b (-c) (-shiftEnd 1 a))))
        (τ₁ := rotateSign (rotateSign (sgn b (-c) (-a)))) (i := I (shiftEnd 1 a) b c)
        (by simpa using h₁) hb (isGeneric_neg hc) hA hA' (by simpa using htwo _ b c ha' hb hc)
        (by simpa using htwo a b c ha hb hc) (by simpa using hI _ b c ha' hb hc)
    have h₃ := (hout b (-c) _ _ hb (isGeneric_neg hc) hA hA').congr_strip
      (s' := flipSign (s a (shiftEnd 1 a)))
      fun S f hS hf => (flipSign_shiftEnd_one hs hins ha hS hf).symm
    have hM₀ := hsgn b (-c) _ hb (isGeneric_neg hc) hA
    have hM₁ := hsgn b (-c) _ hb (isGeneric_neg hc) hA'
    have h₄ := h₂.scale (μ := 1) (μ' := 1) (Or.inl rfl)
      (τ := sgn b (-c) (-shiftEnd 1 a)) (τ' := sgn b (-c) (-a))
      (fun S f hS hf => by
        rw [rotateSign_three hb (isGeneric_neg hc) hA hM₀ hS hf, one_mul])
      (fun S f hS hf => by
        rw [rotateSign_three hb (isGeneric_neg hc) hA' hM₁ hS hf, one_mul])
    have e := h₄.unique h₃ hb (isGeneric_neg hc) hA hA'
      (isModelSign_flip hA hA' (by simpa using hs.isModelSign a _ ha ha')) hM₀
    rw [neg_shiftEnd, endParity_shiftEnd] at e
    simp only [CharTwo.add_self_eq_zero, ZMod.val_zero, mul_zero, pow_zero, mul_one, one_mul] at e
    rcases (hρ a b c ha hb hc).1 with h | h <;> rw [h] at e ⊢ <;> linarith
  obtain ⟨Rs, hside⟩ := exists_isExactTurn_sidePhase
  obtain ⟨Rm, hmid⟩ := exists_isExactTurn_middlePhase
  have hside' := hside.neg
  have hmid' := hmid.neg
  obtain ⟨ηs, hηs⟩ := hside.exists_isTurnSign hs hsgn hin hout hcor
  obtain ⟨ηm, hηm⟩ := hmid.exists_isTurnSign hs hsgn hin hout hcor
  obtain ⟨ηs', hηs'⟩ := hside'.exists_isTurnSign hs hsgn hin hout hcor
  obtain ⟨ηm', hηm'⟩ := hmid'.exists_isTurnSign hs hsgn hin hout hcor
  obtain ⟨rfl, rfl⟩ := turnSign_eq_one hsgn
    (fun a b c ha hb hc S f hS hf => (hρ a b c ha hb hc).2 S f hS hf) hfirst hmiddle
    hηs hηm (by simpa using hηm')
  refine ⟨hsgn, hin, hout, hcor, fun a b c ha hb hc S f k hS hf => ?_,
    fun a b c ha hb hc S f k hS hf => ?_⟩
  · simpa [shiftEnd_zero] using hηs.turn_eq hside.toIsTurnPhase rfl rfl rfl hsgn
      ⟨ηs', by simpa using hηs'⟩ k ha hb hc hS hf
  · simpa [shiftEnd_zero] using hηm.turn_eq hmid.toIsTurnPhase rfl rfl rfl hsgn
      ⟨ηm', by simpa using hηm'⟩ k ha hb hc hS hf

end FarFloer.Signs
