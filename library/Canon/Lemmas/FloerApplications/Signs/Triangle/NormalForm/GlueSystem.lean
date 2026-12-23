/-
Orientations on the triangle that the three gluings multiply with the sign one.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.GlueExist
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.GlueLaws
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.Normalisation
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.System

/-!
# Multiplicative systems of orientations

Any choice of orientations is multiplied by a sign at each gluing.  The signs at the two outer
corners multiply along nested gluings and commute; read through the automorphism, so do those at
the middle corner, with the parities of the ends.  So some change of the orientations removes all
of them.

## Main results

* `FarFloer.Signs.exists_multiplicative_system`: such orientations exist.
* `FarFloer.Signs.exists_isTriangleSignSystem`: and they are invariant under the turns.
-/

open Set HeegaardFloer SingularInstanton FloerAnalysis.Orientation
open FarFloer.ContactIndependence.TriangleOrientation (incomingBorder outgoingBorder)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {a' a b b' c c' : Fin d → ℝ} {t sgn sgn' : SignFunction d}

/-- A product of powers of minus one with exponents modulo two. -/
theorem neg_one_pow_val_mul (x y : ZMod 2) :
    ((-1 : ℤ) ^ (x.val * y.val)) = (-1) ^ (x * y).val := by
  fin_cases x <;> fin_cases y <;> rfl

/-- Powers of minus one add in exponents modulo two. -/
theorem neg_one_pow_val_add (x y : ZMod 2) :
    ((-1 : ℤ) ^ x.val) * (-1) ^ y.val = (-1) ^ (x + y).val := by
  fin_cases x <;> fin_cases y <;> rfl

/-- The parities of two opposite vectors add up as those of the vectors. -/
theorem endParity_neg_add (ha : IsGeneric a) (ha' : IsGeneric a') :
    endParity (-a) + endParity (-a') = endParity a + endParity a' := by
  have h : ∀ x : Fin d → ℝ, IsGeneric x → endParity (-x) = endParity x + (d : ZMod 2) := by
    intro x hx
    have hk : ∀ k, ⌊(-x) k / Real.pi⌋ = -⌊x k / Real.pi⌋ - 1 := fun k => by
      rw [Pi.neg_apply, neg_div, Int.floor_neg, (Int.ceil_eq_floor_add_one_iff_notMem _).2 ?_]
      · ring
      · rintro ⟨n, hn⟩
        exact hx k n (by field_simp at hn; linarith)
    simp only [endParity, hk, Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin]
    push_cast
    simp [CharTwo.neg_eq, CharTwo.sub_eq_add]
  rw [h a ha, h a' ha']
  have h2 : (2 : ZMod 2) = 0 := rfl
  linear_combination (d : ZMod 2) * h2

variable {I : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → ZMod 2}
  (hI : ∀ a b c, IsGeneric a → IsGeneric b → IsGeneric c → ∀ S f,
    IsTrianglePotential a b c S → IsTriangleFraming f S → ((f.m + f.n : ℕ) : ZMod 2) = I a b c)
include hI

/-- The parity after a gluing at the middle corner. -/
theorem IsCornerSign.parity {κ : ℤ} (h : IsCornerSign b' b a c t sgn sgn' κ) (hb' : IsGeneric b')
    (hb : IsGeneric b) (ha : IsGeneric a) (hc : IsGeneric c) :
    I a b' c = I a b c + (endParity b' + endParity b) := by
  obtain ⟨R, S, hS, hR⟩ := exists_static_trianglePotential a b c
  obtain ⟨f, hf⟩ := exists_isTriangleFraming ha hb hc hS
  obtain ⟨S', f', -, hS', hR', hf', -⟩ := exists_static_framed_windowed hb' hb
  obtain ⟨T, hT⟩ := h R S S' f f' hS hR hS' (hR'.mono hR.1) hf hf'
  obtain ⟨L, hL⟩ := exists_isTrianglePotential_cornerGlueField hS hR hS' (hR'.mono hR.1)
  rw [← hI a b' c ha hb' hc _ _ (hL _ (le_max_right T L)) (hT _ (le_max_left T L)).1,
    ← hI a b c ha hb hc S f hS hf, ← stripParity_eq hb' hb hS' hf']
  obtain ⟨m', n', ψ', Q', M'⟩ := f'
  obtain ⟨m, n, ψ, Q, M⟩ := f
  simp only [cornerModelBorder, Border.transport, Border.append, Border.m, Border.n]
  push_cast
  ring

/-- The parity after a gluing at the last corner. -/
theorem IsOutgoingSign.parity {κ : ℤ} (h : IsOutgoingSign a b c c' sgn t sgn' κ) (ha : IsGeneric a)
    (hb : IsGeneric b) (hc : IsGeneric c) (hc' : IsGeneric c') :
    I a b c' = I a b c + (endParity c + endParity c') := by
  obtain ⟨R, S, hS, hR⟩ := exists_static_trianglePotential a b c
  obtain ⟨f, hf⟩ := exists_isTriangleFraming ha hb hc hS
  obtain ⟨S', f', -, hS', hR', hf', -⟩ := exists_static_framed_windowed hc hc'
  obtain ⟨T, hT⟩ := h R S S' f f' hS hR hS' (hR'.mono hR.1) hf hf'
  obtain ⟨L, hL⟩ := exists_isTrianglePotential_outgoing a b c c' R
  have hX := (hL _ (le_max_right T L) S S' hS hR hS' (hR'.mono hR.1)).1
  rw [sideField_one] at hX
  rw [← hI a b c' ha hb hc' _ _ hX (hT _ (le_max_left T L)).1, ← hI a b c ha hb hc S f hS hf,
    ← stripParity_eq hc hc' hS' hf']
  obtain ⟨m', n', ψ', Q', M'⟩ := f'
  obtain ⟨m, n, ψ, Q, M⟩ := f
  simp only [outgoingBorder, Border.transport, Border.append, Border.m, Border.n]
  push_cast
  ring

omit hI

/-- Some sign is that of gluing at the first corner. -/
theorem exists_incomingUnit (ha' : IsGeneric a') (ha : IsGeneric a) (hb : IsGeneric b)
    (hc : IsGeneric c) (ht : IsModelSign a' a t) (h : IsTriangleModelSign a b c sgn)
    (h' : IsTriangleModelSign a' b c sgn') :
    ∃ u : ℤˣ, IsIncomingSign a' a b c t sgn sgn' u := by
  obtain ⟨κ, hκ, hk⟩ := exists_isSideSign (σ := -1) ha' ha hc hb (s := t) (sgn := sgn)
    (sgn' := sgn') (by simpa [firstOf_one, firstOf_neg_one] using ht)
    (by simpa [firstOf_one, firstOf_neg_one] using h)
    (by simpa [firstOf_one, firstOf_neg_one] using h')
  rcases hκ with rfl | rfl
  exacts [⟨1, isIncomingSign_iff.2 (by simpa using hk)⟩,
    ⟨-1, isIncomingSign_iff.2 (by simpa using hk)⟩]

/-- Some sign is that of gluing at the last corner. -/
theorem exists_outgoingUnit (ha : IsGeneric a) (hb : IsGeneric b) (hc : IsGeneric c)
    (hc' : IsGeneric c') (ht : IsModelSign c c' t) (h : IsTriangleModelSign a b c sgn)
    (h' : IsTriangleModelSign a b c' sgn') :
    ∃ u : ℤˣ, IsOutgoingSign a b c c' sgn t sgn' u := by
  obtain ⟨κ, hκ, hk⟩ := exists_isSideSign (σ := 1) hc' hc ha hb (s := t) (sgn := sgn)
    (sgn' := sgn') (by simpa [firstOf_one, firstOf_neg_one] using ht)
    (by simpa [firstOf_one, firstOf_neg_one] using h)
    (by simpa [firstOf_one, firstOf_neg_one] using h')
  rcases hκ with rfl | rfl
  exacts [⟨1, isOutgoingSign_iff.2 (by simpa using hk)⟩,
    ⟨-1, isOutgoingSign_iff.2 (by simpa using hk)⟩]

variable {s : (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}

/-- A system of signs glues with the sign one. -/
theorem isGlueSign_one (hs : IsSignSystem s) (ha : IsGeneric a) (hb : IsGeneric b)
    (hc : IsGeneric c) : IsGlueSign a b c (s a b) (s b c) (s a c) 1 := by
  intro R S S' f f' h₁ h₂ h₃ h₄ h₅ h₆
  simpa only [one_mul] using hs.glue a b c ha hb hc R S S' f f' h₁ h₂ h₃ h₄ h₅ h₆

/-- Orientations read through the automorphism are orientations. -/
theorem isTriangleModelSign_rotateSign (h : IsTriangleModelSign (-c) a (-b) sgn) :
    IsTriangleModelSign a b c (rotateSign sgn) :=
  h.rotate

variable {τ : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}
  (hτ : IsTriangleModelSigns τ) (hs : IsSignSystem s)

include hτ hs

/-- The sign at the middle corner, with the one read through the automorphism at the first. -/
theorem exists_cornerUnit (hb' : IsGeneric b') (hb : IsGeneric b) (ha : IsGeneric a)
    (hc : IsGeneric c) :
    ∃ u : ℤˣ, IsCornerSign b' b a c (s b' b) (τ a b c) (τ a b' c) u ∧
      IsIncomingSign b' b (-c) (-a) (s b' b) (rotateSign (τ a b c)) (rotateSign (τ a b' c))
        ((u : ℤ) * (-1) ^ (endParity a * (endParity b' + endParity b)).val) := by
  have hn := isGeneric_neg hc
  have hn' := isGeneric_neg ha
  have h₀ : IsTriangleModelSign b (-c) (-a) (rotateSign (τ a b c)) :=
    isTriangleModelSign_rotateSign (by simpa using hτ a b c ha hb hc)
  have h₁ : IsTriangleModelSign b' (-c) (-a) (rotateSign (τ a b' c)) :=
    isTriangleModelSign_rotateSign (by simpa using hτ a b' c ha hb' hc)
  obtain ⟨k, hk⟩ := exists_incomingUnit hb' hb hn hn' (hs.isModelSign b' b hb' hb) h₀ h₁
  have h₂' : IsCornerSign b' b a c (s b' b) (rotateSign (rotateSign (rotateSign (τ a b c))))
      (rotateSign (rotateSign (rotateSign (τ a b' c)))) _ :=
    hk.isCornerSign ha hb hb' hc h₀ h₁
  have h₂ := h₂'.scale
    (τ := τ a b c) (τ' := τ a b' c) (μ := 1) (μ' := 1) (Or.inl rfl)
    (fun S f hS hf => by rw [rotateSign_three ha hb hc (hτ a b c ha hb hc) hS hf, one_mul])
    (fun S f hS hf => by rw [rotateSign_three ha hb' hc (hτ a b' c ha hb' hc) hS hf, one_mul])
  rw [neg_one_pow_val_mul, mul_one, one_mul] at h₂
  refine ⟨k * (-1) ^ (endParity a * (endParity b' + endParity b)).val, by push_cast; exact h₂, ?_⟩
  push_cast
  rwa [mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, mul_one]

/-- **Multiplicative systems exist.** -/
theorem exists_multiplicative_system :
    ∃ sgn : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d,
      IsTriangleModelSigns sgn ∧
      (∀ a' a b c, IsGeneric a' → IsGeneric a → IsGeneric b → IsGeneric c →
        IsIncomingSign a' a b c (s a' a) (sgn a b c) (sgn a' b c) 1) ∧
      (∀ a b c c', IsGeneric a → IsGeneric b → IsGeneric c → IsGeneric c' →
        IsOutgoingSign a b c c' (sgn a b c) (s c c') (sgn a b c') 1) ∧
      ∀ b' b a c, IsGeneric b' → IsGeneric b → IsGeneric a → IsGeneric c →
        IsCornerSign b' b a c (s b' b) (sgn a b c) (sgn a b' c) 1 := by
  obtain ⟨I, hI⟩ := exists_triangleParity (d := d)
  have h2 : (2 : ZMod 2) = 0 := rfl
  choose! K₁ hK₁ using fun a' a b c (ha' : IsGeneric a') (ha : IsGeneric a) (hb : IsGeneric b)
      (hc : IsGeneric c) =>
    exists_incomingUnit ha' ha hb hc (hs.isModelSign a' a ha' ha) (hτ a b c ha hb hc)
      (hτ a' b c ha' hb hc)
  choose! K₂ hK₂ using fun b' b a c (hb' : IsGeneric b') (hb : IsGeneric b) (ha : IsGeneric a)
      (hc : IsGeneric c) => exists_cornerUnit hτ hs hb' hb ha hc
  choose! K₃ hK₃ using fun c c' a b (hc : IsGeneric c) (hc' : IsGeneric c') (ha : IsGeneric a)
      (hb : IsGeneric b) =>
    exists_outgoingUnit ha hb hc hc' (hs.isModelSign c c' hc hc') (hτ a b c ha hb hc)
      (hτ a b c' ha hb hc')
  have hT : ∀ a b c, IsGeneric a → IsGeneric b → IsGeneric c →
      IsTriangleModelSign b (-c) (-a) (rotateSign (τ a b c)) := fun a b c ha hb hc =>
    isTriangleModelSign_rotateSign (by simpa using hτ a b c ha hb hc)
  have hT₂ : ∀ a b c, IsGeneric a → IsGeneric b → IsGeneric c →
      IsTriangleModelSign (-c) a (-b) (rotateSign (rotateSign (τ a b c))) := fun a b c ha hb hc =>
    isTriangleModelSign_rotateSign (by simpa using hT a b c ha hb hc)
  refine (exists_normalisation IsGeneric (o := fun _ : Fin d => Real.pi / 2) isGeneric_halfPi
    (κ₁ := K₁) (κ₂ := K₂) (κ₃ := K₃) ?_ ?_ ?_ ?_ ?_ ?_).elim fun μ ⟨hμ₁, hμ₂, hμ₃⟩ => ?_
  · intro a'' a' a b c ha'' ha' ha hb hc
    exact Units.ext <| by
      push_cast
      exact mul_incomingSign_cocycle ha'' ha' ha hb hc (hs.isModelSign _ _ ha' ha)
        (hs.isModelSign _ _ ha'' ha') (hs.isModelSign _ _ ha'' ha)
        (isGlueSign_one hs ha'' ha' ha) (hτ a b c ha hb hc) (hτ a'' b c ha'' hb hc)
        (hK₁ a' a b c ha' ha hb hc) (hK₁ a'' a' b c ha'' ha' hb hc) (hK₁ a'' a b c ha'' ha hb hc)
  · intro b'' b' b a c hb'' hb' hb ha hc
    have e := mul_incomingSign_cocycle hb'' hb' hb (isGeneric_neg hc) (isGeneric_neg ha)
      (hs.isModelSign _ _ hb' hb) (hs.isModelSign _ _ hb'' hb') (hs.isModelSign _ _ hb'' hb)
      (isGlueSign_one hs hb'' hb' hb) (hT a b c ha hb hc) (hT a b'' c ha hb'' hc)
      (hK₂ b' b a c hb' hb ha hc).2 (hK₂ b'' b' a c hb'' hb' ha hc).2
      (hK₂ b'' b a c hb'' hb ha hc).2
    rw [mul_mul_mul_comm, neg_one_pow_val_add, show endParity a * (endParity b'' + endParity b') +
      endParity a * (endParity b' + endParity b) = endParity a * (endParity b'' + endParity b) by
        linear_combination endParity a * endParity b' * h2] at e
    exact Units.ext (mul_right_cancel₀ (pow_ne_zero _ (show (-1 : ℤ) ≠ 0 by norm_num))
      (by push_cast; exact e))
  · intro c c' c'' a b hc hc' hc'' ha hb
    exact Units.ext <| by
      push_cast
      exact mul_outgoingSign_cocycle ha hb hc hc' hc'' (hs.isModelSign _ _ hc hc')
        (hs.isModelSign _ _ hc' hc'') (hs.isModelSign _ _ hc hc'')
        (isGlueSign_one hs hc hc' hc'') (hτ a b c ha hb hc) (hτ a b c'' ha hb hc'')
        (hK₃ c c' a b hc hc' ha hb) (hK₃ c' c'' a b hc' hc'' ha hb)
        (hK₃ c c'' a b hc hc'' ha hb)
  · intro a' a b' b c ha' ha hb' hb hc
    have hm : IsModelSign (-(-a')) (-(-a)) (s a' a) := by
      simpa using hs.isModelSign a' a ha' ha
    have hsw : ∀ x, IsGeneric x → IsOutgoingSign x (-c) (-a) (-a') (rotateSign (τ a x c))
        (flipSign (s a' a)) (rotateSign (τ a' x c))
        ((K₁ a' a x c : ℤ) * (-1) ^ (I a x c * (endParity a + endParity a')).val) := by
      intro x hx
      have h : IsOutgoingSign x (-c) (-a) (-a') (rotateSign (τ a x c)) (flipSign (s a' a))
          (rotateSign (τ a' x c)) _ :=
        IsIncomingSign.rotate (s := s a' a) (τ₀ := τ a x c) (τ₁ := τ a' x c) (i := I a x c)
          (by simpa using hK₁ a' a x c ha' ha hx hc) hx (isGeneric_neg hc) (isGeneric_neg ha)
          (isGeneric_neg ha') (by simpa using hτ a x c ha hx hc)
          (by simpa using hτ a' x c ha' hx hc) (by simpa using hI a x c ha hx hc)
      rwa [endParity_neg_add ha ha', neg_one_pow_val_mul] at h
    have e := mul_incomingSign_outgoingSign hb' hb (isGeneric_neg hc)
      (isGeneric_neg ha) (isGeneric_neg ha') (hs.isModelSign _ _ hb' hb)
      (isModelSign_flip (isGeneric_neg ha) (isGeneric_neg ha') hm) (hT a b c ha hb hc)
      (hT a' b' c ha' hb' hc)
      (hK₂ b' b a c hb' hb ha hc).2 (hsw b' hb') (hsw b hb) (hK₂ b' b a' c hb' hb ha' hc).2
    rw [mul_mul_mul_comm, neg_one_pow_val_add, mul_mul_mul_comm, neg_one_pow_val_add,
      (hK₂ b' b a c hb' hb ha hc).1.parity hI hb' hb ha hc,
      show endParity a * (endParity b' + endParity b) +
        (I a b c + (endParity b' + endParity b)) * (endParity a + endParity a') =
          I a b c * (endParity a + endParity a') + endParity a' * (endParity b' + endParity b) by
        linear_combination endParity a * (endParity b' + endParity b) * h2] at e
    exact Units.ext (mul_right_cancel₀ (pow_ne_zero _ (show (-1 : ℤ) ≠ 0 by norm_num)) (by
      push_cast
      linear_combination -e))
  · intro a' a b c c' ha' ha hb hc hc'
    exact Units.ext <| by
      push_cast
      exact mul_incomingSign_outgoingSign ha' ha hb hc hc' (hs.isModelSign _ _ ha' ha)
        (hs.isModelSign _ _ hc hc') (hτ a b c ha hb hc) (hτ a' b c' ha' hb hc')
        (hK₁ a' a b c ha' ha hb hc) (hK₃ c c' a' b hc hc' ha' hb) (hK₃ c c' a b hc hc' ha hb)
        (hK₁ a' a b c' ha' ha hb hc')
  · intro a b' b c c' ha hb' hb hc hc'
    have hn := isGeneric_neg hc
    have hn' := isGeneric_neg hc'
    have hmb : IsModelSign (-(-b')) (-(-b)) (s b' b) := by
      simpa using hs.isModelSign b' b hb' hb
    have hout : ∀ z, IsGeneric z → IsOutgoingSign (-z) a (-b) (-b')
        (rotateSign (rotateSign (τ a b z))) (flipSign (s b' b)) (rotateSign (rotateSign (τ a b' z)))
        ((K₂ b' b a z : ℤ) * (-1) ^ (endParity a * (endParity b' + endParity b) +
          I b (-z) (-a) * (endParity b + endParity b')).val) := by
      intro z hz
      have h : IsOutgoingSign (-z) a (-b) (-b') (rotateSign (rotateSign (τ a b z)))
          (flipSign (s b' b)) (rotateSign (rotateSign (τ a b' z))) _ :=
        IsIncomingSign.rotate (s := s b' b) (τ₀ := rotateSign (τ a b z))
          (τ₁ := rotateSign (τ a b' z)) (i := I b (-z) (-a))
          (by simpa using (hK₂ b' b a z hb' hb ha hz).2) (isGeneric_neg hz) ha (isGeneric_neg hb)
          (isGeneric_neg hb') (by simpa using hT a b z ha hb hz)
          (by simpa using hT a b' z ha hb' hz)
          (by simpa using hI b (-z) (-a) hb (isGeneric_neg hz) (isGeneric_neg ha))
      rwa [endParity_neg_add hb hb', neg_one_pow_val_mul, mul_assoc, neg_one_pow_val_add] at h
    have hinc : ∀ y, IsGeneric y → IsIncomingSign (-c') (-c) a (-y) (flipSign (s c c'))
        (rotateSign (rotateSign (τ a y c))) (rotateSign (rotateSign (τ a y c')))
        ((K₃ c c' a y : ℤ) * (-1) ^ (I (-c) a (-y) * (endParity c + endParity c')).val) := by
      intro y hy
      have hm : IsModelSign (-c') (-c) (flipSign (s c c')) :=
        isModelSign_flip hn' hn (by simpa using hs.isModelSign c c' hc hc')
      obtain ⟨k, hk⟩ := exists_incomingUnit hn' hn ha (isGeneric_neg hy) hm (hT₂ a y c ha hy hc)
        (hT₂ a y c' ha hy hc')
      have h₀ : IsOutgoingSign a y c c' (rotateSign (rotateSign (rotateSign (τ a y c))))
          (flipSign (flipSign (s c c'))) (rotateSign (rotateSign (rotateSign (τ a y c')))) _ :=
        hk.rotate ha hy hc hc' (hT₂ a y c ha hy hc) (hT₂ a y c' ha hy hc')
          (hI (-c) a (-y) hn ha (isGeneric_neg hy))
      have h := (h₀.congr_strip
          (s' := s c c') fun S f hS hf => by
            show s c c' S f = s c c' (flipField (flipField S)) _
            rw [flipField_flipField, transport_flip_flip]).scale (μ := 1) (μ' := 1) (Or.inl rfl)
        (τ := τ a y c) (τ' := τ a y c')
        (fun S f hS hf => by rw [rotateSign_three ha hy hc (hτ a y c ha hy hc) hS hf, one_mul])
        (fun S f hS hf => by rw [rotateSign_three ha hy hc' (hτ a y c' ha hy hc') hS hf, one_mul])
      rw [neg_one_pow_val_mul, mul_one, one_mul] at h
      rw [(hK₃ c c' a y hc hc' ha hy).unique h ha hy hc hc' (hs.isModelSign c c' hc hc')
        (hτ a y c ha hy hc), mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, mul_one]
      exact hk
    have hm : IsModelSign (-c') (-c) (flipSign (s c c')) :=
      isModelSign_flip hn' hn (by simpa using hs.isModelSign c c' hc hc')
    have hu : IsModelSign (-b) (-b') (flipSign (s b' b)) :=
      isModelSign_flip (isGeneric_neg hb) (isGeneric_neg hb') hmb
    have e := mul_incomingSign_outgoingSign hn' hn ha (isGeneric_neg hb)
      (isGeneric_neg hb') hm hu (hT₂ a b c ha hb hc) (hT₂ a b' c' ha hb' hc') (hinc b hb)
      (hout c' hc') (hout c hc) (hinc b' hb')
    obtain ⟨u, hu₁⟩ := exists_outgoingUnit hn ha (isGeneric_neg hb) (isGeneric_neg hb') hu
      (hT₂ a b c ha hb hc) (hT₂ a b' c ha hb' hc)
    obtain ⟨w, hw, -⟩ := exists_cornerUnit (τ := fun a b c => rotateSign (τ (-c) a (-b)))
      (fun a b c ha hb hc => isTriangleModelSign_rotateSign
        (hτ _ _ _ (isGeneric_neg hc) ha (isGeneric_neg hb))) hs hn' hn hb (isGeneric_neg ha)
    rw [mul_mul_mul_comm, neg_one_pow_val_add, mul_mul_mul_comm, neg_one_pow_val_add,
      hw.parity hI hn' hn hb (isGeneric_neg ha), hu₁.parity hI hn ha (isGeneric_neg hb)
        (isGeneric_neg hb'), endParity_neg_add hb hb', endParity_neg_add hc' hc,
      show I (-c) a (-b) * (endParity c + endParity c') +
          (endParity a * (endParity b' + endParity b) +
            (I b (-c) (-a) + (endParity c' + endParity c)) * (endParity b + endParity b')) =
        endParity a * (endParity b' + endParity b) +
            I b (-c) (-a) * (endParity b + endParity b') +
          (I (-c) a (-b) + (endParity b + endParity b')) * (endParity c + endParity c') by
        ring] at e
    exact Units.ext (mul_right_cancel₀ (pow_ne_zero _ (show (-1 : ℤ) ≠ 0 by norm_num)) (by
      push_cast
      linear_combination -e))
  · refine ⟨fun a b c S f => (μ a b c : ℤ) * τ a b c S f, fun a b c ha hb hc =>
      (hτ a b c ha hb hc).const_mul (Int.isUnit_iff.1 (μ a b c).isUnit),
      fun a' a b c ha' ha hb hc => ?_, fun a b c c' ha hb hc hc' => ?_,
      fun b' b a c hb' hb ha hc => ?_⟩
    · have h := (hK₁ a' a b c ha' ha hb hc).scale (Int.isUnit_iff.1 (μ a b c).isUnit)
        (τ := fun S f => (μ a b c : ℤ) * τ a b c S f)
        (τ' := fun S f => (μ a' b c : ℤ) * τ a' b c S f) (μ' := (μ a' b c : ℤ))
        (fun _ _ _ _ => rfl) fun _ _ _ _ => rfl
      rwa [mul_assoc, ← Units.val_mul, hμ₁ a' a b c ha' ha hb hc, ← Units.val_mul,
        Int.units_mul_self, Units.val_one] at h
    · have h := (hK₃ c c' a b hc hc' ha hb).scale (Int.isUnit_iff.1 (μ a b c).isUnit)
        (τ := fun S f => (μ a b c : ℤ) * τ a b c S f)
        (τ' := fun S f => (μ a b c' : ℤ) * τ a b c' S f) (μ' := (μ a b c' : ℤ))
        (fun _ _ _ _ => rfl) fun _ _ _ _ => rfl
      rwa [mul_assoc, ← Units.val_mul, hμ₃ c c' a b hc hc' ha hb, ← Units.val_mul,
        Int.units_mul_self, Units.val_one] at h
    · have h := (hK₂ b' b a c hb' hb ha hc).1.scale (Int.isUnit_iff.1 (μ a b c).isUnit)
        (τ := fun S f => (μ a b c : ℤ) * τ a b c S f)
        (τ' := fun S f => (μ a b' c : ℤ) * τ a b' c S f) (μ' := (μ a b' c : ℤ))
        (fun _ _ _ _ => rfl) fun _ _ _ _ => rfl
      rwa [mul_assoc, ← Units.val_mul, hμ₂ b' b a c hb' hb ha hc, ← Units.val_mul,
        Int.units_mul_self, Units.val_one] at h

omit hτ hs in
/-- **Systems of signs on the triangle exist**, for each normalised system of signs on the
strip. -/
theorem exists_isTriangleSignSystem (hs : IsSignSystem s)
    (hins : ∀ a b, IsGeneric a → IsGeneric b →
      ∀ (n : ℕ) (S S' M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (p : Fin n → ℝ × ℝ)
        (v : Fin n → (Fin d → ℂ) →L[ℝ] ℂ), IsInsertion a b S S' M p v →
        IsInsertionSign (s a b) (s a (shiftEnd n b)) S S' M p v 1) :
    ∃ sgn : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d,
      IsTriangleSignSystem s sgn := by
  classical
  have h : ∀ a b c : Fin d → ℝ, ∃ τ : SignFunction d, IsGeneric a → IsGeneric b → IsGeneric c →
      IsTriangleModelSign a b c τ := fun a b c => by
    by_cases hg : IsGeneric a ∧ IsGeneric b ∧ IsGeneric c
    · obtain ⟨τ, hτ⟩ := exists_isTriangleModelSign hg.1 hg.2.1 hg.2.2
      exact ⟨τ, fun _ _ _ => hτ⟩
    · exact ⟨fun _ _ => 1, fun ha hb hc => (hg ⟨ha, hb, hc⟩).elim⟩
  choose τ hτ using h
  obtain ⟨sgn, hsgn, hin, hout, hcor⟩ :=
    exists_multiplicative_system (τ := τ) (fun a b c => hτ a b c) hs
  exact ⟨sgn, isTriangleSignSystem_of_gluing hs hins hsgn hin hout hcor⟩

end FarFloer.Signs
