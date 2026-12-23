import Canon.Lemmas.BandInsulator.Completion

/-!
# The Hermitian part of a gradation of a band

The polar part of an odd involution of a band is a sign field, natural for isometric intertwiners,
and every invertible intertwiner is joined to its polar part.

## Main definitions

* `KTheory.BandFrame.hermPart`: the Hermitian part.

## Main results

* `KTheory.BandFrame.exists_path_to_polar`: a path from an intertwiner to its polar part.
-/

noncomputable section

open Matrix Bundle AltlandZirnbauer
open scoped unitInterval

namespace KTheory

open FreeFermion (cj cjVec sgn RangeInverse)

namespace BandFrame

variable {τ : EquivariantTwist} {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- The polar part of an odd involution of a band. -/
def hermPart (B : BandFrame τ n) (A : τ.space → Matrix n n ℂ) (x : τ.space) : Matrix n n ℂ :=
  FreeFermion.polar (B.P x) (B.P x) (A x)

variable {B : BandFrame τ n} {B' : BandFrame τ m}

/-- The Hermitian part is a sign field. -/
lemma isSign_hermPart {A : τ.space → Matrix n n ℂ} (hA : B.IsOddField A)
    (hs : ∀ x, A x * A x = B.P x) : B.IsSign (B.hermPart A) where
  odd := B.isOddField_iff.2 ((B.isOddField_iff.1 hA).polar (B' := B.flip) (R' := A)
    (hA.rangeInverse hs))
  herm x := (hA.rangeInverse hs x).isHermitian_polar
  sq x := by
    have h := (hA.rangeInverse hs x).conjTranspose_mul_polar
    rwa [((hA.rangeInverse hs x).isHermitian_polar).eq] at h

/-- A sign field is its own Hermitian part. -/
lemma IsSign.hermPart_eq {A : τ.space → Matrix n n ℂ} (h : B.IsSign A) :
    B.hermPart A = A :=
  funext fun x => RangeInverse.polar_eq_self (by
    rw [(h.herm x).eq]; exact h.odd.rangeInverse h.sq x)

/-- The Hermitian part of a continuous family is continuous. -/
lemma continuous_hermPart {A : I → τ.space → Matrix n n ℂ}
    (hc : Continuous fun p : I × τ.space => A p.1 p.2) (hA : ∀ t, B.IsOddField (A t))
    (hs : ∀ t x, A t x * A t x = B.P x) :
    Continuous fun p : I × τ.space => B.hermPart (A p.1) p.2 :=
  FreeFermion.continuous_polar (B.P.continuous.comp continuous_snd)
    (B.P.continuous.comp continuous_snd) hc fun p => (hA p.1).rangeInverse (hs p.1) p.2

/-- An isometric intertwiner carries Hermitian parts to Hermitian parts. -/
lemma hermPart_conj {W : τ.space → Matrix m n ℂ} (hW : B.Intertwines B' W)
    (hl : ∀ x, (W x)ᴴ * W x = B.P x) (hr : ∀ x, W x * (W x)ᴴ = B'.P x)
    {A : τ.space → Matrix n n ℂ} (hA : B.IsOddField A) (hs : ∀ x, A x * A x = B.P x)
    (x : τ.space) :
    B'.hermPart (fun x => W x * A x * (W x)ᴴ) x = W x * B.hermPart A x * (W x)ᴴ := by
  have h₁ : W x * cj false (B.P x) = B'.P x * W x := by
    rw [FreeFermion.cj_false, hW.mul_proj, hW.proj_mul]
  have hA₁ : W x * A x * (W x)ᴴ * W x = W x * A x := by
    rw [Matrix.mul_assoc, hl, Matrix.mul_assoc, hA.mul_proj]
  have hA₂ : (A x)ᴴ * B.P x = (A x)ᴴ := by
    simpa [(B.herm x).eq] using congrArg conjTranspose (hA.proj_mul x)
  have key := FreeFermion.polar_intertwine (B.herm x) (B.herm x) (B'.herm x) (B'.herm x) false
    (R := A x) (R₂ := W x * A x * (W x)ᴴ) h₁ h₁ (by rw [FreeFermion.cj_false, hA₁]) (by
      rw [FreeFermion.cj_false, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
        Matrix.mul_assoc, Matrix.mul_assoc, hl, hA₂])
  rw [FreeFermion.cj_false] at key
  show FreeFermion.polar _ _ _ = _
  rw [hermPart, key, Matrix.mul_assoc, hr]
  have hv : RangeInverse (B'.P x) (B'.P x) (W x * A x * (W x)ᴴ) (W x * A x * (W x)ᴴ) := by
    have hWl : B'.P x * W x = W x := hW.proj_mul x
    have hWr : (W x)ᴴ * B'.P x = (W x)ᴴ := by
      simpa [(B'.herm x).eq] using congrArg conjTranspose hWl
    have hsq : W x * A x * (W x)ᴴ * (W x * A x * (W x)ᴴ) = B'.P x := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hA₁, Matrix.mul_assoc (W x) (A x) (A x), hs,
        hW.mul_proj, hr]
    exact ⟨B'.herm x, B'.herm x, B'.idem x, B'.idem x,
      by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hWl],
      by rw [Matrix.mul_assoc, hWr],
      by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hWl],
      by rw [Matrix.mul_assoc, hWr], hsq, hsq⟩
  exact hv.polar_mul.symm

/-- An invertible intertwiner is joined to its polar part by invertible intertwiners. -/
theorem exists_path_to_polar {R : τ.space → Matrix m n ℂ} {R' : τ.space → Matrix n m ℂ}
    (hR : B.Intertwines B' R) (h : ∀ x, RangeInverse (B.P x) (B'.P x) (R x) (R' x)) :
    ∃ S : I → τ.space → Matrix m n ℂ, ∃ S' : I → τ.space → Matrix n m ℂ,
      (Continuous fun p : I × τ.space => S p.1 p.2) ∧
      (Continuous fun p : I × τ.space => S' p.1 p.2) ∧
      (∀ t, B.Intertwines B' (S t)) ∧ (∀ t, B'.Intertwines B (S' t)) ∧
      (∀ t x, S' t x * S t x = B.P x) ∧ (∀ t x, S t x * S' t x = B'.P x) ∧
      (∀ x, S 0 x = R x) ∧ ∀ x, S 1 x = FreeFermion.polar (B.P x) (B'.P x) (R x) := by
  set W := fun x => FreeFermion.polar (B.P x) (B'.P x) (R x) with hWdef
  have hW : B.Intertwines B' W := hR.polar h
  have hWW : ∀ x, W x * (W x)ᴴ = B'.P x := fun x => (h x).polar_mul_conjTranspose
  have hWl : ∀ x, (W x)ᴴ * W x = B.P x := fun x => (h x).conjTranspose_mul_polar
  let K : I → τ.space → Matrix m m ℂ := fun t x =>
    (1 - (t : ℝ) : ℂ) • (R x * (W x)ᴴ) + ((t : ℝ) : ℂ) • B'.P x
  have hRW := hR.comp hW.adjoint
  have hKe : ∀ t, B'.IsEvenField (K t) := fun t => by
    refine ⟨(hRW.continuous.const_smul ((1 - (t : ℝ) : ℂ))).add
      (B'.P.continuous.const_smul ((t : ℝ) : ℂ)), fun x => ?_, fun x => ?_, fun e x => ?_⟩
    · simp only [K, Matrix.mul_add, Matrix.mul_smul, hRW.proj_mul, B'.idem]
    · simp only [K, Matrix.add_mul, Matrix.smul_mul, hRW.mul_proj, B'.idem]
    · simp only [K, FreeFermion.cj_add, FreeFermion.cj_smul, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_smul, Matrix.smul_mul, B'.isEvenField_P.equiv, hRW.equiv]
      cases τ.antiFlag e <;> simp
  have hu : ∀ t x, IsUnit (K t x + (1 - B'.P x)) := fun t x => by
    refine mulVec_injective_iff_isUnit.1 fun v w hvw => sub_eq_zero.1 (by_contra fun hne => ?_)
    have e : K t x + (1 - B'.P x) =
        (1 - (t : ℝ) : ℂ) • (1 - B'.P x + R x * (W x)ᴴ) + ((t : ℝ) : ℂ) • 1 := by
      simp only [K]; module
    have h0 : ((1 - (t : ℝ) : ℂ) • (1 - B'.P x + R x * (W x)ᴴ) + ((t : ℝ) : ℂ) • 1) *ᵥ (v - w) =
        0 := by
      rw [← e, mulVec_sub, sub_eq_zero]; exact hvw
    have h1 := congrArg (fun u => (star (v - w) ⬝ᵥ u).re) h0
    rw [show (1 - (t : ℝ) : ℂ) = ((1 - (t : ℝ) : ℝ) : ℂ) by simp] at h1
    simp only [add_mulVec _ ((((t : ℝ)) : ℂ) • (1 : Matrix m m ℂ)), smul_mulVec, one_mulVec,
      dotProduct_add, dotProduct_smul, smul_eq_mul, Complex.add_re, dotProduct_zero,
      Complex.zero_re, Complex.re_ofReal_mul] at h1
    have p1 : 0 < (star (v - w) ⬝ᵥ (v - w)).re := by
      open ComplexOrder in exact (Complex.pos_iff.1 (dotProduct_star_self_pos_iff.2 hne)).1
    have p2 : 0 < (star (v - w) ⬝ᵥ ((1 - B'.P x + R x * (W x)ᴴ) *ᵥ (v - w))).re :=
      (h x).pos_mul_polar hne
    rcases (t.2.1).eq_or_lt with ht | ht
    · rw [← ht] at h1; linarith
    · nlinarith [t.2.2]
  have hi := fun t => B'.intertwines_inv (hKe t) (hu t)
  have hKc : Continuous fun p : I × τ.space => K p.1 p.2 := by
    have ht : Continuous fun p : I × τ.space => (((p.1 : I) : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)
    exact ((continuous_const.sub ht).smul (hRW.continuous.comp continuous_snd)).add
      (ht.smul (B'.P.continuous.comp continuous_snd))
  refine ⟨fun t x => K t x * W x,
    fun t x => (W x)ᴴ * ((K t x + (1 - B'.P x))⁻¹ * B'.P x),
    hKc.matrix_mul (hW.continuous.comp continuous_snd), ?_,
    fun t => (hKe t).intertwines.comp hW, fun t => hW.adjoint.comp (hi t).1,
    fun t x => ?_, fun t x => ?_, fun x => ?_, fun x => ?_⟩
  · refine (hW.continuous.comp continuous_snd).matrix_conjTranspose.matrix_mul
      (Continuous.matrix_mul (continuous_iff_continuousAt.2 fun p => ?_)
        (B'.P.continuous.comp continuous_snd))
    exact (continuousAt_matrix_inv _ (by
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ ((isUnit_iff_isUnit_det _).1 (hu p.1 p.2)).ne_zero)).comp
      (hKc.add (continuous_const.sub (B'.P.continuous.comp continuous_snd))).continuousAt
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc ((K t x + _)⁻¹ * B'.P x), (hi t).2.1, hW.proj_mul,
      hWl]
  · rw [Matrix.mul_assoc (K t x), ← Matrix.mul_assoc (W x), hWW, (hi t).1.proj_mul, (hi t).2.2]
  · simp only [K, Set.Icc.coe_zero, Complex.ofReal_zero, sub_zero, one_smul, zero_smul, add_zero]
    rw [Matrix.mul_assoc, hWl, hR.mul_proj]
  · simp only [K, Set.Icc.coe_one, Complex.ofReal_one, sub_self, one_smul, zero_smul, zero_add]
    exact hW.proj_mul x

end BandFrame

end KTheory

end
