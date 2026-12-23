import Canon.Lemmas.BandInsulator.HermitianPart
import Canon.Lemmas.FreeFermion.FlatContinuous

/-!
# The sign of a gapped field on a band

A Hermitian odd field on a band which is invertible on the band has a sign, which is a sign field;
the field is joined to its sign by gapped fields, and the sign is the only sign field that commutes
with it and makes the product positive on the band.

## Main definitions

* `KTheory.BandFrame.IsGapped`: gapped fields; `KTheory.BandFrame.flatField`: the sign.
-/

noncomputable section

open Matrix Bundle AltlandZirnbauer
open scoped unitInterval

namespace KTheory

open FreeFermion (cj cjVec sgn flat RangeInverse)

namespace BandFrame

variable {τ : EquivariantTwist} {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- A Hermitian odd field on a band which is invertible on the band. -/
structure IsGapped (B : BandFrame τ n) (h : τ.space → Matrix n n ℂ) : Prop where
  /-- It is odd. -/
  odd : B.IsOddField h
  /-- Its values are Hermitian. -/
  herm : ∀ x, (h x).IsHermitian
  /-- It is invertible on the band. -/
  unit : ∀ x, IsUnit (h x + (1 - B.P x))

/-- The sign of a field on a band. -/
def flatField (B : BandFrame τ n) (h : τ.space → Matrix n n ℂ) (x : τ.space) : Matrix n n ℂ :=
  flat (h x + (1 - B.P x)) * B.P x

variable {B : BandFrame τ n} {h : τ.space → Matrix n n ℂ}

/-- A sign field is gapped. -/
lemma IsSign.isGapped {A : τ.space → Matrix n n ℂ} (hA : B.IsSign A) : B.IsGapped A where
  odd := hA.odd
  herm := hA.herm
  unit x := IsUnit.of_mul_eq_one (A x + (1 - B.P x)) (by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one,
      Matrix.one_mul, hA.odd.mul_proj, hA.odd.proj_mul, hA.sq, B.idem]
    abel)

namespace IsGapped

variable (hh : B.IsGapped h)

include hh

/-- The completed field is Hermitian. -/
lemma isHermitian_add (x : τ.space) : (h x + (1 - B.P x)).IsHermitian :=
  (hh.herm x).add (isHermitian_one.sub (B.herm x))

/-- The sign of the completed field fixes the complement. -/
lemma flat_mul_compl (x : τ.space) :
    flat (h x + (1 - B.P x)) * (1 - B.P x) = 1 - B.P x := by
  rw [← FreeFermion.flat_intertwine (hh.isHermitian_add x) isHermitian_one (W := 1 - B.P x)
    (by simp [Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, hh.odd.mul_proj, B.idem]),
    FreeFermion.flat_one, Matrix.mul_one]

/-- The sign is the sign of the completed field, less the complement. -/
lemma flatField_eq (x : τ.space) :
    B.flatField h x = flat (h x + (1 - B.P x)) - (1 - B.P x) := by
  have e := hh.flat_mul_compl x
  rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_iff_eq_add] at e
  rw [flatField]
  conv_rhs => rw [e]
  abel

/-- The sign is Hermitian. -/
lemma isHermitian_flatField (x : τ.space) : (B.flatField h x).IsHermitian := by
  rw [hh.flatField_eq]
  exact (FreeFermion.isHermitian_flat (hh.isHermitian_add x)).sub
    (isHermitian_one.sub (B.herm x))

/-- The sign lies in the band. -/
lemma proj_mul_flatField (x : τ.space) : B.P x * B.flatField h x = B.flatField h x := by
  have e := congrArg conjTranspose (show B.flatField h x * B.P x = B.flatField h x by
    rw [flatField, Matrix.mul_assoc, B.idem])
  rwa [conjTranspose_mul, (hh.isHermitian_flatField x).eq, (B.herm x).eq] at e

/-- The sign squares to the projection. -/
lemma flatField_sq (x : τ.space) : B.flatField h x * B.flatField h x = B.P x := by
  conv_lhs => arg 1; rw [flatField]
  rw [Matrix.mul_assoc, hh.proj_mul_flatField, flatField, ← Matrix.mul_assoc,
    FreeFermion.flat_mul_flat (hh.isHermitian_add x) (hh.unit x), Matrix.one_mul]

/-- The sign commutes with the field. -/
lemma flatField_comm (x : τ.space) : B.flatField h x * h x = h x * B.flatField h x := by
  have e := (FreeFermion.flat_commute (h x + (1 - B.P x))).eq
  have e1 := congrArg conjTranspose (hh.flat_mul_compl x)
  rw [conjTranspose_mul, (isHermitian_one.sub (B.herm x)).eq,
    (FreeFermion.isHermitian_flat (hh.isHermitian_add x)).eq] at e1
  rw [Matrix.mul_add, Matrix.add_mul, hh.flat_mul_compl, e1, add_left_inj] at e
  rw [flatField, Matrix.mul_assoc, hh.odd.proj_mul, ← Matrix.mul_assoc, ← e, Matrix.mul_assoc,
    hh.odd.mul_proj]

/-- The sign is a sign field. -/
lemma isSign_flatField : B.IsSign (B.flatField h) := by
  refine ⟨⟨?_, hh.proj_mul_flatField, fun x => ?_, fun e x => ?_⟩, hh.isHermitian_flatField,
    hh.flatField_sq⟩
  · exact (FreeFermion.continuous_flat_comp
      (hh.odd.continuous.add (continuous_const.sub B.P.continuous)) hh.isHermitian_add
      hh.unit).matrix_mul B.P.continuous
  · rw [flatField, Matrix.mul_assoc, B.idem]
  · set y := τ.liftAct e x
    have hsy : (sgn (τ.parity e) • h y).IsHermitian := by
      rcases Int.units_eq_one_or (τ.parity e) with hp | hp <;> simp [hp, hh.herm y, (hh.herm y).neg]
    have hu : IsUnit (sgn (τ.parity e) • h y + (1 - B.P y)) := by
      rcases Int.units_eq_one_or (τ.parity e) with hp | hp
      · simpa [hp] using hh.unit y
      · have e1 : (h y + (1 - B.P y)) * (1 - (2 : ℂ) • B.P y) = -h y + (1 - B.P y) := by
          simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
            Matrix.mul_one, Matrix.mul_smul, hh.odd.mul_proj, B.idem]
          module
        have e2 : (1 - (2 : ℂ) • B.P y) * (1 - (2 : ℂ) • B.P y) = 1 := by
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
            Matrix.mul_smul, Matrix.smul_mul, B.idem]
          module
        simp only [hp, FreeFermion.sgn_neg_one, neg_one_smul]
        exact e1 ▸ (hh.unit y).mul (IsUnit.of_mul_eq_one _ e2)
    have key := FreeFermion.flat_intertwine (W := B.U e x)
      (hsy.add (isHermitian_one.sub (B.herm y)))
      (FreeFermion.isHermitian_cj (τ.antiFlag e) (hh.isHermitian_add x)) (by
        simp only [FreeFermion.cj_add, FreeFermion.cj_sub, FreeFermion.cj_one, Matrix.mul_add,
          Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
          B.mul_proj, y, B.proj_mul, hh.odd.equiv, Matrix.smul_mul])
    rw [FreeFermion.flat_cj _ (hh.isHermitian_add x)] at key
    have hs : flat (sgn (τ.parity e) • h y + (1 - B.P y)) * B.P y =
        sgn (τ.parity e) • (flat (h y + (1 - B.P y)) * B.P y) := by
      rcases Int.units_eq_one_or (τ.parity e) with hp | hp
      · simp [hp]
      · have hJ : flat (sgn (τ.parity e) • h y + (1 - B.P y)) =
            flat (h y + (1 - B.P y)) * (1 - (2 : ℂ) • B.P y) := by
          have hFP : flat (h y + (1 - B.P y)) * B.P y =
              B.P y * flat (h y + (1 - B.P y)) := by
            rw [← FreeFermion.flat_intertwine (hh.isHermitian_add y) (hh.isHermitian_add y)
              (W := B.P y) (by simp [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
                hh.odd.mul_proj, hh.odd.proj_mul, B.idem])]
          have hc : (1 - (2 : ℂ) • B.P y) * flat (h y + (1 - B.P y)) =
              flat (h y + (1 - B.P y)) * (1 - (2 : ℂ) • B.P y) := by
            simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
              Matrix.smul_mul, Matrix.mul_smul, hFP]
          have hX : sgn (τ.parity e) • h y + (1 - B.P y) =
              (h y + (1 - B.P y)) * (1 - (2 : ℂ) • B.P y) := by
            simp only [hp, FreeFermion.sgn_neg_one, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_sub,
              Matrix.one_mul, Matrix.mul_one, Matrix.mul_smul, hh.odd.mul_proj, B.idem]
            module
          have hE : (1 - (2 : ℂ) • B.P y) * (h y + (1 - B.P y)) =
              (h y + (1 - B.P y)) * (1 - (2 : ℂ) • B.P y) := by
            simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add,
              Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, hh.odd.mul_proj,
              hh.odd.proj_mul, B.idem]
            module
          have hE2 : (1 - (2 : ℂ) • B.P y) * (1 - (2 : ℂ) • B.P y) = 1 := by
            simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
              Matrix.mul_smul, Matrix.smul_mul, B.idem]
            module
          have hF := FreeFermion.flat_commute (h y + (1 - B.P y))
          refine (FreeFermion.eq_flat_of_commute (hsy.add (isHermitian_one.sub (B.herm y))) hu ?_ ?_
            fun v => ?_).symm
          · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (1 - (2 : ℂ) • B.P y), hc, Matrix.mul_assoc,
              hE2, Matrix.mul_one, FreeFermion.flat_mul_flat (hh.isHermitian_add y) (hh.unit y)]
          · rw [hX, Matrix.mul_assoc, ← Matrix.mul_assoc (1 - (2 : ℂ) • B.P y), hE,
              Matrix.mul_assoc (h y + _) (1 - (2 : ℂ) • B.P y), hE2, Matrix.mul_one, hF.eq,
              Matrix.mul_assoc (h y + _) (1 - (2 : ℂ) • B.P y),
              ← Matrix.mul_assoc (1 - (2 : ℂ) • B.P y), hc, Matrix.mul_assoc, hE2, Matrix.mul_one]
          · rw [hX, Matrix.mul_assoc, ← Matrix.mul_assoc (1 - (2 : ℂ) • B.P y), hc,
              Matrix.mul_assoc, hE2, Matrix.mul_one]
            rcases eq_or_ne v 0 with rfl | hv
            · simp
            · exact (FreeFermion.pos_mul_flat (hh.isHermitian_add y) (hh.unit y) hv).le
        rw [hJ, Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, B.idem, hp,
          FreeFermion.sgn_neg_one, show B.P y - (2 : ℂ) • B.P y = (-1 : ℂ) • B.P y by module,
          Matrix.mul_smul]
    show B.U e x * cj _ (B.flatField h x) = sgn (τ.parity e) • (B.flatField h y * B.U e x)
    rw [flatField, FreeFermion.cj_mul, ← Matrix.mul_assoc, key]
    calc flat (sgn (τ.parity e) • h y + (1 - B.P y)) * B.U e x * cj (τ.antiFlag e) (B.P x)
        = flat (sgn (τ.parity e) • h y + (1 - B.P y)) * B.P y * B.U e x := by
          rw [Matrix.mul_assoc, B.mul_proj, Matrix.mul_assoc, B.proj_mul]
      _ = _ := by rw [hs, Matrix.smul_mul]; rfl

/-- The product with the sign is positive on the band. -/
lemma pos_flatField (x : τ.space) {v : n → ℂ} (hv : B.P x *ᵥ v = v) (hv0 : v ≠ 0) :
    0 < (star v ⬝ᵥ ((h x * B.flatField h x) *ᵥ v)).re := by
  have e := FreeFermion.pos_mul_flat (hh.isHermitian_add x) (hh.unit x) hv0
  have e1 : (1 - B.P x) *ᵥ v = 0 := by rw [sub_mulVec, one_mulVec, hv, sub_self]
  have e2 : (1 - B.P x) * flat (h x + (1 - B.P x)) = flat (h x + (1 - B.P x)) * (1 - B.P x) := by
    rw [← FreeFermion.flat_intertwine (hh.isHermitian_add x) (hh.isHermitian_add x)
      (W := 1 - B.P x) (by simp [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
        hh.odd.mul_proj, hh.odd.proj_mul, B.idem])]
  rw [flatField, ← mulVec_mulVec, ← mulVec_mulVec, hv]
  rwa [Matrix.add_mul, add_mulVec, e2, ← mulVec_mulVec (M := flat _) (N := 1 - B.P x), e1,
    mulVec_zero, add_zero, ← mulVec_mulVec] at e

/-- An involution of the band that commutes with the field and makes it positive is the sign. -/
lemma flatField_unique {A : Matrix n n ℂ} (x : τ.space) (hl : B.P x * A = A) (hr : A * B.P x = A)
    (hsq : A * A = B.P x) (hc : A * h x = h x * A)
    (hp : ∀ v : n → ℂ, B.P x *ᵥ v = v → v ≠ 0 → 0 < (star v ⬝ᵥ ((h x * A) *ᵥ v)).re) :
    A = B.flatField h x := by
  have hS := hh.isSign_flatField
  set F := B.flatField h x with hF
  have hAF : A * F = F * A := by
    have e := FreeFermion.flat_intertwine (W := A) (hh.isHermitian_add x) (hh.isHermitian_add x)
      (by simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_one, Matrix.one_mul, hl, hr, hc])
    rw [hF, flatField, ← Matrix.mul_assoc, e, Matrix.mul_assoc, hr, Matrix.mul_assoc, hl]
  refine Matrix.ext_of_mulVec_single fun i => ?_
  set v := (A - F) *ᵥ Pi.single i (1 : ℂ) with hv
  have hPv : B.P x *ᵥ v = v := by
    rw [hv, mulVec_mulVec, Matrix.mul_sub, hl, hS.odd.proj_mul]
  have hsum : A *ᵥ v = -(F *ᵥ v) := by
    rw [eq_neg_iff_add_eq_zero, ← add_mulVec, hv, mulVec_mulVec,
      show (A + F) * (A - F) = 0 by
        rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, hsq, hS.sq, hAF]; abel,
      zero_mulVec]
  have h0 : v = 0 := by
    by_contra hne
    have h1 := hp v hPv hne
    have h2 := hh.pos_flatField x hPv hne
    rw [← mulVec_mulVec, hsum, mulVec_neg, mulVec_mulVec, dotProduct_neg, Complex.neg_re] at h1
    linarith
  rw [hv, sub_mulVec, sub_eq_zero] at h0
  exact h0

/-- A gapped field is joined to its sign by gapped fields. -/
theorem isGapped_segment (t : I) :
    B.IsGapped fun x => (1 - (t : ℝ) : ℂ) • h x + ((t : ℝ) : ℂ) • B.flatField h x := by
  have hA := hh.isSign_flatField
  refine ⟨⟨(hh.odd.continuous.const_smul (1 - (t : ℝ) : ℂ)).add
      (hA.odd.continuous.const_smul ((t : ℝ) : ℂ)), fun x => ?_, fun x => ?_, fun e x => ?_⟩,
    fun x => ?_, fun x => ?_⟩
  · simp [Matrix.mul_add, hh.odd.proj_mul, hA.odd.proj_mul]
  · simp [Matrix.add_mul, hh.odd.mul_proj, hA.odd.mul_proj]
  · simp only [FreeFermion.cj_add, FreeFermion.cj_smul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, hh.odd.equiv, hA.odd.equiv, smul_add, smul_smul]
    cases τ.antiFlag e <;> simp <;> module
  · exact ((hh.herm x).smul (by simp [IsSelfAdjoint])).add
      ((hA.herm x).smul (by simp [IsSelfAdjoint]))
  · have e : (1 - (t : ℝ) : ℂ) • h x + ((t : ℝ) : ℂ) • B.flatField h x + (1 - B.P x) =
        ((1 - (t : ℝ) : ℝ) : ℝ) • (h x + (1 - B.P x)) +
          (t : ℝ) • flat (h x + (1 - B.P x)) := by
      rw [hh.flatField_eq, ← Complex.coe_smul, ← Complex.coe_smul]
      push_cast
      module
    rw [e]
    exact FreeFermion.isUnit_segment_flat (hh.isHermitian_add x) (hh.unit x) t t.2

end IsGapped

/-- A sign field is its own sign. -/
lemma IsSign.flatField_eq {A : τ.space → Matrix n n ℂ} (hA : B.IsSign A) : B.flatField A = A :=
  funext fun x => (hA.isGapped.flatField_unique x (hA.odd.proj_mul x) (hA.odd.mul_proj x)
    (hA.sq x) rfl fun v hv hne => by
      rw [hA.sq, hv]
      open ComplexOrder in exact (Complex.pos_iff.1 (dotProduct_star_self_pos_iff.2 hne)).1).symm

/-- The sign depends continuously on a parameter. -/
lemma continuous_flatField {a : I → τ.space → Matrix n n ℂ}
    (hc : Continuous fun p : I × τ.space => a p.1 p.2) (ha : ∀ t, B.IsGapped (a t)) :
    Continuous fun p : I × τ.space => B.flatField (a p.1) p.2 :=
  (FreeFermion.continuous_flat_comp
    (hc.add (continuous_const.sub (B.P.continuous.comp continuous_snd)))
    (fun p => (ha p.1).isHermitian_add p.2) fun p => (ha p.1).unit p.2).matrix_mul
    (B.P.continuous.comp continuous_snd)

end BandFrame

end KTheory

end
