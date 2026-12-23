import Canon.Lemmas.BandInsulator.BandIso
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.UnitInterval

/-!
# Paths of odd fields on a band

A continuous family of odd involutions on a band over a compact space is conjugate by
intertwiners, and every odd involution is joined by a path to a Hermitian one.

## Main definitions

* `KTheory.BandFrame.flip`: the band with the action twisted by the parity.

## Main results

* `KTheory.BandFrame.exists_conj_of_path`: the ends of a path of gradations are conjugate.
* `KTheory.BandFrame.exists_path_hermitian`: a path to a Hermitian gradation.
-/

noncomputable section

open Matrix Bundle AltlandZirnbauer
open scoped Topology unitInterval

namespace KTheory

open FreeFermion (cj cjVec sgn RangeInverse)

namespace BandFrame

variable {τ : EquivariantTwist} {n : Type} [Fintype n] [DecidableEq n] (B : BandFrame τ n)

/-- The band with each partial isometry multiplied by the parity of its lift. -/
def flip : BandFrame τ n where
  P := B.P
  U e := sgn (τ.parity e) • B.U e
  herm := B.herm
  idem := B.idem
  proj_mul e x := by simp [B.proj_mul]
  mul_proj e x := by simp [B.mul_proj]
  isometry e x := by
    rcases Int.units_eq_one_or (τ.parity e) with h | h <;> simp [h, B.isometry]
  mul e e' x := by
    simp [EquivariantTwist.parity, FreeFermion.sgn_mul, B.mul, smul_smul, mul_comm]
  inl z x := by simp [EquivariantTwist.parity, B.inl]
  lift k x := by
    simp [EquivariantTwist.parity, τ.rightHom_lift, τ.paritySign_kernel _ k.2, B.lift]

/-- Odd fields are intertwiners into the flipped band. -/
lemma isOddField_iff {A : τ.space → Matrix n n ℂ} :
    B.IsOddField A ↔ B.Intertwines B.flip A := by
  constructor
  · intro h
    exact ⟨h.continuous, h.proj_mul, h.mul_proj, fun e x => by simp [flip, h.equiv, smul_smul]⟩
  · intro h
    refine ⟨h.continuous, h.proj_mul, h.mul_proj, fun e x => ?_⟩
    rw [← h.equiv]
    simp [flip, smul_smul]

/-- An odd involution is invertible on the band. -/
lemma IsOddField.rangeInverse {B : BandFrame τ n} {A : τ.space → Matrix n n ℂ}
    (h : B.IsOddField A) (hs : ∀ x, A x * A x = B.P x) (x : τ.space) :
    RangeInverse (B.P x) (B.P x) (A x) (A x) :=
  ⟨B.herm x, B.herm x, B.idem x, B.idem x, h.proj_mul x, h.mul_proj x, h.proj_mul x, h.mul_proj x,
    hs x, hs x⟩

/-- The product of two odd fields commutes with the action. -/
lemma IsOddField.mul {B : BandFrame τ n} {A A' : τ.space → Matrix n n ℂ}
    (h : B.IsOddField A) (h' : B.IsOddField A') :
    B.IsEvenField fun x => A x * A' x where
  continuous := h.continuous.matrix_mul h'.continuous
  proj_mul x := by rw [← Matrix.mul_assoc, h.proj_mul]
  mul_proj x := by rw [Matrix.mul_assoc, h'.mul_proj]
  equiv e x := by
    rw [FreeFermion.cj_mul, ← Matrix.mul_assoc, h.equiv, Matrix.smul_mul, Matrix.mul_assoc,
      h'.equiv, Matrix.mul_smul, smul_smul, FreeFermion.sgn_mul_self, one_smul, Matrix.mul_assoc]

/-- An even field added to a multiple of the projection, completed by the complement. -/
lemma intertwines_inv {K : τ.space → Matrix n n ℂ} (hK : B.IsEvenField K)
    (hu : ∀ x, IsUnit (K x + (1 - B.P x))) :
    B.Intertwines B (fun x => (K x + (1 - B.P x))⁻¹ * B.P x) ∧
      (∀ x, (K x + (1 - B.P x))⁻¹ * B.P x * K x = B.P x) ∧
      ∀ x, K x * ((K x + (1 - B.P x))⁻¹ * B.P x) = B.P x := by
  have hd : ∀ x, IsUnit (K x + (1 - B.P x)).det := fun x => (isUnit_iff_isUnit_det _).1 (hu x)
  have hKP : ∀ x, (K x + (1 - B.P x)) * B.P x = K x := fun x => by
    simp [Matrix.add_mul, Matrix.sub_mul, B.idem, hK.mul_proj]
  have hPK : ∀ x, B.P x * (K x + (1 - B.P x)) = K x := fun x => by
    simp [Matrix.mul_add, Matrix.mul_sub, B.idem, hK.proj_mul]
  have hl : ∀ x, (K x + (1 - B.P x))⁻¹ * K x = B.P x := fun x => by
    conv_lhs => arg 2; rw [← hKP]
    rw [← Matrix.mul_assoc, nonsing_inv_mul _ (hd x), Matrix.one_mul]
  have hr : ∀ x, K x * (K x + (1 - B.P x))⁻¹ = B.P x := fun x => by
    conv_lhs => arg 1; rw [← hPK]
    rw [Matrix.mul_assoc, mul_nonsing_inv _ (hd x), Matrix.mul_one]
  have hcomm : ∀ x, B.P x * (K x + (1 - B.P x))⁻¹ = (K x + (1 - B.P x))⁻¹ * B.P x := fun x =>
    calc _ = (K x + (1 - B.P x))⁻¹ * K x * (K x + (1 - B.P x))⁻¹ := by rw [hl]
      _ = _ := by rw [Matrix.mul_assoc, hr]
  refine ⟨⟨?_, fun x => ?_, fun x => ?_, fun e x => ?_⟩, fun x => ?_, fun x => ?_⟩
  · refine Continuous.matrix_mul (continuous_iff_continuousAt.2 fun x => ?_) B.P.continuous
    exact (continuousAt_matrix_inv _ (by
      rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ (hd x).ne_zero)).comp
      (hK.continuous.add (continuous_const.sub B.P.continuous)).continuousAt
  · rw [← Matrix.mul_assoc, hcomm, Matrix.mul_assoc, B.idem]
  · rw [Matrix.mul_assoc, B.idem]
  · rw [Matrix.mul_assoc _ (B.P _) (B.U e x), B.proj_mul]
    have key : (K (τ.liftAct e x) + (1 - B.P (τ.liftAct e x))) *
        (B.U e x * cj (τ.antiFlag e) ((K x + (1 - B.P x))⁻¹ * B.P x)) = B.U e x := by
      simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul, ← Matrix.mul_assoc, ← hK.equiv,
        B.proj_mul, sub_self, add_zero]
      rw [Matrix.mul_assoc, ← FreeFermion.cj_mul, ← Matrix.mul_assoc (K x), hr, B.idem, B.mul_proj]
    conv_rhs => rw [← key]
    rw [← Matrix.mul_assoc _ _ (B.U e x * _), nonsing_inv_mul _ (hd _), Matrix.one_mul]
  · rw [Matrix.mul_assoc, hK.proj_mul, hl]
  · rw [← Matrix.mul_assoc, hr, B.idem]

/-- An even field is an intertwiner of the band with itself. -/
lemma IsEvenField.intertwines {B : BandFrame τ n} {K : τ.space → Matrix n n ℂ}
    (h : B.IsEvenField K) : B.Intertwines B K :=
  ⟨h.continuous, h.proj_mul, h.mul_proj, h.equiv⟩

/-- Two gradations are conjugate by an invertible intertwiner. -/
def Conjugate (A A' : τ.space → Matrix n n ℂ) : Prop :=
  ∃ R R', B.Intertwines B R ∧ B.Intertwines B R' ∧ (∀ x, R' x * R x = B.P x) ∧
    (∀ x, R x * R' x = B.P x) ∧ ∀ x, A' x * R x = R x * A x

/-- Conjugacy is transitive. -/
lemma Conjugate.trans {A A' A'' : τ.space → Matrix n n ℂ} (h : B.Conjugate A A')
    (k : B.Conjugate A' A'') : B.Conjugate A A'' := by
  obtain ⟨R, R', hR, hR', hl, hr, ha⟩ := h
  obtain ⟨S, S', hS, hS', kl, kr, ka⟩ := k
  refine ⟨_, _, hS.comp hR, hR'.comp hS', fun x => ?_, fun x => ?_, fun x => ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (S' x), kl, hR.proj_mul, hl]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (R x), hr, hS'.proj_mul, kr]
  · rw [← Matrix.mul_assoc, ka, Matrix.mul_assoc, ha, Matrix.mul_assoc]

/-- Conjugacy is symmetric. -/
lemma Conjugate.symm {A A' : τ.space → Matrix n n ℂ} (hA : ∀ x, B.P x * A x = A x)
    (hA' : ∀ x, A' x * B.P x = A' x) (h : B.Conjugate A A') : B.Conjugate A' A := by
  obtain ⟨R, R', hR, hR', hl, hr, ha⟩ := h
  refine ⟨R', R, hR', hR, hr, hl, fun x => ?_⟩
  have := congrArg (fun C => R' x * C * R' x) (ha x)
  simp only [Matrix.mul_assoc, hr, hA'] at this
  rw [← Matrix.mul_assoc (R' x) (R x), hl, ← Matrix.mul_assoc, hA] at this
  exact this.symm

/-- The ends of a path of gradations are conjugate. -/
theorem exists_conj_of_path [CompactSpace τ.space] {A : I → τ.space → Matrix n n ℂ}
    (hc : Continuous fun p : I × τ.space => A p.1 p.2) (hA : ∀ t, B.IsOddField (A t))
    (hs : ∀ t x, A t x * A t x = B.P x) : B.Conjugate (A 0) (A 1) := by
  have step : ∀ s : I, ∀ᶠ t in 𝓝 s, B.Conjugate (A s) (A t) := by
    intro s
    let g : I → τ.space → Matrix n n ℂ := fun t x => (1 / 2 : ℂ) • (B.P x + A t x * A s x)
    have hg : Continuous fun p : I × τ.space => (g p.1 p.2 + (1 - B.P p.2)).det :=
      ((((B.P.continuous.comp continuous_snd).add
        (hc.matrix_mul ((hA s).continuous.comp continuous_snd))).const_smul (1 / 2 : ℂ)).add
        (continuous_const.sub (B.P.continuous.comp continuous_snd))).matrix_det
    have h1 : ∀ x, g s x + (1 - B.P x) = 1 := fun x => by
      simp only [g, hs]; module
    have hev : ∀ᶠ t in 𝓝 s, ∀ x ∈ (Set.univ : Set τ.space), (g t x + (1 - B.P x)).det ≠ 0 :=
      isCompact_univ.eventually_forall_of_forall_eventually fun x _ =>
        hg.continuousAt.eventually_ne (by
          show (g s x + (1 - B.P x)).det ≠ 0
          simp [h1 x])
    refine hev.mono fun t ht => ?_
    have hK : B.IsEvenField (g t) := by
      have hm := (hA t).mul (hA s)
      refine ⟨(B.P.continuous.add hm.continuous).const_smul (1 / 2 : ℂ), fun x => ?_, fun x => ?_,
        fun e x => ?_⟩
      · simp only [g, Matrix.mul_smul, Matrix.mul_add, B.idem, hm.proj_mul]
      · simp only [g, Matrix.smul_mul, Matrix.add_mul, B.idem, hm.mul_proj]
      · simp only [g, FreeFermion.cj_smul, FreeFermion.cj_add, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_add, Matrix.add_mul, B.isEvenField_P.equiv, hm.equiv]
        cases τ.antiFlag e <;> simp [map_ofNat]
    obtain ⟨hi, hl, hr⟩ := B.intertwines_inv hK fun x =>
      (isUnit_iff_isUnit_det _).2 (Ne.isUnit (ht x trivial))
    refine ⟨g t, _, hK.intertwines, hi, hl, hr, fun x => ?_⟩
    simp only [g, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
      (hA s).proj_mul, (hA t).mul_proj, ← Matrix.mul_assoc, hs]
    rw [Matrix.mul_assoc (A t x) (A s x), hs, (hA t).mul_proj, add_comm]
  refine PreconnectedSpace.induction₂' (fun s t => B.Conjugate (A s) (A t)) (fun s => ?_)
    ⟨fun _ _ _ h k => Conjugate.trans B h k⟩ 0 1
  exact (step s).mono fun t h => ⟨h, h.symm B (hA s).proj_mul (hA t).mul_proj⟩

/-- A combination of the identity with a positive matrix is invertible. -/
lemma isUnit_convex {K : Matrix n n ℂ} (hK : ∀ v : n → ℂ, v ≠ 0 → 0 < (star v ⬝ᵥ (K *ᵥ v)).re)
    {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) : IsUnit ((1 - r : ℂ) • 1 + (r : ℂ) • K) := by
  refine mulVec_injective_iff_isUnit.1 fun v w hvw => sub_eq_zero.1 (by_contra fun hne => ?_)
  have h := congrArg (fun u => (star (v - w) ⬝ᵥ u).re)
    (show ((1 - r : ℂ) • 1 + (r : ℂ) • K) *ᵥ (v - w) = 0 by
      rw [mulVec_sub, sub_eq_zero]; exact hvw)
  simp only [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul, Complex.add_re, dotProduct_zero, Complex.zero_re] at h
  have e1 : ((1 - r : ℂ) * (star (v - w) ⬝ᵥ (v - w))).re =
      (1 - r) * (star (v - w) ⬝ᵥ (v - w)).re := by
    rw [show (1 - r : ℂ) = ((1 - r : ℝ) : ℂ) by simp, Complex.re_ofReal_mul]
  rw [e1, Complex.re_ofReal_mul] at h
  have p1 : 0 < (star (v - w) ⬝ᵥ (v - w)).re := by
    open ComplexOrder in exact (Complex.pos_iff.1 (dotProduct_star_self_pos_iff.2 hne)).1
  nlinarith [hK _ hne]

/-- A path of gradations from any gradation to a Hermitian one. -/
theorem exists_path_hermitian {A : τ.space → Matrix n n ℂ} (hA : B.IsOddField A)
    (hs : ∀ x, A x * A x = B.P x) :
    ∃ F : I → τ.space → Matrix n n ℂ, (Continuous fun p : I × τ.space => F p.1 p.2) ∧
      (∀ t, B.IsOddField (F t)) ∧ (∀ t x, F t x * F t x = B.P x) ∧ (∀ x, F 0 x = A x) ∧
      ∀ x, (F 1 x).IsHermitian := by
  have hri := hA.rangeInverse hs
  set W := fun x => FreeFermion.polar (B.P x) (B.P x) (A x) with hW
  have hWh : ∀ x, (W x)ᴴ = W x := fun x => ((hri x).isHermitian_polar).eq
  have hW2 : ∀ x, W x * W x = B.P x := fun x => by
    have := (hri x).conjTranspose_mul_polar
    change (W x)ᴴ * W x = _ at this
    rwa [hWh x] at this
  have hWodd : B.IsOddField W := B.isOddField_iff.2
    ((B.isOddField_iff.1 hA).polar (B' := B.flip) (R' := A) hri)
  let K : τ.space → Matrix n n ℂ := fun x => A x * W x + (1 - B.P x)
  have hpos : ∀ x (v : n → ℂ), v ≠ 0 → 0 < (star v ⬝ᵥ (K x *ᵥ v)).re := fun x v hv => by
    have h := (hri x).pos_mul_polar hv
    change 0 < (star v ⬝ᵥ ((1 - B.P x + A x * (W x)ᴴ) *ᵥ v)).re at h
    rwa [hWh x, add_comm] at h
  let r : I → ℝ := fun t => (t : ℝ) / 2
  let G : I → τ.space → Matrix n n ℂ := fun t x => (1 - r t : ℂ) • 1 + (r t : ℂ) • K x
  have hGu : ∀ t x, IsUnit (G t x) := fun t x => isUnit_convex (hpos x)
    (by simp only [r]; linarith [t.2.1]) (by simp only [r]; linarith [t.2.2])
  have hd : ∀ t x, IsUnit (G t x).det := fun t x => (isUnit_iff_isUnit_det _).1 (hGu t x)
  have hGc : Continuous fun p : I × τ.space => G p.1 p.2 := by
    have hr : Continuous fun p : I × τ.space => (r p.1 : ℂ) :=
      Complex.continuous_ofReal.comp ((continuous_subtype_val.comp continuous_fst).div_const 2)
    exact ((continuous_const.sub hr).smul continuous_const).add (hr.smul
      (((hA.continuous.comp continuous_snd).matrix_mul (hWodd.continuous.comp continuous_snd)).add
        (continuous_const.sub (B.P.continuous.comp continuous_snd))))
  have hAW := hA.mul hWodd
  have hGP : ∀ t x, G t x * B.P x = B.P x * G t x := fun t x => by
    simp [G, K, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, B.idem,
      hAW.mul_proj, hAW.proj_mul]
  have hGiP : ∀ t x, (G t x)⁻¹ * B.P x = B.P x * (G t x)⁻¹ := fun t x => by
    conv_lhs => arg 2; rw [← Matrix.mul_one (B.P x), ← mul_nonsing_inv _ (hd t x)]
    rw [← Matrix.mul_assoc (B.P x), ← hGP, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      nonsing_inv_mul _ (hd t x), Matrix.one_mul]
  have hGU : ∀ t e x, B.U e x * cj (τ.antiFlag e) (G t x) =
      G t (τ.liftAct e x) * B.U e x := fun t e x => by
    simp only [G, K, FreeFermion.cj_add, FreeFermion.cj_smul, FreeFermion.cj_sub,
      FreeFermion.cj_one, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, B.mul_proj, B.proj_mul,
      hAW.equiv]
    cases τ.antiFlag e <;> simp
  have hGiU : ∀ t e x, B.U e x * cj (τ.antiFlag e) ((G t x)⁻¹) =
      (G t (τ.liftAct e x))⁻¹ * B.U e x := fun t e x => by
    conv_lhs => arg 1; rw [← Matrix.one_mul (B.U e x), ← nonsing_inv_mul _ (hd t (τ.liftAct e x))]
    rw [Matrix.mul_assoc (G t (τ.liftAct e x))⁻¹, ← hGU, Matrix.mul_assoc, Matrix.mul_assoc,
      ← FreeFermion.cj_mul, mul_nonsing_inv _ (hd t x), FreeFermion.cj_one, Matrix.mul_one]
  refine ⟨fun t x => (G t x)⁻¹ * A x * G t x, ?_, fun t => ⟨?_, fun x => ?_, fun x => ?_,
    fun e x => ?_⟩, fun t x => ?_, fun x => ?_, fun x => ?_⟩
  · refine (Continuous.matrix_mul ?_ (hA.continuous.comp continuous_snd)).matrix_mul hGc
    exact continuous_iff_continuousAt.2 fun p => (continuousAt_matrix_inv _ (by
      rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ (hd p.1 p.2).ne_zero)).comp
      hGc.continuousAt
  · exact (((continuous_iff_continuousAt.2 fun x => (continuousAt_matrix_inv _ (by
      rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ (hd t x).ne_zero)).comp
      (hGc.comp (Continuous.prodMk_right t)).continuousAt)).matrix_mul hA.continuous).matrix_mul
      (hGc.comp (Continuous.prodMk_right t))
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hGiP, Matrix.mul_assoc _ (B.P x), hA.proj_mul]
  · rw [Matrix.mul_assoc, hGP, ← Matrix.mul_assoc, Matrix.mul_assoc _ (A x), hA.mul_proj]
  · rw [FreeFermion.cj_mul, FreeFermion.cj_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      hGiU, Matrix.mul_assoc _ (B.U e x), hA.equiv, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_assoc _ _ (cj _ (G t x)), Matrix.mul_assoc _ (B.U e x) (cj _ (G t x)), hGU]
    simp only [Matrix.mul_assoc]
  · calc (G t x)⁻¹ * A x * G t x * ((G t x)⁻¹ * A x * G t x)
        = (G t x)⁻¹ * A x * (G t x * (G t x)⁻¹) * (A x * G t x) := by simp only [Matrix.mul_assoc]
      _ = (G t x)⁻¹ * (B.P x * G t x) := by
        rw [mul_nonsing_inv _ (hd t x), Matrix.mul_one, Matrix.mul_assoc, ← Matrix.mul_assoc (A x),
          hs]
      _ = B.P x := by
        rw [← hGP, ← Matrix.mul_assoc, nonsing_inv_mul _ (hd t x), Matrix.one_mul]
  · simp [G, r]
  · have e : A x * G 1 x = G 1 x * W x := by
      have hK : A x * K x = W x ∧ K x * W x = A x := by
        constructor
        · simp only [K, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one, hA.mul_proj, sub_self,
            add_zero, ← Matrix.mul_assoc, hs, hWodd.proj_mul]
        · simp only [K, Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul, hWodd.proj_mul, sub_self,
            add_zero, Matrix.mul_assoc, hW2, hA.mul_proj]
      simp only [G, r, Set.Icc.coe_one, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, hK.1, hK.2]
      norm_num
      rw [add_comm]
    show ((G 1 x)⁻¹ * A x * G 1 x).IsHermitian
    rw [Matrix.mul_assoc, e, ← Matrix.mul_assoc, nonsing_inv_mul _ (hd 1 x), Matrix.one_mul]
    exact hWh x

end BandFrame

end KTheory

end
