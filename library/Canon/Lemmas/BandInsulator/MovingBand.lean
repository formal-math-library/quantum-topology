import Canon.Lemmas.BandInsulator.BandPath

/-!
# Paths of bands

Along a path of graded bands the projections, the action of the group and the gradation may all
move. The ends are isomorphic, because the acting group is finite modulo the distinguished subgroup.

## Main results

* `KTheory.BandFrame.exists_conj_of_moving`: the ends of such a path are isomorphic.
-/

noncomputable section

open Matrix Topology unitInterval

namespace KTheory

open FreeFermion (cj sgn)

variable {τ : EquivariantTwist} {n : Type} [Fintype n] [DecidableEq n]

namespace BandFrame

/-- Elements over the distinguished subgroup act by their phases. -/
lemma U_kernel (B : BandFrame τ n) {h : τ.extension.carrier}
    (hk : τ.extension.ext.rightHom h ∈ τ.kernel) (x : τ.space) :
    B.U h x = kernelPhase τ h x • B.P x := by
  obtain ⟨k, z, rfl⟩ := exists_lift_mul_inl τ hk
  rw [B.mul, B.inl, τ.liftAct_inl, τ.antiFlag_lift, B.lift, kernelPhase_eq]
  simp [cj, smul_smul, B.idem, mul_comm]

variable (B B' : BandFrame τ n)

/-- The action of one band after the inverse action of another. -/
def compareAt (e : τ.extension.carrier) (x : τ.space) : Matrix n n ℂ :=
  B'.U e (τ.liftAct e⁻¹ x) * (B.U e (τ.liftAct e⁻¹ x))ᴴ

/-- It depends on the coset only. -/
lemma compareAt_mul {h : τ.extension.carrier} (hk : τ.extension.ext.rightHom h ∈ τ.kernel)
    (e : τ.extension.carrier) (x : τ.space) : compareAt B B' (e * h) x = compareAt B B' e x := by
  have hx : ∀ y, τ.liftAct h y = y := τ.act_kernel _ hk
  have hi : τ.liftAct (e * h)⁻¹ x = τ.liftAct e⁻¹ x := by
    rw [_root_.mul_inv_rev, τ.liftAct_mul]
    exact τ.act_kernel _ (by rw [map_inv]; exact τ.kernel.inv_mem hk) _
  have hc := conj_kernelPhase_mul τ h (τ.liftAct e⁻¹ x)
  have hU : ∀ B : BandFrame τ n, B.U (e * h) (τ.liftAct e⁻¹ x) =
      cjNum (τ.antiFlag e) (kernelPhase τ h (τ.liftAct e⁻¹ x)) • B.U e (τ.liftAct e⁻¹ x) := by
    intro B
    rw [B.mul, B.U_kernel hk, hx, FreeFermion.cj_smul, Matrix.mul_smul, B.mul_proj]
    rfl
  rw [compareAt, compareAt, hi, hU, hU, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul]
  convert one_smul ℂ _
  cases τ.antiFlag e
  · simpa [cjNum, mul_comm] using hc
  · simpa [cjNum, mul_comm] using hc

/-- Moving the point moves the element. -/
lemma compareAt_act (f e : τ.extension.carrier) (x : τ.space) :
    B'.U f x * cj (τ.antiFlag f) (compareAt B B' e x) * (B.U f x)ᴴ =
      compareAt B B' (f * e) (τ.liftAct f x) := by
  have hi : τ.liftAct (f * e)⁻¹ (τ.liftAct f x) = τ.liftAct e⁻¹ x := by
    rw [← τ.liftAct_mul, _root_.mul_inv_rev, inv_mul_cancel_right]
  have hx : τ.liftAct e (τ.liftAct e⁻¹ x) = x := by
    rw [← τ.liftAct_mul, mul_inv_cancel, EquivariantTwist.liftAct, map_one, τ.act_one]
  rw [compareAt, compareAt, hi, B.mul, B'.mul, hx, FreeFermion.cj_mul, conjTranspose_mul,
    FreeFermion.cj_conjTranspose]
  simp only [Matrix.mul_assoc]

variable [Fintype (τ.sym ⧸ τ.kernel)]

omit [Fintype n] [DecidableEq n] in
/-- Conjugation of a sum. -/
lemma cj_sum {ι : Type} (s : Finset ι) (b : Bool) (f : ι → Matrix n n ℂ) :
    cj b (∑ i ∈ s, f i) = ∑ i ∈ s, cj b (f i) :=
  map_sum (AddMonoidHom.mk' (cj b) (FreeFermion.cj_add b)) f s

/-- The average of the comparisons over the group. -/
def compare (x : τ.space) : Matrix n n ℂ :=
  (Fintype.card (τ.sym ⧸ τ.kernel) : ℂ)⁻¹ • ∑ q, compareAt B B' (cosetSec τ q) x

/-- The average commutes with the actions. -/
lemma intertwines_compare : B.Intertwines B' (compare B B') := by
  have hx : ∀ (e : τ.extension.carrier) (x : τ.space), τ.liftAct e (τ.liftAct e⁻¹ x) = x := by
    intro e x
    rw [← τ.liftAct_mul, mul_inv_cancel, EquivariantTwist.liftAct, map_one, τ.act_one]
  have hm : ∀ x, compare B B' x * B.P x = compare B B' x := fun x => by
    rw [compare, Matrix.smul_mul, Matrix.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun q _ => ?_
    have h := congrArg conjTranspose (B.proj_mul (cosetSec τ q) (τ.liftAct (cosetSec τ q)⁻¹ x))
    rw [hx, conjTranspose_mul, (B.herm x).eq] at h
    rw [compareAt, Matrix.mul_assoc, h]
  refine ⟨?_, fun x => ?_, hm, fun e x => ?_⟩
  · exact (continuous_finsetSum Finset.univ fun q _ =>
      ((B'.U (cosetSec τ q)).continuous.comp (τ.liftAct (cosetSec τ q)⁻¹).continuous).matrix_mul
        ((B.U (cosetSec τ q)).continuous.comp
          (τ.liftAct (cosetSec τ q)⁻¹).continuous).matrix_conjTranspose).const_smul
            (Fintype.card (τ.sym ⧸ τ.kernel) : ℂ)⁻¹
  · rw [compare, Matrix.mul_smul, Matrix.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun q _ => ?_
    have h := B'.proj_mul (cosetSec τ q) (τ.liftAct (cosetSec τ q)⁻¹ x)
    rw [hx] at h
    rw [compareAt, ← Matrix.mul_assoc, h]
  · have h : B'.U e x * cj (τ.antiFlag e) (compare B B' x) * (B.U e x)ᴴ =
        compare B B' (τ.liftAct e x) := by
      rw [compare, compare, FreeFermion.cj_smul, cj_sum, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
      congr 1
      · cases τ.antiFlag e <;> simp
      · refine Fintype.sum_equiv (Equiv.mulLeft (coset τ e)) _ _ fun q => ?_
        rw [compareAt_act, Equiv.coe_mulLeft,
          show e * cosetSec τ q = cosetSec τ (coset τ e * q) * cosetStep τ q e by
            simp [cosetStep, mul_assoc], compareAt_mul _ _ (cosetStep_mem τ q e)]
    rw [← h, Matrix.mul_assoc _ _ (B.U e x), B.isometry, Matrix.mul_assoc, ← FreeFermion.cj_mul,
      hm]

/-- A band is compared with itself by its projections. -/
lemma compare_self (x : τ.space) : compare B B x = B.P x := by
  have h : ∀ e, compareAt B B e x = B.P x := fun e => by
    rw [compareAt, B.coisometry, ← τ.liftAct_mul, mul_inv_cancel, EquivariantTwist.liftAct, map_one,
      τ.act_one]
  rw [compare, Finset.sum_congr rfl fun q _ => h _, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀, one_smul]
  exact Nat.cast_ne_zero.2 Fintype.card_ne_zero

omit [Fintype (τ.sym ⧸ τ.kernel)] in
variable {B B'} in
/-- A continuous inverse of an intertwiner is an intertwiner. -/
lemma Intertwines.inverse {R R' : τ.space → Matrix n n ℂ} (hR : B.Intertwines B' R)
    (hc : Continuous R') (hP : ∀ x, B.P x * R' x = R' x) (hP' : ∀ x, R' x * B'.P x = R' x)
    (hl : ∀ x, R' x * R x = B.P x) (hr : ∀ x, R x * R' x = B'.P x) : B'.Intertwines B R' := by
  refine ⟨hc, hP, hP', fun e x => ?_⟩
  have h := congrArg (fun C => R' (τ.liftAct e x) * C * cj (τ.antiFlag e) (R' x)) (hR.equiv e x)
  simp only [← Matrix.mul_assoc, hl, B.proj_mul] at h
  rw [← h, Matrix.mul_assoc _ _ (cj _ (R' x)), ← FreeFermion.cj_mul, hr, Matrix.mul_assoc,
    B'.mul_proj]

omit [Fintype (τ.sym ⧸ τ.kernel)] in
variable {B B'} in
/-- An intertwiner is invertible if it is so when completed between the complements. -/
lemma Intertwines.exists_inverse {K : τ.space → Matrix n n ℂ} (hK : B.Intertwines B' K)
    (hd : ∀ x, IsUnit (K x + (1 - B'.P x) * (1 - B.P x)).det) :
    ∃ R', B'.Intertwines B R' ∧ (∀ x, R' x * K x = B.P x) ∧ ∀ x, K x * R' x = B'.P x := by
  let M : τ.space → Matrix n n ℂ := fun x => K x + (1 - B'.P x) * (1 - B.P x)
  have hM : Continuous M := hK.continuous.add
    ((continuous_const.sub B'.P.continuous).matrix_mul (continuous_const.sub B.P.continuous))
  have hMP : ∀ x, M x * B.P x = K x := fun x => by
    have h : (1 - B.P x) * B.P x = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, B.idem, sub_self]
    rw [Matrix.add_mul, hK.mul_proj, Matrix.mul_assoc, h, Matrix.mul_zero, add_zero]
  have hPM : ∀ x, B'.P x * M x = K x := fun x => by
    have h : B'.P x * (1 - B'.P x) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, B'.idem, sub_self]
    rw [Matrix.mul_add, hK.proj_mul, ← Matrix.mul_assoc, h, Matrix.zero_mul, add_zero]
  have hl : ∀ x, (M x)⁻¹ * K x = B.P x := fun x => by
    rw [← hMP, ← Matrix.mul_assoc, nonsing_inv_mul _ (hd x), Matrix.one_mul]
  have hr : ∀ x, K x * (M x)⁻¹ = B'.P x := fun x => by
    rw [← hPM, Matrix.mul_assoc, mul_nonsing_inv _ (hd x), Matrix.mul_one]
  have hcomm : ∀ x, B.P x * (M x)⁻¹ = (M x)⁻¹ * B'.P x := fun x => by
    rw [← hl, Matrix.mul_assoc, hr]
  have hl' : ∀ x, (M x)⁻¹ * B'.P x * K x = B.P x := fun x => by
    rw [Matrix.mul_assoc, hK.proj_mul, hl]
  have hr' : ∀ x, K x * ((M x)⁻¹ * B'.P x) = B'.P x := fun x => by
    rw [← Matrix.mul_assoc, hr, B'.idem]
  refine ⟨fun x => (M x)⁻¹ * B'.P x, hK.inverse ?_ (fun x => ?_) (fun x => ?_) hl' hr', hl', hr'⟩
  · refine Continuous.matrix_mul (continuous_iff_continuousAt.2 fun x => ?_) B'.P.continuous
    exact (continuousAt_matrix_inv _ (by
      rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ (hd x).ne_zero)).comp hM.continuousAt
  · rw [← Matrix.mul_assoc, hcomm, Matrix.mul_assoc, B'.idem]
  · rw [Matrix.mul_assoc, B'.idem]

omit [Fintype (τ.sym ⧸ τ.kernel)] in
variable {B B'} in
/-- An intertwiner averaged with its conjugate by the gradations. -/
lemma Intertwines.symmetrize {T A A' : τ.space → Matrix n n ℂ} (hT : B.Intertwines B' T)
    (hA : B.IsOddField A) (hA' : B'.IsOddField A') (hs : ∀ x, A x * A x = B.P x)
    (hs' : ∀ x, A' x * A' x = B'.P x) :
    B.Intertwines B' (fun x => (1 / 2 : ℂ) • (T x + A' x * T x * A x)) ∧
      ∀ x, A' x * ((1 / 2 : ℂ) • (T x + A' x * T x * A x)) =
        (1 / 2 : ℂ) • (T x + A' x * T x * A x) * A x := by
  refine ⟨⟨?_, fun x => ?_, fun x => ?_, fun e x => ?_⟩, fun x => ?_⟩
  · exact (hT.continuous.add ((hA'.continuous.matrix_mul hT.continuous).matrix_mul
      hA.continuous)).const_smul (1 / 2 : ℂ)
  · rw [Matrix.mul_smul, Matrix.mul_add, hT.proj_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      hA'.proj_mul]
  · rw [Matrix.smul_mul, Matrix.add_mul, hT.mul_proj, Matrix.mul_assoc _ (A x), hA.mul_proj]
  · have h : B'.U e x * cj (τ.antiFlag e) (A' x * T x * A x) =
        A' (τ.liftAct e x) * T (τ.liftAct e x) * A (τ.liftAct e x) * B.U e x :=
      calc _ = B'.U e x * cj (τ.antiFlag e) (A' x) * cj (τ.antiFlag e) (T x) *
            cj (τ.antiFlag e) (A x) := by
            rw [FreeFermion.cj_mul, FreeFermion.cj_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
        _ = sgn (τ.parity e) • (A' (τ.liftAct e x) * T (τ.liftAct e x) *
            (B.U e x * cj (τ.antiFlag e) (A x))) := by
            rw [hA'.equiv, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc _ (B'.U e x),
              hT.equiv]
            simp only [Matrix.mul_assoc]
        _ = _ := by
            rw [hA.equiv, Matrix.mul_smul, smul_smul, FreeFermion.sgn_mul_self, one_smul]
            simp only [Matrix.mul_assoc]
    have h2 : ∀ b : Bool, (bif b then (starRingEnd ℂ) (1 / 2) else 1 / 2 : ℂ) = 1 / 2 := by
      rintro (_ | _) <;> simp [map_ofNat]
    rw [FreeFermion.cj_smul, h2, Matrix.mul_smul, FreeFermion.cj_add, Matrix.mul_add, hT.equiv, h,
      Matrix.smul_mul, Matrix.add_mul]
  · rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_assoc _ (A x) (A x), hs, Matrix.mul_assoc (A' x) (T x) (B.P x), hT.mul_proj,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, hs', hT.proj_mul, add_comm]

/-- Inverse intertwiners of two bands carry one gradation to the other. -/
def GradedConjugate (A A' : τ.space → Matrix n n ℂ) : Prop :=
  ∃ R R', B.Intertwines B' R ∧ B'.Intertwines B R' ∧ (∀ x, R' x * R x = B.P x) ∧
    (∀ x, R x * R' x = B'.P x) ∧ ∀ x, A' x * R x = R x * A x

omit [Fintype (τ.sym ⧸ τ.kernel)] in
variable {B B'} in
/-- The relation is symmetric. -/
lemma GradedConjugate.symm {A A' : τ.space → Matrix n n ℂ} (hA : ∀ x, B.P x * A x = A x)
    (hA' : ∀ x, A' x * B'.P x = A' x) (h : B.GradedConjugate B' A A') :
    B'.GradedConjugate B A' A := by
  obtain ⟨R, R', hR, hR', hl, hr, ha⟩ := h
  refine ⟨R', R, hR', hR, hr, hl, fun x => ?_⟩
  have := congrArg (fun C => R' x * C * R' x) (ha x)
  simp only [Matrix.mul_assoc, hr, hA'] at this
  rw [← Matrix.mul_assoc (R' x) (R x), hl, ← Matrix.mul_assoc, hA] at this
  exact this.symm

omit [Fintype (τ.sym ⧸ τ.kernel)] in
variable {B B'} in
/-- The relation is transitive. -/
lemma GradedConjugate.trans {B'' : BandFrame τ n} {A A' A'' : τ.space → Matrix n n ℂ}
    (h : B.GradedConjugate B' A A') (k : B'.GradedConjugate B'' A' A'') :
    B.GradedConjugate B'' A A'' := by
  obtain ⟨R, R', hR, hR', hl, hr, ha⟩ := h
  obtain ⟨S, S', hS, hS', kl, kr, ka⟩ := k
  refine ⟨_, _, hS.comp hR, hR'.comp hS', fun x => ?_, fun x => ?_, fun x => ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (S' x), kl, hR.proj_mul, hl]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (R x), hr, hS'.proj_mul, kr]
  · rw [← Matrix.mul_assoc, ka, Matrix.mul_assoc, ha, Matrix.mul_assoc]

/-- **The ends of a path of graded bands are isomorphic**, also when the projections and the action
of the group move along it. -/
theorem exists_conj_of_moving [CompactSpace τ.space] {B : I → BandFrame τ n}
    {A : I → τ.space → Matrix n n ℂ}
    (hU : ∀ e, Continuous fun p : I × τ.space => (B p.1).U e p.2)
    (hc : Continuous fun p : I × τ.space => A p.1 p.2) (hA : ∀ t, (B t).IsOddField (A t))
    (hs : ∀ t x, A t x * A t x = (B t).P x) : (B 0).GradedConjugate (B 1) (A 0) (A 1) := by
  have hP : Continuous fun p : I × τ.space => (B p.1).P p.2 :=
    (hU 1).congr fun p => (B p.1).U_one p.2
  have step : ∀ s : I, ∀ᶠ t in 𝓝 s, (B s).GradedConjugate (B t) (A s) (A t) := by
    intro s
    have hT : Continuous fun p : I × τ.space => compare (B s) (B p.1) p.2 :=
      (continuous_finsetSum Finset.univ fun q _ =>
        ((hU (cosetSec τ q)).comp (continuous_fst.prodMk
          ((τ.liftAct (cosetSec τ q)⁻¹).continuous.comp continuous_snd))).matrix_mul
            (((B s).U (cosetSec τ q)).continuous.comp
              ((τ.liftAct (cosetSec τ q)⁻¹).continuous.comp
                continuous_snd)).matrix_conjTranspose).const_smul
                  (Fintype.card (τ.sym ⧸ τ.kernel) : ℂ)⁻¹
    have hM : Continuous fun p : I × τ.space =>
        (1 / 2 : ℂ) • (compare (B s) (B p.1) p.2 +
          A p.1 p.2 * compare (B s) (B p.1) p.2 * A s p.2) +
            (1 - (B p.1).P p.2) * (1 - (B s).P p.2) :=
      ((hT.add ((hc.matrix_mul hT).matrix_mul
        ((hA s).continuous.comp continuous_snd))).const_smul (1 / 2 : ℂ)).add
          ((continuous_const.sub hP).matrix_mul
            (continuous_const.sub ((B s).P.continuous.comp continuous_snd)))
    have h1 : ∀ x, (1 / 2 : ℂ) • (compare (B s) (B s) x + A s x * compare (B s) (B s) x * A s x) +
        (1 - (B s).P x) * (1 - (B s).P x) = 1 := fun x => by
      rw [compare_self, (hA s).mul_proj, hs, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub,
        Matrix.mul_one, (B s).idem]
      module
    have hev : ∀ᶠ t in 𝓝 s, ∀ x ∈ (Set.univ : Set τ.space),
        ((1 / 2 : ℂ) • (compare (B s) (B t) x + A t x * compare (B s) (B t) x * A s x) +
          (1 - (B t).P x) * (1 - (B s).P x)).det ≠ 0 :=
      isCompact_univ.eventually_forall_of_forall_eventually fun x _ =>
        hM.matrix_det.continuousAt.eventually_ne (x := (s, x)) (y := 0) (by
          rw [h1 x, det_one]
          exact one_ne_zero)
    refine hev.mono fun t ht => ?_
    obtain ⟨hK, ha⟩ := (intertwines_compare (B s) (B t)).symmetrize (hA s) (hA t) (hs s) (hs t)
    obtain ⟨R', hR', hl, hr⟩ := hK.exists_inverse fun x => (ht x trivial).isUnit
    exact ⟨_, R', hK, hR', hl, hr, ha⟩
  refine PreconnectedSpace.induction₂' (fun s t => (B s).GradedConjugate (B t) (A s) (A t))
    (fun s => ?_) ⟨fun _ _ _ h k => h.trans k⟩ 0 1
  exact (step s).mono fun t h => ⟨h, h.symm (hA s).proj_mul (hA t).mul_proj⟩

end BandFrame

end KTheory

end
