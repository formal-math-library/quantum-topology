import Canon.AlgebraicGeometry.EllipticCurve.Weierstrass.Universal
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Polynomial.Laurent

noncomputable section

open MvPolynomial DualNumber

namespace WeierstrassCurve

/-- Universal property, existence: every Weierstrass curve is the base change of the universal one
along its classifying map. -/
theorem universal_map_classifyingHom {R : Type*} [CommRing R] (W : WeierstrassCurve R) :
    universal.map W.classifyingHom = W := by
  ext <;> simp [universal, classifyingHom]

/-- Universal property, uniqueness: a ring map along which the universal curve becomes `W` is the
classifying map of `W`. -/
theorem classifyingHom_unique {R : Type*} [CommRing R] (W : WeierstrassCurve R)
    (f : MvPolynomial (Fin 5) ℤ →+* R) (h : universal.map f = W) : f = W.classifyingHom := by
  subst h
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
  · have hC := map_intCast (MvPolynomial.C : ℤ →+* MvPolynomial (Fin 5) ℤ) r
    rw [Int.cast_id] at hC
    rw [hC, map_intCast, map_intCast]
  · fin_cases i <;> simp [classifyingHom, universal]

/-- Non-instance: the universal curve is not elliptic (its discriminant is not a unit of
`ℤ[a₁, …, a₆]`: it vanishes at the cuspidal curve `y² = x³`), so the group law lives on the
regular points only. -/
theorem not_isElliptic_universal : ¬ universal.IsElliptic := fun h => by
  have hu := h.isUnit.map (classifyingHom (⟨0, 0, 0, 0, 0⟩ : WeierstrassCurve ℤ))
  rw [← map_Δ, universal_map_classifyingHom] at hu
  simp [Δ, b₂, b₄, b₆, b₈] at hu

variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)

private theorem aeval_polynomial_chart :
    aeval (![X 0, 1, X 1] : Fin 3 → MvPolynomial (Fin 2) R) W.toProjective.polynomial =
      X 1 + C W.a₁ * X 0 * X 1 + C W.a₃ * X 1 ^ 2 -
        (X 0 ^ 3 + C W.a₂ * X 0 ^ 2 * X 1 + C W.a₄ * X 0 * X 1 ^ 2 + C W.a₆ * X 1 ^ 3) := by
  simp [Projective.polynomial]

/-- The `R`-algebra map from the chart at infinity to `R[ε]`, `z ↦ ε`, `w ↦ 0` (the tangent
vector `∂/∂z` at `e`; well defined because the equation is `w - z³ + ⋯`). -/
def tangentAtInfinity : W.InfinityChart →ₐ[R] R[ε] :=
  Ideal.Quotient.liftₐ _ (aeval ![ε, 0]) fun a ha => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    simp [aeval_polynomial_chart, pow_succ, eps_mul_eps]

private theorem tangentAtInfinity_mk (p : MvPolynomial (Fin 2) R) :
    W.tangentAtInfinity (Ideal.Quotient.mk _ p) = aeval ![ε, 0] p :=
  rfl

private theorem fst_tangentAtInfinity {x : W.InfinityChart} (hx : x ∈ W.zeroSectionIdeal) :
    (W.tangentAtInfinity x).fst = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx => rcases hx with rfl | rfl <;> simp [tangentAtInfinity_mk]
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul a x _ hx => simp [hx]

/-- The functional `ψ : ω → R`, `[z] ↦ 1`, induced by `∂/∂z` at `e`. -/
def dzDual : Module.Dual R W.HodgeLine :=
  Ideal.Cotangent.lift (TrivSqZeroExt.sndHom R R ∘ₗ W.tangentAtInfinity.toLinearMap ∘ₗ
    (W.zeroSectionIdeal.subtype.restrictScalars R)) fun x y => by
      simp [fst_tangentAtInfinity W x.2, fst_tangentAtInfinity W y.2]

/-- Test (sign of `u`): `∂/∂z` at `e` pairs the invariant differential `dx/(2y + a₁x + a₃)` to
`-1`, i.e. `u = -dz` at `e` for `z = x/y` (Silverman's `u = dz` for `z = -x/y`). -/
theorem dzDual_invariantDifferential : W.dzDual W.invariantDifferential = -1 := by
  simp [invariantDifferential, dzDual, tangentAtInfinity_mk]

/-- Test (ω is not zero): over any nonzero ring the invariant differential is a nonzero element of
`ω`; `∂/∂z` at `e` pairs it to `-1`. -/
theorem invariantDifferential_ne_zero [Nontrivial R] : W.invariantDifferential ≠ 0 := fun h => by
  have := W.dzDual_invariantDifferential
  rw [h, map_zero] at this
  exact zero_ne_one (neg_eq_zero.1 this.symm).symm

/-- Characterisation (ω has rank one, not two): the class of `w = 1/y` vanishes in `ω = I/I²`,
because the curve equation gives `w ≡ z³` modulo `I²`. -/
theorem toCotangent_w_eq_zero :
    W.zeroSectionIdeal.toCotangent ⟨Ideal.Quotient.mk _ (X 1), Ideal.subset_span (by simp)⟩ =
      0 := by
  rw [Ideal.toCotangent_eq_zero, pow_two]
  have hz : (Ideal.Quotient.mk _ (X 0) : W.InfinityChart) ∈ W.zeroSectionIdeal :=
    Ideal.subset_span (by simp)
  have hw : (Ideal.Quotient.mk _ (X 1) : W.InfinityChart) ∈ W.zeroSectionIdeal :=
    Ideal.subset_span (by simp)
  have key : (Ideal.Quotient.mk _ (X 1) : W.InfinityChart) = Ideal.Quotient.mk _
      (X 0 ^ 3 + C W.a₂ * X 0 ^ 2 * X 1 + C W.a₄ * X 0 * X 1 ^ 2 + C W.a₆ * X 1 ^ 3 -
        C W.a₁ * X 0 * X 1 - C W.a₃ * X 1 ^ 2) := by
    rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    refine Ideal.mem_span_singleton'.2 ⟨1, ?_⟩
    rw [one_mul, aeval_polynomial_chart]
    ring
  show (Ideal.Quotient.mk _ (X 1) : W.InfinityChart) ∈ W.zeroSectionIdeal * W.zeroSectionIdeal
  rw [key]
  simp only [map_add, map_sub, map_mul, map_pow]
  refine sub_mem (sub_mem (add_mem (add_mem (add_mem ?_ ?_) ?_) ?_) ?_) ?_
  · rw [pow_succ]; exact Ideal.mul_mem_mul (Ideal.pow_mem_of_mem _ hz 2 two_pos) hz
  · exact Ideal.mul_mem_mul (Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ hz 2 two_pos)) hw
  · exact Ideal.mul_mem_mul (Ideal.mul_mem_left _ _ hz) (Ideal.pow_mem_of_mem _ hw 2 two_pos)
  · have hw3 : (Ideal.Quotient.mk _ (X 1) : W.InfinityChart) ^ 3 ∈ W.zeroSectionIdeal *
        W.zeroSectionIdeal := by
      rw [pow_succ]; exact Ideal.mul_mem_mul (Ideal.pow_mem_of_mem _ hw 2 two_pos) hw
    exact Ideal.mul_mem_left _ _ hw3
  · exact Ideal.mul_mem_mul (Ideal.mul_mem_left _ _ hz) hw
  · exact Ideal.mul_mem_left _ _ (by rw [pow_two]; exact Ideal.mul_mem_mul hw hw)

private theorem mk_X_smul_hodgeLine (i : Fin 2) (m : W.HodgeLine) :
    (Ideal.Quotient.mk _ (X i) : W.InfinityChart) • m = 0 := by
  obtain ⟨x, rfl⟩ := W.zeroSectionIdeal.toCotangent_surjective m
  rw [← LinearMap.map_smul, Ideal.toCotangent_eq_zero, pow_two]
  have hX : (Ideal.Quotient.mk _ (X i) : W.InfinityChart) ∈ W.zeroSectionIdeal := by
    fin_cases i <;> exact Ideal.subset_span (by simp)
  exact Ideal.mul_mem_mul hX x.2

private theorem chart_smul_mem_span (a : W.InfinityChart) {m : W.HodgeLine}
    (hm : m ∈ Submodule.span R {W.invariantDifferential}) :
    a • m ∈ Submodule.span R {W.invariantDifferential} := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  induction p using MvPolynomial.induction_on with
  | C r =>
    have h : (Ideal.Quotient.mk _ (C r) : W.InfinityChart) • m = r • m :=
      algebraMap_smul W.InfinityChart r m
    rw [h]; exact Submodule.smul_mem _ r hm
  | add p q hp hq =>
    have h : (Ideal.Quotient.mk _ (p + q) : W.InfinityChart) • m =
        (Ideal.Quotient.mk _ p : W.InfinityChart) • m +
          (Ideal.Quotient.mk _ q : W.InfinityChart) • m :=
      (congrArg (· • m) (map_add _ p q)).trans
        (add_smul (Ideal.Quotient.mk _ p : W.InfinityChart) (Ideal.Quotient.mk _ q) m)
    rw [h]; exact add_mem hp hq
  | mul_X p i _ =>
    have h : (Ideal.Quotient.mk _ (p * X i) : W.InfinityChart) • m = 0 :=
      (congrArg (· • m) ((map_mul _ p (X i)).trans (mul_comm _ _))).trans <|
        (mul_smul (Ideal.Quotient.mk _ (X i) : W.InfinityChart) (Ideal.Quotient.mk _ p) m).trans <|
          by rw [smul_comm, W.mk_X_smul_hodgeLine i m, smul_zero]
    rw [h]; exact zero_mem _

/-- Characterisation (ω is generated by `u`): `Span_R {u} = ω`. -/
theorem span_invariantDifferential : Submodule.span R {W.invariantDifferential} = ⊤ := by
  rw [eq_top_iff]
  rintro m -
  obtain ⟨⟨x, hx⟩, rfl⟩ := W.zeroSectionIdeal.toCotangent_surjective m
  induction hx using Submodule.span_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · have h : W.zeroSectionIdeal.toCotangent ⟨_, Ideal.subset_span (Set.mem_insert _ _)⟩ =
          -W.invariantDifferential := by simp [invariantDifferential]
      rw [h]; exact neg_mem (Submodule.subset_span rfl)
    · rw [toCotangent_w_eq_zero]; exact zero_mem _
  | zero => exact (W.zeroSectionIdeal.toCotangent.map_zero).symm ▸ zero_mem _
  | add x y hx' hy' hx hy =>
    exact (W.zeroSectionIdeal.toCotangent.map_add ⟨x, hx'⟩ ⟨y, hy'⟩).symm ▸ add_mem hx hy
  | smul a x hx' hx =>
    exact (W.zeroSectionIdeal.toCotangent.map_smul a ⟨x, hx'⟩).symm ▸
      W.chart_smul_mem_span a hx

/-- Characterisation (ω is free of rank one on `u`): `ℓ = -ψ(ℓ) u` for every `ℓ ∈ ω`. -/
theorem eq_smul_invariantDifferential (l : W.HodgeLine) :
    l = -W.dzDual l • W.invariantDifferential := by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1
    (W.span_invariantDifferential ▸ Submodule.mem_top : l ∈ Submodule.span R _)
  simp [dzDual_invariantDifferential]

/-- Characterisation (`ω^∨` is free of rank one on `-ψ`): `φ = φ(u) · (-ψ)`. -/
theorem dual_eq_smul (φ : Module.Dual R W.HodgeLine) :
    φ = φ W.invariantDifferential • -W.dzDual := by
  ext l
  conv_lhs => rw [W.eq_smul_invariantDifferential l]
  simp [mul_comm]

/-- Characterisation (`A_* = A[u^{±1}]` in its easiest instance): the invariant differential is a
unit of `A_*`: `u · ψ = -1` with `ψ ∈ A_{-2}`. -/
theorem isUnit_ofHodge_invariantDifferential :
    IsUnit (SectionRing.ofHodge W W.invariantDifferential) := by
  have hrel : (Ideal.Quotient.mk _ (SymmetricAlgebra.ι R _ (W.invariantDifferential, 0) *
      SymmetricAlgebra.ι R _ (0, W.dzDual)) : W.SectionRing) =
      Ideal.Quotient.mk _ (algebraMap R _ (W.dzDual W.invariantDifferential)) :=
    Ideal.Quotient.eq.2 (Ideal.subset_span ⟨(W.invariantDifferential, W.dzDual), rfl⟩)
  simp only [dzDual_invariantDifferential, map_neg, map_one, map_mul] at hrel
  have h2 : SectionRing.ofHodge W W.invariantDifferential * SectionRing.ofDual W W.dzDual =
      -1 := hrel
  have h3 : IsUnit (SectionRing.ofHodge W W.invariantDifferential *
      SectionRing.ofDual W W.dzDual) := by
    rw [h2]; exact (isUnit_one : IsUnit (1 : W.SectionRing)).neg
  exact isUnit_of_mul_isUnit_left h3

/-- Degree check: the invariant differential lies in `A_2` (`sections 1`). -/
theorem ofHodge_invariantDifferential_mem_sections :
    SectionRing.ofHodge W W.invariantDifferential ∈ W.sections 1 :=
  Submodule.subset_span ⟨fun _ => W.invariantDifferential, by simp⟩

/-- Degree check: the dual generator `ψ` lies in `A_{-2}` (`sections (-1)`), not in `A_2`. -/
theorem ofDual_dzDual_mem_sections : SectionRing.ofDual W W.dzDual ∈ W.sections (-1) :=
  Submodule.subset_span ⟨fun _ => W.dzDual, by simp⟩

private theorem ofHodge_mul_ofDual (l : W.HodgeLine) (φ : Module.Dual R W.HodgeLine) :
    SectionRing.ofHodge W l * SectionRing.ofDual W φ = algebraMap R W.SectionRing (φ l) :=
  Ideal.Quotient.eq.2 (Ideal.subset_span ⟨(l, φ), rfl⟩)

private theorem ofHodge_eq (l : W.HodgeLine) : SectionRing.ofHodge W l =
    algebraMap R W.SectionRing (-W.dzDual l) * SectionRing.ofHodge W W.invariantDifferential := by
  conv_lhs => rw [W.eq_smul_invariantDifferential l]
  exact (map_smul _ _ _).trans (Algebra.smul_def _ _)

private theorem ofDual_eq (φ : Module.Dual R W.HodgeLine) : SectionRing.ofDual W φ =
    algebraMap R W.SectionRing (φ W.invariantDifferential) * SectionRing.ofDual W (-W.dzDual) := by
  conv_lhs => rw [W.dual_eq_smul φ]
  exact (map_smul _ _ _).trans (Algebra.smul_def _ _)

/-- `A_* → R[T, T⁻¹]`, `ℓ ↦ -ψ(ℓ) T`, `φ ↦ φ(u) T⁻¹`. -/
def toLaurent : W.SectionRing →ₐ[R] LaurentPolynomial R :=
  Ideal.Quotient.liftₐ _ (SymmetricAlgebra.lift (LinearMap.coprod
    (LinearMap.toSpanSingleton R _ (-LaurentPolynomial.T 1) ∘ₗ W.dzDual)
    (LinearMap.toSpanSingleton R _ (LaurentPolynomial.T (-1)) ∘ₗ
      Module.Dual.eval R _ W.invariantDifferential))) fun a ha => by
    induction ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨l, φ⟩, rfl⟩ := hx
      simp only [map_sub, map_mul, SymmetricAlgebra.lift_ι_apply, AlgHom.commutes, sub_eq_zero]
      conv_rhs => rw [W.eq_smul_invariantDifferential l]
      have hT : (LaurentPolynomial.T 1 * LaurentPolynomial.T (-1) : LaurentPolynomial R) = 1 := by
        rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
      simp only [LinearMap.coprod_apply, LinearMap.comp_apply, map_zero, add_zero, zero_add,
        LinearMap.toSpanSingleton_apply, Module.Dual.eval_apply, map_smul, smul_eq_mul,
        LaurentPolynomial.smul_eq_C_mul, LaurentPolynomial.algebraMap_apply,
        Algebra.algebraMap_self, RingHom.id_apply, map_mul, map_neg]
      linear_combination (-(LaurentPolynomial.C (W.dzDual l) *
        LaurentPolynomial.C (φ W.invariantDifferential))) * hT
    | zero => simp
    | add x y _ _ hx hy => simp [hx, hy]
    | smul a x _ hx => simp [hx]

/-- Characterisation (`A_*` does not collapse): `R → A_*` is injective. -/
theorem algebraMap_sectionRing_injective : Function.Injective (algebraMap R W.SectionRing) := by
  intro a b h
  have h' := congrArg W.toLaurent h
  simp only [AlgHom.commutes, LaurentPolynomial.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply] at h'
  rw [← Polynomial.toLaurent_C, ← Polynomial.toLaurent_C] at h'
  exact Polynomial.C_injective (Polynomial.toLaurent_injective h')

/-- Characterisation (`A_*` does not collapse): over a nonzero ring `A_*` is a nonzero ring. -/
theorem nontrivial_sectionRing [Nontrivial R] : Nontrivial W.SectionRing :=
  W.algebraMap_sectionRing_injective.nontrivial

private theorem ofHodge_mul_ofDual_neg_dzDual :
    SectionRing.ofHodge W W.invariantDifferential * SectionRing.ofDual W (-W.dzDual) = 1 := by
  have h2 : (-W.dzDual) W.invariantDifferential = 1 := by simp [dzDual_invariantDifferential]
  exact (W.ofHodge_mul_ofDual _ _).trans ((congrArg (algebraMap R W.SectionRing) h2).trans
    (map_one _))

/-- `u` as a unit of `A_*`, with inverse `-ψ ∈ A_{-2}`. -/
def unitU : W.SectionRingˣ where
  val := SectionRing.ofHodge W W.invariantDifferential
  inv := SectionRing.ofDual W (-W.dzDual)
  val_inv := W.ofHodge_mul_ofDual_neg_dzDual
  inv_val := (mul_comm _ _).trans W.ofHodge_mul_ofDual_neg_dzDual

private theorem val_unitU_zpow_ofNat (k : ℕ) : (↑(W.unitU ^ (k : ℤ)) : W.SectionRing) =
    SectionRing.ofHodge W W.invariantDifferential ^ k :=
  (congrArg Units.val (zpow_natCast W.unitU k)).trans (Units.val_pow_eq_pow_val _ _)

private theorem val_unitU_zpow_negSucc (k : ℕ) : (↑(W.unitU ^ Int.negSucc k) : W.SectionRing) =
    SectionRing.ofDual W (-W.dzDual) ^ (k + 1) :=
  (congrArg Units.val ((zpow_negSucc W.unitU k).trans (inv_pow W.unitU (k + 1)).symm)).trans
    (Units.val_pow_eq_pow_val _ _)

private theorem mem_of_eq {S : Submodule R W.SectionRing} {a b : W.SectionRing} (e : a = b)
    (h : b ∈ S) : a ∈ S :=
  e ▸ h

private theorem sections_le (n : ℤ) :
    W.sections n ≤ Submodule.span R {(↑(W.unitU ^ n) : W.SectionRing)} := by
  cases n with
  | ofNat k =>
    refine Submodule.span_le.2 ?_
    rintro _ ⟨v, rfl⟩
    have : ∏ i, SectionRing.ofHodge W (v i) = algebraMap R W.SectionRing (∏ i, -W.dzDual (v i)) *
        SectionRing.ofHodge W W.invariantDifferential ^ k := by
      simp only [W.ofHodge_eq (v _), Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, map_prod]
    exact W.mem_of_eq (this.trans ((congrArg _ (W.val_unitU_zpow_ofNat k).symm).trans
      (Algebra.smul_def _ _).symm)) (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  | negSucc k =>
    refine Submodule.span_le.2 ?_
    rintro _ ⟨v, rfl⟩
    have : ∏ i, SectionRing.ofDual W (v i) =
        algebraMap R W.SectionRing (∏ i, v i W.invariantDifferential) *
          SectionRing.ofDual W (-W.dzDual) ^ (k + 1) := by
      simp only [W.ofDual_eq (v _), Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, map_prod]
    exact W.mem_of_eq (this.trans ((congrArg _ (W.val_unitU_zpow_negSucc k).symm).trans
      (Algebra.smul_def _ _).symm)) (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))

private theorem unitU_zpow_mem_sections (n : ℤ) :
    (↑(W.unitU ^ n) : W.SectionRing) ∈ W.sections n := by
  cases n with
  | ofNat k =>
    refine W.mem_of_eq (W.val_unitU_zpow_ofNat k)
      (Submodule.subset_span ⟨fun _ => W.invariantDifferential, ?_⟩)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  | negSucc k =>
    refine W.mem_of_eq (W.val_unitU_zpow_negSucc k)
      (Submodule.subset_span ⟨fun _ => -W.dzDual, ?_⟩)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Characterisation (`A_*` is graded): `A_{2n} · A_{2m} ⊆ A_{2(n+m)}`. -/
theorem sections_mul_le (n m : ℤ) : W.sections n * W.sections m ≤ W.sections (n + m) := by
  refine Submodule.mul_le.2 fun a ha b hb => ?_
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (W.sections_le n ha)
  obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.1 (W.sections_le m hb)
  refine W.mem_of_eq ((congrArg₂ (· * ·) hc.symm hd.symm).trans <|
    (smul_mul_smul_comm c _ d _).trans (congrArg ((c * d) • ·)
    ((Units.val_mul _ _).symm.trans (congrArg Units.val (zpow_add W.unitU n m).symm))))
    (Submodule.smul_mem _ _ (W.unitU_zpow_mem_sections (n + m)))

/-- Degree check: `c₄ ∈ A_8`. -/
theorem c₄Form_mem_sections : W.c₄Form ∈ W.sections 4 := by
  have h : SectionRing.ofHodge W W.invariantDifferential ^ 4 ∈ W.sections 4 :=
    Submodule.subset_span ⟨fun _ => W.invariantDifferential, by simp⟩
  have h' := Submodule.smul_mem (W.sections 4) W.c₄ h
  convert h' using 1
  exact (Algebra.smul_def _ _).symm

/-- Degree check: `c₆ ∈ A_12`. -/
theorem c₆Form_mem_sections : W.c₆Form ∈ W.sections 6 := by
  have h : SectionRing.ofHodge W W.invariantDifferential ^ 6 ∈ W.sections 6 :=
    Submodule.subset_span ⟨fun _ => W.invariantDifferential, by simp⟩
  have h' := Submodule.smul_mem (W.sections 6) W.c₆ h
  convert h' using 1
  exact (Algebra.smul_def _ _).symm

/-- The curve `y² = x³ - x` over `ℚ`. -/
abbrev curveX3SubX : WeierstrassCurve ℚ := ⟨0, 0, 0, -1, 0⟩

/-- The curve `y² = x³ + 1` over `ℚ`. -/
abbrev curveX3AddOne : WeierstrassCurve ℚ := ⟨0, 0, 0, 0, 1⟩

/-- For `y² = x³ - x` over `ℚ`, `c₄ = 48 u⁴` (depressed form `ỹ² = x̃³ - x̃`,
`c₄ = -48 c̃₄`). -/
theorem c₄Form_x3_sub_x :
    curveX3SubX.c₄Form =
      48 * SectionRing.ofHodge curveX3SubX curveX3SubX.invariantDifferential ^ 4 := by
  have h : curveX3SubX.c₄ = 48 := by norm_num [c₄, b₂, b₄]
  simp only [c₄Form, h, map_ofNat]

/-- For `y² = x³ + 1` over `ℚ`, `c₆ = -864 u⁶` (depressed form `ỹ² = x̃³ + 1`,
`c₆ = -864 c̃₆`). -/
theorem c₆Form_x3_add_one :
    curveX3AddOne.c₆Form =
      -864 * SectionRing.ofHodge curveX3AddOne curveX3AddOne.invariantDifferential ^ 6 := by
  have h : curveX3AddOne.c₆ = -864 := by norm_num [c₆, b₂, b₄, b₆]
  simp only [c₆Form, h, map_neg, map_ofNat]

end WeierstrassCurve

end
