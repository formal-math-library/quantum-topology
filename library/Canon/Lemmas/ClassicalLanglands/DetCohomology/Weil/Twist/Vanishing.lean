import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.Realisation
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.Twist.ChartPolynomial
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Finiteness.Nakayama

/-!
# A uniform bound for the vanishing of the first cohomology of twists

On charts which are a change of base of charts over a field with a geometrically integral overlap,
the Čech complex of a line bundle becomes surjective after a twist of one chart by a power of the
coordinate that depends only on the fixed charts and on the Euler characteristic of a resolution.
Over a residue field the twist by one more than the Euler characteristic has a non-zero section,
whose multiples fill the overlap up to the other chart; over the base the conclusion follows by
Nakayama's lemma.

## Main statements

* `DetCohomology.Weil.Charts.exists_bound`.
-/

open Module Polynomial TensorProduct

universe u

noncomputable section

namespace DetCohomology.Weil

section General

variable {R P : Type u} [CommRing R] [CommRing P] [Algebra R P]

/-- The functions on the overlap are those on the two charts after a high twist of the second. -/
theorem Charts.exists_forall_eq_add (Q : Charts R P) :
    ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ∀ p : P, ∃ a ∈ Q.zero.ring, ∃ b ∈ Q.infty.ring,
      p = a + (Q.t : P) ^ m * b := by
  choose N hN using fun i ↦ Q.infty.exists_pow_mul_mem (Q.zero.basis (i, 0))
  refine ⟨Finset.univ.sup N, fun m hm p ↦ ?_⟩
  induction Q.zero.basis.mem_span p using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨i, l⟩, rfl⟩ := hx
    rcases le_or_gt 0 l with hl | hl
    · exact ⟨_, Q.zero.basis_mem hl i, 0, zero_mem _, by simp⟩
    have hNi : N i ≤ m := (Finset.le_sup (Finset.mem_univ i)).trans hm
    obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (a := (m : ℤ) - l - N i) (by omega)
    refine ⟨0, zero_mem _, _, mul_mem (Q.infty.pow_mem d) (hN i), ?_⟩
    rw [zero_add, Q.zero.basis_apply i l, ← mul_assoc, ← mul_assoc]
    congr 1
    simp only [← Units.val_pow_eq_pow_val, ← Units.val_mul]
    congr 1
    simp only [← zpow_natCast, inv_zpow', ← zpow_add]
    congr 1
    omega
  | zero => exact ⟨0, zero_mem _, 0, zero_mem _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    obtain ⟨a', ha', b', hb', rfl⟩ := hy
    exact ⟨a + a', add_mem ha ha', b + b', add_mem hb hb', by ring⟩
  | smul c x _ hx =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    exact ⟨c • a, Q.zero.ring.smul_mem ha c, c • b, Q.infty.ring.smul_mem hb c,
      by rw [smul_add, mul_smul_comm]⟩

/-- Over a change of base of the charts the functions decompose as over the old charts. -/
theorem Charts.Hom.exists_eq_add {S P' : Type u} [CommRing S] [CommRing P'] [Algebra R S]
    [Algebra S P'] [Algebra R P'] [IsScalarTower R S P'] {Q : Charts R P} {Q' : Charts S P'}
    (h : Q.Hom S Q') {m : ℕ}
    (hQ : ∀ p : P, ∃ a ∈ Q.zero.ring, ∃ b ∈ Q.infty.ring, p = a + (Q.t : P) ^ m * b) (p : P') :
    ∃ a ∈ Q'.zero.ring, ∃ b ∈ Q'.infty.ring, p = a + (Q'.t : P') ^ m * b := by
  induction p using h.isBaseChange.inductionOn with
  | zero => exact ⟨0, zero_mem _, 0, zero_mem _, by simp⟩
  | tmul x =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hQ x
    exact ⟨_, h.zero.mapsTo a ha, _, h.infty.mapsTo b hb, by simp [h.map_t]⟩
  | smul c x hx =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    exact ⟨c • a, Q'.zero.ring.smul_mem ha c, c • b, Q'.infty.ring.smul_mem hb c,
      by rw [smul_add, mul_smul_comm]⟩
  | add x y hx hy =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    obtain ⟨a', ha', b', hb', rfl⟩ := hy
    exact ⟨a + a', add_mem ha ha', b + b', add_mem hb hb', by ring⟩

end General

section Field

variable {K P : Type u} [Field K] [CommRing P] [IsDomain P] [Algebra K P] {u : Pˣ} (C : Chart K u)

/-- A non-zero function on an integral overlap divides a polynomial in the coordinate with unit
constant term, as seen from its inverse. -/
theorem Chart.exists_mul_eq_one_sub {a : P} (ha : a ≠ 0) :
    ∃ b : P, ∃ g ∈ C.ring, a * b = 1 - (u : P) * g := by
  let _ := C.algebraPolynomial
  obtain ⟨_, _⟩ := C.free_finite_polynomial
  obtain ⟨N, hN⟩ := C.exists_pow_mul_mem a
  let a₀ : C.ring := ⟨_, hN⟩
  have ha₀ : a₀ ≠ 0 := fun h ↦ ha <| (u.isUnit.pow N).mul_right_eq_zero.1 (congrArg Subtype.val h)
  obtain ⟨q, hq, hdvd⟩ :=
    (Algebra.IsIntegral.isIntegral (R := K[X]) a₀).isAlgebraic.exists_nonzero_dvd
      (mem_nonZeroDivisors_of_ne_zero ha₀)
  obtain ⟨c, hc⟩ := hdvd
  obtain ⟨v, q', hq', rfl⟩ : ∃ (v : ℕ) (q' : K[X]), q'.coeff 0 ≠ 0 ∧ q = X ^ v * q' := by
    obtain ⟨q', hq', hnd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd q hq 0
    rw [map_zero, sub_zero] at hq' hnd
    exact ⟨_, q', fun h ↦ hnd (X_dvd_iff.2 h), hq'⟩
  set e := q'.coeff 0 with he
  let w : P := aeval (R := K) (u : P) q'
  have hw : (u : P) ^ v * w = (u : P) ^ N * a * (c : P) := by
    have h := congrArg Subtype.val hc
    change ((aeval (R := K) (⟨(u : P), C.coe_mem⟩ : C.ring) _ : C.ring) : P) = _ at h
    rw [Polynomial.aeval_subalgebra_coe] at h
    rw [map_mul, map_pow, aeval_X] at h
    exact h
  have hg : aeval (R := K) (u : P) (Polynomial.C e⁻¹ * q'.divX) ∈ C.ring :=
    Algebra.adjoin_le (Set.singleton_subset_iff.2 C.coe_mem)
      (Polynomial.aeval_mem_adjoin_singleton K _)
  refine ⟨algebraMap K P e⁻¹ * ((↑(u ^ v)⁻¹ : P) * ((u : P) ^ N * c)),
    -aeval (R := K) (u : P) (Polynomial.C e⁻¹ * q'.divX), neg_mem hg, ?_⟩
  have h1 : a * (algebraMap K P e⁻¹ * ((↑(u ^ v)⁻¹ : P) * ((u : P) ^ N * c))) =
      algebraMap K P e⁻¹ * w := by
    calc _ = algebraMap K P e⁻¹ * ((↑(u ^ v)⁻¹ : P) * ((u : P) ^ N * a * c)) := by ring
      _ = _ := by
        rw [← hw, ← mul_assoc (↑(u ^ v)⁻¹ : P), ← Units.val_pow_eq_pow_val, Units.inv_mul, one_mul]
  rw [h1]
  calc algebraMap K P e⁻¹ * w
      = aeval (R := K) (u : P) (Polynomial.C e⁻¹ * (X * q'.divX + Polynomial.C e)) := by
        rw [he, X_mul_divX_add, map_mul, aeval_C]
    _ = _ := by
      rw [mul_add, ← map_mul, inv_mul_cancel₀ hq', map_add, aeval_C, map_one, mul_left_comm,
        map_mul, aeval_X, mul_neg, sub_neg_eq_add, add_comm]

variable {Q : Charts K P} {M : Type u} [AddCommGroup M] [Module K M] [Module P M]
  [IsScalarTower K P M] {Y₀ : Submodule Q.zero.ring M} {Y₁ : Submodule Q.infty.ring M}
  (K₀ : Cover Q.zero.ring Y₀ 1) (K₁ : Cover Q.infty.ring Y₁ 1)

omit [Module K M] [IsScalarTower K P M] in
include K₀ in
/-- A line bundle on an integral overlap has no torsion. -/
theorem Cover.eq_zero_of_smul {a : P} (ha : a ≠ 0) {x : M} (hx : a • x = 0) : x = 0 :=
  K₀.eq_zero_of_coords fun k j ↦ by
    have h := congrArg (K₀.φ k j) hx
    rw [map_smul, map_zero, smul_eq_mul] at h
    exact (mul_eq_zero.1 h).resolve_left ha

omit [Module K M] [IsScalarTower K P M] in
include K₀ in
/-- The multiples of a non-zero section of a line bundle fill the overlap up to a chart. -/
theorem Cover.exists_eq_smul_add {s : M} (hs : s ≠ 0) (y : M) :
    ∃ p : P, ∃ y₀ ∈ Y₀, y = p • s + y₀ := by
  obtain ⟨c, hc⟩ := K₀.exists_coeff
  obtain ⟨k, hk⟩ : ∃ k, (K₀.f k : P) • s ≠ 0 := by
    by_contra! h
    refine hs ?_
    rw [← K₀.sum_smul_eq c hc s]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [← K₀.smul_eq, h, smul_zero]
  set a := K₀.φ k 0 s with hadef
  have hf : (K₀.f k : P) ≠ 0 := fun h ↦ hk (by rw [h, zero_smul])
  have hφ : a ≠ 0 := fun h ↦ hk (by rw [K₀.smul_eq, Fin.sum_univ_one, ← hadef, h, zero_smul])
  obtain ⟨b, g, hg, hbg⟩ := Q.zero.exists_mul_eq_one_sub (mul_ne_zero hφ hf)
  have hstep : ∀ y : M, y = (b * K₀.φ k 0 y * K₀.f k) • s + ((Q.t : P) * g) • y := fun y ↦ by
    have h : (a * K₀.f k) • y = (K₀.φ k 0 y * K₀.f k) • s := by
      rw [mul_smul, mul_smul, K₀.smul_eq, K₀.smul_eq, Fin.sum_univ_one, Fin.sum_univ_one, ← hadef,
        smul_comm]
    rw [mul_assoc b, mul_smul b, ← h, ← mul_smul, mul_comm b, hbg, sub_smul, one_smul,
      sub_add_cancel]
  obtain ⟨N, hN⟩ := K₀.exists_pow_smul_mem Q.zero rfl y
  suffices hiter : ∀ n : ℕ, ∃ p : P, y = p • s + ((Q.t : P) * g) ^ n • y by
    obtain ⟨p, hp⟩ := hiter N
    exact ⟨p, _, Cover.smul_mem_of_mem (pow_mem hg N) hN,
      by rwa [← mul_smul, mul_comm, ← mul_pow]⟩
  intro n
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨p, hp⟩ := ih
    refine ⟨p + ((Q.t : P) * g) ^ n * (b * K₀.φ k 0 y * K₀.f k), ?_⟩
    calc y = p • s + ((Q.t : P) * g) ^ n • y := hp
      _ = p • s + ((Q.t : P) * g) ^ n •
            ((b * K₀.φ k 0 y * K₀.f k) • s + ((Q.t : P) * g) • y) := by rw [← hstep]
      _ = _ := by rw [smul_add, add_smul, add_assoc, smul_smul, smul_smul, pow_succ]

omit [IsDomain P] [Module K M] [IsScalarTower K P M] in
/-- A chart at infinity grows under multiplication by the coordinate. -/
theorem exists_eq_pow_smul_infty {n : ℕ} {y : M} (hy : y ∈ Y₁) :
    ∃ w ∈ Y₁, y = (Q.t : P) ^ n • w :=
  ⟨(((Q.t⁻¹ : Pˣ) : P) ^ n) • y, Cover.smul_mem_of_mem (Q.infty.pow_mem n) hy, by
    rw [← mul_smul, ← mul_pow, Units.mul_inv, one_pow, one_smul]⟩

omit [IsDomain P] in
/-- The multiples by positive powers of the coordinate of a section leaving the chart are
independent modulo the chart. -/
theorem eq_zero_of_sum_pow_smul_mem {v : M} (hv : v ∈ Y₁) (hv' : (Q.t : P) • v ∉ Y₁) :
    ∀ (j : ℕ) (c : Fin j → K), ∑ i, c i • (Q.t : P) ^ (i.1 + 1) • v ∈ Y₁ → c = 0 := by
  intro j
  induction j with
  | zero => exact fun c _ ↦ Subsingleton.elim _ _
  | succ j ih =>
    intro c hc
    rw [Fin.sum_univ_castSucc] at hc
    simp only [Fin.val_castSucc, Fin.val_last] at hc
    have hlast : c (Fin.last j) = 0 := by
      by_contra hne
      refine hv' ?_
      have hmul := Cover.smul_mem_of_mem (S := Y₁) (Q.infty.pow_mem j) hc
      rw [smul_add, Finset.smul_sum] at hmul
      have hlow : ∑ i : Fin j, ((Q.t⁻¹ : Pˣ) : P) ^ j • c i.castSucc • (Q.t : P) ^ (i.1 + 1) • v
          ∈ Y₁ := by
        refine Y₁.sum_mem fun i _ ↦ ?_
        obtain ⟨d, hd⟩ := Nat.le.dest (show i.1 + 1 ≤ j from i.2)
        have he : ((Q.t⁻¹ : Pˣ) : P) ^ j * (Q.t : P) ^ (i.1 + 1) = ((Q.t⁻¹ : Pˣ) : P) ^ d := by
          rw [show ((Q.t⁻¹ : Pˣ) : P) ^ j = ((Q.t⁻¹ : Pˣ) : P) ^ (i.1 + 1 + d) by rw [hd], pow_add,
            mul_right_comm, ← mul_pow, Units.inv_mul, one_pow, one_mul]
        rw [smul_comm, ← mul_smul, he, ← algebraMap_smul P (c i.castSucc)]
        exact Cover.smul_mem_of_mem (Q.infty.ring.algebraMap_mem _)
          (Cover.smul_mem_of_mem (Q.infty.pow_mem d) hv)
      have htop := (Y₁.add_mem_iff_right hlow).1 hmul
      rw [smul_comm, ← mul_smul, pow_succ, ← mul_assoc, ← mul_pow, Units.inv_mul, one_pow,
        one_mul] at htop
      have := Cover.smul_mem_of_mem (S := Y₁) (Q.infty.ring.algebraMap_mem (c (Fin.last j))⁻¹) htop
      rwa [algebraMap_smul, inv_smul_smul₀ hne] at this
    rw [hlast, zero_smul, add_zero] at hc
    funext i
    induction i using Fin.lastCases with
    | last => exact hlast
    | cast i => exact congrFun (ih _ hc) i

omit [IsDomain P] in
include K₁ in
/-- After a twist by more than the Euler characteristic a line bundle has a non-zero section. -/
theorem exists_mem_inter_of_res (a : Res (cech (Y₀.restrictScalars K) (Y₁.restrictScalars K)))
    {j : ℕ} (hj : ((a.1.cx.rk₀ : ℤ) - a.1.cx.rk₁).natAbs < j) (h : ∃ x : M, x ≠ 0) :
    ∃ s : M, s ≠ 0 ∧ s ∈ Y₀ ∧ ∃ w ∈ Y₁, s = (Q.t : P) ^ j • w := by
  classical
  let d := cech (Y₀.restrictScalars K) (Y₁.restrictScalars K)
  by_cases hinj : ∀ x, d x = 0 → x = 0
  swap
  · push Not at hinj
    obtain ⟨⟨y₀, y₁⟩, hxy, hne⟩ := hinj
    have hneg : (y₀ : M) = -(y₁ : M) := eq_neg_of_add_eq_zero_left hxy
    refine ⟨y₀, fun h0 ↦ hne ?_, y₀.2, exists_eq_pow_smul_infty (hneg ▸ neg_mem y₁.2)⟩
    exact Prod.ext (Subtype.ext h0) (Subtype.ext (neg_eq_zero.1 (hneg.symm.trans h0)))
  obtain ⟨v, hv, hv'⟩ : ∃ v ∈ Y₁, (Q.t : P) • v ∉ Y₁ := by
    by_contra! hst
    obtain ⟨x, hx⟩ := h
    obtain ⟨N, hN⟩ := K₁.exists_pow_smul_mem Q.infty rfl x
    refine hx ((Q.t⁻¹.isUnit.pow N).smul_eq_zero.1 ?_)
    refine K₁.eq_zero_of_forall Q.infty rfl fun n ↦
      ⟨(Q.t : P) ^ n • (((Q.t⁻¹ : Pˣ) : P) ^ N • x), ?_, by
        rw [← mul_smul (((Q.t⁻¹ : Pˣ) : P) ^ n), ← mul_pow, Units.inv_mul, one_pow, one_smul]⟩
    induction n with
    | zero => simpa using hN
    | succ n ih =>
      rw [pow_succ', mul_smul]
      exact hst _ ih
  let ι : (Fin j → K) →ₗ[K] M :=
    Fintype.linearCombination K fun i : Fin j ↦ (Q.t : P) ^ (i.1 + 1) • v
  let π : (Fin a.1.cx.rk₁ → K) →ₗ[K] M ⧸ LinearMap.range d :=
    (LinearMap.range d).mkQ.comp a.1.ψ₁
  have hπ : Function.Surjective π := fun z ↦ by
    obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ z
    obtain ⟨y, n, rfl⟩ := a.2.surj₁ m
    exact ⟨y, ((Submodule.Quotient.eq _).2 ⟨-n, by rw [map_neg, sub_add_cancel_left]⟩)⟩
  have hker : LinearMap.range (Matrix.toLin' a.1.cx.d) ≤ LinearMap.ker π := by
    rintro _ ⟨x, rfl⟩
    exact (Submodule.Quotient.mk_eq_zero _).2 ⟨a.1.ψ₀ x, a.1.comm x⟩
  have hdinj : Function.Injective (Matrix.toLin' a.1.cx.d) :=
    (injective_iff_map_eq_zero _).2 fun x hx ↦
      a.2.inj₀ x hx (hinj _ ((a.1.comm x).trans (by
        rw [show a.1.cx.d.mulVec x = 0 from hx, map_zero])))
  have : FiniteDimensional K (M ⧸ LinearMap.range d) := Module.Finite.of_surjective π hπ
  have hle : finrank K (M ⧸ LinearMap.range d) < j := by
    have h1 := LinearMap.finrank_range_add_finrank_ker π
    rw [LinearMap.range_eq_top.2 hπ, finrank_top, Module.finrank_fin_fun] at h1
    have h2 := Submodule.finrank_mono hker
    rw [LinearMap.finrank_range_of_inj hdinj, Module.finrank_fin_fun] at h2
    omega
  obtain ⟨c, hc, hc0⟩ : ∃ c, ((LinearMap.range d).mkQ.comp ι) c = 0 ∧ c ≠ 0 := by
    by_contra! hc
    have := LinearMap.finrank_le_finrank_of_injective ((injective_iff_map_eq_zero _).2 hc)
    rw [Module.finrank_fin_fun] at this
    omega
  obtain ⟨⟨y₀, y₁⟩, hy⟩ := (Submodule.Quotient.mk_eq_zero _).1 hc
  have hι : ι c = ∑ i, c i • (Q.t : P) ^ (i.1 + 1) • v := rfl
  refine ⟨y₀, fun h0 ↦ hc0 (eq_zero_of_sum_pow_smul_mem hv hv' j c ?_), y₀.2, ?_⟩
  · rw [← hι, ← hy]
    change (y₀ : M) + y₁ ∈ Y₁
    rw [h0, zero_add]
    exact y₁.2
  have hsum : ∀ i : Fin j, ∃ w ∈ Y₁,
      c i • (Q.t : P) ^ (i.1 + 1) • v = (Q.t : P) ^ j • w := fun i ↦ by
    obtain ⟨w, hw, hwe⟩ := exists_eq_pow_smul_infty (n := j - (i.1 + 1)) hv
    refine ⟨algebraMap K P (c i) • w, Cover.smul_mem_of_mem (Q.infty.ring.algebraMap_mem _) hw, ?_⟩
    rw [algebraMap_smul, smul_comm ((Q.t : P) ^ j), hwe, ← mul_smul, ← pow_add,
      Nat.add_sub_of_le i.2]
  choose w hw hwe using hsum
  obtain ⟨w₁, hw₁, hwe₁⟩ := exists_eq_pow_smul_infty (n := j) y₁.2
  refine ⟨∑ i, w i - w₁, sub_mem (Y₁.sum_mem fun i _ ↦ hw i) hw₁, ?_⟩
  rw [smul_sub, Finset.smul_sum, ← hwe₁, ← Finset.sum_congr rfl fun i _ ↦ hwe i, ← hι, ← hy]
  exact (add_sub_cancel_right (y₀ : M) (y₁ : M)).symm

include K₀ K₁ in
/-- **Vanishing over a field.** -/
theorem exists_eq_add_of_field (a : Res (cech (Y₀.restrictScalars K) (Y₁.restrictScalars K)))
    {m : ℕ} (hm : ∀ p : P, ∃ b ∈ Q.zero.ring, ∃ c ∈ Q.infty.ring, p = b + (Q.t : P) ^ m * c)
    {n : ℕ} (hn : m + ((a.1.cx.rk₀ : ℤ) - a.1.cx.rk₁).natAbs + 1 ≤ n) (y : M) :
    ∃ y₀ ∈ Y₀, ∃ y₁ ∈ Y₁, y = y₀ + (Q.t : P) ^ n • y₁ := by
  rcases eq_or_ne y 0 with rfl | hy
  · exact ⟨0, zero_mem _, 0, zero_mem _, by simp⟩
  obtain ⟨s, hs, hs₀, w, hw, hsw⟩ := exists_mem_inter_of_res K₁ a
    (Nat.lt_succ_self ((a.1.cx.rk₀ : ℤ) - a.1.cx.rk₁).natAbs) ⟨y, hy⟩
  obtain ⟨p, y₀, hy₀, rfl⟩ := K₀.exists_eq_smul_add hs y
  obtain ⟨b, hb, c, hc, rfl⟩ := hm p
  obtain ⟨e, rfl⟩ := Nat.le.dest
    (show m + ((a.1.cx.rk₀ : ℤ) - a.1.cx.rk₁).natAbs.succ ≤ n by omega)
  generalize ((a.1.cx.rk₀ : ℤ) - a.1.cx.rk₁).natAbs.succ = j at hsw ⊢
  obtain ⟨w', hw', hwe⟩ := exists_eq_pow_smul_infty (n := e)
    (Cover.smul_mem_of_mem (S := Y₁) hc hw)
  refine ⟨b • s + y₀, add_mem (Cover.smul_mem_of_mem hb hs₀) hy₀, -(-w'), by simpa using hw', ?_⟩
  rw [neg_neg, pow_add, mul_smul, ← hwe, add_smul, mul_smul ((Q.t : P) ^ m), hsw, ← mul_smul c,
    mul_comm c, pow_add ((Q.t : P)) m j]
  simp only [mul_smul]
  abel

end Field

section Bound

variable {k P₀ R P : Type u} [Field k] [CommRing P₀] [Algebra k P₀] [CommRing R] [Algebra k R]
  [CommRing P] [Algebra R P] [Algebra k P] [IsScalarTower k R P] {Q₀ : Charts k P₀} {Q : Charts R P}

/-- The overlap of a change of base to a field is integral if the old overlap is integral over this
field. -/
theorem Charts.Hom.isDomain_tensorProduct (h : Q₀.Hom R Q) (κ : Type u) [Field κ] [Algebra R κ]
    [Algebra k κ] [IsScalarTower k R κ] [IsDomain (κ ⊗[k] P₀)] : IsDomain (κ ⊗[R] P) := by
  let ψ : P₀ →ₐ[k] κ ⊗[R] P :=
    ((Algebra.TensorProduct.includeRight : P →ₐ[R] κ ⊗[R] P).restrictScalars k).comp h.φ
  have hψ : IsBaseChange κ ψ.toLinearMap := by
    have h' := IsBaseChange.comp (T := κ) h.isBaseChange (TensorProduct.isBaseChange R P κ)
    rw [show ψ.toLinearMap = (TensorProduct.mk R κ P 1).restrictScalars k ∘ₗ h.φ.toLinearMap from
      LinearMap.ext fun x ↦ by simp [ψ]]
    exact h'
  let g : κ ⊗[k] P₀ →ₐ[κ] κ ⊗[R] P :=
    Algebra.TensorProduct.lift (Algebra.ofId κ _) ψ fun _ _ ↦ Commute.all _ _
  have hg : g.toLinearMap = hψ.equiv.toLinearMap := by
    refine TensorProduct.AlgebraTensorModule.ext fun c p ↦ ?_
    change g (c ⊗ₜ p) = hψ.equiv (c ⊗ₜ p)
    rw [Algebra.TensorProduct.lift_tmul, hψ.equiv_tmul, Algebra.ofId_apply, ← Algebra.smul_def]
    rfl
  have hbij : Function.Bijective g := by
    have := hψ.equiv.bijective
    rwa [show ⇑hψ.equiv = ⇑g from congrArg DFunLike.coe hg.symm] at this
  exact (AlgEquiv.ofBijective g hbij).symm.toRingEquiv.toMulEquiv.isDomain _

end Bound

/-- **The first cohomology of the twists vanishes beyond a uniform bound.** -/
theorem Charts.exists_bound {k P₀ : Type u} [Field k] [CommRing P₀] [Algebra k P₀]
    (hP : ∀ (κ : Type u) [Field κ] [Algebra k κ], IsDomain (κ ⊗[k] P₀)) (Q₀ : Charts k P₀) :
    ∃ m₀ : ℕ, ∀ (R P : Type u) [CommRing R] [Algebra k R] [CommRing P] [Algebra R P] [Algebra k P]
      [IsScalarTower k R P] (Q : Charts R P) (_ : Q₀.Hom R Q) {r : ℕ} {E : Bundle Q r}
      (L : Twisted E) (a : Res L.dY) (n : ℕ),
      m₀ + ((a.1.cx.rk₀ : ℤ) - a.1.cx.rk₁).natAbs + 1 ≤ n →
      ∀ y : L.T.Y.carrier, ∃ y₀ ∈ L.Y₀, ∃ y₁ ∈ L.Y₁, y = y₀ + (Q.t : P) ^ n • y₁ := by
  obtain ⟨m₀, hm₀⟩ := Q₀.exists_forall_eq_add
  refine ⟨m₀, fun R P _ _ _ _ _ _ Q h r E L a n hn ↦ ?_⟩
  let twist : L.Y₁.restrictScalars R →ₗ[R] L.T.Y.carrier :=
    ((LinearMap.lsmul P L.T.Y.carrier ((Q.t : P) ^ n)).restrictScalars R).comp
      (L.Y₁.restrictScalars R).subtype
  let F : Submodule R L.T.Y.carrier := L.Y₀.restrictScalars R ⊔ LinearMap.range twist
  suffices hF : F = ⊤ by
    intro y
    obtain ⟨y₀, hy₀, _, ⟨y₁, rfl⟩, hy⟩ := Submodule.mem_sup.1 (hF ▸ Submodule.mem_top : y ∈ F)
    exact ⟨y₀, hy₀, y₁, y₁.2, hy.symm⟩
  have hY₁ : L.Y₁.restrictScalars R ≤ LinearMap.range twist := fun y hy ↦
    ⟨⟨((Q.t⁻¹ : Pˣ) : P) ^ n • y, Cover.smul_mem_of_mem (Q.infty.pow_mem n) hy⟩, by
      change (Q.t : P) ^ n • (((Q.t⁻¹ : Pˣ) : P) ^ n • y) = y
      rw [← mul_smul, ← mul_pow, Units.mul_inv, one_pow, one_smul]⟩
  have hfin : Module.Finite R (L.T.Y.carrier ⧸ F) := by
    refine Module.Finite.of_surjective (F.mkQ.comp a.1.ψ₁) fun z ↦ ?_
    obtain ⟨m, rfl⟩ := F.mkQ_surjective z
    obtain ⟨y, x, rfl⟩ := a.2.surj₁ m
    refine ⟨y, (Submodule.Quotient.eq F).2 ?_⟩
    rw [sub_add_cancel_left]
    exact neg_mem (add_mem (Submodule.mem_sup_left x.1.2) (Submodule.mem_sup_right (hY₁ x.2.2)))
  suffices hloc : ∀ m : Ideal R, m.IsMaximal →
      (⊤ : Submodule R (L.T.Y.carrier ⧸ F)) ≤ m • ⊤ by
    refine Submodule.eq_top_iff'.2 fun y ↦ ?_
    by_contra hy
    have hne : Ideal.torsionOf R (L.T.Y.carrier ⧸ F) (F.mkQ y) ≠ ⊤ := fun h ↦ hy <| by
      have h1 := (Ideal.eq_top_iff_one _).1 h
      rw [Ideal.mem_torsionOf_iff, one_smul] at h1
      exact (Submodule.Quotient.mk_eq_zero F).1 h1
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨r, hr, hr0⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul m ⊤
      hfin.fg_top (hloc m hm)
    have hrm : r ∈ m := hle ((Ideal.mem_torsionOf_iff _ _).2 (hr0 _ trivial))
    exact hm.ne_top ((Ideal.eq_top_iff_one m).2 (by simpa using m.sub_mem hrm hr))
  intro m hm
  let _ := Ideal.Quotient.field m
  have := hP (R ⧸ m)
  have := h.isDomain_tensorProduct (R ⧸ m)
  have hQ : ∀ p : (R ⧸ m) ⊗[R] P, ∃ b ∈ (Q.baseChange (R ⧸ m)).zero.ring,
      ∃ c ∈ (Q.baseChange (R ⧸ m)).infty.ring,
        p = b + ((Q.baseChange (R ⧸ m)).t : (R ⧸ m) ⊗[R] P) ^ m₀ * c :=
    (Q.baseChangeHom (R ⧸ m)).exists_eq_add (h.exists_eq_add (hm₀ m₀ le_rfl))
  let hL := L.baseChangeHom (R ⧸ m)
  let H := L.T.Y.carrier ⧸ F
  let q : L.T.Y.carrier →ₗ[R] H ⧸ m • (⊤ : Submodule R H) := (Submodule.mkQ _).comp F.mkQ
  let q' := hL.mapY.isBaseChange.lift q
  have hq : ∀ x, q' x = 0 := by
    intro x
    obtain ⟨x₀, hx₀, x₁, hx₁, rfl⟩ := exists_eq_add_of_field
      (L.baseChange (R ⧸ m)).cover₀.coverY (L.baseChange (R ⧸ m)).cover₁.coverY (hL.resY a) hQ
      hn x
    have key₀ : ∀ z ∈ L.Y₀, q' (hL.mapY.toLin z) = 0 := fun z hz ↦ by
      rw [IsBaseChange.lift_eq]
      exact (congrArg (Submodule.mkQ _) ((Submodule.Quotient.mk_eq_zero F).2
        (Submodule.mem_sup_left hz))).trans (map_zero _)
    have key₁ : ∀ z ∈ L.Y₁, q' (hL.mapY.toLin ((Q.t : P) ^ n • z)) = 0 := fun z hz ↦ by
      rw [IsBaseChange.lift_eq]
      exact (congrArg (Submodule.mkQ _) ((Submodule.Quotient.mk_eq_zero F).2
        (Submodule.mem_sup_right ⟨⟨z, hz⟩, rfl⟩))).trans (map_zero _)
    rw [map_add]
    have h₀ : q' x₀ = 0 := by
      refine (Submodule.span_le.2 ?_ (hL.zero.mem_span x₀ hx₀) : x₀ ∈ LinearMap.ker q')
      rintro _ ⟨z, hz, rfl⟩
      exact key₀ z hz
    have h₁ : q' (((Q.baseChange (R ⧸ m)).t : (R ⧸ m) ⊗[R] P) ^ n • x₁) = 0 := by
      refine (Submodule.span_le.2 ?_ (hL.infty.mem_span x₁ hx₁) :
        x₁ ∈ LinearMap.ker (q'.comp ((LinearMap.lsmul ((R ⧸ m) ⊗[R] P) _
          (((Q.baseChange (R ⧸ m)).t : (R ⧸ m) ⊗[R] P) ^ n)).restrictScalars (R ⧸ m))))
      rintro _ ⟨z, hz, rfl⟩
      have := key₁ z hz
      rw [hL.mapY.map_smul, map_pow, (Q.baseChangeHom (R ⧸ m)).map_t] at this
      exact this
    rw [h₀, h₁, add_zero]
  intro z _
  obtain ⟨y, rfl⟩ := F.mkQ_surjective z
  refine (Submodule.Quotient.mk_eq_zero _).1 ?_
  change q y = 0
  rw [← hL.mapY.isBaseChange.lift_eq q y]
  exact hq _

end DetCohomology.Weil

end
