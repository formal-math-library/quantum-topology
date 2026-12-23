/-
The slope decomposition of a semilinear bijection.
-/
import Canon.Lemmas.ComplementaryLemmas.DieudonneManin.Eigenvector
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Order.SupIndep

/-!
# The slope decomposition

Let `K` be the field of fractions of a ring that is complete for the powers of `π`, with
algebraically closed residue field and a lift `σ` of Frobenius that fixes `π`, and let `φ` be a
`σ`-semilinear bijection of a finite-dimensional space `D` over `K`. For a rational number
`α = r / s` in lowest terms let `D α` be the span of the vectors `d` with `φ ^ s d = π ^ r • d`.
Then `D` is the direct sum of the spaces `D α` (Dieudonné, Manin).

## Main definitions

* `ComplementaryLemmas.FractionLift.slopeSpan`: the span of the eigenvectors with slopes in a given set.

## Main results

* `ComplementaryLemmas.FractionLift.slopeSpan_univ`: the eigenvectors span `D`.
* `ComplementaryLemmas.FractionLift.mem_of_mem_slopeSpan`: eigenvectors with different slopes are
  independent.
-/

open Finset Module

namespace ComplementaryLemmas.FractionLift

variable {p : ℕ} {O k : Type*} [CommRing O] [Field k] {F : FrobeniusLift p O k} {K : Type*}
  [Field K] [Algebra O K] {D : Type*} [AddCommGroup D] [Module K D]

/-- The vectors `d` with `φ ^ s d = π ^ r • d` for a fraction `r / s` in lowest terms that lies in
the set `B`. -/
def eigenvectors (_E : FractionLift F K) (φ : AddMonoid.End D) (B : Set ℚ) : Set D :=
  {d | ∃ β ∈ B, (φ ^ β.den) d = algebraMap O K F.π ^ β.num • d}

/-- The span of the eigenvectors of the powers of `φ` with slopes in the set `B`. -/
def slopeSpan (E : FractionLift F K) (φ : AddMonoid.End D) (B : Set ℚ) : Submodule K D :=
  Submodule.span K (E.eigenvectors φ B)

variable (E : FractionLift F K) {φ : AddMonoid.End D}

include E in
/-- The exponent of `π` in a non-zero element of `K` is unique. -/
theorem zpow_unique {u u' : O} (hu : F.res u ≠ 0) (hu' : F.res u' ≠ 0) {a b : ℤ}
    (h : algebraMap O K u * algebraMap O K F.π ^ a = algebraMap O K u' * algebraMap O K F.π ^ b) :
    a = b := by
  have key : ∀ {u u' : O} (_ : F.res u ≠ 0) {a b : ℤ} (_ : a < b), algebraMap O K u *
      algebraMap O K F.π ^ a ≠ algebraMap O K u' * algebraMap O K F.π ^ b := by
    intro u u' hu a b hab h
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ b - a - 1)
    have hb : b = a + (n + 1 : ℕ) := by push_cast; omega
    rw [hb, zpow_add₀ E.algebraMap_π_ne_zero, zpow_natCast, mul_left_comm, mul_comm,
      mul_right_inj' (zpow_ne_zero a E.algebraMap_π_ne_zero), ← map_pow, ← map_mul] at h
    refine hu ((F.res_eq_zero_iff u).2 ?_)
    rw [E.injective h, pow_succ']
    exact (dvd_mul_right F.π _).mul_left _
  exact le_antisymm (not_lt.1 fun hlt => key hu' hlt h.symm) (not_lt.1 fun hlt => key hu hlt h)

section Powers

variable (hφ : ∀ (c : K) (x : D), φ (c • x) = E.σ c • φ x)

include hφ

/-- The powers of `φ` commute with the powers of `π`. -/
theorem pow_apply_zpow_smul (n : ℕ) (r : ℤ) (x : D) :
    (φ ^ n) (algebraMap O K F.π ^ r • x) = algebraMap O K F.π ^ r • (φ ^ n) x := by
  rw [semilinear_pow hφ, E.σ_pow_π_zpow]

/-- An eigenvector of `φ ^ s` is an eigenvector of `φ ^ (s * n)`. -/
theorem pow_mul_apply_eq {s : ℕ} {r : ℤ} {d : D} (h : (φ ^ s) d = algebraMap O K F.π ^ r • d)
    (n : ℕ) : (φ ^ (s * n)) d = algebraMap O K F.π ^ (r * n) • d := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [mul_add_one, pow_add, end_mul_apply, h, E.pow_apply_zpow_smul hφ, ih, smul_smul,
      ← zpow_add₀ E.algebraMap_π_ne_zero]
    congr 2
    push_cast
    ring

/-- The set of eigenvectors is stable under `φ`. -/
theorem apply_mem_eigenvectors {B : Set ℚ} {d : D} (hd : d ∈ E.eigenvectors φ B) :
    φ d ∈ E.eigenvectors φ B := by
  obtain ⟨β, hβ, h⟩ := hd
  refine ⟨β, hβ, ?_⟩
  have := E.pow_apply_zpow_smul hφ 1 β.num d
  rw [pow_one] at this
  rw [← end_mul_apply, ← pow_succ, pow_succ', end_mul_apply, h, this]

/-- The span of the eigenvectors is stable under `φ`. -/
theorem apply_mem_slopeSpan {B : Set ℚ} {x : D} (hx : x ∈ E.slopeSpan φ B) :
    φ x ∈ E.slopeSpan φ B := by
  induction hx using Submodule.span_induction with
  | mem d hd => exact Submodule.subset_span (E.apply_mem_eigenvectors hφ hd)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [hφ]; exact Submodule.smul_mem _ _ hx

/-- A non-zero eigenvector of slope `α` in the span of the eigenvectors with slopes in `B` forces
`α ∈ B`. -/
theorem mem_of_mem_slopeSpan {B : Set ℚ} {α : ℚ} {v : D} (hv0 : v ≠ 0)
    (hv : (φ ^ α.den) v = algebraMap O K F.π ^ α.num • v) (h : v ∈ E.slopeSpan φ B) : α ∈ B := by
  classical
  obtain ⟨b, hb, hspan, hli⟩ := exists_linearIndependent K (E.eigenvectors φ B)
  rw [slopeSpan, ← hspan] at h
  obtain ⟨t, ht, hvt⟩ := Submodule.mem_span_finite_of_mem_span h
  obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.1 hvt
  choose! β hβB hβ using fun x (hx : x ∈ t) => hb (ht hx)
  obtain ⟨x₀, hx₀, hcx₀⟩ : ∃ x ∈ t, c x ≠ 0 := by
    by_contra! hcon
    exact hv0 (by rw [← hc, Finset.sum_eq_zero fun x hx => by rw [hcon x hx, zero_smul]])
  set M := α.den * ∏ x ∈ t, (β x).den with hM
  have hM0 : M ≠ 0 :=
    mul_ne_zero α.den_ne_zero (Finset.prod_ne_zero_iff.2 fun x _ => (β x).den_ne_zero)
  have hpow : ∀ (γ : ℚ) (d : D), (φ ^ γ.den) d = algebraMap O K F.π ^ γ.num • d → γ.den ∣ M →
      ∃ r : ℤ, (r : ℚ) = γ * M ∧ (φ ^ M) d = algebraMap O K F.π ^ r • d := by
    rintro γ d hd ⟨n, hn⟩
    refine ⟨γ.num * n, ?_, by rw [hn, E.pow_mul_apply_eq hφ hd]⟩
    rw [hn]
    push_cast
    rw [← mul_assoc, Rat.mul_den_eq_num]
  obtain ⟨r, hr, hvr⟩ := hpow α v hv (dvd_mul_right _ _)
  choose! q hq hxq using fun x (hx : x ∈ t) =>
    hpow (β x) x (hβ x hx) ((Finset.dvd_prod_of_mem (fun x => (β x).den) hx).mul_left _)
  have hsum : ∑ x ∈ t, ((E.σ ^ M) (c x) * algebraMap O K F.π ^ q x -
      algebraMap O K F.π ^ r * c x) • x = 0 := by
    rw [← hc, map_sum, Finset.smul_sum] at hvr
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at hvr
    refine (Finset.sum_congr rfl fun x hx => ?_).trans hvr
    rw [semilinear_pow hφ, hxq x hx, sub_smul, mul_smul, mul_smul]
  have hli' : LinearIndepOn K id (t : Set D) :=
    LinearIndepOn.mono (show LinearIndepOn K id b from hli) ht
  have hcoef := linearIndepOn_finset_iff.1 hli' _ hsum x₀ hx₀
  obtain ⟨m, u, hu, hcu⟩ := E.exists_eq (c x₀) hcx₀
  rw [sub_eq_zero, hcu, map_mul, E.σ_pow_algebraMap, E.σ_pow_π_zpow, mul_assoc,
    ← zpow_add₀ E.algebraMap_π_ne_zero, mul_left_comm, ← zpow_add₀ E.algebraMap_π_ne_zero] at hcoef
  have h1 := E.zpow_unique (by rw [F.res_τ_iterate]; exact pow_ne_zero _ hu) hu hcoef
  have h2 : q x₀ = r := by omega
  have h3 : β x₀ = α := by
    have h4 := (hq x₀ hx₀).symm.trans ((congrArg (Int.cast : ℤ → ℚ) h2).trans hr)
    exact mul_right_cancel₀ (by exact_mod_cast hM0) h4
  exact h3 ▸ hβB x₀ hx₀

variable [IsAlgClosed k]

omit hφ in
/-- The equation `π ^ a * σ ^ n x - π ^ b * x = c`, `n ≥ 1`, has a solution in `K`. -/
theorem exists_zpow_mul_sub_eq (hp : 1 < p) {n : ℕ} (hn : n ≠ 0) (a b : ℤ) (c : K) :
    ∃ x : K, algebraMap O K F.π ^ a * (E.σ ^ n) x - algebraMap O K F.π ^ b * x = c := by
  have hϖ := E.algebraMap_π_ne_zero
  have key : ∀ (A B : ℕ) (_ : A = 0 ∨ B = 0) (c : O), ∃ y : O,
      F.π ^ A * (F.τ ^ n) y - F.π ^ B * y = c := by
    intro A B hAB c
    obtain ⟨y, hy⟩ := F.exists_sum_eq hp (n := n)
      (b := fun j => (if j = n then F.π ^ A else 0) - if j = 0 then F.π ^ B else 0) (by
        rcases hAB with rfl | rfl
        · exact ⟨n, le_rfl, by simp [hn]⟩
        · exact ⟨0, Nat.zero_le n, by simp [hn.symm]⟩) c
    refine ⟨y, hy ▸ ?_⟩
    simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_range, Nat.lt_succ_self, Nat.succ_pos, if_true]
    rw [pow_zero, RingHom.one_def, RingHom.id_apply]
  -- the case of an integral right hand side, up to a power of `π`
  obtain ⟨m, u, hcu⟩ : ∃ (m : ℤ) (u : O), c = algebraMap O K u * algebraMap O K F.π ^ m := by
    by_cases hc : c = 0
    · exact ⟨0, 0, by rw [hc, map_zero, zero_mul]⟩
    · obtain ⟨m, u, -, h⟩ := E.exists_eq c hc
      exact ⟨m, u, h⟩
  obtain ⟨y, hy⟩ := key (a - min a b).toNat (b - min a b).toNat
    (by rcases le_total a b with h | h <;> simp [h]) u
  have hy' := congrArg (algebraMap O K) hy
  rw [map_sub, map_mul, map_mul, map_pow, map_pow, ← E.σ_pow_algebraMap, ← zpow_natCast,
    ← zpow_natCast, Int.toNat_of_nonneg (by simp), Int.toNat_of_nonneg (by simp)] at hy'
  refine ⟨algebraMap O K y * algebraMap O K F.π ^ (m - min a b), ?_⟩
  rw [hcu, ← hy', map_mul, E.σ_pow_π_zpow, sub_mul]
  congr 1
  · rw [mul_left_comm, ← zpow_add₀ hϖ, mul_right_comm, ← zpow_add₀ hϖ, mul_comm]
    congr 2
    ring
  · rw [mul_left_comm, ← zpow_add₀ hϖ, mul_right_comm, ← zpow_add₀ hϖ, mul_comm]
    congr 2
    ring

/-- On the span of the eigenvectors the operators `φ ^ N - π ^ r`, `N ≥ 1`, are surjective. -/
theorem exists_pow_apply_sub_eq (hp : 1 < p) {B : Set ℚ} {N : ℕ} (hN : N ≠ 0) (r : ℤ) {c : D}
    (hc : c ∈ E.slopeSpan φ B) :
    ∃ w ∈ E.slopeSpan φ B, (φ ^ N) w - algebraMap O K F.π ^ r • w = c := by
  have hpow : ∀ (n : ℕ) {x : D}, x ∈ E.slopeSpan φ B → (φ ^ n) x ∈ E.slopeSpan φ B := by
    intro n x hx
    induction n with
    | zero => exact hx
    | succ n ih => rw [pow_succ', end_mul_apply]; exact E.apply_mem_slopeSpan hφ ih
  induction hc using Submodule.closure_induction with
  | zero => exact ⟨0, Submodule.zero_mem _, by rw [map_zero, smul_zero, sub_zero]⟩
  | add x y _ _ hx hy =>
    obtain ⟨v, hv, rfl⟩ := hx
    obtain ⟨w, hw, rfl⟩ := hy
    exact ⟨v + w, Submodule.add_mem _ hv hw, by rw [map_add, smul_add, add_sub_add_comm]⟩
  | smul_mem l d hd =>
    obtain ⟨β, -, h⟩ := id hd
    obtain ⟨x, hx⟩ := E.exists_zpow_mul_sub_eq hp (mul_ne_zero β.den_ne_zero hN) (β.num * N)
      (r * β.den) l
    have hxd : x • d ∈ E.slopeSpan φ B := Submodule.smul_mem _ _ (Submodule.subset_span hd)
    set T : ℕ → D := fun i => algebraMap O K F.π ^ (r * (β.den - i : ℤ)) • (φ ^ (N * i)) (x • d)
    refine ⟨∑ i ∈ range β.den, algebraMap O K F.π ^ (r * (β.den - (i + 1 : ℕ) : ℤ)) •
      (φ ^ (N * i)) (x • d), Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hpow _ hxd), ?_⟩
    have h1 : ∀ i, (φ ^ N) (algebraMap O K F.π ^ (r * (β.den - (i + 1 : ℕ) : ℤ)) •
        (φ ^ (N * i)) (x • d)) - algebraMap O K F.π ^ r • algebraMap O K F.π ^
          (r * (β.den - (i + 1 : ℕ) : ℤ)) • (φ ^ (N * i)) (x • d) = T (i + 1) - T i := fun i => by
      rw [E.pow_apply_zpow_smul hφ, ← end_mul_apply, ← pow_add, smul_smul,
        ← zpow_add₀ E.algebraMap_π_ne_zero]
      congr 3
      · rw [mul_add_one, add_comm]
      · push_cast
        ring
    rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun i _ => h1 i,
      Finset.sum_range_sub T]
    have h2 : (1 : AddMonoid.End D) (x • d) = x • d := rfl
    simp only [T]
    rw [sub_self, mul_zero, zpow_zero, one_smul, mul_zero, pow_zero, Nat.cast_zero, sub_zero, h2,
      ← hx, mul_comm N, semilinear_pow hφ, E.pow_mul_apply_eq hφ h, sub_smul, smul_smul, smul_smul,
      mul_comm ((E.σ ^ _) x)]

/-- **Dieudonné–Manin**: the eigenvectors of the powers of a semilinear bijection span the space. -/
theorem slopeSpan_univ (hp : 1 < p) [FiniteDimensional K D] (hσ : Function.Surjective E.σ)
    (hbij : Function.Bijective φ) : E.slopeSpan φ Set.univ = ⊤ := by
  by_contra htop
  set S := E.slopeSpan φ Set.univ with hS
  have hsurj : ∀ z ∈ S, ∃ y ∈ S, φ y = z := by
    intro z hz
    induction hz using Submodule.closure_induction with
    | zero => exact ⟨0, Submodule.zero_mem _, map_zero _⟩
    | add x y _ _ hx hy =>
      obtain ⟨v, hv, rfl⟩ := hx
      obtain ⟨w, hw, rfl⟩ := hy
      exact ⟨v + w, Submodule.add_mem _ hv hw, map_add _ _ _⟩
    | smul_mem l d hd =>
      obtain ⟨β, -, h⟩ := hd
      obtain ⟨l, rfl⟩ := hσ l
      obtain ⟨d, rfl⟩ := hbij.2 d
      refine ⟨l • d, Submodule.smul_mem _ _ (Submodule.subset_span ⟨β, Set.mem_univ _, hbij.1 ?_⟩),
        hφ _ _⟩
      have := E.pow_apply_zpow_smul hφ 1 β.num d
      rw [pow_one] at this
      rw [this, ← h, ← end_mul_apply, ← end_mul_apply, ← pow_succ, ← pow_succ']
  let φL : D →ₛₗ[E.σ] D := { (φ : D →+ D) with map_smul' := hφ }
  let ψ : AddMonoid.End (D ⧸ S) :=
    (S.mapQ S φL fun x hx => E.apply_mem_slopeSpan hφ hx).toAddMonoidHom
  have hψ : ∀ (n : ℕ) (x : D), (ψ ^ n) (S.mkQ x) = S.mkQ ((φ ^ n) x) := fun n => by
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih =>
      exact fun x => by rw [pow_succ', end_mul_apply, ih, pow_succ', end_mul_apply]; rfl
  have : Nontrivial (D ⧸ S) := Submodule.Quotient.nontrivial_iff.2 htop
  obtain ⟨v, hv0, α, hv⟩ := E.exists_eigenvector hp (φ := ψ)
    (fun c x => (S.mapQ S φL fun x hx => E.apply_mem_slopeSpan hφ hx).map_smulₛₗ c x)
    ((injective_iff_map_eq_zero _).2 fun x hx => by
      obtain ⟨x, rfl⟩ := S.mkQ_surjective x
      obtain ⟨y, hy, hyx⟩ := hsurj (φ x) ((Submodule.Quotient.mk_eq_zero S).1 hx)
      exact (Submodule.Quotient.mk_eq_zero S).2 (hbij.1 hyx ▸ hy))
  obtain ⟨v, rfl⟩ := S.mkQ_surjective v
  rw [hψ, ← map_smul, ← sub_eq_zero, ← map_sub] at hv
  obtain ⟨w, hw, hwv⟩ := E.exists_pow_apply_sub_eq hφ hp α.den_ne_zero α.num
    ((Submodule.Quotient.mk_eq_zero S).1 hv)
  refine hv0 ((Submodule.Quotient.mk_eq_zero S).2 ?_)
  have h1 : v - w ∈ S := Submodule.subset_span ⟨α, Set.mem_univ _, by
    rw [← sub_eq_zero, map_sub, smul_sub, sub_sub_sub_comm, hwv, sub_self]⟩
  simpa using Submodule.add_mem _ h1 hw

/-- Eigenvectors with slopes in disjoint sets span independent subspaces. -/
theorem disjoint_slopeSpan (hp : 1 < p) [FiniteDimensional K D] (hinj : Function.Injective φ)
    {B C : Set ℚ} (hBC : Disjoint B C) : Disjoint (E.slopeSpan φ B) (E.slopeSpan φ C) := by
  rw [disjoint_iff]
  by_contra hne
  set S := E.slopeSpan φ B ⊓ E.slopeSpan φ C
  have : Nontrivial S := Submodule.nontrivial_iff_ne_bot.2 hne
  let ψ : AddMonoid.End S := AddMonoidHom.mk' (fun x => (⟨φ x,
    E.apply_mem_slopeSpan hφ x.2.1, E.apply_mem_slopeSpan hφ x.2.2⟩ : S))
    fun x y => Subtype.ext (map_add φ _ _)
  have hψ : ∀ (n : ℕ) (x : S), (((ψ ^ n) x : S) : D) = (φ ^ n) x := fun n => by
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih =>
      exact fun x => by rw [pow_succ', end_mul_apply, pow_succ', end_mul_apply, ← ih]; rfl
  obtain ⟨v, hv0, α, hv⟩ := E.exists_eigenvector hp (φ := ψ) (fun c x => Subtype.ext (hφ c x))
    fun x y h => Subtype.ext (hinj (congrArg Subtype.val h))
  have hv' : (φ ^ α.den) (v : D) = algebraMap O K F.π ^ α.num • (v : D) := by rw [← hψ, hv]; rfl
  have hv0' : (v : D) ≠ 0 := fun h => hv0 (Subtype.ext h)
  exact Set.disjoint_left.1 hBC (E.mem_of_mem_slopeSpan hφ hv0' hv' v.2.1)
    (E.mem_of_mem_slopeSpan hφ hv0' hv' v.2.2)

end Powers

end ComplementaryLemmas.FractionLift
