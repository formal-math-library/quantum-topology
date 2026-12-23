import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Data.Int.Interval
import Mathlib.RingTheory.Finiteness.Projective
import Mathlib.RingTheory.Polynomial.Basic

/-!
# A polynomial chart of a module with an automorphism

A module `M` over `R` with an automorphism `t` stands for the sections on the overlap of the two
affine charts of a family of curves over `R`; a chart is an `R[X]`-module mapped injectively to `M`,
`X` acting as `t`, which generates `M` after inverting `t`. The other chart is a chart for `t⁻¹`.
We prove that in a finite projective chart the elements of bounded pole at infinity lie in a
finitely generated `R`-submodule, and that two finite charts span `M` up to a finitely generated
`R`-submodule, all of it after a twist.
-/

open Polynomial
open scoped LaurentPolynomial

universe u v w

namespace ClassicalLanglands.DetCohomology.Lattice

variable {R : Type u} [CommRing R] {M₀ : Type v} [AddCommGroup M₀] [Module R[X] M₀] [Module R M₀]
  [IsScalarTower R R[X] M₀] {M : Type w} [AddCommGroup M] [Module R M]

/-- A chart of `(M, t)`: `X` acts as `t`, the map is injective, and `M` is reached after
multiplying by powers of `t`. -/
structure IsChart (t : M ≃ₗ[R] M) (ι : M₀ →ₗ[R] M) : Prop where
  map_X : ∀ p, ι ((X : R[X]) • p) = t (ι p)
  injective : Function.Injective ι
  exists_pow_mem : ∀ m, ∃ n : ℕ, (t ^ (n : ℤ)) m ∈ LinearMap.range ι

variable {t : M ≃ₗ[R] M} {ι : M₀ →ₗ[R] M}

omit [IsScalarTower R R[X] M₀] in
theorem IsChart.map_X_pow (h : IsChart t ι) (n : ℕ) (p : M₀) :
    ι ((X : R[X]) ^ n • p) = (t ^ (n : ℤ)) (ι p) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_smul, h.map_X, ih, Nat.cast_succ, add_comm, zpow_add, zpow_one,
      LinearEquiv.mul_apply]

omit [IsScalarTower R R[X] M₀] in
theorem IsChart.zpow_map_mem (h : IsChart t ι) {n : ℤ} (hn : 0 ≤ n) {m : M}
    (hm : m ∈ LinearMap.range ι) : (t ^ n) m ∈ LinearMap.range ι := by
  obtain ⟨p, rfl⟩ := hm
  lift n to ℕ using hn
  exact ⟨(X : R[X]) ^ n • p, h.map_X_pow n p⟩

omit [IsScalarTower R R[X] M₀] in
theorem IsChart.exists_zpow_mem (h : IsChart t ι) (m : M) :
    ∃ N : ℤ, ∀ n, N ≤ n → (t ^ n) m ∈ LinearMap.range ι := by
  obtain ⟨N, hN⟩ := h.exists_pow_mem m
  refine ⟨N, fun n hn ↦ ?_⟩
  have := h.zpow_map_mem (n := n - N) (by omega) hN
  rwa [← LinearEquiv.mul_apply, ← zpow_add, sub_add_cancel] at this

omit [IsScalarTower R R[X] M₀] in
/-- Composing a chart with a power of `t` gives a chart again. -/
theorem IsChart.zpow_comp (h : IsChart t ι) (a : ℤ) :
    IsChart t ((t ^ a : M ≃ₗ[R] M).toLinearMap.comp ι) where
  map_X p := by
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, h.map_X,
      ← LinearEquiv.mul_apply, (Commute.refl t).zpow_left a |>.eq]
  injective := (t ^ a : M ≃ₗ[R] M).injective.comp h.injective
  exists_pow_mem m := by
    obtain ⟨N, hN⟩ := h.exists_zpow_mem ((t ^ (-a)) m)
    obtain ⟨n, hn⟩ : ∃ n : ℕ, N ≤ (n : ℤ) := ⟨N.toNat, Int.self_le_toNat N⟩
    obtain ⟨p, hp⟩ := hN n hn
    refine ⟨n, p, ?_⟩
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, hp,
      ← LinearEquiv.mul_apply, ← zpow_add]
    congr 2
    ring

variable (R) in
/-- The Laurent polynomials of degree at most `b`. -/
def laurentLE (b : ℤ) : Submodule R R[T;T⁻¹] where
  carrier := {f | ∀ i, b < i → f.coeff i = 0}
  add_mem' hf hg i hi := by simp [hf i hi, hg i hi]
  zero_mem' i hi := by simp
  smul_mem' c f hf i hi := by simp [hf i hi]

theorem laurentLE_mono {b c : ℤ} (hbc : b ≤ c) : laurentLE R b ≤ laurentLE R c :=
  fun _ hf i hi ↦ hf i (hbc.trans_lt hi)

theorem exists_mem_laurentLE (f : R[T;T⁻¹]) : ∃ b, f ∈ laurentLE R b := by
  obtain ⟨b, hb⟩ := f.coeff.support.bddAbove
  exact ⟨b, fun i hi ↦ Finsupp.notMem_support_iff.1 fun h ↦ (hb h).not_gt hi⟩

theorem T_neg_mul_mem_laurentLE {b : ℤ} {f : R[T;T⁻¹]} (hf : f ∈ laurentLE R b) :
    LaurentPolynomial.T (-1) * f ∈ laurentLE R b := fun i hi ↦ by
  rw [LaurentPolynomial.T, AddMonoidAlgebra.coeff_single_mul_apply, one_mul]
  exact hf _ (by omega)

theorem mem_degreeLE_of_toLaurent {b : ℕ} {f : R[X]}
    (hf : f.toLaurent ∈ laurentLE R b) : f ∈ Polynomial.degreeLE R (b : WithBot ℕ) := by
  rw [Polynomial.mem_degreeLE, Polynomial.degree_le_iff_coeff_zero]
  intro n hn
  have hn' : b < n := by exact_mod_cast hn
  by_contra hne
  have hmem : (n : ℤ) ∈ f.toLaurent.coeff.support := by
    rw [LaurentPolynomial.support_coeff_toLaurent]
    exact Finset.mem_map.2 ⟨n, Polynomial.mem_support_iff.2 hne, rfl⟩
  exact Finsupp.mem_support_iff.1 hmem (hf n (by omega))

omit [IsScalarTower R R[X] M₀] in
/-- Two representations of an element as a twisted element of the chart give the same extension
of an `R[X]`-linear form. -/
theorem IsChart.extend_unique (h : IsChart t ι) (φ : M₀ →ₗ[R[X]] R[X]) {m : M} {n n' : ℕ}
    {p p' : M₀} (hp : ι p = (t ^ (n : ℤ)) m) (hp' : ι p' = (t ^ (n' : ℤ)) m) :
    LaurentPolynomial.T (-(n : ℤ)) * (φ p).toLaurent =
      LaurentPolynomial.T (-(n' : ℤ)) * (φ p').toLaurent := by
  wlog hle : n ≤ n' generalizing n n' p p'
  · exact (this hp' hp (le_of_not_ge hle)).symm
  obtain ⟨d, rfl⟩ := Nat.le.dest hle
  obtain rfl : p' = (X : R[X]) ^ d • p := h.injective <| by
    rw [hp', h.map_X_pow, hp, ← LinearEquiv.mul_apply, ← zpow_add, Nat.cast_add, add_comm]
  rw [map_smul, smul_eq_mul, map_mul, Polynomial.toLaurent_X_pow, ← mul_assoc,
    ← LaurentPolynomial.T_add]
  congr 2
  push_cast
  ring

/-- An `R[X]`-linear form on a chart extends to `M`, `t` going to multiplication by `T`. -/
theorem IsChart.exists_extend (h : IsChart t ι) (φ : M₀ →ₗ[R[X]] R[X]) :
    ∃ ψ : M →ₗ[R] R[T;T⁻¹], (∀ p, ψ (ι p) = (φ p).toLaurent) ∧
      ∀ m, ψ (t.symm m) = LaurentPolynomial.T (-1) * ψ m := by
  choose n p hp using h.exists_pow_mem
  let ψ : M → R[T;T⁻¹] := fun m ↦ LaurentPolynomial.T (-(n m : ℤ)) * (φ (p m)).toLaurent
  have key : ∀ {m : M} {a : ℕ} {q : M₀}, ι q = (t ^ (a : ℤ)) m →
      ψ m = LaurentPolynomial.T (-(a : ℤ)) * (φ q).toLaurent :=
    fun hq ↦ h.extend_unique φ (hp _) hq
  refine ⟨{ toFun := ψ, map_add' := fun m m' ↦ ?_, map_smul' := fun c m ↦ ?_ },
    fun q ↦ ?_, fun m ↦ ?_⟩
  · have h₁ : ι ((X : R[X]) ^ n m' • p m) = (t ^ ((n m + n m' : ℕ) : ℤ)) m := by
      rw [h.map_X_pow, hp, ← LinearEquiv.mul_apply, ← zpow_add, Nat.cast_add, add_comm]
    have h₂ : ι ((X : R[X]) ^ n m • p m') = (t ^ ((n m + n m' : ℕ) : ℤ)) m' := by
      rw [h.map_X_pow, hp, ← LinearEquiv.mul_apply, ← zpow_add, Nat.cast_add]
    rw [key (a := n m + n m') (q := (X : R[X]) ^ n m' • p m + (X : R[X]) ^ n m • p m')
      (by rw [map_add, h₁, h₂, map_add]), key h₁, key h₂]
    simp only [map_add, mul_add]
  · rw [key (a := n m) (q := c • p m) (by rw [map_smul, hp, map_smul]), RingHom.id_apply,
      ← IsScalarTower.algebraMap_smul R[X] c (p m), map_smul, smul_eq_mul, map_mul,
      Polynomial.algebraMap_eq, Polynomial.toLaurent_C, LaurentPolynomial.C_eq_algebraMap,
      ← Algebra.smul_def, mul_smul_comm]
  · show ψ (ι q) = _
    rw [key (a := 0) (q := q) (by simp)]
    simp
  · show ψ (t.symm m) = _ * ψ m
    have h₁ : ι (p m) = (t ^ ((n m + 1 : ℕ) : ℤ)) (t.symm m) := by
      rw [hp, Nat.cast_succ, zpow_add, zpow_one, LinearEquiv.mul_apply,
        LinearEquiv.apply_symm_apply]
    rw [key h₁, key (hp m), ← mul_assoc, ← LaurentPolynomial.T_add]
    congr 2
    push_cast
    ring

variable {M₁ : Type*} [AddCommGroup M₁] [Module R[X] M₁] [Module R M₁] [IsScalarTower R R[X] M₁]
  {ι' : M₁ →ₗ[R] M}

/-- If `X` acts on `M₁` as `t⁻¹`, an extended form is bounded on the image of a finite `M₁` and
on a finitely generated submodule. -/
theorem exists_bound [Module.Finite R[X] M₁] (hX : ∀ p, ι' ((X : R[X]) • p) = t.symm (ι' p))
    {U : Submodule R M} (hU : U.FG) (ψ : M →ₗ[R] R[T;T⁻¹])
    (hψ : ∀ m, ψ (t.symm m) = LaurentPolynomial.T (-1) * ψ m) :
    ∃ b : ℕ, LinearMap.range ι' ⊔ U ≤ (laurentLE R b).comap ψ := by
  classical
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := R[X]) (M := M₁)
  obtain ⟨V, hV⟩ := hU
  choose β hβ using fun m ↦ exists_mem_laurentLE (ψ m)
  obtain ⟨b, hb⟩ := (S.image ι' ∪ V).finite_toSet.image β |>.bddAbove
  have hgen : ∀ m ∈ S.image ι' ∪ V, ψ m ∈ laurentLE R b.toNat := fun m hm ↦
    laurentLE_mono ((hb ⟨m, hm, rfl⟩).trans (Int.self_le_toNat b)) (hβ m)
  refine ⟨b.toNat, sup_le ?_ ?_⟩
  · rintro _ ⟨q, rfl⟩
    rw [Submodule.mem_comap]
    suffices ∀ n : ℕ, ψ (ι' ((X : R[X]) ^ n • q)) ∈ laurentLE R b.toNat by simpa using this 0
    have hq : q ∈ Submodule.span R[X] (S : Set M₁) := hS ▸ Submodule.mem_top
    induction hq using Submodule.span_induction with
    | mem x hx =>
      intro n
      induction n with
      | zero => simpa using hgen _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx))
      | succ n ih =>
        rw [pow_succ', mul_smul, hX, hψ]
        exact T_neg_mul_mem_laurentLE ih
    | zero => intro n; simp
    | add x y _ _ hx hy => intro n; simpa using add_mem (hx n) (hy n)
    | smul f x _ hx =>
      induction f using Polynomial.induction_on' with
      | add f g hf hg => intro n; simpa [add_smul] using add_mem (hf n) (hg n)
      | monomial i c =>
        intro n
        rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_smul, ← Polynomial.algebraMap_eq,
          IsScalarTower.algebraMap_smul, smul_comm, ← mul_smul, ← pow_add, map_smul, map_smul]
        exact Submodule.smul_mem _ c (hx _)
  · rw [← hV, Submodule.span_le]
    exact fun m hm ↦ hgen m (Finset.mem_union_right _ hm)

/-- In a finite projective chart, the elements whose image lies in the image of a finite module
on which `X` acts as `t⁻¹`, plus a finitely generated submodule, lie in a finitely generated
submodule. -/
theorem IsChart.exists_fg_comap [Module.Finite R[X] M₀] [Module.Projective R[X] M₀]
    [Module.Finite R[X] M₁] (h : IsChart t ι)
    (hX : ∀ p, ι' ((X : R[X]) • p) = t.symm (ι' p)) {U : Submodule R M} (hU : U.FG) :
    ∃ S : Submodule R M₀, S.FG ∧ (LinearMap.range ι' ⊔ U).comap ι ≤ S := by
  classical
  obtain ⟨r, s, e, -, -, hse⟩ := Module.Finite.exists_comp_eq_id_of_projective R[X] M₀
  choose ψ hψι hψt using fun i ↦ h.exists_extend ((LinearMap.proj i).comp e)
  choose b hb using fun i ↦ exists_bound hX hU (ψ i) (hψt i)
  let B := Finset.univ.sup b
  refine ⟨Submodule.span R (Set.range fun ij : Fin r × Fin (B + 1) ↦
      (X : R[X]) ^ (ij.2 : ℕ) • s (Pi.single ij.1 1)),
    Submodule.fg_span (Set.finite_range _), fun p hp ↦ ?_⟩
  have hdeg : ∀ i, e p i ∈ Polynomial.degreeLE R (B : WithBot ℕ) := fun i ↦ by
    refine mem_degreeLE_of_toLaurent
      (laurentLE_mono (Int.ofNat_le.2 (Finset.le_sup (Finset.mem_univ i))) ?_)
    have := hb i hp
    rwa [Submodule.mem_comap, hψι] at this
  rw [show p = ∑ i, e p i • s (Pi.single i 1) from by
    conv_lhs => rw [← LinearMap.id_apply (R := R[X]) p, ← hse, LinearMap.comp_apply,
      pi_eq_sum_univ (e p), map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul]
    congr 2
    ext j
    simp [Pi.single_apply, eq_comm]]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  have hmem := hdeg i
  rw [Polynomial.degreeLE_eq_span_X_pow] at hmem
  generalize e p i = f at hmem ⊢
  induction hmem using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hf)
    exact Submodule.subset_span ⟨(i, ⟨j, Finset.mem_range.1 hj⟩), rfl⟩
  | zero => simp
  | add f g _ _ hf hg => rw [add_smul]; exact add_mem hf hg
  | smul c f _ hf => rw [smul_assoc]; exact Submodule.smul_mem _ c hf

/-- Two finite charts span the overlap module up to a finitely generated submodule. -/
theorem exists_fg_sup_eq_top [Module.Finite R[X] M₀] (h : IsChart t ι) (h' : IsChart t.symm ι') :
    ∃ U : Submodule R M, U.FG ∧ LinearMap.range ι ⊔ LinearMap.range ι' ⊔ U = ⊤ ∧
      ∃ a₀ : ℤ, ∀ a, a₀ ≤ a →
        LinearMap.range ι ⊔ LinearMap.range ((t ^ a : M ≃ₗ[R] M).toLinearMap.comp ι') = ⊤ := by
  classical
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := R[X]) (M := M₀)
  choose N hN using fun x : M₀ ↦ h'.exists_zpow_mem (ι x)
  obtain ⟨a₀, ha₀⟩ := S.finite_toSet.image N |>.bddAbove
  let W : Set M := (fun xn : M₀ × ℤ ↦ (t ^ xn.2) (ι xn.1)) '' ((S : Set M₀) ×ˢ Set.Icc (-a₀) 0)
  have hgen : ∀ P : Submodule R M,
      (∀ x ∈ S, ∀ n : ℤ, (t ^ n) (ι x) ∈ P) → P = ⊤ := by
    intro P hP
    refine eq_top_iff.2 fun m _ ↦ ?_
    obtain ⟨n, q, hq⟩ := h.exists_pow_mem m
    suffices ∀ z : ℤ, (t ^ z) (ι q) ∈ P by
      simpa [hq, ← LinearEquiv.mul_apply, ← zpow_add] using this (-(n : ℤ))
    have hq' : q ∈ Submodule.span R[X] (S : Set M₀) := hS ▸ Submodule.mem_top
    clear hq
    induction hq' using Submodule.span_induction with
    | mem x hx => exact hP x hx
    | zero => simp
    | add x y _ _ hx hy => intro z; simpa using add_mem (hx z) (hy z)
    | smul f x _ hx =>
      induction f using Polynomial.induction_on' with
      | add f g hf hg => intro z; simpa [add_smul] using add_mem (hf z) (hg z)
      | monomial i c =>
        intro z
        rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_smul, ← Polynomial.algebraMap_eq,
          IsScalarTower.algebraMap_smul, map_smul, map_smul, h.map_X_pow,
          ← LinearEquiv.mul_apply, ← zpow_add]
        exact P.smul_mem c (hx _)
  have hneg : ∀ x ∈ S, ∀ n : ℤ, n ≤ -a₀ → (t ^ n) (ι x) ∈ LinearMap.range ι' := by
    intro x hx n hn
    have := hN x (-n) (by have := ha₀ ⟨x, hx, rfl⟩; omega)
    rwa [show t.symm = t⁻¹ from rfl, inv_zpow', neg_neg] at this
  refine ⟨Submodule.span R W, Submodule.fg_span
      ((S.finite_toSet.prod (Set.finite_Icc _ _)).image _),
    hgen _ fun x hx n ↦ ?_, a₀, fun a ha ↦ hgen _ fun x hx n ↦ ?_⟩
  · rcases le_total 0 n with hn | hn
    · exact Submodule.mem_sup_left (Submodule.mem_sup_left (h.zpow_map_mem hn ⟨x, rfl⟩))
    rcases le_total n (-a₀) with hn' | hn'
    · exact Submodule.mem_sup_left (Submodule.mem_sup_right (hneg x hx n hn'))
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨(x, n), ⟨hx, hn', hn⟩, rfl⟩)
  · rcases le_total 0 n with hn | hn
    · exact Submodule.mem_sup_left (h.zpow_map_mem hn ⟨x, rfl⟩)
    · obtain ⟨q, hq⟩ := hneg x hx (n - a) (by omega)
      refine Submodule.mem_sup_right ⟨q, ?_⟩
      simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, hq,
        ← LinearEquiv.mul_apply, ← zpow_add, add_sub_cancel]

end ClassicalLanglands.DetCohomology.Lattice
