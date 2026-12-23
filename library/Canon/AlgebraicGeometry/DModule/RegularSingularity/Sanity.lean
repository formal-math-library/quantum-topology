import Canon.AlgebraicGeometry.DModule.RegularSingularity
import Canon.Lemmas.ComplementaryLemmas.RegularSingularity.Exponential
import Canon.Lemmas.ComplementaryLemmas.RegularSingularity.OpenSubset
import Canon.Lemmas.ComplementaryLemmas.RegularSingularity.Plane
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Finiteness.Cardinality

noncomputable section

open CategoryTheory Limits TensorProduct

universe u

namespace Algebra

open ComplementaryLemmas.RegularSingularity

section Curve

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]

/-- If every logarithmic vector field maps `w` into `w S`, every element of `D̄_C` maps
`w S` into `w S`. -/
theorem logDiffOp_preserves (S : Subalgebra k R) (t w : R)
    (hw : ∀ δ : Derivation k R R, (∀ s ∈ S, δ s ∈ S) → (∃ s ∈ S, δ t = t * s) →
      ∃ s ∈ S, δ w = w * s)
    {Q : diffOp k R} (hQ : Q ∈ logDiffOp S t) :
    ∀ s ∈ S, ∃ s' ∈ S, (Q : Module.End k R) (w * s) = w * s' := by
  induction hQ using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨a, ha, rfl⟩ | ⟨δ, ⟨hδS, hδt⟩, rfl⟩
    · intro s hs
      exact ⟨a * s, mul_mem ha hs, by rw [mulDiffOp_apply]; ring⟩
    · intro s hs
      obtain ⟨s0, hs0, h0⟩ := hw δ hδS hδt
      refine ⟨δ s + s * s0, add_mem (hδS s hs) (mul_mem hs hs0), ?_⟩
      rw [derivationDiffOp_apply, Derivation.leibniz, h0, smul_eq_mul, smul_eq_mul]
      ring
  | algebraMap c =>
    intro s hs
    refine ⟨algebraMap k R c * s, mul_mem (S.algebraMap_mem c) hs, ?_⟩
    change algebraMap k (Module.End k R) c (w * s) = _
    rw [Module.algebraMap_end_apply, Algebra.smul_def]
    ring
  | add x y _ _ hx hy =>
    intro s hs
    obtain ⟨a, ha, hxa⟩ := hx s hs
    obtain ⟨b, hb, hyb⟩ := hy s hs
    refine ⟨a + b, add_mem ha hb, ?_⟩
    change (x : Module.End k R) (w * s) + (y : Module.End k R) (w * s) = _
    rw [hxa, hyb, mul_add]
  | mul x y _ _ hx hy =>
    intro s hs
    obtain ⟨b, hb, hyb⟩ := hy s hs
    obtain ⟨a, ha, hxa⟩ := hx b hb
    refine ⟨a, ha, ?_⟩
    change (x : Module.End k R) ((y : Module.End k R) (w * s)) = _
    rw [hyb, hxa]

/-- The `O_{C⁺}`-span of one function `w` is `w S`. -/
theorem mem_functionSpan_singleton (S : Subalgebra k R) (w x : R) :
    x ∈ functionSpan S ({w} : Finset R) ↔ ∃ s ∈ S, x = w * s := by
  rw [functionSpan, Finset.coe_singleton, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨⟨a, s, hs, rfl⟩, rfl⟩
    exact ⟨s, hs, show s * w = w * s from mul_comm s w⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨⟨mulDiffOp k R s, s, hs, rfl⟩, show s * w = w * s from mul_comm s w⟩

/-- `w S` is a `D̄_C`-lattice when every logarithmic vector field maps `w` into `w S`. -/
theorem isLogLattice_singleton (S : Subalgebra k R) (t w : R)
    (hw : ∀ δ : Derivation k R R, (∀ s ∈ S, δ s ∈ S) → (∃ s ∈ S, δ t = t * s) →
      ∃ s ∈ S, δ w = w * s) :
    IsLogLattice S t ({w} : Finset R) := by
  intro Q hQ x hx
  obtain ⟨s, hs, rfl⟩ := (mem_functionSpan_singleton S w x).1 hx
  obtain ⟨s', hs', e⟩ := logDiffOp_preserves S t w hw hQ s hs
  exact (mem_functionSpan_singleton S w _).2 ⟨s', hs', e⟩

/-- `O_{C⁺} ⊆ D̄_C`: multiplication by a function on `C⁺` lies in `D̄_C`.
Catalogue: rt-con-subalgebra-d-c-d-c-generated-t-t-o-c. -/
theorem mulDiffOp_mem_logDiffOp (S : Subalgebra k R) (t : R) {a : R} (ha : a ∈ S) :
    mulDiffOp k R a ∈ logDiffOp S t :=
  Algebra.subset_adjoin (Or.inl ⟨a, ha, rfl⟩)

/-- `∂_t ∉ D̄_C`: a vector field with `∂ t = 1` is not in `D̄_C` when `t` is not a unit of
`O_{C⁺}` (every element of `D̄_C` preserves `t S`, and `∂ t = 1`).
Catalogue: rt-con-subalgebra-d-c-d-c-generated-t-t-o-c. -/
theorem derivationDiffOp_not_mem_logDiffOp (S : Subalgebra k R) (t : R)
    (htS : ∀ s ∈ S, t * s ≠ 1) (δ : Derivation k R R) (hδ : δ t = 1) :
    derivationDiffOp δ ∉ logDiffOp S t := by
  intro h
  obtain ⟨s, hs, e⟩ := logDiffOp_preserves S t t (fun _ _ h' => h') h 1 S.one_mem
  rw [mul_one, derivationDiffOp_apply, hδ] at e
  exact htS s hs e.symm

/-- The structure sheaf `O_C` (the trivial connection) has RS at the boundary of every chart
(`t` a unit of `R`, `R = S[1/t]`). Each `m` lies in the lattice `t^{-n} S`.
Catalogue: rt-def-regular-singularities. -/
theorem hasRegularSingularities_self (S : Subalgebra k R) (t : R) (ht : IsUnit t)
    (hS : ∀ r : R, ∃ n : ℕ, t ^ n * r ∈ S) : HasRegularSingularities R S t := by
  obtain ⟨u, hu⟩ := ht
  intro m
  obtain ⟨n, hn⟩ := hS m
  have hv : (↑u⁻¹ : R) * t = 1 := by rw [← hu, Units.inv_mul]
  have hw : ∀ δ : Derivation k R R, (∀ s ∈ S, δ s ∈ S) → (∃ s ∈ S, δ t = t * s) →
      ∃ s ∈ S, δ ((↑u⁻¹ : R) ^ n) = (↑u⁻¹ : R) ^ n * s := by
    rintro δ - ⟨s0, hs0, h0⟩
    have h1 : δ (↑u⁻¹ : R) = (↑u⁻¹ : R) * -s0 := by
      have e := congrArg δ hv
      rw [Derivation.leibniz, Derivation.map_one_eq_zero, h0] at e
      simp only [smul_eq_mul] at e
      linear_combination (↑u⁻¹ : R) * e - (δ (↑u⁻¹ : R) + (↑u⁻¹ : R) * s0) * hv
    refine ⟨-((n : R) * s0), neg_mem (mul_mem (natCast_mem S n) hs0), ?_⟩
    rw [Derivation.leibniz_pow, h1]
    rcases n with _ | n
    · simp only [zero_tsub, pow_zero, mul_neg, smul_eq_mul, one_mul, zero_nsmul, Nat.cast_zero,
        zero_mul, neg_zero, mul_zero]
    · simp only [nsmul_eq_mul, smul_eq_mul, Nat.add_sub_cancel, pow_succ, Nat.cast_succ]
      ring
  refine ⟨{(↑u⁻¹ : R) ^ n}, (mem_functionSpan_singleton S _ m).2 ⟨_, hn, ?_⟩,
    isLogLattice_singleton S t _ hw⟩
  rw [← hu, ← mul_assoc, ← mul_pow, Units.inv_mul, one_pow, one_mul]

/-- `O_C` is an `O`-coherent `D_C`-module with RS at the boundary of every chart.
Catalogue: rt-def-regular-singularities. -/
theorem isRegularSingular_self (S : Subalgebra k R) (t : R) (ht : IsUnit t)
    (hS : ∀ r : R, ∃ n : ℕ, t ^ n * r ∈ S) : IsRegularSingular R S t := by
  refine ⟨?_, ⟨{1}, fun m => ⟨0, ?_⟩⟩, hasRegularSingularities_self S t ht hS⟩
  · obtain ⟨u, rfl⟩ := ht
    exact (Units.mulLeft u).bijective
  · rw [pow_zero, one_smul, Finset.coe_singleton, Submodule.mem_span_singleton]
    exact ⟨⟨mulDiffOp k R m, m, rfl⟩, mul_one m⟩

/-- Non-instance: with `t = 0` on `O_C ≠ 0`, `t` kills `1`, so `O_C` is not a `D_{D(t)}`-module
and not RS at the chart.
Catalogue: rt-def-regular-singularities. -/
theorem not_isRegularSingular_zero [Nontrivial R] (S : Subalgebra k R) :
    ¬ IsRegularSingular R S (0 : R) := fun h =>
  one_ne_zero (h.1.1 (a₁ := (1 : R)) (a₂ := 0)
    (show mulDiffOp k R 0 • (1 : R) = mulDiffOp k R 0 • 0 by rw [map_zero, zero_smul, zero_smul]))

/-- `0 ∈ α(O_C)` when `t` is a local parameter (`t ∈ S`, `t S` radical), not a unit of `O_{C⁺}`,
and an Euler field `θ` (`θ t = t`) exists: `θ̄ = 0` on `S / tS`.
Catalogue: rt-def-exponents-regular-singular-connection. -/
theorem zero_mem_exponents_self (S : Subalgebra k R) (t : R) (htS' : t ∈ S)
    (hrad : ∀ s ∈ S, ∀ n : ℕ, (∃ s' ∈ S, s ^ n = t * s') → ∃ s' ∈ S, s = t * s')
    (htS : ∀ s ∈ S, t * s ≠ 1)
    (θ : Derivation k R R) (hθS : ∀ s ∈ S, θ s ∈ S) (hθ : θ t = t) :
    (0 : k) ∈ exponents R S t := by
  refine ⟨htS', hrad, θ, hθS, ⟨0, S.zero_mem, by rw [hθ]; ring⟩, {1},
    isLogLattice_singleton S t 1 fun δ _ _ => ⟨0, S.zero_mem, ?_⟩, 1,
    (mem_functionSpan_singleton S 1 1).2 ⟨1, S.one_mem, (mul_one 1).symm⟩, ?_, 0, zero_mem _, ?_⟩
  · rw [mul_zero, Derivation.map_one_eq_zero]
  · intro y hy h
    obtain ⟨s, hs, rfl⟩ := (mem_functionSpan_singleton S 1 y).1 hy
    have e : (1 : R) = t * (1 * s) := h
    rw [one_mul] at e
    exact htS s hs e.symm
  · rw [map_zero, zero_smul, sub_zero, smul_zero]
    exact θ.map_one_eq_zero

/-- `1 ∈ α(O_C)` as well (lattice `t S`, on which `θ̄ = 1`): `α` is the union over all lattices,
so `α(O_C) ⊇ {0, 1}` and `α(O_C) ≠ {0}`.
Catalogue: rt-def-exponents-regular-singular-connection. -/
theorem one_mem_exponents_self (S : Subalgebra k R) (t : R) (ht : IsUnit t) (htS' : t ∈ S)
    (hrad : ∀ s ∈ S, ∀ n : ℕ, (∃ s' ∈ S, s ^ n = t * s') → ∃ s' ∈ S, s = t * s')
    (htS : ∀ s ∈ S, t * s ≠ 1)
    (θ : Derivation k R R) (hθS : ∀ s ∈ S, θ s ∈ S) (hθ : θ t = t) :
    (1 : k) ∈ exponents R S t := by
  refine ⟨htS', hrad, θ, hθS, ⟨0, S.zero_mem, by rw [hθ]; ring⟩, {t},
    isLogLattice_singleton S t t fun _ _ h => h, t,
    (mem_functionSpan_singleton S t t).2 ⟨1, S.one_mem, (mul_one t).symm⟩, ?_, 0, zero_mem _, ?_⟩
  · intro y hy h
    obtain ⟨s, hs, rfl⟩ := (mem_functionSpan_singleton S t y).1 hy
    exact htS s hs (ht.mul_left_cancel (by rw [mul_one]; exact h)).symm
  · rw [map_one, one_smul, smul_zero]
    show θ t - t = 0
    rw [hθ, sub_self]

/-- Degenerate: with `t = 1` the chart has no point at infinity (`E / tE = 0`), so there are no
exponents.
Catalogue: rt-def-exponents-regular-singular-connection. -/
theorem exponents_one (S : Subalgebra k R) (F : Type u) [AddCommGroup F]
    [Module (diffOp k R) F] : exponents F S 1 = ∅ := by
  refine Set.eq_empty_of_subset_empty ?_
  rintro c ⟨-, -, θ, -, -, s, -, x, hx, hne, -⟩
  exact hne x hx (by rw [map_one, one_smul])

/-- In `M_α = D / D(θ - α)` the class of `1` is an eigenvector: `θ [1] = α [1]`.
Catalogue: rt-con-rank-one-d-modules-m-d-d. -/
theorem eulerQuotient_smul_mk_one (θ : Derivation k R R) (α : k) :
    (derivationDiffOp θ • Submodule.Quotient.mk 1 : eulerQuotient θ α) =
      algebraMap k (diffOp k R) α • Submodule.Quotient.mk 1 := by
  rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one]
  exact Submodule.subset_span rfl

/-- Degenerate: with `θ = 0` and `α` a unit, `D(θ - α) = D`, so `M_α = 0`.
Catalogue: rt-con-rank-one-d-modules-m-d-d. -/
theorem eulerQuotient_zero_subsingleton (α : k) (hα : IsUnit α) :
    Subsingleton (eulerQuotient (0 : Derivation k R R) α) := by
  refine Submodule.Quotient.subsingleton_iff.2 ?_
  obtain ⟨u, rfl⟩ := hα
  refine Submodule.eq_top_iff'.2 fun Q => ?_
  have hmem := Submodule.mem_span_singleton_self (R := diffOp k R)
    (derivationDiffOp (0 : Derivation k R R) - algebraMap k (diffOp k R) (u : k))
  have e : Q = (-(Q * algebraMap k (diffOp k R) (↑u⁻¹ : k))) *
      (derivationDiffOp (0 : Derivation k R R) - algebraMap k (diffOp k R) (u : k)) := by
    apply Subtype.ext; apply LinearMap.ext; intro x
    simp only [derivationDiffOp, Derivation.coe_zero_linearMap, MulMemClass.coe_mul,
      NegMemClass.coe_neg, SubalgebraClass.coe_algebraMap, AddSubgroupClass.coe_sub, zero_sub,
      Module.End.mul_apply, LinearMap.neg_apply, Module.algebraMap_end_apply, smul_smul,
      Units.inv_mul, one_smul, map_neg, neg_neg]
  rw [e]
  exact Submodule.smul_mem _ _ hmem

/-- Every element of a zero module is zero. -/
theorem eq_zero_of_isZero {A : Type u} [Ring A] {M : ModuleCat.{u} A} (hM : IsZero M) (m : M) :
    m = 0 := by
  have h : (𝟙 M : M ⟶ M) = 0 := hM.eq_of_src _ _
  simpa only [ModuleCat.hom_id, LinearMap.id_coe, id_eq, ModuleCat.hom_zero,
    LinearMap.zero_apply] using congrArg (fun f : M ⟶ M => f.hom m) h

/-- Degenerate: a zero module has RS at every chart.
Catalogue: rt-def-regular-singularities. -/
theorem hasRegularSingularities_of_isZero {S : Subalgebra k R} {t : R}
    {M : ModuleCat.{u} (diffOp k R)} (hM : IsZero M) : HasRegularSingularities M S t := fun m =>
  ⟨∅, by rw [eq_zero_of_isZero hM m]; exact zero_mem _,
    fun Q _ x _ => by rw [eq_zero_of_isZero hM (Q • x)]; exact zero_mem _⟩

/-- Degenerate: a zero module has no exponents.
Catalogue: rt-def-exponents-regular-singular-connection. -/
theorem exponents_eq_empty_of_isZero {S : Subalgebra k R} {t : R}
    {M : ModuleCat.{u} (diffOp k R)} (hM : IsZero M) : exponents M S t = ∅ := by
  refine Set.eq_empty_of_subset_empty ?_
  rintro c ⟨-, -, θ, -, -, s, -, x, hx, hne, -⟩
  exact hne x hx ((eq_zero_of_isZero hM x).trans (eq_zero_of_isZero hM _).symm)

end Curve

open Polynomial in
/-- In Miličić's `M_1 = D(1) / D(z∂ - 1)` the class of `1` is non-zero (`z` solves `z∂ f = f`).
Catalogue: rt-con-rank-one-d-modules-m-d-d. -/
theorem eulerQuotient_mk_one_ne_zero :
    (Submodule.Quotient.mk 1 : eulerQuotient ((X : ℚ[X]) • derivative') (1 : ℚ)) ≠ 0 := by
  intro h
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton] at h
  obtain ⟨a, ha⟩ := h
  have e := congrArg (fun P : diffOp ℚ ℚ[X] => (P : Module.End ℚ ℚ[X]) X) ha
  exact (X_ne_zero : (X : ℚ[X]) ≠ 0) (by
    simpa only [X_ne_zero, OneMemClass.coe_one, Module.End.one_apply, map_one, smul_eq_mul,
      MulMemClass.coe_mul, AddSubgroupClass.coe_sub, Module.End.mul_apply, LinearMap.sub_apply,
      derivationDiffOp_apply, Derivation.coe_smul, Pi.smul_apply, derivative'_apply, derivative_X,
      mul_one, sub_self, map_zero] using e.symm)

open Polynomial in
/-- On `𝔸¹ = Spec ℚ[X]` with the local parameter `t = X` at `0`, `0 ∈ α(O)` (lattice `ℚ[X]`,
Euler field `X ∂_X`).
Catalogue: rt-def-exponents-regular-singular-connection. -/
theorem zero_mem_exponents_X : (0 : ℚ) ∈ exponents ℚ[X] (⊤ : Subalgebra ℚ ℚ[X]) X := by
  refine zero_mem_exponents_self _ X trivial ?_ ?_ ((X : ℚ[X]) • derivative') (fun _ _ => trivial)
    ?_
  · rintro s - n ⟨s', -, e⟩
    obtain ⟨q, hq⟩ := prime_X.dvd_of_dvd_pow (e ▸ dvd_mul_right X s' : (X : ℚ[X]) ∣ s ^ n)
    exact ⟨q, trivial, hq⟩
  · intro s _ h
    exact not_isUnit_X (IsUnit.of_mul_eq_one _ h)
  · simp only [Derivation.smul_apply, derivative'_apply, derivative_X, smul_eq_mul, mul_one]

open Polynomial in
/-- `t = X²` is not a local parameter at `0` (`X² ℚ[X]` is not radical), so the chart has no
exponents; without the local-parameter condition `1/2` would be an exponent of `O` (`θ = X∂/2`).
Catalogue: rt-def-exponents-regular-singular-connection. -/
theorem exponents_X_sq_eq_empty : exponents ℚ[X] (⊤ : Subalgebra ℚ ℚ[X]) (X ^ 2) = ∅ := by
  refine Set.eq_empty_of_subset_empty ?_
  rintro c ⟨-, hrad, -⟩
  obtain ⟨s', -, e⟩ := hrad X trivial 2 ⟨1, trivial, (mul_one _).symm⟩
  have := congrArg (fun p : ℚ[X] => p.coeff 1) e
  simp only [coeff_X_one, pow_two, mul_assoc, coeff_X_mul, mul_coeff_zero, coeff_X_zero, zero_mul,
    one_ne_zero] at this

section Variety

variable {k B : Type u} [CommRing k] [CommRing B] [Algebra k B]

/-- Degenerate: a zero `O`-coherent module on a curve is RS at every point at infinity (its
restrictions are zero).
Catalogue: rt-def-regular-singularities. -/
theorem isRegularSingularAtInfinity_of_isZero [hB : IsDedekindDomain B]
    [hk : Algebra.FiniteType k B] {F : ModuleCat.{u} (diffOp k B)} (hF : IsZero F) :
    IsRegularSingularAtInfinity F :=
  ⟨hB, hk, ⟨∅, fun m => ⟨0, by rw [eq_zero_of_isZero hF (_ • m)]; exact zero_mem _⟩⟩,
    fun _ _ _ _ _ _ _ _ _ _ _ => hasRegularSingularities_of_isZero (Functor.map_isZero _ hF)⟩

/-- Degenerate: the zero module is RS holonomic on every curve.
Catalogue: rt-def-regular-holonomic-d-module-curve. -/
theorem isRegularHolonomicOn_of_isZero [hB : IsDedekindDomain B] [hk : Algebra.FiniteType k B]
    {F : ModuleCat.{u} (diffOp k B)} (hF : IsZero F) : IsRegularHolonomicOn F :=
  ⟨hB, hk,
    ⟨⟨∅, Submodule.eq_top_iff'.2 fun m => by rw [eq_zero_of_isZero hF m]; exact zero_mem _⟩⟩,
    1, one_mem _, fun _ _ _ φ h =>
      have := isDedekindDomain_away φ (one_mem _) h
      have := finiteType_away φ h
      isRegularSingularAtInfinity_of_isZero (Functor.map_isZero _ hF)⟩

/-- Non-instance: `O_C^{(ℕ)}`, a countable direct sum of copies of `O_C`, is not finitely
generated over `D_C` (a finite set lies in finitely many summands), so it is not RS holonomic.
Catalogue: rt-def-regular-holonomic-d-module-curve. -/
theorem not_isRegularHolonomicOn_finsupp [Nontrivial B] :
    ¬ IsRegularHolonomicOn (ModuleCat.of (diffOp k B) (ℕ →₀ B)) := by
  rintro ⟨-, -, ⟨s, hs⟩, -⟩
  set T : Set ℕ := ⋃ f ∈ (s : Set (ℕ →₀ B)), (f.support : Set ℕ)
  have hT : T.Finite := s.finite_toSet.biUnion fun f _ => f.support.finite_toSet
  obtain ⟨n, hn⟩ := hT.infinite_compl.nonempty
  have hle : Submodule.span (diffOp k B) (s : Set (ℕ →₀ B)) ≤ Finsupp.supported B (diffOp k B) T :=
    Submodule.span_le.2 fun f hf =>
      (Finsupp.mem_supported _ _).2
        (Set.subset_biUnion_of_mem (u := fun f => (f.support : Set ℕ)) hf)
  have h1 := hle (hs ▸ Submodule.mem_top : Finsupp.single n (1 : B) ∈ _)
  rw [Finsupp.mem_supported, Finsupp.support_single _ one_ne_zero, Finset.coe_singleton,
    Set.singleton_subset_iff] at h1
  exact hn h1

/-- Left derived functors vanish on zero objects. -/
theorem isZero_leftDerived_obj {C D : Type*} [Category C] [Abelian C]
    [HasProjectiveResolutions C] [Category D] [Abelian D] (G : C ⥤ D) [G.Additive] (j : ℕ)
    {X : C} (hX : IsZero X) : IsZero ((G.leftDerived j).obj X) := by
  have : Projective X := hX.projective
  refine IsZero.of_iso ?_ ((ProjectiveResolution.self X).isoLeftDerivedObj G j)
  exact Functor.map_isZero _ (Functor.map_isZero _
    (Functor.map_isZero (ChainComplex.single₀ C) hX))

/-- Degenerate: the zero `D_X`-module is regular.
Catalogue: rt-def-regular-holonomic-d-module. -/
theorem isRegularDModule_of_isZero {F : ModuleCat.{u} (diffOp k B)} (hF : IsZero F) :
    IsRegularDModule F := fun _ _ _ _ _ _ j =>
  isRegularHolonomicOn_of_isZero (isZero_leftDerived_obj _ j hF)

/-- Degenerate: the zero `D_X`-module is `RS_Λ` for every `Λ`, even `Λ = ∅`.
Catalogue: rt-def-exponents-regular-singular-connection. -/
theorem isRegularDModuleIn_of_isZero (Λ : Set k) {F : ModuleCat.{u} (diffOp k B)}
    (hF : IsZero F) : IsRegularDModuleIn Λ F := by
  intro R _ _ _ _ φ j
  have h := isZero_leftDerived_obj (ModuleCat.balancedTensor (D := diffOp k B) (E := diffOp k R)
    (diffOpAlong φ)) j hF
  refine ⟨(isRegularHolonomicOn_of_isZero h).2.2.1, 1, one_mem _, fun R' _ _ ψ hψ => ?_⟩
  have := isDedekindDomain_away ψ (one_mem _) hψ
  have := finiteType_away ψ hψ
  have h' := Functor.map_isZero (ModuleCat.balancedTensor (D := diffOp k R) (E := diffOp k R')
    (diffOpAlong ψ)) h
  refine ⟨(isRegularSingularAtInfinity_of_isZero h').2.2.1, fun R'' _ _ ψ' _ _ S t _ _ _ => ?_⟩
  have h'' := Functor.map_isZero (ModuleCat.balancedTensor (D := diffOp k R') (E := diffOp k R'')
    (diffOpAlong ψ')) h'
  exact ⟨hasRegularSingularities_of_isZero h'', by
    rw [exponents_eq_empty_of_isZero h'']; exact Set.empty_subset _⟩

end Variety

section LogCurve

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]

/-- Every element of `D̄_C` preserves the ideal `t O_{C⁺}` of the boundary `V(t)`.
Catalogue: rt-con-subalgebra-d-c-d-c-generated-t-t-o-c. -/
theorem logDiffOp_preserves_mul_left (S : Subalgebra k R) (t : R) {Q : diffOp k R}
    (hQ : Q ∈ logDiffOp S t) : ∀ s ∈ S, ∃ s' ∈ S, (Q : Module.End k R) (t * s) = t * s' :=
  logDiffOp_preserves S t t (fun _ _ h => h) hQ

/-- `O_C ⊄ D̄_C`: multiplication by a function `r ∉ O_{C⁺}` is not in `D̄_C` (every element of
`D̄_C` preserves `O_{C⁺}`, and `r · 1 = r`).
Catalogue: rt-con-subalgebra-d-c-d-c-generated-t-t-o-c. -/
theorem mulDiffOp_not_mem_logDiffOp (S : Subalgebra k R) (t : R) {r : R} (hr : r ∉ S) :
    mulDiffOp k R r ∉ logDiffOp S t := by
  intro h
  obtain ⟨s, hs, e⟩ := logDiffOp_preserves S t 1
    (fun δ _ _ => ⟨0, S.zero_mem, by rw [Derivation.map_one_eq_zero, mul_zero]⟩) h 1 S.one_mem
  rw [mulDiffOp_apply, one_mul, mul_one, one_mul] at e
  exact hr (e ▸ hs)

/-- The order filtration of `D_C` is increasing. -/
theorem diffOpOrderLT_le_succ (n : ℕ) :
    diffOpOrderLT (AlgHom.id k R) n ≤ diffOpOrderLT (AlgHom.id k R) (n + 1) := by
  induction n with
  | zero => rw [diffOpOrderLT_zero]; exact bot_le
  | succ n ih => exact fun P hP => (mem_diffOpOrderLT_succ _ _ _).2 fun b => ih (hP b)

end LogCurve

section DiffOpLine

open Polynomial

/-- An operator of order `< n` on `ℚ[X]` that kills `1, X, …, X^{n-1}` kills `X^n`. -/
theorem apply_X_pow_eq_zero_of_mem_diffOpOrderLT : ∀ (n : ℕ) (P : ℚ[X] →ₗ[ℚ] ℚ[X]),
    P ∈ diffOpOrderLT (AlgHom.id ℚ ℚ[X]) n → (∀ j < n, P (X ^ j) = 0) → P (X ^ n) = 0 := by
  intro n
  induction n with
  | zero =>
    intro P hP _
    rw [diffOpOrderLT_zero, Submodule.mem_bot] at hP
    rw [hP]; rfl
  | succ n ih =>
    intro P hP hj
    have hQ := ih _ ((mem_diffOpOrderLT_succ _ _ _).1 hP X) fun j hjn => by
      simp only [diffOpCommutator, LinearMap.sub_apply, LinearMap.coe_comp, Function.comp_apply,
        LinearMap.mulLeft_apply, AlgHom.coe_id, id_eq]
      rw [← pow_succ', hj _ (by omega), hj _ (by omega), mul_zero, sub_zero]
    simp only [diffOpCommutator, LinearMap.sub_apply, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.mulLeft_apply, AlgHom.coe_id, id_eq] at hQ
    rw [pow_succ', sub_eq_zero.1 hQ, hj n (by omega), mul_zero]

/-- Non-instance failing the lattice clause: `D_{𝔸¹}` itself at the chart `(ℚ[X], 1)`. A
`D̄`-stable finite `ℚ[X]`-span containing `1` contains every `∂^N`, but its elements have bounded
order, and `∂^N` has order `N` (it does not kill `X^N`).
Catalogue: rt-def-regular-singularities. -/
theorem not_hasRegularSingularities_diffOp_line :
    ¬ HasRegularSingularities (diffOp ℚ ℚ[X]) (⊤ : Subalgebra ℚ ℚ[X]) 1 := by
  intro h
  obtain ⟨s, h1, hs⟩ := h 1
  have mono : Monotone (diffOpOrderLT (AlgHom.id ℚ ℚ[X])) :=
    monotone_nat_of_le_succ diffOpOrderLT_le_succ
  obtain ⟨N, hN⟩ : ∃ N, ∀ Q ∈ s,
      (Q : Module.End ℚ ℚ[X]) ∈ diffOpOrderLT (AlgHom.id ℚ ℚ[X]) N := by
    choose f hf using fun Q : diffOp ℚ ℚ[X] =>
      (Submodule.mem_iSup_of_directed _ mono.directed_le).1 Q.2
    exact ⟨s.sup f, fun Q hQ => mono (Finset.le_sup hQ) (hf Q)⟩
  have hspan : ∀ x ∈ functionSpan (⊤ : Subalgebra ℚ ℚ[X]) s,
      (x : Module.End ℚ ℚ[X]) ∈ diffOpOrderLT (AlgHom.id ℚ ℚ[X]) N := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy => exact hN y hy
    | zero => exact zero_mem _
    | add y z _ _ hy hz => exact add_mem hy hz
    | smul c y _ hy =>
      obtain ⟨c, hc⟩ := c
      obtain ⟨a, -, rfl⟩ := Subalgebra.mem_map.1 hc
      have e : ((⟨mulDiffOp ℚ ℚ[X] a, hc⟩ : (⊤ : Subalgebra ℚ ℚ[X]).map (mulDiffOp ℚ ℚ[X])) • y :
          diffOp ℚ ℚ[X]) = a • (y : Module.End ℚ ℚ[X]) := LinearMap.ext fun _ => rfl
      rw [e]
      exact Submodule.smul_mem _ a hy
  set d := derivationDiffOp (derivative' : Derivation ℚ ℚ[X] ℚ[X])
  have hd : d ∈ logDiffOp (⊤ : Subalgebra ℚ ℚ[X]) 1 :=
    Algebra.subset_adjoin (Or.inr ⟨derivative', ⟨fun _ _ => trivial,
      ⟨0, trivial, by rw [Derivation.map_one_eq_zero, mul_zero]⟩⟩, rfl⟩)
  have hpow : ∀ n : ℕ, d ^ n ∈ functionSpan (⊤ : Subalgebra ℚ ℚ[X]) s := by
    intro n
    induction n with
    | zero => rw [pow_zero]; exact h1
    | succ n ih => rw [pow_succ']; exact hs d hd _ ih
  have happ : ∀ x, ((d ^ N : diffOp ℚ ℚ[X]) : Module.End ℚ ℚ[X]) x = derivative^[N] x := by
    intro x
    rw [SubmonoidClass.coe_pow, Module.End.pow_apply]
    rfl
  have h0 := apply_X_pow_eq_zero_of_mem_diffOpOrderLT N _ (hspan _ (hpow N)) fun j hj => by
    rw [happ]
    exact iterate_derivative_eq_zero ((natDegree_X_pow_le j).trans_lt hj)
  rw [happ, iterate_derivative_X_pow_eq_smul, Nat.sub_self, pow_zero, Nat.descFactorial_self]
    at h0
  exact (smul_ne_zero (by exact_mod_cast N.factorial_ne_zero) one_ne_zero) h0

end DiffOpLine

section Balanced

variable {D E : Type u} [Ring D] [Ring E] {T : Type u} [AddCommGroup T] [Module E T]
  [Module Dᵐᵒᵖ T] {M : ModuleCat.{u} D}

/-- The class of `P ⊗ m` in `T ⊗_D M`. -/
def balancedTmul (P : T) (m : M) : (ModuleCat.balancedTensor (D := D) (E := E) T).obj M :=
  (Submodule.Quotient.mk (P ⊗ₜ[ℤ] m) : T ⊗[ℤ] M ⧸ ModuleCat.balancedRel (D := D) (E := E) T M)

/-- `Q • (P ⊗ m) = (Q P) ⊗ m`. -/
theorem smul_balancedTmul (Q : E) (P : T) (m : M) :
    Q • balancedTmul (D := D) (E := E) P m = balancedTmul (Q • P) m := rfl

/-- `P d ⊗ m = P ⊗ d m`. -/
theorem balancedTmul_op_smul (d : D) (P : T) (m : M) :
    balancedTmul (E := E) (MulOpposite.op d • P) m = balancedTmul P (d • m) := by
  refine (Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨⟨d, P, m⟩, rfl⟩)

/-- `P ⊗ 0 = 0`. -/
theorem balancedTmul_zero_right (P : T) : balancedTmul (E := E) P (0 : M) = 0 := by
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk 0
  rw [TensorProduct.tmul_zero]

/-- `0 ⊗ m = 0`. -/
theorem balancedTmul_zero_left (m : M) : balancedTmul (D := D) (E := E) (0 : T) m = 0 := by
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk 0
  rw [TensorProduct.zero_tmul]

/-- `(P + P') ⊗ m = P ⊗ m + P' ⊗ m`. -/
theorem balancedTmul_add_left (P P' : T) (m : M) :
    balancedTmul (D := D) (E := E) (P + P') m = balancedTmul P m + balancedTmul P' m := by
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _ + Submodule.Quotient.mk _
  rw [TensorProduct.add_tmul]
  rfl

/-- Every element of `T ⊗_D M` is a sum of classes `P ⊗ m`. -/
theorem balancedTensor_induction {motive : (ModuleCat.balancedTensor (D := D) (E := E) T).obj M →
    Prop} (x : (ModuleCat.balancedTensor (D := D) (E := E) T).obj M) (zero : motive 0)
    (tmul : ∀ P m, motive (balancedTmul P m)) (add : ∀ x y, motive x → motive y → motive (x + y)) :
    motive x := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective
    (ModuleCat.balancedRel (D := D) (E := E) T M) x
  induction y using TensorProduct.induction_on with
  | zero => exact zero
  | tmul P m => exact tmul P m
  | add y z hy hz => exact add _ _ hy hz

end Balanced

section Transport

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]

/-- A `D_C`-linear surjection maps `D̄`-lattices onto `D̄`-lattices. -/
theorem hasRegularSingularities_of_surjective {S : Subalgebra k R} {t : R} {M N : Type u}
    [AddCommGroup M] [Module (diffOp k R) M] [AddCommGroup N] [Module (diffOp k R) N]
    (f : M →ₗ[diffOp k R] N) (hf : Function.Surjective f) (h : HasRegularSingularities M S t) :
    HasRegularSingularities N S t := by
  classical
  have fwd : ∀ (s : Finset M) x, x ∈ functionSpan S s → f x ∈ functionSpan S (s.image f) := by
    intro s x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      exact Submodule.subset_span (by
        simpa only [Finset.coe_image, Set.mem_image, SetLike.mem_coe] using ⟨y, hy, rfl⟩)
    | zero => rw [map_zero]; exact zero_mem _
    | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
    | smul a y _ hy =>
      change f ((a : diffOp k R) • y) ∈ _
      rw [map_smul]
      exact Submodule.smul_mem _ a hy
  have bwd : ∀ (s : Finset M) y, y ∈ functionSpan S (s.image f) →
      ∃ x ∈ functionSpan S s, f x = y := by
    intro s y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      exact ⟨x, Submodule.subset_span hx, rfl⟩
    | zero => exact ⟨0, zero_mem _, map_zero f⟩
    | add y z _ _ hy hz =>
      obtain ⟨a, ha, rfl⟩ := hy
      obtain ⟨b, hb, rfl⟩ := hz
      exact ⟨a + b, add_mem ha hb, map_add f a b⟩
    | smul c y _ hy =>
      obtain ⟨a, ha, rfl⟩ := hy
      exact ⟨c • a, Submodule.smul_mem _ c ha, map_smul f (c : diffOp k R) a⟩
  intro n
  obtain ⟨m, rfl⟩ := hf n
  obtain ⟨s, hm, hs⟩ := h m
  refine ⟨s.image f, fwd s m hm, fun Q hQ y hy => ?_⟩
  obtain ⟨x, hx, rfl⟩ := bwd s y hy
  rw [← map_smul]
  exact fwd s _ (hs Q hQ x hx)

end Transport

section Pullback

variable {k B R : Type u} [CommRing k] [CommRing B] [Algebra k B] [CommRing R] [Algebra k R]

/-- `φ` itself, an operator of order `0` along `φ`. -/
def algHomDiffOp (φ : B →ₐ[k] R) : diffOpAlong φ :=
  ⟨φ.toLinearMap, Submodule.mem_iSup_of_mem 1 <| (mem_diffOpOrderLT_succ _ _ _).2 fun b => by
    rw [diffOpOrderLT_zero, Submodule.mem_bot]; ext x
    simp only [diffOpCommutator, LinearMap.sub_apply, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply, map_mul, sub_self,
      LinearMap.zero_apply]⟩

/-- The class `φ ⊗ 1` of `φ^* O_X`. -/
abbrev pullbackOne (φ : B →ₐ[k] R) :
    (ModuleCat.balancedTensor (D := diffOp k B) (E := diffOp k R) (diffOpAlong φ)).obj
      (ModuleCat.of (diffOp k B) B) :=
  balancedTmul (algHomDiffOp φ) (1 : B)

/-- `φ ⊗ b = φ(b) (φ ⊗ 1)`. -/
theorem balancedTmul_algHomDiffOp (φ : B →ₐ[k] R) (b : B) :
    balancedTmul (E := diffOp k R) (algHomDiffOp φ) (b : ModuleCat.of (diffOp k B) B) =
      mulDiffOp k R (φ b) • pullbackOne φ := by
  have e := balancedTmul_op_smul (E := diffOp k R) (M := ModuleCat.of (diffOp k B) B)
    (mulDiffOp k B b) (algHomDiffOp φ) 1
  rw [show (mulDiffOp k B b • (1 : ModuleCat.of (diffOp k B) B)) = b from mul_one b] at e
  rw [← e, smul_balancedTmul]
  congr 1
  apply Subtype.ext; apply LinearMap.ext; intro x
  change φ (b * x) = φ b * φ x
  exact map_mul φ b x

/-- If every `P` along `φ` satisfies `P ⊗ 1 = P(1) (φ ⊗ 1)`, then `r ↦ r (φ ⊗ 1)` is a
`D_C`-linear surjection `O_C → φ^* O_X`. -/
def pullbackStructureMap (φ : B →ₐ[k] R)
    (hK : ∀ P : diffOpAlong φ, balancedTmul (E := diffOp k R) P
      (1 : ModuleCat.of (diffOp k B) B) = mulDiffOp k R ((P : B →ₗ[k] R) 1) • pullbackOne φ) :
    R →ₗ[diffOp k R] (ModuleCat.balancedTensor (D := diffOp k B) (E := diffOp k R)
      (diffOpAlong φ)).obj (ModuleCat.of (diffOp k B) B) where
  toFun r := mulDiffOp k R r • pullbackOne φ
  map_add' r r' := by rw [map_add, add_smul]
  map_smul' Q r := by
    rw [RingHom.id_apply, ← mul_smul]
    change _ = balancedTmul ((Q * mulDiffOp k R r) • algHomDiffOp φ)
      (1 : ModuleCat.of (diffOp k B) B)
    rw [hK]
    congr 2
    change (Q : Module.End k R) r = (Q : Module.End k R) (r * φ 1)
    rw [map_one, mul_one]

/-- `r ↦ r (φ ⊗ 1)` is onto (`P ⊗ b = (P b) ⊗ 1`). -/
theorem pullbackStructureMap_surjective (φ : B →ₐ[k] R)
    (hK : ∀ P : diffOpAlong φ, balancedTmul (E := diffOp k R) P
      (1 : ModuleCat.of (diffOp k B) B) = mulDiffOp k R ((P : B →ₗ[k] R) 1) • pullbackOne φ) :
    Function.Surjective (pullbackStructureMap φ hK) := by
  intro x
  induction x using balancedTensor_induction with
  | zero => exact ⟨0, map_zero _⟩
  | tmul P b =>
    refine ⟨(P : B →ₗ[k] R) b, ?_⟩
    have e := balancedTmul_op_smul (E := diffOp k R) (M := ModuleCat.of (diffOp k B) B)
      (mulDiffOp k B b) P 1
    rw [show (mulDiffOp k B b • (1 : ModuleCat.of (diffOp k B) B)) = b from mul_one b, hK] at e
    rw [← e]
    change mulDiffOp k R ((P : B →ₗ[k] R) b) • pullbackOne φ =
      mulDiffOp k R ((P : B →ₗ[k] R) (b * 1)) • pullbackOne φ
    rw [mul_one]
  | add x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, map_add _ a b⟩

/-- `O_C` has RS at a chart, so does `φ^* O_X` when `P ⊗ 1 = P(1) (φ ⊗ 1)` for all `P`. -/
theorem hasRegularSingularities_pullback (φ : B →ₐ[k] R)
    (hK : ∀ P : diffOpAlong φ, balancedTmul (E := diffOp k R) P
      (1 : ModuleCat.of (diffOp k B) B) = mulDiffOp k R ((P : B →ₗ[k] R) 1) • pullbackOne φ)
    (S : Subalgebra k R) (t : R) (ht : IsUnit t) (hS : ∀ r : R, ∃ n : ℕ, t ^ n * r ∈ S) :
    HasRegularSingularities ((ModuleCat.balancedTensor (D := diffOp k B) (E := diffOp k R)
      (diffOpAlong φ)).obj (ModuleCat.of (diffOp k B) B)) S t :=
  hasRegularSingularities_of_surjective _ (pullbackStructureMap_surjective φ hK)
    (hasRegularSingularities_self S t ht hS)

end Pullback

section LocalisedPullback

variable {k B A : Type u} [CommRing k] [CommRing B] [Algebra k B] [CommRing A] [Algebra k A]

/-- `T ⊗_D -` maps onto maps to onto maps. -/
theorem balancedTensor_map_surjective_RSLoc {D E : Type u} [Ring D] [Ring E] {T : Type u}
    [AddCommGroup T] [Module E T] [Module Dᵐᵒᵖ T] [SMulCommClass E Dᵐᵒᵖ T]
    {M N : ModuleCat.{u} D} (f : M ⟶ N) (hf : Function.Surjective f) :
    Function.Surjective ((ModuleCat.balancedTensor (D := D) (E := E) T).map f) := by
  intro x
  induction x using balancedTensor_induction with
  | zero => exact ⟨0, map_zero _⟩
  | tmul P m =>
    obtain ⟨m', rfl⟩ := hf m
    exact ⟨balancedTmul P m', rfl⟩
  | add x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, map_add _ a b⟩

/-- If `c P = ψ ∘ D` with `c` a unit and `D ∈ D_B`, then `P ⊗ 1 = P(1) (ψ ⊗ 1)`. -/
theorem balancedTmul_one_of_factor_RSLoc (ψ : B →ₐ[k] A) (P : diffOpAlong ψ) (c : A)
    (hc : IsUnit c) (D : diffOp k B)
    (hD : ∀ x, ψ ((D : Module.End k B) x) = c * (P : B →ₗ[k] A) x) :
    balancedTmul (E := diffOp k A) P (1 : ModuleCat.of (diffOp k B) B) =
      mulDiffOp k A ((P : B →ₗ[k] A) 1) • pullbackOne ψ := by
  obtain ⟨u, rfl⟩ := hc
  have e1 : (MulOpposite.op D • algHomDiffOp ψ : diffOpAlong ψ) = mulDiffOp k A (u : A) • P :=
    Subtype.ext (LinearMap.ext fun x => hD x)
  have e2 := balancedTmul_op_smul (E := diffOp k A) (M := ModuleCat.of (diffOp k B) B) D
    (algHomDiffOp ψ) 1
  have hD1 : ψ (D • (1 : ModuleCat.of (diffOp k B) B)) = u * (P : B →ₗ[k] A) 1 := hD 1
  rw [e1, ← smul_balancedTmul, balancedTmul_algHomDiffOp, hD1] at e2
  calc balancedTmul (E := diffOp k A) P (1 : ModuleCat.of (diffOp k B) B)
      = mulDiffOp k A ((↑u⁻¹ : A) * u) • balancedTmul (E := diffOp k A) P
          (1 : ModuleCat.of (diffOp k B) B) := by rw [Units.inv_mul, map_one, one_smul]
    _ = mulDiffOp k A (↑u⁻¹ : A) • mulDiffOp k A (u : A) • balancedTmul (E := diffOp k A) P
          (1 : ModuleCat.of (diffOp k B) B) := by rw [map_mul, mul_smul]
    _ = mulDiffOp k A (↑u⁻¹ : A) • mulDiffOp k A (u * (P : B →ₗ[k] A) 1) • pullbackOne ψ := by
          rw [e2]
    _ = _ := by rw [← mul_smul, ← map_mul, ← mul_assoc, Units.inv_mul, one_mul]

/-- If `ψ` is injective and `ψ ∘ D = c P` with `P` of order `< n` along `ψ`, then `D` has
order `< n`. -/
theorem mem_diffOpOrderLT_of_comp_RSLoc (ψ : B →ₐ[k] A) (hψ : Function.Injective ψ) (c : A) :
    ∀ n (P : B →ₗ[k] A), P ∈ diffOpOrderLT ψ n → ∀ D : B →ₗ[k] B,
      (∀ x, ψ (D x) = c * P x) → D ∈ diffOpOrderLT (AlgHom.id k B) n := by
  intro n
  induction n with
  | zero =>
    intro P hP D hD
    rw [diffOpOrderLT_zero, Submodule.mem_bot] at hP ⊢
    ext x
    apply hψ
    rw [hD, hP, LinearMap.zero_apply, mul_zero, LinearMap.zero_apply, map_zero]
  | succ n ih =>
    intro P hP D hD
    refine (mem_diffOpOrderLT_succ _ _ _).2 fun b =>
      ih _ ((mem_diffOpOrderLT_succ _ _ _).1 hP b) _ fun x => ?_
    simp only [diffOpCommutator, LinearMap.sub_apply, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.mulLeft_apply, AlgHom.coe_id, id_eq, map_sub, map_mul, hD]
    ring

/-- Along a localisation `ψ : B → B[1/g]` of a finitely generated `k`-algebra, an operator
of order `< n` has bounded denominators: `g^N P(B) ⊆ ψ(B)`. -/
theorem exists_pow_mul_mem_range_RSLoc (ψ : B →ₐ[k] A) (g : B)
    (hloc : @IsLocalization.Away B _ g A _ ψ.toRingHom.toAlgebra) [Algebra.FiniteType k B] :
    ∀ n (P : B →ₗ[k] A), P ∈ diffOpOrderLT ψ n → ∃ N : ℕ, ∀ x, ∃ y, ψ g ^ N * P x = ψ y := by
  let _ := ψ.toRingHom.toAlgebra
  intro n
  induction n with
  | zero =>
    intro P hP
    rw [diffOpOrderLT_zero, Submodule.mem_bot] at hP
    exact ⟨0, fun x => ⟨0, by rw [hP, LinearMap.zero_apply, mul_zero, map_zero]⟩⟩
  | succ n ih =>
    intro P hP
    obtain ⟨s, hs⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra k B).FG)
    choose N hN using fun b => ih _ ((mem_diffOpOrderLT_succ _ _ _).1 hP b)
    obtain ⟨⟨y0, ⟨_, ⟨N0, rfl⟩⟩⟩, h0⟩ := IsLocalization.surj (Submonoid.powers g) (P 1)
    change P 1 * ψ (g ^ N0) = ψ y0 at h0
    set M := N0 + s.sup N with hM
    have hadd : ∀ x x', (∃ y, ψ g ^ M * P x = ψ y) → (∃ y, ψ g ^ M * P x' = ψ y) →
        ∃ y, ψ g ^ M * P (x + x') = ψ y := by
      rintro x x' ⟨y, hy⟩ ⟨y', hy'⟩
      exact ⟨y + y', by rw [map_add, mul_add, hy, hy', map_add]⟩
    have hsmul : ∀ (c : k) x, (∃ y, ψ g ^ M * P x = ψ y) → ∃ y, ψ g ^ M * P (c • x) = ψ y := by
      rintro c x ⟨y, hy⟩
      exact ⟨c • y, by rw [map_smul, mul_smul_comm, hy, map_smul]⟩
    have hgen : ∀ b ∈ s, ∀ x, (∃ y, ψ g ^ M * P x = ψ y) →
        ∃ y, ψ g ^ M * P (b * x) = ψ y := by
      rintro b hb x ⟨y, hy⟩
      obtain ⟨z, hz⟩ := hN b x
      have hle : N b ≤ M := (Finset.le_sup hb).trans (Nat.le_add_left _ _)
      refine ⟨b * y + g ^ (M - N b) * z, ?_⟩
      have e : P (b * x) = ψ b * P x + diffOpCommutator ψ P b x := by
        simp only [diffOpCommutator, LinearMap.sub_apply, LinearMap.coe_comp,
          Function.comp_apply, LinearMap.mulLeft_apply]
        ring
      rw [e, map_add, map_mul, map_mul, map_pow, ← hy, ← hz, mul_add]
      rw [show ψ g ^ M = ψ g ^ (M - N b) * ψ g ^ N b by
        rw [← pow_add, Nat.sub_add_cancel hle]]
      ring
    have hall : ∀ a : B, ∀ x, (∃ y, ψ g ^ M * P x = ψ y) → ∃ y, ψ g ^ M * P (a * x) = ψ y := by
      intro a
      have ha : a ∈ Algebra.adjoin k (s : Set B) := by rw [hs]; exact Algebra.mem_top
      induction ha using Algebra.adjoin_induction with
      | mem b hb => exact hgen b hb
      | algebraMap c =>
        intro x hx
        rw [← Algebra.smul_def]
        exact hsmul c x hx
      | add a a' _ _ iha iha' =>
        intro x hx
        rw [add_mul]
        exact hadd _ _ (iha x hx) (iha' x hx)
      | mul a a' _ _ iha iha' =>
        intro x hx
        rw [mul_assoc]
        exact iha _ (iha' x hx)
    have h1 : ∃ y, ψ g ^ M * P 1 = ψ y := by
      refine ⟨g ^ (s.sup N) * y0, ?_⟩
      rw [map_mul, map_pow, ← h0, map_pow, hM, pow_add]
      ring
    refine ⟨M, fun x => ?_⟩
    simpa only [mul_one] using hall x 1 h1

/-- Along an injective localisation `ψ : B → B[1/g]` of a finitely generated `k`-algebra,
`P ⊗ 1 = P(1) (ψ ⊗ 1)` in `ψ^* O_B`. -/
theorem balancedTmul_one_localization_RSLoc (ψ : B →ₐ[k] A) (g : B)
    (hloc : @IsLocalization.Away B _ g A _ ψ.toRingHom.toAlgebra) [Algebra.FiniteType k B]
    (hψ : Function.Injective ψ) (P : diffOpAlong ψ) :
    balancedTmul (E := diffOp k A) P (1 : ModuleCat.of (diffOp k B) B) =
      mulDiffOp k A ((P : B →ₗ[k] A) 1) • pullbackOne ψ := by
  obtain ⟨L, hL⟩ := P
  refine Submodule.iSup_induction' (fun n => diffOpOrderLT ψ n)
    (motive := fun L hL => balancedTmul (E := diffOp k A) (⟨L, hL⟩ : diffOpAlong ψ)
      (1 : ModuleCat.of (diffOp k B) B) = mulDiffOp k A (L 1) • pullbackOne ψ)
    (fun n L hL => ?_) ?_ (fun x y hx hy ihx ihy => ?_) hL
  · obtain ⟨N, hN⟩ := exists_pow_mul_mem_range_RSLoc ψ g hloc n L hL
    choose D hD using hN
    let D' : B →ₗ[k] B :=
      { toFun := D
        map_add' := fun x y => hψ (by rw [map_add ψ, ← hD, ← hD, ← hD, map_add L, mul_add])
        map_smul' := fun c x => hψ (by
          rw [RingHom.id_apply, map_smul ψ, ← hD, ← hD, map_smul L, mul_smul_comm]) }
    have hD' : ∀ x, ψ (D' x) = ψ g ^ N * L x := fun x => (hD x).symm
    have hmem : D' ∈ diffOp k B :=
      Submodule.mem_iSup_of_mem n (mem_diffOpOrderLT_of_comp_RSLoc ψ hψ _ n L hL D' hD')
    let _ := ψ.toRingHom.toAlgebra
    exact balancedTmul_one_of_factor_RSLoc ψ _ (ψ g ^ N)
      ((IsLocalization.Away.algebraMap_isUnit (S := A) g).pow N) ⟨D', hmem⟩ hD'
  · rw [show (⟨0, zero_mem _⟩ : diffOpAlong ψ) = 0 from rfl, balancedTmul_zero_left]
    change 0 = mulDiffOp k A 0 • _
    rw [map_zero, zero_smul]
  · rw [show (⟨x + y, add_mem hx hy⟩ : diffOpAlong ψ) = ⟨x, hx⟩ + ⟨y, hy⟩ from rfl,
      balancedTmul_add_left, ihx, ihy, ← add_smul, ← map_add]
    rfl

/-- Along a localisation `ψ : B → B[1/g]` of a finitely generated domain,
`P ⊗ 1 = P(1) (ψ ⊗ 1)` in `ψ^* O_B` (for `g = 0` the target is the zero ring). -/
theorem balancedTmul_one_away_RSLoc [IsDomain B] [Algebra.FiniteType k B] (ψ : B →ₐ[k] A)
    (g : B) (hloc : @IsLocalization.Away B _ g A _ ψ.toRingHom.toAlgebra) (P : diffOpAlong ψ) :
    balancedTmul (E := diffOp k A) P (1 : ModuleCat.of (diffOp k B) B) =
      mulDiffOp k A ((P : B →ₗ[k] A) 1) • pullbackOne ψ := by
  by_cases hg : g = 0
  · let _ := ψ.toRingHom.toAlgebra
    subst hg
    have : Subsingleton A :=
      (IsLocalization.uniqueOfZeroMem (M := Submonoid.powers (0 : B)) (S := A)
        ⟨1, pow_one 0⟩).instSubsingleton
    have : Subsingleton (diffOp k A) :=
      ⟨fun a b => Subtype.ext (LinearMap.ext fun _ => Subsingleton.elim _ _)⟩
    rw [← one_smul (diffOp k A) (balancedTmul (E := diffOp k A) P _),
      ← one_smul (diffOp k A) (mulDiffOp k A _ • pullbackOne ψ),
      Subsingleton.elim (1 : diffOp k A) 0, zero_smul, zero_smul]
  · let _ := ψ.toRingHom.toAlgebra
    exact balancedTmul_one_localization_RSLoc ψ g hloc
      (IsLocalization.injective (M := Submonoid.powers g) A
        (powers_le_nonZeroDivisors_of_noZeroDivisors hg)) P

/-- A quotient of `O_B` pulls back to a quotient of `O_A` when `P ⊗ 1 = P(1) (ψ ⊗ 1)`. -/
theorem exists_surjective_pullback_RSLoc (ψ : B →ₐ[k] A)
    (hK : ∀ P : diffOpAlong ψ, balancedTmul (E := diffOp k A) P
      (1 : ModuleCat.of (diffOp k B) B) = mulDiffOp k A ((P : B →ₗ[k] A) 1) • pullbackOne ψ)
    {G : ModuleCat.{u} (diffOp k B)} (f : B →ₗ[diffOp k B] G) (hf : Function.Surjective f) :
    ∃ f' : A →ₗ[diffOp k A] (ModuleCat.balancedTensor (D := diffOp k B) (E := diffOp k A)
      (diffOpAlong ψ)).obj G, Function.Surjective f' :=
  ⟨((ModuleCat.balancedTensor (D := diffOp k B) (E := diffOp k A) (diffOpAlong ψ)).map
      (ModuleCat.ofHom (X := ModuleCat.of (diffOp k B) B) f)).hom ∘ₗ pullbackStructureMap ψ hK,
    (balancedTensor_map_surjective_RSLoc _ hf).comp (pullbackStructureMap_surjective ψ hK)⟩

/-- `O_B` is generated by `1` over `D_B`. -/
theorem finite_structureSheaf_RSLoc : Module.Finite (diffOp k B) B :=
  ⟨⟨{1}, Submodule.eq_top_iff'.2 fun r => by
    rw [Finset.coe_singleton, Submodule.mem_span_singleton]
    exact ⟨mulDiffOp k B r, mul_one r⟩⟩⟩

/-- A quotient of `O_B` is `O`-coherent. -/
theorem isOCoherentAway_one_of_surjective_RSLoc {M : Type u} [AddCommGroup M]
    [Module (diffOp k B) M] (f : B →ₗ[diffOp k B] M) (hf : Function.Surjective f) :
    IsOCoherentAway (k := k) M (1 : B) :=
  ⟨{f 1}, fun m => ⟨0, by
    obtain ⟨r, rfl⟩ := hf m
    rw [pow_zero, one_smul, Finset.coe_singleton, Submodule.mem_span_singleton]
    refine ⟨⟨mulDiffOp k B r, r, rfl⟩, ?_⟩
    change mulDiffOp k B r • f 1 = f r
    rw [← map_smul]
    exact congrArg f (mul_one r)⟩⟩

/-- On a smooth affine curve `C = Spec B`, a quotient of `O_C` is RS holonomic. -/
theorem isRegularHolonomicOn_of_surjective_RSLoc [hB : IsDedekindDomain B]
    [hk : Algebra.FiniteType k B] {G : ModuleCat.{u} (diffOp k B)} (f : B →ₗ[diffOp k B] G)
    (hf : Function.Surjective f) : IsRegularHolonomicOn G := by
  have := finite_structureSheaf_RSLoc (k := k) (B := B)
  refine ⟨hB, hk, Module.Finite.of_surjective f hf, 1, one_mem _, fun R' _ _ ψ hψ => ?_⟩
  have hR' := isDedekindDomain_away ψ (one_mem _) hψ
  have hk' := finiteType_away ψ hψ
  obtain ⟨f', hf'⟩ :=
    exists_surjective_pullback_RSLoc ψ (balancedTmul_one_away_RSLoc ψ 1 hψ) f hf
  refine ⟨hR', hk', isOCoherentAway_one_of_surjective_RSLoc f' hf',
    fun R'' _ _ ψ' g' hψ' S t _ ht hS => ?_⟩
  obtain ⟨f'', hf''⟩ :=
    exists_surjective_pullback_RSLoc ψ' (balancedTmul_one_away_RSLoc ψ' g' hψ') f' hf'
  exact hasRegularSingularities_of_surjective f'' hf'' (hasRegularSingularities_self S t ht hS)

end LocalisedPullback

section Point

variable {k : Type u} [CommRing k]

/-- `D_k ≅ k`, `P ↦ P 1`. -/
def diffOpPointEquiv : diffOp k k ≃ₗ[diffOp k k] k where
  toFun P := P • (1 : k)
  invFun a := mulDiffOp k k a
  map_add' P Q := add_smul P Q 1
  map_smul' P Q := mul_smul P Q 1
  left_inv P := by
    apply Subtype.ext; apply LinearMap.ext; intro x
    change (P : Module.End k k) 1 * x = (P : Module.End k k) x
    rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  right_inv a := by
    change (mulDiffOp k k a : Module.End k k) 1 = a
    rw [mulDiffOp_apply, mul_one]

/-- `O` on a point is a free `D_k`-module of rank one. -/
instance : Projective (ModuleCat.of (diffOp k k) k) :=
  ModuleCat.projective_of_free
    ((Module.Basis.singleton PUnit.{u + 1} (diffOp k k)).map diffOpPointEquiv)

/-- `O` on a point is regular: `L_0 φ^* k = D_{C→pt} ⊗_{D_k} k ≅ O_C` has RS at every chart
(`P = P(1) φ` for an operator along `φ : k → R`), and `L_j φ^* k = 0` for `j > 0` (`k` is
projective over `D_k`).
Catalogue: rt-def-regular-holonomic-d-module. -/
theorem isRegularDModule_structureSheaf_point :
    IsRegularDModule (ModuleCat.of (diffOp k k) k) := by
  intro R _ _ _ _ φ j
  rcases j with _ | j
  · have hK : ∀ P : diffOpAlong φ, balancedTmul (E := diffOp k R) P
        (1 : ModuleCat.of (diffOp k k) k) =
          mulDiffOp k R ((P : k →ₗ[k] R) 1) • pullbackOne φ := by
      intro P
      rw [smul_balancedTmul]
      congr 1
      apply Subtype.ext; apply LinearMap.ext; intro a
      change (P : k →ₗ[k] R) a = (P : k →ₗ[k] R) 1 * φ a
      have h1 : (P : k →ₗ[k] R) a = a • (P : k →ₗ[k] R) 1 := by
        rw [← map_smul, smul_eq_mul, mul_one]
      rw [h1, Algebra.smul_def, mul_comm, show φ a = φ (algebraMap k k a) from rfl, φ.commutes]
    exact isRegularHolonomicOn_of_surjective_RSLoc
      ((asIso ((ModuleCat.balancedTensor (D := diffOp k k) (E := diffOp k R)
        (diffOpAlong φ)).fromLeftDerivedZero.app _)).toLinearEquiv.symm.toLinearMap ∘ₗ
          pullbackStructureMap φ hK)
      (by
        rw [LinearMap.coe_comp]
        exact (LinearEquiv.surjective _).comp (pullbackStructureMap_surjective φ hK))
  · exact isRegularHolonomicOn_of_isZero (Functor.isZero_leftDerived_obj_projective_succ _ _ _)

end Point

section Line

open Polynomial

variable {R : Type} [CommRing R] [Algebra ℚ R]

/-- `φ ∘ ∂^i` for `φ : ℚ[X] → R`. -/
abbrev derivComp (φ : ℚ[X] →ₐ[ℚ] R) (i : ℕ) : ℚ[X] →ₗ[ℚ] R :=
  φ.toLinearMap ∘ₗ (derivative : ℚ[X] →ₗ[ℚ] ℚ[X]) ^ i

/-- `∂^{i+1} (X b) = X ∂^{i+1} b + (i + 1) ∂^i b`. -/
theorem iterate_derivative_X_mul_succ (i : ℕ) (b : ℚ[X]) :
    derivative^[i + 1] (X * b) = X * derivative^[i + 1] b + (i + 1) • derivative^[i] b := by
  rw [mul_comm, iterate_derivative_mul_X, Nat.add_sub_cancel, mul_comm]

/-- Every differential operator along `φ : ℚ[X] → R` is an `R`-combination of the
`φ ∘ ∂^i` (induction on the order, through the commutator with `X`). -/
theorem mem_span_derivComp (φ : ℚ[X] →ₐ[ℚ] R) :
    ∀ n, ∀ P ∈ diffOpOrderLT φ n, P ∈ Submodule.span R (Set.range (derivComp φ)) := by
  intro n
  induction n with
  | zero =>
    intro P hP
    rw [diffOpOrderLT_zero, Submodule.mem_bot] at hP
    rw [hP]; exact zero_mem _
  | succ n ih =>
    intro P hP
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1
      (ih _ ((mem_diffOpOrderLT_succ _ _ _).1 hP X))
    set P₂ : ℚ[X] →ₗ[ℚ] R :=
      c.sum fun i a => (((i + 1 : ℕ) : ℚ)⁻¹ • a) • derivComp φ (i + 1) with hP₂def
    have h₂ : P₂ ∈ Submodule.span R (Set.range (derivComp φ)) :=
      Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i + 1, rfl⟩)
    have hQ : ∀ y, P (X * y) - φ X * P y =
        ∑ i ∈ c.support, c i * φ (derivative^[i] y) := by
      intro y
      have e := congrArg (fun L : ℚ[X] →ₗ[ℚ] R => L y) hc
      simp only [Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply,
        smul_eq_mul, LinearMap.coe_comp, Function.comp_apply, Module.End.pow_apply,
        AlgHom.toLinearMap_apply, diffOpCommutator, LinearMap.sub_apply,
        LinearMap.mulLeft_apply] at e
      exact e.symm
    have hP₂ : ∀ y, P₂ y =
        ∑ i ∈ c.support, (((i + 1 : ℕ) : ℚ)⁻¹ • c i) * φ (derivative^[i + 1] y) := by
      intro y
      simp only [hP₂def, Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply,
        smul_eq_mul, LinearMap.coe_comp, Function.comp_apply, Module.End.pow_apply,
        AlgHom.toLinearMap_apply]
    have hcomm : ∀ b, (P - P₂) (X * b) = φ X * (P - P₂) b := by
      intro b
      have term : ∀ (i : ℕ) (a : R), (((i + 1 : ℕ) : ℚ)⁻¹ • a) * φ (derivative^[i + 1] (X * b)) -
          φ X * ((((i + 1 : ℕ) : ℚ)⁻¹ • a) * φ (derivative^[i + 1] b)) =
            a * φ (derivative^[i] b) := by
        intro i a
        rw [iterate_derivative_X_mul_succ, map_add, map_mul, map_nsmul, nsmul_eq_mul,
          Algebra.smul_def]
        have h : algebraMap ℚ R (((i + 1 : ℕ) : ℚ)⁻¹) * ((i + 1 : ℕ) : R) = 1 := by
          rw [← map_natCast (algebraMap ℚ R), ← map_mul, inv_mul_cancel₀ (by positivity),
            map_one]
        push_cast at h ⊢
        linear_combination (a * φ (derivative^[i] b)) * h
      have e : P₂ (X * b) - φ X * P₂ b = P (X * b) - φ X * P b := by
        rw [hQ, hP₂, hP₂, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => term i (c i)
      rw [LinearMap.sub_apply, LinearMap.sub_apply]
      linear_combination -e
    have hlin : ∀ b, (P - P₂) b = (P - P₂) 1 * φ b := by
      intro b
      induction b using Polynomial.induction_on with
      | C a =>
        rw [← mul_one (C a), ← smul_eq_C_mul, map_smul, map_smul, _root_.map_one φ,
          Algebra.smul_def, Algebra.smul_def, mul_one, mul_comm]
      | add p q hp hq => rw [map_add, map_add, hp, hq, mul_add]
      | monomial n a ih =>
        rw [show C a * X ^ (n + 1) = X * (C a * X ^ n) by ring, hcomm, ih, map_mul φ X]
        ring
    have hP' : P - P₂ ∈ Submodule.span R (Set.range (derivComp φ)) := by
      have : P - P₂ = ((P - P₂) 1) • derivComp φ 0 := by
        refine LinearMap.ext fun b => ?_
        rw [LinearMap.smul_apply, hlin b, smul_eq_mul]
        rfl
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
    simpa only [sub_add_cancel] using add_mem hP' h₂

/-- `∂^i` as an element of `D_{𝔸¹}`. -/
abbrev derivPow (i : ℕ) : diffOp ℚ ℚ[X] :=
  derivationDiffOp (derivative' : Derivation ℚ ℚ[X] ℚ[X]) ^ i

/-- `φ ∘ ∂^i` is the operator `φ` composed on the right with `∂^i ∈ D_{𝔸¹}`. -/
theorem coe_op_derivPow_smul (φ : ℚ[X] →ₐ[ℚ] R) (i : ℕ) :
    ((MulOpposite.op (derivPow i) • algHomDiffOp φ : diffOpAlong φ) : ℚ[X] →ₗ[ℚ] R) =
      derivComp φ i := by
  refine LinearMap.ext fun b => ?_
  change φ (((derivPow i : diffOp ℚ ℚ[X]) : Module.End ℚ ℚ[X]) b) =
    φ (((derivative : ℚ[X] →ₗ[ℚ] ℚ[X]) ^ i) b)
  rw [SubmonoidClass.coe_pow]
  rfl

/-- Along `φ : ℚ[X] → R`, `P ⊗ 1 = P(1) (φ ⊗ 1)` in `φ^* O_{𝔸¹}`. -/
theorem balancedTmul_one_line (φ : ℚ[X] →ₐ[ℚ] R) (P : diffOpAlong φ) :
    balancedTmul (E := diffOp ℚ R) P (1 : ModuleCat.of (diffOp ℚ ℚ[X]) ℚ[X]) =
      mulDiffOp ℚ R ((P : ℚ[X] →ₗ[ℚ] R) 1) • pullbackOne φ := by
  have hW : Submodule.span R (Set.range (derivComp φ)) ≤ diffOpAlong φ := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    rw [← coe_op_derivPow_smul φ i]
    exact Subtype.prop _
  obtain ⟨L, hL⟩ := P
  have hLW : L ∈ Submodule.span R (Set.range (derivComp φ)) :=
    (iSup_le fun n P hP => mem_span_derivComp φ n P hP :
      ⨆ n, diffOpOrderLT φ n ≤ Submodule.span R (Set.range (derivComp φ))) hL
  induction hLW using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rw [show (⟨derivComp φ i, hL⟩ : diffOpAlong φ) = MulOpposite.op (derivPow i) • algHomDiffOp φ
      from Subtype.ext (coe_op_derivPow_smul φ i).symm, balancedTmul_op_smul,
      balancedTmul_algHomDiffOp]
    rfl
  | zero =>
    rw [show (⟨0, hL⟩ : diffOpAlong φ) = 0 from rfl, balancedTmul_zero_left]
    change 0 = mulDiffOp ℚ R 0 • _
    rw [map_zero, zero_smul]
  | add x y hx hy ihx ihy =>
    rw [show (⟨x + y, hL⟩ : diffOpAlong φ) = ⟨x, hW hx⟩ + ⟨y, hW hy⟩ from rfl,
      balancedTmul_add_left, ihx, ihy, ← add_smul, ← map_add]
    rfl
  | smul r x hx ih =>
    rw [show (⟨r • x, hL⟩ : diffOpAlong φ) = mulDiffOp ℚ R r • ⟨x, hW hx⟩ from
      Subtype.ext (LinearMap.ext fun _ => rfl), ← smul_balancedTmul, ih (hW hx), ← mul_smul,
      ← map_mul]
    rfl

/-- Example for (b) on `𝔸¹`: the trivial connection `O_{𝔸¹} = ℚ[X]` is RS at every
point at infinity (`D_{C→𝔸¹} ⊗_{D_{𝔸¹}} ℚ[X] ≅ O_C` along every `φ : ℚ[X] → O_C`, through
`P ⊗ 1 = P(1) (φ ⊗ 1)`, then `hasRegularSingularities_self`).
Catalogue: rt-def-regular-singularities. -/
theorem isRegularSingularAtInfinity_structureSheaf_line :
    IsRegularSingularAtInfinity (ModuleCat.of (diffOp ℚ ℚ[X]) ℚ[X]) := by
  refine ⟨inferInstance, inferInstance, ⟨{1}, fun m => ⟨0, ?_⟩⟩, fun R _ _ φ _ _ S t _ ht hS =>
    hasRegularSingularities_pullback φ (balancedTmul_one_line φ) S t ht hS⟩
  rw [pow_zero, one_smul, Finset.coe_singleton, Submodule.mem_span_singleton]
  exact ⟨⟨mulDiffOp ℚ ℚ[X] m, m, rfl⟩, mul_one m⟩

end Line

section Laurent

open Polynomial LaurentPolynomial

/-- `toLaurent = aeval T`. -/
theorem toLaurentAlg_eq_aeval :
    (toLaurentAlg : ℚ[X] →ₐ[ℚ] LaurentPolynomial ℚ) = aeval (T 1) :=
  Polynomial.algHom_ext (by rw [toLaurentAlg_apply, Polynomial.toLaurent_X, aeval_X])

/-- A vector field of `𝔾_m` with `θ T = T + T² s`, `s ∈ ℚ[T]`, on `T^j`. -/
theorem derivation_T_zpow (θ : Derivation ℚ (LaurentPolynomial ℚ) (LaurentPolynomial ℚ))
    (u : LaurentPolynomial ℚ) (hu : θ (T 1) = T 1 * u) (j : ℤ) :
    θ (T j) = T j * ((j : LaurentPolynomial ℚ) * u) := by
  have hnat : ∀ n : ℕ, θ (T n) = T n * ((n : LaurentPolynomial ℚ) * u) := by
    intro n
    induction n with
    | zero => rw [Nat.cast_zero, T_zero, Derivation.map_one_eq_zero, Nat.cast_zero, zero_mul,
        mul_zero]
    | succ n ih =>
      rw [Nat.cast_succ, T_add, Derivation.leibniz, ih, hu, smul_eq_mul, smul_eq_mul]
      push_cast
      ring
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg j
  · exact hnat n
  · have h1 : (T (-(n : ℤ)) : LaurentPolynomial ℚ) * T n = 1 := by rw [← T_add, neg_add_cancel,
      T_zero]
    rw [θ.leibniz_of_mul_eq_one h1, hnat, smul_eq_mul]
    push_cast
    linear_combination (-(T (-(n : ℤ))) * (n : LaurentPolynomial ℚ) * u) * h1

/-- `α(O_C) ⊆ ℤ` on `C = 𝔾_m ⊆ C⁺ = 𝔸¹`, `t = T` the local parameter at `0` (the half of
`α(O_C) = ℤ`). Every `D̄`-lattice is `ℚ[T] · T^j h`,
`h(0) ≠ 0` (`ℚ[T]` is a PID), and `θ̄` acts on it by `j`.
Catalogue: rt-def-exponents-regular-singular-connection. -/
theorem exponents_laurent_subset_int :
    exponents (LaurentPolynomial ℚ) ((toLaurentAlg : ℚ[X] →ₐ[ℚ] LaurentPolynomial ℚ).range)
      (T 1) ⊆ Set.range (Int.cast : ℤ → ℚ) := by
  classical
  set S := (toLaurentAlg : ℚ[X] →ₐ[ℚ] LaurentPolynomial ℚ).range with hSdef
  have memS : ∀ p : ℚ[X], toLaurent p ∈ S := fun p => ⟨p, toLaurentAlg_apply p⟩
  have ofS : ∀ a ∈ S, ∃ p : ℚ[X], a = toLaurent p := by
    rintro _ ⟨p, rfl⟩; exact ⟨p, toLaurentAlg_apply p⟩
  rintro c ⟨-, -, θ, hθS, ⟨s0, hs0, hθt⟩, s, hlat, x, hx, hne, y, hy, hxy⟩
  set E := functionSpan S s with hEdef
  obtain ⟨Q0, rfl⟩ := ofS s0 hs0
  have hθT1 : θ (T 1) = T 1 * (1 + T 1 * toLaurent Q0) := by rw [hθt]; ring
  have hθp : ∀ p : ℚ[X], θ (toLaurent p) = T 1 * toLaurent (derivative p * (1 + X * Q0)) := by
    intro p
    rw [← toLaurentAlg_apply, toLaurentAlg_eq_aeval, Derivation.map_aeval, hθT1, smul_eq_mul,
      ← toLaurentAlg_eq_aeval, toLaurentAlg_apply, map_mul, map_add, map_one, map_mul,
      Polynomial.toLaurent_X]
    ring
  have smulE : ∀ p : ℚ[X], ∀ z ∈ E, toLaurent p * z ∈ E := fun p z hz =>
    Submodule.smul_mem _ ⟨mulDiffOp ℚ _ (toLaurent p), Subalgebra.mem_map.2 ⟨_, memS p, rfl⟩⟩ hz
  have den : ∀ r : LaurentPolynomial ℚ, ∃ n : ℕ, ∀ n' ≥ n, T n' * r ∈ S := by
    intro r
    obtain ⟨n, f', hf'⟩ := exists_T_pow r
    refine ⟨n, fun n' hn' => ?_⟩
    have e : (T n' : LaurentPolynomial ℚ) = T ((n' - n : ℕ) : ℤ) * T n := by
      rw [← T_add]; congr 1; omega
    rw [e, mul_assoc, mul_comm (T (n : ℤ)), ← hf', ← Polynomial.toLaurent_X_pow, ← map_mul]
    exact memS _
  choose fden hfden using den
  set m := s.sup fden
  have hm : ∀ z ∈ E, T m * z ∈ S := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz => exact hfden z m (Finset.le_sup hz)
    | zero => rw [mul_zero]; exact S.zero_mem
    | add z w _ _ hz hw => rw [mul_add]; exact S.add_mem hz hw
    | smul a z _ hz =>
      obtain ⟨a, ha⟩ := a
      obtain ⟨b, hb, rfl⟩ := Subalgebra.mem_map.1 ha
      change T m * (b * z) ∈ S
      rw [mul_left_comm]; exact S.mul_mem hb hz
  let I : Ideal ℚ[X] :=
    { carrier := {q | T (-(m : ℤ)) * toLaurent q ∈ E}
      add_mem' := fun {p q} hp hq => by
        simp only [Set.mem_ofPred_eq, map_add, mul_add] at hp hq ⊢; exact add_mem hp hq
      zero_mem' := by simp only [Set.mem_ofPred_eq, map_zero, mul_zero]; exact zero_mem _
      smul_mem' := fun p q hq => by
        simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul] at hq ⊢
        rw [mul_left_comm]; exact smulE p _ hq }
  obtain ⟨f, hf⟩ := (IsPrincipalIdealRing.principal I).principal
  set g := T (-(m : ℤ)) * toLaurent f with hgdef
  have hTm : (T (-(m : ℤ)) : LaurentPolynomial ℚ) * T m = 1 := by
    rw [← T_add, neg_add_cancel, T_zero]
  have hgE : g ∈ E := show f ∈ I from hf ▸ Ideal.mem_span_singleton_self f
  have hE : ∀ z ∈ E, ∃ q : ℚ[X], z = toLaurent q * g := by
    intro z hz
    obtain ⟨q, hq⟩ := ofS _ (hm z hz)
    have hqI : q ∈ I := show T (-(m : ℤ)) * toLaurent q ∈ E by
      rw [← hq, ← mul_assoc, hTm, one_mul]; exact hz
    rw [hf, Submodule.mem_span_singleton] at hqI
    obtain ⟨q', rfl⟩ := hqI
    refine ⟨q', ?_⟩
    rw [smul_eq_mul, map_mul] at hq
    linear_combination (T (-(m : ℤ)) : LaurentPolynomial ℚ) * hq - z * hTm
  have hne' : ∀ w ∈ E, x ≠ T 1 * w := hne
  obtain ⟨A, rfl⟩ := hE x hx
  have hf0 : f ≠ 0 := by
    rintro rfl
    exact hne' 0 (zero_mem _) (by rw [hgdef, map_zero]; ring)
  have hA : A.coeff 0 ≠ 0 := by
    intro h0
    obtain ⟨A', rfl⟩ := X_dvd_iff.2 h0
    exact hne' _ (smulE A' g hgE) (by rw [map_mul, Polynomial.toLaurent_X]; ring)
  obtain ⟨H, hfH, hH⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd f hf0 0
  rw [map_zero, sub_zero] at hfH hH
  have hH0 : H.coeff 0 ≠ 0 := fun h => hH (X_dvd_iff.2 h)
  set n := f.rootMultiplicity 0
  set j : ℤ := (n : ℤ) - m
  have hg : g = T j * toLaurent H := by
    rw [hgdef, hfH, map_mul, map_pow, Polynomial.toLaurent_X, T_pow, mul_one, ← mul_assoc,
      ← T_add]
    congr 2; omega
  obtain ⟨Bp, rfl⟩ := hE y hy
  have e : θ (toLaurent A * g) - c • (toLaurent A * g) = T 1 * (toLaurent Bp * g) := hxy
  have hθTj := derivation_T_zpow θ _ hθT1 j
  rw [hg, Derivation.leibniz, Derivation.leibniz, hθTj, hθp, hθp] at e
  simp only [smul_eq_mul] at e
  rw [Algebra.smul_def c, LaurentPolynomial.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply] at e
  set Pol : ℚ[X] := X * (derivative A * (1 + X * Q0)) * H +
    Polynomial.C (j : ℚ) * (1 + X * Q0) * A * H + A * (X * (derivative H * (1 + X * Q0))) -
    Polynomial.C c * A * H - X * Bp * H with hPol
  have hPolT : T j * toLaurent Pol = 0 := by
    simp only [hPol, map_add, map_sub, map_mul, map_one, Polynomial.toLaurent_X,
      Polynomial.toLaurent_C, map_intCast] at e ⊢
    linear_combination e
  have hPol0 : Pol = 0 :=
    Polynomial.toLaurent_injective (by
      rw [map_zero]; exact ((isUnit_T j).mul_right_eq_zero).1 hPolT)
  have hc := congrArg (fun p : ℚ[X] => p.coeff 0) hPol0
  simp only [hPol, coeff_add, coeff_sub, mul_coeff_zero, coeff_X_zero, coeff_C_zero,
    coeff_one_zero, coeff_zero, zero_mul, mul_zero, add_zero, zero_add, mul_one] at hc
  refine ⟨j, ?_⟩
  have : ((j : ℚ) - c) * (A.coeff 0 * H.coeff 0) = 0 := by linear_combination hc
  rcases mul_eq_zero.1 this with h | h
  · exact (sub_eq_zero.1 h)
  · exact absurd h (mul_ne_zero hA hH0)

/-- `O_C` on `C = 𝔾_m ⊆ 𝔸¹` is `RS_Λ` for every `ℚ`-subspace
`Λ ∋ 1` (it is RS, and its exponents are integers, hence in `Λ`).
Catalogue: rt-def-exponents-regular-singular-connection. -/
theorem isRegularSingularIn_laurent (Λ : Submodule ℚ ℚ) (h1 : (1 : ℚ) ∈ Λ) :
    IsRegularSingularIn (LaurentPolynomial ℚ) (Λ : Set ℚ)
      ((toLaurentAlg : ℚ[X] →ₐ[ℚ] LaurentPolynomial ℚ).range) (T 1) := by
  refine ⟨isRegularSingular_self _ _ (isUnit_T 1) fun r => ?_, fun c hc => ?_⟩
  · obtain ⟨n, f', hf'⟩ := exists_T_pow r
    refine ⟨n, f', ?_⟩
    change toLaurent f' = _
    rw [hf', T_pow, mul_one, mul_comm]
  · obtain ⟨j, rfl⟩ := exponents_laurent_subset_int hc
    have := Λ.smul_mem (j : ℚ) h1
    rwa [smul_eq_mul, mul_one] at this

end Laurent

section Concrete

open Polynomial

/-- A vector field of `𝔸¹` is `θ p = p' θ(X)`. -/
theorem derivation_polynomial_apply (θ : Derivation ℚ ℚ[X] ℚ[X]) (p : ℚ[X]) :
    θ p = derivative p * θ X := by
  have e := θ.map_aeval p X
  rwa [aeval_X_left_apply, aeval_X_left_apply, smul_eq_mul] at e

/-- `X (X^n)' = n X^n`. -/
theorem X_mul_derivative_X_pow (n : ℕ) :
    (X : ℚ[X]) * derivative (X ^ n) = C (n : ℚ) * X ^ n := by
  rcases n with _ | n
  · simp only [pow_zero, derivative_one, mul_zero, Nat.cast_zero, map_zero, zero_mul]
  · rw [derivative_X_pow, Nat.add_sub_cancel, pow_succ]; ring

/-- `X ∈ O_{C⁺}` lies in `D̄_C` for the chart `(ℚ[X], 1)` of `𝔸¹`. Catches a `D̄_C` generated by
the logarithmic vector fields alone (every element of which sends `1` to a constant).
Catalogue: rt-con-subalgebra-d-c-d-c-generated-t-t-o-c. -/
theorem mulDiffOp_X_mem_logDiffOp_line :
    mulDiffOp ℚ ℚ[X] X ∈ logDiffOp (⊤ : Subalgebra ℚ ℚ[X]) 1 :=
  mulDiffOp_mem_logDiffOp _ _ trivial

/-- `∂_X ∉ D̄_C` for the chart `(ℚ[X], X)` of `𝔸¹ ∖ 0 ⊆ 𝔸¹`. Catches a `D̄_C` that admits every
vector field preserving `O_{C⁺}` (dropping `δ t ∈ t O_{C⁺}`).
Catalogue: rt-con-subalgebra-d-c-d-c-generated-t-t-o-c. -/
theorem derivative_not_mem_logDiffOp_line :
    derivationDiffOp (derivative' : Derivation ℚ ℚ[X] ℚ[X]) ∉
      logDiffOp (⊤ : Subalgebra ℚ ℚ[X]) X :=
  derivationDiffOp_not_mem_logDiffOp _ X
    (fun _ _ h => not_isUnit_X (IsUnit.of_mul_eq_one _ h)) _
    (by rw [derivative'_apply, derivative_X])

/-- Non-instance on a point: `t = 0` does not act bijectively on `O = ℚ`, so `ℚ` is not RS at
the chart `(ℚ, 0)`. Catches an `IsRegularSingular` without the bijectivity of `t`.
Catalogue: rt-def-regular-singularities. -/
theorem not_isRegularSingular_rat_zero : ¬ IsRegularSingular ℚ (⊤ : Subalgebra ℚ ℚ) (0 : ℚ) :=
  not_isRegularSingular_zero _

/-- The `O_C`-module of `𝔾_m ⊆ 𝔸¹` (chart `(ℚ[T], T)`) has RS at `0`: it is the union of the
lattices `T^{-n} ℚ[T]`, though no single lattice is all of it. Catches an RS condition asking
for one `O_{C⁺}`-coherent lattice containing all of `F`.
Catalogue: rt-def-regular-singularities. -/
theorem hasRegularSingularities_laurent :
    HasRegularSingularities (LaurentPolynomial ℚ)
      ((toLaurentAlg : ℚ[X] →ₐ[ℚ] LaurentPolynomial ℚ).range) (LaurentPolynomial.T 1) := by
  refine hasRegularSingularities_self _ _ (LaurentPolynomial.isUnit_T 1) fun r => ?_
  obtain ⟨n, f', hf'⟩ := LaurentPolynomial.exists_T_pow r
  refine ⟨n, f', ?_⟩
  change toLaurent f' = _
  rw [hf', LaurentPolynomial.T_pow, mul_one, mul_comm]

/-- Rank one on `𝔸¹`, `θ = X ∂_X`, `α = -1`: in `M_{-1} = D / D(X∂ + 1)` the classes of `θ` and
`-1` agree (`θ [1] = -[1]`). Catches `M_α = D / D(θ + α)`: `θ + 1 ∉ D (X∂ - 1)`, as `X∂ - 1`
kills `X` and `θ + 1` does not.
Catalogue: rt-con-rank-one-d-modules-m-d-d. -/
theorem eulerQuotient_mk_X_neg_one :
    (Submodule.Quotient.mk (derivationDiffOp ((X : ℚ[X]) • derivative')) :
      eulerQuotient ((X : ℚ[X]) • derivative') (-1 : ℚ)) =
      Submodule.Quotient.mk (algebraMap ℚ (diffOp ℚ ℚ[X]) (-1)) :=
  (Submodule.Quotient.eq _).2 (Submodule.subset_span rfl)

/-- The structure sheaf of the line is RS holonomic. Catches a density condition on `U = D(g)`
inverted to `g` a zero divisor (`U` would be empty, and no curve).
Catalogue: rt-def-regular-holonomic-d-module-curve. -/
theorem isRegularHolonomicOn_structureSheaf_line :
    IsRegularHolonomicOn (ModuleCat.of (diffOp ℚ ℚ[X]) ℚ[X]) :=
  isRegularHolonomicOn_of_surjective_RSLoc LinearMap.id Function.surjective_id

/-- Degenerate: the zero module over the zero ring is regular (no curve chart maps to it).
Catches a regularity condition that asks for SOME curve chart instead of every one.
Catalogue: rt-def-regular-holonomic-d-module. -/
theorem isRegularDModule_punit :
    IsRegularDModule (ModuleCat.of (diffOp ℚ PUnit.{1}) PUnit.{1}) :=
  isRegularDModule_of_isZero (ModuleCat.isZero_of_subsingleton _)

/-- The `ℚ[X]`-span of a finite set of polynomials is principal, `ℚ[X] f`. -/
theorem exists_functionSpan_top_eq (s : Finset ℚ[X]) : ∃ f : ℚ[X],
    f ∈ functionSpan (⊤ : Subalgebra ℚ ℚ[X]) s ∧
      ∀ z ∈ functionSpan (⊤ : Subalgebra ℚ ℚ[X]) s, ∃ q : ℚ[X], z = q * f := by
  let I : Ideal ℚ[X] :=
    { carrier := {q | q ∈ functionSpan (⊤ : Subalgebra ℚ ℚ[X]) s}
      add_mem' := fun hp hq => (functionSpan (⊤ : Subalgebra ℚ ℚ[X]) s).add_mem hp hq
      zero_mem' := (functionSpan (⊤ : Subalgebra ℚ ℚ[X]) s).zero_mem
      smul_mem' := fun p _ hq => (functionSpan (⊤ : Subalgebra ℚ ℚ[X]) s).smul_mem
        ⟨mulDiffOp ℚ ℚ[X] p, Subalgebra.mem_map.2 ⟨p, trivial, rfl⟩⟩ hq }
  obtain ⟨f, hf⟩ := (IsPrincipalIdealRing.principal I).principal
  refine ⟨f, show f ∈ I from hf ▸ Ideal.mem_span_singleton_self f, fun z hz => ?_⟩
  have hzI : z ∈ I := hz
  rw [hf] at hzI
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.1 hzI
  exact ⟨q, hq.symm⟩

/-- On `𝔸¹` at the local parameter `X`, every exponent of `O` is a natural number (the lattices
are `X^n ℚ[X]`, on which `θ̄ = n`). Catches the sign flip `θ t ≡ -t` of the Euler field, under
which the exponents are `0, -1, -2, …`.
Catalogue: rt-def-exponents-regular-singular-connection. -/
theorem exponents_X_subset_nat :
    exponents ℚ[X] (⊤ : Subalgebra ℚ ℚ[X]) X ⊆ Set.range (Nat.cast : ℕ → ℚ) := by
  rintro c ⟨-, -, θ, -, ⟨s0, -, hθt⟩, s, -, x, hx, hne, y, hy, hxy⟩
  obtain ⟨f, hfE, hE⟩ := exists_functionSpan_top_eq s
  have hne' : ∀ w ∈ functionSpan (⊤ : Subalgebra ℚ ℚ[X]) s, x ≠ X * w := hne
  obtain ⟨A, rfl⟩ := hE x hx
  obtain ⟨B, rfl⟩ := hE y hy
  have hf0 : f ≠ 0 := by rintro rfl; exact hne' 0 (zero_mem _) (by ring)
  have hA : A.coeff 0 ≠ 0 := by
    intro h0
    obtain ⟨A', rfl⟩ := X_dvd_iff.2 h0
    exact hne' _ ((functionSpan (⊤ : Subalgebra ℚ ℚ[X]) s).smul_mem
      ⟨mulDiffOp ℚ ℚ[X] A', Subalgebra.mem_map.2 ⟨A', trivial, rfl⟩⟩ hfE)
      (show X * A' * f = X * (A' * f) by ring)
  obtain ⟨H, hfH, hH⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd f hf0 0
  rw [map_zero, sub_zero] at hfH hH
  have hH0 : H.coeff 0 ≠ 0 := fun h => hH (X_dvd_iff.2 h)
  set n := f.rootMultiplicity 0
  have e : θ (A * f) - c • (A * f) = X * (B * f) := hxy
  rw [derivation_polynomial_apply, hθt, hfH, smul_eq_C_mul] at e
  set P : ℚ[X] := (X * derivative (A * H) + C (n : ℚ) * A * H) * (1 + X * s0) - C c * A * H -
    X * B * H with hP
  have hXP : X ^ n * P = 0 := by
    simp only [hP, derivative_mul] at e ⊢
    linear_combination e - A * H * (1 + X * s0) * X_mul_derivative_X_pow n
  have hc := congrArg (fun p : ℚ[X] => p.coeff 0)
    ((mul_eq_zero.1 hXP).resolve_left (pow_ne_zero _ X_ne_zero))
  simp only [hP, coeff_add, coeff_sub, mul_coeff_zero, coeff_X_zero, coeff_C_zero,
    coeff_one_zero, coeff_zero, zero_mul, add_zero, zero_add, mul_one] at hc
  refine ⟨n, ?_⟩
  have : ((n : ℚ) - c) * (A.coeff 0 * H.coeff 0) = 0 := by linear_combination hc
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (mul_ne_zero hA hH0))

end Concrete

section Plane

open MvPolynomial

/-- `D/Dx` on the plane, the delta functions along the line `x = 0` with coefficients in all
differential operators of `y`, is not holonomic, although it vanishes on the dense open subset where
`x` is invertible: a finiteness condition on a dense open subset bounds the size of a `D`-module on
a curve only. -/
theorem not_isRegularHolonomicOn_plane :
    ¬ IsRegularHolonomicOn (planeQuotient {mulDiffOp ℚ (MvPolynomial (Fin 2) ℚ) (X 0)}) :=
  fun h => not_isDedekindDomain_plane h.1

/-- The connection of `exp x` on the plane (`∂_x e = e`, `∂_y e = 0`) is not regular singular at
infinity, although no smooth curve completes the plane by zeros of a function: regular singularities
in two variables are to be tested on curves in the plane. -/
theorem not_isRegularSingularAtInfinity_plane :
    ¬ IsRegularSingularAtInfinity (k := ℚ) (B := MvPolynomial (Fin 2) ℚ)
      (planeQuotient {derivationDiffOp (pderiv 0) - 1, derivationDiffOp (pderiv 1)}) :=
  fun h => not_isDedekindDomain_plane h.1

end Plane

section Exponential

open LaurentPolynomial

/-- If a bimodule `T` is `D` itself, then `T ⊗ F` maps onto `F`. -/
theorem exists_surjective_balancedTensor {D T : Type u} [Ring D] [AddCommGroup T] [Module D T]
    [Module Dᵐᵒᵖ T] [SMulCommClass D Dᵐᵒᵖ T] (j : T →ₗ[D] D)
    (hj : ∀ (d : D) (t : T), j (MulOpposite.op d • t) = j t * d) {t : T} (ht : j t = 1)
    (F : ModuleCat.{u} D) :
    ∃ f : (ModuleCat.balancedTensor (D := D) (E := D) T).obj F →ₗ[D] F,
      Function.Surjective f := by
  let g : T ⊗[ℤ] F →ₗ[D] F :=
    AlgebraTensorModule.lift
      { toFun P := (Module.toModuleEnd ℤ F (j P))
        map_add' P Q := by rw [map_add, map_add]
        map_smul' P Q := by rw [map_smul, smul_eq_mul, map_mul]; rfl }
  refine ⟨Submodule.liftQ _ g (Submodule.span_le.2 ?_), fun m => ?_⟩
  · rintro _ ⟨⟨d, P, m⟩, rfl⟩
    change g _ = 0
    rw [map_sub]
    change j (MulOpposite.op d • P) • m - j P • d • m = 0
    rw [hj, mul_smul, sub_self]
  · refine ⟨Submodule.Quotient.mk (t ⊗ₜ[ℤ] m), ?_⟩
    change j t • m = m
    rw [ht, one_smul]

/-- The ring `ℚ[x⁻¹]` of functions near infinity is a Dedekind domain. -/
theorem isDedekindDomain_adjoin_T : IsDedekindDomain (adjoin ℚ {(T (-1) : ℚ[T;T⁻¹])}) := by
  have h : Function.Injective (Polynomial.aeval (R := ℚ) (T (-1) : ℚ[T;T⁻¹])) := by
    have h1 : Polynomial.aeval (R := ℚ) (T (-1) : ℚ[T;T⁻¹]) =
        (invert (R := ℚ)).toAlgHom.comp Polynomial.toLaurentAlg :=
      Polynomial.algHom_ext (by simp)
    rw [h1]
    exact (invert (R := ℚ)).injective.comp Polynomial.toLaurent_injective
  let e : Polynomial ℚ ≃ₐ[ℚ] adjoin ℚ {(T (-1) : ℚ[T;T⁻¹])} :=
    (AlgEquiv.ofInjective _ h).trans (Subalgebra.equivOfEq _ _
      (Algebra.adjoin_singleton_eq_range_aeval ℚ _).symm)
  have := IsPrincipalIdealRing.of_surjective e e.surjective
  infer_instance

/-- The functions on the line without the origin are those near infinity with `x⁻¹`
inverted. -/
theorem exists_pow_mul_mem_adjoin_T (r : ℚ[T;T⁻¹]) :
    ∃ n : ℕ, T (-1) ^ n * r ∈ adjoin ℚ {(T (-1) : ℚ[T;T⁻¹])} := by
  have hT (n : ℕ) : T (-1) ^ n ∈ adjoin ℚ {(T (-1) : ℚ[T;T⁻¹])} := 
    pow_mem (self_mem_adjoin_singleton ℚ _) n
  induction r using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨m, hm⟩ := hp
    obtain ⟨n, hn⟩ := hq
    refine ⟨m + n, ?_⟩
    rw [show T (-1) ^ (m + n) * (p + q) = T (-1) ^ n * (T (-1) ^ m * p) +
      T (-1) ^ m * (T (-1) ^ n * q) by ring]
    exact add_mem (mul_mem (hT n) hm) (mul_mem (hT m) hn)
  | C_mul_T n a =>
    refine ⟨n.toNat, ?_⟩
    have h1 : T (-1) ^ n.toNat * (C a * T n) = a • T (-1) ^ (n.toNat - n).toNat := by
      rw [smul_eq_C_mul, T_pow, T_pow, mul_left_comm, ← T_add]
      congr 2
      omega
    rw [h1]
    exact Subalgebra.smul_mem _ (hT _) a

/-- The vector field `x ∂` is logarithmic at infinity. -/
theorem smul_laurentDerivative_mem_logDiffOp :
    derivationDiffOp ((T 1 : ℚ[T;T⁻¹]) • laurentDerivative) ∈
      logDiffOp (adjoin ℚ {(T (-1) : ℚ[T;T⁻¹])}) (T (-1)) := by
  have hθ : ((T 1 : ℚ[T;T⁻¹]) • laurentDerivative) (T (-1)) = T (-1) * C ((-1 : ℤ) : ℚ) := by
    rw [Derivation.smul_apply, laurentDerivative_T, smul_eq_mul, mul_left_comm, ← T_add,
      add_sub_cancel, mul_comm]
  refine subset_adjoin (Or.inr ⟨_, ⟨fun r hr => ?_, C ((-1 : ℤ) : ℚ),
    Subalgebra.algebraMap_mem _ _, hθ⟩, rfl⟩)
  induction hr using Algebra.adjoin_induction with
  | mem x hx =>
    obtain rfl := Set.mem_singleton_iff.1 hx
    rw [hθ]
    exact mul_mem (self_mem_adjoin_singleton ℚ _) (Subalgebra.algebraMap_mem _ _)
  | algebraMap c => rw [Derivation.map_algebraMap]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y hx' hy' hx hy =>
    rw [Derivation.leibniz]
    exact add_mem (mul_mem hx' hy) (mul_mem hy' hx)

/-- A lattice that contains `exp x` and is stable under `x ∂` contains every `xⁿ exp x`, and
so it is not finitely generated over the functions of `x⁻¹`. -/
theorem not_hasRegularSingularities_exponential :
    ¬ HasRegularSingularities exponential (adjoin ℚ {(T (-1) : ℚ[T;T⁻¹])}) (T (-1)) := by
  intro h
  obtain ⟨s, hs, hlat⟩ := h exponentialOne
  have hpow (n : ℕ) : mulDiffOp ℚ ℚ[T;T⁻¹] (T n) • exponentialOne ∈
      functionSpan (adjoin ℚ {(T (-1) : ℚ[T;T⁻¹])}) s := by
    induction n with
    | zero => rwa [Nat.cast_zero, T_zero, map_one, one_smul]
    | succ n ih =>
      have h1 : mulDiffOp ℚ ℚ[T;T⁻¹] (T (n + 1 : ℕ)) *
          ⟨ComplementaryLemmas.DirectImage.derEnd laurentDerivative,
            ComplementaryLemmas.DirectImage.derEnd_mem_diffOp _⟩ =
          derivationDiffOp ((T 1 : ℚ[T;T⁻¹]) • laurentDerivative) * mulDiffOp ℚ ℚ[T;T⁻¹] (T n) +
            mulDiffOp ℚ ℚ[T;T⁻¹] (C (-(n : ℚ))) * mulDiffOp ℚ ℚ[T;T⁻¹] (T n) := by
        refine Subtype.ext (LinearMap.ext fun p => ?_)
        change T (n + 1 : ℕ) * laurentDerivative p =
          T 1 * laurentDerivative (T n * p) + C (-(n : ℚ)) * (T n * p)
        rw [Derivation.leibniz, laurentDerivative_T, T_sub, Nat.cast_succ, T_add, map_neg]
        simp only [smul_eq_mul, Int.cast_natCast, map_natCast]
        have h2 : (T 1 : ℚ[T;T⁻¹]) * T (-1) = 1 := by rw [← T_add, add_neg_cancel, T_zero]
        linear_combination -p * n * T n * h2
      rw [← laurentDerivative_smul_exponentialOne, ← mul_smul, h1, add_smul, mul_smul, mul_smul]
      exact add_mem (hlat _ smul_laurentDerivative_mem_logDiffOp _ ih)
        (Submodule.smul_mem _ ⟨_, Subalgebra.mem_map.2 ⟨_, Subalgebra.algebraMap_mem _ _, rfl⟩⟩ ih)
  have hdeg (b : ℚ[T;T⁻¹]) (hb : b ∈ adjoin ℚ {(T (-1) : ℚ[T;T⁻¹])}) (N : ℤ) :
      ∀ a : ℚ[T;T⁻¹], (∀ n > N, a.coeff n = 0) → ∀ n > N, (b * a).coeff n = 0 := by
    induction hb using Algebra.adjoin_induction with
    | mem x hx =>
      obtain rfl := Set.mem_singleton_iff.1 hx
      intro a ha n hn
      have h1 : (T (-1) * a).coeff n = a.coeff (n + 1) :=
        (AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff _ fun m _ => by omega).trans (one_mul _)
      rw [h1]
      exact ha _ (by omega)
    | algebraMap c =>
      intro a ha n hn
      rw [← Algebra.smul_def, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, ha n hn, smul_zero]
    | add x y _ _ hx hy =>
      intro a ha n hn
      rw [add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hx a ha n hn, hy a ha n hn,
        add_zero]
    | mul x y _ _ hx hy =>
      intro a ha
      rw [mul_assoc]
      exact hx _ (hy a ha)
  have hbound : ∃ N : ℤ, ∀ x ∈ functionSpan (adjoin ℚ {(T (-1) : ℚ[T;T⁻¹])}) s,
      ∃ a : ℚ[T;T⁻¹], mulDiffOp ℚ ℚ[T;T⁻¹] a • exponentialOne = x ∧ ∀ n > N, a.coeff n = 0 := by
    choose A hA using exists_lmul_smul_exponentialOne
    obtain ⟨N, hN⟩ : ∃ N : ℤ, ∀ y ∈ s, ∀ n > N, (A y).coeff n = 0 := by
      obtain ⟨N, hN⟩ := (s.biUnion fun y => (A y).coeff.support).exists_le
      exact ⟨N, fun y hy n hn => Finsupp.notMem_support_iff.1 fun h =>
        hn.not_ge (hN n (Finset.mem_biUnion.2 ⟨y, hy, h⟩))⟩
    refine ⟨N, fun x hx => ?_⟩
    induction hx using Submodule.span_induction with
    | mem y hy => exact ⟨A y, hA y, hN y hy⟩
    | zero => exact ⟨0, by rw [map_zero, zero_smul], fun _ _ => rfl⟩
    | add y z _ _ hy hz =>
      obtain ⟨a, rfl, ha⟩ := hy
      obtain ⟨b, rfl, hb⟩ := hz
      exact ⟨a + b, by rw [map_add, add_smul], fun n hn => by
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ha n hn, hb n hn, add_zero]⟩
    | smul c y _ hy =>
      obtain ⟨_, b, hb, rfl⟩ := c
      obtain ⟨a, rfl, ha⟩ := hy
      exact ⟨b * a, by rw [map_mul, mul_smul]; rfl, hdeg b hb N a ha⟩
  obtain ⟨N, hN⟩ := hbound
  obtain ⟨a, ha, ha'⟩ := hN _ (hpow (N.toNat + 1))
  have h1 : a - T (N.toNat + 1 : ℕ) = 0 := eq_zero_of_lmul_smul_exponentialOne (by
    change mulDiffOp ℚ ℚ[T;T⁻¹] (a - T (N.toNat + 1 : ℕ)) • exponentialOne = 0
    rw [map_sub, sub_smul, ha, sub_self])
  have h2 := ha' (N.toNat + 1 : ℕ) (by omega)
  rw [sub_eq_zero.1 h1, T, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at h2
  exact one_ne_zero h2

/-- The connection of `exp x` on the line without the origin (`∂ e = e`) is not regular singular at
infinity. Catches a definition that asks for nothing at the points at infinity. -/
theorem not_isRegularSingularAtInfinity_exponential :
    ¬ IsRegularSingularAtInfinity exponential := by
  rintro ⟨-, -, -, h⟩
  obtain ⟨f, hf⟩ := exists_surjective_balancedTensor (T := diffOpAlong (AlgHom.id ℚ ℚ[T;T⁻¹]))
    { toFun P := (⟨P.1, P.2⟩ : diffOp ℚ ℚ[T;T⁻¹]), map_add' _ _ := rfl, map_smul' _ _ := rfl }
    (fun _ _ => rfl) (t := ⟨1, (1 : diffOp ℚ ℚ[T;T⁻¹]).2⟩) rfl exponential
  exact not_hasRegularSingularities_exponential (hasRegularSingularities_of_surjective f hf
    (h _ (AlgHom.id ℚ _) 1 (@IsLocalization.away_of_isUnit_of_bijective _ _ _ _
      (AlgHom.id ℚ ℚ[T;T⁻¹]).toRingHom.toAlgebra _ isUnit_one Function.bijective_id) _ _
      isDedekindDomain_adjoin_T (isUnit_T _) exists_pow_mul_mem_adjoin_T))

end Exponential

end Algebra
