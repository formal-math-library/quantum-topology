/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Cluster.ThetaBases.Statements
import Canon.Bridge.Proofs.Cluster.ThetaBases.Existence
import Canon.Lemmas.FurtherTheory.MiddleProduct.Existence
import Canon.Lemmas.FurtherTheorems.ThetaBases.BilinearAlgebra
import Canon.Lemmas.FurtherTheorems.ThetaBases.Proofs.ThetaChambers

/-!
# Proof that the theta functions give a basis of the middle cluster algebra

The product of theta functions for the lattices of `A_prin`, `A` and `X` makes the middle cluster
algebras, and its structure constants are natural numbers.
-/

noncomputable section

open Matrix FurtherTheorems.ThetaBases FurtherTheory.MiddleProduct

namespace Cluster

open ScatteringDiagram

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι}

/-- The cluster scattering diagram with principal coefficients exists. -/
theorem exists_isClusterDiagram_principal (k : Type*) [Field k] [CharZero k] (B : Matrix ι ex ℤ)
    (d : ι → ℕ+) (hd : ∀ (i : ι) (j : ex), (∃ a : ℤ, B i j = dualBasisPoint d (fun _ => a) i) ∧
      ∃ b : ℤ, B i j = dualBasisPoint d (fun _ => b) j)
    (hB : ∀ i j : ex, B i j = -B j i) :
    ∃ 𝔇 : ScatteringDiagram (principalCoefficientMatrix B d) k,
      𝔇.IsClusterDiagram (Sum.elim d d) :=
  exists_isClusterDiagram k
    (hasMultipliers_principalCoefficientMatrix (hasMultipliers_of_dualBasisPoint hd))
    (principalCoefficientMatrix_skew hB) (principalCoefficientMatrix_mulVec_injective B d)

omit [DecidableEq ι] in
/-- In the coordinates of the walls the columns of `p*` at the exchangeable indices have the
multipliers and are skew-symmetric there. -/
theorem isMultipliedSkew_columns (s : CoordinateSeed ι) (d : ι → ℕ+)
    (hd : ∀ i, s.d i = (d i : ℕ)) (hex : ∀ i, i ∈ ex ↔ i ∉ s.frozen) {E : Matrix ι ex ℤ}
    (hE : ∀ i, ∀ j : ex, (E i j : ℚ) = s.ε j i) :
    let B : Matrix ι ex ℤ := Matrix.of fun i j => dualBasisPoint d (fun a => E a j) i
    (∀ (i : ι) (j : ex), (∃ a : ℤ, B i j = dualBasisPoint d (fun _ => a) i) ∧
      ∃ b : ℤ, B i j = dualBasisPoint d (fun _ => b) j) ∧
    ∀ i j : ex, B i j = -B j i := by
  intro B
  have key : ∀ (i : ι) (j : ex) (n : ℤ), s.ε i j = n →
      B i j = dualBasisPoint d (fun _ => -n) j := by
    intro i j n hn
    have h := s.skew i j
    rw [hd, hd, hn, ← hE i j, neg_div'] at h
    rw [div_eq_div_iff (by simp) (by simp)] at h
    have h' : n * ((d i : ℕ) : ℤ) = -E i j * ((d j : ℕ) : ℤ) := by exact_mod_cast h
    have hL : ∀ l, ((d l : ℕ) : ℤ) * ((multiplierLcm d / d l : ℕ) : ℤ) = multiplierLcm d :=
      fun l => by rw [← Nat.cast_mul, Nat.mul_div_cancel' (coe_dvd_multiplierLcm d l)]
    have hij : ((d i : ℕ) : ℤ) * ((d j : ℕ) : ℤ) ≠ 0 := by simp
    refine mul_left_cancel₀ hij ?_
    simp only [B, Matrix.of_apply, dualBasisPoint]
    linear_combination (((d j : ℕ) : ℤ) * E i j) * hL i + (((d i : ℕ) : ℤ) * n) * hL j +
      (multiplierLcm d : ℤ) * h'
  refine ⟨fun i j => ⟨⟨E i j, rfl⟩, ?_⟩, fun i j => ?_⟩
  · obtain ⟨n, hn⟩ := s.integral i j fun hc => (hex j).1 j.2 hc.2
    exact ⟨-n, key i j n hn⟩
  · rw [key i j (E j i) (hE j i).symm]
    simp [B, dualBasisPoint]

omit [DecidableEq ι] in
/-- The multipliers symmetrise the integers `ε i j` at the exchangeable indices. -/
theorem mul_eq_neg_mul_of_coordinateSeed (s : CoordinateSeed ι) (d : ι → ℕ+)
    (hd : ∀ i, s.d i = (d i : ℕ)) (hex : ∀ i, i ∈ ex ↔ i ∉ s.frozen) {ε : Matrix ι ι ℤ}
    (hε : ∀ i j, i ∉ s.frozen ∨ j ∉ s.frozen → (ε i j : ℚ) = s.ε i j) (i : ι) {j : ι}
    (hj : j ∈ ex) : ((d i : ℕ) : ℤ) * ε i j = -(((d j : ℕ) : ℤ) * ε j i) := by
  have hj' := (hex j).1 hj
  have h := s.skew i j
  have hi0 : ((d i : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (d i).ne_zero
  have hj0 : ((d j : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (d j).ne_zero
  rw [← hε i j (.inr hj'), ← hε j i (.inl hj'), hd, hd] at h
  field_simp at h
  have h' : ((d i : ℕ) : ℚ) * (ε i j : ℚ) = -(((d j : ℕ) : ℚ) * (ε j i : ℚ)) := by
    linear_combination h
  exact_mod_cast h'

end

/-- A product on the finitely supported functions on `Θ` with given structure constants is that of a
commutative algebra with a basis, and all but finitely many of the constants are zero. -/
theorem exists_basis_of_isRestrictedProduct.{u, v} {k : Type u} [Field k] {L : Type v} {Θ : Set L}
    {α : L → L → L → k → Prop} {mul : (Θ →₀ k) →ₗ[k] (Θ →₀ k) →ₗ[k] (Θ →₀ k)}
    (hmul : IsRestrictedProduct Θ α mul) (o : Θ)
    (h : (∀ u v w, mul (mul u v) w = mul u (mul v w)) ∧ (∀ u v, mul u v = mul v u) ∧
      ∀ u, mul (Finsupp.single o 1) u = u) :
    ∃ (M : Type (max u v)) (_ : CommRing M) (_ : Algebra k M) (ϑ : Module.Basis Θ k M),
      coordinateProduct ϑ = mul ∧ ϑ o = 1 ∧
        ∀ p q : Θ, {r | ¬ α p q r 0}.Finite ∧ ∀ r, ∃ c, α p q r c ∧
          (∀ hr : r ∈ Θ, ϑ.repr (ϑ p * ϑ q) ⟨r, hr⟩ = c) ∧ (r ∉ Θ → c = 0) := by
  obtain ⟨M, _, _, ϑ, hone, hϑ⟩ := exists_algebra_basis mul (Finsupp.single o 1) h.1 h.2.1 h.2.2
  refine ⟨M, inferInstance, inferInstance, ϑ, LinearMap.ext₂ hϑ, ?_, fun p q => ⟨?_, fun r => ?_⟩⟩
  · rw [← ϑ.repr_symm_single_one, ← hone, LinearEquiv.symm_apply_apply]
  · refine ((mul (Finsupp.single p 1) (Finsupp.single q 1)).hasFiniteSupport.image
      Subtype.val).subset fun r hr => ?_
    by_cases hrΘ : r ∈ Θ
    · refine ⟨⟨r, hrΘ⟩, fun h0 => hr ?_, rfl⟩
      exact h0 ▸ hmul.2.2 p q ⟨r, hrΘ⟩
    · exact absurd (hmul.2.1 p q r hrΘ) hr
  · by_cases hrΘ : r ∈ Θ
    · refine ⟨_, hmul.2.2 p q ⟨r, hrΘ⟩, fun _ => ?_, fun h => absurd hrΘ h⟩
      rw [← hϑ, ϑ.repr_symm_single_one, ϑ.repr_symm_single_one]
    · exact ⟨0, hmul.2.1 p q r hrΘ, fun h => absurd h hrΘ, fun _ => rfl⟩

/-- **The theta functions give a basis of the middle cluster algebra.**

Route: Gross, Hacking, Keel and Kontsevich's proof of their Theorems 7.5 and 7.16 by broken lines.
The structure constants are finite sums over pairs of broken lines, and near each exponent they are
the coefficients in which a product of two theta functions expands: Definition-Lemma 6.2 and
Proposition 6.4 (`Cluster.ScatteringDiagram.IsClusterDiagram.eventually_brokenLinePairs`). The sums
at two points correspond under wall crossings, their Theorem 3.5
(`Cluster.ScatteringDiagram.lineSum_pathTransport`). By the positivity of broken lines
(`Cluster.ScatteringDiagram.IsClusterDiagram.exists_nat_lineSum`), which rests on that of the walls,
their Theorem 1.13 (`Cluster.IsConsistentFamily.isGoodExponent_eulerExponent`), only finitely many
of them are non-zero (`Cluster.ScatteringDiagram.finite_setOf_productCoeff_ne_zero`), and these at
exponents with finitely many broken lines, so in `Θ`
(`Cluster.ScatteringDiagram.finite_support_of_productCoeff_ne_zero`); consistency gives the
associativity (`Cluster.ScatteringDiagram.sum_productCoeff_assoc`). `A` is summed over the
translations of `A_prin`, their Definition-Lemma 7.14
(`FurtherTheory.MiddleProduct.exists_isMiddleProductA`), and `X` is its part of weight zero, their
Corollary 7.13, where the weights of Proposition 7.7 are those of the exponents
(`FurtherTheory.MiddleProduct.exists_isMiddleProductX`). That one general point inside any chamber
gives `Θ`, their Proposition 7.1 (`FurtherTheorems.ThetaBases.mem_thetaIndexSet_iff_finite`), follows
from mutation invariance, their Proposition 3.6 (`Cluster.lineSum_eq_shear`). Departure: existence
of the diagram, their Theorem 1.12, comes from a weighted quantum scattering series at `v = 1`
(`Cluster.exists_isClusterDiagram`), and consistency with multipliers is reduced to that without by
rational powers of the wall functions. -/
theorem thetaFunctions_basis_middleClusterAlgebra_proved.{u, v} {k : Type u} [Field k] [CharZero k]
    {ι : Type v} [Fintype ι] [DecidableEq ι] (s : CoordinateSeed ι) (d : ι → ℕ+)
    (hd : ∀ i, s.d i = (d i : ℕ)) {ex : Finset ι} (hex : ∀ i, i ∈ ex ↔ i ∉ s.frozen)
    (P : Matrix ι ι ℤ) (hP : ∀ i j, i ∉ s.frozen ∨ j ∉ s.frozen → (P i j : ℚ) = s.ε j i) :
    let dd : ι ⊕ ι → ℕ+ := Sum.elim d d
    let B : Matrix ι ex ℤ := Matrix.of fun i j => dualBasisPoint d (fun a => P a j) i
    (∃ 𝔇 : ScatteringDiagram (principalCoefficientMatrix B d) k, 𝔇.IsClusterDiagram dd) ∧
    ∀ (𝔇 : ScatteringDiagram (principalCoefficientMatrix B d) k) (h : 𝔇.IsClusterDiagram dd),
      (∀ (ks : List ex) (Q : ι ⊕ ι → ℝ), LinearIndependent ℚ Q →
        Q ∘ Sum.inl ∈ interior (fockGoncharovChamber P.transpose ks) → ∀ p,
          dualBasisPoint dd p ∈ 𝔇.thetaIndexSet h ↔
            Finite (MultiplierBrokenLine 𝔇 dd (dualBasisPoint dd p) Q)) ∧
      (∃ (M : Type (max u v)) (_ : CommRing M) (_ : Algebra k M) (Θ : Set (ι ⊕ ι → ℤ))
        (ϑ : Module.Basis Θ k M) (h₀ : 0 ∈ Θ), IsMiddleAlgebraPrin 𝔇 h ϑ ∧ ϑ ⟨0, h₀⟩ = 1 ∧
        let α := fun (p q r : ι ⊕ ι → ℤ) (c : k) => 𝔇.HasStructureConstant dd
          (dualBasisPoint dd p) (dualBasisPoint dd q) (dualBasisPoint dd r) c
        ∀ p q : Θ, {r | ¬ α p q r 0}.Finite ∧ ∀ r, ∃ c, α p q r c ∧
          (∀ hr : r ∈ Θ, ϑ.repr (ϑ p * ϑ q) ⟨r, hr⟩ = c) ∧ (r ∉ Θ → c = 0)) ∧
      (∃ (M : Type (max u v)) (_ : CommRing M) (_ : Algebra k M) (Θ : Set (ι → ℤ))
        (ϑ : Module.Basis Θ k M) (h₀ : 0 ∈ Θ), IsMiddleAlgebraA 𝔇 h ϑ ∧ ϑ ⟨0, h₀⟩ = 1 ∧
        let α := fun (p q r : ι → ℤ) (c : k) => 𝔇.HasAStructureConstant h p q r c
        ∀ p q : Θ, {r | ¬ α p q r 0}.Finite ∧ ∀ r, ∃ c, α p q r c ∧
          (∀ hr : r ∈ Θ, ϑ.repr (ϑ p * ϑ q) ⟨r, hr⟩ = c) ∧ (r ∉ Θ → c = 0)) ∧
      ∃ (M : Type (max u v)) (_ : CommRing M) (_ : Algebra k M) (Θ : Set (ι → ℤ))
        (ϑ : Module.Basis Θ k M) (h₀ : 0 ∈ Θ),
        IsMiddleAlgebraX s hd hex P hP 𝔇 h ϑ ∧ ϑ ⟨0, h₀⟩ = 1 ∧
        let α := fun (p q r : ι → ℤ) (c : k) => 𝔇.HasStructureConstant dd
          (xTropicalPoint s d hd P hP p) (xTropicalPoint s d hd P hP q)
          (xTropicalPoint s d hd P hP r) c
        ∀ p q : Θ, {r | ¬ α p q r 0}.Finite ∧ ∀ r, ∃ c, α p q r c ∧
          (∀ hr : r ∈ Θ, ϑ.repr (ϑ p * ϑ q) ⟨r, hr⟩ = c) ∧ (r ∉ Θ → c = 0) := by
  intro dd B
  have hP' : ∀ i, ∀ j : ex, (P i j : ℚ) = s.ε j i := fun i j => hP i j (Or.inr ((hex _).1 j.2))
  have hd' := isMultipliedSkew_columns s d hd hex (E := fun i j => P i j) hP'
  refine ⟨exists_isClusterDiagram_principal k B d hd'.1 hd'.2, fun 𝔇 h =>
    ⟨fun ks Q hli hQ p => ?_, ?_, ?_, ?_⟩⟩
  · exact mem_thetaIndexSet_iff_finite (ε := P.transpose) h
      (fun i j hj => mul_eq_neg_mul_of_coordinateSeed s d hd hex (fun i j h => hP j i h.symm) i hj)
      (isScaledFullRank_fromBlocks (hasMultipliers_of_dualBasisPoint hd'.1) hd'.2) ks hli hQ p
  · obtain ⟨h₀, mul, hmul, hrest⟩ := exists_isMiddleProductPrin h rfl
    obtain ⟨M, _, _, ϑ, hϑ, hone, hfin⟩ := exists_basis_of_isRestrictedProduct hmul ⟨0, h₀⟩ hrest
    exact ⟨M, inferInstance, inferInstance, _, ϑ, h₀, ⟨rfl, hϑ ▸ hmul⟩, hone, hfin⟩
  · obtain ⟨h₀, mul, hmul, -, hrest⟩ := exists_isMiddleProductA h rfl
    obtain ⟨M, _, _, ϑ, hϑ, hone, hfin⟩ := exists_basis_of_isRestrictedProduct hmul ⟨0, h₀⟩ hrest
    refine ⟨M, inferInstance, inferInstance, _, ϑ, h₀, ⟨Set.ext fun p => ?_, hϑ ▸ hmul⟩, hone, hfin⟩
    simp only [Set.mem_ofPred_eq, mem_thetaIndexSet_translate_iff, exists_const, dd]
  · obtain ⟨h₀, mul, hmul, hrest⟩ := exists_isMiddleProductX s hd hex P hP h rfl
    obtain ⟨M, _, _, ϑ, hϑ, hone, hfin⟩ := exists_basis_of_isRestrictedProduct hmul ⟨0, h₀⟩ hrest
    exact ⟨M, inferInstance, inferInstance, _, ϑ, h₀, ⟨rfl, hϑ ▸ hmul⟩, hone, hfin⟩

/-- **The structure constants of the theta basis are non-negative integers.**

Route: Gross, Hacking, Keel and Kontsevich's proof by broken lines. The scattering diagram exists,
their Theorem 1.12, by `Cluster.exists_isClusterDiagram`. Its walls are positive, their Theorem
1.13, by `Cluster.IsConsistentFamily.isGoodExponent_eulerExponent`: the wall functions are products
of powers `(1 + z ^ n) ^ c` with `c ≥ 0`. So the coefficients of broken lines are natural numbers
(`Cluster.ScatteringDiagram.IsClusterDiagram.exists_nat_lineSum`), and so are the sums over pairs of
them (`Cluster.ScatteringDiagram.exists_productCoeff_eq_natCast`), which are finite near each
exponent (`Cluster.ScatteringDiagram.IsClusterDiagram.eventually_brokenLinePairs`): Definition-Lemma
6.2. That theta functions at two end points correspond under the crossings between them, a result of
Carl, Pumperla and Siebert (Theorem 3.5), is `Cluster.ScatteringDiagram.lineSeries_pathTransport`;
it gives the multiplication rule of Proposition 6.4,
`Cluster.ScatteringDiagram.coeff_lineSeries_mul`. Theorem 7.5, the case of `A_prin`: finitely many
constants are non-zero (`Cluster.ScatteringDiagram.finite_setOf_productCoeff_ne_zero`), these belong
to exponents in `Θ` (`Cluster.ScatteringDiagram.finite_support_of_productCoeff_ne_zero`), and the
product is associative (`Cluster.ScatteringDiagram.sum_productCoeff_assoc`). Theorem 7.16, the case
of `A`: the translations are summed by `Cluster.SplitExponents.exists_middleProduct`. Departure: the
diagram comes from a weighted quantum scattering series at `v = 1`. The positivity of the walls is
proved by sorting at the joints, with multipliers after a rescaling by rational powers. Proposition
7.1 is not needed, since `Θ` is defined by one chamber here. -/
theorem thetaBasis_structureConstants_nonneg_proved {k : Type*} [Field k] [CharZero k]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (s : CoordinateSeed ι) (d : ι → ℕ+)
    (hd : ∀ i, s.d i = (d i : ℕ)) {ex : Finset ι} (hex : ∀ i, i ∈ ex ↔ i ∉ s.frozen)
    (E : Matrix ι ex ℤ) (hE : ∀ i, ∀ j : ex, (E i j : ℚ) = s.ε j i) :
    let dd : ι ⊕ ι → ℕ+ := Sum.elim d d
    let B : Matrix ι ex ℤ := Matrix.of fun i j => dualBasisPoint d (fun a => E a j) i
    (∃ 𝔇 : ScatteringDiagram (principalCoefficientMatrix B d) k, 𝔇.IsClusterDiagram dd) ∧
    ∀ (𝔇 : ScatteringDiagram (principalCoefficientMatrix B d) k) (h : 𝔇.IsClusterDiagram dd)
      (Θ : Set (ι → ℤ)), Θ = {q | dualBasisPoint dd (Sum.elim q 0) ∈ 𝔇.thetaIndexSet h} →
      ∃ (h₀ : 0 ∈ Θ) (mul : (Θ →₀ k) →ₗ[k] (Θ →₀ k) →ₗ[k] (Θ →₀ k)),
        𝔇.IsMiddleProductA h mul ∧
        (∀ p q r : Θ, ∃ α : ℕ, mul (Finsupp.single p 1) (Finsupp.single q 1) r = α ∧
          𝔇.HasAStructureConstant h p.1 q.1 r.1 α) ∧
        (∀ u v w, mul (mul u v) w = mul u (mul v w)) ∧ (∀ u v, mul u v = mul v u) ∧
        ∀ u, mul (Finsupp.single ⟨0, h₀⟩ 1) u = u := by
  intro dd B
  have hd' := isMultipliedSkew_columns s d hd hex hE
  refine ⟨exists_isClusterDiagram_principal k B d hd'.1 hd'.2, fun 𝔇 h Θ hΘ => ?_⟩
  obtain ⟨h₀, mul, hmul, hnat, hrest⟩ := exists_isMiddleProductA h hΘ
  refine ⟨h₀, mul, hmul, fun p q r => ?_, hrest⟩
  obtain ⟨a, ha⟩ := hnat p q r
  exact ⟨a, ha, ha ▸ hmul.2.2 p q r⟩

end Cluster
