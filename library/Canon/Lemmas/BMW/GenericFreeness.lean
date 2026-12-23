import Canon.Lemmas.BMW.BaseChange
import Canon.Lemmas.BMW.Finite
import Canon.Lemmas.Semisimple.Deformation
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.Free
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.Tactic.FinCases

/-!
# Generic freeness and generic semisimplicity of the Birman–Murakami–Wenzl algebra

The Birman–Murakami–Wenzl algebra on `n` strands is a finitely generated module over every base
ring (`BMWAlgebraB.finite`) and commutes with base change (`BMWAlgebraB.baseChangeEquiv`). Over a
Noetherian domain it therefore becomes free after inverting one nonzero element
(`BMWAlgebraB.exists_free_localizationAway`), and the deformation principle of
`Canon.Lemmas.Semisimple.Deformation` applies on the free locus: if the parameters at which the
algebra over a field of characteristic zero is semisimple with a centre of a given dimension are
Zariski dense, then they contain the complement of the zeros of one nonzero polynomial.

## Main results

* `BMWAlgebraB.baseChangeEquiv`, `BMWAlgebraB.exists_basis_mapRingHom`: the algebra over an
  `R`-algebra `S` is the base change of the algebra over `R`, and the map induced by a ring
  homomorphism carries bases to bases.
* `BMWAlgebraB.exists_free_localizationAway`: generic freeness over a Noetherian domain.
* `BMWAlgebraB.exists_forall_isSemisimpleRing_and_finrank_center_of_dense`: over a Noetherian
  domain of parameters, a dense set of points with semisimple fibres whose centres have a given
  dimension contains the complement of the zeros of one nonzero function.
* `BMWAlgebraB.exists_forall_isSemisimpleRing_and_finrank_center`: the same for pairs of nonzero
  parameters and a polynomial in two variables.
* `BMWAlgebraB.generic_semisimple_classification_of_dense`: the resulting classification of the
  simple modules over an algebraically closed field.
-/

open scoped TensorProduct

namespace BMWAlgebraB

universe u v w

section BaseChangeEquiv

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S] (a z : Rˣ) (n : ℕ)

/-- The map from the base change of the Birman–Murakami–Wenzl algebra over `R` to the algebra
over an `R`-algebra `S`, sending `s ⊗ x` to `s` times the image of `x`. -/
noncomputable def ofBaseChange :
    S ⊗[R] BMWAlgebraB R a z n →ₐ[S]
      BMWAlgebraB S (Units.map (algebraMap R S : R →* S) a)
        (Units.map (algebraMap R S : R →* S) z) n :=
  letI : Algebra R (BMWAlgebraB S (Units.map (algebraMap R S : R →* S) a)
      (Units.map (algebraMap R S : R →* S) z) n) := Algebra.compHom _ (algebraMap R S)
  haveI : IsScalarTower R S (BMWAlgebraB S (Units.map (algebraMap R S : R →* S) a)
      (Units.map (algebraMap R S : R →* S) z) n) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  Algebra.TensorProduct.lift (Algebra.ofId S _)
    { toRingHom := mapRingHom (algebraMap R S) a z n
      commutes' := fun r => mapRingHom_algebraMap _ a z n r }
    (fun x _ => Algebra.commute_algebraMap_left x _)

/-- The value of the map from the base change on a pure tensor. -/
theorem ofBaseChange_tmul (s : S) (x : BMWAlgebraB R a z n) :
    ofBaseChange a z n (s ⊗ₜ[R] x) = s • mapRingHom (algebraMap R S) a z n x := by
  rw [Algebra.smul_def]
  rfl

/-- The comparison map after the map from the base change is the identity. -/
theorem toBaseChange_comp_ofBaseChange :
    (toBaseChange (S := S) a z n).comp (ofBaseChange a z n) = AlgHom.id S _ := by
  apply Algebra.TensorProduct.ext
  · apply AlgHom.ext
    intro s
    simp only [AlgHom.coe_comp, Function.comp_apply, Algebra.TensorProduct.includeLeft_apply,
      ofBaseChange_tmul, map_one, map_smul, AlgHom.coe_id, id_eq]
    show s • ((1 : S) ⊗ₜ[R] (1 : BMWAlgebraB R a z n)) = _
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  · apply algHom_ext a z
    · intro i
      simp [ofBaseChange_tmul]
    · intro i
      simp [ofBaseChange_tmul]

/-- The map from the base change after the comparison map is the identity. -/
theorem ofBaseChange_comp_toBaseChange :
    (ofBaseChange (S := S) a z n).comp (toBaseChange a z n) = AlgHom.id S _ := by
  apply algHom_ext
  · intro i
    simp [ofBaseChange_tmul]
  · intro i
    simp [ofBaseChange_tmul]

/-- The Birman–Murakami–Wenzl algebra over an `R`-algebra `S` is the base change of the algebra
over `R`. -/
noncomputable def baseChangeEquiv :
    S ⊗[R] BMWAlgebraB R a z n ≃ₐ[S]
      BMWAlgebraB S (Units.map (algebraMap R S : R →* S) a)
        (Units.map (algebraMap R S : R →* S) z) n :=
  AlgEquiv.ofAlgHom (ofBaseChange a z n) (toBaseChange a z n)
    (ofBaseChange_comp_toBaseChange a z n) (toBaseChange_comp_ofBaseChange a z n)

end BaseChangeEquiv

section Basis

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] (φ : R →+* S) (a z : Rˣ) (n : ℕ)

/-- The image of a basis of the Birman–Murakami–Wenzl algebra over `R` under the map induced by
a ring homomorphism `φ : R →+* S` is a basis of the algebra over `S` with the image
parameters. -/
theorem exists_basis_mapRingHom {ι : Type*} (b : Module.Basis ι R (BMWAlgebraB R a z n)) :
    ∃ b' : Module.Basis ι S
        (BMWAlgebraB S (Units.map (φ : R →* S) a) (Units.map (φ : R →* S) z) n),
      ∀ i, b' i = mapRingHom φ a z n (b i) := by
  let _ : Algebra R S := φ.toAlgebra
  refine ⟨(Algebra.TensorProduct.basis S b).map (baseChangeEquiv (S := S) a z n).toLinearEquiv,
    fun i => ?_⟩
  rw [Module.Basis.map_apply, Algebra.TensorProduct.basis_apply]
  show ofBaseChange a z n ((1 : S) ⊗ₜ[R] b i) = _
  rw [ofBaseChange_tmul, one_smul]
  rfl

end Basis

section Generic

variable {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R] (a z : Rˣ) (n : ℕ)

/-- Generic freeness: over a Noetherian domain `R`, the Birman–Murakami–Wenzl algebra becomes a
free module after inverting one nonzero element of `R`. -/
theorem exists_free_localizationAway :
    ∃ r : R, r ≠ 0 ∧ Module.Free (Localization.Away r)
      (BMWAlgebraB (Localization.Away r)
        (Units.map (algebraMap R (Localization.Away r) : R →* Localization.Away r) a)
        (Units.map (algebraMap R (Localization.Away r) : R →* Localization.Away r) z) n) := by
  have hfin : Module.Finite R (BMWAlgebraB R a z n) := finite a z n
  have hfp : Module.FinitePresentation R (BMWAlgebraB R a z n) :=
    Module.finitePresentation_of_finite R _
  obtain ⟨r, hr, hfree, -⟩ := Module.FinitePresentation.exists_free_localizedModule_powers
    (nonZeroDivisors R) (LocalizedModule.mkLinearMap (nonZeroDivisors R) (BMWAlgebraB R a z n))
    (FractionRing R)
  refine ⟨r, nonZeroDivisors.ne_zero hr, ?_⟩
  exact Module.Free.of_equiv
    ((LocalizedModule.equivTensorProduct (Submonoid.powers r) (BMWAlgebraB R a z n)).trans
      (baseChangeEquiv (S := Localization.Away r) a z n).toLinearEquiv)

end Generic

section Dense

open Module

variable {K : Type u} [Field K] [CharZero K] {R : Type v} [CommRing R] [IsDomain R]
  [IsNoetherianRing R] [Algebra K R] (a z : Rˣ) (n N : ℕ)

/-- Let `R` be a Noetherian domain over a field `K` of characteristic zero, with parameters
`a z : Rˣ`. If the points `φ : R →ₐ[K] K` at which the Birman–Murakami–Wenzl algebra over `K`
with the parameters `φ a`, `φ z` is semisimple with a centre of dimension `N` are dense, that
is, every nonzero element of `R` is nonzero at one of them, then all points off the zeros of
one nonzero element of `R` are of this kind. -/
theorem exists_forall_isSemisimpleRing_and_finrank_center_of_dense
    (hdense : ∀ r : R, r ≠ 0 → ∃ φ : R →ₐ[K] K, φ r ≠ 0 ∧
      IsSemisimpleRing
        (BMWAlgebraB K (Units.map ((φ : R →+* K) : R →* K) a)
          (Units.map ((φ : R →+* K) : R →* K) z) n) ∧
      finrank K (Subalgebra.center K
        (BMWAlgebraB K (Units.map ((φ : R →+* K) : R →* K) a)
          (Units.map ((φ : R →+* K) : R →* K) z) n)) = N) :
    ∃ f : R, f ≠ 0 ∧ ∀ φ : R →ₐ[K] K, φ f ≠ 0 →
      IsSemisimpleRing
        (BMWAlgebraB K (Units.map ((φ : R →+* K) : R →* K) a)
          (Units.map ((φ : R →+* K) : R →* K) z) n) ∧
      finrank K (Subalgebra.center K
        (BMWAlgebraB K (Units.map ((φ : R →+* K) : R →* K) a)
          (Units.map ((φ : R →+* K) : R →* K) z) n)) = N := by
  classical
  obtain ⟨r, hr, hfree⟩ := exists_free_localizationAway a z n
  set a₁ : (Localization.Away r)ˣ :=
    Units.map (algebraMap R (Localization.Away r) : R →* Localization.Away r) a with ha₁
  set z₁ : (Localization.Away r)ˣ :=
    Units.map (algebraMap R (Localization.Away r) : R →* Localization.Away r) z with hz₁
  have hfin : Module.Finite (Localization.Away r) (BMWAlgebraB (Localization.Away r) a₁ z₁ n) :=
    finite a₁ z₁ n
  let b := Module.Free.chooseBasis (Localization.Away r) (BMWAlgebraB (Localization.Away r) a₁ z₁ n)
  -- points of `R` off the zeros of `r` are points of the localization
  have key : ∀ φ : R →ₐ[K] K, φ r ≠ 0 → ∃ φ' : Localization.Away r →ₐ[K] K,
      (∀ x, φ' (algebraMap R (Localization.Away r) x) = φ x) ∧
      Units.map ((φ' : Localization.Away r →+* K) : Localization.Away r →* K) a₁ =
        Units.map ((φ : R →+* K) : R →* K) a ∧
      Units.map ((φ' : Localization.Away r →+* K) : Localization.Away r →* K) z₁ =
        Units.map ((φ : R →+* K) : R →* K) z := by
    intro φ hφ
    have hu : IsUnit (φ r) := isUnit_iff_ne_zero.mpr hφ
    refine ⟨IsLocalization.Away.liftAlgHom (S := Localization.Away r) r (f := φ) hu, ?_, ?_, ?_⟩
    · intro x
      exact IsLocalization.Away.lift_eq r hu x
    · ext
      exact IsLocalization.Away.lift_eq r hu _
    · ext
      exact IsLocalization.Away.lift_eq r hu _
  obtain ⟨φ₀, hφ₀r, hss, hN⟩ := hdense r hr
  obtain ⟨φ₀', hφ₀', ha₀, hz₀⟩ := key φ₀ hφ₀r
  rw [← ha₀, ← hz₀] at hss hN
  have := hss
  obtain ⟨e₀, he₀⟩ := exists_basis_mapRingHom (φ₀' : Localization.Away r →+* K) a₁ z₁ n b
  obtain ⟨f₁, hf₁, hall⟩ := RegularTrace.exists_forall_isSemisimpleRing_and_finrank_center
    b φ₀' (mapRingHom (φ₀' : Localization.Away r →+* K) a₁ z₁ n) e₀
    ⟨fun r x => mapRingHom_smul _ _ _ _ r x, fun i => (he₀ i).symm⟩
  obtain ⟨j, x, hx⟩ := IsLocalization.Away.surj r f₁
  have hval : ∀ φ : R →ₐ[K] K, ∀ φ' : Localization.Away r →ₐ[K] K,
      (∀ y, φ' (algebraMap R (Localization.Away r) y) = φ y) → φ' f₁ * φ r ^ j = φ x := by
    intro φ φ' h
    rw [← h x, ← hx, map_mul, map_pow, h r]
  refine ⟨r * x, mul_ne_zero hr ?_, ?_⟩
  · intro hx0
    have := hval φ₀ φ₀' hφ₀'
    rw [hx0, map_zero] at this
    exact mul_ne_zero hf₁ (pow_ne_zero j hφ₀r) this
  · intro φ hφ
    rw [map_mul] at hφ
    have hφr : φ r ≠ 0 := left_ne_zero_of_mul hφ
    have hφx : φ x ≠ 0 := right_ne_zero_of_mul hφ
    obtain ⟨φ', hφ', ha', hz'⟩ := key φ hφr
    have hf' : φ' f₁ ≠ 0 := by
      intro h0
      have := hval φ φ' hφ'
      rw [h0, zero_mul] at this
      exact hφx this.symm
    obtain ⟨e, he⟩ := exists_basis_mapRingHom (φ' : Localization.Away r →+* K) a₁ z₁ n b
    have := hall φ' hf' _ (mapRingHom (φ' : Localization.Away r →+* K) a₁ z₁ n) e
      ⟨fun r x => mapRingHom_smul _ _ _ _ r x, fun i => (he i).symm⟩
    rw [hN] at this
    rw [← ha', ← hz']
    exact this

end Dense

section Laurent

open Module MvPolynomial

variable (K : Type u) [Field K] [CharZero K] (n N : ℕ)

/-- **Generic semisimplicity from a dense set of parameters.** Over a field `K` of
characteristic zero, suppose that the pairs of nonzero parameters at which the
Birman–Murakami–Wenzl algebra on `n` strands is semisimple with a centre of dimension `N` are
Zariski dense: every nonzero polynomial in two variables is nonzero at one of them. Then there is
a nonzero polynomial such that the algebra is semisimple with a centre of dimension `N` at all
pairs of nonzero parameters at which the polynomial does not vanish. -/
theorem exists_forall_isSemisimpleRing_and_finrank_center
    (hdense : ∀ p : MvPolynomial (Fin 2) K, p ≠ 0 → ∃ l m : Kˣ,
      eval ![(l : K), (m : K)] p ≠ 0 ∧ IsSemisimpleRing (BMWAlgebraB K l m n) ∧
        finrank K (Subalgebra.center K (BMWAlgebraB K l m n)) = N) :
    ∃ f : MvPolynomial (Fin 2) K, f ≠ 0 ∧ ∀ l m : Kˣ, eval ![(l : K), (m : K)] f ≠ 0 →
      IsSemisimpleRing (BMWAlgebraB K l m n) ∧
        finrank K (Subalgebra.center K (BMWAlgebraB K l m n)) = N := by
  classical
  set t : MvPolynomial (Fin 2) K := X 0 * X 1 with ht
  have ht0 : t ≠ 0 := mul_ne_zero (X_ne_zero 0) (X_ne_zero 1)
  have hdom : IsDomain (Localization.Away t) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors ht0)
  have htu : IsUnit (algebraMap (MvPolynomial (Fin 2) K) (Localization.Away t) t) :=
    IsLocalization.Away.algebraMap_isUnit t
  have hXu : ∀ i : Fin 2,
      IsUnit (algebraMap (MvPolynomial (Fin 2) K) (Localization.Away t) (X i)) := by
    intro i
    rw [ht, map_mul] at htu
    fin_cases i
    · exact isUnit_of_mul_isUnit_left htu
    · exact isUnit_of_mul_isUnit_right htu
  set a : (Localization.Away t)ˣ := (hXu 0).unit with ha
  set z : (Localization.Away t)ˣ := (hXu 1).unit with hz
  -- the point of the localization given by a pair of nonzero parameters
  have key : ∀ l m : Kˣ, ∃ φ : Localization.Away t →ₐ[K] K,
      (∀ p, φ (algebraMap (MvPolynomial (Fin 2) K) (Localization.Away t) p) =
        eval ![(l : K), (m : K)] p) ∧
      Units.map ((φ : Localization.Away t →+* K) : Localization.Away t →* K) a = l ∧
      Units.map ((φ : Localization.Away t →+* K) : Localization.Away t →* K) z = m := by
    intro l m
    have hu : IsUnit (aeval ![(l : K), (m : K)] t) := by
      rw [ht, map_mul, aeval_X, aeval_X]
      simp
    refine ⟨IsLocalization.Away.liftAlgHom (S := Localization.Away t) t
      (f := aeval ![(l : K), (m : K)]) hu, ?_, ?_, ?_⟩
    · intro p
      exact IsLocalization.Away.lift_eq t hu p
    · ext
      refine (IsLocalization.Away.lift_eq t hu _).trans ?_
      simp
    · ext
      refine (IsLocalization.Away.lift_eq t hu _).trans ?_
      simp
  -- clearing denominators
  have hclear : ∀ r : Localization.Away t, r ≠ 0 → ∃ p : MvPolynomial (Fin 2) K, p ≠ 0 ∧
      ∀ (l m : Kˣ) (φ : Localization.Away t →ₐ[K] K),
        (∀ p, φ (algebraMap (MvPolynomial (Fin 2) K) (Localization.Away t) p) =
          eval ![(l : K), (m : K)] p) → eval ![(l : K), (m : K)] p ≠ 0 → φ r ≠ 0 := by
    intro r hr
    obtain ⟨k, p, hp⟩ := IsLocalization.Away.surj t r
    refine ⟨p, ?_, ?_⟩
    · rintro rfl
      rw [map_zero] at hp
      exact mul_ne_zero hr (pow_ne_zero k htu.ne_zero) hp
    · intro l m φ hφ hpe h0
      apply hpe
      rw [← hφ p, ← hp, map_mul, h0, zero_mul]
  obtain ⟨f, hf, hall⟩ := exists_forall_isSemisimpleRing_and_finrank_center_of_dense
    (K := K) a z n N (by
      intro r hr
      obtain ⟨p, hp, hpr⟩ := hclear r hr
      obtain ⟨l, m, hlm, hss, hN⟩ := hdense p hp
      obtain ⟨φ, hφ, hφa, hφz⟩ := key l m
      refine ⟨φ, hpr l m φ hφ hlm, ?_⟩
      rw [hφa, hφz]
      exact ⟨hss, hN⟩)
  obtain ⟨p, hp, hpf⟩ := hclear f hf
  refine ⟨p, hp, fun l m hlm => ?_⟩
  obtain ⟨φ, hφ, hφa, hφz⟩ := key l m
  have := hall φ (hpf l m φ hφ hlm)
  rw [hφa, hφz] at this
  exact this

end Laurent

section Classification

open Module MvPolynomial

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (n : ℕ)

/-- **Generic classification of the simple modules from a dense set of parameters.** Over an
algebraically closed field `K` of characteristic zero, suppose that the pairs of nonzero
parameters at which the Birman–Murakami–Wenzl algebra on `n` strands is semisimple, with a
centre whose dimension is the number of partitions of `n - 2 * k` for `k = 0, …, n / 2`, are
Zariski dense. Then there is a nonzero polynomial such that, at all pairs of nonzero parameters
at which it does not vanish, the algebra is semisimple and has a family of simple modules
indexed by these partitions that are pairwise non-isomorphic and exhaust the simple modules up to
isomorphism. -/
theorem generic_semisimple_classification_of_dense
    (hdense : ∀ p : MvPolynomial (Fin 2) K, p ≠ 0 → ∃ l m : Kˣ,
      eval ![(l : K), (m : K)] p ≠ 0 ∧ IsSemisimpleRing (BMWAlgebraB K l m n) ∧
        finrank K (Subalgebra.center K (BMWAlgebraB K l m n)) =
          Fintype.card (Σ k : Fin (n / 2 + 1), Nat.Partition (n - 2 * k))) :
    ∃ f : MvPolynomial (Fin 2) K, f ≠ 0 ∧ ∀ l m : Kˣ, eval ![(l : K), (m : K)] f ≠ 0 →
      IsSemisimpleRing (BMWAlgebraB K l m n) ∧
      ∃ V : (Σ k : Fin (n / 2 + 1), Nat.Partition (n - 2 * k)) →
          ModuleCat.{u} (BMWAlgebraB K l m n),
        (∀ i, IsSimpleModule (BMWAlgebraB K l m n) (V i)) ∧
        (∀ i j, Nonempty (V i ≃ₗ[BMWAlgebraB K l m n] V j) → i = j) ∧
        ∀ (M : Type v) [AddCommGroup M] [Module (BMWAlgebraB K l m n) M],
          IsSimpleModule (BMWAlgebraB K l m n) M →
            ∃ i, Nonempty (M ≃ₗ[BMWAlgebraB K l m n] V i) := by
  obtain ⟨f, hf, hall⟩ := exists_forall_isSemisimpleRing_and_finrank_center K n _ hdense
  refine ⟨f, hf, fun l m hlm => ?_⟩
  obtain ⟨hss, hN⟩ := hall l m hlm
  have hfin : Module.Finite K (BMWAlgebraB K l m n) := finite l m n
  exact ⟨hss, SimpleCount.exists_simple_family K _ hN.symm⟩

end Classification

end BMWAlgebraB

