/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CharacterVariety.CharRingTraces
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# The skein algebra of the free group of rank two

The skein algebra of the free group on two generators `a`, `b` over a domain `k` is the
polynomial ring in the classes of `a`, `b` and `a * b` (Fricke).  The three classes generate the
algebra by the general theorem on ordered products of generators; they are algebraically
independent because their traces in an explicit representation over `k[x, y][u]`, the *Fricke
representation*, are `(u - x) * (u - y) + 2`, `x` and `y`.

Consequently the skein algebra of the free group of rank two is a domain, the homomorphism to
the universal character ring is injective, and over a field of characteristic zero it is an
isomorphism: this is the theorem of Przytycki and Sikora (Theorem 7.1, and Theorem 7.3 on the
absence of nilpotent elements) for the free group of rank two, the fundamental group of the
sphere with three holes and of the torus with one hole.

## Main results

* `CharacterVariety.GroupSkeinAlgebra.frickeHom_surjective`,
  `CharacterVariety.GroupSkeinAlgebra.frickeHom_injective`: the classes of `a`, `b`, `a * b`
  generate the skein algebra and are algebraically independent.
* `CharacterVariety.GroupSkeinAlgebra.frickeEquiv`: the isomorphism with the polynomial ring.
* `CharacterVariety.GroupSkeinAlgebra.isDomain_freeGroup_two`: the skein algebra is a domain.
* `CharacterVariety.GroupSkeinAlgebra.equivCharRingFreeGroupTwo`: the isomorphism with the
  universal character ring.
* `CharacterVariety.CharRing.frickeEquiv`: the universal character ring is the polynomial ring
  in the traces of `a`, `b` and `a * b`.
-/

namespace CharacterVariety

namespace GroupSkeinAlgebra

section Generators

variable (k : Type*) [CommRing k]

/-- The homomorphism from the polynomial ring in three indeterminates to the skein algebra of
the free group on two generators `a`, `b` that sends the indeterminates to the classes of `a`,
`b` and `a * b`. -/
noncomputable def frickeHom :
    MvPolynomial (Fin 3) k →ₐ[k] GroupSkeinAlgebra k (FreeGroup (Fin 2)) :=
  MvPolynomial.aeval ![of k (FreeGroup.of 0), of k (FreeGroup.of 1),
    of k (FreeGroup.of 0 * FreeGroup.of 1)]

/-- The classes of `a`, `b` and `a * b` generate the skein algebra of the free group on `a`, `b`:
the homomorphism from the polynomial ring is surjective. -/
theorem frickeHom_surjective : Function.Surjective (frickeHom k) := by
  rw [← AlgHom.range_eq_top, frickeHom, ← Algebra.adjoin_range_eq_range_aeval, eq_top_iff,
    ← adjoin_orderedProducts_eq_top (R := k) (FreeGroup.of : Fin 2 → FreeGroup (Fin 2))
      (FreeGroup.closure_range_of (Fin 2))]
  refine Algebra.adjoin_mono ?_
  rintro _ ⟨⟨I, hI⟩, rfl⟩
  have h2 : List.finRange 2 = [0, 1] := rfl
  by_cases h0 : (0 : Fin 2) ∈ I <;> by_cases h1 : (1 : Fin 2) ∈ I
  · exact ⟨2, by simp [h2, h0, h1]⟩
  · exact ⟨0, by simp [h2, h0, h1]⟩
  · exact ⟨1, by simp [h2, h0, h1]⟩
  · exfalso
    obtain ⟨i, hi⟩ := hI
    fin_cases i
    · exact h0 hi
    · exact h1 hi

end Generators

section Representation

variable (k : Type*) [CommRing k]

/-- The ring `k[x, y][u]` over which the Fricke representation is defined. -/
abbrev FrickeRing : Type _ := Polynomial (MvPolynomial (Fin 2) k)

/-- The matrix of `b` in the Fricke representation: the companion matrix of trace `x`. -/
noncomputable def frickeB : Matrix.SpecialLinearGroup (Fin 2) (FrickeRing k) :=
  ⟨!![Polynomial.C (MvPolynomial.X 0), -1; 1, 0], by simp [Matrix.det_fin_two_of]⟩

/-- The matrix of `a * b` in the Fricke representation, of trace `y`. -/
noncomputable def frickeC : Matrix.SpecialLinearGroup (Fin 2) (FrickeRing k) :=
  ⟨!![Polynomial.X, Polynomial.X * (Polynomial.C (MvPolynomial.X 1) - Polynomial.X) - 1;
      1, Polynomial.C (MvPolynomial.X 1) - Polynomial.X], by
    rw [Matrix.det_fin_two_of]
    ring⟩

/-- The Fricke representation of the free group on `a`, `b` over the polynomial ring `k[x, y][u]`:
`b` goes to a matrix of trace `x`, `a * b` to a matrix of trace `y` and `a` to a matrix of trace
`(u - x) * (u - y) + 2`. -/
noncomputable def frickeRep :
    FreeGroup (Fin 2) →* Matrix.SpecialLinearGroup (Fin 2) (FrickeRing k) :=
  FreeGroup.lift ![frickeC k * (frickeB k)⁻¹, frickeB k]

/-- The trace of `a` in the Fricke representation. -/
noncomputable def frickePoly : FrickeRing k :=
  (Polynomial.X - Polynomial.C (MvPolynomial.X 0)) *
    (Polynomial.X - Polynomial.C (MvPolynomial.X 1)) + Polynomial.C 2

/-- The trace of the matrix of `a` in the Fricke representation. -/
theorem trace_frickeRep_of_zero :
    Matrix.trace (frickeRep k (FreeGroup.of 0)).1 = frickePoly k := by
  have h : (frickeRep k (FreeGroup.of 0)).1 =
      (!![Polynomial.X, Polynomial.X * (Polynomial.C (MvPolynomial.X 1) - Polynomial.X) - 1;
        1, Polynomial.C (MvPolynomial.X 1) - Polynomial.X] :
          Matrix (Fin 2) (Fin 2) (FrickeRing k)) *
      Matrix.adjugate (!![Polynomial.C (MvPolynomial.X 0), -1; 1, 0] :
        Matrix (Fin 2) (Fin 2) (FrickeRing k)) := by
    rw [frickeRep, FreeGroup.lift_apply_of]
    change ((frickeC k * (frickeB k)⁻¹ : Matrix.SpecialLinearGroup (Fin 2) (FrickeRing k)) :
      Matrix (Fin 2) (Fin 2) (FrickeRing k)) = _
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv]
    rfl
  rw [h, Matrix.adjugate_fin_two_of, Matrix.mul_fin_two, Matrix.trace_fin_two_of, frickePoly]
  simp only [map_ofNat]
  ring

/-- The trace of the matrix of `b` in the Fricke representation. -/
theorem trace_frickeRep_of_one :
    Matrix.trace (frickeRep k (FreeGroup.of 1)).1 = Polynomial.C (MvPolynomial.X 0) := by
  have h : (frickeRep k (FreeGroup.of 1)).1 =
      (!![Polynomial.C (MvPolynomial.X 0), -1; 1, 0] :
        Matrix (Fin 2) (Fin 2) (FrickeRing k)) := by
    rw [frickeRep, FreeGroup.lift_apply_of]
    rfl
  rw [h, Matrix.trace_fin_two_of, add_zero]

/-- The trace of the matrix of `a * b` in the Fricke representation. -/
theorem trace_frickeRep_mul :
    Matrix.trace (frickeRep k (FreeGroup.of 0 * FreeGroup.of 1)).1 =
      Polynomial.C (MvPolynomial.X 1) := by
  have h : (frickeRep k (FreeGroup.of 0 * FreeGroup.of 1)).1 =
      (!![Polynomial.X, Polynomial.X * (Polynomial.C (MvPolynomial.X 1) - Polynomial.X) - 1;
        1, Polynomial.C (MvPolynomial.X 1) - Polynomial.X] :
          Matrix (Fin 2) (Fin 2) (FrickeRing k)) := by
    rw [frickeRep, map_mul, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
    change ((frickeC k * (frickeB k)⁻¹ * frickeB k :
      Matrix.SpecialLinearGroup (Fin 2) (FrickeRing k)) :
        Matrix (Fin 2) (Fin 2) (FrickeRing k)) = _
    rw [inv_mul_cancel_right]
    rfl
  rw [h, Matrix.trace_fin_two_of]
  ring

end Representation

section Injective

variable (k : Type*) [CommRing k]

/-- The trace homomorphism of the Fricke representation on the polynomial ring in the classes
of `a`, `b`, `a * b`: the polynomial is read as a polynomial in its first indeterminate, into
which the trace of `a` is substituted. -/
theorem traceHom_frickeRep_frickeHom (p : MvPolynomial (Fin 3) k) :
    traceHom (R := k) (frickeRep k) (frickeHom k p) =
      (MvPolynomial.finSuccEquiv k 2 p).comp (frickePoly k) := by
  have h : (traceHom (R := k) (frickeRep k)).comp (frickeHom k) =
      ((Polynomial.aeval (frickePoly k)).restrictScalars k).comp
        (MvPolynomial.finSuccEquiv k 2).toAlgHom := by
    refine MvPolynomial.algHom_ext fun i => ?_
    fin_cases i
    · change traceHom (R := k) (frickeRep k) (frickeHom k (MvPolynomial.X 0)) =
        Polynomial.aeval (frickePoly k) (MvPolynomial.finSuccEquiv k 2 (MvPolynomial.X 0))
      rw [MvPolynomial.finSuccEquiv_X_zero, Polynomial.aeval_X, frickeHom, MvPolynomial.aeval_X]
      change traceHom (R := k) (frickeRep k) (of k (FreeGroup.of 0)) = _
      rw [traceHom_of, trace_frickeRep_of_zero]
    · change traceHom (R := k) (frickeRep k) (frickeHom k (MvPolynomial.X 1)) =
        Polynomial.aeval (frickePoly k)
          (MvPolynomial.finSuccEquiv k 2 (MvPolynomial.X (Fin.succ 0)))
      rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.aeval_C, frickeHom, MvPolynomial.aeval_X]
      change traceHom (R := k) (frickeRep k) (of k (FreeGroup.of 1)) = _
      rw [traceHom_of, trace_frickeRep_of_one]
      rfl
    · change traceHom (R := k) (frickeRep k) (frickeHom k (MvPolynomial.X 2)) =
        Polynomial.aeval (frickePoly k)
          (MvPolynomial.finSuccEquiv k 2 (MvPolynomial.X (Fin.succ 1)))
      rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.aeval_C, frickeHom, MvPolynomial.aeval_X]
      change traceHom (R := k) (frickeRep k) (of k (FreeGroup.of 0 * FreeGroup.of 1)) = _
      rw [traceHom_of, trace_frickeRep_mul]
      rfl
  have h' := DFunLike.congr_fun h p
  rw [Polynomial.comp_eq_aeval]
  exact h'

/-- The trace of `a` in the Fricke representation is a polynomial of degree two. -/
theorem natDegree_frickePoly [Nontrivial k] : (frickePoly k).natDegree = 2 := by
  rw [frickePoly, Polynomial.natDegree_add_C,
    (Polynomial.monic_X_sub_C _).natDegree_mul (Polynomial.monic_X_sub_C _),
    Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]

/-- Over a domain, the trace homomorphism of the Fricke representation is injective on the
polynomials in the classes of `a`, `b` and `a * b`. -/
theorem traceHom_frickeRep_frickeHom_injective [IsDomain k] :
    Function.Injective fun p => traceHom (R := k) (frickeRep k) (frickeHom k p) := by
  intro p p' h
  have h0 : traceHom (R := k) (frickeRep k) (frickeHom k (p - p')) = 0 := by
    rw [map_sub, map_sub, sub_eq_zero]
    exact h
  rw [traceHom_frickeRep_frickeHom, Polynomial.comp_eq_zero_iff] at h0
  rcases h0 with h0 | ⟨-, h0⟩
  · rw [EmbeddingLike.map_eq_zero_iff] at h0
    exact sub_eq_zero.1 h0
  · have h2 := natDegree_frickePoly k
    rw [h0, Polynomial.natDegree_C] at h2
    exact absurd h2 (by decide)

/-- **The classes of `a`, `b` and `a * b` are algebraically independent** in the skein algebra
of the free group on `a`, `b`, over a domain. -/
theorem frickeHom_injective [IsDomain k] : Function.Injective (frickeHom k) :=
  Function.Injective.of_comp (f := traceHom (R := k) (frickeRep k))
    (traceHom_frickeRep_frickeHom_injective k)

end Injective

section Equiv

variable (k : Type*) [CommRing k] [IsDomain k]

/-- Over a domain, the trace homomorphism of the Fricke representation is injective on the skein
algebra of the free group of rank two. -/
theorem traceHom_frickeRep_injective :
    Function.Injective (traceHom (R := k) (frickeRep k)) := by
  intro x y h
  obtain ⟨p, rfl⟩ := frickeHom_surjective k x
  obtain ⟨q, rfl⟩ := frickeHom_surjective k y
  exact congrArg _ (traceHom_frickeRep_frickeHom_injective k h)

/-- **The skein algebra of the free group of rank two is a polynomial ring** (Fricke): over a
domain, it is the polynomial ring in the classes of the generators `a`, `b` and of their product
`a * b`. -/
noncomputable def frickeEquiv :
    GroupSkeinAlgebra k (FreeGroup (Fin 2)) ≃ₐ[k] MvPolynomial (Fin 3) k :=
  (AlgEquiv.ofBijective (frickeHom k) ⟨frickeHom_injective k, frickeHom_surjective k⟩).symm

/-- The class of the first generator is the first indeterminate. -/
theorem frickeEquiv_of_zero :
    frickeEquiv k (of k (FreeGroup.of 0)) = MvPolynomial.X 0 := by
  rw [frickeEquiv, AlgEquiv.symm_apply_eq]
  change _ = frickeHom k (MvPolynomial.X 0)
  rw [frickeHom, MvPolynomial.aeval_X]
  rfl

/-- The class of the second generator is the second indeterminate. -/
theorem frickeEquiv_of_one :
    frickeEquiv k (of k (FreeGroup.of 1)) = MvPolynomial.X 1 := by
  rw [frickeEquiv, AlgEquiv.symm_apply_eq]
  change _ = frickeHom k (MvPolynomial.X 1)
  rw [frickeHom, MvPolynomial.aeval_X]
  rfl

/-- The class of the product of the generators is the third indeterminate. -/
theorem frickeEquiv_of_mul :
    frickeEquiv k (of k (FreeGroup.of 0 * FreeGroup.of 1)) = MvPolynomial.X 2 := by
  rw [frickeEquiv, AlgEquiv.symm_apply_eq]
  change _ = frickeHom k (MvPolynomial.X 2)
  rw [frickeHom, MvPolynomial.aeval_X]
  rfl

/-- Over a domain, the skein algebra of the free group of rank two is a domain. -/
theorem isDomain_freeGroup_two : IsDomain (GroupSkeinAlgebra k (FreeGroup (Fin 2))) :=
  (frickeEquiv k).toMulEquiv.isDomain (MvPolynomial (Fin 3) k)

/-- Over a domain, the homomorphism from the skein algebra of the free group of rank two to its
universal character ring is injective. -/
theorem toCharRing_injective_freeGroup_two :
    Function.Injective (toCharRing k (Γ := FreeGroup (Fin 2))) :=
  toCharRing_injective_of_traceHom_injective (frickeRep k) (traceHom_frickeRep_injective k)

end Equiv

section Field

variable (k : Type*) [Field k] [CharZero k]

/-- **The skein algebra of the free group of rank two is its universal character ring** (the
theorem of Przytycki and Sikora for the free group of rank two).  Over a field of characteristic
zero, the homomorphism that sends the class of `γ` to the trace of the universal matrix of `γ` is
an isomorphism of algebras. -/
noncomputable def equivCharRingFreeGroupTwo :
    GroupSkeinAlgebra k (FreeGroup (Fin 2)) ≃ₐ[k] CharRing k (FreeGroup (Fin 2)) :=
  AlgEquiv.ofBijective (toCharRing k)
    ⟨toCharRing_injective_freeGroup_two k, toCharRing_surjective k (FreeGroup (Fin 2))⟩

/-- The isomorphism of the skein algebra of the free group of rank two with its universal
character ring sends the class of `γ` to the trace of the universal matrix of `γ`. -/
theorem equivCharRingFreeGroupTwo_of (γ : FreeGroup (Fin 2)) :
    equivCharRingFreeGroupTwo k (of k γ) = CharRing.tr k (FreeGroup (Fin 2)) γ :=
  toCharRing_of k γ

end Field

end GroupSkeinAlgebra

namespace CharRing

variable (k : Type*) [Field k] [CharZero k]

/-- **The universal character ring of the free group of rank two is a polynomial ring** (Fricke
and Vogt): over a field of characteristic zero it is the polynomial ring in the traces of the
universal matrices of the generators `a`, `b` and of their product `a * b`. -/
noncomputable def frickeEquiv : CharRing k (FreeGroup (Fin 2)) ≃ₐ[k] MvPolynomial (Fin 3) k :=
  (GroupSkeinAlgebra.equivCharRingFreeGroupTwo k).symm.trans (GroupSkeinAlgebra.frickeEquiv k)

/-- The image of the trace of the universal matrix of `γ` is the image of the class of `γ`. -/
theorem frickeEquiv_tr (γ : FreeGroup (Fin 2)) :
    frickeEquiv k (tr k (FreeGroup (Fin 2)) γ) =
      GroupSkeinAlgebra.frickeEquiv k (GroupSkeinAlgebra.of k γ) := by
  rw [frickeEquiv, AlgEquiv.trans_apply]
  congr 1
  rw [AlgEquiv.symm_apply_eq]
  exact (GroupSkeinAlgebra.equivCharRingFreeGroupTwo_of k γ).symm

/-- The trace of the universal matrix of the first generator is the first indeterminate. -/
theorem frickeEquiv_tr_of_zero :
    frickeEquiv k (tr k (FreeGroup (Fin 2)) (FreeGroup.of 0)) = MvPolynomial.X 0 := by
  rw [frickeEquiv_tr, GroupSkeinAlgebra.frickeEquiv_of_zero]

/-- The trace of the universal matrix of the second generator is the second indeterminate. -/
theorem frickeEquiv_tr_of_one :
    frickeEquiv k (tr k (FreeGroup (Fin 2)) (FreeGroup.of 1)) = MvPolynomial.X 1 := by
  rw [frickeEquiv_tr, GroupSkeinAlgebra.frickeEquiv_of_one]

/-- The trace of the universal matrix of the product of the generators is the third
indeterminate. -/
theorem frickeEquiv_tr_mul :
    frickeEquiv k (tr k (FreeGroup (Fin 2)) (FreeGroup.of 0 * FreeGroup.of 1)) =
      MvPolynomial.X 2 := by
  rw [frickeEquiv_tr, GroupSkeinAlgebra.frickeEquiv_of_mul]

/-- Over a field of characteristic zero, the universal character ring of the free group of rank
two is a domain. -/
theorem isDomain_freeGroup_two : IsDomain (CharRing k (FreeGroup (Fin 2))) :=
  (frickeEquiv k).toMulEquiv.isDomain (MvPolynomial (Fin 3) k)

end CharRing

end CharacterVariety
