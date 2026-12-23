import Canon.Algebra.Algebra.Elementary
import Mathlib.LinearAlgebra.Complex.Module

namespace AlgebraElementarySanity

open ComplexConjugate

/-- The whole algebra `E` and the set `{c • 1_E : c ∈ R}` are
subalgebras of `E`; they are the top and bottom subalgebras.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §16.1, unnumbered
(p. 423, prose).
Original citation: Milne, Class Field Theory, Ch. IV.
See more: Wikipedia, Algebra over a field.
Catalogue: nt-def-subalgebra. -/
theorem subalgebra_top_bot (R E : Type*) [CommRing R] [Ring E] [Algebra R E] :
    ((⊤ : Subalgebra R E) : Set E) = Set.univ ∧
      ((⊥ : Subalgebra R E) : Set E) = Set.range (fun c : R => c • (1 : E)) := by
  refine ⟨Algebra.coe_top, ?_⟩
  rw [Algebra.coe_bot, Algebra.algebraMap_eq_smul_one']

/-- Degenerate case of `nt-def-subalgebra`: over the zero algebra the top and bottom subalgebras
coincide.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §16.1, unnumbered
(p. 423, prose).
Original citation: Milne, Class Field Theory, Ch. IV.
See more: Wikipedia, Algebra over a field.
Catalogue: nt-def-subalgebra. -/
theorem subalgebra_top_eq_bot_of_subsingleton (R E : Type*) [CommRing R] [Ring E] [Algebra R E]
    [Subsingleton E] : (⊤ : Subalgebra R E) = ⊥ := by
  ext x
  rw [Subsingleton.elim x 0]
  simp only [Subalgebra.zero_mem]

/-- Characterisation of `nt-def-subalgebra` (Shoup's definition): a subring of `E` that is closed
under scalar multiplication by `R`, i.e. is also a submodule, is the carrier of a subalgebra.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §16.1, unnumbered
(p. 423, prose).
Original citation: Milne, Class Field Theory, Ch. IV.
See more: Wikipedia, Algebra over a field.
Catalogue: nt-def-subalgebra. -/
theorem exists_subalgebra_coe_eq_subring (R E : Type*) [CommRing R] [Ring E] [Algebra R E]
    (S : Subring E) (h : ∀ (c : R) (x : E), x ∈ S → c • x ∈ S) :
    ∃ T : Subalgebra R E, (T : Set E) = S :=
  ⟨{ S with
      algebraMap_mem' := fun c => by
        rw [Algebra.algebraMap_eq_smul_one]
        exact h c 1 S.one_mem }, rfl⟩

/-- The quotient algebra `E ⧸ I` has additive identity
`[0_E]_I` and multiplicative identity `[1_E]_I`, and its scalar multiplication is
`c • [α]_I = [c • α]_I`.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, Example 16.6.
Catalogue: nt-def-quotient-algebra. -/
theorem quotient_mk_zero_one_smul (R E : Type*) [CommRing R] [CommRing E] [Algebra R E]
    (I : Ideal E) :
    Ideal.Quotient.mk I 0 = 0 ∧ Ideal.Quotient.mk I 1 = 1 ∧
      ∀ (c : R) (α : E), c • Ideal.Quotient.mk I α = Ideal.Quotient.mk I (c • α) :=
  ⟨map_zero _, map_one _, fun c α => (Submodule.Quotient.mk_smul I c α).symm⟩

/-- Characterisation of `nt-def-quotient-algebra`: the structure map of `E ⧸ I` sends `c` to the
class `[algebraMap R E c]_I`.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, Example 16.6.
Catalogue: nt-def-quotient-algebra. -/
theorem quotient_algebraMap_eq_mk (R E : Type*) [CommRing R] [CommRing E] [Algebra R E]
    (I : Ideal E) (c : R) :
    algebraMap R (E ⧸ I) c = Ideal.Quotient.mk I (algebraMap R E c) :=
  (Ideal.Quotient.mk_algebraMap R I c).symm

/-- Degenerate case of `nt-def-quotient-algebra`: the quotient by the unit ideal `I = E` is the
zero algebra.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, Example 16.6.
Catalogue: nt-def-quotient-algebra. -/
theorem subsingleton_quotient_top (R E : Type*) [CommRing R] [CommRing E] [Algebra R E] :
    Subsingleton (E ⧸ (⊤ : Ideal E)) :=
  Ideal.Quotient.subsingleton_iff.mpr rfl

/-- Characterisation of `nt-con-direct-product-of-algebras`: the structure map of the direct
product `E₁ × E₂` is componentwise, `c ↦ (algebraMap R E₁ c, algebraMap R E₂ c)`.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, Example 16.4.
Catalogue: nt-con-direct-product-of-algebras. -/
theorem prod_algebraMap_eq (R E₁ E₂ : Type*) [CommRing R] [Ring E₁] [Ring E₂] [Algebra R E₁]
    [Algebra R E₂] (c : R) :
    algebraMap R (E₁ × E₂) c = (algebraMap R E₁ c, algebraMap R E₂ c) :=
  Prod.algebraMap_apply c

/-- Degenerate case of `nt-con-direct-product-of-algebras`: the direct product of the empty family
(`k = 0`) is the zero algebra.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, Example 16.4.
Catalogue: nt-con-direct-product-of-algebras. -/
theorem subsingleton_pi_fin_zero (R : Type*) [CommRing R] (E : Fin 0 → Type*)
    [∀ i, Ring (E i)] [∀ i, Algebra R (E i)] : Subsingleton (Π i, E i) :=
  ⟨fun _ _ => funext fun i => i.elim0⟩

/-- Characterisation of `nt-con-direct-product-of-algebras`: on the `k`-fold direct product
`E₁ × ⋯ × E_k`, realised as `Π i : Fin k, E i`, the structure map and the scalar multiplication are
componentwise: `(algebraMap R _ c) i = algebraMap R (E i) c` and `(c • x) i = c • x i`.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, Example 16.4.
Catalogue: nt-con-direct-product-of-algebras. -/
theorem pi_fin_algebraMap_smul_apply (R : Type*) [CommRing R] (k : ℕ) (E : Fin k → Type*)
    [∀ i, Ring (E i)] [∀ i, Algebra R (E i)] (c : R) (x : Π i, E i) (i : Fin k) :
    algebraMap R (Π i, E i) c i = algebraMap R (E i) c ∧ (c • x) i = c • x i :=
  ⟨Pi.algebraMap_apply (Fin k) E c i, Pi.smul_apply c x i⟩

/-- The identity map of any `R`-algebra `E` is an
`R`-algebra homomorphism.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §16.1, unnumbered
(p. 424, prose).
Original citation: Milne, Class Field Theory, Ch. IV.
See more: Wikipedia, Algebra over a field.
Catalogue: nt-def-algebra-homomorphism. -/
theorem exists_algHom_coe_eq_id (R E : Type*) [CommRing R] [Ring E] [Algebra R E] :
    ∃ ρ : E →ₐ[R] E, ⇑ρ = id :=
  ⟨AlgHom.id R E, AlgHom.coe_id R E⟩

/-- Characterisation of `nt-def-algebra-homomorphism` (Shoup's definition): a ring homomorphism
`f : E → E'` that is `R`-linear, `f (c • α) = c • f α`, underlies an `R`-algebra homomorphism.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §16.1, unnumbered
(p. 424, prose).
Original citation: Milne, Class Field Theory, Ch. IV.
See more: Wikipedia, Algebra over a field.
Catalogue: nt-def-algebra-homomorphism. -/
theorem exists_algHom_coe_eq_of_map_smul (R E E' : Type*) [CommRing R] [Ring E] [Ring E']
    [Algebra R E] [Algebra R E'] (f : E →+* E') (h : ∀ (c : R) (x : E), f (c • x) = c • f x) :
    ∃ ρ : E →ₐ[R] E', ⇑ρ = ⇑f :=
  ⟨{ f with
      commutes' := fun c => by
        simp only [RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe,
          MonoidHom.coe_coe]
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, h, map_one] }, rfl⟩

/-- Degenerate case of `nt-def-algebra-homomorphism` (unitality): the zero map `E → E'` into a
nontrivial `R`-algebra is not an `R`-algebra homomorphism, since `ρ (1_E) = 1_E' ≠ 0`.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §16.1, unnumbered
(p. 424, prose).
Original citation: Milne, Class Field Theory, Ch. IV.
See more: Wikipedia, Algebra over a field.
Catalogue: nt-def-algebra-homomorphism. -/
theorem not_exists_algHom_coe_eq_zero (R E E' : Type*) [CommRing R] [Ring E] [Ring E']
    [Algebra R E] [Algebra R E'] [Nontrivial E'] : ¬ ∃ ρ : E →ₐ[R] E', ⇑ρ = 0 := by
  rintro ⟨ρ, hρ⟩
  have h := map_one ρ
  rw [hρ, Pi.zero_apply] at h
  exact zero_ne_one h

/-- Characterisation of `nt-def-algebra-isomorphism` (Shoup's definition): an `R`-algebra
homomorphism is bijective iff it underlies an `R`-algebra isomorphism.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §16.1, unnumbered
(p. 424, prose).
Catalogue: nt-def-algebra-isomorphism. -/
theorem bijective_iff_exists_algEquiv (R E E' : Type*) [CommRing R] [Ring E] [Ring E']
    [Algebra R E] [Algebra R E'] (ρ : E →ₐ[R] E') :
    Function.Bijective ρ ↔ ∃ σ : E ≃ₐ[R] E', ⇑σ = ⇑ρ :=
  ⟨fun hρ => ⟨AlgEquiv.ofBijective ρ hρ, AlgEquiv.coe_ofBijective ρ hρ⟩,
    fun ⟨σ, hσ⟩ => hσ ▸ σ.bijective⟩

/-- Characterisation of `nt-def-algebra-isomorphism`: the inverse function of an `R`-algebra
isomorphism is an `R`-algebra homomorphism.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §16.1, unnumbered
(p. 424, prose).
Catalogue: nt-def-algebra-isomorphism. -/
theorem exists_algHom_inverse (R E E' : Type*) [CommRing R] [Ring E] [Ring E'] [Algebra R E]
    [Algebra R E'] (σ : E ≃ₐ[R] E') :
    ∃ τ : E' →ₐ[R] E, (∀ y, σ (τ y) = y) ∧ ∀ x, τ (σ x) = x :=
  ⟨σ.symm.toAlgHom, σ.apply_symm_apply, σ.symm_apply_apply⟩

/-- Degenerate case of `nt-def-algebra-isomorphism`: any two zero `R`-algebras are isomorphic.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §16.1, unnumbered
(p. 424, prose).
Catalogue: nt-def-algebra-isomorphism. -/
theorem nonempty_algEquiv_of_subsingleton (R E E' : Type*) [CommRing R] [Ring E] [Ring E']
    [Algebra R E] [Algebra R E'] [Subsingleton E] [Subsingleton E'] :
    Nonempty (E ≃ₐ[R] E') := by
  let e : E ≃+* E' :=
    { toFun := fun _ => 0, invFun := fun _ => 0,
      left_inv := fun _ => Subsingleton.elim _ _, right_inv := fun _ => Subsingleton.elim _ _,
      map_mul' := fun _ _ => Subsingleton.elim _ _, map_add' := fun _ _ => Subsingleton.elim _ _ }
  exact ⟨AlgEquiv.ofRingEquiv (f := e) fun _ => Subsingleton.elim _ _⟩

/-- Exclusion case of `nt-def-algebra-isomorphism`: complex conjugation, a bijective ring
homomorphism of `ℂ` (an `ℝ`-algebra automorphism), is not a `ℂ`-algebra isomorphism of `ℂ`,
since it does not fix `algebraMap ℂ ℂ i = i`.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §16.1, unnumbered
(p. 424, prose).
Catalogue: nt-def-algebra-isomorphism. -/
theorem not_exists_algEquiv_complex_conj : ¬ ∃ σ : ℂ ≃ₐ[ℂ] ℂ, ∀ z, σ z = conj z := by
  rintro ⟨σ, hσ⟩
  have h := σ.commutes Complex.I
  rw [Algebra.algebraMap_self, RingHom.id_apply, hσ, Complex.conj_I] at h
  have h2 := congrArg Complex.im h
  norm_num only [Complex.neg_im, Complex.I_im] at h2

/-- Complex conjugation is an `ℝ`-algebra automorphism
of `ℂ` (Shoup, Example 16.9), and it is not the identity automorphism.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §16.1, unnumbered
(p. 424, prose).
Catalogue: nt-def-algebra-automorphism. -/
theorem exists_algEquiv_conj : ∃ σ : ℂ ≃ₐ[ℝ] ℂ, (∀ z, σ z = conj z) ∧ σ ≠ 1 := by
  refine ⟨Complex.conjAe, fun z => rfl, fun h => ?_⟩
  have h1 : Complex.conjAe Complex.I = Complex.I := by rw [h]; rfl
  rw [Complex.conjAe_coe, Complex.conj_I] at h1
  have h2 := congrArg Complex.im h1
  norm_num only [Complex.neg_im, Complex.I_im] at h2

/-- Degenerate case of `nt-def-algebra-automorphism`: `R` as an algebra over itself has only the
identity automorphism.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §16.1, unnumbered
(p. 424, prose).
Catalogue: nt-def-algebra-automorphism. -/
theorem subsingleton_algEquiv_self (R : Type*) [CommRing R] : Subsingleton (R ≃ₐ[R] R) :=
  ⟨fun σ τ => AlgEquiv.ext fun x => (σ.commutes x).trans (τ.commutes x).symm⟩

open Polynomial in
/-- Characterisation of `nt-def-polynomial-evaluation`: evaluation at `α` sends the indeterminate
`X` to `α` and the zero polynomial to `0`, so every `α` is a root of `0`.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §16.1, unnumbered.
Catalogue: nt-def-polynomial-evaluation. -/
theorem aeval_X_and_zero (R E : Type*) [CommRing R] [Ring E] [Algebra R E] (α : E) :
    aeval α (X : R[X]) = α ∧ aeval α (0 : R[X]) = 0 :=
  ⟨aeval_X α, map_zero _⟩

open Polynomial in
/-- Example of `nt-def-polynomial-evaluation`: `1` is a root of `X - 1 ∈ ℤ[X]` and `2` is not.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §16.1, unnumbered
(evaluation of a polynomial at an element of the ring).
Catalogue: nt-def-polynomial-evaluation. -/
theorem aeval_X_sub_one_root_nonroot :
    aeval (1 : ℤ) (X - 1 : ℤ[X]) = 0 ∧ aeval (2 : ℤ) (X - 1 : ℤ[X]) ≠ 0 := by
  simp only [map_sub, aeval_X, map_one]
  decide

end AlgebraElementarySanity
