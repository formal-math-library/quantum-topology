/-
Tests for the skein algebra of a group.
-/
import Canon.CharacterVariety.GroupSkein
import Canon.Lemmas.CharacterVariety.GroupSkein
import Canon.Lemmas.CharacterVariety.GroupSkeinCharacters

/-!
# Tests for `CharacterVariety.GroupSkeinAlgebra`

The defining relations and their first consequences (Przytycki–Sikora, Fact 2.6), the universal
property, the characters of `SL₂`-representations as homomorphisms out of the algebra, and the
computed examples: the trivial group, the infinite cyclic group (a polynomial ring, with the
Chebyshev polynomials as classes), and the group of order two (with a nilpotent class in
characteristic two).  Over `ℂ` the homomorphisms from the skein algebra to `ℂ` are exactly the
characters of the representations in `SL₂(ℂ)`, and for a finitely generated group the skein
algebra modulo its nilpotent elements is the coordinate ring of the set of characters.
-/

namespace CharacterVariety

namespace GroupSkeinAlgebra

namespace Sanity

universe u v w

open Polynomial TensorProduct

variable (R : Type u) (G : Type v) [CommRing R] [Group G]

/-- Value. The class of the neutral element is the scalar `2`. -/
theorem class_one : of R (1 : G) = 2 :=
  of_one

variable {G}

/-- Property. The product of two classes: `[g][h] = [gh] + [gh⁻¹]`. -/
theorem class_mul_class (g h : G) : of R g * of R h = of R (g * h) + of R (g * h⁻¹) :=
  of_mul_of g h

/-- Property (Fact 2.6(1)). An element and its inverse have the same class. -/
theorem class_inv (g : G) : of R g⁻¹ = of R g :=
  of_inv g

/-- Property (Fact 2.6(2)). Conjugate elements have the same class. -/
theorem class_conj (g h : G) : of R (h * g * h⁻¹) = of R g :=
  of_conj g h

/-- Property (Fact 2.6(2)). The class of a product does not depend on the order of the
factors. -/
theorem class_mul_comm (g h : G) : of R (g * h) = of R (h * g) :=
  of_mul_comm g h

/-- Property. Universal property: a function `f` on the group with values in a commutative
`R`-algebra such that `f 1 = 2` and `f g * f h = f (g h) + f (g h⁻¹)` extends in exactly one way
to an algebra homomorphism defined on the skein algebra. -/
theorem exists_unique_lift {A : Type w} [CommRing A] [Algebra R A] (f : G → A) (h1 : f 1 = 2)
    (hmul : ∀ g h, f g * f h = f (g * h) + f (g * h⁻¹)) :
    ∃! φ : GroupSkeinAlgebra R G →ₐ[R] A, ∀ g, φ (of R g) = f g :=
  ⟨lift f h1 (fun _ _ => mul_comm _ _) hmul, lift_of f h1 _ hmul,
    fun ψ hψ => algHom_ext fun g => by rw [hψ g, lift_of]⟩

/-- Property (Fact 2.6(3)). A group homomorphism induces exactly one algebra homomorphism of the
skein algebras that sends the class of `g` to the class of its image. -/
theorem exists_unique_map {H : Type w} [Group H] (f : G →* H) :
    ∃! φ : GroupSkeinAlgebra R G →ₐ[R] GroupSkeinAlgebra R H, ∀ g, φ (of R g) = of R (f g) :=
  ⟨map f, map_of f, fun ψ hψ => algHom_ext fun g => by rw [hψ g, map_of]⟩

/-- Property (Fact 2.6(3)). The homomorphism of skein algebras induced by a surjective group
homomorphism is surjective. -/
theorem surjective_of_surjective {H : Type w} [Group H] (f : G →* H) (hf : Function.Surjective f)
    (φ : GroupSkeinAlgebra R G →ₐ[R] GroupSkeinAlgebra R H)
    (hφ : ∀ g, φ (of R g) = of R (f g)) : Function.Surjective φ := by
  have h : φ = map f := algHom_ext fun g => by rw [hφ g, map_of]
  rw [h]
  exact map_surjective f hf

/-- Property (Corollary 7.2(1)). The character of a representation in `SL₂(R)` extends to an
algebra homomorphism from the skein algebra to `R`: it sends the class of `g` to the trace of the
matrix of `g`. -/
theorem exists_character_hom (ρ : G →* Matrix.SpecialLinearGroup (Fin 2) R) :
    ∃ φ : GroupSkeinAlgebra R G →ₐ[R] R,
      ∀ g, φ (of R g) = Matrix.trace (ρ g : Matrix (Fin 2) (Fin 2) R) :=
  ⟨traceHom ρ, traceHom_of ρ⟩

/-- Property (Section 7). Conversely, over `ℂ` every algebra homomorphism from the skein algebra
to `ℂ` is the character of a representation in `SL₂(ℂ)`: the complex points of the skein algebra
are the characters of the group. -/
theorem complex_point_is_character (φ : GroupSkeinAlgebra ℂ G →ₐ[ℂ] ℂ) :
    ∃ ρ : G →* Matrix.SpecialLinearGroup (Fin 2) ℂ,
      ∀ g, φ (of ℂ g) = Matrix.trace (ρ g : Matrix (Fin 2) (Fin 2) ℂ) := by
  obtain ⟨ρ, hρ⟩ := exists_rep_of_traceIdentity (fun g => φ (of ℂ g))
    (by show φ (of ℂ 1) = 2; rw [of_one, map_ofNat])
    (fun g k => by
      show φ (of ℂ (g * k)) + φ (of ℂ (g * k⁻¹)) = φ (of ℂ g) * φ (of ℂ k)
      rw [← map_add, ← of_mul_of, map_mul])
  exact ⟨ρ, fun g => (hρ g).symm⟩

/-- Property (Section 7, before Theorem 7.3). In the skein algebra over `ℂ` of a finitely
generated group an element is nilpotent exactly when it is sent to zero by the character
homomorphism of every representation in `SL₂(ℂ)`. -/
theorem nilpotent_iff_all_characters_vanish [Group.FG G] (x : GroupSkeinAlgebra ℂ G) :
    IsNilpotent x ↔ ∀ (ρ : G →* Matrix.SpecialLinearGroup (Fin 2) ℂ)
      (φ : GroupSkeinAlgebra ℂ G →ₐ[ℂ] ℂ),
      (∀ g, φ (of ℂ g) = Matrix.trace (ρ g : Matrix (Fin 2) (Fin 2) ℂ)) → φ x = 0 := by
  rw [isNilpotent_iff_forall_traceHom_eq_zero]
  constructor
  · intro h ρ φ hφ
    have hφ' : φ = traceHom (R := ℂ) ρ := algHom_ext fun g => by rw [hφ g, traceHom_of]
    rw [hφ']
    exact h ρ
  · intro h ρ
    exact h ρ (traceHom ρ) (traceHom_of ρ)

/-- Property (Section 7, before Theorem 7.3). For a finitely generated group the skein algebra
over `ℂ` modulo its nilpotent elements is the coordinate ring of the set of characters: the
class of `g` goes to the trace function `χ ↦ χ(g)`. -/
theorem quotient_nilradical_equiv_characterCoordinateRing [Group.FG G] :
    ∃ e : (GroupSkeinAlgebra ℂ G ⧸ nilradical (GroupSkeinAlgebra ℂ G)) ≃ₐ[ℂ]
        characterCoordinateRing G,
      ∀ g : G, (e (Ideal.Quotient.mk _ (of ℂ g)) : characterSet G → ℂ) = traceFunction g :=
  exists_algEquiv_groupSkeinAlgebra_quotient_nilradical

/-- Property. The classes of the group elements generate the skein algebra as an algebra. -/
theorem classes_generate :
    Algebra.adjoin R (Set.range (of R : G → GroupSkeinAlgebra R G)) = ⊤ :=
  adjoin_range_of

/-- Property (Corollary 6.4). If `a 0, …, a (n-1)` generate the group, the classes of the ordered
products `a i₁ * ⋯ * a iₖ`, `i₁ < ⋯ < iₖ`, over the non-empty sets of indices generate the skein
algebra. -/
theorem ordered_products_generate {n : ℕ} (a : Fin n → G)
    (ha : Subgroup.closure (Set.range a) = ⊤) :
    Algebra.adjoin R (Set.range fun I : {I : Finset (Fin n) // I.Nonempty} =>
      of R (((List.finRange n).filter (· ∈ I.1)).map a).prod) = ⊤ :=
  adjoin_orderedProducts_eq_top a ha

/-- Property. The skein algebra of a finitely generated group is a finitely generated algebra. -/
theorem finite_type_of_finitely_generated [Group.FG G] :
    Algebra.FiniteType R (GroupSkeinAlgebra R G) :=
  finiteType

/-- Property. As a module, the skein algebra is spanned by `1` and the classes of the group
elements. -/
theorem span_one_classes :
    Submodule.span R (insert 1 (Set.range (of R : G → GroupSkeinAlgebra R G))) = ⊤ := by
  set S := Submodule.span R (insert 1 (Set.range (of R : G → GroupSkeinAlgebra R G))) with hS
  have hof : ∀ g : G, of R g ∈ S := fun g => Submodule.subset_span (Or.inr ⟨g, rfl⟩)
  have hone : (1 : GroupSkeinAlgebra R G) ∈ S := Submodule.subset_span (Or.inl rfl)
  have hmul : ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S := by
    intro x hx y hy
    induction hx using Submodule.span_induction with
    | zero => rw [zero_mul]; exact S.zero_mem
    | add a b _ _ ha hb => rw [add_mul]; exact S.add_mem ha hb
    | smul r a _ ha => rw [smul_mul_assoc]; exact S.smul_mem r ha
    | mem a ha =>
      induction hy using Submodule.span_induction with
      | zero => rw [mul_zero]; exact S.zero_mem
      | add c d _ _ hc hd => rw [mul_add]; exact S.add_mem hc hd
      | smul r c _ hc => rw [mul_smul_comm]; exact S.smul_mem r hc
      | mem c hc =>
        rcases ha with rfl | ⟨g, rfl⟩
        · rw [one_mul]; exact Submodule.subset_span hc
        · rcases hc with rfl | ⟨h, rfl⟩
          · rw [mul_one]; exact hof g
          · rw [of_mul_of]; exact S.add_mem (hof _) (hof _)
  have hle : Algebra.adjoin R (Set.range (of R : G → GroupSkeinAlgebra R G)) ≤
      { S with
        mul_mem' := fun {x y} hx hy => hmul x hx y hy
        algebraMap_mem' := fun r => by
          rw [Algebra.algebraMap_eq_smul_one]; exact S.smul_mem r hone } :=
    Algebra.adjoin_le (by rintro _ ⟨g, rfl⟩; exact hof g)
  rw [adjoin_range_of] at hle
  exact eq_top_iff.mpr fun x _ => hle (Algebra.mem_top (R := R) (x := x))

variable (G)

/-- Property. The same algebra in commuting variables: the skein algebra is the quotient of the
polynomial ring over `R` in variables `X g`, one for each group element, by the ideal generated
by `X 1 - 2` and the `X g * X h - X (g * h) - X (g * h⁻¹)`, the class of `g` being that of
`X g`. -/
theorem polynomial_presentation :
    ∃ e : GroupSkeinAlgebra R G ≃ₐ[R] MvPolynomial G R ⧸ Ideal.span
        (insert (MvPolynomial.X 1 - 2 : MvPolynomial G R)
          (Set.range fun p : G × G =>
            MvPolynomial.X p.1 * MvPolynomial.X p.2 - MvPolynomial.X (p.1 * p.2) -
              MvPolynomial.X (p.1 * p.2⁻¹))),
      ∀ g, e (of R g) = Ideal.Quotient.mk _ (MvPolynomial.X g) :=
  ⟨equivPolyQuotient R G, equivPolyQuotient_of R G⟩

/-- Degenerate case. The skein algebra of a trivial group is the ring of scalars. -/
theorem trivial_group [Subsingleton G] :
    Function.Bijective (algebraMap R (GroupSkeinAlgebra R G)) := by
  refine ⟨?_, ?_⟩
  · have h := (traceHom (R := R) (A := R) (1 : G →* Matrix.SpecialLinearGroup (Fin 2) R)).commutes
    exact Function.LeftInverse.injective (g := traceHom (R := R) (A := R) 1) h
  · intro x
    have hx : x ∈ Algebra.adjoin R (Set.range (of R : G → GroupSkeinAlgebra R G)) := by
      rw [adjoin_range_of]; exact Algebra.mem_top
    have hle : Algebra.adjoin R (Set.range (of R : G → GroupSkeinAlgebra R G)) ≤ ⊥ := by
      refine Algebra.adjoin_le ?_
      rintro _ ⟨g, rfl⟩
      rw [Subsingleton.elim g 1, of_one]
      exact ofNat_mem (⊥ : Subalgebra R (GroupSkeinAlgebra R G)) 2
    exact Algebra.mem_bot.mp (hle hx)

/-- Property. Over a non-trivial ring of scalars the skein algebra of a group is not the zero
ring. -/
theorem nontrivial_of_nontrivial [Nontrivial R] : Nontrivial (GroupSkeinAlgebra R G) :=
  (traceHom (R := R) (A := R) (1 : G →* Matrix.SpecialLinearGroup (Fin 2) R)).toRingHom.domain_nontrivial

variable {G}

/-- Value. The class of a power `g ^ n` is the Chebyshev polynomial `C n` (the one with `C 0 = 2`,
`C 1 = X`) evaluated at the class of `g`. -/
theorem class_zpow (g : G) (n : ℤ) :
    of R (g ^ n) = aeval (of R g) (Chebyshev.C R n) :=
  of_zpow g n

/-- Example. The skein algebra of the infinite cyclic group is the polynomial ring in one
variable, the class of `n` being the Chebyshev polynomial `C n`; in particular the class of a
generator is the variable. -/
theorem integers_polynomial :
    ∃ e : GroupSkeinAlgebra R (Multiplicative ℤ) ≃ₐ[R] R[X],
      ∀ n : ℤ, e (of R (Multiplicative.ofAdd n)) = Chebyshev.C R n :=
  ⟨equivPolynomial, fun n => equivPolynomial_of (Multiplicative.ofAdd n)⟩

/-- Example. The skein algebra of the group of order two is `R[X] / (X² - 4)`, the class of the
generator being the variable. -/
theorem order_two :
    ∃ e : GroupSkeinAlgebra R (Multiplicative (ZMod 2)) ≃ₐ[R] AdjoinRoot (X ^ 2 - 4 : R[X]),
      e (of R (Multiplicative.ofAdd (1 : ZMod 2))) = AdjoinRoot.root (X ^ 2 - 4 : R[X]) :=
  ⟨equivAdjoinRootTwo R, equivAdjoinRootTwo_of_gen R⟩

/-- Non-example of a reduced ring (footnote to Theorem 3.2). Over `ℤ/2` the class of the
generator of the group of order two is a non-zero element of square zero. -/
theorem order_two_char_two_nilpotent :
    of (ZMod 2) (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 0 ∧
      of (ZMod 2) (Multiplicative.ofAdd (1 : ZMod 2)) ^ 2 = 0 :=
  ⟨of_gen_zmod_two_ne_zero, of_gen_zmod_two_sq⟩

/-- Non-example. The skein algebra of the group of order two over `ℤ/2` is not reduced. -/
theorem order_two_char_two_not_isReduced :
    ¬ IsReduced (GroupSkeinAlgebra (ZMod 2) (Multiplicative (ZMod 2))) := fun h =>
  of_gen_zmod_two_ne_zero (h.eq_zero _ ⟨2, of_gen_zmod_two_sq⟩)

/-- Property (Fact 2.6(4)). Universal coefficients: along a ring homomorphism `R → R'` the skein
algebra over `R'` is the base change of the skein algebra over `R`, classes corresponding to
classes. -/
theorem base_change (G : Type v) [Group G] (R' : Type w) [CommRing R'] [Algebra R R'] :
    ∃ e : GroupSkeinAlgebra R' G ≃ₐ[R'] R' ⊗[R] GroupSkeinAlgebra R G,
      ∀ g, e (of R' g) = 1 ⊗ₜ[R] of R g :=
  ⟨baseChangeEquiv R G R', baseChangeEquiv_of R G R'⟩

/-- Non-example. Taking classes is not multiplicative: in the skein algebra of `ℤ` over `ℤ` the
square of the class of `1` is not the class of `2`. -/
theorem class_not_multiplicative :
    of ℤ (Multiplicative.ofAdd (1 : ℤ)) * of ℤ (Multiplicative.ofAdd (1 : ℤ)) ≠
      of ℤ (Multiplicative.ofAdd (1 : ℤ) * Multiplicative.ofAdd (1 : ℤ)) := by
  intro h
  have h' := congrArg (equivPolynomial (R := ℤ)) h
  rw [map_mul, equivPolynomial_of, equivPolynomial_of, ← ofAdd_add] at h'
  simp only [toAdd_ofAdd] at h'
  have h2 : (1 : ℤ) + 1 = 2 := rfl
  rw [h2, Chebyshev.C_one, Chebyshev.C_two] at h'
  have h3 := congrArg (Polynomial.eval (0 : ℤ)) h'
  simp at h3

/-- Value. In the skein algebra of `ℤ` over `ℤ` the classes of `1` and `2` differ. -/
theorem class_one_ne_class_two :
    of ℤ (Multiplicative.ofAdd (1 : ℤ)) ≠ of ℤ (Multiplicative.ofAdd (2 : ℤ)) := by
  intro h
  have h' := congrArg (equivPolynomial (R := ℤ)) h
  rw [equivPolynomial_of, equivPolynomial_of] at h'
  simp only [toAdd_ofAdd] at h'
  rw [Chebyshev.C_one, Chebyshev.C_two] at h'
  have h3 := congrArg (Polynomial.eval (0 : ℤ)) h'
  simp at h3

end Sanity

end GroupSkeinAlgebra

end CharacterVariety
