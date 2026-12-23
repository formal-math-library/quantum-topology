import Canon.MatrixFactorization.Ext
import Canon.MatrixFactorization.Hmf

/-!
# The category `H'_{I,s}` of `Ext` classes up to sign

Khovanov and Rozansky attach to a surface between two one-manifolds with boundary `(I, s)` a map
of factorizations that is defined only up to sign and that shifts the parity and the degree.  It
is a morphism of the category `H'_{I,s}`: the objects are those of `hmf_w` for the potential
`w = w(I, s) = ∑ s(i) xᵢⁿ⁺¹`, the graded factorizations of `w` with finite-dimensional cohomology,
and the morphisms are the classes of the `Ext` groups of the underlying factorizations, a class
being identified with its negative.

## Main definitions

* `KhovanovRozansky.signedPotential`: the potential `w(I, s)`.
* `KhovanovRozansky.ExtUpToSign`: the type of the objects of `H'_{I,s}`, those of `hmf_w`.
* `KhovanovRozansky.extUpToSignCategory`: the category `H'_{I,s}`.
-/

open CategoryTheory MatrixFactorization

namespace KhovanovRozansky

variable {I : Type} [Fintype I]

/-- The potential `w(I, s) = ∑ s(i) xᵢⁿ⁺¹` of a finite set `I` with an orientation map `s`, a
polynomial with rational coefficients in variables `xᵢ`, one for every element `i` of `I`. -/
noncomputable def signedPotential (n : ℕ) (s : I → ℤˣ) : MvPolynomial I ℚ :=
  ∑ i, ((s i : ℤ) : MvPolynomial I ℚ) * MvPolynomial.X i ^ (n + 1)

/-- The type of the objects of `H'_{I,s}`: the objects of the category `hmf_w` of the potential
`w = w(I, s)` in the variables `xᵢ` of degree `2`, under a second name, which carries the category
structure `extUpToSignCategory`. -/
def ExtUpToSign (n : ℕ) (s : I → ℤˣ) : Type 1 :=
  hmf I n (signedPotential n s) fun _ => 2

/-- The graded factorization of `w(I, s)` that an object of `H'_{I,s}` is. -/
noncomputable def ExtUpToSign.fac {n : ℕ} {s : I → ℤˣ} (M : ExtUpToSign n s) :
    GradedFactorization I n (signedPotential n s) :=
  M.obj.as.fac

/-- The relation on the group `Ext(M, N)` that identifies every class `f` with `-f`. -/
def extSignSetoid {n : ℕ} {w : MvPolynomial I ℚ} (M N : GradedFactorization I n w) :
    Setoid (GradedFactorization.Ext M N) where
  r a b := a = b ∨ a = -b
  iseqv :=
    ⟨fun _ => Or.inl rfl,
      fun h => h.elim (fun e => Or.inl e.symm) fun e => Or.inr (by rw [e, neg_neg]),
      fun h h' => by
        rcases h with rfl | rfl <;> rcases h' with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact Or.inr rfl
        · exact Or.inl (neg_neg _)⟩

/-- The category `H'_{I,s}` of Khovanov and Rozansky, for a finite set `I` with an orientation map
`s : I → {1, -1}`.  Its objects are the objects of `hmf_w` for the potential
`w = w(I, s) = ∑ s(i) xᵢⁿ⁺¹`: the graded factorizations of `w` with finite-dimensional cohomology.
A morphism from `M₀` to `M₁` is an element of the group `Ext(M₀, M₁)` of the underlying
factorizations, with the gradings by degree forgotten, taken up to sign: an element of the
quotient of `Ext(M₀, M₁)` in which every class `f` is identified with `-f`.  Composition is induced
by the composition of `Ext` classes, and the identity of `M` is the class of the identity map.

See more: khovanov-rozansky-matrix-factorizations-i p.97
See more: khovanov-rozansky-matrix-factorizations-i p.97
Convention: `Ext(M₀, M₁)` is the cohomology of the 2-periodic complex of all linear maps `M₀ → M₁` with the differential `f ↦ d f - (-1)^{|f|} f d`, so that `Ext⁰ = Hom_HMF(M₀, M₁)`, `Ext¹ = Hom_HMF(M₀, M₁⟨1⟩)` and composition of maps induces that of classes; `s` need not be balanced and `n = 0` is allowed; the structure is given on `ExtUpToSign n s`, a second name of the type of the objects of `hmf_w`, and is not declared an instance.
-/
@[instance_reducible]
noncomputable def extUpToSignCategory (n : ℕ) (s : I → ℤˣ) : Category.{0} (ExtUpToSign n s) where
  Hom M N := Quotient (extSignSetoid M.fac N.fac)
  id M := Quotient.mk _ (GradedFactorization.Ext.id M.fac)
  comp := Quotient.map₂ GradedFactorization.Ext.comp (by
    rintro a a' (rfl | rfl) b b' (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (GradedFactorization.Ext.comp_neg _ _)
    · exact Or.inr (GradedFactorization.Ext.neg_comp _ _)
    · exact Or.inl (by
        rw [GradedFactorization.Ext.neg_comp, GradedFactorization.Ext.comp_neg, neg_neg]))
  id_comp := by
    rintro M N ⟨a⟩
    exact congrArg (Quotient.mk _) (GradedFactorization.Ext.id_comp a)
  comp_id := by
    rintro M N ⟨a⟩
    exact congrArg (Quotient.mk _) (GradedFactorization.Ext.comp_id a)
  assoc := by
    rintro M N P Q ⟨a⟩ ⟨b⟩ ⟨c⟩
    exact congrArg (Quotient.mk _) (GradedFactorization.Ext.comp_assoc a b c)

end KhovanovRozansky
