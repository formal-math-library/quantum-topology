import Canon.LambdaLattice.Associated
import Canon.TensorCat.UnitaryModule
import Canon.Lemmas.LambdaLattice.Associated.Basic
import Canon.Lemmas.LambdaLattice.Associated.Isomorphic
import Canon.Lemmas.LambdaLattice.Associated.ModuleNatural
import Canon.Lemmas.LambdaLattice.Associated.NonExamples
import Canon.Lemmas.LambdaLattice.Associated.RowZero
import Canon.Lemmas.LambdaLattice.Associated.Standard
import Canon.Lemmas.LambdaLattice.Associated.Tensor
import Canon.Lemmas.LambdaLattice.Associated.UnitaryIso
import Canon.Lemmas.TensorCat.Stability.Tower
import Canon.Lemmas.TensorCat.StrongFrobenius.Regular
import Canon.Lemmas.TensorCat.VecG.DegreeScalar

/-!
# Tests for the λ-lattice associated with an object of a module category

The example: in the matrix model of finite-dimensional Hilbert spaces, a unitary fusion category
which is an indecomposable unitary module category over itself, the λ-lattice associated with
`ℂⁿ` and the solution `R̄ = R : 1 ↦ ∑ eₐ ⊗ eₐ` of the conjugate equations is the tensor
λ-lattice of modulus `n`, the lattice of the algebras of intervals of sites in the infinite
tensor power of `M_n(ℂ)`.

What is not associated: a λ-lattice associated with `ℂⁿ` has modulus `n`, so the tensor
λ-lattice of modulus `3` is not associated with `ℂ²`; the Temperley-Lieb-Jones lattice of
modulus `n ≥ 2`, whose algebra `A 0 1` is `ℂ`, is not associated with `ℂⁿ`; and the solution
`(2 R̄, R / 2)` of the conjugate equations for `ℂ²`, which is not standard, has no associated
λ-lattice at all.

Properties: the modulus is `R̄† ∘ R̄ = R† ∘ R`; the functor `m ↦ m ⊗ X̄` is a dagger functor; an
associated λ-lattice is standard; it is unique up to isomorphism, and a λ-lattice isomorphic to
an associated one is associated; it does not depend on the choice of the dual and of the
solution, up to a unitary; its algebra `A 0 j` is a copy of the endomorphism algebra of
`X^(j)`; and the existence of an associated λ-lattice forces the endomorphisms of the unit
object of `C` to be scalars, `X` not to be zero and the module endomorphisms of the identity
functor of `M` to be scalars at `X`.

Module naturality: in the matrix model every natural transformation of the products of factors
commutes with their module structures, so a second category is used. The `ℤ/2`-graded vector
spaces form a unitary fusion category, an indecomposable unitary module category over itself;
for `X = 𝟙 ⊕ g` the endomorphisms `1 ⊗ f` of `X^(1)`, for `f` an endomorphism of the empty
product, are the scalars, as the algebra `A 1 1` of a λ-lattice must be, although the identity
functor has a natural endomorphism, the sign of the degree, which is not a scalar at `X^(1)`.
The λ-lattice depends on the category: the tensor λ-lattice of modulus `2`, associated with
`ℂ²` over the Hilbert spaces, is not associated with `𝟙 ⊕ g`.
-/

namespace LambdaLattice.AssociatedSanity

open TensorCat TensorCat.MatHilb CategoryTheory MonoidalCategory MonoidalLeftAction
  DaggerCategory Module

universe v u

variable {𝔄 𝔅 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅]
  {L : LambdaLattice 𝔄} {L' : LambdaLattice 𝔅} {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear ℂ C] [MonoidalCategory C] [DaggerCategory C] {M : Type u} [Category.{v} M]
  [Preadditive M] [Linear ℂ M] [MonoidalLeftAction C M] [DaggerCategory M] {X : M}
  {conj : M ⥤ C} [conj.LeftLinear C] {rbar : 𝟭 C ⟶ actionRight C X ⋙ conj}
  {r : 𝟭 M ⟶ conj ⋙ actionRight C X}

/-! ### The λ-lattice of `ℂⁿ` -/

/-- The matrix model of finite-dimensional Hilbert spaces is an indecomposable unitary module
category over itself, the object `ℂⁿ` (`n ≥ 1`) is not zero, and the λ-lattice associated with
it, for the dual `ℂⁿ` and the solution `R̄ = R : 1 ↦ ∑ eₐ ⊗ eₐ`, is the tensor λ-lattice of
modulus `n`. -/
theorem isAssociated_tensorLattice (n : ℕ) [NeZero n] :
    IsUnitaryModuleCategory MatHilb MatHilb ∧ IsIndecomposableAction MatHilb MatHilb ∧
      ¬ Limits.IsZero (std n) ∧
      (tensorLattice n).IsAssociated (std n) (selfConj MatHilb (std n)) (selfCup (coev n))
        (selfCap (coev n)) :=
  ⟨isUnitaryModuleCategory_regular, isIndecomposableAction_regular ℂ MatHilb,
    (LambdaLattice.isAssociated_tensorLattice n).not_isZero,
    LambdaLattice.isAssociated_tensorLattice n⟩

/-- The λ-lattice associated with `ℂ²` is the tensor λ-lattice of modulus `2`. -/
theorem isAssociated_tensorLattice_two :
    (tensorLattice 2).IsAssociated (std 2) (selfConj MatHilb (std 2)) (selfCup (coev 2))
      (selfCap (coev 2)) :=
  LambdaLattice.isAssociated_tensorLattice 2

/-! ### Lattices that are not associated -/

/-- A λ-lattice associated with `ℂⁿ` and the solution `R̄ = R : 1 ↦ ∑ eₐ ⊗ eₐ` has modulus
`n`: the modulus is the dimension `R̄† ∘ R̄` of the object. -/
theorem modulus_eq_natCast_of_isAssociated (n : ℕ) [NeZero n] (L : LambdaLattice 𝔄)
    (h : L.IsAssociated (std n) (selfConj MatHilb (std n)) (selfCup (coev n))
      (selfCap (coev n))) : L.modulus = n :=
  LambdaLattice.modulus_eq_natCast_of_isAssociated n L h

/-- The tensor λ-lattice of modulus `3` is not associated with `ℂ²`. -/
theorem not_isAssociated_tensorLattice_three :
    ¬ (tensorLattice 3).IsAssociated (std 2) (selfConj MatHilb (std 2)) (selfCup (coev 2))
      (selfCap (coev 2)) := by
  intro h
  have h1 : ((3 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) :=
    LambdaLattice.modulus_eq_natCast_of_isAssociated 2 (tensorLattice 3) h
  norm_num at h1

/-- For `n ≥ 2` the Temperley-Lieb-Jones lattice of modulus `n` is not associated with `ℂⁿ`,
although its modulus is the dimension of `ℂⁿ`: its algebra `A 0 1` consists of the scalars,
and `ℂⁿ` has endomorphisms that are not scalars. -/
theorem not_isAssociated_temperleyLieb (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    ¬ (temperleyLieb n).IsAssociated (std n) (selfConj MatHilb (std n)) (selfCup (coev n))
      (selfCap (coev n)) :=
  LambdaLattice.not_isAssociated_temperleyLieb n hn

/-- The two conjugate equations for morphisms `rbar` and `r` from the unit object to `ℂ² ⊗ ℂ²`,
the object `ℂ²` being its own dual: `(R̄† ⊗ 1) ∘ (1 ⊗ R) = 1` and `(R† ⊗ 1) ∘ (1 ⊗ R̄) = 1`. -/
def SolvesConjugateEquations (rbar r : 𝟙_ MatHilb ⟶ std 2 ⊗ std 2) : Prop :=
  (ρ_ (std 2)).inv ≫ std 2 ◁ r ≫ (α_ (std 2) (std 2) (std 2)).inv ≫
      dagger rbar ▷ std 2 ≫ (λ_ (std 2)).hom = 𝟙 (std 2) ∧
    (ρ_ (std 2)).inv ≫ std 2 ◁ rbar ≫ (α_ (std 2) (std 2) (std 2)).inv ≫
      dagger r ▷ std 2 ≫ (λ_ (std 2)).hom = 𝟙 (std 2)

/-- No λ-lattice is associated with `ℂ²` and the morphisms `2 R̄` and `R / 2`, although they
satisfy the two conjugate equations: the solution is not standard, `(2 R̄)† ∘ (2 R̄)` being `8`
and `(R / 2)† ∘ (R / 2)` being `1 / 2`. -/
theorem not_isAssociated_smul_coev (L : LambdaLattice 𝔄) :
    ¬ L.IsAssociated (std 2) (selfConj MatHilb (std 2)) (selfCup ((2 : ℂ) • coev 2))
        (selfCap ((2 : ℂ)⁻¹ • coev 2)) ∧
      SolvesConjugateEquations ((2 : ℂ) • coev 2) ((2 : ℂ)⁻¹ • coev 2) :=
  ⟨LambdaLattice.not_isAssociated_smul_coev L, And.intro smul_coev_zigzag smul_coev_zigzag'⟩

/-! ### The solution of the conjugate equations -/

/-- The modulus of an associated λ-lattice is the dimension of `X`: both `R̄† ∘ R̄` and
`R† ∘ R` are the modulus. -/
theorem cup_comp_dagger_and_cap_comp_dagger (h : L.IsAssociated X conj rbar r) :
    (∀ c : C, rbar.app c ≫ dagger (rbar.app c) = (L.modulus : ℂ) • 𝟙 c) ∧
      ∀ m : M, r.app m ≫ dagger (r.app m) = (L.modulus : ℂ) • 𝟙 m :=
  ⟨h.cup_comp_dagger, h.cap_comp_dagger⟩

/-- The functor `m ↦ m ⊗ X̄` of an associated λ-lattice is a dagger functor. -/
theorem isDaggerFunctor_of_isAssociated (h : L.IsAssociated X conj rbar r) :
    IsDaggerFunctor conj :=
  fun m m' f => h.1.1 m m' f

/-! ### The lattice -/

/-- A λ-lattice associated with `(C, M, X)` is standard. -/
theorem isStandard_of_isAssociated (h : L.IsAssociated X conj rbar r) : L.IsStandard :=
  h.isStandard

/-- The λ-lattice associated with `(C, M, X)`, a dual and a solution is unique up to
isomorphism. -/
theorem isomorphic_of_isAssociated (h : L.IsAssociated X conj rbar r)
    (h' : L'.IsAssociated X conj rbar r) : L.Isomorphic L' :=
  h.isomorphic h'

/-- A λ-lattice isomorphic to one associated with `(C, M, X)` is associated with it. -/
theorem isAssociated_of_isomorphic (h : L.IsAssociated X conj rbar r) (hi : L.Isomorphic L') :
    L'.IsAssociated X conj rbar r :=
  h.of_isomorphic hi

/-- The isomorphism `u` of functors is a unitary isomorphism of module functors: its
components are unitary, and it commutes with the module structures of the two functors. -/
def IsUnitaryModuleIso {conj' : M ⥤ C} [conj'.LeftLinear C] (u : conj ≅ conj') : Prop :=
  (∀ m : M, dagger (u.hom.app m) = u.inv.app m) ∧
    ∀ (c : C) (m : M), Functor.LaxLeftLinear.μₗ conj c m ≫ u.hom.app (c ⊙ₗ m) =
      c ◁ u.hom.app m ≫ Functor.LaxLeftLinear.μₗ conj' c m

/-- The λ-lattice associated with `(C, M, X)` does not depend on the choice of the dual and of
the standard solution, which are unique up to a unitary: for a unitary fusion category `C` and
a unitary module category `M`, a λ-lattice associated with `X`, the dual `conj` and the
solution `rbar`, `r` is associated with `X`, any dual `conj'` with a unitary isomorphism
`u : conj ≅ conj'` of module functors, and the solution `(1 ⊗ u) ∘ R̄`, `(u ⊗ 1) ∘ R`. -/
theorem isAssociated_of_unitary_iso [IsFusion ℂ C] [IsUnitaryFusion C]
    [IsUnitaryModuleCategory C M] (h : L.IsAssociated X conj rbar r) {conj' : M ⥤ C}
    [conj'.LeftLinear C] (u : conj ≅ conj') (hu : IsUnitaryModuleIso u) :
    L.IsAssociated X conj' (rbar ≫ Functor.whiskerLeft (actionRight C X) u.hom)
      (r ≫ Functor.whiskerRight u.hom (actionRight C X)) :=
  h.of_unitary_iso u hu.1 hu.2

/-- The solution of the conjugate equations may be multiplied by a phase: the tensor λ-lattice
of modulus `n` is also associated with `ℂⁿ` and the solution `ζ R̄`, `ζ R`, for every complex
number `ζ` with `ζ̄ ζ = 1`, while the pair `2 R̄`, `R / 2` has no associated λ-lattice. -/
theorem isAssociated_tensorLattice_smul (n : ℕ) [NeZero n] {ζ : ℂ}
    (hζ : starRingEnd ℂ ζ * ζ = 1) :
    (tensorLattice n).IsAssociated (std n) (selfConj MatHilb (std n)) (ζ • selfCup (coev n))
      (ζ • selfCap (coev n)) := by
  obtain ⟨h, -, -, h'⟩ := isAssociated_tensorLattice n
  exact h'.smul_of_conj_mul_self hζ

/-- The algebra `A 0 j` of a λ-lattice associated with `(C, M, X)` is a copy of the whole
endomorphism algebra of the alternating product `X^(j)`, and has its dimension. -/
theorem nonempty_algEquiv_alg_zero (h : L.IsAssociated X conj rbar r) (j : ℕ) :
    Nonempty (End (altObj C X conj j) ≃ₐ[ℂ] L.alg 0 j) ∧
      finrank ℂ (L.alg 0 j) = finrank ℂ (End (altObj C X conj j)) :=
  ⟨h.nonempty_algEquiv_alg_zero j, h.finrank_alg_zero j⟩

/-! ### What the existence of an associated λ-lattice forces -/

/-- When some λ-lattice is associated with `(C, M, X)`, the endomorphisms of the unit object of
`C` are scalars, as for a fusion category, and the identity of the unit object is not zero. -/
theorem exists_eq_smul_id_of_isAssociated (h : L.IsAssociated X conj rbar r) :
    (∀ f : End (𝟙_ C), ∃ t : ℂ, f = t • 𝟙 (𝟙_ C)) ∧ 𝟙 (𝟙_ C) ≠ 0 :=
  ⟨h.exists_eq_smul_id, h.id_tensorUnit_ne_zero⟩

/-- When some λ-lattice is associated with `(C, M, X)`, the object `X` is not a zero object. -/
theorem not_isZero_of_isAssociated (h : L.IsAssociated X conj rbar r) : ¬ Limits.IsZero X :=
  h.not_isZero

/-- When some λ-lattice is associated with `(C, M, X)`, every module endomorphism of the
identity functor of `M` is a scalar at the object `𝟙 ⊙ X`, as for an indecomposable module
category. -/
theorem exists_app_eq_smul_id_of_isAssociated (h : L.IsAssociated X conj rbar r)
    (η : 𝟭 M ⟶ 𝟭 M) (hη : ∀ (c : C) (m : M), c ⊴ₗ η.app m = η.app (c ⊙ₗ m)) :
    ∃ t : ℂ, η.app (𝟙_ C ⊙ₗ X) = t • 𝟙 (𝟙_ C ⊙ₗ X) :=
  h.exists_app_eq_smul_id η hη

/-! ### Module naturality -/

/-- Over the `ℤ/2`-graded vector spaces, an indecomposable unitary module category over
themselves, take `X = 𝟙 ⊕ g`. The endomorphisms `1 ⊗ f` of `X^(1)`, for `f` an endomorphism of
the empty product, are the scalars: the natural endomorphisms of the identity functor that
commute with the action are the scalars. The identity functor has a natural endomorphism that is
not a scalar at `X^(1)`, the sign of the degree, which does not commute with the action. And the
tensor λ-lattice of modulus `2`, the λ-lattice of `ℂ²` over the Hilbert spaces, is not
associated with `X`, whatever the solution: the endomorphisms of `X` are diagonal matrices. -/
theorem altTailEnd_signGraded_and_not_isAssociated :
    (IsUnitaryModuleCategory SignGraded SignGraded ∧
        IsIndecomposableAction SignGraded SignGraded) ∧
      altTailEnd SignGraded SignGraded.unitPlusSign
          (selfConj SignGraded SignGraded.unitPlusSign) 1 0 = Set.range (fun t : ℂ => t • 𝟙 _) ∧
      (∃ η : 𝟭 SignGraded ⟶ 𝟭 SignGraded, ∀ t : ℂ,
        η.app (altObj SignGraded SignGraded.unitPlusSign
          (selfConj SignGraded SignGraded.unitPlusSign) 1) ≠
        t • 𝟙 (altObj SignGraded SignGraded.unitPlusSign
          (selfConj SignGraded SignGraded.unitPlusSign) 1)) ∧
      ∀ rbar r, ¬ (tensorLattice 2).IsAssociated SignGraded.unitPlusSign
        (selfConj SignGraded SignGraded.unitPlusSign) rbar r :=
  ⟨⟨isUnitaryModuleCategory_regular, isIndecomposableAction_regular ℂ SignGraded⟩,
    altTailEnd_one_zero_self VecG.exists_eq_smul_id_tensorUnit _ _,
    ⟨SignGraded.signScalar, SignGraded.signScalar_app_ne_smul_id⟩,
    LambdaLattice.not_isAssociated_tensorLattice_signGraded⟩

end LambdaLattice.AssociatedSanity
