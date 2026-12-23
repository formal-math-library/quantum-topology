import Canon.ClassicalLanglands.DeRhamCohomology
import Canon.Lemmas.LanglandsStatement.NaturalDuality
import Mathlib.LinearAlgebra.Dimension.ErdosKaplansky

/-!
# Poincaré duality for the dimensions of de Rham cohomology

Let `O` be an object of an abelian category linear over a field with a natural bijection
`Hom(O, M) ≅ Hom(M, O⟦N⟧)^*` in the derived category on a class containing the shifts of `O`.
Then `Ext^i(O, O)` is the dual of `Ext^(N - i)(O, O)` and conversely, which forces both to be
finite-dimensional, of the same dimension, and nothing lives above degree `N`. For the structure
sheaf of a smooth proper scheme this is the point clause of `f_!` along ind-proper maps.

## Main results

* `LanglandsStatement.finrank_ext_self_eq_of_natBijective`: finiteness and symmetry.
* `DerivedGeometry.deRhamCohomology_symmetric_of_natBijective`: for de Rham cohomology.
-/

noncomputable section

open CategoryTheory Abelian DerivedCategory AlgebraicGeometry

universe w v u₀ u

/-- Two spaces each isomorphic to the dual of the other are finite-dimensional of one dimension. -/
theorem Module.finite_and_finrank_eq_of_dual_equiv {k V W : Type u} [Field k] [AddCommGroup V]
    [Module k V] [AddCommGroup W] [Module k W] (e : V ≃ₗ[k] Module.Dual k W)
    (e' : W ≃ₗ[k] Module.Dual k V) :
    Module.Finite k V ∧ Module.Finite k W ∧ Module.finrank k V = Module.finrank k W := by
  have hW : Module.Finite k W := by
    by_contra h
    have hW : Cardinal.aleph0 ≤ Module.rank k W := not_lt.1 fun h' =>
      h (Module.rank_lt_aleph0_iff.1 h')
    have h₁ : Module.rank k W < Module.rank k V := (rank_lt_rank_dual hW).trans_eq e.rank_eq.symm
    exact lt_irrefl _ (h₁.trans ((rank_lt_rank_dual (hW.trans h₁.le)).trans_eq e'.rank_eq.symm))
  exact ⟨Module.Finite.equiv e.symm, hW,
    e.finrank_eq.trans Subspace.dual_finrank_eq⟩

namespace LanglandsStatement

variable {k : Type u} [Field k] {C : Type u₀} [Category.{v} C] [Abelian C] [Linear k C]
  [HasExt.{u} C] [HasDerivedCategory.{w} C] (O : C) (N : ℕ)
  {P : ObjectProperty (DerivedCategory C)} (hO : P ((singleFunctor C 0).obj O))
  (hP : ∀ a : ℤ, P (((singleFunctor C 0).obj O)⟦a⟧))
  (Φ : ∀ M, ((singleFunctor C 0).obj O ⟶ M) →
    Module.Dual k (M ⟶ ((singleFunctor C 0).obj O)⟦(N : ℤ)⟧))
  (hbij : ∀ M, P M → Function.Bijective (Φ M))
  (hnat : ∀ ⦃M M'⦄, P M → P M' → ∀ (x : (singleFunctor C 0).obj O ⟶ M) (f : M ⟶ M')
    (y : M' ⟶ ((singleFunctor C 0).obj O)⟦(N : ℤ)⟧), Φ M' (x ≫ f) y = Φ M x (f ≫ y))

include hO hP hbij hnat in
/-- Under a natural duality the self-extensions of `O` are finite-dimensional, with the same
dimensions in degrees of sum `N`. -/
theorem finrank_ext_self_eq_of_natBijective {i j : ℕ} (h : i + j = N) :
    Module.Finite k (Ext O O i) ∧
      Module.finrank k (Ext O O i) = Module.finrank k (Ext O O j) := by
  obtain ⟨τ, hτ⟩ := bijective_ext_comp_of_natBijective O N hO Φ hbij hnat
  let e (a b : ℕ) (hab : a + b = N) : Ext O O a ≃ₗ[k] Module.Dual k (Ext O O b) :=
    LinearEquiv.ofBijective ((yonedaMap k O N O a b hab).compr₂ τ) (hτ O hP a b hab)
  obtain ⟨h₁, -, h₂⟩ :=
    Module.finite_and_finrank_eq_of_dual_equiv (e i j h) (e j i (by omega))
  exact ⟨h₁, h₂⟩

end LanglandsStatement

namespace DerivedGeometry

attribute [local instance] ClassicalLanglands.hasExt_differentialOperatorSheaf

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- A natural duality of degree `2 * d` on the derived category of `D_X`-modules makes the de Rham
cohomology of `O_X` finite-dimensional and symmetric about `d`, with nothing above `2 * d`. -/
theorem deRhamCohomology_symmetric_of_natBijective (d : ℕ)
    {P : ObjectProperty (DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X)))}
    (hO : P ((singleFunctor _ 0).obj (structureModule X)))
    (hP : ∀ a : ℤ, P (((singleFunctor _ 0).obj (structureModule X))⟦a⟧))
    (Φ : ∀ M, ((singleFunctor _ 0).obj (structureModule X) ⟶ M) → Module.Dual k
      (M ⟶ ((singleFunctor _ 0).obj (structureModule X))⟦((2 * d : ℕ) : ℤ)⟧))
    (hbij : ∀ M, P M → Function.Bijective (Φ M))
    (hnat : ∀ ⦃M M'⦄, P M → P M' → ∀ (x : (singleFunctor _ 0).obj (structureModule X) ⟶ M)
      (f : M ⟶ M') (y : M' ⟶ ((singleFunctor _ 0).obj (structureModule X))⟦((2 * d : ℕ) : ℤ)⟧),
      Φ M' (x ≫ f) y = Φ M x (f ≫ y)) :
    (∀ m, 2 * d < m → Subsingleton ((ClassicalLanglands.deRhamCohomology X m).obj
        (DModule.structureSheaf X).obj)) ∧
      ∀ i j, i + j = 2 * d →
        Module.Finite k ((ClassicalLanglands.deRhamCohomology X i).obj
          (DModule.structureSheaf X).obj) ∧
        Module.finrank k ((ClassicalLanglands.deRhamCohomology X i).obj
            (DModule.structureSheaf X).obj) =
          Module.finrank k ((ClassicalLanglands.deRhamCohomology X j).obj
            (DModule.structureSheaf X).obj) :=
  ⟨fun _ hm => (LanglandsStatement.subsingleton_ext_of_natBijective _ _ Φ hbij _ hP hm).1,
    fun _ _ h => LanglandsStatement.finrank_ext_self_eq_of_natBijective _ _ hO hP Φ hbij hnat h⟩

end DerivedGeometry

end
