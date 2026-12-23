import Canon.AlgebraicTopology.CofibrationCategory.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.Algebra.Homology.ModelCategory.Injective
import Mathlib.AlgebraicTopology.ModelCategory.Instances
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
import Mathlib.CategoryTheory.Limits.Shapes.FunctorToTypes

universe v u

open CategoryTheory Limits HomotopicalAlgebra Opposite
open scoped CochainComplex.Plus.modelCategoryQuillen Simplicial

namespace HT.Witnesses.AlgebraicTopology.CofibrationCategory.Basic

section ModelCategory

variable (C : Type u) [Category.{v} C] [ModelCategory C]

/-- A model category is a cofibration category. -/
theorem cofibrationCategory_of_modelCategory : CofibrationCategory C where
  isMultiplicative_weakEquivalences := inferInstance
  twoOutOfThree := inferInstance
  isMultiplicative_cofibrations := inferInstance
  hasPushout _ _ _ _ _ _ := inferInstance
  cofibrations_inr sq _ _ _ hi := (cofibrations C).of_isPushout sq.flip hi
  weakEquivalences_inr sq _ _ _ hi := ((trivialCofibrations C).of_isPushout sq.flip hi).2
  factorization f _ :=
    let h := MorphismProperty.factorizationData (cofibrations C) (trivialFibrations C) f
    ⟨h.Z, h.i, h.p, h.hi, h.hp.2, h.fac⟩

variable {C}

/-- In a model category, if the map `p : Z ⟶ ⊤_ C` to the terminal object is a fibration (so
`Z` is fibrant), then maps into `Z` extend along trivial (acyclic) cofibrations. -/
theorem hasTrivialCofibrationExtensions_of_fibration {Z : C} (p : Z ⟶ ⊤_ C)
    (hp : fibrations C p) : HasTrivialCofibrationExtensions Z := fun X Y j hj f ↦ by
  have : Cofibration j := (mem_trivialCofibrations_iff j).1 hj |>.1
  have : WeakEquivalence j := (mem_trivialCofibrations_iff j).1 hj |>.2
  have : Fibration p := (fibration_iff p).2 hp
  have sq : CommSq f j p (terminal.from Y) := ⟨terminal.hom_ext _ _⟩
  exact ⟨sq.lift, sq.fac_left⟩

variable (C)

/-- In a model category, every object has an acyclic cofibration to a fibrant object, which may be
taken to be the identity when the object is already fibrant. -/
theorem exists_fibrantReplacement_data (Y : C) :
    ∃ (Z : C) (ι : Y ⟶ Z), trivialCofibrations C ι ∧ HasTrivialCofibrationExtensions Z ∧
      (HasTrivialCofibrationExtensions Y → ∃ h : Z = Y, ι ≫ eqToHom h = 𝟙 Y) := by
  by_cases hY : HasTrivialCofibrationExtensions Y
  · refine ⟨Y, 𝟙 Y, ⟨?_, ?_⟩, hY, fun _ ↦ ⟨rfl, by simp⟩⟩
    · exact (cofibrations C).id_mem Y
    · exact (weakEquivalences C).id_mem Y
  · let h := MorphismProperty.factorizationData (trivialCofibrations C) (fibrations C)
      (terminal.from Y)
    exact ⟨h.Z, h.i, h.hi, hasTrivialCofibrationExtensions_of_fibration h.p h.hp,
      fun h' ↦ (hY h').elim⟩

/-- In a model category, a fibrant replacement exists. -/
theorem nonempty_fibrantReplacement_of_modelCategory : Nonempty (FibrantReplacement C) :=
  ⟨{ obj := fun Y ↦ (exists_fibrantReplacement_data C Y).choose
     ι := fun Y ↦ (exists_fibrantReplacement_data C Y).choose_spec.choose
     trivialCofibrations_ι := fun Y ↦
       (exists_fibrantReplacement_data C Y).choose_spec.choose_spec.1
     hasTrivialCofibrationExtensions_obj := fun Y ↦
       (exists_fibrantReplacement_data C Y).choose_spec.choose_spec.2.1
     obj_eq := fun Y hY ↦
       ((exists_fibrantReplacement_data C Y).choose_spec.choose_spec.2.2 hY).choose
     ι_eq := fun Y hY ↦
       ((exists_fibrantReplacement_data C Y).choose_spec.choose_spec.2.2 hY).choose_spec }⟩

end ModelCategory

/-- Bounded below cochain complexes of `ℤ`-modules, with the monomorphisms as cofibrations and
the quasi-isomorphisms as weak equivalences (Quillen's injective model structure), form a
cofibration category.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 7.4.12.
See more: Rădulescu-Banu, Cofibrations in Homotopy Theory, arXiv:math/0610009, Theorem 3.2.4;
Definition 1.1.1; The mathlib Community, Mathlib.Algebra.Homology.ModelCategory.Injective; Goerss
and Schemmerhorn, Model Categories and Simplicial Methods, arXiv:math/0609537, Example 1.6.
Catalogue: ht-def-cofibration-category. -/
theorem cofibrationCategory_cochainPlusInt :
    CofibrationCategory (CochainComplex.Plus (ModuleCat.{0} ℤ)) :=
  cofibrationCategory_of_modelCategory _

/-- Bounded below cochain complexes of `ℤ`-modules with Quillen's injective model structure have
a chosen fibrant replacement: an injective resolution `Y ⟶ ωY` (a quasi-isomorphic monomorphism
into a complex of injectives), the identity when `Y` is already fibrant.
See more: Schwede, Symmetric spectra, Ch. IV §1, p. 392; The mathlib Community,
Mathlib.Algebra.Homology.ModelCategory.Injective, module docstring and instance
CochainComplex.Plus.modelCategoryQuillen; Sharifi, Homological Algebra; Sharifi, Abstract Algebra,
Definition 12.7.15. Catalogue: ht-con-fibrant-replacement. -/
theorem nonempty_fibrantReplacement_cochainPlusInt :
    Nonempty (FibrantReplacement (CochainComplex.Plus (ModuleCat.{0} ℤ))) :=
  nonempty_fibrantReplacement_of_modelCategory _

section Presheaf

/-- The vertex `ε` of `Δ[1]`, as the constant map from a simplicial set `X`. -/
def vertex (X : SSet.{0}) (ε : Fin 2) : X ⟶ Δ[1] := SSet.const (SSet.stdSimplex.obj₀Equiv.symm ε)

lemma vertex_app_ne (X : SSet.{0}) (m : SimplexCategoryᵒᵖ) (x y : X.obj m) :
    (vertex X 0).app m x ≠ (vertex X 1).app m y := by
  intro h
  have := congrArg (fun s ↦ (SSet.stdSimplex.objEquiv s).toOrderHom 0) h
  change (0 : Fin 2) = 1 at this
  exact absurd this (by decide)

/-- The cylinder `X × Δ[1]` of a simplicial set `X`, with `∂ε = (𝟙, ε)` and `σ` the projection,
in Cisinski's sense: `(∂₀, ∂₁) : X ⨿ X ⟶ X × Δ[1]` is a monomorphism. -/
noncomputable def prodIntervalCylinder (X : SSet.{0}) : PresheafCylinder X where
  I := FunctorToTypes.prod X Δ[1]
  i₀ := FunctorToTypes.prod.lift (𝟙 X) (vertex X 0)
  i₁ := FunctorToTypes.prod.lift (𝟙 X) (vertex X 1)
  π := FunctorToTypes.prod.fst
  i₀_π := rfl
  i₁_π := rfl
  mono_i := by
    have e : Limits.coprod.desc (FunctorToTypes.prod.lift (𝟙 X) (vertex X 0))
        (FunctorToTypes.prod.lift (𝟙 X) (vertex X 1)) =
        (FunctorToTypes.binaryCoproductIso X X).hom ≫ FunctorToTypes.coprod.desc
          (FunctorToTypes.prod.lift (𝟙 X) (vertex X 0))
          (FunctorToTypes.prod.lift (𝟙 X) (vertex X 1)) := by
      ext1
      · rw [coprod.inl_desc, ← Category.assoc, FunctorToTypes.inl_comp_binaryCoproductIso_hom]
        rfl
      · rw [coprod.inr_desc, ← Category.assoc, FunctorToTypes.inr_comp_binaryCoproductIso_hom]
        rfl
    change Mono (Limits.coprod.desc _ _)
    rw [e]
    refine @mono_comp _ _ _ _ _ _ inferInstance _ ?_
    rw [NatTrans.mono_iff_mono_app]
    intro m
    rw [mono_iff_injective]
    rintro (x | x) (y | y) h
    · exact congrArg Sum.inl (congrArg Prod.fst h)
    · exact (vertex_app_ne X m x y (congrArg Prod.snd h)).elim
    · exact (vertex_app_ne X m y x (congrArg Prod.snd h).symm).elim
    · exact congrArg Sum.inr (congrArg Prod.fst h)

/-- The square `Δ[1] × Δ[1]` is a cylinder of the interval `Δ[1]` in Cisinski's sense.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 2.4.6.
See more: Ramero, ∞-Categories and Homotopical Algebra (notes, April 2024), Definition 4.4.3(i);
Example 4.4.5(i).
Catalogue: ht-def-cylinder-object-2. -/
noncomputable def presheafCylinder_stdSimplexOne : PresheafCylinder (Δ[1] : SSet.{0}) :=
  prodIntervalCylinder Δ[1]

end Presheaf

end HT.Witnesses.AlgebraicTopology.CofibrationCategory.Basic

