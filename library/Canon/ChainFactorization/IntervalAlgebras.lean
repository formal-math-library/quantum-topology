import Canon.ChainFactorization.HigherCentre
import Canon.ChainFactorization.TensorAlgebras
import Canon.FurtherTheory.CubesProduct
import Canon.FurtherTheory.IntervalModules
import Canon.InfinityCat.ClassifyingDiagram
import Canon.Lemmas.ChainFactorization.IntervalWords
import Canon.Lemmas.InfinityCat.NerveFullSubcategory

/-!
# Associative algebras in algebras over the little cubes

An associative algebra in the algebras over the little `d`-cubes is a functor of two variables, on
the little intervals and the little `d`-cubes.  Algebras over the little `(d + 1)`-cubes give such
functors by restriction along the product of little intervals with little `d`-cubes.

## Main definitions

* `ChainFactorization.intervalColours`: little intervals as algebra colours of left modules.
* `ChainFactorization.intervalProduct d`: the product of little intervals with little `d`-cubes.
* `ChainFactorization.cubeAlgebras q d`: the ∞-groupoid of algebras over the little `d`-cubes.
* `ChainFactorization.algebraModules.intervalAlgebra q d`: the algebra part of a left module in the
  algebras over the little `d`-cubes, as a functor of two variables.
-/

universe u

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite Simplicial
  SSet InfinityCat FactorizationHomology

noncomputable section

namespace ChainFactorization

/-- The comparison of the little intervals with the associative operad, followed by the inclusion of
the latter at the colour `𝔞` of the left module operad: a family of single intervals goes to one
algebra colour for each of them, by `FurtherTheory.intervalModules`. -/
def intervalColours : (singleCubes.{u} 1 : SSet.{u}) ⟶ nerve ModuleWord.{u} :=
  toNerveFull _ ((singleCubes 1).ι ≫ FurtherTheory.intervalModules) isWord_intervalModules

/-- The product of little intervals with little `d`-cubes, in the families of unions of
`(d + 1)`-cubes. -/
def intervalProduct (d : ℕ) :
    (singleCubes.{u} 1 : SSet.{u}) ⊗ (singleCubes.{u} d : SSet.{u}) ⟶
      (cubeFamilies.{u} (d + 1) : SSet.{u}) :=
  ((singleCubes 1).ι ⊗ₘ (singleCubes d).ι) ≫ FurtherTheory.cubesProduct (Nat.add_comm 1 d)

/-- The colour of the little `d`-cubes: the family of one cube. -/
def singleCube (d : ℕ) : (singleCubes.{u} d : SSet.{u}) _⦋0⦌ :=
  ⟨⟨FrOp.vertex (FrFam.of fun _ : Fin 1 => Sum.inl 1),
    (vertex_mem_cubeFamilies_iff _).2 fun _ => ⟨1, rfl⟩⟩,
      (vertex_mem_fullSubcomplex_iff _).2 fun _ => rfl⟩

variable {V : SSet.{u}} (q : V ⟶ NFin.{u}) (d : ℕ)

/-- The ∞-groupoid of the algebras over the little `d`-cubes, as symmetric monoidal functors on the
families of unions of `d`-cubes, and their equivalences. -/
abbrev cubeAlgebras : SSet.{u} :=
  (core (FunTensor (cubeFamilies.proj.{u} d) q : SSet.{u}) : SSet.{u})

/-- The inclusion of the ∞-groupoid of algebras in the maps from the families of unions of `d`-cubes
to `V`. -/
abbrev cubeAlgebras.functors : cubeAlgebras q d ⟶ (ihom (cubeFamilies.{u} d : SSet.{u})).obj V :=
  (core _).ι ≫ (FunTensor (cubeFamilies.proj.{u} d) q).ι

/-- A symmetric monoidal functor on the families of unions of `d`-cubes, as an algebra over the
little `d`-cubes. -/
abbrev littleCubesAlgebra (B : (FunTensor (cubeFamilies.proj.{u} d) q : SSet.{u}) _⦋0⦌) :
    (singleCubes.{u} d : SSet.{u}) ⟶ V :=
  (singleCubes d).ι ≫ (homVertexEquiv _ V).symm B.1

/-- A map `f` from `T` to the maps from `O` to `V` makes a map from `M` to `T` a map of two variables
on `M` and `O`. -/
def bifunctorOfMaps (M O : SSet.{u}) {T : SSet.{u}} (f : T ⟶ (ihom O).obj V) :
    (ihom M).obj T ⟶ (ihom (M ⊗ O)).obj V :=
  curry ((β_ M O).hom ▷ (ihom M).obj T ≫ (α_ O M ((ihom M).obj T)).hom ≫
    O ◁ ((ihom.ev M).app T ≫ f) ≫ (ihom.ev O).app V)

set_option maxHeartbeats 1600000 in
-- Comparing the ambient object of `algebraModules` with the source of `bifunctorOfMaps` is slow.
/-- The algebra part of a left module in the algebras over the little `d`-cubes, as a functor of two
variables on the little intervals and the little `d`-cubes. -/
def algebraModules.intervalAlgebra :
    (algebraModules ((singleCubes.{u} d).ι ≫ cubeFamilies.proj.{u} d) q : SSet.{u}) ⟶
    (ihom ((singleCubes.{u} 1 : SSet.{u}) ⊗ (singleCubes.{u} d : SSet.{u}))).obj V :=
  let words : nerve ModuleWord.{u} ⟶ (moduleOperad : SSet.{u}) :=
    SSet.Subcomplex.lift (nerveMap (ObjectProperty.ι _)) (by
      rintro n _ ⟨x, rfl⟩
      exact fun _ => (Functor.obj x _).property)
  -- A left module in the algebras is a functor of two variables: include the subcomplexes in their
  -- ambient objects, and project to the maps from the little cubes to `V`.
  let bifunctor : (algebraModules ((singleCubes.{u} d).ι ≫ cubeFamilies.proj.{u} d) q : SSet.{u}) ⟶
      (ihom ((moduleOperad.{u} : SSet.{u}) ⊗ (singleCubes.{u} d : SSet.{u}))).obj V := by
    refine (algebraModules ((singleCubes.{u} d).ι ≫ cubeFamilies.proj.{u} d) q).ι ≫ ?_
    repeat
      with_reducible_and_instances first
        | exact 𝟙 _
        | exact tensorAlgebras.maps ..
        | exact algebraTensor.maps ..
        | exact algebraTensor.toBifunctor ..
        | exact Limits.pullback.fst _ _
        | exact Limits.pullback.snd _ _
        | exact CartesianMonoidalCategory.fst _ _
        | exact CartesianMonoidalCategory.snd _ _
        | exact Limits.pullback.fst _ _ ≫ tensorAlgebras.maps _ q
        | exact Limits.pullback.snd _ _ ≫ tensorAlgebras.maps _ q
        | exact CartesianMonoidalCategory.fst _ _ ≫ tensorAlgebras.maps _ q
        | exact CartesianMonoidalCategory.snd _ _ ≫ tensorAlgebras.maps _ q
        | exact (MonoidalClosed.pre (β_ _ _).hom).app V
        | refine bifunctorOfMaps _ _ ?_
        | refine (_ : SSet.Subcomplex _).ι ≫ ?_
        | unfold algebraTensor
        | unfold tensorAlgebras
    all_goals first
      | exact (algebraTensor _ _ q).ι
      | exact (algebraTensor _ _ q).ι ≫ tensorAlgebras.maps _ q
      | exact (algebraTensor _ _ q).ι ≫ bifunctorOfMaps _ _ (tensorAlgebras.maps _ q)
      | exact tensorAlgebras.maps _ q
      | exact bifunctorOfMaps _ _ (tensorAlgebras.maps _ q)
      | exact bifunctorOfMaps _ _ ((algebraTensor _ _ q).ι ≫ tensorAlgebras.maps _ q)
      | exact Limits.pullback.fst _ _
      | exact Limits.pullback.snd _ _
      | exact CartesianMonoidalCategory.fst _ _
      | exact CartesianMonoidalCategory.snd _ _
      | exact 𝟙 _
  bifunctor ≫
    (MonoidalClosed.pre ((intervalColours.{u} ≫ words) ▷ (singleCubes.{u} d : SSet.{u}))).app V

end ChainFactorization
