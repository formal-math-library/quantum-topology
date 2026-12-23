import Canon.ClassicalLanglands.DModule.Bidifferential
import Canon.ClassicalLanglands.DModule.RelativeTensor
import Canon.Lemmas.Algebra.Category.OppositeRingSheaf
import Mathlib.Algebra.Category.Grp.FilteredColimits

/-!
# The bimodule of bidifferential operators

The sheaf associated with the bidifferential operators is a sheaf of left `D_X`-modules on which
the sheaf of rings `D_X ⊗_k D_X` acts from the right, each factor in its argument.

## Main definitions

* `ClassicalLanglands.bidifferentialBimodule`: the bimodule.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra

variable {k : Type u} [CommRing k] (X : Over (Spec (CommRingCat.of k)))

/-- The abelian presheaf of bidifferential operators. -/
def bidifferentialPresheaf : (Opens X.left)ᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj U := AddCommGrpCat.of (Bidifferential X U.unop)
  map i := AddCommGrpCat.ofHom (restrictBidifferential i.unop.le).toAddMonoidHom

/-- The left action of operators by composition after. -/
@[implicit_reducible]
def postcompModule (U : (Opens X.left)ᵒᵖ) :
    Module ((differentialOperatorSheaf X).obj.obj U) ((bidifferentialPresheaf X).obj U) :=
  Module.compHom (Bidifferential X U.unop)
    (bidifferentialPostcomp (X := X) (U := U.unop)).toRingHom

/-- The right action of pairs of operators by composition before, as a left action of the
opposite ring. -/
def precompHom (U : (Opens X.left)ᵒᵖ) :
    (BiOperators X U.unop)ᵐᵒᵖ →+* Module.End k (Bidifferential X U.unop) where
  toFun E := bidifferentialPrecomp U.unop E.unop
  map_one' := bidifferentialPrecomp_one U.unop
  map_mul' E E' := bidifferentialPrecomp_mul U.unop E'.unop E.unop
  map_zero' := map_zero _
  map_add' E E' := map_add _ E.unop E'.unop

/-- The module over the opposite of `D_X(U) ⊗_k D_X(U)` given by composition before. -/
@[implicit_reducible]
def precompModule (U : (Opens X.left)ᵒᵖ) :
    Module ((biOperatorPresheaf X ⋙ RingCat.oppositeRing).obj U)
      ((bidifferentialPresheaf X).obj U) :=
  Module.compHom (Bidifferential X U.unop) (precompHom X U)

/-- The presheaf of left `D_X`-modules of bidifferential operators. -/
def bidifferentialLeftObj : PresheafOfModules.{u} (differentialOperatorSheaf X).obj :=
  @PresheafOfModules.ofPresheaf _ _ (differentialOperatorSheaf X).obj (bidifferentialPresheaf X)
    (postcompModule X) fun _ _ i P Φ => restrictBidifferential_postcomp i.unop.le P Φ

/-- The presheaf of right `D_X ⊗_k D_X`-modules of bidifferential operators. -/
def bidifferentialRightObj :
    PresheafOfModules.{u} (biOperatorPresheaf X ⋙ RingCat.oppositeRing) :=
  @PresheafOfModules.ofPresheaf _ _ (biOperatorPresheaf X ⋙ RingCat.oppositeRing)
    (bidifferentialPresheaf X) (precompModule X) fun _ _ i E Φ =>
      DFunLike.congr_fun (restrictBidifferential_precomp i.unop.le E.unop) Φ

/-- The sheaf of abelian groups associated with the bidifferential operators. -/
def bidifferentialSheaf : Sheaf (Opens.grothendieckTopology X.left) AddCommGrpCat.{u} :=
  (presheafToSheaf (Opens.grothendieckTopology X.left) AddCommGrpCat.{u}).obj
    (bidifferentialPresheaf X)

/-- The map into the associated sheaf. -/
def toBidifferentialSheaf : bidifferentialPresheaf X ⟶ (bidifferentialSheaf X).obj :=
  toSheafify (Opens.grothendieckTopology X.left) (bidifferentialPresheaf X)

/-- The map into the associated sheaf, from the presheaf of left modules. -/
def toBidifferentialSheafLeft : (bidifferentialLeftObj X).presheaf ⟶ (bidifferentialSheaf X).obj :=
  toBidifferentialSheaf X

instance : Presheaf.IsLocallyInjective (Opens.grothendieckTopology X.left)
    (toBidifferentialSheafLeft X) :=
  inferInstanceAs (Presheaf.IsLocallyInjective _
    (toSheafify (Opens.grothendieckTopology X.left) (bidifferentialPresheaf X)))

instance : Presheaf.IsLocallySurjective (Opens.grothendieckTopology X.left)
    (toBidifferentialSheafLeft X) :=
  inferInstanceAs (Presheaf.IsLocallySurjective _
    (toSheafify (Opens.grothendieckTopology X.left) (bidifferentialPresheaf X)))

/-- The map into the associated sheaf, from the presheaf of right modules. -/
def toBidifferentialSheafRight :
    (bidifferentialRightObj X).presheaf ⟶ (bidifferentialSheaf X).obj :=
  toBidifferentialSheaf X

instance : Presheaf.IsLocallyInjective (Opens.grothendieckTopology X.left)
    (toBidifferentialSheafRight X) :=
  inferInstanceAs (Presheaf.IsLocallyInjective _
    (toSheafify (Opens.grothendieckTopology X.left) (bidifferentialPresheaf X)))

instance : Presheaf.IsLocallySurjective (Opens.grothendieckTopology X.left)
    (toBidifferentialSheafRight X) :=
  inferInstanceAs (Presheaf.IsLocallySurjective _
    (toSheafify (Opens.grothendieckTopology X.left) (bidifferentialPresheaf X)))

/-- The sheaf of left `D_X`-modules of bidifferential operators. -/
def bidifferentialLeftModule : SheafOfModules.{u} (differentialOperatorSheaf X) :=
  PresheafOfModules.sheafify (R₀ := (differentialOperatorSheaf X).obj)
    (R := differentialOperatorSheaf X) (𝟙 (differentialOperatorSheaf X).obj)
    (M₀ := bidifferentialLeftObj X) (toBidifferentialSheafLeft X)

/-- `D_X ⊗_k D_X` with the multiplication reversed. -/
def biOperatorOppositeSheaf : Sheaf (Opens.grothendieckTopology X.left) RingCat.{u} :=
  ⟨(biOperatorSheaf X).obj ⋙ RingCat.oppositeRing,
    RingCat.isSheaf_oppositeRing _ (biOperatorSheaf X).property⟩

/-- The map from the presheaf into the sheaf of opposite rings. -/
def toBiOperatorOppositeSheaf :
    biOperatorPresheaf X ⋙ RingCat.oppositeRing ⟶ (biOperatorOppositeSheaf X).obj :=
  Functor.whiskerRight (toBiOperatorSheaf X) RingCat.oppositeRing

instance : Presheaf.IsLocallyInjective (Opens.grothendieckTopology X.left)
    (toBiOperatorOppositeSheaf X) :=
  inferInstanceAs (Presheaf.IsLocallyInjective _
    (Functor.whiskerRight (toBiOperatorSheaf X) RingCat.oppositeRing))

instance : Presheaf.IsLocallySurjective (Opens.grothendieckTopology X.left)
    (toBiOperatorOppositeSheaf X) :=
  inferInstanceAs (Presheaf.IsLocallySurjective _
    (Functor.whiskerRight (toBiOperatorSheaf X) RingCat.oppositeRing))

/-- The sheaf of modules over the opposite of `D_X ⊗_k D_X` of bidifferential operators. -/
def bidifferentialRightModule : SheafOfModules.{u} (biOperatorOppositeSheaf X) :=
  PresheafOfModules.sheafify (R := biOperatorOppositeSheaf X) (toBiOperatorOppositeSheaf X)
    (M₀ := bidifferentialRightObj X) (toBidifferentialSheafRight X)

/-- Restriction of a pair of operators followed by restriction, on the opposite ring. -/
def rightOperator {U V : Opens X.left} (h : U ≤ V) :
    ((biOperatorSheaf X).obj.obj (op V))ᵐᵒᵖ →+*
      (biOperatorOppositeSheaf X).obj.obj (op U) :=
  RingHom.op ((biOperatorSheaf X).obj.map (homOfLE h).op).hom

/-- The two actions on the associated sheaf commute. -/
theorem bidifferential_smul_comm (U : Opens X.left)
    (P : (differentialOperatorSheaf X).obj.obj (op U))
    (E : (biOperatorOppositeSheaf X).obj.obj (op U))
    (Φ : (bidifferentialLeftModule X).val.obj (op U)) :
    (show (bidifferentialLeftModule X).val.obj (op U) from
      (E • (show (bidifferentialRightModule X).val.obj (op U) from P • Φ))) =
      P • (show (bidifferentialLeftModule X).val.obj (op U) from
        (E • (show (bidifferentialRightModule X).val.obj (op U) from Φ))) := by
  let α := toBiOperatorOppositeSheaf X
  let φl := toBidifferentialSheafLeft X
  let φr := toBidifferentialSheafRight X
  apply (bidifferentialSheaf X).isSeparated _ _
    ((Opens.grothendieckTopology X.left).intersection_covering
      (Presheaf.imageSieve_mem (Opens.grothendieckTopology X.left) α E)
      (Presheaf.imageSieve_mem (Opens.grothendieckTopology X.left) φl Φ))
  rintro V f ⟨⟨e, he⟩, ⟨ψ, hψ⟩⟩
  let P' : (differentialOperatorSheaf X).obj.obj (op V) :=
    (differentialOperatorSheaf X).obj.map f.op P
  refine (PresheafOfModules.Sheafify.map_smul_eq (M₀ := bidifferentialRightObj X) α φr E _ f.op e he
    (bidifferentialComp P' ψ) ?_).trans ?_
  · exact (PresheafOfModules.Sheafify.map_smul_eq (M₀ := bidifferentialLeftObj X)
      (R := differentialOperatorSheaf X) (𝟙 (differentialOperatorSheaf X).obj) φl P Φ f.op P' rfl
        ψ hψ).symm
  · refine Eq.trans ?_ (PresheafOfModules.Sheafify.map_smul_eq (M₀ := bidifferentialLeftObj X)
      (R := differentialOperatorSheaf X) (𝟙 (differentialOperatorSheaf X).obj) φl P _ f.op P' rfl
        (bidifferentialPrecomp V e.unop ψ)
        (PresheafOfModules.Sheafify.map_smul_eq (M₀ := bidifferentialRightObj X) α φr E Φ f.op e he
          ψ hψ).symm).symm
    exact congrArg (φl.app (op V))
      (DFunLike.congr_fun (bidifferentialPostcomp_precomp P' e.unop) ψ).symm

/-- The bidifferential operators as a sheaf of left `D_X`-modules with the right action of
`D_X ⊗_k D_X` by composition in the two arguments.
Original citation: Hotta, Takeuchi, Tanisaki, D-Modules, Perverse Sheaves, and Representation Theory.
See more: Mustaţă, D-modules and singularities, §6.1
Convention: this is the transfer bimodule of the diagonal, with `D_X ⊗_k D_X` in place of the operators on `X ×_k X`. -/
def bidifferentialBimodule :
    RelativeBimodule (𝟙 X.left.toTopCat) (differentialOperatorSheaf X).obj
      (biOperatorSheaf X).obj where
  carrier := (bidifferentialLeftModule X).val
  act {U V} h :=
    { toFun := fun E =>
        { toFun := fun Φ => rightOperator X (show U ≤ V from h) E •
            (show (bidifferentialRightModule X).val.obj (op U) from Φ)
          map_add' := fun Φ Ψ => smul_add (rightOperator X (show U ≤ V from h) E)
            (show (bidifferentialRightModule X).val.obj (op U) from Φ) Ψ
          map_smul' := fun P Φ => bidifferential_smul_comm X U P _ Φ }
      map_one' := LinearMap.ext fun Φ => (congrArg (· • _) (map_one (rightOperator X _))).trans
        (one_smul _ (show (bidifferentialRightModule X).val.obj (op U) from Φ))
      map_mul' := fun E E' => LinearMap.ext fun Φ =>
        (congrArg (· • _) (map_mul (rightOperator X _) E E')).trans
          (mul_smul _ _ (show (bidifferentialRightModule X).val.obj (op U) from Φ))
      map_zero' := LinearMap.ext fun Φ => (congrArg (· • _) (map_zero (rightOperator X _))).trans
        (zero_smul _ (show (bidifferentialRightModule X).val.obj (op U) from Φ))
      map_add' := fun E E' => LinearMap.ext fun Φ =>
        (congrArg (· • _) (map_add (rightOperator X _) E E')).trans
          (add_smul _ _ (show (bidifferentialRightModule X).val.obj (op U) from Φ)) }
  act_map_left {U U' V} i h E Φ := by
    refine ((bidifferentialRightModule X).val.map_smul i.op _
      (show (bidifferentialRightModule X).val.obj (op U) from Φ)).trans ?_
    refine congrArg (· • _) (MulOpposite.unop_injective ?_)
    exact (ConcreteCategory.congr_hom ((biOperatorSheaf X).obj.map_comp _ _) E).symm
  act_map_right {U V V'} j h E Φ := by
    refine congrArg (fun e : (biOperatorOppositeSheaf X).obj.obj (op U) =>
      e • (show (bidifferentialRightModule X).val.obj (op U) from Φ))
        (MulOpposite.unop_injective ?_)
    exact (ConcreteCategory.congr_hom ((biOperatorSheaf X).obj.map_comp _ _) E).symm

end ClassicalLanglands
