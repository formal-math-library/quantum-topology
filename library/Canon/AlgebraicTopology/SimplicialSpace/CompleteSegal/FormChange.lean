import Canon.AlgebraicTopology.SimplicialSpace.CompleteSegal

universe u

namespace CategoryTheory.SimplicialObject

open CategoryTheory Opposite Simplicial SimplexCategory

section

variable (X : SimplicialObject TopCat.{u})

/-- The earlier form of `IsClassOf`: the class `a` is typed as
`ZerothHomotopy (X.MappingSpace x y)`. -/
def IsClassOf' (f : X _⦋1⦌) {x y : X _⦋0⦌} (a : ZerothHomotopy (X.MappingSpace x y)) : Prop :=
  ∃ h : (X.δ 1 f, X.δ 0 f) = (x, y), ZerothHomotopy.mk (ContinuousMap.toHomotopyPullback
    ((X.δ 1).hom.prodMk (X.δ 0).hom) (ContinuousMap.const PUnit (x, y)) ⟨(f, PUnit.unit), h⟩) = a

/-- The earlier form of `Composes`: the classes are typed as `ZerothHomotopy` of mapping spaces. -/
def Composes' {x y z : X _⦋0⦌} (a : ZerothHomotopy (X.MappingSpace x y))
    (b : ZerothHomotopy (X.MappingSpace y z)) (c : ZerothHomotopy (X.MappingSpace x z)) : Prop :=
  ∃ (s : X _⦋2⦌) (p : X.MappingSpace x y) (q : X.MappingSpace y z) (r : X.MappingSpace x z),
    p.1.2.1 = X.δ 2 s ∧ q.1.2.1 = X.δ 0 s ∧ r.1.2.1 = X.δ 1 s ∧
    (∀ t, (p.1.1 t).1 = (r.1.1 t).1 ∧ (p.1.1 t).2 = (q.1.1 t).1 ∧ (q.1.1 t).2 = (r.1.1 t).2) ∧
    ZerothHomotopy.mk p = a ∧ ZerothHomotopy.mk q = b ∧ ZerothHomotopy.mk r = c

end

variable {X Y : SimplicialObject TopCat.{u}}

/-- The earlier form of `mapMappingSpace`: its type is written out as a type of continuous maps. -/
def mapMappingSpace' (g : X ⟶ Y) (x y : X _⦋0⦌) :
    C(X.MappingSpace x y, Y.MappingSpace (g.app _ x) (g.app _ y)) where
  toFun p := ⟨(((g.app (Opposite.op ⦋0⦌)).hom.prodMap (g.app (Opposite.op ⦋0⦌)).hom).comp p.1.1,
      g.app (Opposite.op ⦋1⦌) p.1.2.1, p.1.2.2),
    (congrArg ((g.app (Opposite.op ⦋0⦌)).hom.prodMap (g.app (Opposite.op ⦋0⦌)).hom) p.2.1).trans
      (Prod.ext (ConcreteCategory.congr_hom (δ_naturality g 1) _)
        (ConcreteCategory.congr_hom (δ_naturality g 0) _)),
    congrArg ((g.app (Opposite.op ⦋0⦌)).hom.prodMap (g.app (Opposite.op ⦋0⦌)).hom) p.2.2⟩
  continuous_toFun := Continuous.subtype_mk (((ContinuousMap.continuous_postcomp _).comp
    (continuous_fst.comp continuous_subtype_val)).prodMk (((g.app _).hom.continuous.comp
      (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))).prodMk
        (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)))) _

example : @IsClassOf.{u} = @IsClassOf'.{u} := rfl

example : @Composes.{u} = @Composes'.{u} := rfl

example : @mapMappingSpace.{u} = @mapMappingSpace'.{u} := rfl

end CategoryTheory.SimplicialObject
