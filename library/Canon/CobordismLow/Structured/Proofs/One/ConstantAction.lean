import Canon.CobordismLow.Structured.Proofs.One.Colour.Lift
import Canon.CobordismLow.Structured.Proofs.One.Reversal
import Canon.HigherCat.SingularGroup
import Canon.Lemmas.Bordism.ExtendedSimplexGeometry
import Canon.Lemmas.HigherCat.Equivariant
import Mathlib.Topology.Separation.Basic

/-!
# The singular group of the orthogonal group of the line acting through constants

The orthogonal group of the line is discrete, so its simplices on extended simplices are constant.
An action of the group on a simplicial set by automorphisms is therefore one of this simplicial
group.

## Main definitions

* `CobordismLow.DimensionOne.signOf`: the value of a simplex of the group.
* `CobordismLow.DimensionOne.constModObj`: the action given by automorphisms.
* `CobordismLow.DimensionOne.contModObj`, `openModObj`: the framed bordisms with reversal.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord MonoidalCategory

namespace CobordismLow.DimensionOne

/-- The group of linear isometries of the line is discrete. -/
theorem discreteTopology_orthogonalGroup_one :
    DiscreteTopology (Matrix.orthogonalGroup (Fin 1) ℝ) :=
  inferInstance

/-- The value of a simplex of the group of linear isometries of the line. -/
def signOf {c : SimplexCategoryᵒᵖ}
    (g : (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin 1) ℝ)).obj c) :
    Matrix.orthogonalGroup (Fin 1) ℝ :=
  (show C(ExtSimplex c.unop.len, Matrix.orthogonalGroup (Fin 1) ℝ) from g) (ExtSimplex.vertex 0)

/-- The simplices of the group are constant. -/
theorem apply_eq_signOf {c : SimplexCategoryᵒᵖ}
    (g : (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin 1) ℝ)).obj c)
    (s : ExtSimplex c.unop.len) :
    (show C(ExtSimplex c.unop.len, Matrix.orthogonalGroup (Fin 1) ℝ) from g) s = signOf g := by
  have := discreteTopology_orthogonalGroup_one
  exact ExtSimplex.apply_eq_of_discrete _ s _

/-- Simplicial operators keep the value. -/
theorem signOf_map {c d : SimplexCategoryᵒᵖ} (θ : c ⟶ d)
    (g : (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin 1) ℝ)).obj c) :
    signOf
      ((ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin 1) ℝ)).map θ g) =
      signOf g :=
  apply_eq_signOf g _

/-- The simplex with a given value. -/
theorem signOf_surjective (c : SimplexCategoryᵒᵖ) :
    Function.Surjective (signOf (c := c)) :=
  fun h => ⟨ContinuousMap.const (ExtSimplex c.unop.len) h, rfl⟩

/-- The action of the simplicial group given by an action of the group by automorphisms. -/
abbrev constModObj {S : SSet.{0}} (σ : Matrix.orthogonalGroup (Fin 1) ℝ →* Aut S) :
    ModObj (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin 1) ℝ)) S where
  smul :=
    { app := fun c => ↾fun x => (σ (signOf x.1)).hom.app c x.2
      naturality := fun c d θ => by
        ext x
        exact (congrArg (fun h => (σ h).hom.app d (S.map θ x.2)) (signOf_map θ x.1)).trans
          (NatTrans.naturality_apply (σ (signOf x.1)).hom θ x.2) }
  one_smul := by
    ext c x
    exact congrArg (fun e : Aut S => e.hom.app c x.2) (map_one σ)
  mul_smul := by
    ext c x
    exact congrArg (fun e : Aut S => e.hom.app c x.2) (map_mul σ (signOf x.1.1) (signOf x.1.2))

/-- The automorphisms of a value of a diagram given by those of the diagram. -/
def autApp {D : Type} [SmallCategory D] {F : D ⥤ SSet.{0}} (d : D) : Aut F →* Aut (F.obj d) :=
  ((evaluation D SSet.{0}).obj d).mapAut F

/-- The action on the values of the continuous framed bordisms by reversal. -/
noncomputable abbrev contModObj (d : Index) : ModObj
    (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin 1) ℝ))
    (contBord.obj d) :=
  constModObj ((autApp d).comp reversal)

attribute [local instance] contModObj

/-- The maps of the continuous framed bordisms are equivariant. -/
theorem isModHom_contBord_map (d d' : Index) (f : d ⟶ d') :
    IsModHom (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin 1) ℝ))
      (contBord.map f) :=
  (isModHom_iff_smulApp
    (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin 1) ℝ))
    _ _ _).2 fun c g x =>
    (ConcreteCategory.congr_hom
      (NatTrans.congr_app ((reversal (signOf g)).hom.naturality f) c) x).symm

/-- The action on the values of the open framed bordisms by reversal. -/
noncomputable abbrev openModObj (d : Index) : ModObj
    (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin 1) ℝ))
    (openBord.obj d) :=
  constModObj ((autApp d).comp openReversal)

attribute [local instance] openModObj

/-- The maps of the open framed bordisms are equivariant. -/
theorem isModHom_openBord_map (d d' : Index) (f : d ⟶ d') :
    IsModHom (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin 1) ℝ))
      (openBord.map f) :=
  (isModHom_iff_smulApp
    (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin 1) ℝ))
    _ _ _).2 fun c g x =>
    (ConcreteCategory.congr_hom
      (NatTrans.congr_app ((openReversal (signOf g)).hom.naturality f) c) x).symm

/-- The inclusion of the open bordisms is equivariant. -/
theorem isModHom_openBordι_app (d : Index) : IsModHom
    (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin 1) ℝ))
    (openBordι.app d) :=
  (isModHom_iff_smulApp
    (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin 1) ℝ))
    _ _ _).2 fun _ g x =>
    ConcreteCategory.congr_hom
      (NatTrans.congr_app (NatTrans.congr_app (openReverseBy_ι (signOf g)) d) _) x

end CobordismLow.DimensionOne
