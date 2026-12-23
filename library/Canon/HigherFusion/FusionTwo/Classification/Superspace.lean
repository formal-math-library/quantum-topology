import Canon.HigherCat.Equivariant
import Canon.HigherCat.EquivariantHomotopy
import Canon.HigherFusion.FusionTwo.Classification.BZTwo
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex

/-!
# Maps of superspaces

A morphism of superspaces commutes strictly with the action of `Bℤ/2`.  The maps of superspaces are
equivariant up to coherent homotopy, so they form the space of maps from the product with a free
contractible superspace, and that space is the right one when the target is a Kan complex.

## Main definitions

* `HigherFusion.IdInvolution.superspaceMap`: the map of superspaces given by a functor that carries
  one involution to another.
* `HigherFusion.Superspace.mapSpace`: the space of homotopy equivariant maps.
* `HigherFusion.Superspace.mapSpacePost`, `HigherFusion.Superspace.mapSpacePre`: composition with a
  map of superspaces and restriction along one.
* `HigherFusion.Superspace.Homotopic`: homotopic morphisms of superspaces.
-/

universe v u

open CategoryTheory MonoidalCategory Simplicial Opposite

namespace HigherFusion

namespace IdInvolution

variable {C : Type u} [Category.{v} C]

/-- A functor that carries one involution to another gives a map of superspaces of the nerves. -/
noncomputable def superspaceMap {D : Type u} [Category.{v} D] {θ : IdInvolution C}
    {η : IdInvolution D} (F : C ⥤ D) (h : ∀ X, F.map (θ.app X) = η.app (F.obj X)) :
    θ.superspace ⟶ η.superspace :=
  { hom := nerveMap F
    isModHom := ⟨by
      ext n x
      exact CategoryTheory.Functor.ext (fun _ => rfl) fun i j f => by
        have hp : ∀ (z : Parity.{max u v}) (X : C), F.map (θ.pow z X) = η.pow z (F.obj X) := by
          intro z X
          unfold pow
          split <;> simp [h]
        exact ((F.map_comp _ _).trans (congrArg (_ ≫ ·) (hp _ _))).trans
          ((Category.id_comp _).trans (Category.comp_id _)).symm⟩ }

end IdInvolution

namespace Superspace

/-- The diagonal action on the product of the universal space with a superspace. -/
noncomputable local instance freeModObj (X : Superspace.{u}) :
    ModObj BZTwo.{u}.X
      (HigherCat.homotopyFixedPoints.universalSpace BZTwo.{u}.X ⊗ X.X) :=
  HigherCat.tensorModObj BZTwo.X _ X.X

/-- The space `Map(X, Y)^{Bℤ/2}` of equivariant maps of superspaces, homotopy fixed points of the
space of all maps: the simplicial set of equivariant maps into `Y` from the product of `X` with
the universal space `E(Bℤ/2)`, on which `Bℤ/2` acts freely.  The target is required to be a Kan
complex: the formula gives the derived space of maps for such targets only.

See more: dhjnppry-classification-fusion-2 p.9
Convention: equivariant maps are homotopy fixed points, as the source's superscript says; a target space is a Kan complex, so that no fibrant replacement enters the formula. -/
@[nolint unusedArguments]
noncomputable def mapSpace (X Y : Superspace.{u}) [SSet.KanComplex Y.X] : SSet.{u} :=
  (HigherCat.equivariantHom BZTwo.X
    (HigherCat.homotopyFixedPoints.universalSpace BZTwo.{u}.X ⊗ X.X) Y.X).toSSet

/-- Composition with a map of superspaces `g : Y ⟶ Z` on spaces of equivariant maps.

See more: dhjnppry-classification-fusion-2 p.9 -/
noncomputable def mapSpacePost (X : Superspace.{u}) {Y Z : Superspace.{u}} [SSet.KanComplex Y.X]
    [SSet.KanComplex Z.X] (g : Y ⟶ Z) :
    mapSpace X Y ⟶ mapSpace X Z where
  app n := ↾fun a => ⟨{
      app := fun c b => a.1.app c b ≫ g.hom.app c
      naturality := fun {c d} φ b => by
        ext p
        exact (congrArg (fun m => g.hom.app d (m p)) (a.1.naturality φ b)).trans
          (congrArg (fun m => m (a.1.app c b p)) (g.hom.naturality φ)) },
    fun c b z p => by
      have h : ∀ (z : BZTwo.{u}.X.obj c) (y : Y.X.obj c),
          g.hom.app c (HigherCat.smulApp BZTwo.X Y.X z y) =
            HigherCat.smulApp BZTwo.X Z.X z (g.hom.app c y) := fun z y =>
        congrArg (fun f => f.app c (z, y)) (IsModHom.smul_hom (A := BZTwo.{u}.X) (f := g.hom))
      exact (congrArg (g.hom.app c) (a.2 c b z p)).trans (h z _)⟩

/-- Restriction along a map of superspaces `f : X ⟶ X'` on spaces of equivariant maps.

See more: dhjnppry-classification-fusion-2 p.9 -/
noncomputable def mapSpacePre {X X' : Superspace.{u}} (f : X ⟶ X') (Y : Superspace.{u})
    [SSet.KanComplex Y.X] :
    mapSpace X' Y ⟶ mapSpace X Y where
  app n := ↾fun a => ⟨{
      app := fun c b => ↾fun p => a.1.app c b (p.1, f.hom.app c p.2)
      naturality := fun {c d} φ b => by
        ext p
        have h : f.hom.app d (X.X.map φ p.2) = X'.X.map φ (f.hom.app c p.2) :=
          congrArg (fun m => m p.2) (f.hom.naturality φ)
        exact (congrArg (fun q => a.1.app d (b ≫ φ) (_, q)) h).trans
            (congrArg (fun m => m (p.1, f.hom.app c p.2)) (a.1.naturality φ b)) },
    fun c b z p => by
      have h : f.hom.app c (HigherCat.smulApp BZTwo.X X.X z p.2) =
          HigherCat.smulApp BZTwo.X X'.X z (f.hom.app c p.2) :=
        congrArg (fun m => m.app c (z, p.2)) (IsModHom.smul_hom (A := BZTwo.{u}.X) (f := f.hom))
      exact (congrArg (fun q => a.1.app c b
        (HigherCat.smulApp BZTwo.X _ z p.1, q)) h).trans (a.2 c b z (p.1, f.hom.app c p.2))⟩

/-- A map of superspaces as a point of the space of equivariant maps: composed with the projection
from the product with the universal space. -/
noncomputable def toMapSpace {X Y : Superspace.{u}} [SSet.KanComplex Y.X] (f : X ⟶ Y) : (mapSpace X Y) _⦋0⦌ :=
  ⟨{ app := fun c _ => ↾fun p => f.hom.app c p.2
     naturality := fun {c d} φ _ => by
       ext p
       exact congrArg (fun m => m p.2) (f.hom.naturality φ) },
    fun c _ z p => congrArg (fun m => m.app c (z, p.2))
      (IsModHom.smul_hom (A := BZTwo.{u}.X) (f := f.hom))⟩

/-- Two morphisms of superspaces into a Kan complex are homotopic as maps of superspaces: the
points that they give in the space of equivariant maps lie in one path component.

See more: dhjnppry-classification-fusion-2 p.9
Convention: homotopy is taken in the space of homotopy equivariant maps, whose target is a Kan complex. -/
def Homotopic {X Y : Superspace.{u}} [SSet.KanComplex Y.X] (f g : X ⟶ Y) : Prop :=
  SSet.π₀.mk (toMapSpace f) = SSet.π₀.mk (toMapSpace g)

end Superspace

end HigherFusion
