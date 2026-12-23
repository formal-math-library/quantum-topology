import Canon.HigherCat.EquivariantWeakEquivalence
import Canon.HigherFusion.FusionTwo.Classification.NondegenerateSpace
import Canon.HigherFusion.FusionTwo.Classification.Witt
import Canon.HigherFusion.FusionTwo.Classification.WittClass.Delooping

/-!
# The class of a braided fusion category in the Witt space

A braided fusion category `A` with Müger centre `sVect` is an object of the 4-groupoid
`Witt(sVect)`, where it is represented by its one-object delooping.  This gives the map `[-]` from
`BMF1C^ndeg(sVect)` to `Witt(sVect)`.

## Main definition

* `HigherFusion.IsWittClass`: being the map `[-]`, between models of the two superspaces.
-/

universe u

open CategoryTheory

namespace HigherFusion

variable {k : Type u} [Field k]

/-- The one-object delooping carries the parity to the parity. -/
theorem delooping_map_parity (A : SVectNondegenerate k) :
    (delooping k).map (SVectNondegenerate.parityAction.app A) =
      (WittContext.parityAction 0).app ((delooping k).obj A) := by
  have h (X : WittContext.{u, u} k 0) :
      WittContext.endUnitFunctor.map ((WittContext.parityAction 0).app X) =
        SVectNondegenerate.parityAction.app (WittContext.endUnitFunctor.obj X) :=
    SVectNondegenerate.Hom.ext' rfl HEq.rfl (fun _ _ => HEq.rfl) fun _ => HEq.rfl
  obtain ⟨η, hη⟩ := (exists_delooping k).choose_spec
  exact ((hη _).2 _ _).unique (η.naturality _).symm ((congrArg (η.app _ ≫ ·) (h _)).trans
    (SVectNondegenerate.parityAction.naturality (η.app _)))

/-- The superspaces `B` and `W` are models of `BMF1C^ndeg(sVect)` and of `Witt(sVect)`, by the
equivalences `v` and `w`, and the equivariant map `Br` between them is the map `[-]`, which sends a
braided fusion category to itself as an object of `Witt(sVect)`: up to homotopy of maps of
superspaces, `Br` sends a braided fusion category to the vertex at its one-object delooping, and a
string of compatible braided equivalences to the path that it gives.  Any functorial contexts with
the categories as endomorphisms of their units give the same map (`HigherFusion.isWittClass_iff`),
and up to homotopy there is only one
(`FurtherProofs.MultifusionClassification.homotopic_of_isWittClass`).  The space `Witt(sVect)` is
the homotopy fibre at `sVect` of the Müger centre on the 4-groupoid of objects of the Morita
4-category of braided multifusion categories
(`HigherFusion.WittContext.isHomotopyPullback_moritaObjects`).

See more: dhjnppry-classification-fusion-2 p.9
See more: dhjnppry-classification-fusion-2 p.46
Convention: `[-]` is a map of homotopy types, so a property of a map between models; strings of equivalences already carry the homotopy type of `BMF1C^ndeg(sVect)`, so the property determines the map up to homotopy. -/
structure IsWittClass {B W : Superspace.{u + 1}} [SSet.KanComplex W.X]
    (v : nondegenerateSpace k ⟶ B) (w : witt k ⟶ W) (Br : B ⟶ W) : Prop where
  /-- `B` is a model of `BMF1C^ndeg(sVect)`. -/
  isWeakEquivalence_left : HigherCat.IsEquivariantWeakEquivalence v
  /-- `W` is a model of `Witt(sVect)`. -/
  isWeakEquivalence_right : HigherCat.IsEquivariantWeakEquivalence w
  /-- `Br` sends each category to the vertex of `Witt(sVect)` at its delooping. -/
  homotopic : Superspace.Homotopic (ofStrings k ≫ v ≫ Br)
    (IdInvolution.superspaceMap (delooping k) delooping_map_parity ≫ wittClass k ≫ w)

end HigherFusion
