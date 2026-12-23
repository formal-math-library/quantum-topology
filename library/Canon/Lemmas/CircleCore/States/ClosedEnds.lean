/-
The second parts of pairs of 2-morphisms.
-/
import Canon.Lemmas.CircleCore.States.SpaceSpans
import Canon.Lemmas.CobordismLurie.HomotopyBicategory.DoubleNerve
import Canon.Lemmas.FurtherTheory.FusionLoops.Scalars.Calculus

/-!
# Second parts of pairs

The second part of a pair of 2-morphisms whose ends have trivial second part is an endomorphism of
the identity of the unit.

## Main definition and result

* `AdditionalLemmas.CircleCore.closedEnds`: endomorphisms of an identity that comes from the unit.
* `AdditionalLemmas.CircleCore.homSide_comp_toClosedTwo`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace HigherFusion

noncomputable section

namespace AdditionalLemmas.CircleCore

variable {U X Y : NUpleSimplicialSpace.{0} 3}

/-- The 2-morphisms between 1-morphisms that come from `U`, as closed 2-morphisms. -/
def closedEnds (u : U ⟶ X) {e : U.Obj} {x : X.Obj} {i i' : (X.homSpace x x).Obj}
    (he : objMap (𝟙 X) x = objMap u e)
    (hi : objMap (homSpaceMapOfEq (𝟙 X) he he) i = objMap (homSpaceMap u e e) (U.idHom e))
    (hi' : objMap (homSpaceMapOfEq (𝟙 X) he he) i' = objMap (homSpaceMap u e e) (U.idHom e)) :
    (X.homSpace x x).homSpace i i' ⟶ closedTwo u :=
  twoHomMap (𝟙 X) he he hi hi' ≫ toClosedTwo u (U.idHom e) (U.idHom e)

/-- Other names of the ends. -/
theorem closedEnds_congr {u : U ⟶ X} {e : U.Obj} {x : X.Obj} {i i' : (X.homSpace x x).Obj}
    (he : objMap (𝟙 X) x = objMap u e)
    (hi : objMap (homSpaceMapOfEq (𝟙 X) he he) i = objMap (homSpaceMap u e e) (U.idHom e))
    (hi' : objMap (homSpaceMapOfEq (𝟙 X) he he) i' = objMap (homSpaceMap u e e) (U.idHom e))
    (h : objMap (𝟙 _) i = i') :
    homSpaceMapOfEq (𝟙 _) h h ≫ closedEnds u he hi' hi' = closedEnds u he hi hi := by
  obtain rfl : i = i' := h
  exact (congrArg (· ≫ closedEnds u he hi hi) (homSpaceMapOfEq_id i i _ _)).trans
    (Category.id_comp _)

/-- **The second parts of pairs of 2-morphisms** depend on the map of the second parts alone. -/
theorem homSide_comp_toClosedTwo {zero : X ⟶ U} {unit : U ⟶ X} (p : PairMaps zero unit Y)
    (hU : ∀ K L, Subsingleton ((U.obj K).obj L)) {a b : X.Obj} {a' b' : Y.Obj}
    (ha : objMap p.incl a = a') (hb : objMap p.incl b = b') {f f' : (X.homSpace a b).Obj}
    {k k' : (Y.homSpace a' b').Obj} (hf : objMap (homSpaceMapOfEq p.incl ha hb) f = k)
    (hf' : objMap (homSpaceMapOfEq p.incl ha hb) f' = k') {e : U.Obj} {x : X.Obj}
    {i i' : (X.homSpace x x).Obj} (he : objMap (𝟙 X) x = objMap unit e)
    (hi : objMap (homSpaceMapOfEq (𝟙 X) he he) i = objMap (homSpaceMap unit e e) (U.idHom e))
    (hi' : objMap (homSpaceMapOfEq (𝟙 X) he he) i' = objMap (homSpaceMap unit e e) (U.idHom e))
    (h₁ : objMap p.side a' = x) (h₂ : objMap p.side b' = x)
    (h₃ : objMap (homSpaceMapOfEq p.side h₁ h₂) k = i)
    (h₄ : objMap (homSpaceMapOfEq p.side h₁ h₂) k' = i') :
    p.homSide ha hb hf hf' ≫ toClosedTwo unit (objMap (homSpaceMap zero a b) f)
        (objMap (homSpaceMap zero a b) f') =
      twoHomMap p.side h₁ h₂ h₃ h₄ ≫ closedEnds unit he hi hi' := by
  have hs (d d' : U.Obj) : Subsingleton (U.homSpace d d').Obj :=
    CobordismLurie.subsingleton_homSpace_obj_of_subsingleton U hU d d' _ _
  have key {d d' : U.Obj} (h : d = e) (h' : d' = e) (g : (U.homSpace d d').Obj) :
      g ≍ U.idHom e := by
    subst h h'
    exact heq_of_eq ((hs _ _).elim _ _)
  have h₀ (d : U.Obj) : d = e := (hU _ _).elim _ _
  unfold closedEnds PairMaps.homSide
  refine Eq.trans ?_ (FurtherTheory.FusionLoops.HigherFusion.twoHomMap_comp_assoc
    _ _ _ _ _ _ _ _ _ _ _).symm
  exact FurtherTheory.FusionLoops.HigherFusion.twoHomMap_comp_toClosedTwo_congr
    (Category.comp_id _).symm (h₀ _) (h₀ _) (key (h₀ _) (h₀ _) _) (key (h₀ _) (h₀ _) _)
    _ _ _ _ _ _ _ _

end AdditionalLemmas.CircleCore

end
