/-
Automorphisms at ends and letters carried along the scan of a path.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.Bridge

/-!
# Paths on ends and letters

Along a path the automorphisms of the forest of ends and letters are carried layer by layer, and
on the values of states they are conjugated by the cell of the scan of the path.

## Main definitions

* `Push.scanPathEnds`: automorphisms carried along a path.
* `Push.castEnds`: the same automorphisms at an equal state.

## Main results

* `Push.endsHom_scanPathEnds`, `Push.endsHom_castEnds`, `Push.scanEnds_castEnds`.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon.SymmetricMonoidalBicategoryData (Layer Layers)

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)

/-- The automorphisms of the forest of the ends and letters of a state. -/
abbrev EndsAut {L : List PUnit.{u + 1}} (s : State L) : Type w :=
  Aut (Forest.openForest D.mul D.unit s.count (endsColouring s.pairs s.colouring))

/-- Automorphisms of the forest of ends and letters carried along a path. -/
def scanPathEnds : {L L' : List PUnit.{u + 1}} → (p : Layers RibbonLayer L L') → (t : State L') →
    EndsAut D t →* EndsAut D (scanPath p t)
  | _, _, .nil _, _ => MonoidHom.id _
  | _, _, .cons f p, t => (scanEnds D f (scanPath p t)).comp (scanPathEnds p t)

/-- The automorphisms of an equal state. -/
def castEnds {L : List PUnit.{u + 1}} {s s' : State L} (e : s = s') : EndsAut D s →* EndsAut D s' :=
  e ▸ MonoidHom.id _

variable {D}

/-- At an equal state nothing changes. -/
@[simp]
theorem castEnds_rfl {L : List PUnit.{u + 1}} {s : State L} (x : EndsAut D s) :
    castEnds D (rfl : s = s) x = x :=
  rfl

/-- A scan commutes with the change to an equal state. -/
theorem scanEnds_castEnds {L L' : List PUnit.{u + 1}} (f : Layer RibbonLayer L L')
    {s s' : State L'} (e : s = s') (x : EndsAut D s) :
    scanEnds D f s' (castEnds D e x) =
      castEnds D (congrArg (scanState f) e) (scanEnds D f s x) := by
  subst e
  rfl

/-- Changes to equal states compose. -/
theorem castEnds_castEnds {L : List PUnit.{u + 1}} {r s t : State L} (e : r = s) (e' : s = t)
    (x : EndsAut D r) : castEnds D e' (castEnds D e x) = castEnds D (e.trans e') x := by
  subst e
  subst e'
  rfl

/-- An automorphism of an equal state on values. -/
theorem endsHom_castEnds {L : List PUnit.{u + 1}} {s s' : State L} (e : s = s')
    (x : EndsAut D s) :
    (endsHom D s'.pairs s'.colouring (castEnds D e x)).hom =
      eqToHom (congrArg (fun z => State.value D z) e).symm ≫
        (endsHom D s.pairs s.colouring x).hom ≫
          eqToHom (congrArg (fun z => State.value D z) e) := by
  subst e
  simp

/-- **Along a path the values are conjugated by the cell of its scan.** -/
theorem endsHom_scanPathEnds (he : HasEndsLaws.{w, v, u₁, u} D) :
    ∀ {L L' : List PUnit.{u + 1}} (p : Layers RibbonLayer L L') (t : State L') (x : EndsAut D t),
      (endsHom D (scanPath p t).pairs (scanPath p t).colouring (scanPathEnds D p t x)).hom =
        (pathCell D p t).inv ≫ pathValue D p ◁ (endsHom D t.pairs t.colouring x).hom ≫
          (pathCell D p t).hom
  | _, _, .nil _, t, x => by
    have key : ∀ {a b : N.carrier} {V : a ⟶ b} (z : V ⟶ V),
        z = (λ_ V).inv ≫ 𝟙 a ◁ z ≫ (λ_ V).hom := fun z => by simp
    exact key _
  | _, _, .cons f p, t, x => by
    have key : ∀ {a b c : N.carrier} {P : a ⟶ b} {Q : b ⟶ c} {d : N.carrier} {V : c ⟶ d}
        {W : b ⟶ d} {S : a ⟶ d} (k : Q ≫ V ≅ W) (s : P ≫ W ≅ S) (z : V ⟶ V),
        s.inv ≫ P ◁ (k.inv ≫ Q ◁ z ≫ k.hom) ≫ s.hom =
          (α_ P Q V ≪≫ whiskerLeftIso P k ≪≫ s).inv ≫ (P ≫ Q) ◁ z ≫
            (α_ P Q V ≪≫ whiskerLeftIso P k ≪≫ s).hom := fun k s z => by simp
    refine (he.scan f (scanPath p t) (scanPathEnds D p t x)).trans ?_
    rw [endsHom_scanPathEnds he p t x]
    exact key _ _ _

end BordismPresentation.Push
