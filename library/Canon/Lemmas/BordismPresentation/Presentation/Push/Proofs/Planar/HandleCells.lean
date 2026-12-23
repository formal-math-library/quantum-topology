/-
Loops inserted in the path of a row of handles and their values on states.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.HeadSteps
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.EndsValues
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.HandleRow
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.SegmentCommute

/-!
# Twists in the path of a row of handles

A twist between two layers of the path of a row of handles scans to the twist of a letter behind
the ends of the pairs scanned so far, carried along the layers before it.  So a twist in the
middle of a torus of the right tube is the right end of its pair.

## Main definitions

* `Push.behindCell`: a loop of a list inserted before a path.
* `Push.torusTwistCell`: twists in the middle of tori.
* `Push.HasRowValue`: the conjugate of a cell of a row of handles by its scan.

## Main results

* `Push.hasRowValue_rightTube`.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon.SymmetricMonoidalBicategoryData (nest Layer Layers tensorId tensorHom tensorHom₂)
open BordismPresentation.Generation

noncomputable section

namespace BordismPresentation.Push

open MappingClass Planar

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N}

/-- A cell of an empty path inserted before a path. -/
def behindCell {L L' : List PUnit.{u + 1}} (S : Layers RibbonLayer L L')
    (m : pathValue D (.nil L) ⟶ pathValue D (.nil L)) : pathValue D S ⟶ pathValue D S :=
  (λ_ _).inv ≫ m ▷ pathValue D S ≫ (λ_ _).hom

/-- An inserted cell is conjugated to itself read at the scanned state. -/
theorem conjugateCell_behindCell {L L' : List PUnit.{u + 1}} (S : Layers RibbonLayer L L')
    (m : pathValue D (.nil L) ⟶ pathValue D (.nil L)) (t : State L') :
    conjugateCell (behindCell S m) t =
      conjugateCell (p := .nil L) (q := .nil L) m (scanPath S t) := by
  have key : ∀ {a b c : N.carrier} {P : a ⟶ b} {V : b ⟶ c} {W : a ⟶ c} (k : P ≫ V ≅ W)
      (η : 𝟙 a ⟶ 𝟙 a), k.inv ≫ inLoop η P ▷ V ≫ k.hom = inLoop η W := by
    intro a b c P V W k η
    rw [← inLoop_comp₁, inLoop_natural, Iso.inv_hom_id_assoc]
  exact key (pathCell D S t) m

/-- A twist at the second letter is the loop of that letter behind the first. -/
theorem conjugateCell_liftTwistBehind {q : ℕ} (c d : Fin q) {L : List PUnit.{u + 1}}
    (cs : NestColouring q L) (ps : List (Fin q × Fin q)) :
    conjugateCell (p := .nil (letter :: letter :: L)) (q := .nil (letter :: letter :: L))
        (liftOneCell (p := .nil (letter :: L)) (q := .nil (letter :: L)) letter
          (twistHead D L).hom)
        (⟨q, (c, d, cs), ps⟩ : State (letter :: letter :: L)) =
      (endsHom D ps (L := letter :: letter :: L) (c, d, cs)
        (endsBehind D ps (L := letter :: letter :: L) (c, d, cs)
          (behindLetter (Forest.act D.mul q c) _
            (letterLoop (Forest.act D.mul q d) (Forest.openForest D.mul D.unit q cs)
              D.twist)))).hom := by
  rw [endsHom_endsBehind]
  have hy : (tensorId _ _).inv ≫ tensorHom₂ (𝟙 (𝟙 D.obj)) (twistHead D L).hom ≫
      (tensorId _ _).hom =
        liftOneCell (p := .nil (letter :: L)) (q := .nil (letter :: L)) letter
          (twistHead D L).hom := rfl
  rw [← hy]
  refine whiskerLoop (Forest.act D.mul q c) (tail D ps) ?_
  have h := tensorHom₂_inLoop_right (a := D.obj)
    (g := cons (Forest.act D.mul q d) (Forest.openForest D.mul D.unit q cs)) (twistHead D L).hom
  have hl : (letterLoop (Forest.act D.mul q d) (Forest.openForest D.mul D.unit q cs)
      (D.twist : Aut (𝟙 D.obj))).hom = inLoop (twistHead D L).hom _ := letterLoop_hom _ _ _
  show _ = _ ≫ tensorHom₂ (𝟙 (𝟙 D.obj)) (letterLoop (Forest.act D.mul q d)
    (Forest.openForest D.mul D.unit q cs) (D.twist : Aut (𝟙 D.obj))).hom
  rw [hl, h, inLoop, Iso.hom_inv_id_assoc]

variable {q : ℕ} (ps : List (Fin q × Fin q)) (h : D.RigidityLaw)

/-- A cell of the path of a row of handles scans to an automorphism of its ends and letter. -/
def HasRowValue (g : ℕ)
    (m : pathValue D (handlesPath.{w, v, u₁, u} D h g) ⟶
      pathValue D (handlesPath.{w, v, u₁, u} D h g))
    (x : Aut (row D.mul D.unit (0 : Fin (q + 1)) (newestEnds q g [letter.{u}]))) : Prop :=
  conjugateCell m (rowState ps 0 [letter]) =
    (endsHom D _ _ (castEnds D (scanPath_handles D h q g (olderPairs ps)).symm
      (frontHom D ps g [letter] x))).hom

/-- A loop of two letters in the middle of the torus `k`, trivial unless `1 ≤ k ≤ g`. -/
def torusTwistCell
    (m : pathValue D (.nil [letter.{u}, letter]) ⟶ pathValue D (.nil [letter, letter])) :
    (g : ℕ) → ℕ →
    (pathValue D (handlesPath.{w, v, u₁, u} D h g) ⟶
      pathValue D (handlesPath.{w, v, u₁, u} D h g))
  | g + 1, 1 =>
    Layer.eval (letterValue D) (fun f => layerValue D f) (.cons letter (.of (.pair []))) ◁
      Layer.eval (letterValue D) (fun f => layerValue D f) (.of (.pants [letter])) ◁
        behindCell (.cons (.of (.pants [])) (handlesPath D h g)) m
  | g + 1, k + 2 =>
    Layer.eval (letterValue D) (fun f => layerValue D f) (.cons letter (.of (.pair []))) ◁
      Layer.eval (letterValue D) (fun f => layerValue D f) (.of (.pants [letter])) ◁
        Layer.eval (letterValue D) (fun f => layerValue D f) (.of (.pants [])) ◁
          torusTwistCell m g (k + 1)
  | _ + 1, 0 => 𝟙 _
  | 0, _ => 𝟙 _

variable {ps h} (he : HasEndsLaws.{w, v, u₁, u} D)
include he

/-- A cell behind a layer scans to what the layer carries. -/
theorem conjugateCell_cons_ends {L L' L'' : List PUnit.{u + 1}} (f : Layer RibbonLayer L L')
    {p : Layers RibbonLayer L' L''} {m : pathValue D p ⟶ pathValue D p} {t : State L''}
    {s : State L'} (e : scanPath p t = s) {x : EndsAut D s}
    (hx : conjugateCell m t = (endsHom D _ _ (castEnds D e.symm x)).hom) :
    conjugateCell (p := .cons f p) (q := .cons f p)
        (f.eval (letterValue D) (fun g => layerValue D g) ◁ m) t =
      (endsHom D _ _ (castEnds D (s' := scanPath (.cons f p) t)
        (congrArg (scanState f) e).symm (scanEnds D f s x))).hom := by
  subst e
  rw [castEnds_rfl] at hx
  rw [conjugateCell_cons, hx]
  exact (he.scan f (scanPath p t) x).symm

/-- A cell behind the first two layers of a torus scans to what they carry. -/
theorem conjugateCell_openTorus {g : ℕ}
    {p : Layers RibbonLayer [letter.{u}, letter] [letter]} {m : pathValue D p ⟶ pathValue D p}
    (e : scanPath p (rowState ps 0 [letter]) = rowState ps g [letter, letter])
    {x : Aut (row D.mul D.unit (0 : Fin (q + 1)) (newestEnds q g [letter.{u}, letter]))}
    (hx : conjugateCell m (rowState ps 0 [letter]) =
      (endsHom D _ _ (castEnds D e.symm (frontHom D ps g _ x))).hom)
    (e' : rowState ps (g + 1) [letter.{u}] =
      scanPath (.cons (.cons letter (.of (.pair []))) (.cons (.of (.pants [letter])) p))
        (rowState ps 0 [letter])) :
    conjugateCell (p := .cons (.cons letter (.of (.pair []))) (.cons (.of (.pants [letter])) p))
        (q := .cons (.cons letter (.of (.pair []))) (.cons (.of (.pants [letter])) p))
        (Layer.eval (letterValue D) (fun f => layerValue D f) (.cons letter (.of (.pair []))) ◁
          Layer.eval (letterValue D) (fun f => layerValue D f) (.of (.pants [letter])) ◁ m)
        (rowState ps 0 [letter]) =
      (endsHom D _ _ (castEnds D e' (frontHom D ps (g + 1) _ (openTorusPull D g x)))).hom := by
  refine (conjugateCell_cons_ends he (.cons letter (.of (.pair [])))
    (p := .cons (.of (.pants [letter])) p) (congrArg (scanState (.of (.pants [letter]))) e)
    (conjugateCell_cons_ends he (.of (.pants [letter])) e hx)).trans ?_
  exact congrArg (fun y => Iso.hom (endsHom D _ _ (castEnds D _ y))) (scanEnds_openTorus ps g x)

omit he in
/-- A twist of the second letter of a row scans to the loop of that letter. -/
theorem conjugateCell_liftTwist_cast {L : List PUnit.{u + 1}} {g : ℕ}
    {s : State (letter :: letter :: L)} (e : s = rowState ps g (letter :: letter :: L)) :
    conjugateCell (p := .nil (letter :: letter :: L)) (q := .nil (letter :: letter :: L))
        (liftOneCell (p := .nil (letter :: L)) (q := .nil (letter :: L)) letter
          (twistHead D L).hom) s =
      (endsHom D _ _ (castEnds D e.symm (frontHom D ps g _ (rowBehind D g _
        (newestInterval D (letter :: letter :: L) 1 2))))).hom := by
  subst e
  rw [castEnds_rfl, ← endsBehind_rowState,
    show newestInterval D (letter :: letter :: L) 1 2 = behindLetter (Forest.act D.mul (q + 1) 0) _
      (letterLoop (Forest.act D.mul (q + 1) 0) _ (D.twist : Aut (𝟙 D.obj))) from
        congrArg (behindLetter _ _) (headSegment_zero L (constNest 0 L))]
  exact conjugateCell_liftTwistBehind (0 : Fin (q + 1)) 0 (constNest 0 L) _

/-- A row value behind a further torus. -/
theorem HasRowValue.torus {g : ℕ}
    {m : pathValue D (handlesPath.{w, v, u₁, u} D h g) ⟶
      pathValue D (handlesPath.{w, v, u₁, u} D h g)}
    {x : Aut (row D.mul D.unit (0 : Fin (q + 1)) (newestEnds q g [letter.{u}]))}
    (hx : HasRowValue ps h g m x) :
    HasRowValue ps h (g + 1)
      (Layer.eval (letterValue D) (fun f => layerValue D f) (.cons letter (.of (.pair []))) ◁
        Layer.eval (letterValue D) (fun f => layerValue D f) (.of (.pants [letter])) ◁
          Layer.eval (letterValue D) (fun f => layerValue D f) (.of (.pants [])) ◁ m)
      (torusPull D g x) := by
  have e := scanPath_handles D h q g (olderPairs ps)
  refine (conjugateCell_openTorus he (g := g) (p := .cons (.of (.pants [])) (handlesPath D h g))
    (congrArg (scanState (.of (.pants []))) e)
    (x := (rowLift D g (mergeMove D [])).pull x) ?_
    (scanPath_handles D h q (g + 1) (olderPairs ps)).symm)
  refine (conjugateCell_cons_ends he (.of (.pants [])) e hx).trans ?_
  exact congrArg (fun y => Iso.hom (endsHom D _ _ (castEnds D _ y)))
    (endsLift_frontHom ps g (mergeMove D []) x)

/-- A row value of a loop in the middle of the first torus. -/
theorem hasRowValue_middle {g : ℕ}
    {m : pathValue D (.nil [letter.{u}, letter]) ⟶ pathValue D (.nil [letter, letter])}
    {x : Aut (row D.mul D.unit (0 : Fin (q + 1)) (newestEnds q g [letter.{u}, letter]))}
    (hx : ∀ {s : State [letter.{u}, letter]} (e : s = rowState ps g [letter, letter]),
      conjugateCell (p := .nil [letter, letter]) (q := .nil [letter, letter]) m s =
        (endsHom D _ _ (castEnds D e.symm (frontHom D ps g _ x))).hom) :
    HasRowValue ps h (g + 1) (torusTwistCell h m (g + 1) 1) (openTorusPull D g x) := by
  have e : scanState (.of (.pants [])) (scanPath (handlesPath.{w, v, u₁, u} D h g)
      (rowState ps 0 [letter])) = rowState ps g [letter, letter] :=
    congrArg (scanState (.of (.pants []))) (scanPath_handles D h q g (olderPairs ps))
  exact conjugateCell_openTorus he (g := g) (p := .cons (.of (.pants [])) (handlesPath D h g)) e
    ((conjugateCell_behindCell (.cons (.of (.pants [])) (handlesPath D h g)) m _).trans (hx e))
    (scanPath_handles D h q (g + 1) (olderPairs ps)).symm

variable (hl : HasPlanarColourLaws D (q + 1)) (hf : HasFlipAbsorbed.{w, v, u₁, u} D q)
include hl hf

omit hf in
/-- **A twist at the second tube of the torus `k` is the right end of its pair.** -/
theorem hasRowValue_rightTube : ∀ (g k : ℕ), 1 ≤ k → k ≤ g →
    HasRowValue ps h g
      (torusTwistCell h (liftOneCell (p := .nil [letter]) (q := .nil [letter]) letter
        (twistHead D []).hom) g k)
      (newestInterval D (newestEnds q g [letter.{u}]) (2 * (g - k) + 1) (2 * (g - k) + 2))
  | g + 1, 1, _, _ => by
    have h₁ := hasRowValue_middle (h := h) (g := g) he
      (fun e => conjugateCell_liftTwist_cast (ps := ps) (L := []) e)
    rw [openTorusPull_second g] at h₁
    exact h₁
  | g + 1, k + 2, _, hk => by
    have h₁ := (hasRowValue_rightTube g (k + 1) (by omega) (by omega)).torus he
    rw [torusPull_intervalTwist_ends hl g (show 2 * (g - (k + 1)) + 1 ≤ 2 * (g - (k + 1)) + 2 by
      omega) (by omega)] at h₁
    rw [show g + 1 - (k + 2) = g - (k + 1) by omega]
    exact h₁
  | _, 0, hk, _ => absurd hk (Nat.not_succ_le_zero 0)
  | 0, k + 1, _, hk => absurd hk (Nat.not_succ_le_zero k)

end BordismPresentation.Push
