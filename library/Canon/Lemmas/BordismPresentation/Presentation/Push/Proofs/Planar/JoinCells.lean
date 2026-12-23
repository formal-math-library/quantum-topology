/-
The tube joining two tori as a loop in the path of a row of handles.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.HandleTwists
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.JoinEnds

/-!
# The tube joining two tori in the path

Opened by the left Frobeniusator the segment `m ≫ Δ` between two tori has three letters in the
middle, and the twist II is the loop of the second.  When the Frobeniusator stands for an exact
cell of paths, that loop read through the cell scans to the word joining the pairs of the two tori,
which the later tori and the cup keep.

## Main definitions

* `Push.segmentPath`, `Push.openedPath`: the segment and its opening.
* `Push.openedCell`, `Push.segmentCell`: the loop of the middle letter, and read on the segment.
* `Push.joinCell`: a cell of the segment between two tori in the path of a row of handles.

## Main results

* `Push.hasRowValue_joinCell`: the joining word is the value.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon.SymmetricMonoidalBicategoryData (Layer Layers)
open BordismPresentation.Generation

noncomputable section

namespace BordismPresentation.Push

open MappingClass Planar

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N}

/-- The layers of the segment between two tori. -/
abbrev segmentPath : Layers RibbonLayer.{u} [letter, letter] [letter, letter] :=
  .cons (.of (.pants []))
    (.cons (.cons letter (.of (.pair []))) (.cons (.of (.pants [letter])) (.nil _)))

/-- The segment opened by the left Frobeniusator. -/
abbrev openedPath : Layers RibbonLayer.{u} [letter, letter] [letter, letter] :=
  .cons (.cons letter (.cons letter (.of (.pair []))))
    (.cons (.cons letter (.of (.pants [letter]))) (.cons (.of (.pants [letter])) (.nil _)))

variable (D) in
/-- The twist of the middle letter of the opened segment. -/
def openedCell : pathValue D openedPath.{u} ⟶ pathValue D openedPath.{u} :=
  Layer.eval (letterValue D) (fun f => layerValue D f)
      (.cons letter (.cons letter (.of (.pair [])))) ◁
    Layer.eval (letterValue D) (fun f => layerValue D f)
        (.cons letter (.of (.pants [letter]))) ◁
      behindCell (.cons (.of (.pants [letter])) (.nil _))
        (liftOneCell (p := .nil [letter, letter]) (q := .nil [letter, letter]) letter
          (twistHead D [letter]).hom)

/-- That twist read on the segment. -/
def segmentCell (n : pathValue D openedPath.{u} ≅ pathValue D segmentPath.{u}) :
    pathValue D segmentPath.{u} ⟶ pathValue D segmentPath.{u} :=
  n.inv ≫ openedCell D ≫ n.hom

/-- A cell of the segment behind the torus `k` in the path, trivial unless `1 ≤ k < g`. -/
def joinCell (h : D.RigidityLaw) (m : pathValue D segmentPath.{u} ⟶ pathValue D segmentPath.{u}) :
    (g : ℕ) → ℕ →
    (pathValue D (handlesPath.{w, v, u₁, u} D h g) ⟶
      pathValue D (handlesPath.{w, v, u₁, u} D h g))
  | g + 1, k + 2 =>
    Layer.eval (letterValue D) (fun f => layerValue D f) (.cons letter (.of (.pair []))) ◁
      Layer.eval (letterValue D) (fun f => layerValue D f) (.of (.pants [letter])) ◁
        Layer.eval (letterValue D) (fun f => layerValue D f) (.of (.pants [])) ◁
          joinCell h m g (k + 1)
  | g + 2, 1 =>
    Layer.eval (letterValue D) (fun f => layerValue D f) (.cons letter (.of (.pair []))) ◁
      Layer.eval (letterValue D) (fun f => layerValue D f) (.of (.pants [letter])) ◁
        appendCell m (.cons (.of (.pants [])) (handlesPath D h g))
  | 1, 1 => 𝟙 _
  | _ + 1, 0 => 𝟙 _
  | 0, _ => 𝟙 _

/-- A cell which scans to an equality carries values unchanged. -/
theorem conjugateCell_exact {L L' : List PUnit.{u + 1}} {p p' : Layers RibbonLayer L L'}
    (n : pathValue D p ≅ pathValue D p') (m : pathValue D p ⟶ pathValue D p) {t : State L'}
    (e : scanPath p t = scanPath p' t)
    (hn : conjugateCell n.hom t = eqToHom (congrArg (fun z => State.value D z) e))
    {x : EndsAut D (scanPath p t)} (hx : conjugateCell m t = (endsHom D _ _ x).hom) :
    conjugateCell (n.inv ≫ m ≫ n.hom) t = (endsHom D _ _ (castEnds D e x)).hom := by
  have h₁ : conjugateCell n.inv t = eqToHom (congrArg (fun z => State.value D z) e).symm := by
    have k : conjugateCell n.inv t ≫ conjugateCell n.hom t = 𝟙 _ := by
      rw [← conjugateCell_comp, n.inv_hom_id, conjugateCell_id]
    rw [hn, comp_eqToHom_iff, Category.id_comp] at k
    exact k
  rw [conjugateCell_comp, conjugateCell_comp, h₁, hx, hn, endsHom_castEnds]

/-- The pair of the opened segment and its merge carry a row behind the ends. -/
theorem scanEnds_opened {q : ℕ} (ps : List (Fin q × Fin q)) (g : ℕ)
    (z : Aut (row D.mul D.unit (0 : Fin (q + 1)) [letter.{u}, letter, letter])) :
    scanEnds D (.cons letter (.cons letter (.of (.pair []))))
        (rowState ps g [letter.{u}, letter, letter, letter])
        (scanEnds D (.cons letter (.of (.pants [letter])))
          (rowState ps g [letter.{u}, letter, letter])
          (frontHom D ps g _ (rowBehind D g [letter.{u}, letter, letter] z))) =
      frontHom D ps (g + 1) [letter.{u}, letter] (rowBehind D g
        [letter.{u}, letter, letter, letter] ((pairPastTwoMove D q).pull
          (((mergeMove D [letter.{u}]).lift (p := Forest.act D.mul (q + 1) 0)).pull z))) := by
  let M : Move (row D.mul D.unit (0 : Fin (q + 1)) [letter.{u}, letter, letter])
      (row D.mul D.unit (0 : Fin (q + 1)) [letter.{u}, letter, letter, letter]) :=
    (mergeMove D (q := q) [letter.{u}]).lift
  have h₁ : scanEnds D (.cons letter (.of (.pants [letter])))
      (rowState ps g [letter.{u}, letter, letter]) (frontHom D ps g _
        (rowBehind D g [letter.{u}, letter, letter] z)) =
      frontHom D ps g [letter.{u}, letter, letter, letter]
        (rowBehind D g [letter.{u}, letter, letter, letter] (M.pull z)) :=
    (endsLift_frontHom ps g M _).trans (congrArg _ (rowLift_rowBehind g M z))
  rw [h₁]
  exact (endsLift_frontHom ps g (pairPastTwoMove D q) _).trans
    (congrArg _ (rowLift_rowBehind g (pairPastTwoMove D q) _))

/-- A cell in front of a further path, read at a state equal to the one it scans to. -/
theorem conjugateCell_appendCell_cast {L L' L'' : List PUnit.{u + 1}}
    {p : Layers RibbonLayer L L'} {m : pathValue D p ⟶ pathValue D p}
    (r : Layers RibbonLayer L' L'') {t : State L''} {s : State L'} (e : scanPath r t = s)
    {s' : State L} (es : scanPath p s = s') {x : EndsAut D s'}
    (hx : conjugateCell m s = (endsHom D _ _ (castEnds D es.symm x)).hom)
    (e' : scanPath (p.append r) t = s') :
    conjugateCell (appendCell m r) t = (endsHom D _ _ (castEnds D e'.symm x)).hom := by
  subst es
  exact conjugateCell_appendCell r e hx e'

variable {q : ℕ} (he : HasEndsLaws.{w, v, u₁, u} D)
  (hr : D.IsRibbon)
  (hh : BalancedPseudomonoid.HexagonLaw' N.symmetric.hexagonators D.mul D.assoc D.braid)
  (hl : HasPlanarColourLaws D (q + 1))
  (ha : ∀ L : List PUnit.{u + 1}, IsMergeAssociative D (Forest.merge D.mul D.assoc (q + 1) 0)
    (row D.mul D.unit (0 : Fin (q + 1)) L))
  (hb : ∀ L : List PUnit.{u + 1}, IsExchangeAbsorbed D (Forest.merge D.mul D.assoc (q + 1) 0)
    (Forest.pass D.mul D.assoc D.braid (q + 1) 0 0) (row D.mul D.unit (0 : Fin (q + 1)) L))
  (hf : HasFlipAbsorbed.{w, v, u₁, u} D q)
  (hs : ∀ L : List PUnit.{u + 1},
    ((flipMove D q L).lift (p := Forest.act D.mul (q + 1) 0)).pull
        ((mergeMove D (letter :: L)).pull (newestInterval D (letter :: letter :: L) 0 1)) =
      skipTwist D q (letter :: letter :: letter :: L) 0 3)
  (ps : List (Fin q × Fin q))
include he hr hh hl ha hb hf hs

/-- **The twist of the opened segment scans to the word joining the new pair to the letters.** -/
theorem conjugateCell_openedCell (g : ℕ) :
    conjugateCell (openedCell D) (rowState ps g [letter.{u}, letter]) =
      (endsHom D _ _ (frontHom D ps (g + 1) [letter.{u}, letter] (rowBehind D g
        [letter.{u}, letter, letter, letter]
        (joinElement (newestInterval D [letter.{u}, letter, letter, letter]) 0)))).hom := by
  let I₂ := newestInterval D (q := q) [letter.{u}, letter]
  let I₃ := newestInterval D (q := q) [letter.{u}, letter, letter]
  let I₄ := newestInterval D (q := q) [letter.{u}, letter, letter, letter]
  let y := frontHom D ps g _ (rowBehind D g [letter.{u}, letter, letter] (I₃ 1 2))
  have h₀ : conjugateCell (behindCell (.cons (.of (.pants [letter])) (.nil _))
      (liftOneCell (p := .nil [letter, letter]) (q := .nil [letter, letter]) letter
        (twistHead D [letter]).hom)) (rowState ps g [letter.{u}, letter]) =
      (endsHom D _ _ y).hom := by
    refine (conjugateCell_behindCell _ _ _).trans ?_
    exact (conjugateCell_liftTwist_cast (ps := ps) (g := g) (L := [letter.{u}]) rfl).trans rfl
  have h₂ := conjugateCell_cons_ends he (.cons letter (.cons letter (.of (.pair []))))
    (p := .cons (.cons letter (.of (.pants [letter]))) (.cons (.of (.pants [letter])) (.nil _)))
    (t := rowState ps g [letter.{u}, letter]) rfl
    (conjugateCell_cons_ends he (.cons letter (.of (.pants [letter])))
      (p := .cons (.of (.pants [letter])) (.nil _))
      (t := rowState ps g [letter.{u}, letter]) rfl h₀)
  refine h₂.trans (congrArg (fun z => Iso.hom (endsHom D _ _ z)) ?_)
  rw [← pull_pairPastTwo hr hh hl ha hb hf hs]
  refine (scanEnds_opened ps g _).trans (congrArg _ (congrArg _ ?_))
  rw [show I₃ 1 2 = behindLetter _ _ (I₂ 0 1) from rfl, Move.pull_lift (mergeMove D [letter.{u}])]
  exact congrArg (pairPastTwoMove D q).pull
    (congrArg (behindLetter _ _) (intervalTwist_merge [letter.{u}] 0).symm)

omit he in
/-- **The last two layers of a torus keep the joining word.** -/
theorem openTorusPull_join (g : ℕ) :
    openTorusPull D (q := q) (g + 1) (rowBehind D g [letter.{u}, letter, letter, letter]
        (joinElement (newestInterval D [letter.{u}, letter, letter, letter]) 0)) =
      joinElement (newestInterval D (newestEnds q (g + 2) [letter.{u}])) g := by
  let P := Forest.act D.mul (q + 1) 0
  let M : Move (row D.mul D.unit (0 : Fin (q + 1)) [letter.{u}, letter, letter, letter])
      (row D.mul D.unit (0 : Fin (q + 1)) [letter.{u}, letter, letter, letter, letter]) :=
    ((mergeMove D (q := q) [letter.{u}]).lift (p := P)).lift
  let F : Move (row D.mul D.unit (0 : Fin (q + 1)) [letter.{u}, letter, letter, letter, letter])
      (row D.mul D.unit (0 : Fin (q + 1)) [letter.{u}, letter, letter, letter, letter]) :=
    ((pairPastMove.{w, v, u₁, u} D q).lift (p := P)).lift
  show (rowLift D g F).pull ((rowLift D g M).pull _) = _
  rw [rowLift_rowBehind g M, rowLift_rowBehind g F]
  rw [pull_openTorus_join hr hh hl ha hb hf hs]
  exact map_joinElement (rowBehind D g [letter.{u}, letter, letter, letter, letter])
    (I' := newestInterval D (newestEnds q (g + 2) [letter.{u}])) (i := g) (j := 0)
    fun s t _ _ _ => rowBehind_intervalTwist g [letter.{u}, letter, letter, letter, letter] s t

variable {h : D.RigidityLaw}

/-- **The segment behind the torus `k` scans to the word joining its pair to the next.** -/
theorem hasRowValue_joinCell (n : pathValue D openedPath.{u} ≅ pathValue D segmentPath.{u})
    (hn : ∀ t, ∃ e : scanPath openedPath.{u} t = scanPath segmentPath.{u} t,
      conjugateCell n.hom t = eqToHom (congrArg (fun z => State.value D z) e)) :
    ∀ (g k : ℕ), 1 ≤ k → k < g →
      HasRowValue ps h g (joinCell h (segmentCell n) g k)
        (joinElement (newestInterval D (newestEnds q g [letter.{u}])) (g - 1 - k))
  | g + 2, 1, _, _ => by
    let r : Layers RibbonLayer.{u} [letter, letter] [letter] :=
      .cons (.of (.pants [])) (handlesPath D h g)
    have er : scanPath r (rowState ps 0 [letter]) = rowState ps g [letter, letter] :=
      congrArg (scanState (.of (.pants []))) (scanPath_handles D h q g (olderPairs ps))
    obtain ⟨e, hn'⟩ := hn (rowState ps g [letter.{u}, letter])
    let x := rowBehind D g [letter.{u}, letter, letter, letter]
      (joinElement (newestInterval D (q := q) [letter.{u}, letter, letter, letter]) 0)
    have hI : conjugateCell (segmentCell n) (rowState ps g [letter.{u}, letter]) =
        (endsHom D _ _ (frontHom D ps (g + 1) [letter.{u}, letter] x)).hom :=
      conjugateCell_exact n (openedCell D) e hn'
        (conjugateCell_openedCell he hr hh hl ha hb hf hs ps g)
    have e' : scanPath (segmentPath.{u}.append r) (rowState ps 0 [letter]) =
        rowState ps (g + 1) [letter, letter] :=
      (scanPath_append segmentPath r _).trans
        (congrArg (fun s => scanPath segmentPath.{u} s) er)
    have es : scanPath segmentPath.{u} (rowState ps g [letter, letter]) =
        rowState ps (g + 1) [letter, letter] := rfl
    have h₁ := conjugateCell_appendCell_cast (m := segmentCell n) r er es
      (x := frontHom D ps (g + 1) [letter.{u}, letter] x) hI e'
    have h₂ := conjugateCell_openTorus he (ps := ps) (g := g + 1) (p := segmentPath.{u}.append r)
      e' (x := x) h₁ (scanPath_handles D h q (g + 2) (olderPairs ps)).symm
    rw [openTorusPull_join hr hh hl ha hb hf hs g] at h₂
    rw [show g + 2 - 1 - 1 = g by omega]
    exact h₂
  | g + 1, k + 2, _, hk => by
    have h₁ := (hasRowValue_joinCell n hn g (k + 1) (by omega) (by omega)).torus he
    rw [map_joinElement (torusPull D g) (I' := newestInterval D (newestEnds q (g + 1) [letter.{u}]))
      (i := 0) (j := g - 1 - (k + 1)) fun s t _ hst ht => (by
        rw [Nat.mul_zero, Nat.zero_add, Nat.zero_add]
        exact torusPull_intervalTwist_ends hl g hst (by omega)), Nat.zero_add] at h₁
    rw [show g + 1 - 1 - (k + 2) = g - 1 - (k + 1) by omega]
    exact h₁
  | 1, 1, _, hk => absurd hk (lt_irrefl 1)
  | _ + 1, 0, hk, _ => absurd hk (Nat.not_succ_le_zero 0)
  | 0, _, _, hk => absurd hk (Nat.not_lt_zero _)

end BordismPresentation.Push
