/-
The moves of letters of layers, and what a scan does to the forest of the ends and letters.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.EndsMoves

/-!
# Layers on ends and letters

A layer gives a move of coloured letters: pants merge, a cup forgets, an exchange exchanges, a cap
has its new letter in front and a pair leaves its two letters in front, both exchanged past the
letters before.  Behind the ends this carries the automorphisms of the forest of the ends and
letters along the scan of a state, twists of segments to twists of segments.

## Main definitions

* `Push.Effect.startColouring`, `Push.Effect.behindMove`, `Push.scanMove`: the move of a layer.
* `Push.Effect.endsScan`, `Push.scanEnds`: automorphisms carried along a scan.

## Main results

* `Push.isStable_scanMove`, `Push.scanEnds_mem`.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon.SymmetricMonoidalBicategoryData (nest Layer)

noncomputable section

namespace BordismPresentation.Push

open MappingClass

attribute [local instance] Canon.Bridge.symMon

variable {q : ℕ}

/-- The letters on which the move of an effect starts. -/
@[reducible]
def Effect.startList : {p : ℕ} → Effect q p → List PUnit.{u + 1} → List PUnit.{u + 1}
  | _, .keep, L => L
  | _, .colour, L => PUnit.unit :: L
  | _, .pair _ _, L => L

/-- The colours on which the move of an effect starts. -/
@[reducible]
def Effect.startColouring : {p : ℕ} → (e : Effect q p) → {L : List PUnit.{u + 1}} →
    NestColouring q L → NestColouring p (e.startList L)
  | _, .keep, _, c => c
  | _, .colour, _, c => (0, c.map Fin.succ)
  | _, .pair _ _, _, c => c

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)

/-- The move of an effect behind a further letter; past the two letters of a pair that letter goes
by the flips of the passages which carry it past the pair. -/
def Effect.behindMove : {p : ℕ} → (e : Effect q p) → (x : Fin q) → {L L' : List PUnit.{u + 1}} →
    (c : NestColouring q L') → (cs : NestColouring p L) →
    Move (Forest.openForest D.mul D.unit p (e.startColouring c))
      (Forest.openForest D.mul D.unit p (endsColouring (e.pairs []) cs)) →
    Move (Forest.openForest D.mul D.unit p (e.startColouring (L := PUnit.unit :: L') (x, c)))
      (Forest.openForest D.mul D.unit p
        (endsColouring (e.pairs []) (L := PUnit.unit :: L) (e.shift x, cs)))
  | _, .keep, _, _, _, _, _, ν => ν.lift
  | _, .colour, x, _, _, _, _, ν =>
    (Move.exchange _ (Forest.pass D.mul D.assoc D.braid (q + 1) x.succ 0)).comp ν.lift
  | _, .pair a b, x, _, _, _, cs, ν =>
    ν.lift.comp ((Move.exchange (f := cons (Forest.act D.mul q b)
        (Forest.openForest D.mul D.unit q cs)) (Forest.pass D.mul D.assoc D.braid q x a).flip).comp
      (Move.exchange (Forest.openForest D.mul D.unit q cs)
        (Forest.pass D.mul D.assoc D.braid q x b).flip).lift)

/-- The move of a layer at the head. -/
def scanRibbonMove {q : ℕ} : {L L' : List PUnit.{u + 1}} → (g : RibbonLayer L L') →
    (c : NestColouring q L') →
    Move (Forest.openForest D.mul D.unit _ ((scanRibbon g c).effect.startColouring c))
      (Forest.openForest D.mul D.unit _
        (endsColouring ((scanRibbon g c).effect.pairs []) (scanRibbon g c).colouring))
  | _, _, .pants _, c =>
    Move.merge (Forest.openForest D.mul D.unit q c.2) (Forest.merge D.mul D.assoc q c.1)
  | _, _, .cup _, c =>
    Move.unit (Forest.absorb D.mul D.leftUnit q c.1) (Forest.openForest D.mul D.unit q c.2)
  | _, _, .cap L, c =>
    Move.refl (Forest.openForest D.mul D.unit (q + 1) (L := PUnit.unit :: L) (0, c.map Fin.succ))
  | _, _, .pair _, c => Move.refl (Forest.openForest D.mul D.unit q c)

/-- The move of a layer. -/
def scanMove {q : ℕ} : {L L' : List PUnit.{u + 1}} → (f : Layer RibbonLayer L L') →
    (c : NestColouring q L') →
    Move (Forest.openForest D.mul D.unit _ ((scanAct f c).effect.startColouring c))
      (Forest.openForest D.mul D.unit _
        (endsColouring ((scanAct f c).effect.pairs []) (scanAct f c).colouring))
  | _, _, .swap _ _ _, c =>
    Move.exchange (Forest.openForest D.mul D.unit q c.2.2)
      (Forest.pass D.mul D.assoc D.braid q c.2.1 c.1)
  | _, _, .of g, c => scanRibbonMove D g c
  | _, _, .cons _ f, c =>
    (scanAct f c.2).effect.behindMove D c.1 c.2 (scanAct f c.2).colouring (scanMove f c.2)

/-- Automorphisms of the forest of ends and letters carried along an effect and its move. -/
def Effect.endsScan : {p : ℕ} → (e : Effect q p) → (ps : List (Fin q × Fin q)) →
    {L L' : List PUnit.{u + 1}} → (c : NestColouring q L') → (cs : NestColouring p L) →
    Move (Forest.openForest D.mul D.unit p (e.startColouring c))
      (Forest.openForest D.mul D.unit p (endsColouring (e.pairs []) cs)) →
    Aut (Forest.openForest D.mul D.unit q (endsColouring ps c)) →*
      Aut (Forest.openForest D.mul D.unit p (endsColouring (e.pairs ps) cs))
  | _, .keep, ps, _, _, _, _, ν => (endsLift D ps ν).pull
  | _, .colour, ps, _, _, c, _, ν =>
    let F : ColourMap D q (q + 1) := Forest.ColourMap.add D.mul D.unit q
    ((endsLift D (F.mapPairs ps) ν).pull.comp
      (endsInsert D (F.mapPairs ps) 0 (c.map Fin.succ)).pull).comp
        ((behindLetter (Forest.act D.mul (q + 1) 0) _).comp
          (endsMapped D F (Iso.refl _) ps c))
  | _, .pair a b, ps, L, _, _, cs, ν =>
    (endsLift D ps (L := PUnit.unit :: PUnit.unit :: L) (cs := (a, b, cs)) ν).pull

/-- Automorphisms of the forest of ends and letters of a state carried along a scan. -/
def scanEnds {L L' : List PUnit.{u + 1}} (f : Layer RibbonLayer L L') (t : State L') :
    Aut (Forest.openForest D.mul D.unit t.count (endsColouring t.pairs t.colouring)) →*
      Aut (Forest.openForest D.mul D.unit (scanState f t).count
        (endsColouring (scanState f t).pairs (scanState f t).colouring)) :=
  (scanAct f t.colouring).effect.endsScan D t.pairs t.colouring
    (scanAct f t.colouring).colouring (scanMove D f t.colouring)

/-- The laws under which scans keep the twists of segments. -/
structure HasLayerLaws : Prop where
  /-- Merges and exchanges. -/
  colours (q : ℕ) : HasPlanarColourLaws D q
  /-- Cups. -/
  units (q : ℕ) : HasUnitLaws D.mul D.unit (Forest.merge D.mul D.assoc q)
    (Forest.pass D.mul D.assoc D.braid q) (Forest.absorb D.mul D.leftUnit q) D.twist
  /-- Exchanges by the flips of passages. -/
  flip (q : ℕ) (c d : Fin q) {L : List PUnit.{u + 1}} (cs : NestColouring q L) :
    IsStable D (L := PUnit.unit :: PUnit.unit :: L) (L' := PUnit.unit :: PUnit.unit :: L)
      (cs := (c, d, cs)) (cs' := (d, c, cs))
      (Move.exchange (Forest.openForest D.mul D.unit q cs)
        (Forest.pass D.mul D.assoc D.braid q d c).flip)
  /-- A new colour. -/
  add (q : ℕ) : HasMapLaws.{u} D.mul D.unit (Forest.merge D.mul D.assoc q)
    (Forest.pass D.mul D.assoc D.braid q) (Forest.merge D.mul D.assoc (q + 1))
    (Forest.pass D.mul D.assoc D.braid (q + 1)) D.twist (Forest.ColourMap.add D.mul D.unit q)
    (Iso.refl (Forest.addAll D.unit (q + 1)))

variable {D}

/-- The move of an effect behind a letter is stable. -/
theorem Effect.isStable_behindMove (h : HasLayerLaws.{w, v, u₁, u} D) :
    ∀ {p : ℕ} (e : Effect q p) (x : Fin q) {L L' : List PUnit.{u + 1}}
      (c : NestColouring q L') (cs : NestColouring p L)
      (ν : Move (Forest.openForest D.mul D.unit p (e.startColouring c))
        (Forest.openForest D.mul D.unit p (endsColouring (e.pairs []) cs))),
      IsStable D ν → IsStable D (e.behindMove D x c cs ν)
  | _, .keep, x, _, _, _, _, ν, hν => hν.lift (h.colours q) PUnit.unit x
  | _, .colour, x, L, L', c, cs, ν, hν => by
    have h₁ := isStable_exchange (h.colours (q + 1)) x.succ 0 L' (c.map Fin.succ)
    have h₂ := hν.lift (h.colours (q + 1)) PUnit.unit x.succ
    have k := IsStable.comp (h.colours (q + 1)) h₁ h₂
    exact k
  | _, .pair a b, x, L, L', c, cs, ν, hν => by
    have h₁ := hν.lift (h.colours q) PUnit.unit x
    have h₂ := h.flip q a x (L := PUnit.unit :: L) (b, cs)
    have h₃ := (h.flip q b x cs).lift (h.colours q) PUnit.unit a
    have k := IsStable.comp (h.colours q) h₁ (IsStable.comp (h.colours q) h₂ h₃)
    exact k

/-- The move of a layer at the head keeps the twists of segments. -/
theorem isStable_scanRibbonMove (h : HasLayerLaws.{w, v, u₁, u} D) {q : ℕ} :
    ∀ {L L' : List PUnit.{u + 1}} (g : RibbonLayer L L') (c : NestColouring q L'),
      IsStable D (scanRibbonMove D g c)
  | _, _, .pants L, c => (h.colours q).isSegmentStable_merge PUnit.unit c.1 L c.2
  | _, _, .cup L, c => (h.units q).isSegmentStable_unit (h.colours q) PUnit.unit c.1 L c.2
  | _, _, .cap L, c =>
    isSegmentStable_refl (PUnit.unit :: L) ((0, c.map Fin.succ) : NestColouring (q + 1) _)
  | _, _, .pair L, c => isSegmentStable_refl (PUnit.unit :: PUnit.unit :: L) c

/-- The move of a layer keeps the twists of segments. -/
theorem isStable_scanMove (h : HasLayerLaws.{w, v, u₁, u} D) {q : ℕ} :
    ∀ {L L' : List PUnit.{u + 1}} (f : Layer RibbonLayer L L') (c : NestColouring q L'),
      IsStable D (scanMove D f c)
  | _, _, .swap _ _ L, c => isStable_exchange (h.colours q) c.2.1 c.1 L c.2.2
  | _, _, .of g, c => isStable_scanRibbonMove h g c
  | _, _, .cons _ f, c =>
    (scanAct f c.2).effect.isStable_behindMove h c.1 c.2 _ _ (isStable_scanMove h f c.2)

/-- A stable move of an effect keeps the twists of segments at ends and letters. -/
theorem Effect.endsScan_mem (h : HasLayerLaws.{w, v, u₁, u} D) :
    ∀ {p : ℕ} (e : Effect q p) (ps : List (Fin q × Fin q)) {L L' : List PUnit.{u + 1}}
      (c : NestColouring q L') (cs : NestColouring p L)
      (ν : Move (Forest.openForest D.mul D.unit p (e.startColouring c))
        (Forest.openForest D.mul D.unit p (endsColouring (e.pairs []) cs))), IsStable D ν →
      ∀ {x}, x ∈ segments D (endsColouring ps c) →
        e.endsScan D ps c cs ν x ∈ segments D (endsColouring (e.pairs ps) cs)
  | _, .keep, ps, _, _, _, _, ν, hν, _, hx => by
    rw [Effect.endsScan]
    exact (hν.endsLift (h.colours q) ps).pull_mem hx
  | _, .colour, ps, L, L', c, cs, ν, hν, x, hx => by
    have h₁ := endsMapped_mem (h.add q) (Fin.succ_injective q) ps c hx
    have h₂ := behindLetter_mem (c := (0 : Fin (q + 1))) PUnit.unit h₁
    have h₃ := (isStable_endsInsert (h.colours (q + 1))
      (ColourMap.mapPairs (Forest.ColourMap.add D.mul D.unit q : ColourMap D q (q + 1)) ps) 0
      (c.map Fin.succ)).pull_mem h₂
    have h₄ := (hν.endsLift (h.colours (q + 1))
      (ColourMap.mapPairs (Forest.ColourMap.add D.mul D.unit q : ColourMap D q (q + 1))
        ps)).pull_mem h₃
    rw [Effect.endsScan]
    exact h₄
  | _, .pair a b, ps, L, _, _, cs, ν, hν, _, hx => by
    rw [Effect.endsScan]
    exact (hν.endsLift (h.colours q) ps).pull_mem hx

/-- **Scans carry twists of segments to twists of segments.** -/
theorem scanEnds_mem (h : HasLayerLaws.{w, v, u₁, u} D) {L L' : List PUnit.{u + 1}}
    (f : Layer RibbonLayer L L') (t : State L')
    {x : Aut (Forest.openForest D.mul D.unit t.count (endsColouring t.pairs t.colouring))}
    (hx : x ∈ segments D (endsColouring t.pairs t.colouring)) :
    scanEnds D f t x ∈ segments D (endsColouring (scanState f t).pairs (scanState f t).colouring) :=
  (scanAct f t.colouring).effect.endsScan_mem h t.pairs t.colouring _ _
    (isStable_scanMove h f t.colouring) hx

end BordismPresentation.Push
