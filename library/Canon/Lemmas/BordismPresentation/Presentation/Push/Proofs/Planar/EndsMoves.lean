/-
Moves and twists behind the ends of pairs.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.ColourMaps
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.Ends
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.Units

/-!
# Behind the ends

The ends of pairs stand in front of the letters of a state.  A move of the letters lifts behind
them, an automorphism of the letters acts behind them, a new letter passes them by exchanges and a
map of colours maps them.  All of these keep the twists of segments.

## Main definitions

* `Push.segments`: the twists of segments in the colours of data.
* `Push.endsLift`, `Push.endsInsert`, `Push.endsBehind`, `Push.endsMapped`.

## Main results

* `Push.IsStable.endsLift`, `Push.isStable_endsInsert`, `Push.endsBehind_mem`,
  `Push.endsMapped_mem`.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon.SymmetricMonoidalBicategoryData (nest)

noncomputable section

namespace BordismPresentation.Push

open MappingClass

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N) {q r : ℕ}

/-- The twists of segments in the colours of data. -/
abbrev segments {L : List PUnit.{u + 1}} (cs : NestColouring q L) :
    Subgroup (Aut (Forest.openForest D.mul D.unit q cs)) :=
  segmentSubgroup D.mul D.unit (Forest.merge D.mul D.assoc q)
    (Forest.pass D.mul D.assoc D.braid q) D.twist L cs

/-- A move keeps the twists of segments in the colours of data. -/
abbrev IsStable {L L' : List PUnit.{u + 1}} {cs : NestColouring q L} {cs' : NestColouring q L'}
    (ν : Move (Forest.openForest D.mul D.unit q cs') (Forest.openForest D.mul D.unit q cs)) :
    Prop :=
  IsSegmentStable D.mul D.unit (Forest.merge D.mul D.assoc q)
    (Forest.pass D.mul D.assoc D.braid q) D.twist cs cs' ν

/-- The laws of merges and exchanges in all colours of data. -/
abbrev HasPlanarColourLaws (q : ℕ) : Prop :=
  HasColourLaws D.mul (Forest.merge D.mul D.assoc q) (Forest.pass D.mul D.assoc D.braid q) D.twist

/-- A move of the letters, behind the ends. -/
def endsLift : (ps : List (Fin q × Fin q)) → {L L' : List PUnit.{u + 1}} →
    {cs : NestColouring q L} → {cs' : NestColouring q L'} →
    Move (Forest.openForest D.mul D.unit q cs') (Forest.openForest D.mul D.unit q cs) →
    Move (Forest.openForest D.mul D.unit q (endsColouring ps cs'))
      (Forest.openForest D.mul D.unit q (endsColouring ps cs))
  | [], _, _, _, _, ν => ν
  | p :: ps, L, L', cs, cs', ν =>
    endsLift ps (L := PUnit.unit :: PUnit.unit :: L) (L' := PUnit.unit :: PUnit.unit :: L')
      (cs := (p.1, p.2, cs)) (cs' := (p.1, p.2, cs')) ν.lift.lift

/-- An automorphism of the letters, behind the ends. -/
def endsBehind : (ps : List (Fin q × Fin q)) → {L : List PUnit.{u + 1}} →
    (cs : NestColouring q L) → Aut (Forest.openForest D.mul D.unit q cs) →*
      Aut (Forest.openForest D.mul D.unit q (endsColouring ps cs))
  | [], _, _ => MonoidHom.id _
  | p :: ps, L, cs => (endsBehind ps (L := PUnit.unit :: PUnit.unit :: L) (p.1, p.2, cs)).comp
      ((behindLetter (Forest.act D.mul q p.1) _).comp
        (behindLetter (Forest.act D.mul q p.2) _))

/-- A letter in front of the ends moved to the front of the letters. -/
def endsInsert : (ps : List (Fin q × Fin q)) → (x : Fin q) → {L : List PUnit.{u + 1}} →
    (cs : NestColouring q L) →
    Move (Forest.openForest D.mul D.unit q (L := PUnit.unit :: endsList ps L)
        (x, endsColouring ps cs))
      (Forest.openForest D.mul D.unit q (endsColouring ps (L := PUnit.unit :: L) (x, cs)))
  | [], _, _, _ => Move.refl _
  | p :: ps, x, L, cs =>
    (endsInsert ps x (L := PUnit.unit :: PUnit.unit :: L) (p.1, p.2, cs)).comp
      (endsLift D ps (L := PUnit.unit :: PUnit.unit :: PUnit.unit :: L)
        (L' := PUnit.unit :: PUnit.unit :: PUnit.unit :: L)
        (cs := (p.1, p.2, x, cs)) (cs' := (x, p.1, p.2, cs))
        ((Move.exchange _ (Forest.pass D.mul D.assoc D.braid q p.1 x)).comp
          (Move.exchange _ (Forest.pass D.mul D.assoc D.braid q p.2 x)).lift))

/-- Automorphisms of the forest of the ends and letters carried by a map of colours. -/
def endsMapped (F : ColourMap D q r)
    (h : Forest.addAll D.unit q ≫ F.hom ≅ Forest.addAll D.unit r) :
    (ps : List (Fin q × Fin q)) → {L : List PUnit.{u + 1}} → (cs : NestColouring q L) →
    Aut (Forest.openForest D.mul D.unit q (endsColouring ps cs)) →*
      Aut (Forest.openForest D.mul D.unit r (endsColouring (F.mapPairs ps) (cs.map F.toFun)))
  | [], _, cs => mappedHom D.mul D.unit F h cs
  | p :: ps, L, cs => endsMapped F h ps (L := PUnit.unit :: PUnit.unit :: L) (p.1, p.2, cs)

variable {D}

/-- Stable moves one after the other are stable. -/
theorem IsStable.comp (hl : HasPlanarColourLaws D q) {L L' L'' : List PUnit.{u + 1}}
    {cs : NestColouring q L} {cs' : NestColouring q L'} {cs'' : NestColouring q L''}
    {α : Move (Forest.openForest D.mul D.unit q cs'') (Forest.openForest D.mul D.unit q cs')}
    {β : Move (Forest.openForest D.mul D.unit q cs') (Forest.openForest D.mul D.unit q cs)}
    (hα : IsStable D α) (hβ : IsStable D β) : IsStable D (α.comp β) := by
  refine ⟨Subgroup.map_le_iff_le_comap.2 fun g hg => ?_, fun d j => ?_⟩
  · rw [Subgroup.mem_comap, Move.pull_comp]
    exact hβ.pull_mem (hα.pull_mem hg)
  · rw [Move.pull_lift_comp]
    exact (hβ.lift hl PUnit.unit d).pull_mem (hα.2 d j)

/-- A stable move is stable behind the ends. -/
theorem IsStable.endsLift (hl : HasPlanarColourLaws D q) :
    ∀ (ps : List (Fin q × Fin q)) {L L' : List PUnit.{u + 1}} {cs : NestColouring q L}
      {cs' : NestColouring q L'}
      {ν : Move (Forest.openForest D.mul D.unit q cs') (Forest.openForest D.mul D.unit q cs)},
      IsStable D ν → IsStable D (Push.endsLift D ps ν)
  | [], _, _, _, _, _, h => h
  | p :: ps, L, L', cs, cs', _, h =>
    IsStable.endsLift hl ps (L := PUnit.unit :: PUnit.unit :: L)
      (L' := PUnit.unit :: PUnit.unit :: L') (cs := (p.1, p.2, cs)) (cs' := (p.1, p.2, cs'))
      ((h.lift hl PUnit.unit p.2).lift hl PUnit.unit p.1)

/-- The exchange of two letters is stable. -/
theorem isStable_exchange (hl : HasPlanarColourLaws D q) (c d : Fin q) (L : List PUnit.{u + 1})
    (cs : NestColouring q L) :
    IsStable D (L := PUnit.unit :: PUnit.unit :: L) (L' := PUnit.unit :: PUnit.unit :: L)
      (cs := (c, d, cs)) (cs' := (d, c, cs))
      (Move.exchange (Forest.openForest D.mul D.unit q cs)
        (Forest.pass D.mul D.assoc D.braid q c d)) :=
  hl.isSegmentStable_exchange PUnit.unit c d L cs

/-- Moving a letter behind the ends is stable. -/
theorem isStable_endsInsert (hl : HasPlanarColourLaws D q) :
    ∀ (ps : List (Fin q × Fin q)) (x : Fin q) {L : List PUnit.{u + 1}} (cs : NestColouring q L),
      IsStable D (Push.endsInsert D ps x cs)
  | [], x, L, cs => isSegmentStable_refl (PUnit.unit :: L) (x, cs)
  | p :: ps, x, L, cs => by
    have h₁ := isStable_exchange hl p.1 x (PUnit.unit :: L) (p.2, cs)
    have h₂ := (isStable_exchange hl p.2 x L cs).lift hl PUnit.unit p.1
    have h₃ := IsStable.endsLift hl ps (IsStable.comp hl h₁ h₂)
    have h₄ := isStable_endsInsert hl ps x (L := PUnit.unit :: PUnit.unit :: L) (p.1, p.2, cs)
    have h := IsStable.comp hl h₄ h₃
    rw [Push.endsInsert]
    exact h

/-- Twists of segments of the letters, behind the ends. -/
theorem endsBehind_mem : ∀ (ps : List (Fin q × Fin q)) {L : List PUnit.{u + 1}}
    (cs : NestColouring q L) {x : Aut (Forest.openForest D.mul D.unit q cs)},
      x ∈ segments D cs → endsBehind D ps cs x ∈ segments D (endsColouring ps cs)
  | [], _, _, _, h => h
  | p :: ps, L, cs, _, h =>
    endsBehind_mem ps (L := PUnit.unit :: PUnit.unit :: L) (p.1, p.2, cs)
      (behindLetter_mem PUnit.unit (behindLetter_mem PUnit.unit h))

/-- An injective map of colours keeps twists of segments at ends and letters. -/
theorem endsMapped_mem {F : ColourMap D q r}
    {h : Forest.addAll D.unit q ≫ F.hom ≅ Forest.addAll D.unit r}
    (hm : HasMapLaws.{u} D.mul D.unit (Forest.merge D.mul D.assoc q)
      (Forest.pass D.mul D.assoc D.braid q) (Forest.merge D.mul D.assoc r)
      (Forest.pass D.mul D.assoc D.braid r) D.twist F h)
    (hinj : Function.Injective F.toFun) : ∀ (ps : List (Fin q × Fin q))
    {L : List PUnit.{u + 1}} (cs : NestColouring q L)
    {x : Aut (Forest.openForest D.mul D.unit q (endsColouring ps cs))},
      x ∈ segments D (endsColouring ps cs) →
        endsMapped D F h ps cs x ∈
          segments D (endsColouring (F.mapPairs ps) (cs.map F.toFun))
  | [], _, _, _, hx => hm.mem hinj hx
  | p :: ps, L, cs, _, hx =>
    endsMapped_mem hm hinj ps (L := PUnit.unit :: PUnit.unit :: L) (p.1, p.2, cs) hx

end BordismPresentation.Push
