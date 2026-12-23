/-
Twists of segments reached behind the ends of pairs.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.EndsMoves
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.Onto

/-!
# Reached twists behind the ends

Moving a letter behind ends of other colours and mapping the colours of ends and letters reach all
twists of segments, and behind ends a move splits them when it carries the twists of their
colours.

## Main results

* `Push.isOnto_endsInsert`, `Push.segments_endsMapped_le`, `Push.segments_endsLift_le`.
-/

universe w v u₁ u

open CategoryTheory Bicategory

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N) {q r : ℕ}

/-- A move reaches all twists of segments in the colours of data. -/
abbrev IsOntoSegments {L L' : List PUnit.{u + 1}} {cs : NestColouring q L}
    {cs' : NestColouring q L'}
    (ν : Move (Forest.openForest D.mul D.unit q cs') (Forest.openForest D.mul D.unit q cs)) :
    Prop :=
  IsOnto D.mul D.unit (Forest.merge D.mul D.assoc q) (Forest.pass D.mul D.assoc D.braid q)
    D.twist ν

variable {D}

/-- A move which reaches all twists of segments does so behind ends. -/
theorem IsOntoSegments.endsLift (hl : HasPlanarColourLaws D q) :
    ∀ (ps : List (Fin q × Fin q)) {L L' : List PUnit.{u + 1}} {cs : NestColouring q L}
      {cs' : NestColouring q L'}
      {ν : Move (Forest.openForest D.mul D.unit q cs') (Forest.openForest D.mul D.unit q cs)},
      IsOntoSegments D ν → IsOntoSegments D (Push.endsLift D ps ν)
  | [], _, _, _, _, _, h => h
  | p :: ps, L, L', cs, cs', _, h =>
    IsOntoSegments.endsLift hl ps (L := PUnit.unit :: PUnit.unit :: L)
      (L' := PUnit.unit :: PUnit.unit :: L') (cs := (p.1, p.2, cs)) (cs' := (p.1, p.2, cs'))
      ((h.lift hl p.2).lift hl p.1)

/-- Moving a letter behind ends of other colours reaches all twists of segments. -/
theorem isOnto_endsInsert (hl : HasPlanarColourLaws D q) :
    ∀ (ps : List (Fin q × Fin q)) (x : Fin q), (∀ p ∈ ps, p.1 ≠ x ∧ p.2 ≠ x) →
      ∀ {L : List PUnit.{u + 1}} (cs : NestColouring q L), IsOntoSegments D (endsInsert D ps x cs)
  | [], x, _, L, cs => isOnto_refl (L := PUnit.unit :: L) (x, cs)
  | p :: ps, x, hp, L, cs => by
    have h₁ := isOnto_exchange (i := D.unit) hl (hp p List.mem_cons_self).1 (PUnit.unit :: L)
      (p.2, cs)
    have h₂ := (isOnto_exchange (i := D.unit) hl (hp p List.mem_cons_self).2 L cs).lift hl p.1
    have h₃ := IsOntoSegments.endsLift hl ps (h₁.comp h₂ fun e => (h₁.lift hl e).1)
    have h₄ := isOnto_endsInsert hl ps x (fun y hy => hp y (List.mem_cons_of_mem _ hy))
      (L := PUnit.unit :: PUnit.unit :: L) (p.1, p.2, cs)
    have h := h₄.comp h₃ fun e => (h₄.lift hl e).1
    rw [endsInsert]
    exact h

/-- An injective map of colours reaches the twists of segments at mapped ends. -/
theorem segments_endsMapped_le {F : ColourMap D q r}
    {h : Forest.addAll D.unit q ≫ F.hom ≅ Forest.addAll D.unit r}
    (hm : HasMapLaws.{u} D.mul D.unit (Forest.merge D.mul D.assoc q)
      (Forest.pass D.mul D.assoc D.braid q) (Forest.merge D.mul D.assoc r)
      (Forest.pass D.mul D.assoc D.braid r) D.twist F h)
    (hinj : Function.Injective F.toFun) : ∀ (ps : List (Fin q × Fin q))
    {L : List PUnit.{u + 1}} (cs : NestColouring q L),
      segments D (endsColouring (F.mapPairs ps) (cs.map F.toFun)) ≤
        (segments D (endsColouring ps cs)).map (endsMapped D F h ps cs)
  | [], _, cs => segments_mapped_le (μ := Forest.merge D.mul D.assoc q)
      (σ := Forest.pass D.mul D.assoc D.braid q) (θ := D.twist) hm hinj cs
  | p :: ps, L, cs => by
    have k := segments_endsMapped_le hm hinj ps (L := PUnit.unit :: PUnit.unit :: L) (p.1, p.2, cs)
    rw [endsMapped]
    exact k

/-- Behind ends, a move which carries the twists of their colours splits the twists of segments. -/
theorem segments_endsLift_le (hl : HasPlanarColourLaws D q) :
    ∀ (ps : List (Fin q × Fin q)) {L L' : List PUnit.{u + 1}} {cs : NestColouring q L}
      {cs' : NestColouring q L'}
      {ν : Move (Forest.openForest D.mul D.unit q cs') (Forest.openForest D.mul D.unit q cs)}
      {B : Subgroup (Aut (Forest.openForest D.mul D.unit q cs))},
      segments D cs ≤ B ⊔ (segments D cs').map ν.pull →
      (∀ e, (∃ p ∈ ps, e = p.1 ∨ e = p.2) → ∀ j, (ν.lift (p := Forest.act D.mul q e)).pull
        (headSegment D.mul D.unit e (Forest.merge D.mul D.assoc q)
          (Forest.pass D.mul D.assoc D.braid q) D.twist L' cs' j) =
        headSegment D.mul D.unit e (Forest.merge D.mul D.assoc q)
          (Forest.pass D.mul D.assoc D.braid q) D.twist L cs j) →
      segments D (endsColouring ps cs) ≤
        B.map (endsBehind D ps cs) ⊔
          (segments D (endsColouring ps cs')).map (endsLift D ps ν).pull
  | [], _, _, _, _, _, B, h, _ => by
    rw [show B.map (endsBehind D [] _) = B from Subgroup.map_id B]
    exact h
  | p :: ps, L, L', cs, cs', ν, B, h, hd => by
    have h₂ := segments_lift_lift_le (m := D.mul) (i := D.unit)
      (μ := Forest.merge D.mul D.assoc q) (σ := Forest.pass D.mul D.assoc D.braid q)
      (θ := D.twist) (cs := cs) (cs' := cs') (ν := ν) (B := B) hl h (d := p.1) (d' := p.2)
      fun e he => hd e ⟨p, List.mem_cons_self, he⟩
    have h₃ := segments_endsLift_le hl ps (L := PUnit.unit :: PUnit.unit :: L)
      (L' := PUnit.unit :: PUnit.unit :: L') (cs := (p.1, p.2, cs)) (cs' := (p.1, p.2, cs'))
      (ν := ν.lift.lift) h₂ fun e he => pull_headSegment_lift_lift (m := D.mul) (i := D.unit)
        (μ := Forest.merge D.mul D.assoc q) (σ := Forest.pass D.mul D.assoc D.braid q)
        (θ := D.twist) (cs := cs) (cs' := cs') (ν := ν) hl
        (hd e (he.imp fun x hx => ⟨List.mem_cons_of_mem _ hx.1, hx.2⟩)) p.1 p.2
    rw [Subgroup.map_map] at h₃
    rw [endsBehind, endsLift]
    exact h₃

end BordismPresentation.Push
