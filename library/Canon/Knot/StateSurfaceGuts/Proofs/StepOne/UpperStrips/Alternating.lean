/-
The strips of the upper ball of an alternating code are joined.
-/
import Canon.Diagram.Alternating
import Canon.Diagram.Prime
import Canon.Diagram.TwistRegions
import Canon.Knot.StateSurface.Proofs.CodeBridge
import Canon.Knot.StateSurfaceGuts.Proofs.StepOne.UpperStrips
import Canon.Lemmas.Diagram.SubgraphBoundary

/-!
# Strips of the upper ball of an alternating code

In an alternating code each circle has all its bands on one side, so a strip passes over one
crossing and its upper faces are the two circles at the band of that crossing.  A white bigon
joins the strips at its two crossings.  If two crossings have bands between the same circles and
one of these circles carries two bands only, they bound a white bigon as the code is prime; in
every other case a chain of bigons between them is a chain of white bigons.

## Main results

* `SkeinStructure.Guts.StateMap.hasJoinedStrips_of_alternating`
* `SkeinStructure.Guts.StateMap.hasJoinedStrips_of_isAlternating`
-/

noncomputable section

open Equiv Equiv.Perm Canon Canon.UnorientedDiagram
open SkeinStructure.StateSurface (acrossBand acrossBand_acrossBand circleAt_acrossBand)

namespace SkeinStructure.Guts.StateMap

variable {D : Canon.UnorientedDiagram}

/-- Across a band one stands opposite at the same crossing. -/
theorem acrossBand_eq (z : Fin D.numCrossings × Fin 4) : acrossBand z = (z.1, z.2 + 2) := by
  obtain ⟨c, s⟩ := z
  fin_cases s <;> simp [acrossBand, arcPartner_false_apply, arcPartner_true_apply]

variable (halt : ∀ x, D.FacesBand (D.edge x) ↔ ¬D.FacesBand x)

include halt in
/-- In an alternating code all slots of a side face their bands or none does. -/
theorem facesBand_nextSlot_iff (x : Fin D.numCrossings × Fin 4) :
    D.FacesBand (D.nextSlot x) ↔ D.FacesBand x := by
  rw [nextSlot_apply, facesBand_arcPartner, halt, not_not]

include halt in
/-- Slots of one side face their bands alike. -/
theorem facesBand_iff_of_side_eq {x y : Fin D.numCrossings × Fin 4} (h : D.side x = D.side y) :
    D.FacesBand x ↔ D.FacesBand y :=
  Iff.of_eq (apply_eq_of_side_eq (F := D.FacesBand) h fun z _ =>
    propext (facesBand_nextSlot_iff halt z))

include halt in
/-- The slots that face their bands on one circle are on one side. -/
theorem side_eq_of_lo_eq {x y : Slot D} (h : lo D x = lo D y) : D.side x.1 = D.side y.1 := by
  rcases circleAt_eq_iff.1 h with h | h
  · exact h.symm
  · exact absurd x.2 ((halt x.1).1 ((facesBand_iff_of_side_eq halt h).1 y.2))

include halt in
/-- A band comes after each slot of a side that has bands. -/
theorem coe_nextOnSide (x : Slot D) : (nextOnSide D x).1 = D.nextSlot x.1 := by
  obtain ⟨k, hk, hk'⟩ := nextOnSide_spec x
  cases k with
  | zero => simpa using hk
  | succ k =>
    exact absurd ((facesBand_nextSlot_iff halt x.1).2 x.2) (by simpa using hk' 0 k.succ_pos)

include halt in
/-- The walk round the white faces is that round the faces of the code, taken backwards. -/
theorem facePerm_faceWalk (x : Slot D) : facePerm D (faceWalk D x).1 = x.1 := by
  rw [(facesBand_facePerm _).2.2 ((facesBand_nextSlot_iff halt _).2 (faceWalk D x).2),
    ← coe_nextOnSide halt, ← mul_apply (nextOnSide D), faceWalk, mul_inv_cancel_left]
  exact acrossBand_acrossBand x.1

/-- The circle at the far side of a band is the next one round the white face. -/
theorem lo_overBand (x : Slot D) : lo D (overBand D x) = lo D (faceWalk D x) :=
  circleAt_eq_of_side_eq (side_faceWalk x).symm

include halt in
/-- The two gaps of a strip lead to the two slots at the crossing over which it passes. -/
theorem faceWalk_upperPartner (g : Slot D) :
    faceWalk D (upperPartner D g) = overBand D (faceWalk D g) := by
  have hfw : ∀ x : Slot D, (faceWalk D x).1 = D.edge (D.arcPartner true x.1) := fun x => by
    refine (facePerm D).injective ?_
    rw [facePerm_faceWalk halt x]
    obtain ⟨⟨c, s⟩, hs⟩ := x
    obtain rfl | rfl : s = 1 ∨ s = 3 := hs
    · simp [facePerm, D.edge_edge, arcPartner_true_apply]
    · simp [facePerm, D.edge_edge, arcPartner_true_apply]
      decide
  set σ := straight D with hσ
  set y := overBand D g with hy
  have h1 : σ y.1 = D.arcPartner true (D.edge (D.arcPartner true g.1)) := by
    rw [hσ, straight_apply, hy]
    obtain ⟨⟨c, s⟩, hs⟩ := g
    obtain rfl | rfl : s = 1 ∨ s = 3 := hs <;>
      simp [overBand, acrossBand, arcPartner_false_apply, arcPartner_true_apply]
  have hn : ¬D.FacesBand (σ y.1) := by
    rw [h1, facesBand_bandPartner, not_not, ← hfw]
    exact (faceWalk D g).2
  have h2 : σ (σ y.1) = D.arcPartner true
      (D.edge ((faceWalk D g).1.1, (faceWalk D g).1.2 + 2)) := by
    rw [h1, hσ, straight_apply, D.arcPartner_arcPartner, ← hfw]
  have hb : D.FacesBand (σ (σ y.1)) := by
    rw [h2, facesBand_bandPartner, halt, not_not, facesBand_add_two]
    exact (faceWalk D g).2
  have hspec := LinkDiagram.returnTime_spec σ D.FacesBand y.2
  have hk : LinkDiagram.returnTime σ D.FacesBand y.1 = 1 := by
    rcases Nat.lt_trichotomy (LinkDiagram.returnTime σ D.FacesBand y.1) 1 with h | h | h
    · rw [show LinkDiagram.returnTime σ D.FacesBand y.1 = 0 by omega] at hspec
      exact absurd hspec.1 (by simpa using hn)
    · exact h
    · exact absurd hb (by simpa using hspec.2 1 h)
  have hu : (upperPartner D g).1 = σ (σ y.1) := by
    show (⇑σ)^[LinkDiagram.returnTime σ D.FacesBand y.1 + 1] y.1 = _
    rw [hk]
    rfl
  refine Subtype.ext ?_
  show _ = acrossBand (faceWalk D g).1
  rw [hfw, hu, h2, D.arcPartner_arcPartner, D.edge_edge, acrossBand_eq]

/-- The crossing over which the strip at a gap passes. -/
def gapCrossing (g : Slot D) : Fin D.numCrossings :=
  (faceWalk D g).1.1

/-- The circles at the ends of the band of a crossing. -/
def bandEnds (c : Fin D.numCrossings) : Sym2 (Sym2 D.Side) :=
  s(D.circleAt (c, 1), D.circleAt (c, 3))

/-- The strips at two crossings are joined. -/
def AreJoined (c c' : Fin D.numCrossings) : Prop :=
  ∀ g h, gapCrossing g = c → gapCrossing h = c' → Relation.EqvGen (StripStep D) g h

/-- Two crossings are the corners of a bigon of either colour. -/
def AreBigonCorners (c c' : Fin D.numCrossings) : Prop :=
  ∃ x, facePerm D (facePerm D x) = x ∧ x.1 = c ∧ (facePerm D x).1 = c'

/-- Both circles at the band of a crossing carry more than two bands. -/
def HasLongEnds (c : Fin D.numCrossings) : Prop :=
  ∀ x : Slot D, x.1.1 = c → D.nextSlot (D.nextSlot x.1) ≠ x.1

/-- The band ends at the circles of the two slots that face it. -/
theorem bandEnds_fst_coe (x : Slot D) : bandEnds x.1.1 = s(lo D x, lo D (overBand D x)) := by
  obtain ⟨⟨c, s⟩, hs⟩ := x
  obtain rfl | rfl : s = 1 ∨ s = 3 := hs
  · simp [bandEnds, lo, overBand, acrossBand, arcPartner_false_apply, arcPartner_true_apply]
  · simp [bandEnds, lo, overBand, acrossBand, arcPartner_false_apply, arcPartner_true_apply,
      Sym2.eq_swap]

/-- Some gap lies before each crossing. -/
theorem exists_gapCrossing (c : Fin D.numCrossings) : ∃ g : Slot D, gapCrossing g = c :=
  ⟨(faceWalk D)⁻¹ ⟨(c, 1), Or.inl rfl⟩, by simp [gapCrossing]⟩

/-- Joined strips compose. -/
theorem AreJoined.trans {a b c : Fin D.numCrossings} (hab : AreJoined a b) (hbc : AreJoined b c) :
    AreJoined a c := fun g h hg hh => by
  obtain ⟨m, hm⟩ := exists_gapCrossing b
  exact .trans _ _ _ (hab g m hg hm) (hbc m h hm hh)

/-- Joining is symmetric. -/
theorem AreJoined.symm {a b : Fin D.numCrossings} (hab : AreJoined a b) : AreJoined b a :=
  fun g h hg hh => .symm _ _ (hab h g hh hg)

include halt in
/-- A strip is joined to itself. -/
theorem AreJoined.refl (c : Fin D.numCrossings) : AreJoined c c := fun g h hg hh => by
  rcases eq_or_eq_overBand (x := faceWalk D g) (y := faceWalk D h) (hg.trans hh.symm) with e | e
  · rw [(faceWalk D).injective e]
    exact .refl _
  · rw [← faceWalk_upperPartner halt] at e
    exact .rel _ _ (Or.inl ((faceWalk D).injective e))

/-- The circles at the two gaps of a band. -/
theorem bandEnds_gapCrossing (g : Slot D) :
    bandEnds (gapCrossing g) = s(lo D (faceWalk D g), lo D (faceWalk D (faceWalk D g))) := by
  rw [gapCrossing, bandEnds_fst_coe, lo_overBand]

variable (hinj : ∀ x y : Slot D, (faceWalk D).SameCycle x y → lo D x = lo D y → x = y)

include halt hinj in
/-- A white bigon joins the strips at its crossings, whose bands have the same ends. -/
theorem areJoined_of_faceWalk_faceWalk {x : Slot D} (hx : faceWalk D (faceWalk D x) = x) :
    AreJoined x.1.1 (faceWalk D x).1.1 ∧ bandEnds x.1.1 = bandEnds (faceWalk D x).1.1 := by
  have hx' : gapCrossing (faceWalk D x) = x.1.1 := by rw [gapCrossing, hx]
  have hw : gapCrossing x = (faceWalk D x).1.1 := rfl
  have hb : BigonPartner D x (faceWalk D x) := by
    refine ⟨sameCycle_apply_right.2 SameCycle.rfl, rfl, by rw [hx], fun z hz e => ?_⟩
    exact hinj _ _ (hz.symm.trans (sameCycle_apply_right.2 SameCycle.rfl)) e
  refine ⟨fun g h hg hh => ?_, ?_⟩
  · exact .trans _ _ _ (AreJoined.refl halt _ g _ hg hx')
      (.trans _ _ _ (.symm _ _ (.rel _ _ (Or.inr hb))) (AreJoined.refl halt _ _ h hw hh))
  · rw [← hx', ← hw, bandEnds_gapCrossing, bandEnds_gapCrossing, hx]
    exact Sym2.eq_swap

include halt in
/-- Whether the circles at a band are long depends on these circles only. -/
theorem HasLongEnds.of_bandEnds_eq {a b : Fin D.numCrossings} (ha : HasLongEnds a)
    (he : bandEnds a = bandEnds b) : HasLongEnds b := by
  intro y hy h2
  obtain ⟨x, hxa, hxy⟩ : ∃ x : Slot D, x.1.1 = a ∧ lo D x = lo D y := by
    have hmem : lo D y ∈ bandEnds a := by
      rw [he, ← hy, bandEnds_fst_coe]
      exact Sym2.mem_mk_left _ _
    rcases Sym2.mem_iff.1 hmem with h | h
    exacts [⟨⟨(a, 1), Or.inl rfl⟩, rfl, h.symm⟩, ⟨⟨(a, 3), Or.inr rfl⟩, rfl, h.symm⟩]
  obtain ⟨k, hk⟩ := exists_iterate_eq (side_eq_of_lo_eq halt hxy).symm
  refine ha x hxa ?_
  rw [← hk, ← Function.iterate_succ_apply' (f := D.nextSlot),
    ← Function.iterate_succ_apply' (f := D.nextSlot), Function.iterate_succ_apply,
    Function.iterate_succ_apply, h2]

include halt hinj in
/-- Two bands between the same circles bound a white bigon if one of these carries no third
band. -/
theorem areJoined_of_not_hasLongEnds {a b : Fin D.numCrossings} (ha : ¬HasLongEnds a)
    (he : bandEnds a = bandEnds b) : AreJoined a b := by
  obtain ⟨p, rfl, h2⟩ : ∃ p : Slot D, p.1.1 = a ∧ D.nextSlot (D.nextSlot p.1) = p.1 := by
    simpa only [HasLongEnds, ne_eq, not_forall, not_not, exists_prop] using ha
  obtain ⟨q, rfl, hq⟩ : ∃ q : Slot D, q.1.1 = b ∧ lo D q = lo D p := by
    have hmem : lo D p ∈ bandEnds b := by
      rw [← he, bandEnds_fst_coe]
      exact Sym2.mem_mk_left _ _
    rcases Sym2.mem_iff.1 hmem with h | h
    exacts [⟨⟨(b, 1), Or.inl rfl⟩, rfl, h.symm⟩, ⟨⟨(b, 3), Or.inr rfl⟩, rfl, h.symm⟩]
  obtain ⟨k, hk⟩ := exists_iterate_eq (side_eq_of_lo_eq halt hq).symm
  have hper : ∀ n, (⇑D.nextSlot)^[n] p.1 = p.1 ∨ (⇑D.nextSlot)^[n] p.1 = D.nextSlot p.1 := by
    intro n
    induction n with
    | zero => exact Or.inl rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with h | h <;> rw [h]
      exacts [Or.inr rfl, Or.inl h2]
  rcases hper k with h | h
  · rw [show q = p from Subtype.ext (hk.symm.trans h)]
    exact AreJoined.refl halt _
  · have hq' : nextOnSide D p = q :=
      Subtype.ext ((coe_nextOnSide halt p).trans (h.symm.trans hk))
    rw [bandEnds_fst_coe, bandEnds_fst_coe, hq, Sym2.congr_right] at he
    set z := overBand D q with hz
    have hzp : faceWalk D z = p := by
      rw [hz, ← mul_apply, faceWalk, mul_assoc, overBand_mul_self, mul_one, ← hq', ← mul_apply,
        inv_mul_cancel, one_apply]
    have hz' : z = faceWalk D p := by
      refine hinj _ _ ?_ ?_
      · have h' : (faceWalk D).SameCycle z (faceWalk D z) :=
          sameCycle_apply_right.2 SameCycle.rfl
        rw [hzp] at h'
        exact h'.trans (sameCycle_apply_right.2 SameCycle.rfl)
      · rw [← lo_overBand p]
        exact he.symm
    have hj := (areJoined_of_faceWalk_faceWalk halt hinj
      (show faceWalk D (faceWalk D p) = p by rw [← hz', hzp])).1
    rw [← hz', show z.1.1 = q.1.1 from (show (acrossBand q.1).1 = q.1.1 by rw [acrossBand_eq])]
      at hj
    exact hj

include halt hinj in
/-- A bigon at a crossing with long ends is white. -/
theorem areJoined_of_areBigonCorners {a b : Fin D.numCrossings} (hab : AreBigonCorners a b)
    (h : HasLongEnds a ∨ HasLongEnds b) : AreJoined a b ∧ bandEnds a = bandEnds b := by
  obtain ⟨x, hx, rfl, rfl⟩ := hab
  by_cases hb : D.FacesBand x
  · set g : Slot D := ⟨x, hb⟩ with hg
    have h1 : (faceWalk D g).1 = facePerm D x :=
      (facePerm D).injective ((facePerm_faceWalk halt g).trans hx.symm)
    have hgg : faceWalk D (faceWalk D g) = g :=
      Subtype.ext ((facePerm D).injective (by rw [facePerm_faceWalk halt, h1]))
    have hfst : (faceWalk D g).1.1 = (facePerm D x).1 := by rw [h1]
    have hres := areJoined_of_faceWalk_faceWalk halt hinj hgg
    rw [hfst] at hres
    exact hres
  · exfalso
    have hne : ∀ y, ¬D.FacesBand y → facePerm D y = D.nextSlot y := fun y hy =>
      (facesBand_facePerm y).2.1 fun e => hy ((facesBand_nextSlot_iff halt y).1 e)
    rw [hne x hb] at hx h
    rw [hne _ fun e => hb ((facesBand_nextSlot_iff halt x).1 e)] at hx
    -- The other side of the circle goes round the other way.
    have hrev : ∀ y, D.nextSlot (D.arcPartner false (D.nextSlot y)) = D.arcPartner false y :=
      fun y => by rw [nextSlot_apply y, D.arcPartner_arcPartner, nextSlot_edge]
    have key : ∀ y, ¬D.FacesBand y → D.nextSlot (D.nextSlot y) = y → ¬HasLongEnds y.1 :=
      fun y hy hy2 hl => hl ⟨_, (facesBand_arcPartner y).2 hy⟩ (D.arcPartner_fst _ _) (by
        show D.nextSlot (D.nextSlot (D.arcPartner false y)) = D.arcPartner false y
        conv_lhs => rw [← hy2]
        rw [hrev, hrev])
    rcases h with h | h
    · exact key x hb hx h
    · exact key _ (fun e => hb ((facesBand_nextSlot_iff halt x).1 e)) (by rw [hx]) h

include halt hinj in
/-- **The strips of the upper ball of an alternating code are joined**, if a white face meets
each circle once and two bands between the same circles are joined by bigons. -/
theorem hasJoinedStrips_of_alternating
    (hchain : ∀ c c' : Fin D.numCrossings, bandEnds c = bandEnds c' →
      Relation.EqvGen AreBigonCorners c c') :
    HasJoinedStrips D := by
  classical
  let Ψ : Quotient (SameCycle.setoid (facePerm D)) × D.Side → Sym2 D.Side := fun u =>
    if hu : ∃ a, node D a = u then lo D (faceWalk D hu.choose) else circleOf D u.2
  have hnode : ∀ a, Ψ (node D a) = lo D (faceWalk D a) := fun a => by
    have hu : ∃ b, node D b = node D a := ⟨a, rfl⟩
    simp only [Ψ, dif_pos hu]
    obtain ⟨hf, hs⟩ := Prod.ext_iff.1 hu.choose_spec
    rw [hinj _ a ((sameCycle_faceWalk_iff _ _).2 (Quotient.exact hf))
      (circleAt_eq_of_side_eq hs)]
  have hparent : ∀ a, Ψ (parent D a) = lo D (faceWalk D a) := fun a => by
    have hu : ¬∃ b, node D b = parent D a := fun ⟨b, hb⟩ =>
      (facesBand_bandPartner a.1).1
        ((facesBand_iff_of_side_eq halt (Prod.ext_iff.1 hb).2).1 b.2) a.2
    simp only [Ψ, dif_neg hu]
    show D.circleAt (D.arcPartner true a.1) = _
    rw [← circleAt_acrossBand]
    exact lo_overBand a
  have hup : ∀ a b, upperFace D a = upperFace D b → lo D (faceWalk D a) = lo D (faceWalk D b) := by
    intro a b hab
    rw [← hnode a, ← hnode b]
    obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact hab
    clear hab
    generalize node D a = u, node D b = v at w
    induction w with
    | nil => rfl
    | cons h _ ih =>
      refine Eq.trans ?_ ih
      rcases h.2 with ⟨c, rfl, rfl⟩ | ⟨c, rfl, rfl⟩
      exacts [(hnode c).trans (hparent c).symm, (hparent c).trans (hnode c).symm]
  intro g h hgh
  have he : bandEnds (gapCrossing g) = bandEnds (gapCrossing h) := by
    rw [bandEnds_gapCrossing, bandEnds_gapCrossing]
    rcases Sym2.eq_iff.1 hgh with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
    · rw [hup _ _ e₁, hup _ _ e₂]
    · rw [hup _ _ e₁, hup _ _ e₂, Sym2.eq_swap]
  suffices hj : AreJoined (gapCrossing g) (gapCrossing h) from hj g h rfl rfl
  by_cases hl : HasLongEnds (gapCrossing g)
  · have key : ∀ a b : Fin D.numCrossings, Relation.EqvGen AreBigonCorners a b →
        (HasLongEnds a → AreJoined a b ∧ HasLongEnds b) ∧
          (HasLongEnds b → AreJoined a b ∧ HasLongEnds a) := by
      intro a b hab
      induction hab with
      | rel a b h =>
        refine ⟨fun hl => ?_, fun hl => ?_⟩
        · have := areJoined_of_areBigonCorners halt hinj h (Or.inl hl)
          exact ⟨this.1, hl.of_bandEnds_eq halt this.2⟩
        · have := areJoined_of_areBigonCorners halt hinj h (Or.inr hl)
          exact ⟨this.1, hl.of_bandEnds_eq halt this.2.symm⟩
      | refl a => exact ⟨fun hl => ⟨AreJoined.refl halt a, hl⟩,
          fun hl => ⟨AreJoined.refl halt a, hl⟩⟩
      | symm a b _ ih =>
        exact ⟨fun hl => ⟨(ih.2 hl).1.symm, (ih.2 hl).2⟩,
          fun hl => ⟨(ih.1 hl).1.symm, (ih.1 hl).2⟩⟩
      | trans a b c _ _ i₁ i₂ =>
        exact ⟨fun hl => ⟨(i₁.1 hl).1.trans (i₂.1 (i₁.1 hl).2).1, (i₂.1 (i₁.1 hl).2).2⟩,
          fun hl => ⟨(i₁.2 (i₂.2 hl).2).1.trans (i₂.2 hl).1, (i₁.2 (i₂.2 hl).2).2⟩⟩
    exact ((key _ _ (hchain _ _ he)).1 hl).1
  · exact areJoined_of_not_hasLongEnds halt hinj hl he

/-! ### The code of an alternating diagram -/

/-- A face of the code is one of the diagram, taken backwards. -/
theorem slotDart_facePerm (P : Diagram.PD) (o : P.Orientation)
    (x : Fin P.numCrossings × Fin 4) :
    P.rot (P.slotDart o (facePerm (P.toLinkDiagram o).toUnorientedDiagram x)) =
      P.edge (P.slotDart o x) := by
  rw [← P.slotDart_toLinkDiagram_edge]
  show P.rot (P.slotDart o ((((P.toLinkDiagram o).toUnorientedDiagram.edge x).1,
      ((P.toLinkDiagram o).toUnorientedDiagram.edge x).2 - 1))) =
    P.slotDart o ((P.toLinkDiagram o).toUnorientedDiagram.edge x)
  generalize (P.toLinkDiagram o).toUnorientedDiagram.edge x = y
  obtain ⟨c, s⟩ := y
  refine Prod.ext rfl ?_
  show P.underInPos o c + (ZMod.finEquiv 4) (s - 1) + 1 = P.underInPos o c + (ZMod.finEquiv 4) s
  have key : ∀ (u : ZMod 4) (t : Fin 4),
      u + (ZMod.finEquiv 4) (t - 1) + 1 = u + (ZMod.finEquiv 4) t := by decide
  exact key _ s

/-- A slot of the code faces its band when its dart is over. -/
theorem facesBand_iff_isOver (P : Diagram.PD) (o : P.Orientation)
    (x : Fin P.numCrossings × Fin 4) :
    (P.toLinkDiagram o).toUnorientedDiagram.FacesBand x ↔ P.isOver (P.slotDart o x) = true := by
  refine Iff.trans ?_ (Iff.of_eq (congrArg (· = true) (P.isOver_slotDart o x).symm))
  exact (decide_eq_true_iff (p := x.2 = 1 ∨ x.2 = 3)).symm

/-- Slots on one circle of the code have their darts on one circle. -/
theorem dartCircle_eq_of_circleAt_eq (P : Diagram.PD) (o : P.Orientation)
    {x y : Fin P.numCrossings × Fin 4}
    (h : (P.toLinkDiagram o).toUnorientedDiagram.circleAt x =
      (P.toLinkDiagram o).toUnorientedDiagram.circleAt y) :
    P.dartCircle (fun _ => false) (P.slotDart o x) =
      P.dartCircle (fun _ => false) (P.slotDart o y) := by
  set q := fun z => P.dartCircle (fun _ => false) (P.slotDart o z) with hq
  have hedge : ∀ z, q ((P.toLinkDiagram o).toUnorientedDiagram.edge z) = q z :=
    fun z => (congrArg _ (P.slotDart_toLinkDiagram_edge o z)).trans (P.dartCircle_edge _ _)
  have hsmooth : ∀ z, q ((P.toLinkDiagram o).toUnorientedDiagram.arcPartner false z) = q z := by
    intro z
    have h : (P.toLinkDiagram o).toUnorientedDiagram.arcPartner false z =
        (P.toLinkDiagram o).toUnorientedDiagram.smoothPartner ∅ z := by
      obtain ⟨c, s⟩ := z
      refine Prod.ext rfl ?_
      show ![1, 0, 3, 2] s = if c ∈ (∅ : Finset _) then ![3, 2, 1, 0] s else ![1, 0, 3, 2] s
      rw [if_neg (Finset.notMem_empty _)]
    refine (congrArg q h).trans ((congrArg (P.dartCircle fun _ => false)
      (P.slotDart_smoothPartner o ∅ z)).trans ?_)
    rw [show (fun c : P.Crossing => decide (c ∈ (∅ : Finset P.Crossing))) = fun _ => false from
      funext fun c => decide_eq_false (Finset.notMem_empty c)]
    exact P.dartCircle_smooth _ _
  have hside : ∀ {u v}, (P.toLinkDiagram o).toUnorientedDiagram.side u =
      (P.toLinkDiagram o).toUnorientedDiagram.side v → q u = q v := fun huv =>
    apply_eq_of_side_eq huv fun z _ => (hsmooth _).trans (hedge z)
  rcases circleAt_eq_iff.1 h with h | h
  · exact (hside h).symm
  · exact ((hside h).trans (hedge x)).symm

/-- Opposite darts of a crossing lie on the two circles at its band. -/
theorem sym2_dartCircle_opp (P : Diagram.PD) (d : P.Dart) :
    s(P.dartCircle (fun _ => false) d, P.dartCircle (fun _ => false) (P.opp d)) =
      s(P.dartCircle (fun _ => false) (d.1, 0), P.dartCircle (fun _ => false) (d.1, 2)) := by
  rw [← P.sym2_dartCircle_smooth_true d]
  suffices h : P.smooth (fun _ => false) (P.opp d) = P.smooth (fun _ => true) d by
    rw [← h, P.dartCircle_smooth]
  obtain ⟨c, i⟩ := d
  have hopp : P.isOver (c, i + 2) = P.isOver (c, i) := by
    rw [show i + 2 = i + 1 + 1 by ring, P.isOver_rot, P.isOver_rot, Bool.not_not]
  obtain ⟨h3, h4⟩ : i + 2 + 1 = i - 1 ∧ i + 2 - 1 = i + 1 := by
    clear hopp
    revert i
    decide
  cases hb : P.isOver (c, i) <;>
    simp [Diagram.PD.smooth, Diagram.PD.opp, hopp, hb, h3, h4]

/-- **The strips of the upper ball of a prime alternating diagram are joined**, when the
two-edge loops of its all-`A` state graph lie in twist regions. -/
theorem hasJoinedStrips_of_isAlternating {P : Diagram.PD} (o : P.Orientation)
    (ha : P.IsAlternating) (hp : P.IsPrime) (ht : P.TwoEdgeLoopsInTwistRegions) :
    HasJoinedStrips (P.toLinkDiagram o).toUnorientedDiagram := by
  set D := (P.toLinkDiagram o).toUnorientedDiagram with hD
  set φ := fun x => P.slotDart o x with hφ
  have halt : ∀ x, D.FacesBand (D.edge x) ↔ ¬D.FacesBand x := fun x => by
    refine (facesBand_iff_isOver P o _).trans
      (Iff.trans ?_ (not_congr (facesBand_iff_isOver P o x)).symm)
    rw [show P.slotDart o (D.edge x) = P.edge (P.slotDart o x) from
      P.slotDart_toLinkDiagram_edge o x, ha]
    simp
  -- the faces of the code are those of the diagram, seen from the other ends of the edges
  have hback : ∀ x, P.nextCorner (P.edge (φ (facePerm D x))) = P.edge (φ x) := fun x => by
    show P.rot (P.edge (P.edge (φ (facePerm D x)))) = _
    rw [P.edge_edge]
    exact slotDart_facePerm P o x
  have hcycle : ∀ {x y}, (facePerm D).SameCycle x y →
      P.nextCorner.SameCycle (P.edge (φ x)) (P.edge (φ y)) := fun {x y} hxy => by
    obtain ⟨n, rfl⟩ := hxy.exists_nat_pow_eq
    induction n with
    | zero => exact SameCycle.rfl
    | succ n ih =>
      rw [pow_succ', mul_apply]
      refine (ih (sameCycle_pow_right.2 SameCycle.rfl)).trans ?_
      rw [← hback]
      exact sameCycle_apply_left.2 SameCycle.rfl
  refine hasJoinedStrips_of_alternating halt (fun x y hxy hlo => ?_) fun c c' he => ?_
  · -- A white face meets a circle once.
    have hnot : ∀ z : Slot D, ¬D.FacesBand (D.edge z.1) := fun z e => (halt z.1).1 e z.2
    have hside := side_edge_congr (side_eq_of_lo_eq halt hlo)
    obtain ⟨k, hk⟩ := exists_iterate_eq hside
    have hwalk : ∀ j, ¬D.FacesBand ((⇑D.nextSlot)^[j] (D.edge x.1)) ∧
        (⇑(facePerm D))^[j] (D.edge x.1) = (⇑D.nextSlot)^[j] (D.edge x.1) := by
      intro j
      induction j with
      | zero => exact ⟨hnot x, rfl⟩
      | succ j ih =>
        have hn : ¬D.FacesBand (D.nextSlot ((⇑D.nextSlot)^[j] (D.edge x.1))) :=
          fun e => ih.1 ((facesBand_nextSlot_iff halt _).1 e)
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih.2]
        exact ⟨hn, (facesBand_facePerm _).2.1 hn⟩
    have h1 := hcycle ((sameCycle_faceWalk_iff x y).1 hxy)
    have h2 : P.nextCorner.SameCycle (φ x.1) (φ y.1) := by
      have h := hcycle (x := D.edge x.1) (y := D.edge y.1)
        ⟨k, by rw [zpow_natCast, Equiv.Perm.coe_pow, (hwalk k).2, hk]⟩
      have he : ∀ z, P.edge (φ (D.edge z)) = φ z := fun z => by
        exact (congrArg P.edge (P.slotDart_toLinkDiagram_edge o z)).trans (P.edge_edge _)
      rwa [he, he] at h
    exact Subtype.ext ((P.slotDart o).injective (hp.2 _ _ h2 h1)).symm
  · -- Bands between the same circles give parallel edges.
    set q := P.dartCircle (fun _ => false) with hq
    have hpair : ∀ b : Fin P.numCrossings,
        s(q (φ (b, 1)), q (φ (b, 3))) = s(q (b, 0), q (b, 2)) := by
      intro b
      have hopp : φ (b, 3) = P.opp (φ (b, 1)) := by
        refine Prod.ext rfl ?_
        show P.underInPos o b + (ZMod.finEquiv 4) 3 =
          P.underInPos o b + (ZMod.finEquiv 4) 1 + 2
        have key : ∀ u : ZMod 4, u + (ZMod.finEquiv 4) 3 = u + (ZMod.finEquiv 4) 1 + 2 := by decide
        exact key _
      rw [hopp]
      exact sym2_dartCircle_opp P _
    have hq' : s(q (c, 0), q (c, 2)) = s(q (c', 0), q (c', 2)) := by
      refine (hpair c).symm.trans (Eq.trans ?_ (hpair c'))
      rcases Sym2.eq_iff.1 he with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
      exacts [Sym2.eq_iff.2 (Or.inl ⟨dartCircle_eq_of_circleAt_eq P o e₁,
          dartCircle_eq_of_circleAt_eq P o e₂⟩),
        Sym2.eq_iff.2 (Or.inr ⟨dartCircle_eq_of_circleAt_eq P o e₁,
          dartCircle_eq_of_circleAt_eq P o e₂⟩)]
    refine Relation.EqvGen.mono (fun a b hab => ?_) c c' (ht c c' (q (c, 0)) (q (c, 2)) rfl hq')
    obtain ⟨d, rfl, rfl, hd⟩ := hab
    obtain ⟨x, hx⟩ := (P.slotDart o).surjective (d.1, d.2 - 1)
    have hrot : P.rot.Injective := fun u v e => by
      simpa [Diagram.PD.rot, Prod.ext_iff] using e
    have hx' : P.rot (φ x) = d := (congrArg P.rot hx).trans (by simp [Diagram.PD.rot])
    have h1 : P.rot (φ (facePerm D x)) = P.nextCorner d := by
      refine (slotDart_facePerm P o x).trans ?_
      have h : φ x = P.edge (P.nextCorner d) := hrot (hx'.trans hd.symm)
      show P.edge (φ x) = _
      rw [h, P.edge_edge]
    refine ⟨x, (P.slotDart o).injective (hrot ?_), ?_, ?_⟩
    · refine (slotDart_facePerm P o _).trans ?_
      refine Eq.trans ?_ hx'.symm
      show P.edge (φ (facePerm D x)) = d
      rw [show φ (facePerm D x) = P.edge d from hrot h1, P.edge_edge]
    · exact (congrArg (fun e : P.Dart => e.1) hx :)
    · exact (congrArg (fun e : P.Dart => e.1) h1 :)

end SkeinStructure.Guts.StateMap

end
