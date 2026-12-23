import Canon.Kirby.TangleCategory
import Canon.Kirby.TangleCategory.Witnesses.Handlebody
import Canon.Lemmas.FurtherTheory.Kirby.AdmissibleFixed
import Canon.Lemmas.FurtherTheory.Kirby.FixedAdmissible
import Canon.Lemmas.Kirby.FluxColouring
import Canon.Lemmas.Kirby.Handlebody.KnottedArc
import Canon.Lemmas.Kirby.KirbyIdentityDiagram
import Canon.Lemmas.FurtherNotions.KirbyComponent.Agreement

/-!
# Tests for Kirby diagrams and their 2-deformations

The two flux colourings over `ℤ/4` are unchanged by every 2-deformation.  The linking one separates
curls, crossings and dotted unknots around strands, the other one also sees a dotted unknot that
nothing passes through.

In a cancelling pair and in a slide the closed component may have any shape: it may be knotted,
linked with the rest and pass through further dotted unknots.  Such a component is cut at its
self-crossings into closures of monotone strands, and the 2-deformations stay the same.

The moves on diagrams are geometric.  Isotopic tangles have diagrams that are related by
2-deformations.  A dotted unknot stands for a 1-handle of dimension four and an undotted component
for a 2-handle, and two diagrams are related exactly when isotopies of the attaching maps,
cancelling pairs and slides relate the handlebodies which they show.
-/

namespace Kirby.TangleCategorySanity

open KirbyDiagram CategoryTheory MonoidalCategory KirbyTangleCat

/-- Every 2-deformation keeps the flux colourings. -/
theorem twoDeformation_fluxValue (lk : Bool) {a b : ℕ} {f g : KirbyDiagram a b}
    (h : TwoDeformation f g) : fluxValue lk f = fluxValue lk g :=
  fluxValue_eq_of_twoDeformation h

/-- Two diagrams with an unequal colouring entry are not related. -/
theorem not_twoDeformation (lk : Bool) {a b : ℕ} {f g : KirbyDiagram a b} (x : Fluxes a)
    (y : Fluxes b) (h : fluxEntry lk f x y ≠ fluxEntry lk g x y) : ¬ TwoDeformation f g :=
  fun e => h (congrFun (congrFun (fluxValue_eq_of_twoDeformation e) x) y)

/-- Undotted arcs pair the ends: the number of bottom and top ends together is even. -/
theorem even_ends {a b : ℕ} (f : KirbyDiagram a b) : Even (a + b) := by
  induction f with
  | id a => exact ⟨a, rfl⟩
  | comp f g ih ih' => grind
  | tensor f g ih ih' => grind
  | crossing a b => exact ⟨a + b, by omega⟩
  | crossingInv a b => exact ⟨a + b, by omega⟩
  | cup => exact ⟨1, rfl⟩
  | cap => exact ⟨1, rfl⟩
  | ring n => exact ⟨n, rfl⟩

/-- A dotted unknot around a strand is not a bare strand. -/
theorem not_ring_one : ¬ TwoDeformation (ring 1) (KirbyDiagram.id 1) :=
  not_twoDeformation true ![1] ![1] (by decide +kernel)

/-- A 0-framed unknot is not the empty diagram. -/
theorem not_unknot_empty : ¬ TwoDeformation (cup.comp cap) (KirbyDiagram.id 0) :=
  not_twoDeformation true ![] ![] (by decide +kernel)

/-- A crossing is not its inverse. -/
theorem not_crossing_eq_inv : ¬ TwoDeformation (crossing 1 1) (crossingInv 1 1) :=
  not_twoDeformation true ![1, 1] ![1, 1] (by decide +kernel)

/-- A positive curl is not a straight strand. -/
theorem not_kink_trivial : ¬ TwoDeformation (bundleKink true 1) (KirbyDiagram.id 1) :=
  not_twoDeformation true ![1] ![1] (by decide +kernel)

/-- A positive curl is not a negative one. -/
theorem not_kink_sign : ¬ TwoDeformation (bundleKink true 1) (bundleKink false 1) :=
  not_twoDeformation true ![1] ![1] (by decide +kernel)

/-- The colourings of a crossing multiply by the phase of the two fluxes. -/
theorem fluxEntry_crossing : fluxEntry true (crossing 1 1) ![1, 2] ![2, 1] = 4 := by
  decide +kernel

/-- A zigzag straightens. -/
theorem zigzag : homMk ((cup.tensor (KirbyDiagram.id 1)).comp
    ((KirbyDiagram.id 1).tensor cap)) = homMk (KirbyDiagram.id 1) :=
  homMk_sound TwoDeformation.zigzag_left

/-- A circle through a dotted unknot of its own is the empty diagram. -/
theorem ringedUnknot_empty :
    TwoDeformation
      ((MarkedStrand.side (KirbyDiagram.id 0) (KirbyDiagram.id 0)).ringedClosure)
      ((MarkedStrand.side (KirbyDiagram.id 0) (KirbyDiagram.id 0)).realize 0) :=
  TwoDeformation.cancel_pair _

/-- A slide over a separate component with one positive curl changes the framing of the strand
and links it with the component, as the band sum with a parallel copy does. -/
theorem slide_over_kinked (x y : Fluxes 1) :
    fluxEntry true (MarkedStrand.kink 0 0 true).slid x y =
      fluxEntry true ((MarkedStrand.kink 0 0 true).closure.tensor (KirbyDiagram.id 1)) x y :=
  (congrFun (congrFun (fluxValue_eq_of_twoDeformation
    (TwoDeformation.slide (MarkedStrand.kink 0 0 true))) x) y).symm

/-- The diagram of a bottom arc and a top arc through one dotted unknot squares to itself: this
uses a slide and the cancelling of a pair. -/
theorem identityHom_idempotent : identityHom ≫ identityHom = identityHom :=
  identityHom_comp_identityHom

/-- A maximum may stand beside the marked strand, which so changes the number of its neighbours. -/
theorem markedStrand_beside_maximum : Nonempty (MarkedStrand 2 0 0 0) :=
  ⟨MarkedStrand.side cap (KirbyDiagram.id 0)⟩

/-- A curl changes sides without changing its sign. -/
theorem not_kink_side_negative : ¬ TwoDeformation (bundleKink false 1) kinkLeft :=
  not_twoDeformation true ![1] ![1] (by decide +kernel)

/-- Crossing twice with the same strand over is a full twist, not the identity. -/
theorem not_crossing_square :
    ¬ TwoDeformation ((crossing 1 1).comp (crossing 1 1)) (KirbyDiagram.id (1 + 1)) :=
  not_twoDeformation true ![1, 1] ![1, 1] (by decide +kernel)

/-- Pushing a maximum through a disk leaves the disk around the other strands. -/
theorem not_ring_erased :
    ¬ TwoDeformation
      ((ring (1 + 2 + 0)).comp (((KirbyDiagram.id 1).tensor cap).tensor (KirbyDiagram.id 0)))
      (((KirbyDiagram.id 1).tensor cap).tensor (KirbyDiagram.id 0)) :=
  not_twoDeformation true ![1, 0, 0] ![1] (by decide +kernel)

/-- A closed component without a dotted unknot is not erased. -/
theorem not_closure_erased :
    ¬ TwoDeformation
      ((MarkedStrand.side (KirbyDiagram.id 0) (KirbyDiagram.id 0)).closure)
      ((MarkedStrand.side (KirbyDiagram.id 0) (KirbyDiagram.id 0)).realize 0) :=
  not_twoDeformation true ![] ![] (by decide +kernel)

/-- A slide keeps the component that is slid over. -/
theorem not_slide_erases :
    ¬ TwoDeformation
      ((MarkedStrand.side (KirbyDiagram.id 0) (KirbyDiagram.id 0)).closure.tensor
        (KirbyDiagram.id 1))
      (((MarkedStrand.side (KirbyDiagram.id 0) (KirbyDiagram.id 0)).realize 0).tensor
        (KirbyDiagram.id 1)) :=
  not_twoDeformation true ![1] ![1] (by decide +kernel)

/-- The curl of a marked strand carries its framing into the diagram. -/
theorem not_kink_dropped :
    ¬ TwoDeformation ((MarkedStrand.kink 0 0 true).realize 1)
      ((KirbyDiagram.id 0).tensor (KirbyDiagram.id 1) |>.tensor (KirbyDiagram.id 0)) :=
  not_twoDeformation true ![1] ![1] (by decide +kernel)

/-- The dotted unknot of a marked strand runs round both the marked strand and its neighbour, so
the two of them are not two bare strands. -/
theorem not_markedRing_pair :
    ¬ TwoDeformation ((MarkedStrand.ring 0 1 0 0).realize 1) (KirbyDiagram.id 2) :=
  not_twoDeformation true ![2, 1] ![2, 1] (by decide +kernel)

/-- A strand through the disk of a dotted unknot is not a strand beside a dotted unknot. -/
theorem not_ring_one_free :
    ¬ TwoDeformation (ring 1) ((ring 0).tensor (KirbyDiagram.id 1)) :=
  not_twoDeformation true ![1] ![1] (by decide +kernel)

/-- A dotted unknot that nothing passes through is not the empty diagram. -/
theorem not_ring_zero_empty : ¬ TwoDeformation (ring 0) (KirbyDiagram.id 0) :=
  not_twoDeformation false ![] ![] (by decide +kernel)

/-- A dotted unknot that nothing passes through is not a 0-framed unknot. -/
theorem not_ring_zero_unknot : ¬ TwoDeformation (ring 0) (cup.comp cap) :=
  not_twoDeformation true ![] ![] (by decide +kernel)

/-- A marked strand passing over its right neighbour is a crossing in which the left strand is
over, and passing under it is the inverse crossing. -/
theorem passRight_realize (isOver : Bool) :
    TwoDeformation ((MarkedStrand.passRight 0 0 isOver).realize 1)
      (if isOver then crossing 1 1 else crossingInv 1 1) := by
  cases isOver <;>
    exact .trans (.comp_id _) (.trans (.id_comp _) (.trans (.tensor_zero _)
      (.trans (.symm (.comp_id _)) (.trans (.zero_tensor _) (.id_comp _)))))

/-- A marked strand passing over its left neighbour is a crossing in which the right strand is
over, and passing under it is the other crossing. -/
theorem passLeft_realize (isOver : Bool) :
    TwoDeformation ((MarkedStrand.passLeft 0 0 isOver).realize 1)
      (if isOver then crossingInv 1 1 else crossing 1 1) := by
  cases isOver <;>
    exact .trans (.comp_id _) (.trans (.id_comp _) (.trans (.tensor_zero _)
      (.trans (.symm (.comp_id _)) (.trans (.zero_tensor _) (.id_comp _)))))

/-- A curl of a marked strand is a curl of the same sign of that strand. -/
theorem kink_realize (positive : Bool) :
    TwoDeformation ((MarkedStrand.kink 0 0 positive).realize 1) (bundleKink positive 1) :=
  .trans (.tensor_zero _) (.trans (.symm (.comp_id _)) (.trans (.zero_tensor _) (.id_comp _)))

/-- It is not a curl of the other sign. -/
theorem not_kink_realize_negative :
    ¬ TwoDeformation ((MarkedStrand.kink 0 0 true).realize 1) (bundleKink false 1) :=
  fun h => not_kink_sign (.trans (.symm (kink_realize true)) h)

/-- A marked strand that goes to the other side of a neighbour and back, over it both times, is
free of it. -/
theorem passOver_twice :
    TwoDeformation
      (((MarkedStrand.passRight 0 0 true).comp (MarkedStrand.passLeft 0 0 true)).realize 1)
      (KirbyDiagram.id 2) :=
  .trans (.comp_congr (passRight_realize true) (passLeft_realize true)) (.crossing_inv 1 1)

/-- Going over and coming back under, it winds round the neighbour. -/
theorem not_passOver_passUnder :
    ¬ TwoDeformation
      (((MarkedStrand.passRight 0 0 true).comp (MarkedStrand.passLeft 0 0 false)).realize 1)
      (KirbyDiagram.id 2) :=
  not_twoDeformation true ![1, 1] ![1, 1] (by decide +kernel)

/-- Passing right over a neighbour is not passing under it: the phases are opposite. -/
theorem fluxEntry_passRight :
    fluxEntry true ((MarkedStrand.passRight 0 0 true).realize 1) ![1, 1] ![1, 1] = 2 ∧
      fluxEntry true ((MarkedStrand.passRight 0 0 false).realize 1) ![1, 1] ![1, 1] = 3 := by
  decide +kernel

/-- Passing left over a neighbour has the phase opposite to passing right over it. -/
theorem fluxEntry_passLeft :
    fluxEntry true ((MarkedStrand.passLeft 0 0 true).realize 1) ![1, 1] ![1, 1] = 3 ∧
      fluxEntry true ((MarkedStrand.passLeft 0 0 false).realize 1) ![1, 1] ![1, 1] = 2 := by
  decide +kernel

/-- Both copies of a doubled marked strand cross the neighbour, which ends on their left. -/
theorem fluxEntry_passRight_doubled :
    fluxEntry true ((MarkedStrand.passRight 0 0 true).realize 2) ![1, 2, 1] ![1, 1, 2] = 3 := by
  decide +kernel

/-- A crossing of no strands with one strand is that strand, and so is its inverse. -/
theorem crossing_zero_one :
    TwoDeformation (crossing 0 1) (KirbyDiagram.id 1) ∧
      TwoDeformation (crossingInv 0 1) (KirbyDiagram.id 1) := by
  have unit : ∀ {a b : ℕ} (f : KirbyDiagram a b),
      TwoDeformation (((KirbyDiagram.id 0).tensor f).comp (strands (Nat.zero_add b)))
        ((strands (Nat.zero_add a)).comp f) := fun f => .zero_tensor f
  have left : TwoDeformation ((KirbyDiagram.id 0).tensor (crossing 0 1)) (crossing 0 1) :=
    .trans (.symm (.comp_id _)) (.trans (unit _) (.id_comp _))
  have idem : TwoDeformation (crossing 0 1) ((crossing 0 1).comp (crossing 0 1)) :=
    .trans (.crossing_add_left 0 0 1) (.trans (.id_comp _) (.comp_congr left
      (.trans (.id_comp _) (.trans (.comp_id _) (.tensor_zero _)))))
  have h : TwoDeformation (crossing 0 1) (KirbyDiagram.id 1) :=
    .trans (.symm (.comp_id _)) (.trans (.comp_congr (.refl _) (.symm (.crossing_inv 0 1)))
      (.trans (.symm (.assoc _ _ _)) (.trans (.comp_congr (.symm idem) (.refl _))
        (.crossing_inv 0 1))))
  exact ⟨h, .trans (.symm (.id_comp _))
    (.trans (.comp_congr (.symm h) (.refl _)) (.crossing_inv 0 1))⟩

/-- A crossing of one strand with no strands is that strand, and so is its inverse. -/
theorem crossing_one_zero :
    TwoDeformation (crossing 1 0) (KirbyDiagram.id 1) ∧
      TwoDeformation (crossingInv 1 0) (KirbyDiagram.id 1) := by
  have left : TwoDeformation ((KirbyDiagram.id 0).tensor (crossing 1 0)) (crossing 1 0) :=
    .trans (.symm (.comp_id _)) (.trans (.zero_tensor _) (.id_comp _))
  have idem : TwoDeformation (crossing 1 0) ((crossing 1 0).comp (crossing 1 0)) :=
    .trans (.crossing_add_right 1 0 0) (.trans (.id_comp _) (.comp_congr (.tensor_zero _)
      (.trans (.id_comp _) (.trans (.comp_id _) left))))
  have h : TwoDeformation (crossing 1 0) (KirbyDiagram.id 1) :=
    .trans (.symm (.comp_id _)) (.trans (.comp_congr (.refl _) (.symm (.crossing_inv 1 0)))
      (.trans (.symm (.assoc _ _ _)) (.trans (.comp_congr (.symm idem) (.refl _))
        (.crossing_inv 1 0))))
  exact ⟨h, .trans (.symm (.id_comp _))
    (.trans (.comp_congr (.symm h) (.refl _)) (.crossing_inv 1 0))⟩

/-- A cancelling pair may wind round the rest: a closed component linked with a strand is erased
together with its dotted unknot, leaving the bare strand. -/
theorem linkedPair_erased :
    TwoDeformation
      ((MarkedStrand.passLeft 0 0 true).comp (MarkedStrand.passRight 0 0 false)).ringedClosure
      (KirbyDiagram.id 1) := by
  refine .trans (.cancel_pair _) (.trans (.comp_congr ?_ ?_) (.id_comp _)) <;>
    refine .trans (.comp_id _) (.trans (.id_comp _) (.trans (.tensor_zero _)
      (.trans (.symm (.comp_id _)) (.trans (.zero_tensor _) (.trans (.id_comp _) ?_)))))
  · exact crossing_zero_one.2
  · exact crossing_one_zero.2
/-- Without the dotted unknot the linked component stays. -/
theorem not_linked_closure_erased :
    ¬ TwoDeformation
      ((MarkedStrand.passLeft 0 0 true).comp (MarkedStrand.passRight 0 0 false)).closure
      (KirbyDiagram.id 1) :=
  not_twoDeformation true ![1] ![1] (by decide +kernel)

/-- The `k` blackboard parallels of a long trefoil: three crossings of two bundles, the right one
turned back by nested arcs. -/
def trefoilArc (k : ℕ) : KirbyDiagram k k :=
  (((KirbyDiagram.id k).tensor (nestedCup k)).comp
      (strands (show k + (k + k) = k + k + k by omega))).comp
    ((((crossing k k).comp ((crossing k k).comp (crossing k k))).tensor (KirbyDiagram.id k)).comp
      ((strands (show k + k + k = k + (k + k) by omega)).comp
        ((KirbyDiagram.id k).tensor (nestedCap k))))

theorem homMk_trefoilArc (k : ℕ) : homMk (trefoilArc k) = trefoilTwist ⟨k⟩ := by
  simp only [trefoilTwist, monoidalComp, MonoidalCoherence.iso]
  simp [associator_eq, rightUnitor_eq]
  rw [trefoilArc]
  simp only [homMk_comp, homMk_strands, Category.assoc]
  repeat erw [Category.comp_id]
  simp only [← comp_whiskerRight_assoc]
  rfl

/-- A long trefoil and its parallels are the parallels of a marked strand up to 2-deformation,
although a marked strand runs upwards. -/
theorem exists_markedStrand_trefoil : ∃ T : MarkedStrand 0 0 0 0,
    TwoDeformation (T.realize 0) (KirbyDiagram.id 0) ∧
      TwoDeformation (T.realize 1) (trefoilArc 1) ∧
        TwoDeformation (T.realize 2) (trefoilArc 2) := by
  obtain ⟨T, hT⟩ := isArcFamily_trefoilTwist.exists_markedStrand
  have h (A : KirbyTangleCat) : HEq (homMk (T.realize A.ends)) (trefoilTwist A) :=
    (hT A).trans (unit_whiskerLeft_heq _)
  exact ⟨T, Quotient.exact ((eq_of_heq (h ⟨0⟩)).trans trefoilTwist_unit),
    Quotient.exact ((eq_of_heq (h ⟨1⟩)).trans (homMk_trefoilArc 1).symm),
    Quotient.exact ((eq_of_heq (h ⟨2⟩)).trans (homMk_trefoilArc 2).symm)⟩

/-- A knotted component through a dotted unknot of its own is erased: the trefoil with its
meridian dotted unknot is the empty diagram. -/
theorem trefoilPair_erased :
    TwoDeformation (cup.comp (((trefoilArc 1).tensor (ring 1)).comp cap)) (KirbyDiagram.id 0) := by
  obtain ⟨T, h₀, h₁, -⟩ := exists_markedStrand_trefoil
  have unit : ∀ {a b : ℕ} (f : KirbyDiagram a b),
      TwoDeformation (((KirbyDiagram.id 0).tensor f).comp (strands (Nat.zero_add b)))
        ((strands (Nat.zero_add a)).comp f) := fun f => .zero_tensor f
  refine .trans ?_ (.trans (.cancel_pair T) h₀)
  exact .comp_congr (.symm (.trans (.symm (.comp_id _)) (.trans (unit _) (.id_comp _))))
    (.comp_congr (.tensor_congr (.symm h₁) (.refl _))
      (.symm (.trans (.symm (.comp_id _)) (.trans (unit _) (.id_comp _)))))

/-- A strand slides over a trefoil: it is joined to a blackboard parallel of the knot, which
stays. -/
theorem slide_over_trefoil :
    TwoDeformation
      ((cup.comp (((trefoilArc 1).tensor (KirbyDiagram.id 1)).comp cap)).tensor (KirbyDiagram.id 1))
      (((nestedCup 2).tensor (KirbyDiagram.id 1)).comp
        (((trefoilArc 2).tensor ((KirbyDiagram.id 1).tensor (cap.comp cup))).comp
          ((nestedCap 2).tensor (KirbyDiagram.id 1)))) := by
  obtain ⟨T, -, h₁, h₂⟩ := exists_markedStrand_trefoil
  have unit : ∀ {a b : ℕ} (f : KirbyDiagram a b),
      TwoDeformation (((KirbyDiagram.id 0).tensor f).comp (strands (Nat.zero_add b)))
        ((strands (Nat.zero_add a)).comp f) := fun f => .zero_tensor f
  refine .trans (.tensor_congr ?_ (.refl _)) (.trans (.slide T) ?_)
  · exact .comp_congr (.symm (.trans (.symm (.comp_id _)) (.trans (unit _) (.id_comp _))))
      (.comp_congr (.tensor_congr (.symm h₁) (.refl _))
        (.symm (.trans (.symm (.comp_id _)) (.trans (unit _) (.id_comp _)))))
  · exact .comp_congr (.tensor_congr (.trans (.symm (.comp_id _)) (.trans (unit _) (.id_comp _)))
      (.refl _)) (.comp_congr (.trans (.id_comp _) (.tensor_congr h₂ (.refl _)))
        (.trans (.id_comp _) (.tensor_congr (.trans (.symm (.comp_id _))
          (.trans (unit _) (.id_comp _))) (.refl _))))

section AnyComponent

open FurtherNotions.KirbyComponent FurtherNotions.KirbyComponent.Ends

/-- The 2-deformations in which cancelling pairs and slides have closed components of any shape are
the same relation. -/
theorem deformation_iff {a b : ℕ} {f g : KirbyDiagram a b} : Deformation f g ↔ TwoDeformation f g :=
  deformation_iff_twoDeformation

/-- A closed component of any shape and a dotted unknot, whose disk is pierced once by this
component and by nothing else, cancel.  The component is the marked one of the diagram `D.comp E`,
and its strand between `D` and `E` passes through the dotted unknot. -/
theorem cancel_any {a b : ℕ} {p q : Ends}
    (D : Coloured (plain a) ((p.append (single true)).append q))
    (E : Coloured ((p.append (single true)).append q) (plain b)) (h : (D.comp E).IsConnected) :
    TwoDeformation
      ((D.realize 1).comp
        ((((KirbyDiagram.id (p.width 1)).tensor (ring 1)).tensor
          (KirbyDiagram.id (q.width 1))).comp (E.realize 1)))
      ((D.realize 0).comp (E.realize 0)) :=
  twoDeformation_cancel h

/-- A strand slides over a closed component of any shape: it is joined by a band to a parallel of
the component, which stays.  The component is the marked one of the diagram `D.comp E`, and the
strand is on the left of one of its strands between `D` and `E`. -/
theorem slide_any {a b : ℕ} {p q : Ends}
    (D : Coloured (plain a) ((p.append ((single false).append (single true))).append q))
    (E : Coloured ((p.append ((single false).append (single true))).append q) (plain b))
    (h : (D.comp E).IsConnected) :
    TwoDeformation ((D.realize 1).comp (E.realize 1))
      ((D.realize 2).comp
        ((((KirbyDiagram.id (p.width 2)).tensor
          ((cap.comp cup).tensor (KirbyDiagram.id 1))).tensor
            (KirbyDiagram.id (q.width 2))).comp (E.realize 2))) :=
  twoDeformation_slide_left h

end AnyComponent

section Geometry

open FurtherTheory.KirbyArcs FurtherNotions.KirbyHandles FurtherNotions.RelativeHandlebody
open StatementNotions (KirbyTangle Draws)
open StatementNotions.DrawnTangleSanity (isReadAs)

/-- **Isotopic tangles have diagrams that are related by 2-deformations**, when they have no dotted
unknots. -/
theorem twoDeformation_of_isotopic {p q a c : ℕ} {D E : KirbyDiagram p q} {K K' : KirbyTangle a c 0}
    (hD : Draws D K) (hE : Draws E K')
    (h : K.toFramedTangleB.FreeEndIsotopic K'.toFramedTangleB) : TwoDeformation D E :=
  Quotient.exact (((isReadAs hD).of_freeEndIsotopic h).eq (isReadAs hE))

/-- **2-deformations are the moves of handles.**  Two diagrams are related by 2-deformations exactly
when the relative 2-handlebodies which they show are related by isotopies of the attaching maps,
additions and deletions of a cancelling pair of a 1-handle and a 2-handle, and slides of a 2-handle
over another one. -/
theorem twoDeformation_iff_handleMoves {s t : ℕ} {D E : KirbyDiagram (2 * s) (2 * t)}
    {W W' : Handlebody s t} (hD : IsAdmissible D) (hE : IsAdmissible E) (h : Shows D W)
    (h' : Shows E W') : TwoDeformation D E ↔ Relation.EqvGen IsHandleMove W W' := by
  obtain ⟨x, hx, ex⟩ := h.exists_normalForm
  obtain ⟨y, hy, ey⟩ := h'.exists_normalForm
  have e := isKirbyValue_kirbyTangle.eq_iff W W'
  have f₁ := fixed_of_isAdmissible hD
  have f₂ := fixed_of_isAdmissible hE
  rw [kirbyTangle_eq_of_realises hx, kirbyTangle_eq_of_realises hy, ex, ey, f₁.2, f₁.1, f₂.2,
    f₂.1] at e
  exact ⟨fun h => e.1 (homMk_sound h), fun h => Quotient.exact (e.2 h)⟩

/-- **Every diagram shows a relative 2-handlebody** after a 2-deformation. -/
theorem exists_shows {s t : ℕ} (D : KirbyDiagram (2 * s) (2 * t)) :
    ∃ (E : KirbyDiagram (2 * s) (2 * t)) (W : Handlebody s t), TwoDeformation D E ∧ Shows E W := by
  obtain ⟨x, hx⟩ := NormalForm.toHom_surjective (homMk D)
  obtain ⟨W, hW⟩ := x.exists_realises
  obtain ⟨E, hE, e⟩ := exists_shows_of_realises hW
  exact ⟨E, W, Quotient.exact (hx.symm.trans e), hE⟩

/-- **Every relative 2-handlebody is shown by a diagram** after moves of its handles. -/
theorem exists_isAdmissible_shows {s t : ℕ} (W : Handlebody s t) :
    ∃ (W' : Handlebody s t) (D : KirbyDiagram (2 * s) (2 * t)),
      Relation.EqvGen IsHandleMove W W' ∧ IsAdmissible D ∧ Shows D W' := by
  obtain ⟨x, W', hx, hW', h⟩ := W.exists_realises_twoEquivalent
  obtain ⟨D, hD, e⟩ := exists_shows_of_realises hW'
  exact ⟨W', D, h, isAdmissible_of_fixed (e ▸ hx), hD⟩

end Geometry

/-- Two diagrams give one morphism exactly when they are related by 2-deformations. -/
theorem homMk_eq_iff {a b : ℕ} (f g : KirbyDiagram a b) :
    homMk f = homMk g ↔ TwoDeformation f g :=
  ⟨fun h => Quotient.exact h, homMk_sound⟩

/-- A dotted unknot around a strand is not the identity morphism. -/
theorem homMk_ring_ne : homMk (ring 1) ≠ homMk (KirbyDiagram.id 1) :=
  fun h => not_ring_one ((homMk_eq_iff _ _).1 h)

/-- The first morphism of a composite is at the bottom: a dotted unknot around the left strand below
a crossing is not one above it. -/
theorem comp_ring_crossing_ne :
    ((homMk ((ring 1).tensor (KirbyDiagram.id 1)) : KirbyTangleCat.mk 2 ⟶ ⟨2⟩) ≫
        (homMk (crossing 1 1) : KirbyTangleCat.mk 2 ⟶ ⟨2⟩) : KirbyTangleCat.mk 2 ⟶ ⟨2⟩) ≠
      homMk ((crossing 1 1).comp ((ring 1).tensor (KirbyDiagram.id 1))) :=
  fun h => not_twoDeformation true ![1, 0] ![0, 1] (by decide +kernel)
    ((homMk_eq_iff (((ring 1).tensor (KirbyDiagram.id 1)).comp (crossing 1 1)) _).1 h)

/-- Kirby tangles are braided but not symmetric. -/
theorem braiding_not_symmetric :
    (β_ (KirbyTangleCat.mk 1) ⟨1⟩).hom ≫ (β_ (KirbyTangleCat.mk 1) ⟨1⟩).hom ≠ 𝟙 _ :=
  fun h => not_crossing_square ((homMk_eq_iff _ _).1 h)

/-- An object carries no more than its number of ends, and every number of ends occurs. -/
theorem ends_bijective : Function.Bijective KirbyTangleCat.ends :=
  ⟨fun ⟨_⟩ ⟨_⟩ h => congrArg KirbyTangleCat.mk h, fun n => ⟨⟨n⟩, rfl⟩⟩

/-- The empty row of ends is an object different from a row with two ends. -/
theorem empty_row_ne_pair : KirbyTangleCat.mk 0 ≠ ⟨2⟩ :=
  fun h => absurd (congrArg KirbyTangleCat.ends h) (by decide)

/-- No Kirby tangle leads from one end to none: undotted arcs use two ends each. -/
theorem isEmpty_hom_one_zero : IsEmpty (KirbyTangleCat.mk 1 ⟶ ⟨0⟩) := by
  refine ⟨fun f => ?_⟩
  obtain ⟨T, -⟩ := homMk_surjective f
  exact Nat.not_even_one (even_ends T)

/-- The unit is the empty row, and rows add. -/
theorem unit_and_sum (a b : ℕ) :
    (𝟙_ KirbyTangleCat).ends = 0 ∧ (KirbyTangleCat.mk a ⊗ ⟨b⟩).ends = a + b :=
  ⟨rfl, rfl⟩

/-- An entry of the colouring matrix of a class. -/
def classEntry {X Y : KirbyTangleCat} (f : X ⟶ Y) (x : Fluxes X.ends) (y : Fluxes Y.ends) :
    ZMod 5 :=
  Quotient.lift (fun T => fluxEntry true T x y)
    (fun _ _ h => congrFun (congrFun (fluxValue_eq_of_twoDeformation (lk := true) h) x) y) f

/-- The first factor of a juxtaposition stands on the left: a dotted unknot around the strand of
the first factor stops a flux on the left end and lets one on the right end through. -/
theorem tensor_left_to_right :
    classEntry (homMk (ring 1) ⊗ₘ 𝟙 (KirbyTangleCat.mk 1)) ![1, 0] ![1, 0] = 0 ∧
      classEntry (homMk (ring 1) ⊗ₘ 𝟙 (KirbyTangleCat.mk 1)) ![0, 1] ![0, 1] = 1 := by
  constructor
  · change fluxEntry true ((ring 1).tensor (KirbyDiagram.id 1)) ![1, 0] ![1, 0] = 0
    decide +kernel
  · change fluxEntry true ((ring 1).tensor (KirbyDiagram.id 1)) ![0, 1] ![0, 1] = 1
    decide +kernel

/-- A dotted unknot around the first of two juxtaposed strands is not one around the second. -/
theorem tensor_ring_ne_right :
    (homMk (ring 1) ⊗ₘ 𝟙 (KirbyTangleCat.mk 1)) ≠ homMk ((KirbyDiagram.id 1).tensor (ring 1)) := by
  intro h
  have e := tensor_left_to_right.1
  rw [h] at e
  revert e
  change fluxEntry true ((KirbyDiagram.id 1).tensor (ring 1)) ![1, 0] ![1, 0] = 0 → False
  decide +kernel

end Kirby.TangleCategorySanity
