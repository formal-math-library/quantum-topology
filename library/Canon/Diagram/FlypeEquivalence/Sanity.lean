/-
Tests for flype-related diagrams.
-/
import Canon.Diagram.Flype.Sanity
import Canon.Diagram.FlypeEquivalence

/-!
# Tests for flype-related diagrams

The notion `Diagram.PD.FlypeEquivalent` is tested on the diagrams of
`Canon/Lemmas/Diagram/FlypeExamples.lean` and on the standard diagrams.

* The notion in other words: two diagrams are flype-related exactly when a finite list of
  diagrams joins them in which neighbours differ by a flype, in one direction or the other, or by
  a relabelling (`flypeEquivalent_iff_exists_isChain`); being flype-related is the finest
  equivalence relation under which every diagram is related to its flypes and to its relabellings
  (`flypeEquivalent_equivalence`, `flypeEquivalent_iff_forall_equivalence`); and it is the
  relation `Diagram.PD.FlypeRelated`, whose two further clauses hold for every code
  (`flypeEquivalent_iff_flypeRelated`).
* Examples: the closed braid diagram `sixThree` of the knot `6_3` and its flype `sixThreeFlyped`,
  which is no relabelling of it (`flypeEquivalent_sixThree`); the diagrams `threeKinks` and
  `threeKinksTwice` of the unknot, which are two flypes apart and differ neither by one flype nor
  by a relabelling (`flypeEquivalent_threeKinks_threeKinksTwice`,
  `not_isFlype_threeKinks_threeKinksTwice`); two codes of one diagram
  (`flypeEquivalent_curl_curlRotated`); every diagram and the same diagram seen from the other
  side of the sphere (`flypeEquivalent_turnOver`); diagrams in two pieces
  (`flypeEquivalent_threeKinksHopf`, `flypeEquivalent_twoKinksCircle_twoCurls`); every diagram and
  itself, also the empty diagram and the diagrams made of circles (`flypeEquivalent_refl`,
  `flypeEquivalent_unlink_iff`).
* Diagrams that are not flype-related: the two trefoil diagrams, mirror images of each other, and
  the diagram `curl` with one crossing and its mirror image
  (`not_flypeEquivalent_trefoilLeft_trefoilRight`, `not_flypeEquivalent_curl_mirror`); the
  diagram `sixThreeFlyped` with the crossings of the turned tangle changed back
  (`not_flypeEquivalent_sixThree_crossingChange`); the Hopf link diagram and a diagram in two
  pieces (`not_flypeEquivalent_hopf_twoCurls`); diagrams with different numbers of crossings or
  of circles (`not_flypeEquivalent_trefoil_figureEight`, `flypeEquivalent_unlink_iff`).
* What flype-related diagrams share: the number of crossings and of components, connectedness, if
  they are connected alternation, and the writhes of their orientations
  (`numCrossings_eq_of_flypeEquivalent`, `numComponents_eq_of_flypeEquivalent`,
  `isConnected_iff_of_flypeEquivalent`, `isAlternating_iff_of_flypeEquivalent`,
  `exists_writhe_eq_of_flypeEquivalent`), and every quantity that flypes and relabellings keep
  (`eq_of_flypeEquivalent`).
-/

namespace Diagram.PD.FlypeEquivalenceSanity

open Example FlypeExample

/-! ### The notion in other words -/

/-- Two diagrams are flype-related exactly when they are related by `Diagram.PD.FlypeRelated`:
that relation asks in addition that both codes be diagrams on the sphere, which every code
is. -/
theorem flypeEquivalent_iff_flypeRelated (D D' : PD) :
    D.FlypeEquivalent D' ↔ D.FlypeRelated D' :=
  flypeRelated_iff_eqvGen.symm

/-- A flype of a diagram is flype-related to it. -/
theorem flypeEquivalent_of_isFlype {D D' : PD} (h : D.IsFlype D') : D.FlypeEquivalent D' :=
  Relation.EqvGen.rel _ _ (Or.inl h)

/-- A diagram is flype-related to each diagram of which it is a flype. -/
theorem flypeEquivalent_of_isFlype_symm {D D' : PD} (h : D.IsFlype D') :
    D'.FlypeEquivalent D :=
  Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl h))

/-- A relabelling of a diagram, which is the same diagram on the sphere up to an isotopy, is
flype-related to it. -/
theorem flypeEquivalent_of_iso {D D' : PD} (h : D.Iso D') : D.FlypeEquivalent D' :=
  Relation.EqvGen.rel _ _ (Or.inr h)

/-- Every diagram is flype-related to itself, by the chain without steps. -/
theorem flypeEquivalent_refl (D : PD) : D.FlypeEquivalent D :=
  Relation.EqvGen.refl D

/-- Being flype-related is symmetric. -/
theorem flypeEquivalent_symm {D D' : PD} (h : D.FlypeEquivalent D') : D'.FlypeEquivalent D :=
  Relation.EqvGen.symm _ _ h

/-- Being flype-related is transitive: chains of flypes and relabellings can be joined. -/
theorem flypeEquivalent_trans {D D' D'' : PD} (h : D.FlypeEquivalent D')
    (h' : D'.FlypeEquivalent D'') : D.FlypeEquivalent D'' :=
  Relation.EqvGen.trans _ _ _ h h'

/-- Being flype-related is an equivalence relation on diagrams. -/
theorem flypeEquivalent_equivalence : Equivalence FlypeEquivalent :=
  ⟨flypeEquivalent_refl, flypeEquivalent_symm, flypeEquivalent_trans⟩

/-- Being flype-related is the finest equivalence relation under which a diagram is related to
each of its flypes and to each of its relabellings: two diagrams are flype-related exactly when
every such equivalence relation relates them. -/
theorem flypeEquivalent_iff_forall_equivalence (D D' : PD) :
    D.FlypeEquivalent D' ↔ ∀ r : PD → PD → Prop, Equivalence r →
      (∀ E E' : PD, E.IsFlype E' → r E E') → (∀ E E' : PD, E.Iso E' → r E E') → r D D' := by
  refine ⟨fun h r hr hf hi => ?_, fun h => h _ flypeEquivalent_equivalence
    (fun _ _ => flypeEquivalent_of_isFlype) (fun _ _ => flypeEquivalent_of_iso)⟩
  induction h with
  | rel E E' h => exact h.elim (hf E E') (hi E E')
  | refl E => exact hr.refl E
  | symm E E' _ ih => exact hr.symm ih
  | trans E E' E'' _ _ ih ih' => exact hr.trans ih ih'

/-- A finite sequence of flypes and isotopies: two diagrams are flype-related exactly when there
is a finite list of diagrams, which starts at the first and ends at the second, such that each
diagram of the list is a flype of the one before it, or has the one before it as a flype, or is a
relabelling of it. -/
theorem flypeEquivalent_iff_exists_isChain (D D' : PD) :
    D.FlypeEquivalent D' ↔ ∃ l : List PD,
      List.IsChain (fun E E' : PD => E.IsFlype E' ∨ E'.IsFlype E ∨ E.Iso E') (D :: l) ∧
        (D :: l).getLast (List.cons_ne_nil D l) = D' := by
  have hstep : Relation.SymmGen (fun E E' : PD => E.IsFlype E' ∨ E.Iso E') =
      fun E E' : PD => E.IsFlype E' ∨ E'.IsFlype E ∨ E.Iso E' := by
    funext E E'
    exact propext ⟨fun h => h.elim (fun h => h.elim Or.inl fun h => Or.inr (Or.inr h))
        fun h => h.elim (fun h => Or.inr (Or.inl h)) fun h => Or.inr (Or.inr h.symm),
      fun h => h.elim (fun h => Or.inl (Or.inl h))
        fun h => h.elim (fun h => Or.inr (Or.inl h)) fun h => Or.inl (Or.inr h)⟩
  unfold FlypeEquivalent
  rw [← Relation.EqvGen.reflTransGen_symmGen, hstep]
  exact ⟨List.exists_isChain_cons_of_relationReflTransGen,
    fun ⟨l, h₁, h₂⟩ => List.relationReflTransGen_of_exists_isChain_cons l h₁ h₂⟩

/-- A quantity that every flype and every relabelling keeps takes the same value on flype-related
diagrams. -/
theorem eq_of_flypeEquivalent {α : Sort*} (f : PD → α)
    (hf : ∀ D D' : PD, D.IsFlype D' → f D = f D') (hi : ∀ D D' : PD, D.Iso D' → f D = f D')
    {D D' : PD} (h : D.FlypeEquivalent D') : f D = f D' :=
  (flypeEquivalent_iff_forall_equivalence D D').1 h (fun E E' => f E = f E')
    ⟨fun _ => rfl, fun h => h.symm, fun h h' => h.trans h'⟩ hf hi

/-! ### Examples -/

/-- The source's kind of example: the closed braid diagram `sixThree` of the knot `6_3` and the
diagram `sixThreeFlyped`, obtained from it by the flype along the curve through the crossing `4`
round the crossings `0` and `1`, are flype-related. -/
theorem flypeEquivalent_sixThree : sixThree.FlypeEquivalent sixThreeFlyped :=
  flypeEquivalent_of_isFlype isFlype_sixThree

/-- The two diagrams of that example are not the same diagram on the sphere: no relabelling
carries one code to the other. -/
theorem flypeEquivalent_sixThree_and_not_iso :
    sixThree.FlypeEquivalent sixThreeFlyped ∧ ¬ sixThree.Iso sixThreeFlyped :=
  ⟨flypeEquivalent_sixThree, not_iso_sixThree_sixThreeFlyped⟩

/-- A chain of two flypes: the diagrams `threeKinks` and `threeKinksTwice` of the unknot with
three nugatory crossings are flype-related, through the diagram `threeKinksFlyped`. -/
theorem flypeEquivalent_threeKinks_threeKinksTwice : threeKinks.FlypeEquivalent threeKinksTwice :=
  flypeEquivalent_trans (flypeEquivalent_of_isFlype isFlype_threeKinks_and_not_iso.1)
    (flypeEquivalent_of_isFlype isFlype_threeKinksFlyped_threeKinksTwice)

/-- The chain of that example needs its two steps: the second diagram is neither a flype nor a
relabelling of the first, though the two are flype-related. -/
theorem flypeEquivalent_threeKinks_threeKinksTwice_and_not :
    threeKinks.FlypeEquivalent threeKinksTwice ∧ ¬ threeKinks.IsFlype threeKinksTwice ∧
      ¬ threeKinks.Iso threeKinksTwice :=
  ⟨flypeEquivalent_threeKinks_threeKinksTwice, not_isFlype_threeKinks_threeKinksTwice,
    not_iso_threeKinks_threeKinksTwice⟩

/-- Two codes of one diagram are flype-related: the diagram `curl` and the same diagram with the
darts of its crossing renumbered by a quarter turn. -/
theorem flypeEquivalent_curl_curlRotated : curl.FlypeEquivalent curlRotated :=
  flypeEquivalent_of_iso iso_curl_curlRotated

/-- Every diagram is flype-related to the same diagram seen from the other side of the sphere. -/
theorem flypeEquivalent_turnOver (D : PD) : D.FlypeEquivalent D.turnOver :=
  (flypeEquivalent_iff_flypeRelated _ _).2 (flypeRelated_turnOver D)

/-- A flype in one piece of a diagram in two pieces: the diagram `threeKinksHopf`, three kinks
beside a Hopf link, is flype-related to `threeKinksFlypedHopf`. -/
theorem flypeEquivalent_threeKinksHopf : threeKinksHopf.FlypeEquivalent threeKinksFlypedHopf :=
  flypeEquivalent_of_isFlype isFlype_threeKinksHopf.1

/-- A flype that carries a crossing over to a circle: two kinks with a circle apart from them are
flype-related to two separate diagrams of the unknot with one crossing each. -/
theorem flypeEquivalent_twoKinksCircle_twoCurls : twoKinksCircle.FlypeEquivalent twoCurls :=
  flypeEquivalent_of_isFlype isFlype_twoKinksCircle_twoCurls.1

/-- The diagrams made of circles are flype-related exactly when they have the same number of
circles; the empty diagram is flype-related to itself only. -/
theorem flypeEquivalent_unlink_iff {k l : ℕ} : (unlink k).FlypeEquivalent (unlink l) ↔ k = l :=
  (flypeEquivalent_iff_flypeRelated _ _).trans flypeRelated_unlink_iff

/-! ### What flype-related diagrams share -/

/-- Flype-related diagrams have the same number of crossings. -/
theorem numCrossings_eq_of_flypeEquivalent {D D' : PD} (h : D.FlypeEquivalent D') :
    D.numCrossings = D'.numCrossings :=
  ((flypeEquivalent_iff_flypeRelated D D').1 h).numCrossings_eq

/-- Flype-related diagrams draw links with the same number of components. -/
theorem numComponents_eq_of_flypeEquivalent {D D' : PD} (h : D.FlypeEquivalent D') :
    D.numComponentsB = D'.numComponentsB :=
  ((flypeEquivalent_iff_flypeRelated D D').1 h).numComponents_eq

/-- A diagram that is flype-related to a connected diagram is connected. -/
theorem isConnected_iff_of_flypeEquivalent {D D' : PD} (h : D.FlypeEquivalent D') :
    D.IsConnected ↔ D'.IsConnected :=
  ((flypeEquivalent_iff_flypeRelated D D').1 h).isConnected_iff

/-- Connected flype-related diagrams are alternating together. -/
theorem isAlternating_iff_of_flypeEquivalent {D D' : PD} (h : D.FlypeEquivalent D')
    (hD : D.IsConnected) : D.IsAlternating ↔ D'.IsAlternating :=
  ((flypeEquivalent_iff_flypeRelated D D').1 h).isAlternating_iff hD

/-- Flype-related diagrams have the same writhes: for every orientation of the first there is an
orientation of the second with the same writhe. -/
theorem exists_writhe_eq_of_flypeEquivalent {D D' : PD} (h : D.FlypeEquivalent D')
    (o : D.Orientation) : ∃ o' : D'.Orientation, D'.writhe o' = D.writhe o :=
  ((flypeEquivalent_iff_flypeRelated D D').1 h).exists_writhe_eq o

/-! ### Diagrams that are not flype-related -/

/-- Mirror images need not be flype-related: the diagrams of the left-handed and of the
right-handed trefoil, whose orientations have the writhes `-3` and `3`, are not. -/
theorem not_flypeEquivalent_trefoilLeft_trefoilRight :
    ¬ trefoilLeft.FlypeEquivalent trefoilRight := fun h =>
  not_flypeRelated_trefoilLeft_trefoilRight ((flypeEquivalent_iff_flypeRelated _ _).1 h)

set_option maxRecDepth 1000000 in
/-- The diagram `curl` of the unknot with one crossing is not flype-related to its mirror image,
the same picture with the crossing changed: every orientation of the first has writhe `1` and
every orientation of the second has writhe `-1`. -/
theorem not_flypeEquivalent_curl_mirror : ¬ curl.FlypeEquivalent curl.mirror := fun h => by
  obtain ⟨o', ho'⟩ := exists_writhe_eq_of_flypeEquivalent h
    ⟨fun d => decide (d.2 = 0 ∨ d.2 = 3), by decide, by decide, fun i => i.elim0⟩
  have h₁ := LinkPoly.KauffmanBracketSanity.writhe_of_table curl.mirror (· = -1) (by decide) o'
  have h₂ := LinkPoly.KauffmanBracketSanity.writhe_of_table curl (· = 1) (by decide)
    ⟨fun d => decide (d.2 = 0 ∨ d.2 = 3), by decide, by decide, fun i => i.elim0⟩
  rw [h₁, h₂] at ho'
  exact absurd ho' (by decide)

/-- The crossings of the tangle that a flype turns over are changed: the diagram `sixThreeFlyped`
with its crossings `0` and `1` changed back, which is not alternating, is not flype-related to
the alternating diagram `sixThree`. -/
theorem not_flypeEquivalent_sixThree_crossingChange :
    ¬ sixThree.FlypeEquivalent ((sixThreeFlyped.crossingChange 0).crossingChange (1 : Fin 6)) :=
  fun h => not_flypeRelated_sixThree_crossingChange ((flypeEquivalent_iff_flypeRelated _ _).1 h)

/-- The standard diagram of the Hopf link, which is connected, is not flype-related to the
diagram `twoCurls` in two pieces, though both are alternating and have two crossings and two
components. -/
theorem not_flypeEquivalent_hopf_twoCurls : ¬ hopf.FlypeEquivalent twoCurls := fun h =>
  not_flypeRelated_hopf_twoCurls ((flypeEquivalent_iff_flypeRelated _ _).1 h)

/-- Diagrams with different numbers of crossings are not flype-related: the standard diagrams of
the trefoil and of the figure-eight knot. -/
theorem not_flypeEquivalent_trefoil_figureEight : ¬ trefoilLeft.FlypeEquivalent figureEight :=
  fun h => absurd (numCrossings_eq_of_flypeEquivalent h) (by decide)

end Diagram.PD.FlypeEquivalenceSanity
