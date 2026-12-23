/-
Tests for movies of tangle diagrams inside larger diagrams.
-/
import Canon.BarNatan.ArcDiagram.Sanity
import Canon.BarNatan.OrientedTangleDiagram.Sanity
import Canon.BarNatan.TangleIsotopy
import Canon.BarNatan.TangleMovie.Sanity
import Canon.BarNatan.TangleMovieEntry.Sanity
import Canon.Lemmas.BarNatan.Assembly.Crossings
import Canon.Lemmas.BarNatan.Assembly.EmptyFrames
import Canon.Lemmas.BarNatan.Assembly.MisplacedMovie
import Canon.Lemmas.BarNatan.Assembly.Nested
import Canon.Lemmas.BarNatan.Assembly.PlacedDegree
import Canon.Lemmas.BarNatan.Assembly.TrivialSurroundings
import Canon.Lemmas.BarNatan.Assembly.TurnedSaddle
import Canon.Lemmas.BarNatan.Ends.RelabelBack
import Canon.Lemmas.BarNatan.Ends.Surroundings
import Canon.Lemmas.BarNatan.RingThroughRing.Through
import Canon.Lemmas.BarNatan.RingsApart.OverAndBack

/-!
# Tests for movies of tangle diagrams inside larger diagrams

* Surroundings: what they make of the diagram in their free hole, which crossings it has, and
  examples, a strand whose ends are joined, and a circle around the hole or beside it; strands must
  be able to come in and to go out.  Surroundings can lie inside surroundings, and every diagram is
  made up of its crossings.
* Chain maps that surroundings induce: identities, chain maps one after the other, and a sphere,
  which becomes zero.
* Movies placed into larger diagrams: they exist, they can follow one another, they have the same
  degree, and the interaction must take place at the same place, in the same small disk.
* Isotopic cobordisms: a record that gets other names and the old ones again presents the same
  cobordism as the movie without steps, and so does a ring that is moved over another one and back;
  two circles that change places, a ring that passes through another one, and a sphere do not.
-/

namespace BarNatan.TangleIsotopySanity

open CategoryTheory
open ClarkMorrisonWalker.BesideExample (circleFrame)
open HalfTurn (code ends noOthers saddle source target)
open MovieSanity (Numbering alone aroundPair circle island islandEmpty loop loopStrand noPieces
  numberingOfList solo soloRegion sphere)
open OrientedTangleDiagram (kink strand)

variable {s s' : List Bool} (E : TangleContext s s') (X : OrientedTangleDiagram s)

/-! ### Surroundings -/

/-- **The composite diagram is the one that the planar arc diagram makes** of the tangle diagrams in
its holes, up to the names in its record. -/
theorem iso_fill {U : OrientedTangleDiagram s'}
    (h : E.arcs.IsActOriented (withActive X E.piece) U) : U.Iso (E.fill X) :=
  h.iso_composite (E.isRegionGluing X) (E.seam X)

/-- Records of one tangle diagram give records of one composite diagram. -/
theorem fill_iso_fill {X X' : OrientedTangleDiagram s} (h : X.Iso X') :
    (E.fill X).Iso (E.fill X') :=
  (OrientedPlanarArcCode.isActOriented_composite _ _).iso_congr
    (OrientedPlanarArcCode.isActOriented_composite _ _)
    (Fin.cases h fun j => OrientedTangleDiagram.Iso.refl (E.piece j))

/-- The crossings of the composite diagram are those of the tangle diagram and of its surroundings,
with their signs. -/
theorem numCrossings_fill :
    (E.fill X).numCrossings = X.numCrossings + ∑ j, (E.piece j).numCrossings ∧
    (E.fill X).numNegative = X.numNegative + ∑ j, (E.piece j).numNegative :=
  ⟨Fin.sum_univ_succ _, (TangleMovieSanity.numNegative_composite _ _ _ _ _).trans
    (Fin.sum_univ_succ _)⟩

/-- Every tangle diagram is a part of a link diagram. -/
theorem nonempty_context (X : OrientedTangleDiagram s) : Nonempty (TangleContext s []) :=
  ⟨mirroredContext X⟩

/-- The strands that come in through the ends of the surroundings go on into the free hole or out
again. -/
theorem card_in_context (E : TangleContext s s') :
    (Finset.univ.filter fun q : Fin s'.length => s'.get q = true).card +
        (Finset.univ.filter fun q : Fin s.length => s.get q = false).card =
      (Finset.univ.filter fun q : Fin s'.length => s'.get q = false).card +
        (Finset.univ.filter fun q : Fin s.length => s.get q = true).card := by
  have h := ArcDiagramSanity.card_isStart _ _ _ E.arcs.oriented
  have hb : ∀ j : Fin E.holes, (Finset.univ.filter fun q : Fin (E.string j).length =>
      (E.string j).get q = false).card = (Finset.univ.filter fun q : Fin (E.string j).length =>
      (E.string j).get q = true).card :=
    fun j => (OrientedTangleDiagramSanity.card_in_eq_card_out (E.piece j)).symm
  simp only [Finset.card_filter] at h hb ⊢
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_sigma,
    Fin.sum_univ_succ, Fin.sum_univ_succ] at h
  simp only [ArcDiagram.isStart, Sum.elim_inl, Sum.elim_inr, Bool.not_eq_true',
    Bool.not_eq_false'] at h
  have key : ∀ a b c a' b' c' : ℕ, a + (b + c) = a' + (b' + c') → c = c' → a + b = a' + b' := by
    omega
  exact key _ _ _ _ _ _ h (Finset.sum_congr rfl fun j _ => hb j)

/-- No tangle diagram with one end, or with two ends at which a strand comes in, is a part of a link
diagram. -/
theorem isEmpty_context :
    IsEmpty (TangleContext [true] []) ∧ IsEmpty (TangleContext [true, true] []) :=
  ⟨⟨fun E => absurd (card_in_context E) (by decide)⟩,
    ⟨fun E => absurd (card_in_context E) (by decide)⟩⟩

/-- The strings of two holes with two marked points each. -/
abbrev twoStrands (a : Bool) : Fin (1 + 1) → List Bool :=
  withActiveString [a, !a] fun _ : Fin 1 => [a, !a]

/-- Two holes with two marked points each, which two arcs join to a chain. -/
def chainPair (a : Bool) :
    ArcEnd (Fin (1 + 1)) (fun j => (twoStrands a j).length) ([] : List Bool).length →
      ArcEnd (Fin (1 + 1)) (fun j => (twoStrands a j).length) ([] : List Bool).length
  | Sum.inl q => q.elim0
  | Sum.inr ⟨⟨0, _⟩, p⟩ => Sum.inr ⟨1, (![1, 0] p : Fin 2)⟩
  | Sum.inr ⟨⟨1, _⟩, p⟩ => Sum.inr ⟨0, (![1, 0] p : Fin 2)⟩
  | Sum.inr ⟨⟨n + 2, h⟩, _⟩ => absurd h (by omega)

/-- The regions at the marked points of two holes in a chain: the region `1` lies between the two
arcs and the region `0` around the chain. -/
def chainRegion (a : Bool) :
    ArcEnd (Fin (1 + 1)) (fun j => (twoStrands a j).length) ([] : List Bool).length → Fin 2
  | Sum.inl q => q.elim0
  | Sum.inr ⟨⟨0, _⟩, p⟩ => ![0, 1] p
  | Sum.inr ⟨⟨1, _⟩, p⟩ => ![0, 1] p
  | Sum.inr ⟨⟨n + 2, h⟩, _⟩ => absurd h (by omega)

/-- The planar arc diagram of two holes in a chain. -/
def chain (a : Bool) : OrientedPlanarArcCode (Fin (1 + 1)) (twoStrands a) [] :=
  .mk (.mk { pair := chainPair a
             pair_pair := by cases a <;> decide
             pair_ne := by cases a <;> decide
             loops := 0 } 2 (chainRegion a) (fun _ => 0) Fin.elim0)
    Fin.elim0 fun l => l.elim0

/-- The planar arc diagram with one free hole and one closed arc, which runs counterclockwise and
around the hole iff `inside`. -/
def ringed (inside : Bool) : OrientedPlanarArcCode (Fin (0 + 1)) (alone []) [] :=
  .mk (.mk { pair := aroundPair (s₀ := []) id, loops := 1 } 2 (fun _ => 0)
    (fun o => o.elim 0 fun _ => if inside then 1 else 0) (fun _ => s(0, 1))
    (by unfold BarNatan.ArcDiagram.IsRegions; revert inside; decide +kernel))
    (fun _ => (1 : Fin 2)) (fun _ => (Sym2.mem_mk_right 0 1 : (1 : Fin 2) ∈ s(0, 1)))
    (by cases inside <;> decide)

set_option synthInstance.maxSize 1024

/-- **A strand whose ends are joined is a circle**, and a strand whose ends are joined by a strand
with a curl is a single curve that crosses itself once. -/
theorem exists_fill_strand (a b : Bool) :
    (∃ E : TangleContext [a, !a] [], E.holes = 0 ∧ (E.fill (strand a)).Iso (circle !a)) ∧
    ∃ E : TangleContext [a, !a] [],
      (E.fill (strand a)).numCrossings = 1 ∧ (E.fill (strand a)).arcs.loops = 0 := by
  refine ⟨⟨⟨0, fun i => i.elim0, loop a, noPieces⟩, rfl, ?_⟩,
    ⟨1, fun _ => [a, !a], chain a, fun _ => kink b a⟩, ?_, ?_⟩
  · refine (OrientedPlanarArcCode.composite_iso _ _ (loopStrand a).isRegionGluing
      (loopStrand a).seam).trans ?_
    have hl : (loopStrand a).frame.arcs.loops = 1 := by cases a <;> decide +kernel
    refine ⟨finCongr rfl, fun _ => 0, finCongr hl, show Equiv.Perm (Fin 2) from Equiv.swap 0 1, ?_,
      fun c => c.elim0, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · revert hl
      cases a <;> decide +kernel
  · cases a <;> cases b <;> decide +kernel
  · change 0 + _ + Fintype.card _ = 0
    cases a <;> cases b <;> decide +kernel

/-- **A circle around the free hole, and a circle beside it.**  With a circle in the hole they are
two circles, one inside the other or side by side. -/
theorem exists_fill_circle (nested : Bool) : ∃ E : TangleContext [] [], E.holes = 0 ∧
    (E.fill (circle true)).Iso (OrientedTangleDiagramSanity.circles nested) := by
  let N : Numbering (ringed nested) (solo (circle true)) :=
    .mk 3 (soloRegion (ringed nested) (circle true) (![0, 1] : Fin 2 → Fin 3)
        ![if nested then 1 else 0, 2])
      (numberingOfList [] List.nodup_nil (by cases nested <;> decide +kernel))
      (by unfold OrientedPlanarArcCode.IsRegionGluing; cases nested <;> decide +kernel)
  refine ⟨⟨0, fun i => i.elim0, ringed nested, noPieces⟩, rfl, ?_⟩
  refine (OrientedPlanarArcCode.composite_iso _ _ N.isRegionGluing N.seam).trans ?_
  have hl : N.frame.arcs.loops = 2 := by cases nested <;> decide +kernel
  refine ⟨finCongr rfl, fun _ => 0, finCongr hl, Equiv.refl (Fin 3), ?_,
    fun c => c.elim0, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · revert hl
    cases nested <;> decide +kernel

/-- **Surroundings that add nothing.**  Every tangle diagram comes back from them, with another
record. -/
theorem exists_iso_fill (s : List Bool) :
    ∃ E : TangleContext s s, E.holes = 0 ∧ ∀ X : OrientedTangleDiagram s, X.Iso (E.fill X) := by
  obtain ⟨E, h, hE⟩ := TangleContext.exists_trivial s
  exact ⟨E, h, fun X => (MovieSanity.exists_isRelabelling_iff_iso _ _).1 (hE X)⟩

/-- **Surroundings inside surroundings.**  A composite diagram that is placed into other
surroundings is a composite diagram with all the tangle diagrams around it. -/
theorem exists_fill_fill {s'' : List Bool} (E' : TangleContext s' s'') :
    ∃ F : TangleContext s s'', F.holes = E.holes + E'.holes ∧
      ∀ X : OrientedTangleDiagram s, (F.fill X).Iso (E'.fill (E.fill X)) := by
  obtain ⟨F, hF, h⟩ := TangleContext.exists_nested E' E
  exact ⟨F, hF, fun X => (MovieSanity.exists_isRelabelling_iff_iso _ _).1 (h X)⟩

/-- **A tangle diagram is made up of its crossings.**  Outside small disks around its crossings it
is a planar arc diagram, and with one of these disks left free it is the surroundings of that
crossing. -/
theorem exists_fill_crossing (T : OrientedTangleDiagram s) (c : Fin T.numCrossings) :
    ∃ E : TangleContext (dartString fun p => T.start (Sum.inr ⟨c, p⟩)) s,
      E.holes + 1 = T.numCrossings ∧
      (∀ j, ∃ c' ≠ c, (⟨_, E.piece j⟩ : Σ t, OrientedTangleDiagram t) = ⟨_, T.crossingAt c'⟩) ∧
      (E.fill (T.crossingAt c)).Iso T := by
  obtain ⟨E, hE, hp, h⟩ := TangleContext.exists_of_assembly T.crossingAssembly c
  exact ⟨E, hE, hp, (MovieSanity.exists_isRelabelling_iff_iso _ _).1 h⟩

/-! ### The chain maps -/

/-- If nothing happens in the free hole, then nothing happens outside: **`D(I, I, …, I) = I`**. -/
theorem fillEntry_id :
    E.fillEntry (fun b b' => cubeDelta (fun u => Cob3l.of (X.smoothing u)) b b') =
      fun a a' => cubeDelta (fun u => Cob3l.of ((E.fill X).smoothing u)) a a' :=
  funext₂ (E.arcs.tangleActEntry_cubeDelta E.piece (E.region X) (E.seam X) (E.isRegionGluing X))

/-- **One after the other**: `D(Ψ, I, …, I)`, followed by `D(Ψ', I, …, I)`, is `D(ΨΨ', I, …, I)`. -/
theorem fillEntry_comp {X Y Z : OrientedTangleDiagram s}
    (f : ∀ (b : X.State) (b' : Y.State), Cob3l.of (X.smoothing b) ⟶ Cob3l.of (Y.smoothing b'))
    (g : ∀ (b' : Y.State) (b'' : Z.State), Cob3l.of (Y.smoothing b') ⟶ Cob3l.of (Z.smoothing b''))
    (a : (E.fill X).State) (c : (E.fill Z).State) :
    ∑ b, E.fillEntry f a b ≫ E.fillEntry g b c =
      E.fillEntry (fun b b'' => ∑ b', f b b' ≫ g b' b'') a c :=
  E.arcs.sum_tangleActEntry_comp_tangleActEntry f g E.piece (E.region X) (E.seam X)
    (E.isRegionGluing X) (E.region Y) (E.seam Y) (E.isRegionGluing Y) (E.region Z) (E.seam Z)
    (E.isRegionGluing Z) a c

/-- **A sphere in the free hole** has the chain map `0`, and so it has outside; the movie without
steps has not. -/
theorem fillEntry_sphere (E : TangleContext [] []) (b : Bool) :
    (E.fillEntry (sphere b).toTangle.entry = fun _ _ => 0) ∧
      E.fillEntry (TangleMovie.nil islandEmpty.frame).entry ≠ fun _ _ => 0 := by
  refine ⟨?_, fun h => ?_⟩
  · have h0 : (sphere b).toTangle.entry = fun _ _ => 0 := by
      refine (TangleMovieEntrySanity.entry_twice island noPieces _ _ _ _ _ _ (.birth b)
        (.death b)).trans (Eq.trans
          (congrArg (fun f => island.tangleActEntry f noPieces _ _ _ _ _ _) ?_)
          (funext₂ fun a c => island.tangleActEntry_zero noPieces _ _ _ _ _ _ a c))
      refine funext₂ fun a a'' => Finset.sum_eq_zero fun a' _ => ?_
      obtain rfl : a = fun c => c.elim0 := funext fun c => c.elim0
      obtain rfl : a' = fun c => c.elim0 := funext fun c => c.elim0
      obtain rfl : a'' = fun c => c.elim0 := funext fun c => c.elim0
      refine (Cob3l.homMk_comp _ _).trans ?_
      exact Cob3l.homMk_eq_zero_of_sphere _ (by cases b <;> decide +kernel)
    rw [h0]
    exact funext₂ fun a a' => E.arcs.tangleActEntry_zero E.piece (E.region _) (E.seam _)
      (E.isRegionGluing _) (E.region _) (E.seam _) (E.isRegionGluing _) a a'
  · have a : (E.fill islandEmpty.frame).State := fun _ => false
    have h1 := (congrFun₂ (fillEntry_id E islandEmpty.frame) a a).symm.trans (congrFun₂ h a a)
    have h2 := (cubeDelta_self
      (fun u => Cob3l.of ((E.fill islandEmpty.frame).smoothing u)) a).symm.trans h1
    exact one_ne_zero ((Cob3l.zsmul_id_eq_zero_iff _ 1).1 ((one_smul ℤ _).trans h2))

/-! ### Movies placed into larger diagrams -/

/-- **Every movie can be placed into all surroundings**, so that its chain map is the one that the
planar arc diagram induces. -/
theorem exists_isPlaced {X Y : OrientedTangleDiagram s} (m : TangleMovie X Y) :
    ∃ M, E.IsPlaced m M ∧ M.entry = E.fillEntry m.entry :=
  E.exists_isPlaced m

/-- Only the movie without steps is the movie without steps, placed into the free hole. -/
theorem isPlaced_nil_iff (M : TangleMovie (E.fill X) (E.fill X)) :
    E.IsPlaced (TangleMovie.nil X) M ↔ M = TangleMovie.nil (E.fill X) := by
  refine ⟨fun h => ?_, ?_⟩
  · cases h
    rfl
  · rintro rfl
    exact .nil X

/-- **Movies are placed one after the other**: if `m'` begins where `m` ends, and both are placed
into the free hole, then so is `m` followed by `m'`. -/
theorem isPlaced_comp {X Y Z : OrientedTangleDiagram s} {m : TangleMovie X Y}
    {m' : TangleMovie Y Z} {M : TangleMovie (E.fill X) (E.fill Y)}
    {M' : TangleMovie (E.fill Y) (E.fill Z)} (h : E.IsPlaced m M) (h' : E.IsPlaced m' M') :
    E.IsPlaced (@Quiver.Path.comp _ (tangleMovieQuiver s) _ _ _ m m')
      (@Quiver.Path.comp _ (tangleMovieQuiver s') _ _ _ M M') := by
  induction h' with
  | nil => exact h
  | snoc _ t ρ τ ρ' hρ hτ hρ' hK ih => exact .snoc ih t ρ τ ρ' hρ hτ hρ' hK

/-- The **degrees** are additive: what surrounds a movie has the degree `0`. -/
theorem degree_eq {X Y : OrientedTangleDiagram s} {m : TangleMovie X Y}
    {M : TangleMovie (E.fill X) (E.fill Y)} (h : E.IsPlaced m M) : M.degree = m.degree :=
  h.degree_eq

/-- **The same interaction at another place.**  Two circles lie in the free hole, and one of them
dies.  If they change places before the same step, then the other one dies, and this is not the
given movie, placed into the free hole. -/
theorem exists_not_isPlaced (E : TangleContext [] s') :
    ∃ (A B : OrientedTangleDiagram s') (ρ : TangleStep (E.fill TwoCircles.frame) A)
      (τ : TangleStep A B) (ρ' : TangleStep B (E.fill circleFrame)), ρ.interaction = none ∧
      E.IsInside TwoCircles.death τ ∧ ρ'.interaction = none ∧
      ¬ E.IsPlaced ((TangleMovie.nil TwoCircles.frame).snoc TwoCircles.death)
        ((((TangleMovie.nil (E.fill TwoCircles.frame)).snoc ρ).snoc τ).snoc ρ') :=
  TwoCircles.exists_not_isPlaced E

/-- **The same interaction in a turned disk.**  Before and after a saddle the small disk looks the
same when it is turned by half a turn, but with other tangle diagrams in it it does not.  So a
saddle in a disk that is turned once is not this saddle, placed into surroundings that turn it once
more. -/
theorem exists_not_isPlaced_turned (a : Bool) :
    let E : TangleContext (ends a) (ends a) := ⟨0, Fin.elim0, code a, noOthers⟩
    ∃ (ρ : TangleStep (E.fill (source a)) (source a))
      (ρ' : TangleStep (target a) (E.fill (target a))), ρ.interaction = none ∧
      ρ'.interaction = none ∧ ¬ E.IsPlaced ((TangleMovie.nil (source a)).snoc (saddle a))
        ((((TangleMovie.nil (E.fill (source a))).snoc ρ).snoc (saddle a)).snoc ρ') :=
  HalfTurn.exists_not_isPlaced a

/-! ### Isotopic cobordisms -/

section Isotopic

open TangleMovie (nil)

/-- **Every record of a link diagram is that of a plane diagram**, with its regions, so that every
diagram can be a frame of a movie that presents a cobordism. -/
theorem exists_isPlaneRecord (X : OrientedTangleDiagram []) :
    ∃ F : Knot.Frame X.toCode, X.IsPlaneRecord F :=
  AdditionalLemmas.exists_isPlaneRecord X

/-- Every movie without steps presents a link cobordism, the product of a link with the interval. -/
theorem areIsotopic_nil (X : OrientedTangleDiagram []) : (nil X).AreIsotopic (nil X) :=
  TangleMovie.Renames.nil.areIsotopic_nil (fun _ => rfl) fun _ => rfl

/-- Isotopies can be run backwards. -/
theorem areIsotopic_symm {X Y : OrientedTangleDiagram s} {m m' : TangleMovie X Y}
    (h : m.AreIsotopic m') : m'.AreIsotopic m := by
  obtain ⟨h, h', hS, hX, hY, hJ, hJ'⟩ := h
  exact ⟨h', h, hS.symm, hX, hY, hJ', hJ⟩

/-- **A record that gets other names and then the old ones again** presents the same cobordism as
the movie without steps. -/
theorem areIsotopic_relabel_symm {X Y : OrientedTangleDiagram []}
    {e : Fin X.numCrossings ≃ Fin Y.numCrossings} {r : Fin X.numCrossings → Fin 4}
    {π : Fin X.arcs.loops ≃ Fin Y.arcs.loops} (h : X.IsRelabelling Y e r π) :
    (((nil X).snoc (.relabel e r π h)).snoc (.relabel _ _ _ h.symm)).AreIsotopic (nil X) :=
  TangleMovie.areIsotopic_relabel_symm h

/-- **A Reidemeister move and its undoing.**  A ring is moved over the ring beside it and back.  In
between the rings cross, but this presents the same cobordism as the movie without steps. -/
theorem areIsotopic_overAndBack : AdditionalLemmas.Rings.overAndBack.toTangle.AreIsotopic (nil _) :=
  .mk (M' := .nil _) AdditionalLemmas.Rings.represents_overAndBack
    ((Knot.Movie.represents_nil _ _ [] _).2 ⟨rfl, rfl, FurtherTheory.isotopicB_self _⟩)
    (AdditionalLemmas.Rings.isotopicB_there_back Knot.contDiff_bigonFamily fun _ _ _ => Iff.rfl)
    AdditionalLemmas.Rings.isPlaneRecord_beside AdditionalLemmas.Rings.isPlaneRecord_beside
    AdditionalLemmas.Rings.hasPlaneFrames_overAndBack (Movie.hasPlaneFrames_nil.2 rfl)

/-- **Movies in which circles change places.**  If nothing happens in two movies but that the record
gets other names, and they present the same cobordism, then every circle has the same number at the
end of both. -/
theorem eq_of_areIsotopic_relabel {X Y : OrientedTangleDiagram []}
    {e e' : Fin X.numCrossings ≃ Fin Y.numCrossings} {r r' : Fin X.numCrossings → Fin 4}
    {π π' : Fin X.arcs.loops ≃ Fin Y.arcs.loops} {h : X.IsRelabelling Y e r π}
    {h' : X.IsRelabelling Y e' r' π'}
    (hi : ((nil X).snoc (.relabel e r π h)).AreIsotopic ((nil X).snoc (.relabel e' r' π' h'))) :
    π = π' :=
  TangleMovie.Renames.unique (TangleMovie.Renames.nil.snoc h) (TangleMovie.Renames.nil.snoc h') hi

/-- **Two circles that change places** do not present the same cobordism as the movie without
steps. -/
theorem not_areIsotopic_swap : ¬ ((nil TwoCircles.frame).snoc
    (.relabel _ _ _ TwoCircles.isRelabelling)).AreIsotopic (nil TwoCircles.frame) :=
  TangleMovie.not_areIsotopic_nil TwoCircles.isRelabelling (by decide +kernel)

/-- Inside every link diagram, a record of a tangle diagram that gets other names and then the old
ones again presents the same cobordism as the movie without steps. -/
theorem areIsotopic_of_isPlaced (E : TangleContext s []) {X Y : OrientedTangleDiagram s}
    {e : Fin X.numCrossings ≃ Fin Y.numCrossings} {r : Fin X.numCrossings → Fin 4}
    {π : Fin X.arcs.loops ≃ Fin Y.arcs.loops} (h : X.IsRelabelling Y e r π)
    {M M' : TangleMovie (E.fill X) (E.fill X)}
    (hM : E.IsPlaced (((nil X).snoc (.relabel e r π h)).snoc (.relabel _ _ _ h.symm)) M)
    (hM' : E.IsPlaced (nil X) M') : M.AreIsotopic M' :=
  E.areIsotopic_relabel_symm h hM hM'

/-- Inside no link diagram, circles of a tangle diagram that change places present the same
cobordism as the movie without steps. -/
theorem not_areIsotopic_of_isPlaced (E : TangleContext s []) {X : OrientedTangleDiagram s}
    {e : Fin X.numCrossings ≃ Fin X.numCrossings} {r : Fin X.numCrossings → Fin 4}
    {π : Fin X.arcs.loops ≃ Fin X.arcs.loops} (h : X.IsRelabelling X e r π)
    (hπ : π ≠ Equiv.refl _) {M M' : TangleMovie (E.fill X) (E.fill X)}
    (hM : E.IsPlaced ((nil X).snoc (.relabel e r π h)) M) (hM' : E.IsPlaced (nil X) M') :
    ¬ M.AreIsotopic M' :=
  E.not_areIsotopic_nil h hπ hM hM'

/-- **A ring that passes through another one** does not present the same cobordism as the movie
without steps.  A small ring lies inside a large one, leaves it over it and comes back under it.
The codes of the diagrams do not know which ring lies inside which, but their regions do. -/
theorem not_areIsotopic_through : ¬ AdditionalLemmas.Rings.through.toTangle.AreIsotopic (nil _) :=
  AdditionalLemmas.Rings.not_areIsotopic

/-- **A sphere** is not the same cobordism as the movie without steps of the empty diagram. -/
theorem not_areIsotopic_sphere (b : Bool) :
    ¬ (sphere b).toTangle.AreIsotopic (nil islandEmpty.frame) := fun h =>
  absurd (TangleMovie.isEmpty_of_areIsotopic_nil (by decide +kernel) (by decide +kernel) h).2
    (by cases b <;> decide +kernel)

/-- Movies of tangle diagrams with ends are never related. -/
theorem not_areIsotopic_of_ne_nil (hs : s ≠ []) {X Y : OrientedTangleDiagram s}
    (m m' : TangleMovie X Y) : ¬ m.AreIsotopic m' := by
  rintro ⟨⟩
  exact hs rfl

end Isotopic

end BarNatan.TangleIsotopySanity
