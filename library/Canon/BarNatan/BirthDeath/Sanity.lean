/-
Tests of the chain maps of the birth and of the death of a circle.
-/
import Canon.BarNatan.BirthDeath
import Canon.BarNatan.MovieMap.Sanity

/-!
# Tests of `Kh` on the birth and on the death of a circle

Among the steps of a movie only the birth and the death of a circle count: a saddle, the
Reidemeister moves and a relabelling do not.  A birth or a death leaves the crossings and their
signs alone, and its chain map is the chain map of the step: in every degree, the matrix of the
entries of the step.

For every link diagram, given as a composite with an empty small disk, the entry between two
states is composed from a disk in the small disk and from identities or zeros in the other
pieces, with no sign, and the entries between states that differ at a crossing vanish.  A
circle born beside the two closed curves that cross twice is an instance.

In the empty diagram the chain map of a birth has the disk from the empty smoothing to the
circle as its only entry, and the chain map of a death the disk back.  A birth followed by the
death of the same circle is a sphere and induces zero; a birth, a splitting, a merging and a
death make a torus and induce twice the identity, so that neither chain map is zero, nor even
null-homotopic.
-/

namespace BarNatan.BirthDeathSanity

open CategoryTheory
open PlanarCompositionSanity (whole)
open MovieSanity MovieEntrySanity MovieMapSanity

/-! ### Which steps are births and deaths -/

/-- Whether a local interaction is the birth or the death of a circle, read off from its kind.
Only the proofs of the tests use it. -/
def localKind : ∀ {s : List Bool} {L L' : OrientedTangleDiagram s}, LocalStep L L' → Bool
  | _, _, _, .birth _ => true
  | _, _, _, .death _ => true
  | _, _, _, _ => false

/-- Whether a step is an interaction of the kind of a birth or of a death, read off from its
kind.  Only the proofs of the tests use it. -/
def stepKind : ∀ {X Y : OrientedTangleDiagram []}, MovieStep X Y → Bool
  | _, _, .act _ σ _ _ _ _ _ _ _ => localKind σ
  | _, _, .relabel _ _ _ _ => false

/-- A birth or a death has the kind of one. -/
theorem stepKind_of_isBirthOrDeath {X Y : OrientedTangleDiagram []} {σ : MovieStep X Y}
    (h : khBirthDeath.IsBirthOrDeath σ) : stepKind σ = true := by
  obtain ⟨d, ss, D, b, T, m, J, ν, hJ, m', J', ν', hJ', h | h⟩ := h
  · exact congrArg (fun p : Σ X Y : OrientedTangleDiagram [], MovieStep X Y => stepKind p.2.2) h
  · exact congrArg (fun p : Σ X Y : OrientedTangleDiagram [], MovieStep X Y => stepKind p.2.2) h

/-- **The birth and the death of a circle inside any link diagram count.**  For a planar arc
diagram `D` whose hole `0` is empty and whose other holes contain the pieces `T j` of a
diagram, and for any numberings of the two composites, the step in which a circle running in
the direction `b` appears in the hole `0` is a birth or a death, and so is the step in which
it disappears. -/
theorem isBirthOrDeath_birth_death {d : ℕ} {ss : Fin d → List Bool}
    (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [] ss) [])
    (T : ∀ j, OrientedTangleDiagram (ss j)) (b : Bool) {m : ℕ} (J) (ν) (hJ) {m' : ℕ} (J')
    (ν') (hJ') :
    khBirthDeath.IsBirthOrDeath
        (MovieStep.act (m := m) (m' := m') D (.birth b) T J ν hJ J' ν' hJ') ∧
      khBirthDeath.IsBirthOrDeath (MovieStep.act D (.death b) T J' ν' hJ' J ν hJ) :=
  ⟨⟨d, ss, D, b, T, m, J, ν, hJ, m', J', ν', hJ', Or.inl rfl⟩,
    ⟨d, ss, D, b, T, m, J, ν, hJ, m', J', ν', hJ', Or.inr rfl⟩⟩

/-- The birth of a circle in the empty hole of `D`, between two numbered composites, is a birth
or a death. -/
theorem isBirthOrDeath_actStep_birth {d : ℕ} {ss : Fin d → List Bool}
    (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [] ss) [])
    (T : ∀ j, OrientedTangleDiagram (ss j)) (b : Bool)
    (N : Numbering D (withActive empty T)) (N' : Numbering D (withActive (circle b) T)) :
    khBirthDeath.IsBirthOrDeath (actStep D (.birth b) T N N') :=
  (isBirthOrDeath_birth_death D T b _ _ _ _ _ _).1

/-- The death of a circle in the hole `0` of `D`, between two numbered composites, is a birth or
a death. -/
theorem isBirthOrDeath_actStep_death {d : ℕ} {ss : Fin d → List Bool}
    (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [] ss) [])
    (T : ∀ j, OrientedTangleDiagram (ss j)) (b : Bool)
    (N : Numbering D (withActive empty T)) (N' : Numbering D (withActive (circle b) T)) :
    khBirthDeath.IsBirthOrDeath (actStep D (.death b) T N' N) :=
  (isBirthOrDeath_birth_death D T b _ _ _ _ _ _).2

/-- **A saddle does not count**, inside any link diagram and for any numberings. -/
theorem not_isBirthOrDeath_saddle {d : ℕ} {ss : Fin d → List Bool} (a : Bool)
    (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString _ ss) [])
    (T : ∀ j, OrientedTangleDiagram (ss j)) {m : ℕ} (J) (ν) (hJ) {m' : ℕ} (J') (ν') (hJ') :
    ¬ khBirthDeath.IsBirthOrDeath
        (MovieStep.act (m := m) (m' := m') D (.saddle a) T J ν hJ J' ν' hJ') :=
  fun h => Bool.false_ne_true (stepKind_of_isBirthOrDeath h)

/-- **The first Reidemeister move does not count**, in either direction. -/
theorem not_isBirthOrDeath_r1 {d : ℕ} {ss : Fin d → List Bool} (b a : Bool)
    (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString _ ss) [])
    (T : ∀ j, OrientedTangleDiagram (ss j)) {m : ℕ} (J) (ν) (hJ) {m' : ℕ} (J') (ν') (hJ') :
    ¬ khBirthDeath.IsBirthOrDeath
        (MovieStep.act (m := m) (m' := m') D (.r1 b a) T J ν hJ J' ν' hJ') ∧
      ¬ khBirthDeath.IsBirthOrDeath (MovieStep.act D (.r1Inv b a) T J' ν' hJ' J ν hJ) :=
  ⟨fun h => Bool.false_ne_true (stepKind_of_isBirthOrDeath h),
    fun h => Bool.false_ne_true (stepKind_of_isBirthOrDeath h)⟩

/-- **The second Reidemeister move does not count**, in either direction. -/
theorem not_isBirthOrDeath_r2 {d : ℕ} {ss : Fin d → List Bool} (a c : Bool)
    (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString _ ss) [])
    (T : ∀ j, OrientedTangleDiagram (ss j)) {m : ℕ} (J) (ν) (hJ) {m' : ℕ} (J') (ν') (hJ') :
    ¬ khBirthDeath.IsBirthOrDeath
        (MovieStep.act (m := m) (m' := m') D (.r2 a c) T J ν hJ J' ν' hJ') ∧
      ¬ khBirthDeath.IsBirthOrDeath (MovieStep.act D (.r2Inv a c) T J' ν' hJ' J ν hJ) :=
  ⟨fun h => Bool.false_ne_true (stepKind_of_isBirthOrDeath h),
    fun h => Bool.false_ne_true (stepKind_of_isBirthOrDeath h)⟩

/-- **The third Reidemeister move does not count**, in either direction. -/
theorem not_isBirthOrDeath_r3 {d : ℕ} {ss : Fin d → List Bool} (p : Equiv.Perm (Fin 3))
    (a b c : Bool) (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString _ ss) [])
    (T : ∀ j, OrientedTangleDiagram (ss j)) {m : ℕ} (J) (ν) (hJ) {m' : ℕ} (J') (ν') (hJ') :
    ¬ khBirthDeath.IsBirthOrDeath
        (MovieStep.act (m := m) (m' := m') D (.r3 p a b c) T J ν hJ J' ν' hJ') ∧
      ¬ khBirthDeath.IsBirthOrDeath (MovieStep.act D (.r3Inv p a b c) T J' ν' hJ' J ν hJ) :=
  ⟨fun h => Bool.false_ne_true (stepKind_of_isBirthOrDeath h),
    fun h => Bool.false_ne_true (stepKind_of_isBirthOrDeath h)⟩

/-- A relabelling of the record of a diagram is neither a birth nor a death. -/
theorem not_isBirthOrDeath_relabel {X Y : OrientedTangleDiagram []}
    (e : Fin X.numCrossings ≃ Fin Y.numCrossings) (r : Fin X.numCrossings → Fin 4)
    (π : Fin X.arcs.loops ≃ Fin Y.arcs.loops) (h : X.IsRelabelling Y e r π) :
    ¬ khBirthDeath.IsBirthOrDeath (MovieStep.relabel e r π h) :=
  fun h' => Bool.false_ne_true (stepKind_of_isBirthOrDeath h')

/-- The circle that is born in the empty diagram is a birth or a death. -/
theorem isBirthOrDeath_birthStep (b : Bool) : khBirthDeath.IsBirthOrDeath (birthStep b) :=
  isBirthOrDeath_actStep_birth island noPieces b _ _

/-- The circle that dies in the empty diagram is a birth or a death. -/
theorem isBirthOrDeath_deathStep (b : Bool) : khBirthDeath.IsBirthOrDeath (deathStep b) :=
  isBirthOrDeath_actStep_death island noPieces b _ _

/-- The steps of the examples: the circle that is born in the empty diagram and the circle that
dies there are a birth and a death; the saddles that split a circle and merge two circles, the
removal of a curl and a relabelling are not. -/
theorem isBirthOrDeath_examples (a b : Bool) :
    khBirthDeath.IsBirthOrDeath (birthStep b) ∧ khBirthDeath.IsBirthOrDeath (deathStep b) ∧
    ¬ khBirthDeath.IsBirthOrDeath (splitStep a) ∧
    ¬ khBirthDeath.IsBirthOrDeath (mergeStep a) ∧
    ¬ khBirthDeath.IsBirthOrDeath (uncurlStep b a) ∧
    ¬ khBirthDeath.IsBirthOrDeath (circleToRing a) :=
  ⟨isBirthOrDeath_birthStep b, isBirthOrDeath_deathStep b,
    fun h => Bool.false_ne_true (stepKind_of_isBirthOrDeath h),
    fun h => Bool.false_ne_true (stepKind_of_isBirthOrDeath h),
    fun h => Bool.false_ne_true (stepKind_of_isBirthOrDeath h),
    fun h => Bool.false_ne_true (stepKind_of_isBirthOrDeath h)⟩

/-! ### For every birth and every death -/

/-- `Kh` of a birth or of a death is the chain map of the step: the chain map with the entries of
the step between the two brackets, the states of the two diagrams in the orders `so`. -/
theorem khBirthDeath_eq_map
    (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool))
    {X Y : OrientedTangleDiagram []} (σ : MovieStep X Y) (h : khBirthDeath.IsBirthOrDeath σ) :
    khBirthDeath so σ h = σ.map (so X) (so Y) :=
  Category.id_comp _

/-- **The circle changes no crossing.**  The diagram after a birth or a death has the crossings
and the negative crossings of the diagram before it, so that `Kh` of the step goes between
brackets with the same degree shifts; and in every degree `j` it is the matrix whose entry from
a state of the first diagram to a state of the second one is the entry of the step. -/
theorem khBirthDeath_hom_f
    (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool))
    {X Y : OrientedTangleDiagram []} (σ : MovieStep X Y) (h : khBirthDeath.IsBirthOrDeath σ)
    (j : ℤ) :
    Y.numCrossings = X.numCrossings ∧ Y.numNegative = X.numNegative ∧
    ∃ (e : ((toKob 0).obj (khovanovBracket X Fin.instLinearOrder (so X))).obj.X j =
        cubeObj (fun a => Cob3l.of (X.smoothing a)) (so X) X.numNegative j)
      (e' : ((toKob 0).obj (khovanovBracket Y Fin.instLinearOrder (so Y))).obj.X j =
        cubeObj (fun a => Cob3l.of (Y.smoothing a)) (so Y) Y.numNegative j),
      (khBirthDeath so σ h).hom.f j =
        eqToHom e ≫ cubeMatrix σ.entry (so X) X.numNegative j (so Y) Y.numNegative j ≫
          eqToHom e'.symm := by
  have hc : Y.numCrossings = X.numCrossings := by
    obtain ⟨d, ss, D, b, T, m, J, ν, hJ, m', J', ν', hJ', h' | h'⟩ := h
    · cases h'
      rw [numCrossings_withActive, numCrossings_withActive]
      rfl
    · cases h'
      rw [numCrossings_withActive, numCrossings_withActive]
      rfl
  rw [khBirthDeath_eq_map]
  exact ⟨hc, (movieStep_numNegative σ hc.symm).symm, map_hom_f σ (so X) (so Y) j⟩

/-! ### Inside any link diagram -/

/-- **Inside any link diagram, for any numberings.**  For a planar arc diagram `D` whose hole
`0` is empty and whose other holes contain the pieces `T j` of a diagram, and for any numberings
of the two composites, the step in which a circle running in the direction `b` appears in the
hole `0` and the step in which it disappears are a birth or a death; and in every degree `j`,
`Kh` of each of them is the matrix whose entry between two states is the morphism that `D`
composes from the class of a disk, the connected cobordism of genus `0` between the empty
smoothing and the circle, in the hole `0` and, in every other hole, from the identity if the two
states agree there and from zero if not. -/
theorem khBirthDeath_act_hom_f
    (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool))
    {d : ℕ} {ss : Fin d → List Bool}
    (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [] ss) [])
    (T : ∀ j, OrientedTangleDiagram (ss j)) (b : Bool) {m : ℕ} (J) (ν) (hJ) {m' : ℕ} (J')
    (ν') (hJ') (j : ℤ) :
    (∃ (h : khBirthDeath.IsBirthOrDeath
          (MovieStep.act (m := m) (m' := m') D (.birth b) T J ν hJ J' ν' hJ'))
        (e : ((toKob 0).obj (khovanovBracket _ Fin.instLinearOrder (so _))).obj.X j =
          cubeObj (fun a => Cob3l.of ((D.composite _ J ν hJ).smoothing a)) (so _)
            (D.composite _ J ν hJ).numNegative j)
        (e' : ((toKob 0).obj (khovanovBracket _ Fin.instLinearOrder (so _))).obj.X j =
          cubeObj (fun a => Cob3l.of ((D.composite _ J' ν' hJ').smoothing a)) (so _)
            (D.composite _ J' ν' hJ').numNegative j),
      (khBirthDeath so _ h).hom.f j =
        eqToHom e ≫ cubeMatrix
          (D.actEntry (fun _ _ => Cob3l.homMk
            (Cobordism.ofLabel (fun _ => ()) (fun _ => rfl) (fun _ => rfl))) T J ν hJ J' ν' hJ')
          (so _) _ j (so _) _ j ≫ eqToHom e'.symm) ∧
    ∃ (h : khBirthDeath.IsBirthOrDeath (MovieStep.act D (.death b) T J' ν' hJ' J ν hJ))
        (e' : ((toKob 0).obj (khovanovBracket _ Fin.instLinearOrder (so _))).obj.X j =
          cubeObj (fun a => Cob3l.of ((D.composite _ J' ν' hJ').smoothing a)) (so _)
            (D.composite _ J' ν' hJ').numNegative j)
        (e : ((toKob 0).obj (khovanovBracket _ Fin.instLinearOrder (so _))).obj.X j =
          cubeObj (fun a => Cob3l.of ((D.composite _ J ν hJ).smoothing a)) (so _)
            (D.composite _ J ν hJ).numNegative j),
      (khBirthDeath so _ h).hom.f j =
        eqToHom e' ≫ cubeMatrix
          (D.actEntry (fun _ _ => Cob3l.homMk
            (Cobordism.ofLabel (fun _ => ()) (fun _ => rfl) (fun _ => rfl))) T J' ν' hJ' J ν hJ)
          (so _) _ j (so _) _ j ≫ eqToHom e.symm := by
  refine ⟨⟨(isBirthOrDeath_birth_death D T b J ν hJ J' ν' hJ').1, ?_⟩,
    ⟨(isBirthOrDeath_birth_death D T b J ν hJ J' ν' hJ').2, ?_⟩⟩
  · rw [khBirthDeath_eq_map]
    exact map_hom_f (MovieStep.act D (.birth b) T J ν hJ J' ν' hJ') (so _) (so _) j
  · rw [khBirthDeath_eq_map]
    exact map_hom_f (MovieStep.act D (.death b) T J' ν' hJ' J ν hJ) (so _) (so _) j

/-- **The birth of a circle inside a link diagram.**  In every degree `j`, `Kh` of the birth is
the matrix whose entry from a state of the diagram to a state of the diagram with the circle is
composed, with no sign, from the disk from the empty smoothing to the circle in the small disk
and, in every other piece, from the identity if the two states agree there and from zero if
not. -/
theorem khBirthDeath_birth_hom_f
    (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool))
    {d : ℕ} {ss : Fin d → List Bool}
    (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [] ss) [])
    (T : ∀ j, OrientedTangleDiagram (ss j)) (b : Bool)
    (N : Numbering D (withActive empty T)) (N' : Numbering D (withActive (circle b) T)) (j : ℤ) :
    ∃ (e : ((toKob 0).obj (khovanovBracket N.frame Fin.instLinearOrder (so _))).obj.X j =
        cubeObj (fun a => Cob3l.of (N.frame.smoothing a)) (so _) N.frame.numNegative j)
      (e' : ((toKob 0).obj (khovanovBracket N'.frame Fin.instLinearOrder (so _))).obj.X j =
        cubeObj (fun a => Cob3l.of (N'.frame.smoothing a)) (so _) N'.frame.numNegative j),
      (khBirthDeath so (actStep D (.birth b) T N N')
          (isBirthOrDeath_actStep_birth D T b N N')).hom.f j =
        eqToHom e ≫ cubeMatrix
          (composed D (fun _ _ => Cob3l.homMk (whole _ _ 0)) T N.region N.seam N.isRegionGluing
            N'.region N'.seam N'.isRegionGluing)
          (so _) N.frame.numNegative j (so _) N'.frame.numNegative j ≫ eqToHom e'.symm := by
  obtain ⟨e, e', he⟩ := map_hom_f (actStep D (.birth b) T N N') (so _) (so _) j
  refine ⟨e, e', ?_⟩
  rw [khBirthDeath_eq_map]
  refine he.trans ?_
  have key : MovieStep.entry (actStep D (.birth b) T N N') =
      composed D (fun _ _ => Cob3l.homMk (whole _ _ 0)) T N.region N.seam N.isRegionGluing
        N'.region N'.seam N'.isRegionGluing :=
    funext fun a => funext fun a' =>
      (entry_act_of_numCrossings_eq D T N.region N.seam N.isRegionGluing N'.region N'.seam
        N'.isRegionGluing a a' (.birth b) rfl).trans
        (congrArg (fun f => composed D f T N.region N.seam N.isRegionGluing N'.region N'.seam
          N'.isRegionGluing a a')
          (funext fun x => funext fun x' => (entry_birth_death b x x').1))
  rw [key]

/-- **The death of a circle inside a link diagram.**  In every degree `j`, `Kh` of the death is
the matrix whose entry from a state of the diagram with the circle to a state of the diagram
without it is composed, with no sign, from the disk from the circle to the empty smoothing in
the small disk and, in every other piece, from the identity if the two states agree there and
from zero if not. -/
theorem khBirthDeath_death_hom_f
    (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool))
    {d : ℕ} {ss : Fin d → List Bool}
    (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [] ss) [])
    (T : ∀ j, OrientedTangleDiagram (ss j)) (b : Bool)
    (N : Numbering D (withActive empty T)) (N' : Numbering D (withActive (circle b) T)) (j : ℤ) :
    ∃ (e' : ((toKob 0).obj (khovanovBracket N'.frame Fin.instLinearOrder (so _))).obj.X j =
        cubeObj (fun a => Cob3l.of (N'.frame.smoothing a)) (so _) N'.frame.numNegative j)
      (e : ((toKob 0).obj (khovanovBracket N.frame Fin.instLinearOrder (so _))).obj.X j =
        cubeObj (fun a => Cob3l.of (N.frame.smoothing a)) (so _) N.frame.numNegative j),
      (khBirthDeath so (actStep D (.death b) T N' N)
          (isBirthOrDeath_actStep_death D T b N N')).hom.f j =
        eqToHom e' ≫ cubeMatrix
          (composed D (fun _ _ => Cob3l.homMk (whole _ _ 0)) T N'.region N'.seam
            N'.isRegionGluing N.region N.seam N.isRegionGluing)
          (so _) N'.frame.numNegative j (so _) N.frame.numNegative j ≫ eqToHom e.symm := by
  obtain ⟨e', e, he⟩ := map_hom_f (actStep D (.death b) T N' N) (so _) (so _) j
  refine ⟨e', e, ?_⟩
  rw [khBirthDeath_eq_map]
  refine he.trans ?_
  have key : MovieStep.entry (actStep D (.death b) T N' N) =
      composed D (fun _ _ => Cob3l.homMk (whole _ _ 0)) T N'.region N'.seam N'.isRegionGluing
        N.region N.seam N.isRegionGluing :=
    funext fun a' => funext fun a =>
      (entry_act_of_numCrossings_eq D T N'.region N'.seam N'.isRegionGluing N.region N.seam
        N.isRegionGluing a' a (.death b) rfl).trans
        (congrArg (fun f => composed D f T N'.region N'.seam N'.isRegionGluing N.region N.seam
          N.isRegionGluing a' a)
          (funext fun x' => funext fun x => (entry_birth_death b x x').2))
  rw [key]

/-- **A circle is born beside the two closed curves that cross twice**, and dies there.  Both
steps are births or deaths; the diagram keeps its two crossings, none of them negative, and
gains or loses one closed curve without crossings; and in every degree `j`, `Kh` of the birth
is the matrix whose entry from a state of the two curves to a state of the two curves with the
circle is composed from the disk from the empty smoothing to the circle and from the identity
of the smoothing of the two curves if the two states agree, and from zero if not. -/
theorem khBirthDeath_besideHopf
    (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool)) (b : Bool)
    (N : Numbering twoIslands (withActive empty fun _ : Fin 1 => hopfLink true))
    (N' : Numbering twoIslands (withActive (circle b) fun _ : Fin 1 => hopfLink true)) (j : ℤ) :
    khBirthDeath.IsBirthOrDeath (birthBesideHopf b N N') ∧
    khBirthDeath.IsBirthOrDeath (actStep twoIslands (.death b) (fun _ => hopfLink true) N' N) ∧
    (N.frame.numCrossings, N.frame.arcs.loops, N.frame.numNegative) = (2, 0, 0) ∧
    (N'.frame.numCrossings, N'.frame.arcs.loops, N'.frame.numNegative) = (2, 1, 0) ∧
    ∃ (e : ((toKob 0).obj (khovanovBracket N.frame Fin.instLinearOrder (so _))).obj.X j =
        cubeObj (fun a => Cob3l.of (N.frame.smoothing a)) (so _) N.frame.numNegative j)
      (e' : ((toKob 0).obj (khovanovBracket N'.frame Fin.instLinearOrder (so _))).obj.X j =
        cubeObj (fun a => Cob3l.of (N'.frame.smoothing a)) (so _) N'.frame.numNegative j),
      (khBirthDeath so (birthBesideHopf b N N')
          (isBirthOrDeath_actStep_birth twoIslands _ b N N')).hom.f j =
        eqToHom e ≫ cubeMatrix
          (composed twoIslands (fun _ _ => Cob3l.homMk (whole _ _ 0)) (fun _ => hopfLink true)
            N.region N.seam N.isRegionGluing N'.region N'.seam N'.isRegionGluing)
          (so _) N.frame.numNegative j (so _) N'.frame.numNegative j ≫ eqToHom e'.symm :=
  ⟨isBirthOrDeath_actStep_birth twoIslands _ b N N',
    isBirthOrDeath_actStep_death twoIslands _ b N N',
    (besideHopf_count b N N').1, (besideHopf_count b N N').2,
    khBirthDeath_birth_hom_f so twoIslands (fun _ => hopfLink true) b N N' j⟩

/-- **Entries between states that differ at a crossing vanish.**  `Kh` of a birth is the matrix
of entries of which the one between two states that differ in some piece outside the small disk
is zero: a smoothing goes to the same smoothing with the circle. -/
theorem khBirthDeath_birth_eq_zero
    (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool))
    {d : ℕ} {ss : Fin d → List Bool}
    (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [] ss) [])
    (T : ∀ j, OrientedTangleDiagram (ss j)) (b : Bool)
    (N : Numbering D (withActive empty T)) (N' : Numbering D (withActive (circle b) T)) :
    ∃ M : Entries N.frame N'.frame,
      (∀ j : ℤ, ∃
        (e : ((toKob 0).obj (khovanovBracket N.frame Fin.instLinearOrder (so _))).obj.X j =
          cubeObj (fun a => Cob3l.of (N.frame.smoothing a)) (so _) N.frame.numNegative j)
        (e' : ((toKob 0).obj (khovanovBracket N'.frame Fin.instLinearOrder (so _))).obj.X j =
          cubeObj (fun a => Cob3l.of (N'.frame.smoothing a)) (so _) N'.frame.numNegative j),
        (khBirthDeath so (actStep D (.birth b) T N N')
            (isBirthOrDeath_actStep_birth D T b N N')).hom.f j =
          eqToHom e ≫ cubeMatrix M (so _) N.frame.numNegative j (so _) N'.frame.numNegative j ≫
            eqToHom e'.symm) ∧
      ∀ (a : N.frame.State) (a' : N'.frame.State) (j : Fin d),
        pieceState (withActive empty T) a j.succ ≠
            pieceState (withActive (circle b) T) a' j.succ → M a a' = 0 :=
  ⟨_, fun j => by
      rw [khBirthDeath_eq_map]
      exact map_hom_f (actStep D (.birth b) T N N') (so _) (so _) j,
    fun a a' j h => (actEntry_eq_zero D (LocalStep.birth b).entry T N.region N.seam
      N.isRegionGluing N'.region N'.seam N'.isRegionGluing a a').1 j h⟩

/-- `Kh` of a death is the matrix of entries of which the one between two states that differ in
some piece outside the small disk is zero: a smoothing with the circle goes to the same
smoothing without it. -/
theorem khBirthDeath_death_eq_zero
    (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool))
    {d : ℕ} {ss : Fin d → List Bool}
    (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [] ss) [])
    (T : ∀ j, OrientedTangleDiagram (ss j)) (b : Bool)
    (N : Numbering D (withActive empty T)) (N' : Numbering D (withActive (circle b) T)) :
    ∃ M : Entries N'.frame N.frame,
      (∀ j : ℤ, ∃
        (e' : ((toKob 0).obj (khovanovBracket N'.frame Fin.instLinearOrder (so _))).obj.X j =
          cubeObj (fun a => Cob3l.of (N'.frame.smoothing a)) (so _) N'.frame.numNegative j)
        (e : ((toKob 0).obj (khovanovBracket N.frame Fin.instLinearOrder (so _))).obj.X j =
          cubeObj (fun a => Cob3l.of (N.frame.smoothing a)) (so _) N.frame.numNegative j),
        (khBirthDeath so (actStep D (.death b) T N' N)
            (isBirthOrDeath_actStep_death D T b N N')).hom.f j =
          eqToHom e' ≫ cubeMatrix M (so _) N'.frame.numNegative j (so _) N.frame.numNegative j ≫
            eqToHom e.symm) ∧
      ∀ (a' : N'.frame.State) (a : N.frame.State) (j : Fin d),
        pieceState (withActive (circle b) T) a' j.succ ≠
            pieceState (withActive empty T) a j.succ → M a' a = 0 :=
  ⟨_, fun j => by
      rw [khBirthDeath_eq_map]
      exact map_hom_f (actStep D (.death b) T N' N) (so _) (so _) j,
    fun a' a j h => (actEntry_eq_zero D (LocalStep.death b).entry T N'.region N'.seam
      N'.isRegionGluing N.region N.seam N.isRegionGluing a' a).1 j h⟩

/-! ### In the empty diagram -/

/-- The records of the empty diagram and of the circle, as composites with any numberings, have
no crossings. -/
theorem numCrossings_island (c : Bool) (N : Numbering island (solo empty))
    (N' : Numbering island (solo (circle c))) :
    N.frame.numCrossings = 0 ∧ N'.frame.numCrossings = 0 :=
  ⟨(Prod.mk.inj ((counts_frame N).trans (count_examples true c).1)).1,
    (Prod.mk.inj ((counts_frame N').trans (count_examples true c).2.1)).1⟩

/-- **The birth and the death of a circle in the empty diagram.**  `Kh` of the birth is the
chain map from the bracket of the empty diagram to the bracket of the circle whose only entry is
the class of a disk, the connected cobordism of genus `0` from the empty smoothing to the
circle; and `Kh` of the death is the chain map back whose only entry is the class of the disk
from the circle to the empty smoothing. -/
theorem khBirthDeath_island
    (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool)) (c : Bool)
    (N : Numbering island (solo empty)) (N' : Numbering island (solo (circle c))) :
    khBirthDeath so (actStep island (.birth c) noPieces N N')
        (isBirthOrDeath_actStep_birth island noPieces c N N') =
      bracketHom N.frame N'.frame (so _) (so _) (fun _ _ => Cob3l.homMk (whole _ _ 0)) ∧
    khBirthDeath so (actStep island (.death c) noPieces N' N)
        (isBirthOrDeath_actStep_death island noPieces c N N') =
      bracketHom N'.frame N.frame (so _) (so _) (fun _ _ => Cob3l.homMk (whole _ _ 0)) :=
  ⟨(khBirthDeath_eq_map so _ _).trans ((MovieStep.map_eq_bracketHom _ (so _) (so _)).trans
      (congrArg (bracketHom N.frame N'.frame (so _) (so _))
        (funext fun a => funext fun a' => entry_birth c N N' a a'))),
    (khBirthDeath_eq_map so _ _).trans ((MovieStep.map_eq_bracketHom _ (so _) (so _)).trans
      (congrArg (bracketHom N'.frame N.frame (so _) (so _))
        (funext fun a' => funext fun a => entry_death c N N' a a')))⟩

/-- **The birth glues in a disk, without a handle.**  In the empty diagram the chain map of the
birth of a circle, whatever the proof that the step is a birth, has as its only entry the class of
the connected surface of genus `0` bounded by the new circle, of degree `1`. -/
theorem khBirthDeath_birth_disk
    (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool)) (c : Bool)
    (N : Numbering island (solo empty)) (N' : Numbering island (solo (circle c)))
    (h : khBirthDeath.IsBirthOrDeath (actStep island (.birth c) noPieces N N')) :
    khBirthDeath so (actStep island (.birth c) noPieces N N') h =
      bracketHom N.frame N'.frame (so _) (so _) (fun _ _ => Cob3l.homMk (whole _ _ 0)) :=
  (khBirthDeath_island so c N N').1

/-- **The death closes the circle off by a disk, without a handle.**  In the empty diagram the
chain map of the death of a circle has as its only entry the class of the connected surface of
genus `0` bounded by the circle that disappears. -/
theorem khBirthDeath_death_disk
    (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool)) (c : Bool)
    (N : Numbering island (solo empty)) (N' : Numbering island (solo (circle c)))
    (h : khBirthDeath.IsBirthOrDeath (actStep island (.death c) noPieces N' N)) :
    khBirthDeath so (actStep island (.death c) noPieces N' N) h =
      bracketHom N'.frame N.frame (so _) (so _) (fun _ _ => Cob3l.homMk (whole _ _ 0)) :=
  (khBirthDeath_island so c N N').2

/-- **The birth carries no sign.**  In some planar arc diagram with one hole, the chain map of
the birth of a circle in the hole has as its entries classes of cobordisms, with coefficient
`1`, one of which is nonzero under Khovanov's topological field theory, whose values on
cobordisms are not negative. -/
theorem khBirthDeath_birth_no_sign
    (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool)) :
    ∃ (D : OrientedPlanarArcCode (Fin (0 + 1))
        (withActiveString [] fun i : Fin 0 => i.elim0) [])
      (b : Bool) (m : ℕ)
      (J : D.PieceRegion (withActive (OrientedTangleDiagram.circles 0 Fin.elim0)
        fun j : Fin 0 => j.elim0) → Fin m)
      (ν : Fin (Fintype.card (D.SeamLoop (withActive (OrientedTangleDiagram.circles 0 Fin.elim0)
        fun j : Fin 0 => j.elim0))) ≃ D.SeamLoop (withActive
          (OrientedTangleDiagram.circles 0 Fin.elim0) fun j : Fin 0 => j.elim0))
      (hJ : D.IsRegionGluing (withActive (OrientedTangleDiagram.circles 0 Fin.elim0)
        fun j : Fin 0 => j.elim0) J)
      (m' : ℕ)
      (J' : D.PieceRegion (withActive (OrientedTangleDiagram.circles 1 fun _ => b)
        fun j : Fin 0 => j.elim0) → Fin m')
      (ν' : Fin (Fintype.card (D.SeamLoop (withActive
        (OrientedTangleDiagram.circles 1 fun _ => b) fun j : Fin 0 => j.elim0))) ≃
          D.SeamLoop (withActive (OrientedTangleDiagram.circles 1 fun _ => b)
            fun j : Fin 0 => j.elim0))
      (hJ' : D.IsRegionGluing (withActive (OrientedTangleDiagram.circles 1 fun _ => b)
        fun j : Fin 0 => j.elim0) J')
      (h : khBirthDeath.IsBirthOrDeath
        (MovieStep.act D (.birth b) (fun j : Fin 0 => j.elim0) J ν hJ J' ν' hJ'))
      (W : ∀ (a : (D.composite (withActive (OrientedTangleDiagram.circles 0 Fin.elim0)
          fun j : Fin 0 => j.elim0) J ν hJ).State)
        (a' : (D.composite (withActive (OrientedTangleDiagram.circles 1 fun _ => b)
          fun j : Fin 0 => j.elim0) J' ν' hJ').State),
        Cobordism ((D.composite (withActive (OrientedTangleDiagram.circles 0 Fin.elim0)
            fun j : Fin 0 => j.elim0) J ν hJ).smoothing a)
          ((D.composite (withActive (OrientedTangleDiagram.circles 1 fun _ => b)
            fun j : Fin 0 => j.elim0) J' ν' hJ').smoothing a')),
      (∃ a a' S S', (W a a').khovanovEntry S S' ≠ 0) ∧
        khBirthDeath so (MovieStep.act D (.birth b) (fun j : Fin 0 => j.elim0) J ν hJ J' ν' hJ') h =
          bracketHom _ _ (so _) (so _) fun a a' => Cob3l.homMk (W a a') :=
  ⟨island, true, _, islandEmpty.region, islandEmpty.seam, islandEmpty.isRegionGluing, _,
    (islandCircle true).region, (islandCircle true).seam, (islandCircle true).isRegionGluing,
    isBirthOrDeath_birthStep true, fun _ _ => whole _ _ 0,
    ⟨fun i => Fin.elim0 (Fin.cast (numCrossings_island true islandEmpty (islandCircle true)).1 i),
      fun i => Fin.elim0 (Fin.cast (numCrossings_island true islandEmpty (islandCircle true)).2 i),
      ∅, ∅, by decide +kernel⟩,
    (khBirthDeath_island so true islandEmpty (islandCircle true)).1⟩

/-- **A sphere induces zero.**  In the empty diagram, `Kh` of the birth of a circle followed by
`Kh` of the death of that circle is the zero chain map. -/
theorem khBirthDeath_sphere
    (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool)) (c : Bool)
    (N : Numbering island (solo empty)) (N' : Numbering island (solo (circle c))) :
    khBirthDeath so (actStep island (.birth c) noPieces N N')
        (isBirthOrDeath_actStep_birth island noPieces c N N') ≫
      khBirthDeath so (actStep island (.death c) noPieces N' N)
        (isBirthOrDeath_actStep_death island noPieces c N N') = 0 := by
  obtain ⟨h1, h2⟩ := numCrossings_island c N N'
  rw [(khBirthDeath_island so c N N').1, (khBirthDeath_island so c N N').2]
  refine (bracketHom_comp h1 h2 h1 (so _) (so _) (so _) _ _).trans ?_
  refine (congrArg (fun m => bracketHom N.frame N.frame (so _) (so _) m)
    (funext fun a => funext fun a'' => ?_)).trans (bracketHom_zero h1 h1 (so _) (so _))
  rw [Cob3l.homMk_comp]
  exact Cob3l.homMk_eq_zero_of_sphere _
    (sphere_closed c island.toPlanarArcCode.isRegions.1 a _ a'')

/-- **A torus induces twice the identity.**  A circle is born in the empty diagram, splits into
two circles which merge again, and dies, the record of the diagram being relabelled between
these interactions: `Kh` of the birth, the chain maps of the five steps in between and `Kh` of
the death compose to twice the identity of the bracket of the empty diagram. -/
theorem khBirthDeath_torus
    (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool)) (a : Bool) :
    khBirthDeath so (birthStep (!a)) (isBirthOrDeath_birthStep (!a)) ≫
      (circleToRing a).map (so _) (so _) ≫ (splitStep a).map (so _) (so _) ≫
      (ringToBand a).map (so _) (so _) ≫ (mergeStep (!a)).map (so _) (so _) ≫
      (bandToCircle (!a)).map (so _) (so _) ≫
      khBirthDeath so (deathStep (!a)) (isBirthOrDeath_deathStep (!a)) = (2 : ℤ) • 𝟙 _ := by
  have h := map_torus so a
  unfold torus at h
  rw [map_snoc, map_snoc, map_snoc, map_snoc, map_snoc, map_snoc, map_snoc, map_nil,
    Category.id_comp] at h
  simp only [Category.assoc] at h
  rw [khBirthDeath_eq_map, khBirthDeath_eq_map]
  exact h

/-- **Neither chain map is zero**, nor even null-homotopic: in the empty diagram, the class
modulo homotopy of `Kh` of the birth of a circle is not the class of zero, and neither is that
of `Kh` of the death of a circle. -/
theorem khBirthDeath_ne_zero
    (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool)) (a : Bool) :
    (KomH.quotient (Mat_ (Cob3l 0))).map
        (khBirthDeath so (birthStep (!a)) (isBirthOrDeath_birthStep (!a))) ≠
      (KomH.quotient (Mat_ (Cob3l 0))).map 0 ∧
    (KomH.quotient (Mat_ (Cob3l 0))).map
        (khBirthDeath so (deathStep (!a)) (isBirthOrDeath_deathStep (!a))) ≠
      (KomH.quotient (Mat_ (Cob3l 0))).map 0 := by
  have h := congrArg (KomH.quotient (Mat_ (Cob3l 0))).map (khBirthDeath_torus so a)
  have h2 : (KomH.quotient (Mat_ (Cob3l 0))).map
      ((2 : ℤ) •
        𝟙 ((toKob 0).obj (khovanovBracket islandEmpty.frame Fin.instLinearOrder (so _)))) ≠
        0 := fun h0 =>
    quotient_map_zsmul_id_ne_zero (X := islandEmpty.frame) (numCrossings_examples a a).1 (so _)
      (n := 2) (by decide)
      (h0.trans ((KomH.quotient (Mat_ (Cob3l 0))).map_zero _ _).symm)
  constructor
  · intro h0
    apply h2
    rw [← h, Functor.map_comp, h0, Functor.map_zero, Limits.zero_comp]
  · intro h0
    apply h2
    rw [← h]
    simp only [Functor.map_comp]
    rw [h0, Functor.map_zero]
    simp only [Limits.comp_zero]

/-- `Kh` does not vanish on all births and deaths: for any orders of the states, the chain map
of some birth or death of a circle is not null-homotopic. -/
theorem exists_khBirthDeath_ne_zero
    (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool)) :
    ∃ (X Y : OrientedTangleDiagram []) (σ : MovieStep X Y) (h : khBirthDeath.IsBirthOrDeath σ),
      (KomH.quotient (Mat_ (Cob3l 0))).map (khBirthDeath so σ h) ≠
        (KomH.quotient (Mat_ (Cob3l 0))).map 0 :=
  ⟨_, _, birthStep (!true), isBirthOrDeath_birthStep (!true),
    (khBirthDeath_ne_zero so true).1⟩

end BarNatan.BirthDeathSanity
