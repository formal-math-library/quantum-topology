/-
Tests for the first and the second move between disoriented smoothings.
-/
import Canon.BarNatan.Movie.Sanity
import Canon.ClarkMorrisonWalker.Category.Sanity
import Canon.ClarkMorrisonWalker.MoveOneTwo
import Canon.ClarkMorrisonWalker.MoveOneTwo.Witnesses.BandEquivalence
import Canon.ClarkMorrisonWalker.MoveOneTwo.Witnesses.BigonEquivalence
import Canon.ClarkMorrisonWalker.MoveOneTwo.Witnesses.PositiveCurlEquiv
import Canon.ClarkMorrisonWalker.StateSurface.Sanity
import Canon.ClarkMorrisonWalker.StepEntry.Sanity
import Canon.ClarkMorrisonWalker.StepSurface.Sanity
import Canon.Lemmas.ClarkMorrisonWalker.BigonAllowed
import Canon.Lemmas.ClarkMorrisonWalker.CurlPictures
import Canon.Lemmas.ClarkMorrisonWalker.DotSides
import Canon.Lemmas.ClarkMorrisonWalker.DottedDiscs
import Canon.Lemmas.ClarkMorrisonWalker.DottedStateSurface
import Canon.Lemmas.ClarkMorrisonWalker.GlueLabels
import Canon.Lemmas.ClarkMorrisonWalker.KinkSplit
import Canon.Lemmas.ClarkMorrisonWalker.SplitSlide
import Canon.Lemmas.ClarkMorrisonWalker.SurfaceTransport
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# Tests for the first and the second move

The class of a state surface is one morphism at most, for the saddle of a state to itself the
identity, and a dot changes it.  For every point there is a dotted class; at a dart of a mark its
dot is on that side of the seam at the mark and lowers the degree by two, and on the curl dots on
the two sides give two morphisms that, after the saddle back, differ by a power of `ω = i`.  The
resolution of a curl along the directions cuts off a circle; a
second move has exactly two target states, one along the directions and one against them at both
crossings, of opposite signs; their coefficients cancel the two edges into the state with both
ones in all four cases of directions, are the signs of the map that reorders the crossings so
that the negative one comes first, and are one after that renumbering.  The price of a dot is the
one multiple for which the two terms vanish by the seam relation, so it depends on the side of the fringe.  In every diagram
the surfaces of both moves exist, whatever crossings stand outside the hole.  On closed examples
both moves have chain maps: a bigon of strands of opposite directions and one of strands of one
direction, where the coefficient against the directions is minus one; the curl of either sign over
every ring and for every `ω`, the positive one for both directions, its two terms cancelling
against the saddle by sliding a dot over its seam; at `ω ^ 2 = -1` they are one surface, the circle
split off the strand.  The maps that add a curl of either sign to a circle are homotopy
equivalences, as Lemma A.3 has it, and so are the maps that add a closed bigon of
strands of opposite directions or of one direction, as Lemma A.4 has it.
-/

namespace ClarkMorrisonWalker.MoveOneTwoSanity

open BarNatan CategoryTheory Sum

section surfaceClass

open scoped Classical

variable {R : Type} [CommRing R] {ω : Rˣ} {P : Diagram.PD} {o : P.Orientation} {s : P.State}

/-- A dot is named by a point, not by a piece: one morphism at most is meant. -/
theorem isStateSurfaceClass_unique {P' : Diagram.PD} {o' : P'.Orientation} {s' : P'.State}
    {mate : P.StateMark o s ⊕ P'.StateMark o' s' → P.StateMark o s ⊕ P'.StateMark o' s'}
    {join dot} {x y : (DisCob.of (P.disorientedSmoothing o s) : DisCob R ω) ⟶
      DisCob.of (P'.disorientedSmoothing o' s')}
    (hx : IsStateSurfaceClass mate join dot x) (hy : IsStateSurfaceClass mate join dot y) :
    x = y := by
  obtain ⟨h, hx⟩ := hx
  obtain ⟨_, hy⟩ := hy
  cases dot with
  | none => exact hx.trans hy.symm
  | some p =>
    obtain ⟨e, he, rfl⟩ := hx
    obtain ⟨e', he', rfl⟩ := hy
    cases he with
    | inl he => cases he' with | inl he' => rw [Diagram.PD.liesOn_unique he he']
    | inr he => cases he' with | inr he' => rw [Diagram.PD.liesOn_unique he he']

/-- From a state to itself, with vertical seams, the class without dots is the identity. -/
theorem isStateSurfaceClass_saddle_self
    (x : (DisCob.of (P.disorientedSmoothing o s) : DisCob R ω) ⟶
      DisCob.of (P.disorientedSmoothing o s)) :
    IsStateSurfaceClass (P.saddleMate o s s) (fun p q => ∃ u, p = inl u ∧ q = inr u) none x ↔
      x = 𝟙 _ := by
  have e : DisCob.ofSurface (P.saddleSurface o s s) =
      𝟙 (DisCob.of (P.disorientedSmoothing o s) : DisCob R ω) :=
    (congrArg DisCob.ofCobordism (Quotient.sound (StateSurfaceTest.saddleSurface_self P o s) :
      DisorientedCobordism.mk _ = DisorientedCobordism.mk _)).trans DisCob.ofSurface_product
  exact ⟨fun ⟨_, hx⟩ => hx.trans e,
    fun hx => ⟨P.isSeamPairing_saddleMate o s s, hx.trans e.symm⟩⟩

/-- Where a mark is mated to itself nothing is meant. -/
theorem not_isStateSurfaceClass_id {P' : Diagram.PD} {o' : P'.Orientation} {s' : P'.State}
    (m : P.StateMark o s) {join dot}
    (x : (DisCob.of (P.disorientedSmoothing o s) : DisCob R ω) ⟶
      DisCob.of (P'.disorientedSmoothing o' s')) :
    ¬ IsStateSurfaceClass id join dot x := by
  rintro ⟨h, -⟩
  have h2 := h.2 (inl (P.markEquiv o s m))
  simp [Diagram.PD.stateMate] at h2

/-- A dot at a point below and a dot at its copy above are one morphism. -/
theorem isStateSurfaceClass_saddle_dot (p : P.Dart ⊕ Fin P.loops)
    {x y : (DisCob.of (P.disorientedSmoothing o s) : DisCob R ω) ⟶
      DisCob.of (P.disorientedSmoothing o s)}
    (hx : IsStateSurfaceClass (P.saddleMate o s s) (fun p q => ∃ u, p = inl u ∧ q = inr u)
      (some (inl p)) x)
    (hy : IsStateSurfaceClass (P.saddleMate o s s) (fun p q => ∃ u, p = inl u ∧ q = inr u)
      (some (inr p)) y) : x = y := by
  obtain ⟨h, e, he, rfl⟩ := hx
  obtain ⟨_, e', he', rfl⟩ := hy
  cases he with
  | inl he =>
    cases he' with
    | inr he' =>
      rw [Diagram.PD.liesOn_unique he' he]
      exact congrArg DisCob.ofSurface (congrArg (fun r => DisorientedSurface.withDots _
        (Pi.single r 1)) (StateSurfaceTest.mk_endPiece P o s _).symm)

/-- At a state without marks a dot on a region changes the identity. -/
theorem isStateSurfaceClass_dot_ne_id [Algebra R (ZMod 2)]
    (hs : ∀ c, ¬ P.IsDisorientedAt o s c) (p : P.Dart ⊕ Fin P.loops)
    {x : (DisCob.of (P.disorientedSmoothing o s) : DisCob R ω) ⟶
      DisCob.of (P.disorientedSmoothing o s)}
    (hx : IsStateSurfaceClass (P.saddleMate o s s) (fun p q => ∃ u, p = inl u ∧ q = inr u)
      (some (inl p)) x) : x ≠ 𝟙 _ := by
  have : IsEmpty (P.disorientedSmoothing o s).Source := ⟨fun c => hs _ c.2⟩
  have : IsEmpty (P.disorientedSmoothing o s).Sink := ⟨fun c => hs _ c.2⟩
  have : Finite (P.disorientedSmoothing o s).Circle :=
    inferInstanceAs (Finite (P.UnmarkedCircle o s))
  obtain ⟨h, e, he, rfl⟩ := hx
  cases he with
  | @inl _ a he =>
    rcases a with c | ⟨z, i⟩
    · refine DisCob.ofSurface_ne_id_of_dot ω _ c
        (StateSurfaceTest.mk_endPiece P o s (.inl c)).symm ?_
      let Y := Diagram.PD.stateSurface h fun p q => ∃ u, p = inl u ∧ q = inr u
      show Pi.single (M := fun _ : Y.Region => ℕ) (Y.regionOf (inl c)) 1 (Y.regionOf (inl c)) ≠ 0
      simp
    · exact absurd z.2 (hs _)

/-- The dotted and the undotted product are two morphisms. -/
theorem isStateSurfaceClass_dot_ne [Algebra R (ZMod 2)]
    (hs : ∀ c, ¬ P.IsDisorientedAt o s c) (p : P.Dart ⊕ Fin P.loops)
    {x : (DisCob.of (P.disorientedSmoothing o s) : DisCob R ω) ⟶
      DisCob.of (P.disorientedSmoothing o s)}
    (hx : IsStateSurfaceClass (P.saddleMate o s s) (fun p q => ∃ u, p = inl u ∧ q = inr u)
      (some (inl p)) x) :
    ¬ IsStateSurfaceClass (P.saddleMate o s s) (fun p q => ∃ u, p = inl u ∧ q = inr u) none x :=
  fun h => isStateSurfaceClass_dot_ne_id hs p hx ((isStateSurfaceClass_saddle_self x).1 h)

section dots

variable {P' : Diagram.PD} {o' : P'.Orientation} {s' : P'.State}
  {mate : P.StateMark o s ⊕ P'.StateMark o' s' → P.StateMark o s ⊕ P'.StateMark o' s'}
  {join : (P.Dart ⊕ Fin P.loops) ⊕ (P'.Dart ⊕ Fin P'.loops) →
    (P.Dart ⊕ Fin P.loops) ⊕ (P'.Dart ⊕ Fin P'.loops) → Prop}

/-- Wherever the marks are paired every point, and none, names a class. -/
theorem isStateSurfaceClass_exists (h : IsSeamPairing (Diagram.PD.stateMate mate))
    (dot : Option ((P.Dart ⊕ Fin P.loops) ⊕ (P'.Dart ⊕ Fin P'.loops))) :
    ∃ x : (DisCob.of (P.disorientedSmoothing o s) : DisCob R ω) ⟶
      DisCob.of (P'.disorientedSmoothing o' s'), IsStateSurfaceClass mate join dot x :=
  exists_isStateSurfaceClass h dot

/-- At the dart on a side of a mark below, the dot is on that side of the seam at the mark, and
the degree is two less. -/
theorem isStateSurfaceClass_source_dart (h : IsSeamPairing (Diagram.PD.stateMate mate))
    (m : P.StateMark o s) (b : Bool)
    (x : (DisCob.of (P.disorientedSmoothing o s) : DisCob R ω) ⟶
      DisCob.of (P'.disorientedSmoothing o' s')) :
    IsStateSurfaceClass mate join (some (inl (inl (P.markDart o s (m, b)).1))) x ↔
      ∃ Y : DisorientedSurface (P.disorientedSmoothing o s) (P'.disorientedSmoothing o' s'),
        Y = (Diagram.PD.stateSurface h join).withDots (Pi.single
          ((Diagram.PD.stateSurface h join).regionOf
            (sidePiece (Diagram.PD.stateSurface h join).seamOf (inl (P.markEquiv o s m)) b)) 1) ∧
        Y.degree = (Diagram.PD.stateSurface h join).degree - 2 ∧ x = DisCob.ofSurface Y :=
  (isStateSurfaceClass_source_markDart_iff h m b).trans
    ⟨fun hx => ⟨_, rfl, degree_withDots_single _ (fun _ => rfl) _, hx⟩,
      fun ⟨_, hY, _, hx⟩ => hY ▸ hx⟩

/-- At the dart on a side of a mark above, likewise. -/
theorem isStateSurfaceClass_target_dart (h : IsSeamPairing (Diagram.PD.stateMate mate))
    (m : P'.StateMark o' s') (b : Bool)
    (x : (DisCob.of (P.disorientedSmoothing o s) : DisCob R ω) ⟶
      DisCob.of (P'.disorientedSmoothing o' s')) :
    IsStateSurfaceClass mate join (some (inr (inl (P'.markDart o' s' (m, b)).1))) x ↔
      x = DisCob.ofSurface ((Diagram.PD.stateSurface h join).withDots (Pi.single
        ((Diagram.PD.stateSurface h join).regionOf
          (sidePiece (Diagram.PD.stateSurface h join).seamOf (inr (P'.markEquiv o' s' m)) b)) 1)) :=
  isStateSurfaceClass_target_markDart_iff h m b

end dots

end surfaceClass

section curlSides

open DotSides

open scoped Classical

/-- **Dots at the darts on the two sides of a mark of the curl are two morphisms**, and after the
saddle back they differ by a power of `ω = i`. -/
theorem isStateSurfaceClass_curl_sides {x y : (DisCob.of (DotSides.curl.disorientedSmoothing out
      apart) : DisCob GaussianInt gaussianI) ⟶ DisCob.of (DotSides.curl.disorientedSmoothing out marked)}
    (hx : IsStateSurfaceClass (DotSides.curl.saddleMate out apart marked)
      (fun p q => ∃ u, p = inl u ∧ q = inr u)
      (some (inr (inl (DotSides.curl.markDart out marked
        ((⟨(0 : Fin 1), disoriented⟩, false), true)).1))) x)
    (hy : IsStateSurfaceClass (DotSides.curl.saddleMate out apart marked)
      (fun p q => ∃ u, p = inl u ∧ q = inr u)
      (some (inr (inl (DotSides.curl.markDart out marked
        ((⟨(0 : Fin 1), disoriented⟩, false), false)).1))) y) :
    x ≠ y ∧ ∃ k : ℕ, x ≫ DisCob.ofSurface (DotSides.curl.saddleSurface out marked apart) =
      (gaussianI : GaussianInt) ^ k •
        (y ≫ DisCob.ofSurface (DotSides.curl.saddleSurface out marked apart)) := by
  have h := DotSides.curl.isSeamPairing_saddleMate out apart marked
  rw [(isStateSurfaceClass_target_markDart_iff h (⟨(0 : Fin 1), disoriented⟩, false) true).1 hx,
    (isStateSurfaceClass_target_markDart_iff h (⟨(0 : Fin 1), disoriented⟩, false) false).1 hy]
  exact ⟨curl_sides_ne, exists_curl_sides_eq_pow_smul⟩

end curlSides

/-- The smoothing of a curl along the directions cuts off the circle of the curl: it joins the two
darts of the arc of the curl to each other. -/
theorem kink_oriented_state_cuts (b a : Bool) :
    (crossingSmoothing b (decide ((OrientedTangleDiagram.kink b a).sign ⟨0, Nat.one_pos⟩ ≠ 1))).pair
      (1 : Fin 4) = 2 := by
  cases b <;> cases a <;> decide +kernel

/-- The two crossings of a bigon have opposite signs, so a state smooths both along the directions
only if it smooths them differently, as one of the two target states does. -/
theorem bigon_oriented_state (a c : Bool) (i) :
    decide ((OrientedTangleDiagram.bigon a c).sign (Fin.rev i) ≠ 1) =
      !decide ((OrientedTangleDiagram.bigon a c).sign i ≠ 1) := by
  revert i
  cases a <;> cases c <;> decide +kernel

section maps

variable {R : Type} [CommRing R] {ω : Rˣ} {d : ℕ} {ss : Fin d → List Bool}
  {T : ∀ j, OrientedTangleDiagram (ss j)}

/-- The map that adds a curl has no entry into a resolution of the curl that keeps its circle on
the strand. -/
theorem isKinkMap_entry_eq_zero (b a : Bool)
    {D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, !a] ss) []}
    {m J ν hJ m' J' ν' hJ'}
    {φ : recordComplex R ω (D.composite (withActive (OrientedTangleDiagram.strand a) T)
        (m := m) J ν hJ) ⟶
      recordComplex R ω (D.composite (withActive (OrientedTangleDiagram.kink b a) T)
        (m := m') J' ν' hJ')}
    (hφ : IsKinkMap b a φ) (s t)
    (ht : (crossingSmoothing b
      (holeState (OrientedTangleDiagram.kink b a) T t ⟨0, Nat.one_pos⟩)).pair (1 : Fin 4) ≠ 2) :
    chainEntry φ s t = 0 := by
  rcases hφ s t with ⟨⟨-, hw⟩, -⟩ | ⟨-, hx⟩
  · rw [hw] at ht
    exact absurd (kink_oriented_state_cuts b a) ht
  · exact hx

/-- The two terms do not depend on the names of the pieces, so the maps that add a curl have the
same entries. -/
theorem isKinkMap_unique (b a : Bool)
    {D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, !a] ss) []}
    {m J ν hJ m' J' ν' hJ'}
    {φ ψ : recordComplex R ω (D.composite (withActive (OrientedTangleDiagram.strand a) T)
        (m := m) J ν hJ) ⟶
      recordComplex R ω (D.composite (withActive (OrientedTangleDiagram.kink b a) T)
        (m := m') J' ν' hJ')}
    (hφ : IsKinkMap b a φ) (hψ : IsKinkMap b a ψ) (s t) :
    chainEntry φ s t = chainEntry ψ s t := by
  rcases hφ s t with ⟨hall, hx⟩ | ⟨hno, hx⟩ <;> rcases hψ s t with ⟨hall', hy⟩ | ⟨hno', hy⟩
  · rcases hx with ⟨hneg, hx⟩ | ⟨c, y, z, hc, hy₁, hz₁, hx⟩ <;>
      rcases hy with ⟨hneg', hy⟩ | ⟨c', y', z', hc', hy₂, hz₂, hy⟩
    · exact isStateSurfaceClass_unique hx hy
    · exact absurd hc' (hneg c')
    · exact absurd hc (hneg' c)
    · obtain rfl : c = c' := Subsingleton.elim (α := Fin 1) c c'
      rw [hx, hy, isStateSurfaceClass_unique hy₁ hy₂, isStateSurfaceClass_unique hz₁ hz₂]
  · exact absurd hall hno'
  · exact absurd hall' hno
  · exact hx.trans hy.symm

/-- At `ω ^ 2 = -1` the map that adds a curl has as entry into the resolution along the directions
the one surface of genus zero on which, if the curl is positive, its circle is joined to the
strand. -/
theorem isKinkMap_split_circle (hω : (ω : R) ^ 2 = -1) (b a : Bool)
    {D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, !a] ss) []}
    {m J ν hJ m' J' ν' hJ'}
    {φ : recordComplex R ω (D.composite (withActive (OrientedTangleDiagram.strand a) T)
        (m := m) J ν hJ) ⟶
      recordComplex R ω (D.composite (withActive (OrientedTangleDiagram.kink b a) T)
        (m := m') J' ν' hJ')}
    (hφ : IsKinkMap b a φ) (s t)
    (hst : AgreesOutside (OrientedTangleDiagram.strand a) (OrientedTangleDiagram.kink b a) T s t)
    (hw : ∀ c, holeState (OrientedTangleDiagram.kink b a) T t c =
      decide ((OrientedTangleDiagram.kink b a).sign c ≠ 1)) :
    ∃ h : IsSeamPairing (Diagram.PD.stateMate (actMate D T J ν hJ J' ν' hJ' id (a := s) (a' := t))),
      chainEntry φ s t = DisCob.ofSurface (Diagram.PD.stateSurface h
        (ActJoin D T J ν hJ J' ν' hJ' fun x y => ∃ c, (OrientedTangleDiagram.kink b a).sign c = 1 ∧
          x = inr (inl (c, 0)) ∧ y = inr (inl (c, 1)))) := by
  rcases (isKinkMap_iff_isActEntry D T J ν hJ J' ν' hJ' hω).1 hφ s t with
    ⟨-, k, mate, join, ⟨-, rfl, rfl, rfl⟩, h, hg⟩ | ⟨hno, -⟩
  · exact ⟨h, hg.trans (one_smul R _)⟩
  · exact absurd ⟨hw, rfl, rfl, rfl⟩ (hno hst 1 id _)

/-- The map that adds a bigon has no entry into a smoothing with the same choice at both new
crossings. -/
theorem isBigonMap_entry_eq_zero (a c : Bool)
    {D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, c, !c, !a] ss) []}
    {m J ν hJ m' J' ν' hJ'}
    {φ : recordComplex R ω (D.composite (withActive (OrientedTangleDiagram.parallel a c) T)
        (m := m) J ν hJ) ⟶
      recordComplex R ω (D.composite (withActive (OrientedTangleDiagram.bigon a c) T)
        (m := m') J' ν' hJ')}
    (hφ : IsBigonMap a c φ) (s t) (i)
    (ht : holeState (OrientedTangleDiagram.bigon a c) T t (Fin.rev i) =
      holeState (OrientedTangleDiagram.bigon a c) T t i) :
    chainEntry φ s t = 0 := by
  rcases hφ s t with ⟨⟨-, hw⟩, -⟩ | ⟨-, hx⟩
  · rw [hw i] at ht
    exact absurd ht (by simp)
  · exact hx

/-- The coefficient leaves nothing free: the maps that add a bigon have the same entries, whatever
the ring. -/
theorem isBigonMap_unique (a c : Bool)
    {D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, c, !c, !a] ss) []}
    {m J ν hJ m' J' ν' hJ'}
    {φ ψ : recordComplex R ω (D.composite (withActive (OrientedTangleDiagram.parallel a c) T)
        (m := m) J ν hJ) ⟶
      recordComplex R ω (D.composite (withActive (OrientedTangleDiagram.bigon a c) T)
        (m := m') J' ν' hJ')}
    (hφ : IsBigonMap a c φ) (hψ : IsBigonMap a c ψ) (s t) :
    chainEntry φ s t = chainEntry ψ s t := by
  rcases hφ s t with ⟨hall, y, hy, hx⟩ | ⟨hno, hx⟩ <;>
    rcases hψ s t with ⟨hall', y', hy', hx'⟩ | ⟨hno', hx'⟩
  · rw [hx, hx', isStateSurfaceClass_unique hy hy']
  · exact absurd hall hno'
  · exact absurd hall' hno
  · exact hx.trans hx'.symm

end maps

section everywhere

open OrientedTangleDiagram (strand kink parallel bigon)
open StepSurfaceSanity (isSeamPairing_actMate_iff)

variable {R : Type} [CommRing R] [Subsingleton R] {ω : Rˣ} {d : ℕ} {ss : Fin d → List Bool}
  {T : ∀ j, OrientedTangleDiagram (ss j)}

/-- Over a ring with one element all morphisms between two smoothings are equal. -/
theorem disCob_hom_eq {S S' : DisorientedSmoothing}
    (x y : (DisCob.of S : DisCob R ω) ⟶ DisCob.of S') : x = y :=
  (Module.subsingleton R _).elim x y

/-- **The surfaces of a first move exist in every diagram**, whatever crossings stand outside the
hole: over a ring with one element, where all morphisms are equal, every chain map is one that adds
the curl. -/
theorem isKinkMap_of_subsingleton (b a : Bool)
    {D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, !a] ss) []}
    {m J ν hJ m' J' ν' hJ'}
    (φ : recordComplex R ω (D.composite (withActive (strand a) T) (m := m) J ν hJ) ⟶
      recordComplex R ω (D.composite (withActive (kink b a) T) (m := m') J' ν' hJ')) :
    IsKinkMap b a φ := by
  intro s t
  by_cases h : AgreesOutside (strand a) (kink b a) T s t ∧
      ∀ c, holeState (kink b a) T t c = decide ((kink b a).sign c ≠ 1)
  · have hp := (isSeamPairing_actMate_iff D T J ν hJ J' ν' hJ' (a := s) (a' := t) id).2
      ⟨h.1, by
        rintro (⟨c, k⟩ | ⟨c, k⟩) hc
        exacts [c.elim0, absurd (h.2 c) hc]⟩
    have hx := fun dot => exists_isStateSurfaceClass (R := R) (ω := ω) hp
      (join := ActJoin D T J ν hJ J' ν' hJ' fun _ _ => False) dot
    refine .inl ⟨h, ?_⟩
    by_cases hs : ∀ c, (kink b a).sign c ≠ 1
    · obtain ⟨x, hx⟩ := hx none
      exact .inl ⟨hs, disCob_hom_eq x (chainEntry φ s t) ▸ hx⟩
    · obtain ⟨c, hc⟩ := not_forall_not.1 hs
      obtain ⟨y, hy⟩ := hx (some (inr (inl ((holeCrossing (kink b a) T).symm (inl c), 1))))
      obtain ⟨z, hz⟩ := hx (some (inr (inl ((holeCrossing (kink b a) T).symm (inl c), 0))))
      exact .inr ⟨c, y, z, hc, hy, hz, disCob_hom_eq _ _⟩
  · exact .inr ⟨h, disCob_hom_eq _ _⟩

/-- **The surfaces of a second move exist in every diagram**, likewise. -/
theorem isBigonMap_of_subsingleton (a c : Bool)
    {D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, c, !c, !a] ss) []}
    {m J ν hJ m' J' ν' hJ'}
    (φ : recordComplex R ω (D.composite (withActive (parallel a c) T) (m := m) J ν hJ) ⟶
      recordComplex R ω (D.composite (withActive (bigon a c) T) (m := m') J' ν' hJ')) :
    IsBigonMap a c φ := by
  intro s t
  by_cases h : AgreesOutside (parallel a c) (bigon a c) T s t ∧
      ∀ i, holeState (bigon a c) T t (Fin.rev i) = !holeState (bigon a c) T t i
  · have hp := (isSeamPairing_actMate_iff D T J ν hJ J' ν' hJ' (a := s) (a' := t)
        (Sum.map id fun x => (Fin.rev x.1, !x.2))).2
      ⟨h.1, by
        rintro (⟨i, k⟩ | ⟨i, k⟩) hi
        · exact i.elim0
        · refine ⟨fun e => hi ?_, by simp, rfl⟩
          have e₁ := (h.2 i).symm.trans e
          rw [bigon_oriented_state] at e₁
          exact Bool.not_inj e₁⟩
    obtain ⟨y, hy⟩ := exists_isStateSurfaceClass (R := R) (ω := ω) hp
      (join := ActJoin D T J ν hJ J' ν' hJ' fun _ _ => False) none
    exact .inl ⟨h, y, hy, disCob_hom_eq _ _⟩
  · exact .inr ⟨h, disCob_hom_eq _ _⟩

end everywhere

/-- The two edges of the square of a bigon out of its two mixed states, with their signs, go into
the state with both ones: the coefficient makes their sum zero in all four cases of directions.
Along the directions the coefficient is one, and against them it is one where the negative crossing
comes first and minus one where it comes second. -/
theorem bigonCoeff_square (a c : Bool) (j : Fin 2) :
    let sign (w : Fin 2 → Bool) (j : Fin 2) : ℤ := (-1) ^ (Finset.univ.filter fun i : Fin 2 =>
      j < i ∧ w i ≠ decide ((OrientedTangleDiagram.bigon a c).sign i ≠ 1)).card
    bigonCoeff ℤ a c (fun i : Fin 2 => decide (i ≠ j)) * sign (fun i => decide (i ≠ j)) j +
        bigonCoeff ℤ a c (fun i : Fin 2 => decide (i = j)) * sign (fun i => decide (i = j))
          (Fin.rev j) = 0 ∧
      bigonCoeff ℤ a c (fun i : Fin 2 => decide ((OrientedTangleDiagram.bigon a c).sign i ≠ 1)) =
        1 ∧
      bigonCoeff ℤ a c (fun i : Fin 2 => decide ((OrientedTangleDiagram.bigon a c).sign i = 1)) =
        if (OrientedTangleDiagram.bigon a c).sign (0 : Fin 2) = 1 then -1 else 1 := by
  have h : ∀ w : Fin 2 → Bool, bigonCoeff ℤ a c w =
      if (OrientedTangleDiagram.bigon a c).sign (0 : Fin 2) = 1 ∧
        ∀ i : Fin 2, w i ≠ decide ((OrientedTangleDiagram.bigon a c).sign i ≠ 1) then -1 else 1 :=
    fun w => bigonCoeff_eq_ite a c w
  erw [h, h, h, h]
  revert j
  cases a <;> cases c <;> decide +kernel

/-- The price of the dot on the strand undoes the slide of that dot over the seam: for the fringe
away from the circle it comes back from the side of the fringe, for the fringe at the circle it
goes there.  At `ω = i` it is `-1`, so that the two terms add up, and at `ω = 3` modulo seven the
two prices differ. -/
theorem kinkDotCoeff_values :
    (∀ (R : Type) [CommRing R] (ω : Rˣ), kinkDotCoeff R ω false * ((ω⁻¹ : Rˣ) : R) ^ 2 = 1 ∧
      kinkDotCoeff R ω true * (ω : R) ^ 2 = 1) ∧
    (∀ a, kinkDotCoeff GaussianInt gaussianI a = -1) ∧
    kinkDotCoeff (ZMod 7) (ZMod.unitOfCoprime 3 (by decide)) false = 2 := by
  refine ⟨fun R _ ω => ⟨?_, ?_⟩, fun a => kinkDotCoeff_eq_neg_one (by decide) a, ?_⟩
  · rw [kinkDotCoeff, if_neg Bool.false_ne_true, ← mul_pow, ω.mul_inv, one_pow]
  · rw [kinkDotCoeff, if_pos rfl, ← mul_pow, ω.inv_mul, one_pow]
  · rw [kinkDotCoeff, if_neg Bool.false_ne_true, ZMod.coe_unitOfCoprime]
    decide

open LocalPicture in
/-- A circle cut off bounds a disc that meets the strand's side in a small seam, the fringe pointing
to the disc exactly if `a`: there the dot on the disc less a multiple of the dot outside vanishes
by the local relations exactly if the multiple is the price. -/
theorem kinkDotCoeff_slide (R : Type) [CommRing R] (ω : Rˣ) (a : Bool) (k : R) :
    Finsupp.single ((seamDisc a).withDots fun r : Bool => if r then 1 else 0) 1 -
        Finsupp.single ((seamDisc a).withDots fun r : Bool => if r then 0 else 1) k ∈
      Submodule.span R {x | (⟨DisorientedSmoothing.ofCircles Unit, x⟩ : LocalCombination R) ∈
        localRelations R ω} ↔ k = kinkDotCoeff R ω a := by
  classical
  refine ⟨fun h => ?_, fun h => ?_⟩
  · let d₀ : (DisorientedSmoothing.ofCircles Unit).Circle → ℕ := fun _ => 0
    have hz : Submodule.span R {x | (⟨DisorientedSmoothing.ofCircles Unit, x⟩ :
        LocalCombination R) ∈ localRelations R ω} ≤
        LinearMap.ker (Finsupp.linearCombination R (CategoryTest.value ω d₀)) :=
      Submodule.span_le.2 fun x hx => LinearMap.mem_ker.2
        ((Finsupp.linearCombination_apply R x).trans
          (CategoryTest.localRelations_evaluate (ω := ω) hx d₀))
    have hv := LinearMap.mem_ker.1 (hz h)
    rw [map_sub, Finsupp.linearCombination_single, Finsupp.linearCombination_single] at hv
    erw [CategoryTest.value_seamDisc, CategoryTest.value_seamDisc] at hv
    have e := sub_eq_zero.1 hv
    cases a <;> simp [d₀, kinkDotCoeff] at e ⊢
    · calc k = k * (((ω⁻¹ : Rˣ) : R) * (ω : R)) := by simp
        _ = (ω : R) * ω := by rw [← mul_assoc, ← e]
        _ = (ω : R) ^ 2 := (pow_two _).symm
    · calc k = k * ((ω : R) * ((ω⁻¹ : Rˣ) : R)) := by simp
        _ = ((ω⁻¹ : Rˣ) : R) * ((ω⁻¹ : Rˣ) : R) := by rw [← mul_assoc, ← e]
        _ = ((ω⁻¹ : Rˣ) : R) ^ 2 := (pow_two _).symm
  · subst h
    cases a
    · have h1 : (ω : R) ^ 2 * ((ω⁻¹ : Rˣ) : R) ^ 2 = 1 := by rw [← mul_pow, ω.mul_inv, one_pow]
      have hr := Submodule.smul_mem (Submodule.span R
        {x | (⟨DisorientedSmoothing.ofCircles Unit, x⟩ : LocalCombination R) ∈ localRelations R ω})
        (-(ω : R) ^ 2) (Submodule.subset_span (show
          Finsupp.single ((seamDisc false).withDots fun r : Bool => if r then 0 else 1) 1 -
            Finsupp.single ((seamDisc false).withDots fun r : Bool => if r then 1 else 0)
              (((ω⁻¹ : Rˣ) : R) ^ 2) ∈ {x | (⟨DisorientedSmoothing.ofCircles Unit, x⟩ :
                LocalCombination R) ∈ localRelations R ω} by simp [localRelations]))
      simp only [smul_sub, Finsupp.smul_single', mul_one, neg_mul, h1, Finsupp.single_neg,
        neg_sub_neg] at hr
      exact hr
    · exact Submodule.subset_span (by simp [localRelations, kinkDotCoeff])

open LocalPicture in
/-- A map that adds a curl lands only where the circle is cut off, and there the price of the dot
on the strand is forced by the seam relation. -/
theorem isKinkMap_support_and_price :
    (∀ {R : Type} [CommRing R] {ω : Rˣ} {d : ℕ} {ss : Fin d → List Bool}
        {T : ∀ j, OrientedTangleDiagram (ss j)} (b a : Bool)
        {D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, !a] ss) []}
        {m J ν hJ m' J' ν' hJ'}
        {φ : recordComplex R ω (D.composite (withActive (OrientedTangleDiagram.strand a) T)
            (m := m) J ν hJ) ⟶
          recordComplex R ω (D.composite (withActive (OrientedTangleDiagram.kink b a) T)
            (m := m') J' ν' hJ')},
        IsKinkMap b a φ → ∀ s t, (crossingSmoothing b
          (holeState (OrientedTangleDiagram.kink b a) T t ⟨0, Nat.one_pos⟩)).pair (1 : Fin 4) ≠ 2 →
          chainEntry φ s t = 0) ∧
      ∀ (R : Type) [CommRing R] (ω : Rˣ) (a : Bool) (k : R),
        Finsupp.single ((seamDisc a).withDots fun r : Bool => if r then 1 else 0) 1 -
            Finsupp.single ((seamDisc a).withDots fun r : Bool => if r then 0 else 1) k ∈
          Submodule.span R {x | (⟨DisorientedSmoothing.ofCircles Unit, x⟩ : LocalCombination R) ∈
            localRelations R ω} ↔ k = kinkDotCoeff R ω a :=
  ⟨fun b a _ _ _ _ _ _ _ _ _ _ h s t ht => isKinkMap_entry_eq_zero b a h s t ht,
    kinkDotCoeff_slide⟩

/-- A map that adds a bigon lands only where its two crossings differ, with coefficient one along
the directions and, against them, minus one exactly if the positive crossing comes first. -/
theorem isBigonMap_support_and_signs :
    (∀ {R : Type} [CommRing R] {ω : Rˣ} {d : ℕ} {ss : Fin d → List Bool}
        {T : ∀ j, OrientedTangleDiagram (ss j)} (a c : Bool)
        {D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, c, !c, !a] ss) []}
        {m J ν hJ m' J' ν' hJ'}
        {φ : recordComplex R ω (D.composite (withActive (OrientedTangleDiagram.parallel a c) T)
            (m := m) J ν hJ) ⟶
          recordComplex R ω (D.composite (withActive (OrientedTangleDiagram.bigon a c) T)
            (m := m') J' ν' hJ')},
        IsBigonMap a c φ → ∀ s t i, holeState (OrientedTangleDiagram.bigon a c) T t (Fin.rev i) =
          holeState (OrientedTangleDiagram.bigon a c) T t i → chainEntry φ s t = 0) ∧
      ∀ a c : Bool,
        bigonCoeff ℤ a c (fun i : Fin 2 => decide ((OrientedTangleDiagram.bigon a c).sign i ≠ 1)) =
            1 ∧
          bigonCoeff ℤ a c (fun i : Fin 2 => decide ((OrientedTangleDiagram.bigon a c).sign i = 1))
            = if (OrientedTangleDiagram.bigon a c).sign (0 : Fin 2) = 1 then -1 else 1 :=
  ⟨fun a c _ _ _ _ _ _ _ _ _ _ h s t i ht => isBigonMap_entry_eq_zero a c h s t i ht,
    fun a c => (bigonCoeff_square a c 0).2⟩

section ordering

variable {R : Type} [CommRing R] {d : ℕ} {ss : Fin d → List Bool}

/-- A crossing in the hole is resolved in the disoriented way in a composite exactly if its state differs from the resolution along the directions there. -/
theorem isDisoriented_holeCrossing {s₀ : List Bool} {L : OrientedTangleDiagram s₀}
    {T : ∀ j, OrientedTangleDiagram (ss j)}
    (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) [])
    {m : ℕ} (J : D.PieceRegion (withActive L T) → Fin m)
    (ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T))
    (hJ : D.IsRegionGluing (withActive L T) J)
    (t : Fin (D.composite (withActive L T) J ν hJ).numCrossings → Bool) (c : Fin L.numCrossings) :
    IsDisoriented (D.composite (withActive L T) J ν hJ) t ((holeCrossing L T).symm (inl c)) ↔
      holeState L T t c ≠ decide (L.sign c ≠ 1) := by
  refine (StepEntrySanity.isDisoriented_iff (D.composite (withActive L T) J ν hJ) t _).trans ?_
  have key : finSigmaFinEquiv.symm ((holeCrossing L T).symm (inl c)) =
      (⟨0, c⟩ : Σ j, Fin (withActive L T j).numCrossings) :=
    finSigmaFinEquiv.symm_apply_apply _
  simp only [OrientedPlanarArcCode.composite, Sum.elim_inr]
  rw [key]
  show (holeState L T t c ≠ ((L.start (inr ⟨c, (0 : Fin 4)⟩) == L.start (inr ⟨c, (1 : Fin 4)⟩)) == L.oddOver c)) ↔ _
  have : decide (L.sign c ≠ 1) =
      ((L.start (inr ⟨c, (0 : Fin 4)⟩) == L.start (inr ⟨c, (1 : Fin 4)⟩)) == L.oddOver c) := by
    unfold OrientedTangleDiagram.sign
    cases L.start (inr ⟨c, (0 : Fin 4)⟩) <;> cases L.start (inr ⟨c, (1 : Fin 4)⟩) <;>
      cases L.oddOver c <;> decide
  rw [this]

open OrientedTangleDiagram (bigon parallel) in
/-- For two strands of one direction the picture numbers the positive crossing first.  In every
diagram, after a renumbering that exchanges the two crossings, so that the negative one comes first
as in the source, the coefficient of the map is one in both states. -/
theorem isBigonMap_negative_first {ω : Rˣ} {T : ∀ j, OrientedTangleDiagram (ss j)} (a : Bool)
    {D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, a, !a, !a] ss) []}
    {m J ν hJ m' J' ν' hJ'}
    {φ : recordComplex R ω (D.composite (withActive (parallel a a) T) (m := m) J ν hJ) ⟶
      recordComplex R ω (D.composite (withActive (bigon a a) T) (m := m') J' ν' hJ')}
    (hφ : IsBigonMap a a φ) {Y : OrientedTangleDiagram []}
    (e : Fin (D.composite (withActive (bigon a a) T) J' ν' hJ').numCrossings ≃ Fin Y.numCrossings)
    (he : ∀ u v, u < v → (e v < e u ↔ u = (holeCrossing (bigon a a) T).symm (inl (0 : Fin 2)) ∧
      v = (holeCrossing (bigon a a) T).symm (inl (1 : Fin 2)))) (s t)
    (hst : AgreesOutside (parallel a a) (bigon a a) T s t)
    (hw : ∀ i, holeState (bigon a a) T t (Fin.rev i) = !holeState (bigon a a) T t i) :
    ∃ y, IsStateSurfaceClass (R := R) (ω := ω)
        (actMate D T J ν hJ J' ν' hJ' (Sum.map id fun x => (Fin.rev x.1, !x.2)) (a := s) (a' := t))
        (ActJoin D T J ν hJ J' ν' hJ' fun _ _ => False) none y ∧
      (relabelSign e t : R) • chainEntry φ s t = y := by
  rcases hφ s t with ⟨-, y, hy, hx⟩ | ⟨hno, -⟩
  · refine ⟨y, hy, ?_⟩
    have hlt : (holeCrossing (bigon a a) T).symm (inl (0 : Fin 2)) <
        (holeCrossing (bigon a a) T).symm (inl (1 : Fin 2)) := by
      show finSigmaFinEquiv (⟨0, (0 : Fin 2)⟩ : Σ j, Fin (withActive (bigon a a) T j).numCrossings) <
        finSigmaFinEquiv (⟨0, (1 : Fin 2)⟩ : Σ j, Fin (withActive (bigon a a) T j).numCrossings)
      simp [Fin.lt_def, finSigmaFinEquiv_apply]
    have hsign : ∀ a : Bool, (bigon a a).sign ⟨0, Nat.two_pos⟩ = 1 := by decide +kernel
    have h0 := isDisoriented_holeCrossing (L := bigon a a) D J' ν' hJ' t (0 : Fin 2)
    have h1 := isDisoriented_holeCrossing (L := bigon a a) D J' ν' hJ' t (1 : Fin 2)
    rw [hx, smul_smul, StepEntrySanity.relabelSign_switch e t _ _ he hlt]
    have hall : (∀ i, holeState (bigon a a) T t i ≠ decide ((bigon a a).sign i ≠ 1)) ↔
        holeState (bigon a a) T t (0 : Fin 2) ≠ decide ((bigon a a).sign (0 : Fin 2) ≠ 1) ∧
        holeState (bigon a a) T t (1 : Fin 2) ≠ decide ((bigon a a).sign (1 : Fin 2) ≠ 1) :=
      Fin.forall_fin_two
    simp only [bigonCoeff_eq_ite]
    by_cases h : (∀ i, holeState (bigon a a) T t i ≠ decide ((bigon a a).sign i ≠ 1))
    · erw [if_pos (⟨h0.2 (hall.1 h).1, h1.2 (hall.1 h).2⟩ : _ ∧ _)]
      rw [if_pos ⟨hsign a, h⟩]
      simp
    · erw [if_neg fun k => h (hall.2 ⟨h0.1 k.1, h1.1 k.2⟩)]
      rw [if_neg fun k => h k.2]
      simp
  · exact absurd ⟨hst, hw⟩ hno

/-- The coefficient is the sign of the map that reorders the crossings of the bigon so that the
negative one comes first, in the state of each crossing resolved along the directions or against
them. -/
theorem bigonCoeff_eq_reordering (a c : Bool) (e : Equiv.Perm (Fin 2))
    (he : (OrientedTangleDiagram.bigon a c).sign (e.symm 0 : Fin 2) = -1) (w : Fin 2 → Bool)
    (hw : w 1 = !w 0) :
    bigonCoeff ℤ a c w = cubeInvSign inferInstance (LinearOrder.lift' e e.injective)
      fun i : Fin 2 => decide (w i ≠ decide ((OrientedTangleDiagram.bigon a c).sign i ≠ 1)) := by
  have key : ∀ (a c : Bool) (e : Equiv.Perm (Fin 2)),
      (OrientedTangleDiagram.bigon a c).sign (e.symm 0 : Fin 2) = -1 → ∀ w : Fin 2 → Bool,
      w 1 = !w 0 → bigonCoeff ℤ a c w = (-1) ^ (Finset.univ.filter fun p : Fin 2 × Fin 2 =>
        w p.1 ≠ decide ((OrientedTangleDiagram.bigon a c).sign p.1 ≠ 1) ∧
          w p.2 ≠ decide ((OrientedTangleDiagram.bigon a c).sign p.2 ≠ 1) ∧
          p.1 < p.2 ∧ e p.2 < e p.1).card := by
    intro a c e he w hw
    erw [bigonCoeff_eq_ite]
    revert a c e w
    decide +kernel
  rw [key a c e he w hw, cubeInvSign, cubeInv, ← Set.ncard_coe_finset]
  congr 2
  ext p
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, decide_eq_true_eq]
  rfl

/-- For strands of opposite directions the negative crossing comes first and both coefficients are
one; for strands of one direction the positive comes first and the two coefficients are those of
the exchange, `1` along the directions and `-1` against them. -/
theorem bigonCoeff_numbering (a c : Bool) :
    ((OrientedTangleDiagram.bigon a c).sign (0 : Fin 2) = -1 ↔ a ≠ c) ∧
      ∀ w : Fin 2 → Bool, a ≠ c → bigonCoeff ℤ a c w = 1 := by
  have h : ∀ a c : Bool, ((OrientedTangleDiagram.bigon a c).sign (0 : Fin 2) = -1 ↔ a ≠ c) := by
    intro a c
    cases a <;> cases c <;> decide +kernel
  exact ⟨h a c, fun w hac => (bigonCoeff_eq_ite a c w).trans
    (if_neg fun k => absurd (k.1.symm.trans ((h a c).2 hac)) (by decide))⟩

end ordering

section curl

open MovieSanity

variable (R : Type) [CommRing R] (ω : Rˣ)

set_option synthInstance.maxSize 16384 in
/-- Over every ring and for every `ω` the negative curl on a circle has a map: the disc beside
the strand in the resolution that cuts the circle off. -/
theorem exists_isKinkMap :
    ∃ (D : OrientedPlanarArcCode (Fin (0 + 1))
        (withActiveString [false, !false] fun i : Fin 0 => i.elim0) [])
      (T : ∀ j : Fin 0, OrientedTangleDiagram ((fun i : Fin 0 => i.elim0) j))
      (m : ℕ) (J : D.PieceRegion (withActive (OrientedTangleDiagram.strand false) T) → Fin m)
      (ν : Fin (Fintype.card (D.SeamLoop (withActive (OrientedTangleDiagram.strand false) T))) ≃
        D.SeamLoop (withActive (OrientedTangleDiagram.strand false) T))
      (hJ : D.IsRegionGluing (withActive (OrientedTangleDiagram.strand false) T) J)
      (m' : ℕ) (J' : D.PieceRegion (withActive (OrientedTangleDiagram.kink true false) T) → Fin m')
      (ν' : Fin (Fintype.card (D.SeamLoop (withActive (OrientedTangleDiagram.kink true false) T))) ≃
        D.SeamLoop (withActive (OrientedTangleDiagram.kink true false) T))
      (hJ' : D.IsRegionGluing (withActive (OrientedTangleDiagram.kink true false) T) J')
      (φ : recordComplex R ω
          (D.composite (withActive (OrientedTangleDiagram.strand false) T) J ν hJ) ⟶
        recordComplex R ω
          (D.composite (withActive (OrientedTangleDiagram.kink true false) T) J' ν' hJ')),
      IsKinkMap true false φ := by
  have hX : ∀ s, (loopStrand false).frame.toCode.1.stateHeight (loopStrand false).frame.toCode.2 s
      = 0 := fun s => Finset.sum_eq_zero fun c _ => (Fin.elim0 (Fin.cast (by decide +kernel) c))
  have hY : ∀ t, (loopKink true false).frame.toCode.1.stateHeight
      (loopKink true false).frame.toCode.2 t ≤ 0 := by decide +kernel
  let allowedAt (a' : Fin (loopKink true false).frame.numCrossings → Bool) : Prop :=
    ∀ c, a' c = true
  have hmark : ∀ {a a'}, allowedAt a' → IsEmpty (EndMark
      ((loopStrand false).frame.toCode.1.disorientedSmoothing (loopStrand false).frame.toCode.2 a)
      ((loopKink true false).frame.toCode.1.disorientedSmoothing
        (loopKink true false).frame.toCode.2 a')) := by
    intro a a' ha
    have hk : ∀ a' : Fin (loopKink true false).frame.numCrossings → Bool, (∀ c, a' c = true) →
        ∀ c, ¬ IsDisoriented (loopKink true false).frame a' c := by decide +kernel
    exact ⟨fun m => m.elim
      (Sum.elim (fun x => Fin.elim0 (Fin.cast (by decide +kernel) x.1))
        fun x => Fin.elim0 (Fin.cast (by decide +kernel) x.1))
      (Sum.elim (fun x => hk a' ha x.1 x.2) fun x => hk a' ha x.1 x.2)⟩
  let F (a : Fin (loopStrand false).frame.numCrossings → Bool)
      (a' : Fin (loopKink true false).frame.numCrossings → Bool) :
      stateObject R ω (loopStrand false).frame a ⟶
        stateObject R ω (loopKink true false).frame a' :=
    if ha : ∀ c, a' c = true then
      DisCob.ofSurface (Diagram.PD.stateSurface
        (⟨fun m => (hmark ha).elim m, fun m => (hmark ha).elim m⟩ : IsSeamPairing
          (Diagram.PD.stateMate (actMate (loop false) noPieces (loopStrand false).region
            (loopStrand false).seam (loopStrand false).isRegionGluing (loopKink true false).region
            (loopKink true false).seam (loopKink true false).isRegionGluing id (a := a) (a' := a'))))
        (ActJoin (loop false) noPieces (loopStrand false).region (loopStrand false).seam
          (loopStrand false).isRegionGluing (loopKink true false).region (loopKink true false).seam
          (loopKink true false).isRegionGluing fun _ _ => False))
    else 0
  refine ⟨loop false, noPieces, _, (loopStrand false).region, (loopStrand false).seam,
    (loopStrand false).isRegionGluing, _, (loopKink true false).region, (loopKink true false).seam,
    (loopKink true false).isRegionGluing,
    { f := fun r s s' => F s.1 s'.1, comm' := fun r r' hrr => ?_ },
    fun a a' => ?_⟩
  · ext s s'
    have e₁ : r = 0 := s.2.symm.trans (hX s.1)
    have e₂ : r' ≤ 0 := le_of_eq_of_le s'.2.symm (hY s'.1)
    simp only [ComplexShape.up_Rel] at hrr
    omega
  · have hneg : ∀ c, decide ((OrientedTangleDiagram.kink true false).sign c ≠ 1) = true := by
      decide +kernel
    have hone : Subsingleton (Fin (loopKink true false).frame.numCrossings) :=
      Fintype.card_le_one_iff_subsingleton.1 (by decide +kernel)
    have hhole : ∀ t : Fin (loopKink true false).frame.numCrossings → Bool,
        (∀ c, holeState (OrientedTangleDiagram.kink true false) noPieces t c =
          decide ((OrientedTangleDiagram.kink true false).sign c ≠ 1)) ↔ ∀ c, t c = true :=
      fun t => ⟨fun h c => (congrArg t (Subsingleton.elim c _)).trans
        ((h ⟨0, Nat.one_pos⟩).trans (hneg _)), fun h c => (h _).trans (hneg c).symm⟩
    by_cases ha : allowedAt a'
    · have hh := (by decide +kernel : ∀ t : (loopKink true false).frame.toCode.1.State,
        (∀ c, t c = true) → (loopKink true false).frame.toCode.1.stateHeight
          (loopKink true false).frame.toCode.2 t = 0) a' ha
      refine .inl ⟨⟨fun z => z.1.elim0, (hhole a').2 ha⟩, .inl ⟨by decide +kernel,
        ⟨fun m => (hmark ha).elim m, fun m => (hmark ha).elim m⟩, ?_⟩⟩
      unfold chainEntry
      exact (dif_pos (hh.trans (hX a).symm)).trans (dif_pos ha)
    · refine .inr ⟨fun hk => ha ((hhole a').1 hk.2), ?_⟩
      unfold chainEntry
      by_cases hh : (loopKink true false).frame.toCode.1.stateHeight
          (loopKink true false).frame.toCode.2 a' =
        (loopStrand false).frame.toCode.1.stateHeight (loopStrand false).frame.toCode.2 a
      · exact (dif_pos hh).trans (dif_neg ha)
      · exact dif_neg hh

end curl




section lemmaA3

open MovieSanity

/-- Chain maps into or out of a fixed pair of complexes with the same entries are equal. -/
theorem eq_of_chainEntry {R : Type} [CommRing R] {ω : Rˣ} {X Y : OrientedTangleDiagram []}
    {φ ψ : recordComplex R ω X ⟶ recordComplex R ω Y}
    (h : ∀ s t, chainEntry φ s t = chainEntry ψ s t) : φ = ψ := by
  refine HomologicalComplex.hom_ext _ _ fun r => funext fun ⟨a, ha⟩ => funext fun ⟨a', ha'⟩ => ?_
  subst ha
  refine Eq.trans ?_ ((h a a').trans ?_)
  · exact (dif_pos (α := stateObject R ω X a ⟶ stateObject R ω Y a')
      (t := fun hr => φ.f _ ⟨a, rfl⟩ ⟨a', hr⟩) ha').symm
  · exact dif_pos (α := stateObject R ω X a ⟶ stateObject R ω Y a')
      (t := fun hr => ψ.f _ ⟨a, rfl⟩ ⟨a', hr⟩) ha'

open scoped Classical in
/-- **Over every ring and for every `ω` the positive curl on a circle has a map**, whichever way
the circle runs: for `dir` the fringe points to the circle cut off and the price is `ω⁻²`, else it
points away and the price is `ω²`. -/
theorem exists_isKinkMap_positive (dir : Bool) (R : Type) [CommRing R] (ω : Rˣ) :
    ∃ (D : OrientedPlanarArcCode (Fin (0 + 1))
        (withActiveString [dir, !dir] fun i : Fin 0 => i.elim0) [])
      (T : ∀ j : Fin 0, OrientedTangleDiagram ((fun i : Fin 0 => i.elim0) j))
      (m : ℕ) (J : D.PieceRegion (withActive (OrientedTangleDiagram.strand dir) T) → Fin m)
      (ν : Fin (Fintype.card (D.SeamLoop (withActive (OrientedTangleDiagram.strand dir) T))) ≃
        D.SeamLoop (withActive (OrientedTangleDiagram.strand dir) T))
      (hJ : D.IsRegionGluing (withActive (OrientedTangleDiagram.strand dir) T) J)
      (m' : ℕ) (J' : D.PieceRegion (withActive (OrientedTangleDiagram.kink false dir) T) → Fin m')
      (ν' : Fin (Fintype.card (D.SeamLoop (withActive (OrientedTangleDiagram.kink false dir) T))) ≃
        D.SeamLoop (withActive (OrientedTangleDiagram.kink false dir) T))
      (hJ' : D.IsRegionGluing (withActive (OrientedTangleDiagram.kink false dir) T) J')
      (φ : recordComplex R ω
          (D.composite (withActive (OrientedTangleDiagram.strand dir) T) J ν hJ) ⟶
        recordComplex R ω
          (D.composite (withActive (OrientedTangleDiagram.kink false dir) T) J' ν' hJ')),
      IsKinkMap false dir φ :=
  let ⟨e, he⟩ := PositiveCurl.exists_isKinkMap dir R ω
  ⟨loop dir, noPieces, _, (loopStrand dir).region, (loopStrand dir).seam,
    (loopStrand dir).isRegionGluing, _, (loopKink false dir).region, (loopKink false dir).seam,
    (loopKink false dir).isRegionGluing, e.hom, he⟩

/-- **Lemma A.3 on a closed strand, the positive curl**: over every ring and for every `ω` a map
that adds a positive curl to a circle exists and every such map is a homotopy equivalence, for
both directions of the circle. -/
theorem isKinkMap_positive_homotopyEquiv (dir : Bool) (R : Type) [CommRing R] (ω : Rˣ) :
    ∃ e : HomotopyEquiv (recordComplex R ω (loopStrand dir).frame)
        (recordComplex R ω (loopKink false dir).frame),
      ∀ φ, IsKinkMap (D := loop dir) (T := noPieces) (J := (loopStrand dir).region)
          (ν := (loopStrand dir).seam) (hJ := (loopStrand dir).isRegionGluing)
          (J' := (loopKink false dir).region) (ν' := (loopKink false dir).seam)
          (hJ' := (loopKink false dir).isRegionGluing) false dir φ ↔ φ = e.hom :=
  let ⟨e, he⟩ := PositiveCurl.exists_isKinkMap dir R ω
  ⟨e, fun φ => ⟨fun h => eq_of_chainEntry fun s t => isKinkMap_unique false dir h he s t,
    fun h => h ▸ he⟩⟩

/-- **Lemma A.3 on a closed strand, the negative curl**: the one map that adds it is a homotopy
equivalence, the inverse of one that removes it. -/
theorem isKinkMap_negative_homotopyEquiv (R : Type) [CommRing R] (ω : Rˣ) :
    ∃ e : HomotopyEquiv (recordComplex R ω (loopStrand false).frame)
        (recordComplex R ω (loopKink true false).frame),
      ∀ φ, IsKinkMap (D := loop false) (T := noPieces) (J := (loopStrand false).region)
          (ν := (loopStrand false).seam) (hJ := (loopStrand false).isRegionGluing)
          (J' := (loopKink true false).region) (ν' := (loopKink true false).seam)
          (hJ' := (loopKink true false).isRegionGluing) true false φ ↔ φ = e.hom :=
  let ⟨e, he⟩ := CurlRemoval.exists_homotopyEquiv R ω
  ⟨e.symm, fun φ => ⟨fun h => eq_of_chainEntry fun s t => isKinkMap_unique true false h he s t,
    fun h => h ▸ he⟩⟩

end lemmaA3

section bigonRing

open MovieSanity

/-- A second move on the closed bigon has a map: coefficient one into both smoothings into which
it goes, the two composites with the saddles into the state of height one being one surface with
opposite signs. -/
theorem exists_isBigonMap :
    ∃ (D : OrientedPlanarArcCode (Fin (0 + 1))
        (withActiveString [true, false, !false, !true] fun i : Fin 0 => i.elim0) [])
      (T : ∀ j : Fin 0, OrientedTangleDiagram ((fun i : Fin 0 => i.elim0) j))
      (m : ℕ) (J : D.PieceRegion (withActive (OrientedTangleDiagram.parallel true false) T) → Fin m)
      (ν : Fin (Fintype.card (D.SeamLoop
          (withActive (OrientedTangleDiagram.parallel true false) T))) ≃
        D.SeamLoop (withActive (OrientedTangleDiagram.parallel true false) T))
      (hJ : D.IsRegionGluing (withActive (OrientedTangleDiagram.parallel true false) T) J)
      (m' : ℕ)
      (J' : D.PieceRegion (withActive (OrientedTangleDiagram.bigon true false) T) → Fin m')
      (ν' : Fin (Fintype.card (D.SeamLoop
          (withActive (OrientedTangleDiagram.bigon true false) T))) ≃
        D.SeamLoop (withActive (OrientedTangleDiagram.bigon true false) T))
      (hJ' : D.IsRegionGluing (withActive (OrientedTangleDiagram.bigon true false) T) J')
      (φ : recordComplex GaussianInt gaussianI
          (D.composite (withActive (OrientedTangleDiagram.parallel true false) T) J ν hJ) ⟶
        recordComplex GaussianInt gaussianI
          (D.composite (withActive (OrientedTangleDiagram.bigon true false) T) J' ν' hJ')),
      IsBigonMap true false φ :=
  let ⟨e, he⟩ := BigonRing.exists_isBigonMap GaussianInt gaussianI
  ⟨ring true, noPieces, _, flatRing.region, flatRing.seam, flatRing.isRegionGluing, _,
    bigonRing.region, bigonRing.seam, bigonRing.isRegionGluing, e.inv, he⟩

/-- **Lemma A.4 on a closed bigon of opposite directions**: over every ring and for every `ω` the
one map that adds it is a homotopy equivalence, the inverse of one that removes it. -/
theorem isBigonMap_homotopyEquiv (R : Type) [CommRing R] (ω : Rˣ) :
    ∃ e : HomotopyEquiv (recordComplex R ω flatRing.frame) (recordComplex R ω bigonRing.frame),
      ∀ φ, IsBigonMap (D := ring true) (T := noPieces) (J := flatRing.region) (ν := flatRing.seam)
          (hJ := flatRing.isRegionGluing) (J' := bigonRing.region) (ν' := bigonRing.seam)
          (hJ' := bigonRing.isRegionGluing) true false φ ↔ φ = e.hom :=
  let ⟨e, he⟩ := BigonRing.exists_isBigonMap R ω
  ⟨e.symm, fun φ => ⟨fun h => eq_of_chainEntry fun s t => isBigonMap_unique true false h he s t,
    fun h => h ▸ he⟩⟩

end bigonRing

section bigonBand

open MovieSanity

/-- A second move on two strands of one direction, closed up to two circles, has a map: coefficient
one along the directions and minus one against them, the two composites with the saddles into the
state of height one being one surface with equal signs. -/
theorem exists_isBigonMap_parallel :
    ∃ (D : OrientedPlanarArcCode (Fin (0 + 1))
        (withActiveString [true, true, !true, !true] fun i : Fin 0 => i.elim0) [])
      (T : ∀ j : Fin 0, OrientedTangleDiagram ((fun i : Fin 0 => i.elim0) j))
      (m : ℕ) (J : D.PieceRegion (withActive (OrientedTangleDiagram.parallel true true) T) → Fin m)
      (ν : Fin (Fintype.card (D.SeamLoop
          (withActive (OrientedTangleDiagram.parallel true true) T))) ≃
        D.SeamLoop (withActive (OrientedTangleDiagram.parallel true true) T))
      (hJ : D.IsRegionGluing (withActive (OrientedTangleDiagram.parallel true true) T) J)
      (m' : ℕ)
      (J' : D.PieceRegion (withActive (OrientedTangleDiagram.bigon true true) T) → Fin m')
      (ν' : Fin (Fintype.card (D.SeamLoop
          (withActive (OrientedTangleDiagram.bigon true true) T))) ≃
        D.SeamLoop (withActive (OrientedTangleDiagram.bigon true true) T))
      (hJ' : D.IsRegionGluing (withActive (OrientedTangleDiagram.bigon true true) T) J')
      (φ : recordComplex GaussianInt gaussianI
          (D.composite (withActive (OrientedTangleDiagram.parallel true true) T) J ν hJ) ⟶
        recordComplex GaussianInt gaussianI
          (D.composite (withActive (OrientedTangleDiagram.bigon true true) T) J' ν' hJ')),
      IsBigonMap true true φ :=
  let ⟨e, he⟩ := BandRing.exists_isBigonMap GaussianInt gaussianI
  ⟨stack, noPieces, _, flatBand.region, flatBand.seam, flatBand.isRegionGluing, _,
    bigonBand.region, bigonBand.seam, bigonBand.isRegionGluing, e.inv, he⟩

/-- **Lemma A.4 on a closed bigon of one direction**, the coefficient against the directions being
minus one: over every ring and for every `ω` the one map that adds it is a homotopy equivalence,
the inverse of one that removes it. -/
theorem isBigonMap_parallel_homotopyEquiv (R : Type) [CommRing R] (ω : Rˣ) :
    ∃ e : HomotopyEquiv (recordComplex R ω flatBand.frame) (recordComplex R ω bigonBand.frame),
      ∀ φ, IsBigonMap (D := stack) (T := noPieces) (J := flatBand.region) (ν := flatBand.seam)
          (hJ := flatBand.isRegionGluing) (J' := bigonBand.region) (ν' := bigonBand.seam)
          (hJ' := bigonBand.isRegionGluing) true true φ ↔ φ = e.hom :=
  let ⟨e, he⟩ := BandRing.exists_isBigonMap R ω
  ⟨e.symm, fun φ => ⟨fun h => eq_of_chainEntry fun s t => isBigonMap_unique true true h he s t,
    fun h => h ▸ he⟩⟩

end bigonBand

end ClarkMorrisonWalker.MoveOneTwoSanity
