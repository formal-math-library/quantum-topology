/-
Tests for the chain maps of the elementary steps of movies.
-/
import Canon.FoamCategories.Lasagna.MoveMaps
import Canon.Lemmas.FoamCategories.Lasagna.TestDiscs
import Canon.Lemmas.FoamCategories.Lasagna.ScalarMap
import Canon.Lemmas.FoamCategories.Lasagna.RenumberMap
import Canon.Lemmas.FoamCategories.Lasagna.RoundDisc
import Canon.Lemmas.FoamCategories.Lasagna.IdentityEvent
import Canon.Lemmas.FoamCategories.Lasagna.ThreeCurls
import Canon.Lemmas.FoamCategories.Lasagna.AffineIsotopy
import Canon.Lemmas.FoamCategories.Lasagna.BirthMap
import Canon.Lemmas.FoamCategories.Lasagna.CarriedDiagram
import Canon.Lemmas.FoamCategories.Lasagna.CupMap
import Canon.Lemmas.FoamCategories.Lasagna.DiamondSpan
import Canon.Lemmas.FoamCategories.Lasagna.SphereValue
import Canon.Lemmas.FoamCategories.Lasagna.MovingIsotopy
import Canon.Lemmas.FoamCategories.Lasagna.OwnTraces
import Canon.Lemmas.FoamCategories.Lasagna.SaddleMap
import Canon.Lemmas.FoamCategories.Lasagna.TracingEvent
import Canon.Lemmas.FoamCategories.Lasagna.TurnEvent
import Canon.Lemmas.FoamCategories.Lasagna.EmptyTrace
import Canon.Lemmas.FurtherTheory.FoamCategories.ReidemeisterUnique
import Canon.Lemmas.FloerLinks.Reidemeister.AntiMove
import Canon.Lemmas.FloerLinks.Reidemeister.LatticePicture
import Canon.Lemmas.FloerLinks.Reidemeister.SecondMove
import Canon.Lemmas.FloerLinks.SmallMove.SubdivisionBack
import Canon.Lemmas.FloerLinks.FlatMap.FlatUnique
import Canon.Lemmas.FloerLinks.TraceMatching.MarkedEnds
import Canon.Lemmas.FoamCategories.Reidemeister.ExactFirst
import Canon.Lemmas.FoamCategories.Reidemeister.PassedCrossing
import Canon.Lemmas.FoamCategories.Reidemeister.SecondExact
import Canon.Lemmas.FoamCategories.Reidemeister.StandardCurlMap
import Canon.Lemmas.FoamCategories.Reidemeister.StrandNonzero
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Passage.ThirdMatrixMap
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidWebDimension
import Canon.Lemmas.LinkPoly.FoamEvaluation.EmptyFoam
import Canon.Lemmas.LinkPoly.FoamEvaluation.ExampleDiagrams
import Canon.Lemmas.LinkPoly.FoamEvaluation.ResolutionValues
import Canon.Lemmas.FurtherProofs.LasagnaBraid.Switch
import Canon.Lemmas.FurtherProofs.StagedLoops.StandingMoves
import Mathlib.RingTheory.Polynomial.Vieta
import Canon.FoamCategories.Lasagna.LinkHomology.Sanity
import Canon.LinkPoly.FoamEvaluation.Homology.Sanity

/-!
# Tests for the chain maps of elementary steps

* On the empty diagram the identity is the map of the isotopy that does not move and the map of
  the empty flat piece; the zero map and minus the identity are neither, over any disc: nothing
  lies beside the piece.
* Renumbering two crossings costs a sign exactly when both choices are one, and with it the
  renumbered pair of circles has the map of the isotopy that does not move.
* A coloured circle has no isotopy map and no flat map.
* Linked and unlinked pairs of circles agree outside a disc round all, and differ inside it; no move
  makes one pair of the other, and none takes linked circles apart.
* An arc that crosses itself next to another arc has no shape of a move.
* Every uncoloured diagram has the map of the isotopy that does not move, and a full turn of the
  plane has the same.  Slides, turns and all isotopies through affine maps have maps, from every
  diagram to the one moved along, and so has cutting segments into pieces.
* A strand and a curl of either sign have a map of a first Reidemeister move, which is not zero.
* The birth of a circle is a flat piece of degree `1 - N`, a saddle one of degree `N - 1` that is
  not zero.
* A cup of a square carries a class to one that is not zero, `1 - N` lower in the quantum degree,
  and a cap after it is minus the identity; a cap is onto; a first move keeps each bidegree.
* A square beside the disc has the identity as the map of the empty piece, and the maps of this
  piece are exactly those of the constant isotopy: the walls over it.
* Sliding the square away has no map to the square where it was; pushing it aside has one to the
  square pushed aside, injective on every state space.  A slide has the same map, though it moves
  at all times and no foam is its trace.
* An isotopy with a map carries every resolution onto the matched one.  Lifting the points between
  the strands of a smoothed curl carries the curl onto itself and moves no point of this
  resolution, but it has no map, as it moves the resolution with a thick edge.
* An isotopy that carries one diagram onto another keeps the homological degree of matched
  resolutions; it carries no square onto the square run backwards, nor one onto itself by a slide.
* Cups and identities have the coefficient one.  The coefficients of neck cutting, which decorate
  first moves, are minus those of the product of the `T - xⱼ`, so at `xⱼ = 0` the decoration is
  minus the sum of the `X ^ a Y ^ b` with `a + b = N - 1`.  With them the identity of a square is a
  sum of dotted caps followed by dotted cups.  A positive curl is made by one foam and removed by a
  decorated one, a negative curl the other way.  The map that makes a negative curl is a sum over
  one foam with dots, and at `xⱼ = 0` it has `N - 1` dots and the coefficient minus one.
* In coordinates: a square is born, a saddle cuts a rectangle into two squares, a square is pushed
  aside, a strand gets a curl, and two strands cross twice.
* A move makes or removes at most two crossings; second and third moves keep the layers.
* The map of an isotopy, and that of a flat piece, is unique.
* The map of a first or second move is unique up to homotopy; minus the map of a move is none.  The
  map of every move is an isomorphism on homology that keeps each bidegree, and has an inverse up to
  homotopy that is a map of the move backwards.
* Second moves of parallel and of antiparallel strands have maps, and so have third moves.
* No chain map from a diagram to itself is the map of a move, nor is one that undoes a clasp or
  joins the ends of two strands otherwise.
* Two circles lie in layers exactly if one is above the other; their strands run oppositely where
  they cross.
* Between two strands and both crossings thick the map of the second move is minus the sign of the
  first crossing, backwards this sign, times the map of a foam.  Between antiparallel strands and
  the smoothed bigon it is a cup beside a sheet, backwards a cap.
* The map of the standard third move is the one at `y = 0`: it does not both make and remove a thick
  edge at the crossing that is passed.
* The matrices that the source draws for first, second and third moves are maps of the moves, the
  last ones at `y = 0`.  First moves, and second moves of parallel strands, have no others.
-/

namespace FoamCat.MoveMapsSanity

open GlFoam GlFoam.Witness FloerLinks

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

noncomputable section

variable (N : ℕ)

theorem component_scalarMap (D : DrawnDiagram) (a : ℤ) (r : D.State) :
    (scalarMap N D a).component r r = a • LinearMap.id := by
  rw [GradedChainMap.component, dif_pos rfl]
  ext x
  simp [scalarMap]

/-- The empty diagram is uncoloured and has one resolution, with the empty web. -/
theorem emptyDiagram_facts :
    emptyDiagram.IsUncoloured ∧ ∀ r r' : emptyDiagram.State, r = r' :=
  ⟨fun e => e.elim0, fun _ _ => funext fun c => c.elim0⟩

theorem exists_empty_foam (r : emptyDiagram.State) :
    ∃ W : FoamBetween (emptyDiagram.resolution r) (emptyDiagram.resolution r),
      W.numTriangles = 0 := by
  rw [HomologyTest.emptyDiagram_resolution]
  exact ⟨emptyBetween, rfl⟩

theorem webSupport_empty (r : emptyDiagram.State) :
    webSupport (emptyDiagram.resolution r) = ∅ := by
  rw [HomologyTest.emptyDiagram_resolution]
  exact Set.iUnion_of_empty (ι := Fin 0) _

theorem isUndecorated_of_empty {Γ Γ' : PlaneWeb} (W : FoamBetween Γ Γ')
    (hW : W.numTriangles = 0) : IsUndecorated W := fun f => by
  obtain ⟨t⟩ := f
  exact absurd t.isLt (by omega)

/-- The identity of the empty diagram is the map of the isotopy that does not move. -/
theorem isIsotopyMap_empty :
    IsIsotopyMap PlaneIsotopy.refl (Equiv.refl _) (scalarMap N emptyDiagram 1) := by
  refine IsTracingMap.isIsotopyMap ⟨emptyDiagram_facts.1, emptyDiagram_facts.1,
    carriesDiagram_refl, fun r r' => ?_⟩
  obtain rfl := emptyDiagram_facts.2 r r'
  refine ⟨fun ⟨c, _⟩ => c.elim0, fun _ => ?_⟩
  obtain ⟨W, hW⟩ := exists_empty_foam r
  refine ⟨W, ⟨isUndecorated_of_empty W hW, ?_⟩, ?_⟩
  · rw [webSupport_empty]
    refine Set.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩
    · obtain ⟨t, -⟩ := Set.mem_iUnion.1 hx
      exact absurd t.isLt (by omega)
    · simp at hx
  · rw [component_scalarMap, foamMap_eq_id_of_numTriangles_eq_zero N ℤ
      W hW]
    simp [renumberSign]

/-- A multiple of the identity of the state space of the empty web is the identity only if the
factor is one. -/
theorem scalar_eq_one {Γ : PlaneWeb} (hΓ : Γ = PlaneWeb.empty) {a : ℤ}
    (h : a • (LinearMap.id : StateSpace N ℤ Γ →ₗ[SymPoly N ℤ] StateSpace N ℤ Γ) = LinearMap.id) :
    a = 1 := by
  subst hΓ
  have := congrArg (StateSpace.emptyPairing N ℤ)
    (LinearMap.congr_fun h (StateSpace.foamClass N ℤ emptyBetween))
  rw [LinearMap.smul_apply, LinearMap.id_apply, map_zsmul, StateSpace.emptyPairing_empty] at this
  have h' := congrArg (fun p : SymPoly N ℤ => MvPolynomial.constantCoeff p.1) this
  simpa using h'

/-- Of the multiples of the identity of the empty diagram only the identity is the map of the
isotopy that does not move: neither zero nor minus the identity is. -/
theorem not_isIsotopyMap_scalar {a : ℤ} (ha : a ≠ 1) :
    ¬ IsIsotopyMap PlaneIsotopy.refl (Equiv.refl _) (scalarMap N emptyDiagram a) := by
  rintro ⟨-, -, φ, -, -, -, -, -, h⟩
  let r : emptyDiagram.State := fun c => c.elim0
  obtain ⟨W, ⟨-, hs⟩, hW⟩ := (h r r).2 fun c => c.elim0
  have hr := HomologyTest.emptyDiagram_resolution r
  rw [component_scalarMap, foamMap_eq_id_of_numTriangles_eq_zero N ℤ W
    (numTriangles_eq_zero_of_support ?_)] at hW
  · exact ha (scalar_eq_one N hr (hW.trans (by simp [renumberSign])))
  · rw [hs, webSupport_empty]
    simp

/-- A circle of colour two has no isotopy map. -/
theorem not_isIsotopyMap_coloured (f : GradedChainMap N (circleDiagram 2 two_pos)
    (circleDiagram 2 two_pos) 0) : ¬ IsIsotopyMap PlaneIsotopy.refl (Equiv.refl _) f :=
  fun ⟨_, _, _, _, _, h⟩ => by simpa using h.1 (0 : Fin 3)

/-- Exchanging the two crossings gives the sign minus one where both choices are one, as the
factors are odd, and plus one elsewhere; not renumbering gives no sign. -/
theorem renumberSign_exchange (r : (twoCircles true 1 1 one_pos one_pos).State) :
    ((r (0 : Fin 2) : ℕ) = 1 → (r (1 : Fin 2) : ℕ) = 1 →
        renumberSign (D := twoCircles true 1 1 one_pos one_pos)
          (D' := twoCircles true 1 1 one_pos one_pos) (Equiv.swap (0 : Fin 2) 1) r = -1) ∧
      ((r (0 : Fin 2) : ℕ) = 0 → renumberSign (D := twoCircles true 1 1 one_pos one_pos)
          (D' := twoCircles true 1 1 one_pos one_pos) (Equiv.swap (0 : Fin 2) 1) r = 1) ∧
      ((r (1 : Fin 2) : ℕ) = 0 → renumberSign (D := twoCircles true 1 1 one_pos one_pos)
          (D' := twoCircles true 1 1 one_pos one_pos) (Equiv.swap (0 : Fin 2) 1) r = 1) ∧
      renumberSign (Equiv.refl (Fin (twoCircles true 1 1 one_pos one_pos).numCrossings)) r = 1 := by
  have hs : (Finset.univ.filter fun x : Fin 2 × Fin 2 =>
      x.1 < x.2 ∧ Equiv.swap (0 : Fin 2) 1 x.2 < Equiv.swap (0 : Fin 2) 1 x.1) = {(0, 1)} := by
    decide
  refine ⟨fun h0 h1 => ?_, fun h0 => ?_, fun h1 => ?_, ?_⟩
  · simp only [renumberSign]
    erw [hs, Finset.sum_singleton]
    simp [h0, h1]
  · simp only [renumberSign]
    erw [hs, Finset.sum_singleton]
    simp [h0]
  · simp only [renumberSign]
    erw [hs, Finset.sum_singleton]
    simp [h1]
  · have h0 : (Finset.univ.filter fun x : Fin 2 × Fin 2 =>
        x.1 < x.2 ∧ Equiv.refl (Fin 2) x.2 < Equiv.refl (Fin 2) x.1) = ∅ := by decide
    simp only [renumberSign]
    erw [h0, Finset.sum_empty]
    simp

/-- Exchanging the numbers of the two crossings of a pair of circles has a chain map, with the sign
minus one where both choices are one. -/
theorem exists_isotopyMap_exchange : ∀ N : ℕ,
    ∃ F : GradedChainMap N (twoCircles true 1 1 one_pos one_pos)
        (renumber (twoCircles true 1 1 one_pos one_pos) (Equiv.swap (0 : Fin 2) 1)) 0,
      IsIsotopyMap (D := twoCircles true 1 1 one_pos one_pos)
        (D' := renumber (twoCircles true 1 1 one_pos one_pos) (Equiv.swap (0 : Fin 2) 1))
        PlaneIsotopy.refl (Equiv.swap (0 : Fin 2) 1) F := fun N =>
  (exists_isTracingMap_renumber (D := twoCircles true 1 1 one_pos one_pos)
    (Equiv.swap (0 : Fin 2) 1) (fun e => by
    show (if (e : ℕ) < 5 then 1 else 1) = 1
    simp) N).imp fun _ h => h.isIsotopyMap

/-- The empty piece of surface, with coefficient one and no dots. -/
def emptyPiece : LocalTerm N := (1, ∅, [])

theorem agreeOutside_empty : AgreeOutside emptyDiagram emptyDiagram unitDisc 0 :=
  ⟨strictConvex_roundDisc 0 1, isCompact_roundDisc 0 1, ⟨0, lt_mem_interior (by norm_num)⟩,
    emptyDiagram_facts.1, emptyDiagram_facts.1,
    ⟨le_rfl, fun e => e.elim0, fun c => c.elim0, fun c => c.elim0⟩,
    ⟨le_rfl, fun e => e.elim0, fun c => c.elim0, fun c => c.elim0⟩, rfl, fun c => c.elim0⟩

/-- The identity of the empty diagram is the map of the empty flat piece. -/
theorem isFlatMap_empty :
    IsFlatMap unitDisc (emptyPiece N) (scalarMap N emptyDiagram 1) := by
  refine ⟨0, agreeOutside_empty, rfl, rfl, rfl, rfl, by simp [emptyPiece, LocalTerm.pieces],
    fun r r' => ?_⟩
  obtain rfl := emptyDiagram_facts.2 r r'
  refine ⟨fun h => absurd (fun c => c.elim0) h, fun _ => ?_⟩
  obtain ⟨W, hW⟩ := exists_empty_foam r
  have hno : ∀ t : Fin W.numTriangles, False := fun t => absurd t.isLt (by omega)
  refine ⟨W, ⟨?_, fun t => (hno t).elim, ?_, by simp [emptyPiece, LocalTerm.dots], ?_⟩, ?_⟩
  · exact (Set.eq_empty_iff_forall_notMem.2 fun p hp => Exists.elim hp fun t _ => hno t).symm
  · simp [webSupport_empty]
  · refine ⟨fun k => k.elim0, fun k => k.elim0, fun f => ?_⟩
    rw [isUndecorated_of_empty W hW f, Finset.prod_eq_one fun k _ => k.elim0]
    rfl
  · rw [component_scalarMap, foamMap_eq_id_of_numTriangles_eq_zero N ℤ
      W hW, one_smul]

/-- Of the multiples of the identity of the empty diagram only the identity is the map of the
empty piece, over whatever disc: no closed component lies beside it. -/
theorem not_isFlatMap_scalar {a : ℤ} (ha : a ≠ 1) (U : Set (ℝ × ℝ)) :
    ¬ IsFlatMap U (emptyPiece N) (scalarMap N emptyDiagram a) := by
  rintro ⟨m, -, -, -, -, -, -, h⟩
  let r : emptyDiagram.State := fun c => c.elim0
  obtain ⟨W, ⟨hp, hw, -⟩, hW⟩ := (h r r).2 fun c => c.elim0
  have hr := HomologyTest.emptyDiagram_resolution r
  rw [component_scalarMap, foamMap_eq_id_of_numTriangles_eq_zero N ℤ W] at hW
  · exact ha (scalar_eq_one N hr hW)
  refine Nat.eq_zero_of_not_pos fun hn => ?_
  let t : Fin W.numTriangles := ⟨0, hn⟩
  by_cases ht : ∀ i, (W.vertex t i).1 ∈ U
  · have : ((fun i => W.vertex t (i + 0)), W.thickness (W.toFoam.facet t)) ∈
        (emptyPiece N).pieces := by
      rw [hp]
      exact ⟨t, 0, ht, rfl, rfl⟩
    simp [emptyPiece, LocalTerm.pieces] at this
  · have := hw t (not_forall.1 ht) (subset_convexHull ℝ _ ⟨0, rfl⟩)
    simp [webSupport_empty] at this

/-- A piece with another coefficient, with a dot, or of thickness two is no flat piece. -/
theorem not_isFlatMap_decorated (f : GradedChainMap N emptyDiagram emptyDiagram 0) :
    ¬ IsFlatMap unitDisc ((2, ∅, []) : LocalTerm N) f ∧
      ¬ IsFlatMap unitDisc ((1, ∅, [(((0, 0), 1 / 2), 1)]) : LocalTerm N) f ∧
      ¬ IsFlatMap unitDisc ((1, {(fun _ => ((0, 0), 1 / 2), 2)}, []) : LocalTerm N) f := by
  refine ⟨fun ⟨_, _, _, _, h, _⟩ => ?_, fun ⟨_, _, _, _, _, h, _⟩ => ?_,
    fun ⟨_, _, _, _, _, _, h, _⟩ => ?_⟩
  · have := congrArg (fun p : SymPoly N ℤ => MvPolynomial.constantCoeff p.1) h
    change MvPolynomial.constantCoeff (2 : MvPolynomial (Fin N) ℤ) = _ at this
    norm_num [map_ofNat] at this
  · simp [LocalTerm.dots] at h
  · simpa using h _ rfl

/-- A square of colour two has no flat map, whatever the piece, inside the disc or beside it. -/
theorem not_isFlatMap_coloured : ∀ (N : ℕ) (U : Set (ℝ × ℝ)) (T : LocalTerm N)
    (f : GradedChainMap N (DrawnCurves.diamond true 2 two_pos)
      (DrawnCurves.diamond true 2 two_pos) 0), ¬ IsFlatMap U T f := by
  rintro N U T f ⟨m, h, -⟩
  simpa using h.2.2.2.1 (0 : Fin 4)

/-- **Crossings.**  A move makes or removes at most two crossings, and if it keeps their number this
is at least three. -/
theorem numCrossings_of_isReidemeisterMap : ∀ (N : ℕ) (D D' : DrawnDiagram) (U : Set (ℝ × ℝ))
    (f : GradedChainMap N D D' 0), IsReidemeisterMap U f →
      D'.numCrossings ≤ D.numCrossings + 2 ∧ D.numCrossings ≤ D'.numCrossings + 2 ∧
        (D'.numCrossings = D.numCrossings → 3 ≤ D.numCrossings) := by
  rintro N D D' U f ⟨m, tf, tg, -, -, -, h⟩
  rcases h with ⟨⟨h, h'⟩, -⟩ | ⟨⟨h', h⟩, -⟩ | ⟨⟨h, h', -⟩, -⟩ | ⟨⟨h', h, -⟩, -⟩ |
    ⟨-, -, ⟨h, h', -⟩, -⟩ <;> have := h.1 <;> have := h'.1 <;> omega

/-- **Layers.**  The strands of a second or third move stay in their layers. -/
theorem lieInSameLayers_of_isReidemeisterMap : ∀ (N : ℕ) (D D' : DrawnDiagram) (U : Set (ℝ × ℝ))
    (f : GradedChainMap N D D' 0), IsReidemeisterMap U f →
      D'.numCrossings ≠ D.numCrossings + 1 → D.numCrossings ≠ D'.numCrossings + 1 →
        LieInSameLayers D D' U := by
  rintro N D D' U f ⟨m, tf, tg, -, -, -, h⟩ hn hn'
  rcases h with ⟨⟨h, h'⟩, -⟩ | ⟨⟨h', h⟩, -⟩ | ⟨h, -⟩ |
    ⟨⟨-, -, l, l', hl, hl', he⟩, -⟩ | ⟨_, _, h, -⟩
  · have := h.1
    have := h'.1
    omega
  · have := h.1
    have := h'.1
    omega
  exacts [h.2.2, ⟨l', l, hl', hl, he.symm⟩, h.2.2.1]

theorem inDisc_twoCircles (l : Bool) (e : Fin (twoCircles l 1 1 one_pos one_pos).numEdges) :
    InDisc (twoCircles l 1 1 one_pos one_pos) bigDisc e := by
  constructor <;> fin_cases e <;>
    simp [bigDisc, roundDisc, intPoint, overlapTail, overlapHead] <;> norm_num

/-- **Linked and unlinked circles.**  They fit a disc round all of them, with no crossing outside:
there the two pairs agree, and so do any two states.  Inside they differ, but no chain map from one
to the other is that of a move, in whatever disc. -/
theorem agreeOutside_twoCircles :
    (∀ l, FitsDisc (twoCircles l 1 1 one_pos one_pos) bigDisc 0) ∧
      AgreeOutside (twoCircles true 1 1 one_pos one_pos) (twoCircles false 1 1 one_pos one_pos)
        bigDisc 0 ∧
      (∀ r r' : (twoCircles true 1 1 one_pos one_pos).State, SameOuter
        (twoCircles true 1 1 one_pos one_pos) (twoCircles true 1 1 one_pos one_pos) 0 r r') ∧
      ¬ SameInside (twoCircles true 1 1 one_pos one_pos) (twoCircles false 1 1 one_pos one_pos)
        bigDisc 0 0 ∧
      ∀ (N : ℕ) (U : Set (ℝ × ℝ)) (f : GradedChainMap N (twoCircles true 1 1 one_pos one_pos)
        (twoCircles false 1 1 one_pos one_pos) 0), ¬ IsReidemeisterMap U f := by
  have fits : ∀ l, FitsDisc (twoCircles l 1 1 one_pos one_pos) bigDisc 0 := fun l =>
    ⟨Nat.zero_le _, fun e => .inl (inDisc_twoCircles l e), fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ => ⟨inDisc_twoCircles l _, inDisc_twoCircles l _⟩⟩
  refine ⟨fits, ⟨strictConvex_roundDisc _ _, isCompact_roundDisc _ _, ⟨(4, 3 / 2), ?_⟩, fun e => ?_,
    fun e => ?_, fits true, fits false, ?_, fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩,
    fun _ _ _ _ _ h => absurd h (Nat.not_lt_zero _), fun h => ?_, fun N U f hf => ?_⟩
  · exact lt_mem_interior (by norm_num)
  · show (if (e : ℕ) < 5 then 1 else 1) = 1
    simp
  · show (if (e : ℕ) < 5 then 1 else 1) = 1
    simp
  · ext x
    exact ⟨fun ⟨e, h, _⟩ => absurd (inDisc_twoCircles true e) h,
      fun ⟨e, h, _⟩ => absurd (inDisc_twoCircles false e) h⟩
  · have h1 := (h.2.2 (1 : Fin 2) (1 : Fin 2) (Nat.zero_le _) rfl).1
    simp [intPoint, overlapTail] at h1
  · exact absurd ((numCrossings_of_isReidemeisterMap N _ _ U f hf).2.2 rfl) (by norm_num)

/-- A crossing with its over segment in the disc is one of those inside. -/
theorem le_of_inDisc {D : DrawnDiagram} {U : Set (ℝ × ℝ)} {m : ℕ} (hU : StrictConvex ℝ U)
    (hD : FitsDisc D U m) {c : Fin D.numCrossings} (h : InDisc D U (D.overEdge c)) :
    m ≤ (c : ℕ) := by
  by_contra hlt
  obtain ⟨-, x, hx, -⟩ := D.crosses c
  exact Set.eq_empty_iff_forall_notMem.1 (hD.2.2.1 c (not_le.1 hlt)) x
    ⟨segment_subset_convexHull (by simp [corners]) (by simp [corners])
      (openSegment_subset_segment ℝ _ _ hx),
      hU.openSegment_subset h.1 h.2 (D.tail_ne_head _) hx⟩

theorem sameArc_loop : SameArc threeCurls curlBox (0 : Fin 18) (3 : Fin 18) := by
  have hd : ∀ e e' : Fin 18, e ∈ ([0, 1, 2, 3] : List (Fin 18)) →
      e' ∈ ([0, 1, 2, 3] : List (Fin 18)) → threeCurlsTail e' = threeCurlsHead e →
      DiscNeighbours threeCurls curlBox e e' := by
    have hin : ∀ e : Fin 18, e ∈ ([0, 1, 2, 3] : List (Fin 18)) →
        InDisc threeCurls curlBox e := by
      intro e he
      fin_cases e <;> simp at he <;>
        simp [InDisc, curlBox, intPoint, threeCurlsTail, threeCurlsHead] <;> norm_num
    exact fun e e' he he' h => ⟨hin e he, hin e' he', .inl (congrArg intPoint h)⟩
  exact ((Relation.ReflTransGen.single (hd 0 1 (by decide) (by decide) (by decide))).tail
    (hd 1 2 (by decide) (by decide) (by decide))).tail
    (hd 2 3 (by decide) (by decide) (by decide))

/-- **Arcs that cross themselves.**  Next to another arc there is none in the shape of a move: only
a first move has one. -/
theorem not_isMoveShape_selfCrossing : ¬ IsMoveShape threeCurls curlBox 2 2 1 ∧
    ∀ (N : ℕ) (D D' : DrawnDiagram) (U : Set (ℝ × ℝ)) (f : GradedChainMap N D D' 0),
      IsReidemeisterMap U f → D.numCrossings ≠ D'.numCrossings + 1 →
        ∀ c, InDisc D U (D.overEdge c) → ¬ SameArc D U (D.overEdge c) (D.underEdge c) := by
  refine ⟨fun ⟨_, _, _, h, _⟩ => h le_rfl (2 : Fin 3) le_rfl sameArc_loop, ?_⟩
  rintro N D D' U f ⟨m, tf, tg, hA, -, -, h⟩ hn c hc
  have hm := le_of_inDisc hA.1 hA.2.2.2.2.2.1 hc
  have := c.isLt
  rcases h with ⟨⟨h, -⟩, -⟩ | ⟨⟨h', h⟩, -⟩ | ⟨⟨h, -⟩, -⟩ | ⟨⟨-, h, -⟩, -⟩ | ⟨-, -, ⟨h, -⟩, -⟩
  · have := h.1
    omega
  · have := h.1
    have := h'.1
    omega
  · have := h.1
    omega
  exacts [h.2.2.2.1 le_rfl c hm, h.2.2.2.1 (by norm_num) c hm]

/-- **Layers.**  Two circles that cross twice lie in layers if the first is above the second, at any
heights, constant on each, that say so.  Linked circles do not, and no move takes them apart, in
whatever disc. -/
theorem liesInLayers_twoCircles_iff :
    (∀ (linked : Bool) (h : ℝ × ℝ → ℤ),
      LiesInLayers (twoCircles linked 1 1 one_pos one_pos) Set.univ h ↔ linked = false ∧
        (∀ e e' : Fin 10, ((e : ℕ) < 5 ↔ (e' : ℕ) < 5) →
          h (intPoint (overlapTail e)) = h (intPoint (overlapTail e'))) ∧
        h (intPoint (2, 0)) < h (intPoint (0, 0))) ∧
      ∀ (N : ℕ) (D : DrawnDiagram) (U : Set (ℝ × ℝ))
        (f : GradedChainMap N (twoCircles true 1 1 one_pos one_pos) D 0),
        D.numCrossings = 0 → ¬ IsReidemeisterMap U f := by
  refine ⟨fun linked h => ?_, ?_⟩
  swap
  · rintro N D U f h₀ hf
    obtain ⟨h, -, ⟨hc, hx⟩, -⟩ := lieInSameLayers_of_isReidemeisterMap N _ _ U f hf
      (by rw [h₀]; simp) (by rw [h₀]; simp)
    obtain ⟨m, tf, tg, hA, -, -, hm⟩ := hf
    obtain ⟨hk, hcard, hreach, -⟩ : IsMoveShape (twoCircles true 1 1 one_pos one_pos) U m 2 2 := by
      rcases hm with ⟨⟨hs, hs'⟩, -⟩ | ⟨⟨hs', hs⟩, -⟩ | ⟨⟨hs, hs', -⟩, -⟩ | ⟨⟨-, hs, -⟩, -⟩ |
        ⟨-, -, ⟨hs, hs', -⟩, -⟩
      · exact absurd (hs'.1.symm.trans h₀) (by omega)
      · have h₁ : 2 = m + 1 := hs.1
        have h₂ := hs'.1
        omega
      · exact absurd (hs'.1.symm.trans h₀) (by omega)
      · exact hs
      · exact absurd (hs'.1.symm.trans h₀) (by omega)
    replace hk : 2 = m + 2 := hk
    obtain rfl : m = 0 := by omega
    -- an arc stays on one circle and at one height
    have arc : ∀ {e e' : Fin 10}, SameArc (twoCircles true 1 1 one_pos one_pos) U e e' →
        ((e : ℕ) < 5 ↔ (e' : ℕ) < 5) ∧
          h (intPoint (overlapTail e)) = h (intPoint (overlapTail e')) := by
      have side : ∀ x y : Fin 10, overlapTail y = overlapHead x → ((x : ℕ) < 5 ↔ (y : ℕ) < 5) := by
        decide
      intro e e' he
      induction he with
      | refl => exact ⟨.rfl, rfl⟩
      | @tail x y _ hxy ih =>
        obtain ⟨hx', hy, h' | h'⟩ := hxy
        · exact ⟨ih.1.trans (side _ _ (intPoint_injective h')),
            ih.2.trans ((hc x hx').symm.trans (congrArg h h').symm)⟩
        · exact ⟨ih.1.trans (side _ _ (intPoint_injective h')).symm,
            ih.2.trans ((congrArg h h').trans (hc y hy))⟩
    have inside := hA.2.2.2.2.2.1.2.2.2
    obtain ⟨x, y, -, hxy⟩ := Set.ncard_eq_two.1 hcard
    have enter : ∀ e : Fin 10, InDisc (twoCircles true 1 1 one_pos one_pos) U e →
        ∃ z : Fin 10, ((z : ℕ) = x ∨ (z : ℕ) = y) ∧ ((z : ℕ) < 5 ↔ (e : ℕ) < 5) ∧
          h (intPoint (overlapTail z)) = h (intPoint (overlapTail e)) := fun e he => by
      obtain ⟨z, hz, hze⟩ := hreach e he
      rw [hxy] at hz
      exact ⟨z, hz.imp (congrArg Fin.val) (congrArg Fin.val), arc hze⟩
    obtain ⟨z₀, h₀, s₀, e₀⟩ := enter 0 (inside (0 : Fin 2) (Nat.zero_le _)).1
    obtain ⟨z₅, h₅, s₅, e₅⟩ := enter 5 (inside (0 : Fin 2) (Nat.zero_le _)).2
    obtain ⟨z₈, h₈, s₈, e₈⟩ := enter 8 (inside (1 : Fin 2) (Nat.zero_le _)).1
    obtain ⟨z₂, h₂, s₂, e₂⟩ := enter 2 (inside (1 : Fin 2) (Nat.zero_le _)).2
    have x₀ : h (intPoint (overlapTail 5)) < h (intPoint (overlapTail 0)) :=
      hx (0 : Fin 2) (inside (0 : Fin 2) (Nat.zero_le _)).1
    have x₁ : h (intPoint (overlapTail 2)) < h (intPoint (overlapTail 8)) :=
      hx (1 : Fin 2) (inside (1 : Fin 2) (Nat.zero_le _)).1
    norm_num at s₀ s₅ s₈ s₂
    obtain rfl : z₂ = z₀ := Fin.ext (by omega)
    obtain rfl : z₈ = z₅ := Fin.ext (by omega)
    omega
  constructor
  · rintro ⟨hc, hx⟩
    have next : ∀ e : Fin 10, h (intPoint (overlapHead e)) = h (intPoint (overlapTail e)) :=
      fun e => hc e ⟨trivial, trivial⟩
    have n₀ := next 0
    have n₁ := next 1
    have n₂ := next 2
    have n₃ := next 3
    have n₅ := next 5
    have n₆ := next 6
    have n₇ := next 7
    have n₈ := next 8
    have x₀ := hx (0 : Fin 2) ⟨trivial, trivial⟩
    have x₁ := hx (1 : Fin 2) ⟨trivial, trivial⟩
    simp only [overlapHead, overlapTail, Matrix.cons_val] at n₀ n₁ n₂ n₃ n₅ n₆ n₇ n₈
    have const : ∀ e : Fin 10, h (intPoint (overlapTail e)) =
        if (e : ℕ) < 5 then h (intPoint (0, 0)) else h (intPoint (2, 0)) := by
      intro e
      fin_cases e <;> simp [overlapTail] <;> omega
    cases linked
    · refine ⟨rfl, fun e e' he => ?_, ?_⟩
      · rw [const, const, if_congr he rfl rfl]
      · exact x₀
    · have e₂ := const 2
      have e₈ := const 8
      simp [overlapTail] at x₀ x₁ e₂ e₈
      omega
  · rintro ⟨rfl, hc, hlt⟩
    have next : ∀ e : Fin 10, ∃ e' : Fin 10, ((e' : ℕ) < 5 ↔ (e : ℕ) < 5) ∧
        overlapHead e = overlapTail e' := by
      decide
    refine ⟨fun (e : Fin 10) _ => ?_, fun (c : Fin 2) _ => ?_⟩
    · obtain ⟨e', he, h'⟩ := next e
      exact (congrArg (fun z => h (intPoint z)) h').trans (hc e' e he)
    · have e₂ := hc 2 0 (by decide)
      have e₈ := hc 8 5 (by decide)
      simp only [overlapTail, Matrix.cons_val] at e₂ e₈
      fin_cases c
      · exact hlt
      · show h (intPoint (8, 2)) < h (intPoint (6, 2))
        omega

/-- A map made of pieces is the map of one foam where there is one piece. -/
theorem exists_component_eq {N : ℕ} {D D' : DrawnDiagram} {d : ℤ} {U : Set (ℝ × ℝ)} {m : ℕ}
    {terms : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N)} {f : GradedChainMap N D D' d}
    (hf : IsLocalMapWith U m terms f) {r : D.State} {r' : D'.State} (h : SameOuter D D' m r r')
    {T : LocalTerm N} (hT : terms (innerState D m r) (innerState D' m r') = [T]) :
    ∃ W : FoamBetween (D.resolution r) (D'.resolution r'),
      T.IsRealizedBy U W ∧ f.component r r' = T.coeff • StateSpace.foamMap N ℤ W := by
  have hW := (hf r r').2 h
  rw [hT] at hW
  obtain ⟨W, hW, e⟩ := hW
  exact ⟨W 0, hW 0, by simpa using e⟩

/-- A strip that contains the parts of two overlapping circles where they cross. -/
def strip : Set (ℝ × ℝ) := {x | 0 ≤ x.2 ∧ x.2 ≤ 2}

/-- **Antiparallel strands.**  Of two circles that run round in the same direction the strands that
cross run oppositely. -/
theorem not_runsParallel_twoCircles :
    ¬ RunsParallel (twoCircles false 1 1 one_pos one_pos) strip := by
  have inside : ∀ e : Fin 10, InDisc (twoCircles false 1 1 one_pos one_pos) strip e →
      e ∈ ([0, 1, 2, 5, 8, 9] : List (Fin 10)) := by
    intro e he
    fin_cases e <;> simp [InDisc, strip, intPoint, overlapTail, overlapHead] at he ⊢ <;>
      norm_num at he
  let rank : Fin 10 → ℕ := ![0, 1, 2, 0, 0, 2, 0, 0, 0, 1]
  have key : ∀ e e' : Fin 10, e ∈ ([0, 1, 2, 5, 8, 9] : List (Fin 10)) →
      e' ∈ ([0, 1, 2, 5, 8, 9] : List (Fin 10)) → overlapTail e' = overlapHead e →
        rank e < rank e' := by
    decide +kernel
  have up : ∀ {e e' : Fin 10}, LeadsOn (twoCircles false 1 1 one_pos one_pos) strip e e' →
      rank e < rank e' := fun h => by
    induction h with
    | single h => exact key _ _ (inside _ h.1) (inside _ h.2.1) (intPoint_injective h.2.2)
    | tail _ h ih =>
      exact ih.trans (key _ _ (inside _ h.1) (inside _ h.2.1) (intPoint_injective h.2.2))
  rintro ⟨(c : Fin 2), (c' : Fin 2), h, h'⟩
  replace h := up h
  replace h' := up h'
  fin_cases c <;> fin_cases c' <;> simp [rank] at h h'

/-- **Both crossings thick.**  The choices of a state at the crossings inside are `bothThick`
exactly if both crossings of two circles have their thick edges. -/
theorem innerState_eq_bothThick_iff : ∀ r : (twoCircles true 1 1 one_pos one_pos).State,
    innerState (twoCircles true 1 1 one_pos one_pos) 0 r = bothThick ↔ ∀ c, (r c : ℕ) = 1 := by
  intro r
  have val : ∀ c : Fin 2, innerState (twoCircles true 1 1 one_pos one_pos) 0 r c = r c := fun c =>
    (dif_pos (show 0 + (c : ℕ) < 2 by omega)).trans
      (congrArg (fun b => (r b : ℕ)) (Fin.ext (Nat.zero_add _)))
  constructor
  · intro h (c : Fin 2)
    rw [← val, h]
    exact if_pos c.isLt
  · intro h
    funext i
    by_cases hi : i < 2
    · exact (val ⟨i, hi⟩).trans ((h _).trans (if_pos hi).symm)
    · exact (dif_neg (show ¬ 0 + i < 2 by omega)).trans (if_neg hi).symm

/-- **The signs of second moves.**  In the entries of a second move of parallel strands the foam to
the resolution with two thick edges has the coefficient `-1` if the first crossing is positive, and
`1` if it is negative; the foam back has the opposite one. -/
theorem exists_isSecondMove : ∀ (N : ℕ) (pos : Bool), ∃ (D D' : DrawnDiagram) (U : Set (ℝ × ℝ))
    (tf tg : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N)) (c : Fin D'.numCrossings) (T T' : LocalTerm N),
      IsSecondMove D D' U c ∧ HasSecondEntries D' U c tf tg ∧ RunsParallel D' U ∧
        (D'.IsPositive c ↔ pos = true) ∧ tf 0 bothThick = [T] ∧ tg bothThick 0 = [T'] ∧
          T.coeff = (bif pos then -1 else 1) ∧ T'.coeff = (bif pos then 1 else -1) := by
  intro N pos
  have h := StandardBigon.hasSecondEntries N pos
  obtain ⟨⟨T, hT, -, -, e⟩, T', hT', -, -, e'⟩ := h.2.2.1 (0 : Fin 2) rfl
  have sign := StandardBigon.isPositive_bigon pos (0 : Fin 2)
  refine ⟨_, _, _, _, _, (0 : Fin 2), T, T', StandardBigon.isSecondMove pos, h,
    StandardBigon.runsParallel_bigon pos, ?_, e, e', ?_, ?_⟩
  · rw [sign]
    cases pos <;> simp
  · rw [hT, DrawnDiagram.crossingSign]
    cases pos <;> simp [sign]
  · rw [hT', DrawnDiagram.crossingSign]
    cases pos <;> simp [sign]

/-- **Antiparallel strands.**  In the entries of a second move of antiparallel strands the smoothed
bigon is made by a cup beside a sheet and removed by a cap beside a sheet. -/
theorem exists_antiparallelEntries : ∀ N : ℕ, ∃ (D D' : DrawnDiagram) (U : Set (ℝ × ℝ))
    (tf tg : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N)),
      IsSecondMove D D' U 0 ∧ HasSecondEntries D' U 0 tf tg ∧ ¬ RunsParallel D' U ∧
        IsCup (tf 0 0) ∧ IsCap (tg 0 0) := by
  intro N
  have h := StandardAntiBigon.hasSecondEntries N true
  have hn := StandardAntiBigon.not_runsParallel true false
  exact ⟨_, _, _, _, _, StandardAntiBigon.isSecondMove true, h, hn, h.2.1 hn⟩

/-- So between the strands and both crossings thick the map of a second move is minus the sign of
the first crossing, backwards this sign, times the map of one foam, without dots in the disc. -/
theorem component_secondMove : ∀ (N m : ℕ) (D D' : DrawnDiagram) (U : Set (ℝ × ℝ))
    (f : GradedChainMap N D D' 0) (g : GradedChainMap N D' D 0),
      IsReidemeisterMap U f → IsReidemeisterMap U g →
      D.numCrossings = m → D'.numCrossings = m + 2 →
      ∀ (r : D.State) (r' : D'.State), SameOuter D D' m r r' →
        ∀ c : Fin D'.numCrossings, (c : ℕ) = m →
          (∀ b : Fin D'.numCrossings, m ≤ b → (r' b : ℕ) = 1) →
          (∃ (T : LocalTerm N) (W : _), T.dots = [] ∧ T.IsRealizedBy U W ∧
            f.component r r' = -D'.crossingSign c • StateSpace.foamMap N ℤ W) ∧
          ∃ (T : LocalTerm N) (W : _), T.dots = [] ∧ T.IsRealizedBy U W ∧
            g.component r' r = D'.crossingSign c • StateSpace.foamMap N ℤ W := by
  intro N m D D' U f g hf hg hn hn' r r' hr c hc hthick
  have matrix : ∀ {n : ℕ} {tf tg : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N)},
      IsMoveMatrix D D' U n tf tg → n = m ∧ HasSecondEntries D' U n tf tg := fun h => by
    rcases h with ⟨⟨h, h'⟩, -⟩ | ⟨⟨h', h⟩, -⟩ | ⟨h, h'⟩ | ⟨⟨h', h, -⟩, -⟩ | ⟨-, -, ⟨h, h', -⟩, -⟩
    on_goal 3 => exact ⟨by have := h.1.1; omega, h'⟩
    all_goals
      have := h.1
      have := h'.1
      omega
  have inner : innerState D m r = 0 := funext fun i => dif_neg (by omega)
  have inner' : innerState D' m r' = bothThick := funext fun i => by
    unfold innerState bothThick
    by_cases hi : i < 2
    · rw [dif_pos (by omega), if_pos hi]
      exact hthick _ (Nat.le_add_right _ _)
    · rw [dif_neg (by omega), if_neg hi]
  have hr' : SameOuter D' D m r' r := fun b b' e hb => (hr b' b e.symm (e ▸ hb)).symm
  constructor
  · obtain ⟨n, tf, tg, -, hf, -, h⟩ := hf
    obtain ⟨rfl, h⟩ := matrix h
    obtain ⟨⟨T, hT, hd, -, e⟩, -⟩ := h.2.2.1 c hc
    rw [← inner, ← inner'] at e
    obtain ⟨W, hW, q⟩ := exists_component_eq hf hr e
    exact ⟨T, W, hd, hW, by rw [q, hT, Int.cast_smul_eq_zsmul]⟩
  · obtain ⟨n, tf, tg, -, hg, -, h⟩ := hg
    obtain ⟨rfl, h⟩ := matrix h.symm
    obtain ⟨-, T, hT, hd, -, e⟩ := h.2.2.1 c hc
    rw [← inner, ← inner'] at e
    obtain ⟨W, hW, q⟩ := exists_component_eq hg hr' e
    exact ⟨T, W, hd, hW, by rw [q, hT, Int.cast_smul_eq_zsmul]⟩

/-- The closure of a braid of two strands that cross positively and then negatively. -/
def twist : DrawnDiagram :=
  BraidDrawing.diagram (m := 2) [(0, true), (0, false)]

/-- **The filtration.**  The degree of a positive crossing is `0` or `-1`, that of a negative one
`0` or `1`: so nothing lowers the degree from the positive crossing of the twist to the negative
one.  But entries between any two resolutions lower the degree at a crossing and raise it. -/
theorem isFilteredAt_twist : ∀ N : ℕ,
    (∀ t : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N),
      IsFilteredAt (D := twist) (D' := twist) 0 (0 : Fin 2) (1 : Fin 2) t) ∧
      ∀ c : Fin 2, ¬ IsFilteredAt (D := twist) (D' := twist) 0 c c fun _ _ => [emptyPiece N] := by
  intro N
  have s₀ : twist.crossingSign (0 : Fin 2) = 1 := BraidDrawing.crossingSign_diagram _ _
  have s₁ : twist.crossingSign (1 : Fin 2) = -1 := BraidDrawing.crossingSign_diagram _ _
  refine ⟨fun t => .inl fun x y h => ?_, fun c h => ?_⟩
  · rw [s₀, s₁] at h
    omega
  · obtain ⟨ε, hε, e⟩ : ∃ ε : ℤ, ε ≠ 0 ∧ twist.crossingSign c = ε := by
      fin_cases c
      exacts [⟨1, by norm_num, s₀⟩, ⟨-1, by norm_num, s₁⟩]
    rcases h with h | h <;> rcases hε.lt_or_gt with hε | hε
    exacts [List.cons_ne_nil _ _ (h 1 0 (by simpa [e] using hε)),
      List.cons_ne_nil _ _ (h 0 1 (by simpa [e] using hε)),
      List.cons_ne_nil _ _ (h 0 1 (by simpa [e] using hε)),
      List.cons_ne_nil _ _ (h 1 0 (by simpa [e] using hε))]

/-- Where only two strands cross, the crossing passed can be each crossing. -/
theorem isInternalCrossing_twoCircles : ∀ (linked : Bool) (c : Fin 2),
    IsInternalCrossing (D := twoCircles linked 1 1 one_pos one_pos) Set.univ c := by
  refine fun linked c => ⟨⟨trivial, trivial⟩, fun (b : Fin 2) (b' : Fin 2) _ _ hb hb' => ?_⟩
  obtain rfl : b = b' := by
    replace hb : b ≠ c := hb
    replace hb' : b' ≠ c := hb'
    omega
  exact ⟨.refl, .rfl⟩

/-- Every uncoloured diagram has the map of the isotopy that does not move. -/
theorem exists_isotopyMap_identity (D : DrawnDiagram) (hD : D.IsUncoloured) :
    ∃ F : GradedChainMap N D D 0, IsIsotopyMap PlaneIsotopy.refl (Equiv.refl _) F :=
  (exists_isotopyMap_refl hD).imp fun _ h => h.1.isIsotopyMap

/-- The full turn of the plane, at constant speed. -/
def fullTurn : PlaneIsotopy :=
  ⟨fun t => planeTurn (2 * Real.pi * t), by simp only [planeTurn_apply]; fun_prop, fun x => by
    simp⟩

/-- **Only the end of an isotopy matters**: the maps of a full turn are those of the isotopy that
does not move. -/
theorem isIsotopyMap_fullTurn : ∀ (N : ℕ) (D D' : DrawnDiagram)
    (σ : Fin D.numCrossings ≃ Fin D'.numCrossings) (F : GradedChainMap N D D' 0),
      IsIsotopyMap fullTurn σ F ↔ IsIsotopyMap PlaneIsotopy.refl σ F := by
  have h : ∀ x, fullTurn.toFun 1 x = x := fun x => by
    have := planeTurn_two_pi_mul_int 1 x
    rwa [Int.cast_one] at this
  exact fun N D D' σ F =>
    ⟨fun hF => hF.congr fun _ x _ => h x, fun hF => hF.congr fun _ x _ => (h x).symm⟩

/-- **Affine isotopies have maps.**  An isotopy through affine maps that keep the orientation, such
as a slide, a turn or a stretching, has a map from every uncoloured diagram to the one moved
along. -/
theorem exists_isIsotopyMap_affine : ∀ (N : ℕ) (D : DrawnDiagram), D.IsUncoloured →
    ∀ (ψ : PlaneIsotopy) (A : ℝ → OrientedAffine), (∀ t x, ψ.toFun t x = (A t).map x) →
      ∃ F : GradedChainMap N D ((A 1).diagram D) 0,
        IsIsotopyMap (D := D) (D' := (A 1).diagram D) ψ (Equiv.refl _) F :=
  fun _ _ hD _ _ h => OrientedAffine.exists_isIsotopyMap hD h

/-- **Cutting segments.**  Where segments in no crossing are cut into pieces, the isotopy that does
not move has maps both ways, whatever the new numbers of the crossings. -/
theorem exists_isIsotopyMap_subdivision : ∀ (N : ℕ) (D D' : DrawnDiagram)
    (p : Fin D'.numEdges → Fin D.numEdges) (σ : Fin D.numCrossings ≃ Fin D'.numCrossings),
    D.IsUncoloured → D'.IsUncoloured → IsSegmentSubdivision D D' p σ →
      (∃ F : GradedChainMap N D D' 0, IsIsotopyMap PlaneIsotopy.refl σ F) ∧
        ∃ G : GradedChainMap N D' D 0, IsIsotopyMap PlaneIsotopy.refl σ.symm G :=
  fun N _ _ _ _ hD hD' h =>
    ⟨(exists_isTracingMap_subdivision hD hD' h N).imp fun _ h => h.isIsotopyMap,
      (exists_isTracingMap_subdivision_back hD hD' h N).imp fun _ h => h.isIsotopyMap⟩

/-- The exchange of the last two crossings of three curls has the sign minus one where both are
thick. -/
theorem renumberSign_threeCurls (r : threeCurls.State) (h : ∀ c, (r c : ℕ) = 1) :
    renumberSign (D := threeCurls) (D' := threeCurls)
      (Equiv.swap (1 : Fin 3) (2 : Fin 3)) r = -1 := by
  have hs : (Finset.univ.filter fun x : Fin 3 × Fin 3 =>
      x.1 < x.2 ∧ Equiv.swap (1 : Fin 3) 2 x.2 < Equiv.swap (1 : Fin 3) 2 x.1) = {(1, 2)} := by
    decide
  simp only [renumberSign]
  erw [hs, Finset.sum_singleton]
  simp [h]

/-- A first Reidemeister move that makes a curl of either sign has a map. -/
theorem exists_isReidemeisterMap_strand_curl : ∀ (N : ℕ), 2 ≤ N → ∀ pos : Bool,
    ∃ f : GradedChainMap N StandardCurl.strand (StandardCurl.curl pos) 0,
      IsReidemeisterMap StandardCurl.disc f :=
  fun _ hN pos => StandardCurl.exists_isReidemeisterMap_curl hN pos

/-- The zero map is no map of a move of a standard curl, though there is one. -/
theorem not_isReidemeisterMap_zero : ∀ (N : ℕ), 0 < N → ∀ (pos : Bool) (U : Set (ℝ × ℝ))
    (f : GradedChainMap N StandardCurl.strand (StandardCurl.curl pos) 0),
    f.toFun 0 = 0 → ¬ IsReidemeisterMap U f := by
  classical
  intro N hN pos U f hf hF
  obtain ⟨g, -, ⟨h, -, -, hh⟩, -⟩ := hF.exists_inverse
  let D := StandardCurl.strand
  let r : D.State := fun c => c.elim0
  have hr : D.stateDegree r = 0 := by simp [D, DrawnDiagram.stateDegree]
  have h0 := hh 0
  rw [hf, LinearMap.comp_zero, Crossingless.differential_of_crossingless N ℤ D rfl,
    Crossingless.differential_of_crossingless N ℤ D rfl, LinearMap.zero_comp,
    LinearMap.comp_zero, add_zero] at h0
  refine id_ne_zero_of_colourings (D.resolution r) N (D.hasIntegralSplitting_resolution N r)
    (StandardCurl.colourings_strand N hN r) (LinearMap.ext fun v => ?_)
  have h1 := congrFun (LinearMap.congr_fun h0
    (Pi.single (M := fun s : {s : D.State // D.stateDegree s = 0} =>
      StateSpace N ℤ (D.resolution s.1)) ⟨r, hr⟩ v)) ⟨r, hr⟩
  simp only [LinearMap.sub_apply, LinearMap.zero_apply, LinearMap.id_apply, Pi.sub_apply,
    Pi.zero_apply] at h1
  erw [Pi.single_eq_same] at h1
  simpa using h1

/-- A saddle between two parallel segments run oppositely is the map of a flat piece of degree
`N - 1`, and it is not zero. -/
theorem exists_isFlatMap_saddle : ∀ N : ℕ, 0 < N →
    ∃ (T : LocalTerm N) (F : GradedChainMap N Saddle.rectangle Saddle.squares ((N : ℤ) - 1)),
      IsFlatMap (roundDisc 0 4) T F ∧ ∃ r s, F.component r s ≠ 0 :=
  fun _ hN => exists_flatMap_saddle hN

/-- The birth of a circle drawn as a square is the map of a flat piece in a disc round it, of
degree `1 - N`; the points of its piece at height one are the square. -/
theorem exists_isFlatMap_birth : ∀ N : ℕ,
    ∃ (T : LocalTerm N) (F : GradedChainMap N emptyDiagram
        (DrawnCurves.diamond true 1 one_pos) (1 - (N : ℤ))),
      IsFlatMap (roundDisc 0 2) T F ∧
        ∀ q : ℝ × ℝ, (q, (1 : ℝ)) ∈ T.support ↔ |q.1| + |q.2| = 1 := fun N => by
  obtain ⟨T, F, hF, hT⟩ := exists_flatMap_birth N (le_refl (2 : ℝ))
  refine ⟨T, F, hF, fun q => ?_⟩
  rw [hT]
  show (1 / 2 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1 ∧ RoundCircle.taxi q = RoundCircle.coneLevel 1 ↔ _
  rw [RoundCircle.coneLevel, min_eq_left (by norm_num)]
  simp [RoundCircle.taxi]
  norm_num

/-- A cup of degree `1 - N` from the empty diagram to a diamond carries the line in bidegree
`(0, 0)` into `(0, 1 - N)` injectively, and a cap of degree `N - 1` after it is minus the
identity on homology: over every ring its map is not zero. -/
theorem cup_homologyMap : ∀ (N : ℕ), 0 < N → ∀ (k : Type) [CommRing k] [Nontrivial k],
    ∃ (T : LocalTerm N) (F : GradedChainMap N emptyDiagram (DrawnCurves.diamond true 1 one_pos)
        (1 - (N : ℤ)))
      (G : GradedChainMap N (DrawnCurves.diamond true 1 one_pos) emptyDiagram ((N : ℤ) - 1)),
      IsFlatMap (roundDisc 0 2) T F ∧
        (G.homologyMap k).comp (F.homologyMap k) = -LinearMap.id ∧
        ∃ x ∈ KhR.part N k emptyDiagram (0, 0), F.homologyMap k x ≠ 0 ∧
          F.homologyMap k x ∈
            KhR.part N k (DrawnCurves.diamond true 1 one_pos) (0, 1 - (N : ℤ)) := by
  intro N hN k _ _
  obtain ⟨T, F, G, hF, h⟩ := exists_flatMap_cup hN
  obtain ⟨hc, hi⟩ := h k
  obtain ⟨a, b, hab⟩ := (LinkHomologyTest.empty_part_nontrivial N k).exists_pair_ne
  refine ⟨T, F, G, hF, hc, (a - b).1, (a - b).2, fun e => hab ?_, ?_⟩
  · exact sub_eq_zero.1 (Subtype.ext (hi (e.trans (map_zero _).symm)))
  · have := LinkHomologyTest.homologyMap_mem_part F (0, 0) (a - b).2
    simpa using this

/-- The cap of a diamond is a flat map of degree `1 - N`, surjective on homology over every ring. -/
theorem cap_homologyMap : ∀ (N : ℕ), 0 < N → ∀ (k : Type) [CommRing k],
    ∃ (T : LocalTerm N) (F : GradedChainMap N (DrawnCurves.diamond true 1 one_pos) emptyDiagram
        (1 - (N : ℤ))),
      IsFlatMap (roundDisc 0 2) T F ∧ Function.Surjective (F.homologyMap k) := by
  intro N hN k _
  obtain ⟨T, F, G, hF, h⟩ := exists_flatMap_cap hN
  exact ⟨T, F, hF, (h k).2⟩

/-- The map of the first move between a strand and a curl of either sign is an isomorphism on
homology that keeps each bidegree and is onto it. -/
theorem curl_homologyMap : ∀ (N : ℕ), 2 ≤ N → ∀ (pos : Bool) (k : Type) [CommRing k],
    ∃ f : GradedChainMap N StandardCurl.strand (StandardCurl.curl pos) 0,
      IsReidemeisterMap StandardCurl.disc f ∧ Function.Bijective (f.homologyMap k) ∧
        ∀ p, (KhR.part N k StandardCurl.strand p).map (f.homologyMap k) =
          KhR.part N k (StandardCurl.curl pos) p := by
  intro N hN pos k _
  obtain ⟨f, hf⟩ := StandardCurl.exists_isReidemeisterMap_curl hN pos
  obtain ⟨g, -, hinv⟩ := hf.exists_inverse
  obtain ⟨h1, h2⟩ := LinkHomologyTest.homologyMap_homotopyInverse N k _ _ f g hinv
  refine ⟨f, hf, LinkHomologyTest.homologyMap_bijective f g hinv,
    fun p => le_antisymm ?_ fun y hy => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    simpa using LinkHomologyTest.homologyMap_mem_part f p hx
  · exact ⟨g.homologyMap k y, by simpa using LinkHomologyTest.homologyMap_mem_part g p hy,
      LinearMap.congr_fun h2 y⟩

/-- A point of the square is less than two away from the centre along the first axis. -/
theorem fst_lt_two_of_mem (r : (DrawnCurves.diamond true 1 one_pos).State) {x : ℝ × ℝ}
    (hx : x ∈ webSupport ((DrawnCurves.diamond true 1 one_pos).resolution r)) : |x.1| < 2 := by
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hi
  obtain ⟨j, h1, h2⟩ := ((isDiamondWeb_resolution r).1 i).2
  rw [h1, h2]
  obtain rfl : a = 1 - b := by linarith
  rw [abs_lt]
  fin_cases j <;> simp [diamondCorner] <;> constructor <;> linarith

/-- The square beside the disc: the identity is the map of the empty piece, so the foam of a flat
piece has the walls over what lies outside the disc. -/
theorem isFlatMap_beside : ∀ N : ℕ, IsFlatMap (roundDisc (5, 0) 1) (emptyPiece N)
    (scalarMap N (DrawnCurves.diamond true 1 one_pos) 1) := by
  intro N
  let D := DrawnCurves.diamond true 1 one_pos
  have hfar : ∀ x ∈ roundDisc (5, 0) 1, 4 ≤ x.1 := fun x hx => by
    have h : (x.1 - 5) ^ 2 + (x.2 - 0) ^ 2 ≤ 1 ^ 2 := hx
    nlinarith
  have hcorner : ∀ e, (D.tail e).1 < 4 ∧ (D.head e).1 < 4 := fun e => by
    fin_cases e <;> simp [D, DrawnCurves.corner] <;> norm_num
  have hfit : FitsDisc D (roundDisc (5, 0) 1) 0 := by
    refine ⟨le_rfl, fun e => .inr (Set.eq_empty_iff_forall_notMem.2 ?_), fun c => c.elim0,
      fun c => c.elim0⟩
    rintro x ⟨⟨a, b, ha, hb, hab, rfl⟩, hx⟩
    have h := hfar _ (interior_subset hx)
    obtain ⟨h1, h2⟩ := hcorner e
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at h
    rcases ha.eq_or_lt with rfl | ha'
    · obtain rfl : b = 1 := by linarith
      linarith
    · nlinarith [mul_lt_mul_of_pos_left h1 ha', mul_le_mul_of_nonneg_left h2.le hb]
  refine ⟨0, ⟨strictConvex_roundDisc _ _, isCompact_roundDisc _ _,
    ⟨(5, 0), lt_mem_interior (by norm_num)⟩, fun _ => rfl, fun _ => rfl, hfit, hfit, rfl,
    fun c => c.elim0⟩, rfl, rfl, rfl, rfl, by simp [emptyPiece, LocalTerm.pieces],
    fun r r' => ?_⟩
  obtain rfl : r = r' := funext fun c => c.elim0
  refine ⟨fun h => absurd (fun c => c.elim0) h, fun _ => ?_⟩
  obtain ⟨W, ⟨hund, hs⟩, hid⟩ := exists_traceFoam_refl (D.resolution r)
  have hout : ∀ t i, (W.vertex t i).1 ∈ webSupport (D.resolution r) := fun t i => by
    have h : W.vertex t i ∈ foamSupport W :=
      Set.mem_iUnion.2 ⟨t, subset_convexHull ℝ _ ⟨i, rfl⟩⟩
    rw [hs] at h
    obtain ⟨q, hq, he⟩ := h.2
    exact he ▸ hq
  have hnot : ∀ x ∈ webSupport (D.resolution r), x ∉ roundDisc (5, 0) 1 := fun x hx hU => by
    linarith [hfar x hU, (abs_lt.1 (fst_lt_two_of_mem r hx)).2]
  refine ⟨W, ⟨?_, fun t _ x hx => ?_, ?_, by simp [emptyPiece, LocalTerm.dots], ?_⟩, ?_⟩
  · refine (Set.eq_empty_iff_forall_notMem.2 fun p hp => ?_).symm
    obtain ⟨t, _, ht, -⟩ := hp
    exact hnot _ (hout t 0) (ht 0)
  · have h : x ∈ foamSupport W := Set.mem_iUnion.2 ⟨t, hx⟩
    rw [hs] at h
    obtain ⟨q, hq, he⟩ := h.2
    exact ⟨⟨he ▸ hq, fun hi => hnot _ (he ▸ hq) (interior_subset hi)⟩, h.1⟩
  · rintro ⟨x, h⟩ ⟨⟨hx, -⟩, hh⟩
    rw [hs]
    exact ⟨hh, x, hx, rfl⟩
  · exact ⟨fun k => k.elim0, fun k => k.elim0, fun f => by
      rw [hund f, Finset.prod_eq_one fun k _ => k.elim0]; rfl⟩
  · rw [component_scalarMap, hid N ℤ, one_smul]

/-- Beside the disc a flat empty piece does nothing: its maps of the square are exactly those of
the isotopy that does not move, so every foam of it is the product over the square. -/
theorem isFlatMap_beside_iff : ∀ (N : ℕ) (F : GradedChainMap N (DrawnCurves.diamond true 1 one_pos)
      (DrawnCurves.diamond true 1 one_pos) 0),
    IsFlatMap (roundDisc (5, 0) 1) (emptyPiece N) F ↔
      IsIsotopyMap (D := DrawnCurves.diamond true 1 one_pos)
        (D' := DrawnCurves.diamond true 1 one_pos) PlaneIsotopy.refl (Equiv.refl (Fin 0)) F := by
  intro N F
  let D := DrawnCurves.diamond true 1 one_pos
  obtain ⟨m, hA, hm, -, hT⟩ := isFlatMap_beside N
  obtain rfl : 0 = m := hm
  have hsign : ∀ r, renumberSign (D := D) (D' := D) (Equiv.refl (Fin 0)) r = 1 := fun r => by
    simp [renumberSign]
  have hnot : ∀ r : D.State, ∀ x ∈ webSupport (D.resolution r), x ∉ roundDisc (5, 0) 1 :=
    fun r x hx hU => by
      have h : (x.1 - 5) ^ 2 + (x.2 - 0) ^ 2 ≤ 1 ^ 2 := hU
      nlinarith [(abs_lt.1 (fst_lt_two_of_mem r hx)).2]
  constructor
  · rintro ⟨m, -, hm, -, -, -, -, h⟩
    obtain rfl : 0 = m := hm
    refine IsTracingMap.isIsotopyMap ⟨fun _ => rfl, fun _ => rfl, carriesDiagram_refl,
      fun r r' => ⟨fun ⟨c, _⟩ => c.elim0, fun _ => ?_⟩⟩
    obtain rfl : r = r' := funext fun c => c.elim0
    obtain ⟨W, ⟨hp, hsub, hcov, -, _, -, hdec⟩, hW⟩ := (h r r).2 fun c => c.elim0
    refine ⟨W, ⟨fun f => Subtype.ext ((hdec f).trans (Finset.prod_eq_one fun k _ => k.elim0)),
      Set.Subset.antisymm (fun x hx => ?_) ?_⟩, by rw [hW, hsign, one_smul]⟩
    · obtain ⟨t, ht⟩ := Set.mem_iUnion.1 hx
      have h' := hsub t (by
        by_contra hn
        push Not at hn
        have : ((fun i => W.vertex t (i + 0), W.thickness (W.toFoam.facet t)) :
            (Fin 3 → (ℝ × ℝ) × ℝ) × ℕ) ∈ (emptyPiece N).pieces := hp ▸ ⟨t, 0, hn, rfl, rfl⟩
        exact this) ht
      exact ⟨h'.2, x.1, h'.1.1, rfl⟩
    · rintro ⟨x, z⟩ ⟨hz, q, hq, e⟩
      obtain rfl : q = x := e
      exact hcov ⟨⟨hq, hnot r q hq⟩, hz⟩
  · intro hF
    obtain ⟨φ, hφ, hu, -, -, h⟩ := Supplements.IsIsotopyMap.exists_isTracingMap hF
    refine ⟨0, hA, rfl, rfl, rfl, rfl, hT.2.2.1, fun r r' => ?_⟩
    obtain rfl : r = r' := funext fun c => c.elim0
    refine ⟨fun h' => absurd (fun c => c.elim0) h', fun _ => ?_⟩
    obtain ⟨W, hW, e⟩ := (h r r).2 fun c => c.elim0
    obtain ⟨W₀, hW₀, hid⟩ := exists_traceFoam_refl (D.resolution r)
    obtain ⟨V, hV, e'⟩ := (hT.2.2.2 r r).2 fun c => c.elim0
    refine ⟨V, hV, ?_⟩
    rw [e, hsign, one_smul, TraceMatching.foamMap_eq_of_eqOn N hu (fun x hx =>
      hφ r (Supplements.markedSupport_subset_webSupport hu r hx)) hW hW₀, hid, ← e',
      component_scalarMap, one_smul]

/-- The isotopy that slides the plane along the first axis, by five in unit time. -/
def slide : PlaneIsotopy :=
  ⟨fun t => Homeomorph.addRight (5 * t, 0), continuous_snd.add
    ((continuous_const.mul continuous_fst).prodMk continuous_const),
    fun x => show x + (5 * 0, 0) = x by simp⟩

/-- A slide carries no square onto the square where it was. -/
theorem not_carriesDiagram_slide :
    ¬ CarriesDiagram (DrawnCurves.diamond true 1 one_pos) (DrawnCurves.diamond true 1 one_pos)
      slide (Equiv.refl (Fin 0)) := by
  rintro ⟨-, -, h, -⟩
  let D := DrawnCurves.diamond true 1 one_pos
  have hx : slide.toFun 1 (D.tail (0 : Fin 4)) ∈ plainSupport D := h ▸ Set.mem_image_of_mem _
    (Set.mem_biUnion (x := (0 : Fin 4)) (fun c => c.elim0) (left_mem_segment ℝ _ _))
  simp only [plainSupport, Set.mem_iUnion] at hx
  obtain ⟨e, -, a, b, ha, hb, hab, hx⟩ := hx
  have h1 := congrArg Prod.fst hx
  simp [slide, PlaneIsotopy.toFun, D] at h1
  have hle : ∀ k : Fin 4, (DrawnCurves.corner k).1 ≤ 1 := fun k => by
    fin_cases k <;> simp [DrawnCurves.corner]
  have := mul_le_mul_of_nonneg_left (hle e) ha
  have := mul_le_mul_of_nonneg_left (hle (e + 1)) hb
  rw [show DrawnCurves.corner 0 = (1, 0) from rfl] at h1
  linarith

/-- So there is no map of the slide from the square to the square where it was; the isotopy that
does not move has one. -/
theorem not_isIsotopyMap_slide : ∀ (N : ℕ)
    (F : GradedChainMap N (DrawnCurves.diamond true 1 one_pos)
      (DrawnCurves.diamond true 1 one_pos) 0),
    ¬ IsIsotopyMap slide (Equiv.refl _) F :=
  fun _ _ h => not_carriesDiagram_slide h.carriesDiagram

/-- The isotopy that bends the sides of the square and leaves its corners where they are. -/
def bend : PlaneIsotopy :=
  ⟨fun t =>
    { toFun := fun x => (x.1, x.2 + t * (x.1 - x.1 ^ 3))
      invFun := fun x => (x.1, x.2 - t * (x.1 - x.1 ^ 3))
      left_inv := fun x => by simp
      right_inv := fun x => by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop },
    by simp only [Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk]; fun_prop, fun x => by simp⟩

/-- The corners of the square stay. -/
theorem bend_corner (e : Fin 4) (t : ℝ) :
    bend.toFun t (DrawnCurves.corner e) = DrawnCurves.corner e := by
  fin_cases e <;> simp [bend, PlaneIsotopy.toFun, DrawnCurves.corner]
  norm_num

/-- **An isotopy must carry the segments, not only their ends**: there is no map of the bending
from the square to itself. -/
theorem not_isIsotopyMap_bend : ∀ (N : ℕ)
    (F : GradedChainMap N (DrawnCurves.diamond true 1 one_pos)
      (DrawnCurves.diamond true 1 one_pos) 0),
    ¬ IsIsotopyMap bend (Equiv.refl _) F := by
  intro N F h
  let D := DrawnCurves.diamond true 1 one_pos
  have hm : ((1 / 2, 1 / 2) : ℝ × ℝ) ∈ plainSupport D :=
    Set.mem_biUnion (x := (0 : Fin 4)) (fun c => c.elim0)
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
        simp [D, DrawnCurves.corner]⟩
  have hx : bend.toFun 1 (1 / 2, 1 / 2) ∈ plainSupport D :=
    h.carriesDiagram.2.2.1 ▸ Set.mem_image_of_mem _ hm
  simp only [plainSupport, Set.mem_iUnion] at hx
  obtain ⟨e, -, a, b, ha, hb, hab, hx⟩ := hx
  have h1 := congrArg Prod.fst hx
  have h2 := congrArg Prod.snd hx
  obtain rfl : a = 1 - b := by linarith
  change Fin 4 at e
  fin_cases e <;> simp [bend, PlaneIsotopy.toFun, D, DrawnCurves.corner] at h1 h2 <;> linarith

/-- An isotopy that moves: pushing the square five to the right has a map to the square pushed
aside, whose parts are injective. -/
theorem exists_isIsotopyMap_push : ∀ N : ℕ,
    ∃ F : GradedChainMap N (DrawnCurves.diamond true 1 one_pos) MovingDiamond.target 0,
      IsIsotopyMap (D := DrawnCurves.diamond true 1 one_pos) (D' := MovingDiamond.target)
        MovingDiamond.push (Equiv.refl (Fin 0)) F ∧
      ∀ r r', Function.Injective (F.component r r') :=
  fun N => (MovingDiamond.exists_isotopyMap N).imp fun _ h => ⟨h.1.isIsotopyMap, h.2⟩

/-- The points of the square have first coordinate at least minus one. -/
theorem neg_one_le_fst (r : (DrawnCurves.diamond true 1 one_pos).State) {x : ℝ × ℝ}
    (hx : x ∈ webSupport ((DrawnCurves.diamond true 1 one_pos).resolution r)) : -1 ≤ x.1 := by
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hi
  obtain ⟨j, h1, h2⟩ := ((isDiamondWeb_resolution r).1 i).2
  rw [h1, h2]
  obtain rfl : a = 1 - b := by linarith
  fin_cases j <;> simp [diamondCorner] <;> linarith

/-- The slide moves near the time zero, so no foam is its trace. -/
theorem not_isTraceFoam_slide (r : (DrawnCurves.diamond true 1 one_pos).State) {Γ : PlaneWeb}
    (W : FoamBetween ((DrawnCurves.diamond true 1 one_pos).resolution r) Γ) :
    ¬ IsTraceFoam slide W := by
  rintro ⟨-, hs⟩
  obtain ⟨i, hi, -⟩ := (isDiamondWeb_resolution r).2 (2 : Fin 4)
  obtain ⟨ε, hε, fan, hfan, -⟩ := W.lower_collar
  obtain ⟨-, q, hq⟩ := hfan i 2
  have h2 : ((((DrawnCurves.diamond true 1 one_pos).resolution r).tail i, ε) : (ℝ × ℝ) × ℝ) ∈
      foamSupport W := by
    refine Set.mem_iUnion.2 ⟨fan (i, 2), subset_convexHull ℝ _ ⟨0 + q, ?_⟩⟩
    rw [hq 0]
    simp [collarFan]
  rw [hs] at h2
  obtain ⟨-, y, hy, e⟩ := h2
  have h3 := neg_one_le_fst r hy
  have h4 : y.1 + 5 * ε = (((DrawnCurves.diamond true 1 one_pos).resolution r).tail i).1 :=
    congrArg Prod.fst e
  rw [hi] at h4
  simp [diamondCorner] at h4
  linarith [hε.1]

/-- **An isotopy may move at all times**: the maps of the slide are those of pushing the square
aside. -/
theorem isIsotopyMap_slide_iff : ∀ (N : ℕ)
    (F : GradedChainMap N (DrawnCurves.diamond true 1 one_pos) MovingDiamond.target 0),
    IsIsotopyMap (D := DrawnCurves.diamond true 1 one_pos) (D' := MovingDiamond.target)
        slide (Equiv.refl (Fin 0)) F ↔
      IsIsotopyMap (D := DrawnCurves.diamond true 1 one_pos) (D' := MovingDiamond.target)
        MovingDiamond.push (Equiv.refl (Fin 0)) F := by
  have h : ∀ x, slide.toFun 1 x = MovingDiamond.push.toFun 1 x := fun x => by
    rw [MovingDiamond.push_apply, MovingDiamond.progress_of_ge (by norm_num), one_smul]
    simp [slide, PlaneIsotopy.toFun, MovingDiamond.offset]
  exact fun N F =>
    ⟨fun hF => hF.congr fun _ x _ => h x, fun hF => hF.congr fun _ x _ => (h x).symm⟩

/-- Matched resolutions of a diagram and the diagram it is carried onto have one homological
degree, as the signs of the crossings are kept. -/
theorem stateDegree_eq_of_carriesDiagram : ∀ (D D' : DrawnDiagram) (ψ : PlaneIsotopy)
    (σ : Fin D.numCrossings ≃ Fin D'.numCrossings), CarriesDiagram D D' ψ σ →
    ∀ (r : D.State) (r' : D'.State), (∀ c, (r c : ℕ) = r' (σ c)) →
      D'.stateDegree r' = D.stateDegree r := by
  rintro D D' ψ σ ⟨-, hsign, -⟩ r r' h
  classical
  simp only [DrawnDiagram.stateDegree, neg_inj, ← σ.sum_comp]
  exact Finset.sum_congr rfl fun c _ => by simp [DrawnDiagram.crossingSign, hsign c, h c]

/-- The isotopy that does not move carries no square onto the same square run backwards. -/
theorem not_carriesDiagram_reversed :
    ¬ CarriesDiagram (DrawnCurves.diamond true 1 one_pos) (DrawnCurves.diamond false 1 one_pos)
      PlaneIsotopy.refl (Equiv.refl (Fin 0)) := by
  rintro ⟨-, -, -, h⟩
  have := h (0 : Fin 4) (0 : Fin 4) (fun c => c.elim0) (fun c => c.elim0) 0 1 1 0
    (by simp) (by simp) (by simp) (by simp) (by simp [PlaneIsotopy.refl, PlaneIsotopy.toFun])
    (by simp [PlaneIsotopy.refl, PlaneIsotopy.toFun]) one_pos
  linarith

/-- **Cups** beside a sheet have the coefficient one. -/
theorem exists_isCup : ∀ N : ℕ, ∃ P, ∀ a : ℤ, IsCup [((a, P, []) : LocalTerm N)] ↔ a = 1 := by
  intro N
  have sign := (StandardCurl.isPositive_curl true (0 : Fin 1)).2 rfl
  obtain ⟨T, A, B, h, -⟩ := (((StandardCurl.hasFirstEntries N true).1 (0 : Fin 1) rfl).1 sign).1
  refine ⟨T.pieces, fun a => ⟨fun ⟨T', A', B', h', e⟩ => ?_, ?_⟩⟩
  · obtain rfl := (List.cons.inj e).1
    have := congrArg (fun p : SymPoly N ℤ => MvPolynomial.constantCoeff p.1) h'.1
    simpa [LocalTerm.coeff] using this
  · rintro rfl
    exact ⟨(((1 : ℤ), T.pieces, []) : LocalTerm N), A, B, ⟨Int.cast_one, rfl, h.2.2⟩, rfl⟩

/-- So have **identities**: where there is no strand they are the empty foam. -/
theorem isIdentity_empty_iff : ∀ (N : ℕ) (a : ℤ),
    IsIdentity [((a, ∅, []) : LocalTerm N)] ↔ a = 1 := by
  refine fun N a => ⟨fun ⟨T, h, e⟩ => ?_, ?_⟩
  · obtain rfl := (List.cons.inj e).1
    have := congrArg (fun p : SymPoly N ℤ => MvPolynomial.constantCoeff p.1) h.1
    simpa [LocalTerm.coeff] using this
  · rintro rfl
    refine ⟨(((1 : ℤ), ∅, []) : LocalTerm N), ⟨Int.cast_one, rfl, fun x hx => ?_⟩, rfl⟩
    simp [LocalTerm.support, LocalTerm.pieces] at hx

/-- **The sphere** of thickness one with `N - 1` dots has the value `-1`. -/
theorem sphereValue_eq : ∀ N : ℕ, 0 < N → sphereValue N (N - 1) = -1 :=
  fun _ hN => FoamCat.sphereValue_eq hN

/-- For `N = 2` the terms of a decoration are a foam without dots, one with a dot at `x` and one
with a dot at `y`. -/
theorem decorated_two (c : ℕ → ℕ → SymPoly 2 ℤ) (T : LocalTerm 2) (x y : (ℝ × ℝ) × ℝ) :
    decorated c T x y =
      [(c 0 0, T.pieces, []), (c 0 1, T.pieces, [(x, 1)]), (c 1 0, T.pieces, [(y, 1)])] :=
  rfl

/-- A decoration has several terms. -/
theorem one_lt_length_decorated {N : ℕ} (hN : 2 ≤ N) (c : ℕ → ℕ → SymPoly N ℤ) (T : LocalTerm N)
    (x y : (ℝ × ℝ) × ℝ) : 1 < (decorated c T x y).length := by
  have h : N ∈ (List.range N).map fun i => N - i :=
    List.mem_map.2 ⟨0, List.mem_range.2 (by omega), Nat.sub_zero N⟩
  refine lt_of_lt_of_le hN ((List.single_le_sum (fun _ _ => Nat.zero_le _) _ h).trans_eq ?_)
  rw [decorated, List.length_flatMap]
  exact congrArg List.sum (List.map_congr_left fun _ _ =>
    ((List.length_map _).trans List.length_range).symm)

/-- **Which way is decorated.**  In the entries of a first move a positive curl is made by one foam
and removed by a decorated one, a negative curl is made by a decorated foam and removed by one. -/
theorem exists_isFirstMove : ∀ N : ℕ, 2 ≤ N → ∀ pos : Bool, ∃ (D D' : DrawnDiagram)
    (U : Set (ℝ × ℝ)) (tf tg : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N)) (c : Fin D'.numCrossings),
      IsFirstMove D D' U c ∧ HasFirstEntries D' c tf tg ∧ (D'.IsPositive c ↔ pos = true) ∧
        ((tf 0 0).length = 1 ↔ pos = true) ∧ ((tg 0 0).length = 1 ↔ pos = false) := by
  intro N hN pos
  have h := StandardCurl.hasFirstEntries N pos
  have sign := StandardCurl.isPositive_curl pos (0 : Fin 1)
  obtain ⟨hp, hn⟩ := h.1 (0 : Fin 1) rfl
  refine ⟨_, _, _, _, _, (0 : Fin 1), StandardCurl.isFirstMove pos, h, sign, ?_⟩
  cases pos
  · obtain ⟨⟨c, T, A, B, -, -, x, -, y, -, e⟩, T', A', B', -, e'⟩ := hn (by simp [sign])
    rw [e, e']
    exact ⟨iff_of_false (one_lt_length_decorated hN ..).ne' (by simp), by simp⟩
  · obtain ⟨⟨T', A', B', -, e'⟩, c, T, A, B, -, -, x, -, y, -, e⟩ := hp (sign.2 rfl)
    rw [e, e']
    exact ⟨by simp, iff_of_false (one_lt_length_decorated hN ..).ne' (by simp)⟩

/-- **The map of a first or second move is unique up to homotopy**, so on homology there is one. -/
theorem isHomotopic_of_isReidemeisterMap : ∀ N : ℕ, 2 ≤ N → ∀ (D D' : DrawnDiagram)
    (U : Set (ℝ × ℝ)), D.numCrossings ≠ D'.numCrossings → ∀ f f' : GradedChainMap N D D' 0,
    IsReidemeisterMap U f → IsReidemeisterMap U f' →
    FoamKom.IsHomotopic f f' ∧ ∀ (k : Type) [CommRing k], f.homologyMap k = f'.homologyMap k := by
  intro N hN D D' U hne f f' hf hf'
  have h := FurtherTheory.isHomotopic_of_isReidemeisterMap hN hne hf hf'
  exact ⟨h, fun k _ => FoamKom.homologyMap_eq_of_isHomotopic h⟩

/-- The map of every move is an isomorphism on homology that keeps each bidegree and is onto it, and
a map of the move backwards is inverse to it up to homotopy. -/
theorem homologyMap_of_isReidemeisterMap : ∀ (N : ℕ) (D D' : DrawnDiagram) (U : Set (ℝ × ℝ))
    (f : GradedChainMap N D D' 0), IsReidemeisterMap U f →
    (∃ g : GradedChainMap N D' D 0, IsReidemeisterMap U g ∧ f.IsHomotopyInverse g) ∧
      ∀ (k : Type) [CommRing k], Function.Bijective (f.homologyMap k) ∧
        ∀ p, (KhR.part N k D p).map (f.homologyMap k) = KhR.part N k D' p := by
  intro N D D' U f hf
  obtain ⟨g, hg, h⟩ := hf.exists_inverse
  refine ⟨⟨g, hg, h⟩, fun k _ => ⟨LinkHomologyTest.homologyMap_bijective f g h,
    fun p => le_antisymm ?_ fun y hy => ?_⟩⟩
  · rintro _ ⟨x, hx, rfl⟩
    simpa using LinkHomologyTest.homologyMap_mem_part f p hx
  · exact ⟨g.homologyMap k y, by simpa using LinkHomologyTest.homologyMap_mem_part g p hy,
      LinearMap.congr_fun (LinkHomologyTest.homologyMap_homotopyInverse N k _ _ f g h).2 y⟩

/-- Second moves of parallel strands have maps in both directions, whichever strand is on top. -/
theorem exists_parallelMove : ∀ (N : ℕ) (pos : Bool),
    (∃ f : GradedChainMap N StandardBigon.strands (StandardBigon.bigon pos) 0,
      IsReidemeisterMap StandardBigon.disc f) ∧
      ∃ f : GradedChainMap N (StandardBigon.bigon pos) StandardBigon.strands 0,
        IsReidemeisterMap StandardBigon.disc f := fun N pos =>
  have ⟨f, hf⟩ := (StandardBigon.hasLocalMaps N pos).1 _ _ 0 (StandardBigon.agreeOutside pos)
    (sameInside_refl _ _ 0) (sameInside_refl _ _ 0)
  ⟨⟨f, hf⟩, hf.exists_inverse.imp fun _ h => h.1⟩

/-- So there are moves that remove two crossings. -/
theorem exists_move_removing : ∀ N : ℕ, ∃ (D D' : DrawnDiagram) (U : Set (ℝ × ℝ))
    (f : GradedChainMap N D D' 0), D.numCrossings = D'.numCrossings + 2 ∧ IsReidemeisterMap U f :=
  fun N =>
    have ⟨f, hf⟩ := (exists_parallelMove N true).2
    ⟨_, _, _, f, rfl, hf⟩

/-- Second moves of antiparallel strands have maps. -/
theorem exists_antiparallelMove : ∀ N : ℕ, 0 < N → ∀ l : Bool,
    ∃ f : GradedChainMap N (StandardAntiBigon.strands l) (StandardAntiBigon.bigon l false) 0,
      IsReidemeisterMap StandardBigon.disc f := fun _ hN l =>
  (StandardAntiBigon.hasLocalMaps hN l).1 _ _ 0 (StandardAntiBigon.agreeOutside l false)
    (sameInside_refl _ _ 0) (sameInside_refl _ _ 0)

/-- **The sign of a move is determined**: minus the map of a move is no map of a move, over any
disc. -/
theorem not_isReidemeisterMap_neg : ∀ N : ℕ, 2 ≤ N → ∀ (D D' : DrawnDiagram) (U V : Set (ℝ × ℝ))
    (f f' : GradedChainMap N D D' 0), IsReidemeisterMap U f → (∀ i, f'.toFun i = -f.toFun i) →
      ¬ IsReidemeisterMap V f' := by
  intro N hN D D' U V f f' hf h hf'
  have := FurtherTheory.eq_one_of_isReidemeisterMap hN hf hf' (a := -1) fun i => by
    rw [h, neg_one_zsmul]
  norm_num at this

/-- **The sign of a decorated map.**  A negative curl is made by foams of which the one with `N - 1`
dots on the sheet has the coefficient `-1`. -/
theorem exists_decoratedCup : ∀ N : ℕ, 2 ≤ N →
    ∃ (f : GradedChainMap N StandardCurl.strand (StandardCurl.curl false) 0)
      (t : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N)) (T : LocalTerm N) (x : (ℝ × ℝ) × ℝ),
      IsReidemeisterMap StandardCurl.disc f ∧ IsLocalMapWith StandardCurl.disc 0 t f ∧
        T ∈ t 0 0 ∧ T.coeff = -1 ∧ T.dots = List.replicate (N - 1) (x, 1) := by
  intro N hN
  have ht := StandardCurl.isTangleEquivalence hN false
  obtain ⟨f, -, hf, -⟩ := ht _ _ 0 (StandardCurl.agreeOutside false) (sameInside_refl _ _ 0)
    (sameInside_refl _ _ 0)
  have he := StandardCurl.hasFirstEntries N false
  obtain ⟨c, T, A, B, hc, -, x, -, y, -, e⟩ := ((he.1 (0 : Fin 1) rfl).2 (by
    simp [StandardCurl.isPositive_curl])).1
  refine ⟨f, _, (c 0 (N - 1), T.pieces, List.replicate (N - 1) (x, 1)), x,
    ⟨0, _, _, StandardCurl.agreeOutside false, hf, ht, .inl ⟨StandardCurl.isFirstMove false, he⟩⟩,
    hf, ?_, ?_, rfl⟩
  · rw [e]
    exact List.mem_flatMap.2 ⟨0, List.mem_range.2 (by omega),
      List.mem_map.2 ⟨N - 1, List.mem_range.2 (by omega), rfl⟩⟩
  · show c 0 (N - 1) = -1
    rw [Supplements.isNeckCutting_iff.1 hc 0 (N - 1) (by omega)]
    congr 1
    refine Subtype.ext ?_
    simp [CurlMaps.rootSym, Vinyl.rootCoeff, show N - (1 + (N - 1)) = 0 by omega]

open StandardBigon FurtherProofs.LasagnaBraid in
/-- **Clasped strands are not moved apart.**  If each of two strands is above the other once, no
chain map from the strands apart is that of a second move. -/
theorem not_isReidemeisterMap_clasp {N : ℕ} (pos : Bool)
    (f : GradedChainMap N strands (switchAt (bigon pos) {(0 : Fin 2)}) 0) :
    ¬ IsReidemeisterMap disc f := by
  intro hf
  obtain ⟨-, h', -, ⟨hc, hx⟩, -⟩ := lieInSameLayers_of_isReidemeisterMap N _ _ _ f hf
    (show (2 : ℕ) ≠ 0 + 1 by norm_num) (show (0 : ℕ) ≠ 2 + 1 by norm_num)
  have next : ∀ e : Fin 10, e ∈ ([0, 1, 2, 5, 6, 7] : List (Fin 10)) →
      h' (intPoint (bigonPoints (bigonNext e))) = h' (intPoint (bigonPoints e)) := fun e he =>
    hc e ((inDisc_bigon pos e).2 he)
  have n₀ := next 0 (by decide)
  have n₁ := next 1 (by decide)
  have n₅ := next 5 (by decide)
  have n₆ := next 6 (by decide)
  simp only [bigonPoints, bigonNext, Matrix.cons_val] at n₀ n₁ n₅ n₆
  have inside := fun e he => (inDisc_bigon pos e).2 he
  cases pos
  · have x₀ : h' (intPoint (24, 0)) < h' (intPoint (0, 0)) := hx (0 : Fin 2) (inside 0 (by decide))
    have x₁ : h' (intPoint (24, 20)) < h' (intPoint (0, 20)) :=
      hx (1 : Fin 2) (inside 7 (by decide))
    omega
  · have x₀ : h' (intPoint (0, 0)) < h' (intPoint (24, 0)) := hx (0 : Fin 2) (inside 5 (by decide))
    have x₁ : h' (intPoint (0, 20)) < h' (intPoint (24, 20)) :=
      hx (1 : Fin 2) (inside 2 (by decide))
    omega

/-- The segments of a hexagon through the four ends of the strands of the standard bigon. -/
def hexagonSegments : List ((ℤ × ℤ) × ℤ × ℤ) :=
  [((0, 0), (24, 0)), ((24, 0), (48, 16)), ((48, 16), (24, 32)), ((24, 32), (0, 32)),
    ((0, 32), (-24, 16)), ((-24, 16), (0, 0))]

/-- They are the segments of a diagram without crossings. -/
theorem isPicture_hexagon : Lattice.IsPicture [] hexagonSegments where
  tail_injective := by decide
  head_injective := by decide
  exists_next := by decide
  exists_prev := by decide
  ne := by decide
  strand := fun x => x.1.elim0
  meet := by decide +kernel
  quad_edge := fun c => c.elim0
  quad_quad := fun c => c.elim0

/-- The hexagon. -/
noncomputable abbrev hexagon : DrawnDiagram :=
  Lattice.diagram [] hexagonSegments (fun c => c.elim0) isPicture_hexagon

/-- **Strands are not reconnected.**  The standard antiparallel bigon and the hexagon agree outside
the disc, but no chain map between them is that of a second move: the strands of the hexagon join
the ends otherwise. -/
theorem not_isReidemeisterMap_hexagon {N : ℕ} :
    AgreeOutside (StandardAntiBigon.bigon true false) hexagon StandardBigon.disc 0 ∧
      ∀ f : GradedChainMap N (StandardAntiBigon.bigon true false) hexagon 0,
        ¬ IsReidemeisterMap StandardBigon.disc f := by
  have mem : ∀ e : Fin 6, InDisc hexagon StandardBigon.disc e ↔ e ∈ ([0, 3] : List (Fin 6)) := by
    intro e
    fin_cases e <;> simp [InDisc, StandardBigon.disc, roundDisc, intPoint, Lattice.seg,
      Lattice.segments, hexagonSegments] <;> norm_num
  have mem' := StandardAntiBigon.inDisc_bigon true false
  constructor
  · refine ⟨strictConvex_roundDisc _ _, isCompact_roundDisc _ _, ⟨(12, 16), lt_mem_interior (by
      norm_num)⟩, fun _ => rfl, fun _ => rfl, StandardAntiBigon.fitsDisc_bigon true false,
      ⟨le_rfl, fun (e : Fin 6) => ?_, fun c => c.elim0, fun c => c.elim0⟩,
      Set.ext fun x => ⟨?_, ?_⟩, fun _ c => c.elim0⟩
    · by_cases h : InDisc hexagon StandardBigon.disc e
      · exact .inl h
      · refine .inr (StandardAntiBigon.segment_outside' ?_)
        rw [mem] at h
        revert h e
        decide
    · rintro ⟨e, he, rfl⟩
      rw [mem'] at he
      have : e = (3 : Fin 10) ∨ e = (4 : Fin 10) ∨ e = (8 : Fin 10) ∨ e = (9 : Fin 10) := by
        revert he e
        decide
      rcases this with rfl | rfl | rfl | rfl
      exacts [⟨(4 : Fin 6), (mem 4).not.2 (by decide), rfl⟩,
        ⟨(5 : Fin 6), (mem 5).not.2 (by decide), rfl⟩,
        ⟨(1 : Fin 6), (mem 1).not.2 (by decide), rfl⟩,
        ⟨(2 : Fin 6), (mem 2).not.2 (by decide), rfl⟩]
    · rintro ⟨e, he, rfl⟩
      change Fin 6 at e
      rw [mem] at he
      have : e = (4 : Fin 6) ∨ e = (5 : Fin 6) ∨ e = (1 : Fin 6) ∨ e = (2 : Fin 6) := by
        revert he e
        decide
      rcases this with rfl | rfl | rfl | rfl
      exacts [⟨(3 : Fin 10), (mem' 3).not.2 (by decide), rfl⟩,
        ⟨(4 : Fin 10), (mem' 4).not.2 (by decide), rfl⟩,
        ⟨(8 : Fin 10), (mem' 8).not.2 (by decide), rfl⟩,
        ⟨(9 : Fin 10), (mem' 9).not.2 (by decide), rfl⟩]
  · intro f hf
    obtain ⟨h, h', ⟨hc, hx⟩, ⟨hc', -⟩, he⟩ := lieInSameLayers_of_isReidemeisterMap N _ _ _ f hf
      (by simp) (by simp)
    have out : ∀ p : ℤ × ℤ, p = (0, 0) ∨ p = (24, 0) → h (intPoint p) = h' (intPoint p) := by
      rintro p (rfl | rfl)
      · exact he fun hi => Set.eq_empty_iff_forall_notMem.1 (StandardAntiBigon.segment_outside'
          (a := (0, 0)) (b := (-24, 16)) (by decide)) _ ⟨left_mem_segment _ _ _, hi⟩
      · exact he fun hi => Set.eq_empty_iff_forall_notMem.1 (StandardAntiBigon.segment_outside'
          (a := (24, 0)) (b := (48, 16)) (by decide)) _ ⟨left_mem_segment _ _ _, hi⟩
    have e₀ := out (0, 0) (.inl rfl)
    have e₁ := out (24, 0) (.inr rfl)
    have e₂ : h' (intPoint (24, 0)) = h' (intPoint (0, 0)) :=
      hc' (0 : Fin 6) ((mem 0).2 (by decide))
    have e₃ : h (intPoint (24, 0)) = h (intPoint (0, 12)) :=
      hc (7 : Fin 10) ((mem' 7).2 (by decide))
    have e₄ : h (intPoint (0, 12)) < h (intPoint (0, 0)) :=
      hx (0 : Fin 2) ((mem' 0).2 (by decide))
    omega

/-- **A move changes the diagram**: no chain map from a diagram to itself is the map of a move. -/
theorem not_isReidemeisterMap_self : ∀ (N : ℕ) (D : DrawnDiagram) (U : Set (ℝ × ℝ))
    (f : GradedChainMap N D D 0), ¬ IsReidemeisterMap U f := by
  rintro N D U f ⟨m, tf, tg, hA, -, -, h⟩
  rcases h with ⟨⟨h, h'⟩, -⟩ | ⟨⟨h, h'⟩, -⟩ | ⟨⟨h, h', -⟩, -⟩ | ⟨⟨h, h', -⟩, -⟩ |
    ⟨c, c', ⟨hs, -, -, hc, hc', hm⟩, -⟩
  · exact absurd (h.1.symm.trans h'.1) (by omega)
  · exact absurd (h.1.symm.trans h'.1) (by omega)
  · exact absurd (h.1.symm.trans h'.1) (by omega)
  · exact absurd (h.1.symm.trans h'.1) (by omega)
  have hfit := hA.2.2.2.2.2.1
  obtain rfl := internalCrossing_unique hfit hs (le_of_inDisc hA.1 hfit hc.1)
    (le_of_inDisc hA.1 hfit hc'.1) hc hc'
  exact iff_not_self hm

open ThirdMove StagedLoops in
/-- **The third move is the one at `y = 0`.**  In the standard third move, whose crossings are
positive, the strand from the left passes in front of the crossing `2`, on the other side `0`.  Its
map does not lead both from resolutions without a thick edge at this crossing to some with one and
from resolutions with one to some without. -/
theorem component_thirdMove {N : ℕ} {f : GradedChainMap N (side true) (side false) 0}
    (hf : IsReidemeisterMap disc f) :
    (∀ (r : (side true).State) (r' : (side false).State), (r (2 : Fin 3) : ℕ) = 0 →
      (r' (0 : Fin 3) : ℕ) = 1 → f.component r r' = 0) ∨
      ∀ (r : (side true).State) (r' : (side false).State), (r (2 : Fin 3) : ℕ) = 1 →
        (r' (0 : Fin 3) : ℕ) = 0 → f.component r r' = 0 := by
  obtain ⟨m, tf, tg, hA, hf, -, hm⟩ := hf
  obtain ⟨c, c', ⟨hk, hk', -, hc, hc', -⟩, -, -, hfil, -⟩ :
      ∃ c c', IsThirdMove (side true) (side false) disc m c c' ∧ HasThirdEntries m c c' tf tg := by
    rcases hm with ⟨⟨h, h'⟩, -⟩ | ⟨⟨h', h⟩, -⟩ | ⟨⟨h, h', -⟩, -⟩ | ⟨⟨h', h, -⟩, -⟩ | h
    on_goal 5 => exact h
    all_goals exact absurd (h.1.symm.trans h'.1) (by omega)
  obtain rfl : m = 0 := by
    have : 3 = m + 3 := hk.1
    omega
  have e : c = (2 : Fin 3) := internalCrossing_unique hA.2.2.2.2.2.1 hk (Nat.zero_le _)
    (Nat.zero_le _) hc (isInternalCrossing_side rfl)
  have e' : c' = (0 : Fin 3) := internalCrossing_unique hA.2.2.2.2.2.2.1 hk' (Nat.zero_le _)
    (Nat.zero_le _) hc' (isInternalCrossing_side rfl)
  have sign : ∀ l c, (side l).crossingSign c = 1 := fun l c => if_pos (isPositive_side l c)
  have zero : ∀ (r : (side true).State) (r' : (side false).State),
      tf (innerState (side true) 0 r) (innerState (side false) 0 r') = [] →
        f.component r r' = 0 := by
    intro r r' e
    have h := (hf r r').2 fun _ _ _ h => absurd h (Nat.not_lt_zero _)
    rw [e] at h
    obtain ⟨_, -, h⟩ := h
    simpa using h
  have val : ∀ {E : DrawnDiagram} (s : E.State) (b : Fin E.numCrossings),
      innerState E 0 s ((b : ℕ) - 0) = s b := fun s b =>
    (dif_pos (show 0 + ((b : ℕ) - 0) < _ by omega)).trans
      (congrArg (fun b => (s b : ℕ)) (Fin.ext (Nat.zero_add _)))
  refine hfil.imp (fun h r r' hr hr' => zero r r' (h _ _ ?_)) fun h r r' hr hr' =>
    zero r r' (h _ _ ?_)
  · rw [sign, sign, val, val, show (r c : ℕ) = 0 from e ▸ hr, show (r' c' : ℕ) = 1 from e' ▸ hr']
    norm_num
  · rw [sign, sign, val, val, show (r c : ℕ) = 1 from e ▸ hr, show (r' c' : ℕ) = 0 from e' ▸ hr']
    norm_num

/-- **Third moves have maps.** -/
theorem exists_thirdMove : ∀ N : ℕ,
    ∃ f : GradedChainMap N (ThirdMove.side true) (ThirdMove.side false) 0,
      IsReidemeisterMap ThirdMove.disc f := fun N =>
  (ThirdMove.hasLocalMaps_side N).1 _ _ 0 ThirdMove.agreeOutside_side (sameInside_refl _ _ 0)
    (sameInside_refl _ _ 0)

/-- So there are moves that keep the number of crossings. -/
theorem exists_move_same_crossings : ∀ N : ℕ,
    ∃ (D D' : DrawnDiagram) (U : Set (ℝ × ℝ)) (f : GradedChainMap N D D' 0),
      D'.numCrossings = D.numCrossings ∧ IsReidemeisterMap U f := fun N =>
  let ⟨f, hf⟩ := exists_thirdMove N
  ⟨_, _, _, f, rfl, hf⟩

open StandardCurl in
/-- **The source's matrices of first moves are maps of the move**: for a positive curl the cup and,
back, the decorated cap, for a negative one the decorated cup and the cap. -/
theorem exists_firstMatrix : ∀ (N : ℕ) [NeZero N] (left pos : Bool),
    ∃ (f : GradedChainMap N (firstStrand left) (firstCurl left pos) 0) (g : GradedChainMap N _ _ 0),
      HasFirstMatrix f g ∧ IsReidemeisterMap disc f ∧ IsReidemeisterMap disc g :=
  fun N _ left pos =>
    have ⟨f, g, h⟩ := exists_hasFirstMatrix N (agreeOutside_firstCurl left pos)
      (sameInside_refl _ _ 0) (sameInside_refl _ _ 0)
    ⟨f, g, h, h.isReidemeisterMap⟩

open StandardBigon in
/-- **So are those of second moves**: identities, and zips after which a digon is opened. -/
theorem exists_secondMatrix : ∀ (N : ℕ) (pos : Bool),
    ∃ (f : GradedChainMap N strands (bigon pos) 0) (g : GradedChainMap N _ _ 0),
      HasSecondMatrix 0 f g ∧ IsReidemeisterMap disc f ∧ IsReidemeisterMap disc g := fun _ pos =>
  have ⟨f, g, h⟩ := exists_hasSecondMatrix (agreeOutside pos) (sameInside_refl _ _ 0)
    (sameInside_refl _ _ 0)
  ⟨f, g, h, h.isReidemeisterMap⟩

open ThirdMove KhovanovStudies.LasagnaBraid in
/-- **So are those of third moves**, at `y = 0`: the strand passes behind the others if `u`, and
their crossing is negative if `s`. -/
theorem exists_thirdMatrix : ∀ (N : ℕ) (u s : Bool),
    ∃ f : GradedChainMap N (switchedSide (side true) 0 ![u, u, s])
        (switchedSide (side false) 0 ![s, u, u]) 0,
      HasThirdMatrix f ∧ IsReidemeisterMap disc f := fun N u s =>
  have ⟨f, h⟩ := exists_hasThirdMatrix N u s (sameInside_refl _ _ 0) (sameInside_refl _ _ 0)
    agreeOutside_side
  ⟨f, h, h.isReidemeisterMap⟩

open StandardCurl in
/-- **A first move has no other maps**: a chain map is one exactly if it is the source's matrix. -/
theorem isReidemeisterMap_iff_firstMatrix : ∀ N : ℕ, 2 ≤ N → ∀ left pos : Bool,
    ∃ (f : GradedChainMap N (firstStrand left) (firstCurl left pos) 0) (g : GradedChainMap N _ _ 0),
      HasFirstMatrix f g ∧ (∀ f', IsReidemeisterMap disc f' ↔ f' = f) ∧
        ∀ g', IsReidemeisterMap disc g' ↔ g' = g := fun N hN left pos =>
  have : NeZero N := ⟨by omega⟩
  have ⟨f, g, h, _⟩ := exists_firstMatrix N left pos
  ⟨f, g, h, fun _ => (h.isReidemeisterMap_iff (g' := g) hN).1,
    fun _ => (h.isReidemeisterMap_iff (f' := f) hN).2⟩

open StandardBigon in
/-- **Nor has a second move** of strands that run the same way. -/
theorem isReidemeisterMap_iff_secondMatrix : ∀ N : ℕ, 2 ≤ N → ∀ pos : Bool,
    ∃ (f : GradedChainMap N strands (bigon pos) 0) (g : GradedChainMap N _ _ 0),
      HasSecondMatrix 0 f g ∧ (∀ f', IsReidemeisterMap disc f' ↔ f' = f) ∧
        ∀ g', IsReidemeisterMap disc g' ↔ g' = g := fun N hN pos =>
  have ⟨f, g, h, _⟩ := exists_secondMatrix N pos
  ⟨f, g, h, fun _ => (h.isReidemeisterMap_iff (g' := g) hN).1,
    fun _ => (h.isReidemeisterMap_iff (f' := f) hN).2⟩

/-- The map of an isotopy is determined by the isotopy and the renumbering, whatever isotopy that
ends like it and whatever foams over that one takes. -/
theorem eq_of_isIsotopyMap {N : ℕ} {D D' : DrawnDiagram} {ψ : PlaneIsotopy}
    {σ : Fin D.numCrossings ≃ Fin D'.numCrossings} {F G : GradedChainMap N D D' 0}
    (hF : IsIsotopyMap ψ σ F) (hG : IsIsotopyMap ψ σ G) (i : ℤ) : F.toFun i = G.toFun i :=
  hF.toFun_eq hG i

/-- If the traces of an isotopy are foams, its map is made of these traces: the second isotopy,
which comes after it, is only needed for isotopies that bend segments or move at all times. -/
theorem isIsotopyMap_iff_of_traces {N : ℕ} {D D' : DrawnDiagram} {ψ : PlaneIsotopy}
    {σ : Fin D.numCrossings ≃ Fin D'.numCrossings} {F : GradedChainMap N D D' 0}
    (hψ : ∀ r r', (∀ c, (r c : ℕ) = r' (σ c)) →
      ∃ W : FoamBetween (D.resolution r) (D'.resolution r'), IsTraceFoam ψ W) :
    IsIsotopyMap ψ σ F ↔ IsTracingMap ψ σ F :=
  isIsotopyMap_iff_isTracingMap hψ

/-- The map of a flat piece is determined by the piece and the disc under it. -/
theorem eq_of_isFlatMap {N : ℕ} {D D' : DrawnDiagram} {d : ℤ} {U : Set (ℝ × ℝ)} {T : LocalTerm N}
    {F G : GradedChainMap N D D' d} (hF : IsFlatMap U T F) (hG : IsFlatMap U T G) (i : ℤ) :
    F.toFun i = G.toFun i :=
  FlatMap.toFun_eq_of_relHomeomorph (f := id) (g := id) hF hG
    ⟨continuousOn_id, continuousOn_id, fun _ h => h, fun _ h => h, fun _ _ => rfl, fun _ _ => rfl,
      fun _ _ => rfl, fun _ _ => rfl⟩ i

end

end FoamCat.MoveMapsSanity

namespace Supplements.MoveMapsSanity

open FoamCat GlFoam GlFoam.Witness FoamCat.MoveMapsSanity

noncomputable section

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- **Decorations.**  The coefficients of neck cutting are minus those of the product of the
`T - xⱼ`.  So at `xⱼ = 0` the coefficient of `Y ^ i X ^ k` is minus one if `i + k = N - 1` and else
zero. -/
theorem isNeckCutting_iff_coeff : ∀ (N : ℕ) (c : ℕ → ℕ → SymPoly N ℤ),
    (IsNeckCutting N c ↔ ∀ i k, i + k < N → (c i k).1 = -(∏ j : Fin N, (Polynomial.X -
      Polynomial.C (MvPolynomial.X j : MvPolynomial (Fin N) ℤ))).coeff (i + k + 1)) ∧
      (IsNeckCutting N c → ∀ i k, i + k < N →
        MvPolynomial.constantCoeff (c i k).1 = if i + k + 1 = N then -1 else 0) := by
  intro N c
  have root : ∀ m ≤ N, (CurlMaps.rootSym N m).1 = (∏ j : Fin N, (Polynomial.X -
      Polynomial.C (MvPolynomial.X j : MvPolynomial (Fin N) ℤ))).coeff m := fun m hm => by
    rw [Finset.prod_eq_multiset_prod]
    have h := Multiset.prod_X_sub_C_coeff
      (Finset.univ.val.map fun j : Fin N => (MvPolynomial.X j : MvPolynomial (Fin N) ℤ))
      (k := m) (by simpa using hm)
    rw [Multiset.map_map] at h
    refine Eq.trans ?_ h.symm
    simp [CurlMaps.rootSym, Vinyl.rootCoeff, MvPolynomial.esymm_eq_multiset_esymm]
  have key : IsNeckCutting N c ↔ ∀ i k, i + k < N → (c i k).1 = -(∏ j : Fin N, (Polynomial.X -
      Polynomial.C (MvPolynomial.X j : MvPolynomial (Fin N) ℤ))).coeff (i + k + 1) := by
    refine isNeckCutting_iff.trans
      (forall_congr' fun i => forall_congr' fun k => forall_congr' fun h => ?_)
    rw [← root _ (by omega), Subtype.ext_iff, add_right_comm]
    rfl
  refine ⟨key, fun h i k hk => ?_⟩
  rw [key.1 h i k hk, map_neg, ← Polynomial.coeff_map, Polynomial.map_prod]
  simp [Polynomial.coeff_X_pow, neg_ite]

/-- **An isotopy with a map carries every resolution** onto the matched one. -/
theorem image_webSupport {N : ℕ} {D D' : DrawnDiagram} {ψ : PlaneIsotopy}
    {σ : Fin D.numCrossings ≃ Fin D'.numCrossings} {F : GradedChainMap N D D' 0}
    (hF : IsIsotopyMap ψ σ F) (r : D.State) (r' : D'.State) (hr : ∀ c, (r c : ℕ) = r' (σ c)) :
    ψ.toFun 1 '' webSupport (D.resolution r) = webSupport (D'.resolution r') :=
  IsIsotopyMap.image_webSupport hF hr

/-- The isotopy that lifts the points between the two strands of a smoothed curl. -/
def lift : PlaneIsotopy :=
  ⟨fun t =>
    { toFun := fun x => (x.1, x.2 + t * max 0 (1 / 2 - |x.1 - 1|))
      invFun := fun x => (x.1, x.2 - t * max 0 (1 / 2 - |x.1 - 1|))
      left_inv := fun x => by simp
      right_inv := fun x => by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop },
    by simp only [Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk]; fun_prop, fun x => by simp⟩

open ResolutionValues ResolutionPieces IntegerWebs in
/-- The points of a resolution of a curl. -/
theorem mem_webSupport_curl {r : (curl true 1 one_pos).State} {z : ℝ × ℝ} :
    z ∈ webSupport ((curl true 1 one_pos).resolution r) ↔ ∃ x, curlThickness 1 (r 0) x ≠ 0 ∧
      z ∈ segment ℝ (halfPoint (curlStart x)) (halfPoint (curlEnd x)) := by
  let D := curl true 1 one_pos
  simp only [← curl_piece_thickness r, ← (curl_piece_ends (pos := true) (hk := one_pos) _).1,
    ← (curl_piece_ends (pos := true) (hk := one_pos) _).2]
  constructor
  · intro h
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 h
    exact ⟨D.pieceAt r i, D.pieceThickness_pieceAt r i, hi⟩
  · rintro ⟨x, hx, hz⟩
    obtain ⟨i, h₁, h₂, -⟩ := exists_segment D r x hx
    exact Set.mem_iUnion.2 ⟨i, by rwa [h₁, h₂]⟩

open ResolutionValues in
/-- The lifting moves no point of the smoothed curl. -/
theorem lift_eq {r : (curl true 1 one_pos).State} (hr : (r 0 : ℕ) = 0) {z : ℝ × ℝ}
    (hz : z ∈ webSupport ((curl true 1 one_pos).resolution r)) (t : ℝ) : lift.toFun t z = z := by
  rw [mem_webSupport_curl, hr] at hz
  obtain ⟨x, hx, a, b, ha, hb, hab, rfl⟩ := hz
  have key : ∀ x, curlThickness 1 0 x ≠ 0 → (curlStart x).1 ≤ 1 ∧ (curlEnd x).1 ≤ 1 ∨
      3 ≤ (curlStart x).1 ∧ 3 ≤ (curlEnd x).1 := by decide +kernel
  suffices h : ∀ s : ℝ, s ≤ 1 / 2 ∨ 3 / 2 ≤ s → max 0 (1 / 2 - |s - 1|) = 0 by
    refine Prod.ext rfl ((congrArg (fun s => _ + t * s) (h _ ?_)).trans (by simp))
    rcases key x hx with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · left
      have h₁ : ((curlStart x).1 : ℝ) ≤ 1 := by exact_mod_cast h₁
      have h₂ : ((curlEnd x).1 : ℝ) ≤ 1 := by exact_mod_cast h₂
      simp [IntegerWebs.halfPoint]
      nlinarith
    · right
      have h₁ : (3 : ℝ) ≤ (curlStart x).1 := by exact_mod_cast h₁
      have h₂ : (3 : ℝ) ≤ (curlEnd x).1 := by exact_mod_cast h₂
      simp [IntegerWebs.halfPoint]
      nlinarith
  rintro s (h | h)
  · rw [max_eq_left]
    rw [abs_of_nonpos (by linarith)]
    linarith
  · rw [max_eq_left]
    rw [abs_of_nonneg (by linarith)]
    linarith

open ResolutionValues in
/-- **All resolutions count.**  The lifting carries the curl onto itself and moves no point of its
smoothing.  But it moves the resolution with a thick edge, so it has no map. -/
theorem not_isIsotopyMap_lift :
    CarriesDiagram (curl true 1 one_pos) (curl true 1 one_pos) lift (Equiv.refl (Fin 1)) ∧
      ∀ (N : ℕ) (F : GradedChainMap N (curl true 1 one_pos) (curl true 1 one_pos) 0),
        ¬ IsIsotopyMap lift (Equiv.refl (Fin 1)) F := by
  refine ⟨carriesDiagram_refl.congr fun x hx => (lift_eq (r := 0) rfl
    (markedSupport_subset_webSupport (fun _ => rfl) 0 hx) 1).symm, fun N F hF => ?_⟩
  let r : (curl true 1 one_pos).State := fun c => ⟨1, by
    simp [DrawnDiagram.leftColour, DrawnDiagram.rightColour]⟩
  have h : lift.toFun 1 (1, 1 / 2) ∈ webSupport ((curl true 1 one_pos).resolution r) := by
    rw [← image_webSupport hF r r fun _ => rfl]
    refine Set.mem_image_of_mem _ (mem_webSupport_curl.2 ⟨.inr (0, 4), by
      simp [curlThickness, ladderLabel, r], 1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num,
      ?_⟩)
    simp [IntegerWebs.halfPoint, curlStart, curlEnd, ladderSource, ladderTarget, curlNode]
    norm_num
  obtain ⟨x, hx, a, b, ha, hb, hab, e⟩ := mem_webSupport_curl.1 h
  have e₁ := congrArg Prod.fst e
  have e₂ := congrArg Prod.snd e
  obtain rfl : a = 1 - b := by linarith
  replace hx : curlThickness 1 1 x ≠ 0 := hx
  clear e h hF
  rcases x with x | ⟨c, x⟩ <;> fin_cases x <;> simp [curlThickness, ladderLabel] at hx <;>
    simp [lift, PlaneIsotopy.toFun, IntegerWebs.halfPoint, curlStart, curlEnd, ladderSource,
      ladderTarget, curlNode] at e₁ e₂ <;> linarith

open LinkPoly.FoamEvaluation

/-- The cup with `i` dots, from the empty diagram to a circle drawn as a square. -/
def cup (r : emptyDiagram.State) (s : (DrawnCurves.diamond true 1 one_pos).State) (i : ℕ) :
    FoamBetween (emptyDiagram.resolution r)
      ((DrawnCurves.diamond true 1 one_pos).resolution s) :=
  FoamBetween.polygonStep
    ((isDiamondWeb_resolution s).isPolygonStep (diamond_resolution_facts r s).1) (dotPower i)

/-- The cap with `k` dots. -/
def cap (r : emptyDiagram.State) (s : (DrawnCurves.diamond true 1 one_pos).State) (k : ℕ) :
    FoamBetween ((DrawnCurves.diamond true 1 one_pos).resolution s)
      (emptyDiagram.resolution r) :=
  FoamBetween.polygonStep
    ((isDiamondWeb_resolution s).isPolygonStep (diamond_resolution_facts r s).1).symm (dotPower k)

/-- **Neck cutting.**  On a circle the identity is the sum of the `c i k` times the cap with `k`
dots followed by the cup with `i` dots. -/
theorem eq_sum_cup_cap {N : ℕ} {c : ℕ → ℕ → SymPoly N ℤ} (hc : IsNeckCutting N c)
    (r : emptyDiagram.State) (s : (DrawnCurves.diamond true 1 one_pos).State)
    (x : StateSpace N ℤ ((DrawnCurves.diamond true 1 one_pos).resolution s)) :
    x = ∑ i ∈ Finset.range N, ∑ k ∈ Finset.range (N - i), c i k •
      StateSpace.foamMap N ℤ (cup r s i) (StateSpace.foamMap N ℤ (cap r s k) x) := by
  refine ((isDiamondWeb_resolution s).eq_sum_cupMap_capMap (diamond_resolution_facts r s).1
    (emptyDiagram.hasIntegralSplitting_resolution N r)
    ((DrawnCurves.diamond true 1 one_pos).hasIntegralSplitting_resolution N s) x).trans ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.sum_neg_distrib]
  symm
  refine Finset.sum_bij' (fun k _ => i + 1 + k) (fun m _ => m - (i + 1)) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    have := Finset.mem_range.1 hk
    exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
  · intro m hm
    have := Finset.mem_Icc.1 hm
    exact Finset.mem_range.2 (by omega)
  · exact fun k _ => Nat.add_sub_cancel_left _ _
  · exact fun m hm => Nat.add_sub_cancel' (Finset.mem_Icc.1 hm).1
  · intro k hk
    have := Finset.mem_range.1 hk
    rw [isNeckCutting_iff.1 hc i k (by omega), neg_smul, Nat.add_sub_cancel_left]
    rfl

/-- The entries of a triangular array, listed by rows, are named by their places. -/
theorem exists_sum_eq {α β M : Type*} [AddCommMonoid M] {N : ℕ} (hN : 0 < N) (e : ℕ → ℕ → α)
    (R : α → β → Prop) (F : α → β → M) {L : List α}
    (hL : L = (List.range N).flatMap fun i => (List.range (N - i)).map (e i))
    (W : Fin L.length → β) (hW : ∀ k, R (L.get k) (W k)) :
    ∃ V : ℕ → ℕ → β, (∀ i k, i + k < N → R (e i k) (V i k)) ∧
      ∑ k, F (L.get k) (W k) =
        ∑ i ∈ Finset.range N, ∑ k ∈ Finset.range (N - i), F (e i k) (V i k) := by
  classical
  let S : List (ℕ × ℕ) := (List.range N).flatMap fun i => (List.range (N - i)).map (Prod.mk i)
  have hS : ∀ p : ℕ × ℕ, p ∈ S ↔ p.1 + p.2 < N := fun p => by
    simp only [S, List.mem_flatMap, List.mem_range, List.mem_map]
    constructor
    · rintro ⟨i, hi, k, hk, rfl⟩
      exact Nat.add_lt_of_lt_sub' hk
    · exact fun h => ⟨p.1, by omega, p.2, by omega, rfl⟩
  have hnd : S.Nodup := by
    refine List.nodup_flatMap.2 ⟨fun i _ => List.nodup_range.map fun _ _ h => congrArg Prod.snd h,
      List.nodup_range.imp fun {i j} h => ?_⟩
    simp only [Function.onFun, List.disjoint_left, List.mem_map]
    rintro _ ⟨k, -, rfl⟩ ⟨l, -, h'⟩
    exact h (congrArg Prod.fst h').symm
  obtain rfl : L = S.map fun p => e p.1 p.2 := by
    rw [hL, List.map_flatMap]
    simp [Function.comp_def]
  have len : (S.map fun p => e p.1 p.2).length = S.length := List.length_map _
  let V : ℕ × ℕ → β := fun p => if h : p ∈ S then
    W (Fin.cast len.symm ⟨S.idxOf p, List.idxOf_lt_length_iff.2 h⟩) else W ⟨0, by
      rw [len, List.length_pos_iff_exists_mem]; exact ⟨(0, 0), (hS _).2 hN⟩⟩
  have hV : ∀ k : Fin S.length, V (S.get k) = W (Fin.cast len.symm k) := fun k => by
    simp only [V, dif_pos (S.get_mem k)]
    congr 1
    exact Fin.ext (by simp [hnd.idxOf_getElem])
  refine ⟨fun i k => V (i, k), fun i k h => ?_, ?_⟩
  · obtain ⟨n, hn⟩ := List.mem_iff_get.1 ((hS (i, k)).2 h)
    have := hW (Fin.cast len.symm n)
    rw [← hV n, hn] at this
    convert this using 1
    rw [List.get_eq_getElem, List.getElem_map]
    exact congrArg (fun p : ℕ × ℕ => e p.1 p.2) hn.symm
  · rw [← Finset.sum_finset_product S.toFinset (Finset.range N) (fun i => Finset.range (N - i))
      (fun p => by rw [List.mem_toFinset, hS, Finset.mem_range, Finset.mem_range]; omega)
      (f := fun p => F (e p.1 p.2) (V p)), List.sum_toFinset _ hnd, ← Fin.sum_univ_fun_getElem]
    refine Fintype.sum_equiv (finCongr len) _ _ fun k => ?_
    rw [List.get_eq_getElem, List.getElem_map]
    exact congrArg _ (hV (Fin.cast len k)).symm

/-- **The map that makes a negative curl.**  Between the strand and the curl without its thick edge
it is a sum of maps of one foam with dots, `i` on the circle and `k` on the strand for `i + k < N`.
The coefficients are minus those of the product of the `T - xⱼ`, so at `xⱼ = 0` only the terms with
`i + k = N - 1` remain, each with minus one. -/
theorem component_negativeCurl : ∀ (N : ℕ), 0 < N → ∀ (D D' : DrawnDiagram) (U : Set (ℝ × ℝ))
    (f : GradedChainMap N D D' 0), IsReidemeisterMap U f →
      D'.numCrossings = D.numCrossings + 1 → ∀ c : Fin D'.numCrossings, (c : ℕ) = D.numCrossings →
        ¬D'.IsPositive c → ∀ (r : D.State) (r' : D'.State), SameOuter D D' c r r' →
          (r' c : ℕ) = 0 → ∃ (P : _) (x y : (ℝ × ℝ) × ℝ) (a : ℕ → ℕ → SymPoly N ℤ)
            (W : ℕ → ℕ → FoamBetween (D.resolution r) (D'.resolution r')),
              (∀ i k, i + k < N → LocalTerm.IsRealizedBy
                (a i k, P, List.replicate i (y, 1) ++ List.replicate k (x, 1)) U (W i k) ∧
                (a i k).1 = -(∏ j : Fin N, (Polynomial.X -
                  Polynomial.C (MvPolynomial.X j : MvPolynomial (Fin N) ℤ))).coeff (i + k + 1)) ∧
              f.component r r' = ∑ i ∈ Finset.range N, ∑ k ∈ Finset.range (N - i),
                a i k • StateSpace.foamMap N ℤ (W i k) := by
  rintro N hN D D' U f ⟨m, tf, tg, -, hf, -, h⟩ hn c hc hp r r' hr h0
  obtain ⟨hm, h⟩ : D.numCrossings = m ∧ HasFirstEntries D' m tf tg := by
    rcases h with ⟨⟨h, h'⟩, h''⟩ | ⟨⟨h', h⟩, -⟩ | ⟨⟨h, h', -⟩, -⟩ | ⟨⟨h', h, -⟩, -⟩ |
      ⟨-, -, ⟨h, h', -⟩, -⟩
    on_goal 1 => exact ⟨h.1, h''⟩
    all_goals
      have := h.1
      have := h'.1
      omega
  subst hm
  obtain ⟨a, T, A, B, ha, -, x, -, y, -, e⟩ := ((h.1 c hc).2 hp).1
  have inner : innerState D D.numCrossings r = 0 := funext fun i => dif_neg (by omega)
  have inner' : innerState D' D.numCrossings r' = 0 := funext fun i => by
    unfold innerState
    split_ifs with hi
    · obtain rfl : i = 0 := by omega
      exact (congrArg (fun b => (r' b : ℕ)) (Fin.ext hc.symm)).trans h0
    · rfl
  have hW := (hf r r').2 (hc ▸ hr)
  rw [inner, inner', e] at hW
  obtain ⟨W, hW, q⟩ := hW
  obtain ⟨V, hV, q'⟩ := exists_sum_eq hN (fun i k =>
      (a i k, T.pieces, List.replicate i (y, 1) ++ List.replicate k (x, 1)))
    (fun t W => LocalTerm.IsRealizedBy t U W)
    (fun t W => LocalTerm.coeff t • StateSpace.foamMap N ℤ W) rfl W hW
  exact ⟨T.pieces, x, y, a, V, fun i k h =>
    ⟨hV i k h, ((isNeckCutting_iff_coeff N a).1.1 ha) i k h⟩, q.trans q'⟩

/-- So from a square to the same square run backwards the isotopy that does not move has no map. -/
theorem not_isIsotopyMap_reversed : ∀ (N : ℕ)
    (F : GradedChainMap N (DrawnCurves.diamond true 1 one_pos)
      (DrawnCurves.diamond false 1 one_pos) 0),
    ¬ IsIsotopyMap (D := DrawnCurves.diamond true 1 one_pos)
      (D' := DrawnCurves.diamond false 1 one_pos) PlaneIsotopy.refl (Equiv.refl (Fin 0)) F :=
  fun _ _ h => not_carriesDiagram_reversed h.carriesDiagram

/-- **The first move in coordinates.**  A bent strand and one with a curl, each closed by two more
segments. -/
theorem exists_firstMove_corners : ∀ (N : ℕ), 2 ≤ N → ∀ pos : Bool,
    ∃ (D D' : DrawnDiagram) (U : Set (ℝ × ℝ)) (f : GradedChainMap N D D' 0),
      List.ofFn D.tail = [(4, 0), (3, 1), (3, 3), (4, 4), (6, 2)] ∧ D.numCrossings = 0 ∧
      List.ofFn D'.tail = [(4, 0), (0, 4), (-1, 2), (0, 0), (4, 4), (6, 2)] ∧
      D'.numCrossings = 1 ∧ (∀ c, D'.IsPositive c ↔ pos = true) ∧ IsReidemeisterMap U f := by
  intro N hN pos
  obtain ⟨f, hf⟩ := exists_isReidemeisterMap_strand_curl N hN pos
  exact ⟨_, _, _, f, by simp [List.ofFn_succ, intPoint, StandardCurl.strandPoints], rfl,
    by simp [List.ofFn_succ, intPoint, StandardCurl.curlPoints], rfl,
    StandardCurl.isPositive_curl pos, hf⟩

/-- **The second move in coordinates.**  Two strands that cross twice, each closed by a point
outside. -/
theorem exists_secondMove_corners : ∀ N : ℕ,
    ∃ (D D' : DrawnDiagram) (U : Set (ℝ × ℝ)) (f : GradedChainMap N D D' 0),
      D.numCrossings = 0 ∧ D'.numCrossings = 2 ∧
      List.ofFn D'.tail = [(0, 0), (24, 12), (24, 20), (0, 32), (-24, 16),
        (24, 0), (0, 12), (0, 20), (24, 32), (48, 16)] ∧ IsReidemeisterMap U f := by
  intro N
  obtain ⟨f, hf⟩ := (exists_parallelMove N true).1
  exact ⟨_, _, _, f, rfl, rfl, by simp [List.ofFn_succ, intPoint, StandardBigon.bigonPoints], hf⟩

/-- **An isotopy in coordinates.**  A square is pushed five to the right. -/
theorem exists_isotopy_corners : ∀ N : ℕ,
    ∃ (D D' : DrawnDiagram) (ψ : PlaneIsotopy) (σ : Fin D.numCrossings ≃ Fin D'.numCrossings)
      (F : GradedChainMap N D D' 0),
      List.ofFn D.tail = [(1, 0), (0, 1), (-1, 0), (0, -1)] ∧
      List.ofFn D'.tail = [(6, 0), (5, 1), (4, 0), (5, -1)] ∧
      (∀ t x, ψ.1 t x = x + (5 * max 0 (min 1 (3 * t - 1)), 0)) ∧ IsIsotopyMap ψ σ F ∧
      ∀ r r', Function.Injective (F.component r r') := by
  intro N
  obtain ⟨F, hF, hi⟩ := exists_isIsotopyMap_push N
  refine ⟨_, _, _, _, F, by simp [List.ofFn_succ, DrawnCurves.corner],
    by simp [List.ofFn_succ, DrawnCurves.corner, MovingDiamond.offset]; norm_num, fun t x => ?_,
    hF, hi⟩
  refine (MovingDiamond.push_apply t x).trans ?_
  simp [MovingDiamond.progress, DrawnCurves.clampUnit, MovingDiamond.offset, mul_comm]

/-- **A birth in coordinates**: that of a square. -/
theorem exists_birth_corners : ∀ N : ℕ,
    ∃ (D D' : DrawnDiagram) (U : Set (ℝ × ℝ)) (T : LocalTerm N) (F : GradedChainMap N D D' (1 - N)),
      List.ofFn D.tail = [] ∧ List.ofFn D'.tail = [(1, 0), (0, 1), (-1, 0), (0, -1)] ∧
      IsFlatMap U T F := by
  intro N
  obtain ⟨T, F, hF, -⟩ := exists_isFlatMap_birth N
  exact ⟨_, _, _, T, F, rfl, by simp [List.ofFn_succ, DrawnCurves.corner], hF⟩

/-- **A saddle in coordinates.**  It cuts a rectangle with a waist into two pieces. -/
theorem exists_saddle_corners : ∀ N : ℕ, 0 < N →
    ∃ (D D' : DrawnDiagram) (U : Set (ℝ × ℝ)) (T : LocalTerm N) (F : GradedChainMap N D D' (N - 1)),
      List.ofFn D.tail =
        [(-3, -2), (-1, -1), (1, -1), (3, -2), (3, 2), (1, 1), (-1, 1), (-3, 2)] ∧
      List.ofFn D.head =
        [(-1, -1), (1, -1), (3, -2), (3, 2), (1, 1), (-1, 1), (-3, 2), (-3, -2)] ∧
      List.ofFn D'.head =
        [(-1, -1), (-1, 1), (3, -2), (3, 2), (1, 1), (1, -1), (-3, 2), (-3, -2)] ∧
      List.ofFn D'.tail = List.ofFn D.tail ∧ IsFlatMap U T F := by
  intro N hN
  obtain ⟨T, F, hF, -⟩ := exists_isFlatMap_saddle N hN
  exact ⟨_, _, _, T, F, by simp [List.ofFn_succ, intPoint, Saddle.segs, Saddle.points],
    by simp [List.ofFn_succ, intPoint, Saddle.segs, Saddle.points],
    by simp [List.ofFn_succ, intPoint, Saddle.segs, Saddle.points, Saddle.squareNext], rfl, hF⟩

end

end Supplements.MoveMapsSanity
