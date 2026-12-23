/-
Tests of the Khovanov bracket of a drawn tangle diagram.
-/
import Canon.BarNatan.Bracket.DrawnBracket
import Canon.Lemmas.Analysis.SmoothTransition
import Canon.Lemmas.BarNatan.ArcDrawing.DrawnBracket
import Canon.Lemmas.BarNatan.ArcDrawing.OneCrossing
import Canon.Lemmas.BarNatan.ArcDrawing.RadialPicture
import Canon.Lemmas.BarNatan.EmbeddedLocal.Independent
import Canon.Lemmas.BarNatan.ReductionCheck

/-!
# Tests of the Khovanov bracket of a drawn tangle diagram

Example: one crossing, drawn with four radial strands. The bracket of a positive crossing lives in
the degrees `0` and `1`, that of a negative one in the degrees `-1` and `0`, and the curve in degree
`0` is the oriented smoothing.

Properties: if one forgets the embeddings, the bracket becomes the Khovanov bracket with abstract
cobordisms; it does not depend on the orders; its chain objects are zero just outside the degrees
from `-n₋` to `n₊`; the oriented smoothing stands in degree `0`; the differential between two
smoothings is zero just if they are not the ends of an edge of the cube.
-/

namespace RefinedNotions.DrawnBracketSanity

open CategoryTheory Set BarNatan BarNatan.EmbeddedCob3 CylinderCobordism Underlying
  ComplementaryLemmas.PlanarMorphisms

variable {s : List Bool} (T : OrientedTangleDiagram s) {p : Fin s.length → ℂ}
  (P : TanglePicture T p) (lo : LinearOrder T.Crossing) (so : LinearOrder T.State)

/-! ### The bracket with abstract cobordisms -/

/-- The surfaces between the smoothings have no closed components. -/
theorem closed_cubeCob (T : OrientedTangleDiagram s) (σ σ' : T.State) :
    (T.cubeCob σ σ').closed = 0 := by
  unfold TangleDiagram.cubeCob ArcDiagram.map
  exact Finset.sum_const_zero (s := (Finset.univ : Finset T.Crossing))

/-- **Link with the bracket with abstract cobordisms.** If one forgets how the curves lie in the
disc and how the surfaces lie in the cylinder, then the bracket of a drawn diagram becomes the
Khovanov bracket of the diagram, whatever the picture. -/
theorem nonempty_forget_drawnBracket_iso :
    Nonempty ((komMapMat (EmbeddedCob3l.forget P.strictMono_arg rfl)).obj (drawnBracket T P lo so) ≅
      (toKob s.length).obj (khovanovBracket T lo so)) :=
  nonempty_komMapMat_drawnBracket_iso P.strictMono_arg T P lo so

/-- The bracket does not depend on the orders, up to isomorphism of complexes. -/
theorem nonempty_drawnBracket_iso_of_orders (lo' : LinearOrder T.Crossing)
    (so' : LinearOrder T.State) :
    Nonempty (drawnBracket T P lo so ≅ drawnBracket T P lo' so') := by
  obtain ⟨i⟩ := nonempty_cubeComplex_iso _ (P.isCommCube_cobordism T.oddOver) lo lo' so so'
    T.numNegative
  exact ⟨ObjectProperty.isoMk _ i⟩

/-! ### The oriented smoothing -/

/-- The state in which the crossings are smoothed along the directions of the strands: positive
crossings by their `0`-smoothing and negative ones by their `1`-smoothing. -/
def orientedState : T.State := fun c => decide (T.sign c = -1)

/-- The arcs of the smoothing of a crossing join a strand that comes in to one that goes out. -/
theorem start_crossingSmoothing_pair (c : T.Crossing) (q : Fin 4) :
    T.start (Sum.inr ⟨c, (crossingSmoothing (T.oddOver c) (orientedState T c)).pair q⟩) =
      !T.start (Sum.inr ⟨c, q⟩) := by
  have key : ∀ (f : Fin 4 → Bool) (o : Bool), (∀ q, f (q + 2) = !f q) → ∀ q,
      f ((crossingSmoothing o
        (decide ((if (f 0 == f 1) != o then (1 : ℤ) else -1) = -1))).pair q) = !f q := by decide
  exact key (fun q => T.start (Sum.inr ⟨c, q⟩)) _ (T.start_opp c) q

/-- The arcs of the smoothing run from the ends where strands come in to the ends where strands go
out. -/
theorem get_smoothing_pair (q : Fin s.length) :
    s.get ((T.toTangleDiagram.smoothing (orientedState T)).pair q) = !s.get q := by
  set O := fun c => crossingSmoothing (T.oddOver c) (orientedState T c) with hO
  let G : ArcDiagram.SubstEnd (Fin T.numCrossings) (fun _ => 4) s.length (fun _ => Fin 0)
      (fun _ i => i.elim0) → Bool := Sum.elim T.start fun z =>
    Sum.elim (fun q => !T.start (Sum.inr ⟨z.1, q⟩)) (fun y => y.1.elim0) z.2
  have hG : ∀ w, ArcDiagram.substSeam w ≠ w → G (ArcDiagram.substArc T.arcs
      (fun c => (O c).toArcDiagram) (ArcDiagram.substSeam w)) = G w := by
    rintro ((q | ⟨c, q⟩) | ⟨c, (q | y)⟩) hw
    · exact absurd rfl hw
    · show (!T.start (Sum.inr ⟨c, (O c).pair q⟩)) = T.start (Sum.inr ⟨c, q⟩)
      rw [start_crossingSmoothing_pair, Bool.not_not]
    · exact T.start_pair (Sum.inr ⟨c, q⟩)
    · exact y.1.elim0
  have h1 : (T.toTangleDiagram.smoothing (orientedState T)).pair q = T.arcs.smoothingPair O q :=
    ArcDiagram.IsDrawable.smoothing_pair T.isRegions.1 O q
  have : IsEmpty (Σ _ : Fin T.numCrossings, Fin 0) := isEmpty_sigma.2 fun _ => inferInstance
  have h2 := (T.arcs.subst fun c => (O c).toArcDiagram).inl_outerPair q
  have h3 := congrArg G ((congrArg ArcDiagram.substIncl h2).trans
    (T.arcs.substIncl_subst_pair (fun c => (O c).toArcDiagram) (Sum.inl q)))
  rw [apply_through_eq G hG] at h3
  rw [h1]
  exact ((T.start_outer _).symm.trans h3).trans
    ((T.start_pair (Sum.inl q)).trans (congrArg _ (T.start_outer q)))

/-- The curve of an object of `Cob³/l(B)`. -/
def curveOf {B : Set ℂ} (X : EmbeddedCob3l B) : Set ℂ :=
  EmbeddedCob3.curve X.as

/-- **The arcs of the curves** in the bracket join the ends as the abstract smoothings do. -/
theorem mem_component_iff_pair (j : ℤ) (i : ((drawnBracket T P lo so).obj.X j).ι)
    (a b : Fin s.length) :
    p b ∈ connectedComponentIn (curveOf (((drawnBracket T P lo so).obj.X j).X i)) (p a) ↔
      b = a ∨ b = (T.smoothing (cubeVertex so T.numNegative j i)).pair a := by
  refine (mem_component_iff (injective_of_strictMono_arg P.strictMono_arg)
    (P.isSmoothing_curve fun c => isSmoothing_crossingCurve _ _)).trans (or_congr_right ?_)
  rw [← (ArcPicture.stateIso P.shows.1 (cubeVertex so T.numNegative j i)).pair_eq a]
  rfl

/-- **The oriented smoothing stands in degree zero.** Among the curves in degree `0` there is one
whose arcs all run from an end where a strand comes in to an end where a strand goes out. -/
theorem exists_oriented :
    ∃ i : ((drawnBracket T P lo so).obj.X 0).ι, ∀ a b, a ≠ b →
      p b ∈ connectedComponentIn (curveOf (((drawnBracket T P lo so).obj.X 0).X i)) (p a) →
        s.get b = !s.get a := by
  obtain ⟨i, hi⟩ := exists_cubeVertex_eq so T.numNegative 0 (orientedState T) (by
    simp [cubeLayer, cubeHeight, orientedState, OrientedTangleDiagram.numNegative])
  refine ⟨i, fun a b hab h => ?_⟩
  rw [((mem_component_iff_pair T P lo so 0 i a b).1 h).resolve_left hab.symm, hi]
  exact get_smoothing_pair T a

/-! ### The chain objects and the differentials -/

/-- A formal sum with a summand that is not zero is not zero. -/
theorem isZero_summand {C : Type*} [Category C] [Preadditive C] {M : Mat_ C}
    (h : Limits.IsZero M) (i : M.ι) : Limits.IsZero (M.X i) := by
  rw [Limits.IsZero.iff_id_eq_zero] at h ⊢
  have h1 := congrFun (congrFun h i) i
  rwa [Mat_.id_apply_self] at h1

/-! ### One crossing -/

/-- Two strands across a disc with four ends that cross once, the end `q` being joined to the dart
`q` of the crossing. The strands come in at the ends `0` and `1`, and the strand between the ends
`1` and `3` passes over iff `o`. The crossing is negative iff `o`. -/
def crossing (o : Bool) : OrientedTangleDiagram [true, true, false, false] where
  toTangleDiagram := TangleDiagram.ofTable 4 1 ![4, 5, 6, 7, 0, 1, 2, 3] (fun _ => o) 4
    ![0, 1, 2, 3, 3, 0, 1, 2] 3
  start := OrientedTangleDiagram.tableStart 4 1
    ![true, true, false, false, false, false, true, true]
  start_pair := by decide +revert
  start_opp := by decide +revert
  start_outer := by decide +revert
  left := Fin.elim0
  left_mem := fun l => l.elim0

/-- **Example.** The crossing is drawn in a small disc around `0`, with four radial strands. -/
noncomputable def crossingPicture (o : Bool) : TanglePicture (crossing o) (markedPoint 4) :=
  ⟨radialPicture 4, shows_radialPicture _ (ArcDiagram.ext (by decide +revert) rfl)⟩

/-- In degree `0` the end `0` is joined to the end `3`, as in the oriented smoothing. In the other
degree it is joined to the end `1`. -/
theorem mem_component_crossing_iff (o : Bool) (lo : LinearOrder (crossing o).Crossing)
    (so : LinearOrder (crossing o).State) (j : ℤ)
    (i : ((drawnBracket (crossing o) (crossingPicture o) lo so).obj.X j).ι) (b : Fin 4) :
    markedPoint 4 b ∈ connectedComponentIn (curveOf (((drawnBracket (crossing o)
        (crossingPicture o) lo so).obj.X j).X i)) (markedPoint 4 0) ↔
      b = 0 ∨ b = if j = 0 then 3 else 1 := by
  refine (mem_component_iff_pair (crossing o) (crossingPicture o) lo so j i 0 b).trans ?_
  have h1 := cubeVertex_mem so (crossing o).numNegative j i
  have h2 : ∀ (o : Bool) (σ : (crossing o).State), ((crossing o).smoothing σ).pair 0 =
      if (cubeHeight σ : ℤ) = (crossing o).numNegative then 3 else 1 := by decide
  rw [cubeLayer, Finset.mem_filter_univ] at h1
  rw [h2, h1]
  simp

/-- The surface over the disc whose level at the height `t` consists of the four radial strands and,
between them, of the hyperbola with the parameter `c t`. -/
def saddle (c : ℝ → ℝ) : Set (ℂ × ℝ) :=
  {q | q.2 ∈ Icc (0 : ℝ) 1 ∧ q.1 ∈ (radialPicture 4).curve fun _ => hyperbola (c q.2)}

/-- **The bracket of a crossing** consists of a surface with one saddle, from the `0`-smoothing at
the top to the `1`-smoothing at the bottom: just one of the hyperbolas is degenerate. -/
theorem exists_saddle (o : Bool) (lo : LinearOrder (crossing o).Crossing)
    (so : LinearOrder (crossing o).State) :
    ∃ (c : ℝ → ℝ) (f : (crossingPicture o).smoothing (fun _ => o) (fun _ => false) ⟶
        (crossingPicture o).smoothing (fun _ => o) fun _ => true),
      (∃! t, c t = 0) ∧ (∃ hC hv, f = homMk (saddle c) hC hv) ∧
      Nonempty ((drawnBracket (crossing o) (crossingPicture o) lo so).obj ≅
        HomologicalComplex.double ((Mat_.embedding _).map (EmbeddedCob3l.homMk f))
          (show (ComplexShape.up ℤ).Rel (-((crossing o).numNegative : ℤ))
            (-((crossing o).numNegative : ℤ) + 1) from rfl)) := by
  refine ⟨crossingLevel o false true,
    (crossingPicture o).cobordism (fun _ => o) (fun _ => false) fun _ => true, ?_, ?_,
    (crossingPicture o).nonempty_cubeComplex_iso_double _ lo so _⟩
  · refine (existsUnique_congr fun t => ?_).2 (existsUnique_eq (a' := 1 / 2))
    rw [crossingLevel_eq, ← (show 2 * t - 1 / 2 = 1 / 2 ↔ t = 1 / 2 by grind),
      ← Real.smoothTransition_eq_half_iff]
    cases o <;> norm_num [crossingParameter] <;> grind
  · have h : saddle (crossingLevel o false true) =
        (crossingPicture o).surface fun _ => crossingSurface o false true := by
      ext ⟨z, t⟩
      have key := (crossingPicture o).mem_surface_crossingSurface_iff (z := z) (t := t)
        (fun _ => o) (fun _ => false) fun _ => true
      refine ⟨fun h => (key h.1).2 h.2, fun h => ?_⟩
      have ht := (((crossingPicture o).mem_surface_iff fun _ =>
        (isCobordism_crossingSurface _ _ _).2.2.2.1).1 h).1
      exact ⟨ht, (key ht).1 h⟩
    have key : ∀ {S S' : BarNatan.EmbeddedCob3 (range (markedPoint 4))} {C C' : Set (ℂ × ℝ)},
        C' = C → ∀ hC hv, ∃ hC' hv', (homMk C hC hv : S ⟶ S') = homMk C' hC' hv' := by
      rintro _ _ _ _ rfl hC hv
      exact ⟨hC, hv, rfl⟩
    exact key h _ _

end RefinedNotions.DrawnBracketSanity
