/-
The data and the properties of a long neck in the stabilisation of a minus complex.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Continuation.Joining
import Canon.Lemmas.FloerAnalysis.MINUS.RegularPath
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.LiftEnergy
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.NeckArea
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.NeckScale
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.NeckSides
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.TorusSum
import Canon.Lemmas.FloerAnalysis.Stab.ModelData
import Canon.Lemmas.FloerAnalysis.Stab.ModelGradings
import Canon.Lemmas.FloerAnalysis.Stab.SplitPath

/-!
# A long neck on a pointed diagram

Let `p` be a point near a basepoint of a pointed diagram at which the discs of index at
most one cross its divisor in tuples of distinct points, the finitely many crossing tuples.  The
model of the stabilisation at `p` with the coordinate divided by `t ^ 20` has, for small `t`, a
path of structures that is the complex structure where a point is in one of the two bands
`t ^ 15 < ‖ζ‖ < t ^ 10`, `t ^ 4 < ‖ζ‖ < 2`, the split path where one point is inside `‖ζ‖ < t ^ 3`,
and the image of the split path of the disjoint union of the surface and the torus under a local
diffeomorphism `Θ` of the symmetric products near the split configurations.  These are all the
properties that the comparison of the discs of the two diagrams uses.

## Main definitions

* `FloerAnalysis.Stab.StabSetup`: the point and the crossing tuples.
* `FloerAnalysis.Stab.sumPath`: the split path of the disjoint union.
* `FloerAnalysis.Stab.IsNeckMap`: the properties of `Θ`.
* `FloerAnalysis.Stab.IsNeckModel`: the properties of the path on the model and of `Θ`.
* `FloerAnalysis.Stab.StabSetup.HasNeckModels`: such paths exist for all short parameters.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer

open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace FloerAnalysis.Stab

/-! ### Regions of the long neck -/

section Regions

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  (c c₀ : BoundaryCoordinates X 1)

/-- The band `a < ‖ζ‖ < b` of the neck. -/
def neckBand (a b : ℝ) : Set (ModelSurface c) :=
  oldMap c '' ((oldMap c).source ∩
    ((c₀.coord 0).source ∩ c₀.coord 0 ⁻¹' {ζ | a < ‖ζ‖ ∧ ‖ζ‖ < b}))

/-- The old piece outside the closed side of the circle `‖ζ‖ = ρ`. -/
def outerPiece (ρ : ℝ) : OpenPartialHomeomorph X (ModelSurface c) :=
  (oldMap c).trans
    (OpenPartialHomeomorph.ofSet (closure (innerSide c c₀ ρ))ᶜ isClosed_closure.isOpen_compl)

/-- The outer piece misses the inner side. -/
theorem disjoint_outerPiece_innerSide (ρ : ℝ) :
    Disjoint (outerPiece c c₀ ρ).target (innerSide c c₀ ρ) :=
  disjoint_left.2 fun _ h h' => h.1 (subset_closure h')

/-- The outer piece acts as the piece of `X`. -/
theorem coe_outerPiece (ρ : ℝ) : ⇑(outerPiece c c₀ ρ) = oldMap c := rfl

open Classical in
/-- A cut-off of the torus read on the model, zero off the piece of the torus. -/
def torusFunction (χ : AngleTorus → ℝ) (z : ModelSurface c) : ℝ :=
  if z ∈ (newMap c).target then χ ((newMap c).symm z) else 0

open Classical in
/-- A point of the model read on `X`: the centre for a point inside `‖ζ‖ < ρ`, else itself. -/
def oldRetract (ρ : ℝ) (z : ModelSurface c) : X :=
  if z ∈ innerSide c c₀ ρ then c₀.point 0 else (oldMap c).symm z

end Regions

open Classical in
/-- A point of `X` moved to the centre of the coordinate when it is inside `‖ζ‖ < ρ`. -/
def collapseDisc {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (c₀ : BoundaryCoordinates X 1) (ρ : ℝ) (x : X) : X :=
  if x ∈ (c₀.coord 0).source ∧ ‖c₀.coord 0 x‖ < ρ then c₀.point 0 else x

/-- The points of the torus with a lift within `η` of an axis. -/
def crossNbhd (η : ℝ) : Set AngleTorus :=
  AngleTorus.proj '' {z : ℂ | |z.re| < η ∨ |z.im| < η}

/-- The neighbourhoods of the cross grow with the width. -/
theorem crossNbhd_mono {η η' : ℝ} (h : η ≤ η') : crossNbhd η ⊆ crossNbhd η' :=
  image_mono fun _ hz => hz.imp (fun h' => h'.trans_le h) fun h' => h'.trans_le h

/-- An area bound for maps into the symmetric products of a surface with one constant: the
integral of the area density is at most `K` times a bound on the signed counts. -/
def HasAreaBound {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y]
    [Nonempty Y]
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : Y => TangentSpace 𝓘(ℝ, ℂ) p)
    (K : ℝ≥0) : Prop :=
  ∀ (d : ℕ) (Ω : Set ℂ) (u : ℂ → SymmetricProductSpace Y d), IsOpen Ω →
    {z ∈ Ω | ¬(points (u z)).Nodup}.Countable →
    (∀ z ∈ Ω, (points (u z)).Nodup → ∃ W P, z ∈ W ∧ IsLocalLift u W P) →
    (∀ z ∈ Ω, 0 ≤ areaDensity g u z) →
    ∀ h : ℂ → ℝ≥0∞, ∫⁻ z in Ω, h z ≠ ⊤ →
    (∀ z ∈ Ω, ∀ (p : Fin d → Y) (v w : Fin d → ℂ), IsVectorLift u z p v w →
      ∑ k, ENNReal.ofReal (-g.inner (p k) (Complex.I * v k : ℂ) (w k)) ≤ h z) →
    ∀ N : Set Y, IsChartNull N →
    (∀ w ∉ N, IsCompact {z ∈ Ω | w ∈ points (u z)}) →
    ∀ M : ℕ, (∀ w ∉ N, ∀ (F : Finset ℂ) (ε : ℂ → ℤ),
        (∀ z, z ∈ Ω ∧ w ∈ points (u z) ↔ z ∈ F) →
        (∀ z ∈ F, (ε z = 1 ∨ ε z = -1) ∧ ∃ W P k, z ∈ W ∧ IsLocalLift u W P ∧ P z k = w ∧
          0 < (ε z : ℝ) * (derivAt (fun z => P z k) z).det) →
        ∑ z ∈ F, ε z ≤ M) →
    ∫⁻ z in Ω, ENNReal.ofReal (areaDensity g u z) ≤ K * M

/-! ### The disjoint union -/

/-- The surface as a piece of its disjoint union with the torus. -/
def sumOld (X : Type*) [TopologicalSpace X] [Nonempty X] :
    OpenPartialHomeomorph X (X ⊕ AngleTorus) :=
  (IsOpenEmbedding.inl (X := X) (Y := AngleTorus)).toOpenPartialHomeomorph Sum.inl

/-- The torus in the disjoint union is open. -/
theorem isOpen_range_sumInr (X : Type*) [TopologicalSpace X] :
    IsOpen (range (Sum.inr : AngleTorus → X ⊕ AngleTorus)) :=
  isOpen_range_inr

/-- The two summands are disjoint. -/
theorem disjoint_sumOld (X : Type*) [TopologicalSpace X] [Nonempty X] :
    Disjoint (sumOld X).target (range (Sum.inr : AngleTorus → X ⊕ AngleTorus)) := by
  rw [sumOld, IsOpenEmbedding.toOpenPartialHomeomorph_target]
  exact disjoint_left.2 fun z ⟨x, hx⟩ ⟨y, hy⟩ => Sum.inl_ne_inr (hx.trans hy.symm)

/-- The path on the symmetric product of the disjoint union that is the product with the complex
structure of the torus on the tuples with one point in the torus. -/
def sumPath {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [Nonempty X]
    {d : ℕ}
    (J : ℝ → ∀ x : SymmetricProductSpace X d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) :
    ℝ → ∀ y : SymmetricProductSpace (X ⊕ AngleTorus) (d + 1),
      TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) y →L[ℝ] TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) y :=
  splitPath (sumOld X) (isOpen_range_sumInr X) (disjoint_sumOld X) (fun _ => 1) J

/-- The sets of a family of circles and of one circle of the torus in the disjoint union. -/
def sumCurves (D : PointedDiagram) (γ : Fin D.d → Circle → D.Surface)
    (δ : Circle → AngleTorus) : Fin (D.d + 1) → Set (D.Surface ⊕ AngleTorus) :=
  Fin.cons (Sum.inr '' range δ) fun i => Sum.inl '' range (γ i)

/-- An old tuple with a point of the torus added. -/
def sumTuple {X : Type*} [TopologicalSpace X] [Nonempty X] {d : ℕ}
    (x : SymmetricProductSpace X d) (e : AngleTorus) :
    SymmetricProductSpace (X ⊕ AngleTorus) (d + 1) :=
  gluePoint (sumOld X) (x, Sum.inr e)

/-! ### The point and its crossing tuples -/

/-- A point of stabilisation for a good path: a coordinate at a point of the region of a
basepoint whose disc lies where the structures are the complex structure, and finitely many
tuples with one point at the centre, the others outside the disc and distinct, among which all
crossings of the divisor of the centre by discs of index at most one and of multiplicity at
most a given level at the basepoint are found. -/
structure StabSetup (D : PointedDiagram) (A : AnalyticData D)
    (J : MinusContinuation.DiagramPath D) where
  /-- The coordinate. -/
  coord : BoundaryCoordinates D.Surface 1
  /-- The crossing tuples. -/
  crossings : Finset (SymmetricProductSpace D.Surface D.d)
  /-- Its image is the disc of radius four. -/
  target : (coord.coord 0).target = ball 0 4
  /-- The basepoint near which it lies. -/
  index : Fin D.k
  /-- A bound on the multiplicities at that basepoint of the discs of which it sees the
  crossings. -/
  level : WithTop ℤ
  /-- The path is good. -/
  good : haveI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
    A.IsPath J ∧ D.IsMinusRegular 3 J
  /-- The disc avoids the circles and the basepoints. -/
  disjoint : Disjoint (coord.coord 0).source
    (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w)
  /-- It lies in the region of the basepoint. -/
  source_subset : (coord.coord 0).source ⊆
    connectedComponentIn (offCurves (range ∘ D.lower) (range ∘ D.upper)) (D.w index)
  /-- The tuples with a point in it are in the open set of the data. -/
  mem_nearDiagonal : ∀ x : SymmetricProductSpace D.Surface D.d,
    (∃ a ∈ points x, a ∈ (coord.coord 0).source) → x ∈ A.nearDiagonal
  /-- A crossing tuple has one point in the disc, the centre, and distinct points. -/
  points_crossing : ∀ ξ ∈ crossings, coord.point 0 ∈ points ξ ∧ (points ξ).Nodup ∧
    ∀ a ∈ points ξ, a ∈ (coord.coord 0).source → a = coord.point 0
  /-- The other points of a crossing tuple are no marked points of the data. -/
  notMem_marked : ∀ ξ ∈ crossings, ∀ a ∈ points ξ, a ≠ coord.point 0 → a ∉ A.marked
  /-- An open set about all basepoints. -/
  guard : Set D.Surface
  /-- It is open. -/
  isOpen_guard : IsOpen guard
  /-- It holds the basepoints. -/
  range_w_subset_guard : range D.w ⊆ guard
  /-- The tuples with a point in it are in the open set of the data. -/
  guard_nearDiagonal : ∀ x : SymmetricProductSpace D.Surface D.d,
    (∃ a ∈ points x, a ∈ guard) → x ∈ A.nearDiagonal
  /-- Its closure avoids the disc. -/
  disjoint_guard : Disjoint (closure guard) (coord.coord 0).source
  /-- Its closure avoids the crossing tuples. -/
  notMem_guard : ∀ ξ ∈ crossings, ∀ a ∈ points ξ, a ∉ closure guard
  /-- The crossings of the discs of index at most one are crossing tuples. -/
  mem_crossings : ∀ (x y : D.Generator)
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1) (μ : ℤ),
    IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ → μ ≤ 1 →
    (∀ n : ℤ, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w index) φ n →
      (n : WithTop ℤ) ≤ level) →
    ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 φ, (∃ z z', u z ≠ u z') →
    ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), coord.point 0 ∈ points (stripForm u z) →
      stripForm u z ∈ crossings

variable {D : PointedDiagram} {A : AnalyticData D} {J : MinusContinuation.DiagramPath D}

/-! ### The model -/

open Classical in
/-- The properties of the map `Θ` of the symmetric products near the split configurations, for a
path `J'` on the model. -/
structure IsNeckMap (S : StabSetup D A J) (O : Set (SymmetricProductSpace D.Surface D.d))
    (t : ℝ) (c : BoundaryCoordinates D.Surface 1) (hc : (c.coord 0).target = ball 0 4)
    (hdis : Disjoint (c.coord 0).source
      (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w))
    (β : ℂ → ℝ) (J' : MinusContinuation.DiagramPath (modelDiagram D c hc hdis))
    (Θ : OpenPartialHomeomorph (SymmetricProductSpace (D.Surface ⊕ AngleTorus) (D.d + 1))
      (SymmetricProductSpace (ModelSurface c) (D.d + 1))) : Prop where
  /-- `Θ` is smooth. -/
  contMDiffOn : ContMDiffOn 𝓘(ℝ, Fin (D.d + 1) → ℂ) 𝓘(ℝ, Fin (D.d + 1) → ℂ) ∞ Θ Θ.source
  /-- So is its inverse. -/
  contMDiffOn_symm :
    ContMDiffOn 𝓘(ℝ, Fin (D.d + 1) → ℂ) 𝓘(ℝ, Fin (D.d + 1) → ℂ) ∞ Θ.symm Θ.target
  /-- It carries the path of the disjoint union to the path. -/
  intertwines : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ Θ.source, ∀ v : Fin (D.d + 1) → ℂ,
    mfderiv 𝓘(ℝ, Fin (D.d + 1) → ℂ) 𝓘(ℝ, Fin (D.d + 1) → ℂ) Θ y (sumPath J s y v) =
      J' s (Θ y) (mfderiv 𝓘(ℝ, Fin (D.d + 1) → ℂ) 𝓘(ℝ, Fin (D.d + 1) → ℂ) Θ y v)
  /-- It carries the lower torus to the lower torus. -/
  lower_iff : ∀ y ∈ Θ.source, Θ y ∈ torus (range ∘ (modelDiagram D c hc hdis).lower) ↔
    y ∈ torus (sumCurves D D.lower torusLower)
  /-- It carries the upper torus to the upper torus. -/
  upper_iff : ∀ y ∈ Θ.source, Θ y ∈ torus (range ∘ (modelDiagram D c hc hdis).upper) ↔
    y ∈ torus (sumCurves D D.upper torusUpper)
  /-- It takes generators to the corresponding ones. -/
  map_generator : ∀ x : D.Generator,
    Θ (sumTuple x.1 (AngleTorus.mk 1 1)) = (modelGenerator hc hdis x).1
  /-- The points outside `‖ζ‖ ≤ 1` are kept. -/
  mem_points_iff : ∀ y ∈ Θ.source, ∀ q : D.Surface,
    q ∈ (oldMap c).source → oldMap c q ∉ closure (innerSide c S.coord 1) →
    (oldMap c q ∈ points (Θ y) ↔ Sum.inl q ∈ points y)
  /-- The point of the torus is near the cross. -/
  source_subset : ∀ y ∈ Θ.source, ∃ (x : SymmetricProductSpace D.Surface D.d),
    ∃ e ∈ crossNbhd 1, y = sumTuple x e
  /-- Tuples with no point near the centre, or with one and the others near a crossing tuple, are
  in the domain. -/
  mem_source : ∀ x : SymmetricProductSpace D.Surface D.d,
    ((∀ a ∈ points x, a ∉ (S.coord.coord 0).symm '' closedBall 0 (2 * t ^ 5)) ∨
      ((points x).countP
          (fun a => a ∈ (S.coord.coord 0).source ∧ ‖S.coord.coord 0 a‖ < 1) = 1 ∧
        SymmetricProductSpace.map (collapseDisc S.coord 1) x ∈ O)) →
    ∀ e ∈ crossNbhd 1, sumTuple x e ∈ Θ.source
  /-- Tuples with one point inside `‖ζ‖ < t ^ 3` near the cross are in the image. -/
  mem_target_one : ∀ y ∈ (splitChart (d := D.d) (outerPiece c S.coord (t ^ 3))
      (isOpen_innerSide c S.coord (t ^ 3)) (disjoint_outerPiece_innerSide c S.coord _)).target,
    torusSum (pinchMap c (neckFunction S.coord β (t ^ 20))) y ∈ crossNbhd 1 → y ∈ Θ.target
  /-- Tuples with two points inside `‖ζ‖ < 1` whose sum is near the cross, the others near a
  crossing tuple, are in the image. -/
  mem_target_two : ∀ y : SymmetricProductSpace (ModelSurface c) (D.d + 1),
    (points y).countP (· ∈ innerSide c S.coord 1) = 2 →
    SymmetricProductSpace.map (oldRetract c S.coord 1) y ∈
      (fun x => appendPoint (x, S.coord.point 0)) '' O →
    torusSum (pinchMap c (neckFunction S.coord β (t ^ 20))) y ∈ crossNbhd 1 → y ∈ Θ.target

open Classical in
/-- The properties of a path `J'` on the model at the coordinate `c`, the given one divided by
`t ^ 20`, with its data `A'`, a cut-off `β` of the neck and the map `Θ`.  The constants `B`, `K`,
the cut-off `χ` of the torus and the open set `O` about the crossing tuples do not depend on
`t`. -/
structure IsNeckModel (S : StabSetup D A J) (B : ℝ) (K : ℝ≥0) (χ : AngleTorus → ℝ)
    (O : Set (SymmetricProductSpace D.Surface D.d)) (t : ℝ)
    (c : BoundaryCoordinates D.Surface 1) (hc : (c.coord 0).target = ball 0 4)
    (hdis : Disjoint (c.coord 0).source
      (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w))
    (β : ℂ → ℝ) (A' : AnalyticData (modelDiagram D c hc hdis))
    (J' : MinusContinuation.DiagramPath (modelDiagram D c hc hdis))
    (Θ : OpenPartialHomeomorph (SymmetricProductSpace (D.Surface ⊕ AngleTorus) (D.d + 1))
      (SymmetricProductSpace (ModelSurface c) (D.d + 1))) : Prop
    extends IsNeckMap S O t c hc hdis β J' Θ where
  /-- The parameter is positive. -/
  pos : 0 < t
  /-- It is less than one half. -/
  lt_half : t < 1 / 2
  /-- The coordinate is shrunk. -/
  shrunk : IsShrunkCoordinate c S.coord (t ^ 20)
  /-- The centre is kept. -/
  point_eq : c.point 0 = S.coord.point 0
  /-- The cut-off changes at the radius `t ^ 5`. -/
  cutoff : IsNeckCutoff β B (t ^ 5)
  /-- The path is a path of the data. -/
  isPath : A'.IsPath J'
  /-- The metric of the data is invariant. -/
  isInvariantI : IsInvariantI A'.metric
  /-- It is that of the diagram outside `‖ζ‖ ≤ 2 t ^ 20`. -/
  metric_eq : ∀ x ∉ (c.coord 0).symm '' ball 0 2, ∀ v w : ℂ,
    A'.metric.inner (oldMap c x) (planeDeriv (oldMap c) x v) (planeDeriv (oldMap c) x w) =
      A.metric.inner x v w
  /-- Areas are bounded by counts. -/
  area_le : HasAreaBound A'.metric K
  /-- The path is `i` where a point is in a band. -/
  eq_I_band : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y : SymmetricProductSpace (ModelSurface c) (D.d + 1),
    (∃ a ∈ points y,
      a ∈ neckBand c S.coord (t ^ 15) (t ^ 10) ∪ neckBand c S.coord (t ^ 4) 2) →
    ∀ v : Fin (D.d + 1) → ℂ, J' s y v = Complex.I • v
  /-- It is `i` where a point is in the open set about the basepoints. -/
  eq_I_guard : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y : SymmetricProductSpace (ModelSurface c) (D.d + 1),
    (∃ a ∈ S.guard, oldMap c a ∈ points y) → ∀ v : Fin (D.d + 1) → ℂ, J' s y v = Complex.I • v
  /-- It is the split path where one point is inside `‖ζ‖ < t ^ 3` and the others are outside. -/
  eq_split : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ (splitChart (d := D.d) (outerPiece c S.coord (t ^ 3))
      (isOpen_innerSide c S.coord (t ^ 3)) (disjoint_outerPiece_innerSide c S.coord _)).target,
    ∀ v : Fin (D.d + 1) → ℂ, J' s y v = splitPath (outerPiece c S.coord (t ^ 3))
      (isOpen_innerSide c S.coord (t ^ 3)) (disjoint_outerPiece_innerSide c S.coord _)
      (torusFunction c χ) J s y v
  /-- With two points inside `‖ζ‖ < 1` and the others outside it is `i` on the others. -/
  collapse : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (y : SymmetricProductSpace (ModelSurface c) (D.d + 1))
    (a : ModelSurface c),
    (∀ b ∈ points y, b ∈ innerSide c S.coord 1 ∪ (closure (innerSide c S.coord 1))ᶜ) →
    (points y).countP (· ∈ innerSide c S.coord 1) = 2 →
    ∀ (f : ModelSurface c → ModelSurface c),
      (∀ b ∈ innerSide c S.coord 1, f b = a) → (∀ b ∉ innerSide c S.coord 1, f b = b) →
      ∀ v : Fin (D.d + 1) → ℂ,
        mfderiv 𝓘(ℝ, Fin (D.d + 1) → ℂ) 𝓘(ℝ, Fin (D.d + 1) → ℂ)
            (SymmetricProductSpace.map f) y (J' s y v) =
          Complex.I • (show Fin (D.d + 1) → ℂ from
            mfderiv 𝓘(ℝ, Fin (D.d + 1) → ℂ) 𝓘(ℝ, Fin (D.d + 1) → ℂ)
              (SymmetricProductSpace.map f) y v)
  /-- In that situation, with the others near a crossing tuple, the sum in the torus is
  holomorphic where it is away from the puncture. -/
  sum_holomorphic : ∀ s ∈ Icc (0 : ℝ) 1,
    ∀ y : SymmetricProductSpace (ModelSurface c) (D.d + 1),
    (points y).countP (· ∈ innerSide c S.coord 1) = 2 →
    SymmetricProductSpace.map (oldRetract c S.coord 1) y ∈
      (fun x => appendPoint (x, S.coord.point 0)) '' O →
    torusSum (pinchMap c (neckFunction S.coord β (t ^ 20))) y ∉
      (torusCoordinates.coord 0).symm '' closedBall 0 3 →
    ∀ v : Fin (D.d + 1) → ℂ,
      mfderiv 𝓘(ℝ, Fin (D.d + 1) → ℂ) 𝓘(ℝ, ℂ)
          (torusSum (pinchMap c (neckFunction S.coord β (t ^ 20)))) y (J' s y v) =
        Complex.I * (show ℂ from mfderiv 𝓘(ℝ, Fin (D.d + 1) → ℂ) 𝓘(ℝ, ℂ)
          (torusSum (pinchMap c (neckFunction S.coord β (t ^ 20)))) y v)
  /-- The density controls the vectors where a point is in the annulus of the cut-off. -/
  neck_energy : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (p : Fin (D.d + 1) → ModelSurface c)
    (v w : Fin (D.d + 1) → ℂ), Function.Injective p →
    (∃ k, p k ∈ neckBand c S.coord (t ^ 5 / 2) (3 * t ^ 5)) →
    J' s (SymmetricProductSpace.mk p) (mkDeriv p v) = mkDeriv p w →
    ∑ k, (A'.metric.inner (p k) (v k) (v k) + A'.metric.inner (p k) (w k) (w k)) ≤
      4 * factorArea A'.metric p v w
  /-- The sum in the torus is nearly holomorphic: the square of its `∂̄` on a lift of the path is
  at most `K t` times the area. -/
  sum_dbar : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (p : Fin (D.d + 1) → ModelSurface c)
    (v w : Fin (D.d + 1) → ℂ), Function.Injective p →
    J' s (SymmetricProductSpace.mk p) (mkDeriv p v) = mkDeriv p w →
    ‖∑ k, torusDeriv (pinchMap c (neckFunction S.coord β (t ^ 20))) (p k) (v k) +
        Complex.I *
          ∑ k, torusDeriv (pinchMap c (neckFunction S.coord β (t ^ 20))) (p k) (w k)‖ ^ 2 ≤
      K * t * factorArea A'.metric p v w

/-- Long necks exist: with fixed constants and a fixed open set about the crossing tuples there
is a model for every small parameter. -/
def StabSetup.HasNeckModels (S : StabSetup D A J) : Prop :=
  ∃ (B : ℝ) (K : ℝ≥0) (χ : AngleTorus → ℝ) (O : Set (SymmetricProductSpace D.Surface D.d)),
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ χ ∧ (∀ e, χ e ∈ Icc (0 : ℝ) 1) ∧
    (∀ e ∈ crossNbhd (3 / 2), χ e = 1) ∧
    IsOpen O ∧ (∀ ξ ∈ S.crossings, ξ ∈ O) ∧
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ (c : BoundaryCoordinates D.Surface 1)
      (hc : (c.coord 0).target = ball 0 4)
      (hdis : Disjoint (c.coord 0).source
        (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w))
      (β : ℂ → ℝ) (A' : AnalyticData (modelDiagram D c hc hdis))
      (J' : MinusContinuation.DiagramPath (modelDiagram D c hc hdis))
      (Θ : OpenPartialHomeomorph (SymmetricProductSpace (D.Surface ⊕ AngleTorus) (D.d + 1))
        (SymmetricProductSpace (ModelSurface c) (D.d + 1))),
      IsNeckModel S B K χ O t c hc hdis β A' J' Θ

/-- Every disc of index at most one, and of multiplicity within the level, of the model of a
long neck lies in the image of `Θ`. -/
def StabSetup.HasConfinedDiscs (S : StabSetup D A J) : Prop :=
  ∀ (B : ℝ) (K : ℝ≥0) (χ : AngleTorus → ℝ) (O : Set (SymmetricProductSpace D.Surface D.d)),
    (∀ e ∈ crossNbhd (3 / 2), χ e = 1) → IsOpen O → (∀ ξ ∈ S.crossings, ξ ∈ O) →
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ (c : BoundaryCoordinates D.Surface 1)
      (hc : (c.coord 0).target = ball 0 4)
      (hdis : Disjoint (c.coord 0).source
        (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w))
      (β : ℂ → ℝ) (A' : AnalyticData (modelDiagram D c hc hdis))
      (J' : MinusContinuation.DiagramPath (modelDiagram D c hc hdis))
      (Θ : OpenPartialHomeomorph (SymmetricProductSpace (D.Surface ⊕ AngleTorus) (D.d + 1))
        (SymmetricProductSpace (ModelSurface c) (D.d + 1))),
      IsNeckModel S B K χ O t c hc hdis β A' J' Θ →
      ∀ (x y : (modelDiagram D c hc hdis).Generator)
        (φ : WhitneyClass (torus (range ∘ (modelDiagram D c hc hdis).lower))
          (torus (range ∘ (modelDiagram D c hc hdis).upper)) x.1 y.1) (μ : ℤ),
        IsMaslovIndex (range ∘ (modelDiagram D c hc hdis).lower)
          (range ∘ (modelDiagram D c hc hdis).upper) φ μ → μ ≤ 1 →
        (∀ n : ℤ, IsClassMultiplicity (range ∘ (modelDiagram D c hc hdis).lower)
          (range ∘ (modelDiagram D c hc hdis).upper) (oldMap c (D.w S.index)) φ n →
          (n : WithTop ℤ) ≤ S.level) →
        ∀ u ∈ moduliSpace 𝓘(ℝ, Fin (modelDiagram D c hc hdis).d → ℂ) J'
          (torus (range ∘ (modelDiagram D c hc hdis).lower))
          (torus (range ∘ (modelDiagram D c hc hdis).upper)) x.1 y.1 φ,
          ∀ z, u z ∈ Θ.target

end FloerAnalysis.Stab

end
