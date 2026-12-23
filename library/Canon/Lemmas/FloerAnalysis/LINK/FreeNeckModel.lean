/-
The data and the properties of the path of a small free pair.
-/
import Canon.Lemmas.FloerAnalysis.LINK.FreePair
import Canon.Lemmas.FloerAnalysis.Stab.SplitPath
import Canon.Lemmas.FloerAnalysis.Stab.TransportedMetric

/-!
# A small free pair on a numbered diagram

Let `c` be a coordinate at a point of the region of a further point at which the discs of index
at most one of a good path cross the divisor simply, in finitely many tuples of distinct points,
the crossing tuples, and let the path be the complex structure near the two ends of the interval.
The pair scaled by `t ^ 40` has a path that is the split path where one point is inside
`‖ζ‖ < t ^ 6`, cut off at three marks and outside `‖ζ‖ ≤ t ^ 26`, and the complex structure where
more are inside, except in a zone near the crossing tuples, two coordinates `a`, `w` with
`t ^ 10 ≤ ‖a‖ ≤ 2 t ^ 10`, where it keeps the product `a w` and, for `‖w‖` in the middle of the
zone, `a + β(‖a‖) w` holomorphic.  These are all the properties that the count of discs uses.

## Main definitions

* `FloerAnalysis.Link.FreeSetup`: the coordinate and the crossing tuples.
* `FloerAnalysis.Link.IsFreeNeckModel`: the properties of the path.
* `FloerAnalysis.Link.FreeSetup.HasFreeNeckModels`: such paths exist for all small parameters.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link

/-! ### Discs and bands of a coordinate -/

section Coordinate

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  (c : BoundaryCoordinates X 1)

/-- The disc `‖ζ‖ < ρ` of a coordinate. -/
def coordDisc (ρ : ℝ) : Set X := (c.coord 0).source ∩ c.coord 0 ⁻¹' ball 0 ρ

/-- The band `a < ‖ζ‖ < b` of a coordinate. -/
def coordBand (a b : ℝ) : Set X := (c.coord 0).source ∩ c.coord 0 ⁻¹' {ζ | a < ‖ζ‖ ∧ ‖ζ‖ < b}

omit [RiemannSurface X] in
/-- A disc of a coordinate is open. -/
theorem isOpen_coordDisc (ρ : ℝ) : IsOpen (coordDisc c ρ) :=
  (c.coord 0).isOpen_inter_preimage isOpen_ball

/-- The surface off the closed disc of radius `ρ`, as a piece of itself. -/
def coordOuter (ρ : ℝ) : OpenPartialHomeomorph X X :=
  OpenPartialHomeomorph.ofSet (closure (coordDisc c ρ))ᶜ isClosed_closure.isOpen_compl

omit [RiemannSurface X] in
/-- The outer piece misses the disc. -/
theorem disjoint_coordOuter_coordDisc (ρ : ℝ) :
    Disjoint (coordOuter c ρ).target (coordDisc c ρ) :=
  disjoint_left.2 fun _ h h' => h (subset_closure h')

end Coordinate

/-! ### The marks -/

/-- The marks for a parameter `τ > 0`: the centre, and two points a height `η` beyond the edges
of the lens on the axis, one inside the first circle only and one inside the second only. -/
def freeMark (τ η : ℝ) : Fin 3 → ℂ :=
  ![0, -((Real.sqrt (1 + τ ^ 2) - τ + η : ℝ) * Complex.I),
    ((Real.sqrt (1 + τ ^ 2) - 1) / τ + η : ℝ) * Complex.I]

/-! ### The point and its crossing tuples -/

variable {k : ℕ}

/-- A place for a free pair for a good path: a coordinate at a point of the region of the further
point of the pair `j₀` whose disc lies where the structures are the complex structure, the good
path being that structure near the ends of the interval, and finitely many tuples with one point
at the centre, the others outside the disc and distinct, among which the discs of index at most
one meet the divisor of the centre, as often as their multiplicity there. -/
structure FreeSetup (P : LinkPointed k) (A : AnalyticData P.D) (J : P.Path) (j₀ : Fin k) where
  /-- The coordinate. -/
  coord : BoundaryCoordinates P.D.Surface 1
  /-- The crossing tuples. -/
  crossings : Finset (SymmetricProductSpace P.D.Surface P.D.d)
  /-- Its image is the disc of radius four. -/
  target : (coord.coord 0).target = ball 0 4
  /-- The path is good. -/
  good : LinkPointed.IsGood P A J
  /-- It is the complex structure near the ends of the interval. -/
  eq_I_edge : ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] 0 ⊔ 𝓝[Icc (0 : ℝ) 1] 1,
    ∀ (x : SymmetricProductSpace P.D.Surface P.D.d) (v : Fin P.D.d → ℂ),
      J s x v = Complex.I • v
  /-- The disc avoids the circles and the basepoints. -/
  disjoint : Disjoint (coord.coord 0).source
    (Manifold3.circleSet P.D.lower ∪ Manifold3.circleSet P.D.upper ∪ range P.D.w)
  /-- It avoids the other further points. -/
  notMem : ∀ j, j ≠ j₀ → P.z j ∉ (coord.coord 0).source
  /-- It avoids the marked points of the data. -/
  disjoint_marked : Disjoint (coord.coord 0).source A.marked
  /-- It lies in the region of the further point of `j₀`. -/
  source_subset : (coord.coord 0).source ⊆
    connectedComponentIn (offCurves (range ∘ P.D.lower) (range ∘ P.D.upper)) (P.z j₀)
  /-- The tuples with a point in it are in the open set of the data. -/
  mem_nearDiagonal : ∀ x : SymmetricProductSpace P.D.Surface P.D.d,
    (∃ a ∈ points x, a ∈ (coord.coord 0).source) → x ∈ A.nearDiagonal
  /-- A crossing tuple has one point in the disc, the centre, and distinct points. -/
  points_crossing : ∀ ξ ∈ crossings, coord.point 0 ∈ points ξ ∧ (points ξ).Nodup ∧
    ∀ a ∈ points ξ, a ∈ (coord.coord 0).source → a = coord.point 0
  /-- The other points of a crossing tuple are no marked points of the data. -/
  notMem_marked : ∀ ξ ∈ crossings, ∀ a ∈ points ξ, a ≠ coord.point 0 → a ∉ A.marked
  /-- The discs of index at most one cross at crossing tuples, as often as the multiplicity. -/
  mem_crossings : ∀ (x y : P.D.Generator)
    (φ : WhitneyClass (torus (range ∘ P.D.lower)) (torus (range ∘ P.D.upper)) x.1 y.1) (μ n : ℤ),
    IsMaslovIndex (range ∘ P.D.lower) (range ∘ P.D.upper) φ μ → μ ≤ 1 →
    IsClassMultiplicity (range ∘ P.D.lower) (range ∘ P.D.upper) (coord.point 0) φ n →
    ∀ u ∈ moduliSpace 𝓘(ℝ, Fin P.D.d → ℂ) J (torus (range ∘ P.D.lower))
      (torus (range ∘ P.D.upper)) x.1 y.1 φ, (∃ z z', u z ≠ u z') →
    (∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), coord.point 0 ∈ points (stripForm u z) →
      stripForm u z ∈ crossings) ∧
    ({z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) | coord.point 0 ∈ points (stripForm u z)}.ncard : ℤ)
      = n

variable {P : LinkPointed k} {A : AnalyticData P.D} {J : P.Path} {j₀ : Fin k}

/-! ### The zone -/

/-- An ordered tuple lies in the zone: the coordinate of its point `i` has norm between `t ^ 10`
and `2 t ^ 10`, that of its point `j` between `t ^ 32` and `t ^ 28`, and the others with the
centre form a tuple of `O`. -/
def FreeSetup.IsZoneLift (S : FreeSetup P A J j₀) (O : Set (SymmetricProductSpace P.D.Surface P.D.d))
    (t : ℝ) (p : Fin (P.D.d + 1) → P.D.Surface) (i j : Fin (P.D.d + 1)) : Prop :=
  i ≠ j ∧ p i ∈ (S.coord.coord 0).source ∧ p j ∈ (S.coord.coord 0).source ∧
    ‖S.coord.coord 0 (p i)‖ ∈ Icc (t ^ 10) (2 * t ^ 10) ∧
    ‖S.coord.coord 0 (p j)‖ ∈ Icc (t ^ 32) (t ^ 28) ∧
    SymmetricProductSpace.mk
      (fun n => if j.succAbove n = i then S.coord.point 0 else p (j.succAbove n)) ∈ O

/-! ### The path -/

open Classical in
/-- The properties of a path `J'` of the diagram with the pair of parameter `τ` and factor
`t ^ 40`, with its data
`A'`, the cut-off `χ` of the split path and the cut-off `β` of the zone.  The open sets `O ⊆ O'`
about the crossing tuples, on which the zone is exact and outside which it is empty, and the
height `η` of the marks do not depend on `t`. -/
structure IsFreeNeckModel (S : FreeSetup P A J j₀) (τ η : ℝ)
    (O O' : Set (SymmetricProductSpace P.D.Surface P.D.d)) (t : ℝ) (h : IsFreeScale τ (t ^ 40))
    (χ : P.D.Surface → ℝ) (β : ℝ → ℝ)
    (A' : AnalyticData (freePairData S.target S.disjoint h).addPair)
    (J' : EndomorphismPath 𝓘(ℝ, Fin (P.D.d + 1) → ℂ)
      (SymmetricProductSpace P.D.Surface (P.D.d + 1))) : Prop where
  /-- The parameter is positive. -/
  pos : 0 < t
  /-- It is less than one half. -/
  lt_half : t < 1 / 2
  /-- The path is a path of the data. -/
  isPath : A'.IsPath J'
  /-- The metric is that of the diagram. -/
  metric_eq : A'.metric = A.metric
  /-- The values of the cut-off. -/
  cutoff_mem : ∀ x, χ x ∈ Icc (0 : ℝ) 1
  /-- It is one inside `‖ζ‖ ≤ t ^ 26` away from the marks. -/
  cutoff_one : ∀ x ∈ (S.coord.coord 0).source, ‖S.coord.coord 0 x‖ ≤ t ^ 26 →
    (∀ m, t ≤ ‖S.coord.coord 0 x / (t ^ 40 : ℝ) - freeMark τ η m‖) → χ x = 1
  /-- It is zero outside `‖ζ‖ < t ^ 25` and near the marks. -/
  cutoff_zero : ∀ x, (x ∉ coordDisc S.coord (t ^ 25) ∨
    ∃ m, ‖S.coord.coord 0 x / (t ^ 40 : ℝ) - freeMark τ η m‖ < t ^ 2) → χ x = 0
  /-- The cut-off of the zone is smooth. -/
  contDiff_beta : ContDiff ℝ ∞ β
  /-- It is one below `t ^ 10`. -/
  beta_one : ∀ r ≤ t ^ 10, β r = 1
  /-- It is zero above `2 t ^ 10`. -/
  beta_zero : ∀ r, 2 * t ^ 10 ≤ r → β r = 0
  /-- The values of the cut-off of the zone. -/
  beta_mem : ∀ r, β r ∈ Icc (0 : ℝ) 1
  /-- Its derivative is at most `1 / t ^ 11`. -/
  deriv_beta : ∀ r, |deriv β r| ≤ 1 / t ^ 11
  /-- The path is `i` where a point is in the outer band. -/
  eq_I_band : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y : SymmetricProductSpace P.D.Surface (P.D.d + 1),
    (∃ a ∈ points y, a ∈ coordBand S.coord (t ^ 7) 2) →
    ∀ v : Fin (P.D.d + 1) → ℂ, J' s y v = Complex.I • v
  /-- It is `i` where not exactly one point is inside `‖ζ‖ < t ^ 6` and the tuple is not in the
  zone. -/
  eq_I_many : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p : Fin (P.D.d + 1) → P.D.Surface,
    (points (SymmetricProductSpace.mk p)).countP (· ∈ coordDisc S.coord (t ^ 6)) ≠ 1 →
    (∀ i j, ¬ S.IsZoneLift O' t p i j) →
    ∀ v : Fin (P.D.d + 1) → ℂ, J' s (SymmetricProductSpace.mk p) v = Complex.I • v
  /-- It is the split path where one point is inside `‖ζ‖ < t ^ 6` and the others are outside. -/
  eq_split : ∀ s ∈ Icc (0 : ℝ) 1,
    ∀ y ∈ (Stab.splitChart (d := P.D.d) (coordOuter S.coord (t ^ 6))
      (isOpen_coordDisc S.coord (t ^ 6)) (disjoint_coordOuter_coordDisc S.coord _)).target,
    ∀ v : Fin (P.D.d + 1) → ℂ, J' s y v = Stab.splitPath (coordOuter S.coord (t ^ 6))
      (isOpen_coordDisc S.coord (t ^ 6)) (disjoint_coordOuter_coordDisc S.coord _) χ J s y v
  /-- In the zone it is `i` on the other points and keeps the product of the two coordinates. -/
  zone : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (p : Fin (P.D.d + 1) → P.D.Surface) (i j : Fin (P.D.d + 1)),
    S.IsZoneLift O' t p i j → ∀ v w : Fin (P.D.d + 1) → ℂ,
    J' s (SymmetricProductSpace.mk p) (mkDeriv p v) = mkDeriv p w →
    (∀ n, n ≠ i → n ≠ j → w n = Complex.I * v n) ∧
      S.coord.coord 0 (p i) * Stab.planeDeriv (S.coord.coord 0) (p j) (w j) +
          S.coord.coord 0 (p j) * Stab.planeDeriv (S.coord.coord 0) (p i) (w i) =
        Complex.I * (S.coord.coord 0 (p i) * Stab.planeDeriv (S.coord.coord 0) (p j) (v j) +
          S.coord.coord 0 (p j) * Stab.planeDeriv (S.coord.coord 0) (p i) (v i))
  /-- In the middle of the zone it keeps `a + β(‖a‖) w` too. -/
  zone_exact : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (p : Fin (P.D.d + 1) → P.D.Surface) (i j : Fin (P.D.d + 1)),
    S.IsZoneLift O t p i j → ‖S.coord.coord 0 (p j)‖ ∈ Icc (t ^ 31) (t ^ 29) →
    ∀ v w : Fin (P.D.d + 1) → ℂ,
    J' s (SymmetricProductSpace.mk p) (mkDeriv p v) = mkDeriv p w →
    fderiv ℝ (fun q : ℂ × ℂ => q.1 + β ‖q.1‖ * q.2)
        (S.coord.coord 0 (p i), S.coord.coord 0 (p j))
        (Stab.planeDeriv (S.coord.coord 0) (p i) (w i), Stab.planeDeriv (S.coord.coord 0) (p j) (w j)) =
      Complex.I * fderiv ℝ (fun q : ℂ × ℂ => q.1 + β ‖q.1‖ * q.2)
        (S.coord.coord 0 (p i), S.coord.coord 0 (p j))
        (Stab.planeDeriv (S.coord.coord 0) (p i) (v i), Stab.planeDeriv (S.coord.coord 0) (p j) (v j))

open Classical in
/-- Paths for small pairs exist: with a fixed open set about the crossing tuples, whose tuples
avoid a fixed open set about the marked points, there is one for every parameter `τ` in `(0, 1]`,
every height of the marks and every small factor. -/
def FreeSetup.HasFreeNeckModels (S : FreeSetup P A J j₀) : Prop :=
  ∃ O O' : Set (SymmetricProductSpace P.D.Surface P.D.d),
    IsOpen O ∧ (∀ ξ ∈ S.crossings, ξ ∈ O) ∧ O ⊆ O' ∧ O' ⊆ A.nearDiagonal ∧
    (∀ x ∈ O', (points x).Nodup ∧ (points x).countP (· ∈ coordDisc S.coord 3) = 1) ∧
    (∃ W, IsOpen W ∧ A.marked ⊆ W ∧ ∀ x ∈ O', ∀ a ∈ points x, a ∉ W) ∧
    ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ η ∈ Ioo (0 : ℝ) (1 / 4), ∀ᶠ t : ℝ in 𝓝[>] 0,
      ∃ (h : IsFreeScale τ (t ^ 40))
      (χ : P.D.Surface → ℝ) (β : ℝ → ℝ)
      (A' : AnalyticData (freePairData S.target S.disjoint h).addPair)
      (J' : EndomorphismPath 𝓘(ℝ, Fin (P.D.d + 1) → ℂ)
        (SymmetricProductSpace P.D.Surface (P.D.d + 1))),
      IsFreeNeckModel S τ η O O' t h χ β A' J'

end FloerAnalysis.Link

end
