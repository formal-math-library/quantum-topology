import Canon.Geometry.Manifold.MorseTheory.Fiberwise
import Canon.Geometry.Manifold.MorseTheory.ZPath
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.Topology.Category.TopCat.Limits.Pullbacks
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Moduli spaces of flow lines and of Z-paths

For a fibre bundle with a function that is Morse on the fibres and a field along the fibres we
define the flow lines between two points of a fibre, also broken ones, the strata that compactify
them, and the spaces of Z-paths. All are defined as sets or types, without a topology.

## Main definitions

* `Bundle.ZPathSpace`: the Z-paths, one point for each path;
* `Bundle.zPathsFrom`, `Bundle.inverseZPathsTo`: the Z-paths from a critical locus, and the inverse
  Z-paths to one.
-/

open Set Filter Bundle Manifold CategoryTheory Limits OnePoint
open scoped Manifold Topology

noncomputable section

namespace TopCat

universe u

variable {X : Type u} [TopologicalSpace X]

def overFiber (Y : Over (TopCat.of X)) (s : X) : Set Y.left := {y | Y.hom y = s}

def fiberwiseProd (Y₁ Y₂ : Over (TopCat.of X)) : Over (TopCat.of X) :=
  Over.mk (pullback.fst Y₁.hom Y₂.hom ≫ Y₁.hom)

end TopCat

namespace Bundle

variable {EB HB B F : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  [TopologicalSpace B] [ChartedSpace HB B] (J : ModelWithCorners ℝ EB HB)
  [NormedAddCommGroup F] [NormedSpace ℝ F] {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ b, TopologicalSpace (E b)] [FiberBundle F E]

def verticalFlowLineSpace (ξ : TotalSpace F E → F) : Set (TotalSpace F E × TotalSpace F E) :=
  {z | z.1.proj = z.2.proj ∧ ∃ γ, IsVerticalTrajectory ξ z.1.proj γ ∧
    γ 0 = trivializationCoord z.1 ∧ ∃ T > 0, fiberPoint z.1.proj (γ T) = z.2}

variable (F E) in
def ellInfinity : Set (TotalSpace (OnePoint F) fun b ↦ OnePoint (E b)) := {x | x.2 = ∞}

variable (F E) in
def extendedDiagonal : Set ((TotalSpace (OnePoint F) fun b ↦ OnePoint (E b)) ×
    (TotalSpace (OnePoint F) fun b ↦ OnePoint (E b))) :=
  {z | z.1.proj = z.2.proj ∧ (z.1 = z.2 ∨ z.1 ∈ ellInfinity F E ∨ z.2 ∈ ellInfinity F E)}

def criticalComponents (ξ : TotalSpace F E → F) : Set (Set (TotalSpace F E)) :=
  {P | ∃ x, ξ x = 0 ∧ P = pathComponentIn {y | ξ y = 0} x}

structure BrokenFlowLine (ξ : TotalSpace F E → F) (x y : TotalSpace F E) (r : ℕ) where
  curve : Fin (r + 1) → ℝ → F
  locus : Fin r → Set (TotalSpace F E)
  one_le : 1 ≤ r
  ne : x ≠ y
  regular : ξ x ≠ 0 ∧ ξ y ≠ 0
  integral : ∀ i, IsIntegralCurveOn (curve i) (fun _ w ↦ -ξ (fiberPoint x.proj w))
    (if i.1 = 0 then Ici 0 else if i.1 = r then Iic 0 else univ)
  start : fiberPoint x.proj (curve 0 0) = x
  finish : fiberPoint x.proj (curve (Fin.last r) 0) = y
  locus_mem : ∀ i, locus i ∈ criticalComponents ξ
  locus_injective : Function.Injective locus
  limit : ∀ i : Fin r, ∃ z ∈ locus i,
    Tendsto (fun T ↦ fiberPoint x.proj (curve i.castSucc T)) atTop (𝓝 z) ∧
      Tendsto (fun T ↦ fiberPoint x.proj (curve i.succ T)) atBot (𝓝 z)

def ascendingRow (ξ : TotalSpace F E → F) {N : ℕ} (p : Fin N → Set (TotalSpace F E)) (s : B)
    (i : Fin N) : Set (TotalSpace F E) := ascendingManifold ξ (p i) ∩ {x | x.proj = s}

def descendingColumn (ξ : TotalSpace F E → F) {N : ℕ} (p : Fin N → Set (TotalSpace F E)) (s : B)
    (i : Fin N) : Set (TotalSpace F E) := descendingManifold ξ (p i) ∩ {x | x.proj = s}

def trajectoryMatrix (ξ : TotalSpace F E → F) {N : ℕ} (p : Fin N → Set (TotalSpace F E)) (s : B)
    (i j : Fin N) : Type _ :=
  {m : TrajectorySpace ξ (p i) (p j) // i ≠ j ∧ TrajectorySpace.proj ξ (p i) (p j) m = s}

def matrixStratum (ξ : TotalSpace F E → F) {N : ℕ} (p : Fin N → Set (TotalSpace F E)) (k : ℕ) :
    Type _ := Σ s : B, Σ i : Fin (k + 1) → Fin N, ascendingRow ξ p s (i 0) ×
    (∀ l : Fin k, trajectoryMatrix ξ p s (i l.castSucc) (i l.succ)) ×
      descendingColumn ξ p s (i (Fin.last k))

def descendingInfinity (ξ : TotalSpace F E → F) : Set (TotalSpace F E) :=
  {x | ∃ γ, IsVerticalTrajectory ξ x.proj γ ∧ γ 0 = trivializationCoord x ∧
    Tendsto γ atBot (cocompact F)}

def ascendingInfinity (ξ : TotalSpace F E → F) : Set (TotalSpace F E) :=
  {x | ∃ γ, IsVerticalTrajectory ξ x.proj γ ∧ γ 0 = trivializationCoord x ∧
    Tendsto γ atTop (cocompact F)}

abbrev TrajectorySpaceToInfinity (ξ : TotalSpace F E → F) (p : Set (TotalSpace F E)) : Type _ :=
  Quot (TrajectoryRel ξ (descendingManifold ξ p ∩ ascendingInfinity ξ))

abbrev TrajectorySpaceFromInfinity (ξ : TotalSpace F E → F) (q : Set (TotalSpace F E)) :
    Type _ :=
  Quot (TrajectoryRel ξ (descendingInfinity ξ ∩ ascendingManifold ξ q))

/-- The **space of Z-paths** of `(ξ, η)`, for all pairs of end points: one point for each Z-path, up
to the parametrisation of its segments.

A Z-path may begin and end with a vertical segment of length zero, which only stays where it is.
Such segments are disregarded: two Z-paths with the same end points give the same point if their
segments of positive length correspond to each other, in order, and corresponding segments differ by
an increasing change of the parameter.

See more: watanabe-smale-conjecture-disproof p.25 ; watanabe-smale-conjecture-disproof p.20
Convention: an end segment of length zero does not count, so each path is one point of the space. That is what Proposition 3.20 of the source needs; by the letter of its definition, a path that starts along a critical locus would be two points, with and without such a segment. -/
abbrev ZPathSpace (f : TotalSpace F E → ℝ) (ξ : TotalSpace F E → F) (h : B → ℝ)
    (η : (b : B) → TangentSpace J b) : Type _ :=
  Σ z : TotalSpace F E × TotalSpace F E, Quot fun γ γ' : ZPath J f ξ h η z.1 z.2 ↦
    ∃ e : {i // (γ.seg i).lo < (γ.seg i).hi} ≃o {i // (γ'.seg i).lo < (γ'.seg i).hi},
      ∀ i : {i // (γ.seg i).lo < (γ.seg i).hi}, (γ.seg i).Reparam (γ'.seg (e i))

/-- The point of the space of Z-paths that a Z-path gives. -/
def ZPathSpace.mk {f : TotalSpace F E → ℝ} {ξ : TotalSpace F E → F} {h : B → ℝ}
    {η : (b : B) → TangentSpace J b} {x y : TotalSpace F E} (γ : ZPath J f ξ h η x y) :
    ZPathSpace J f ξ h η := ⟨(x, y), Quot.mk _ γ⟩

variable {J} in
/-- The two end points of a Z-path: where it starts, and where it ends. -/
def ZPathSpace.ends {f : TotalSpace F E → ℝ} {ξ : TotalSpace F E → F} {h : B → ℝ}
    {η : (b : B) → TangentSpace J b} (c : ZPathSpace J f ξ h η) : TotalSpace F E × TotalSpace F E :=
  c.1

/-- The **space of Z-paths from `p`**: the points of the space of Z-paths that start on the critical
locus `p` in the fibre over the base point `b₀`. The limits of such paths, with which the source
makes the space compact, are not included.

See more: watanabe-smale-conjecture-disproof p.26 -/
def zPathsFrom (f : TotalSpace F E → ℝ) (ξ : TotalSpace F E → F) (h : B → ℝ)
    (η : (b : B) → TangentSpace J b) (p : Set (TotalSpace F E)) (b₀ : B) :
    Set (ZPathSpace J f ξ h η) :=
  {c | c.ends.1 ∈ p ∧ c.ends.1.proj = b₀}

/-- The **space of inverse Z-paths to `q`**: an inverse Z-path is a Z-path of `(-ξ, η)` run
backwards, so it ends where that starts. It is given by that Z-path, and the space consists of those
that start on the critical locus `q` in the fibre over the base point `b₀`. As for the Z-paths from
a critical locus, limits of such paths are not included.

See more: watanabe-smale-conjecture-disproof p.26 -/
def inverseZPathsTo (f : TotalSpace F E → ℝ) (ξ : TotalSpace F E → F) (h : B → ℝ)
    (η : (b : B) → TangentSpace J b) (q : Set (TotalSpace F E)) (b₀ : B) :
    Set (ZPathSpace J (fun x ↦ -f x) (fun x ↦ -ξ x) h η) :=
  {c | c.ends.1 ∈ q ∧ c.ends.1.proj = b₀}

end Bundle
