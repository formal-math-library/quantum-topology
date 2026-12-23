/-
Framed tangles of dimension one.
-/
import Canon.FurtherTheorems.NormalTangle

/-!
# Framed tangles of dimension one

Baez and Dolan's framed `1`-tangles in `k + 2` dimensions: curves in the cube `[0, 1]^(k + 2)` with
a trivialisation of their normal bundle.  They are composed along the last coordinate, the height,
and placed side by side along the coordinate before it, the row.  The other `k` coordinates are
called depths.

This file defines the tangles and their isotopies, and says when a tangle is composed of two
others, when it is the mirror image of another, and when it is a cup or a crossing.

## Main definitions

* `FurtherTheorems.FramedCurves k a b`: the framed `1`-tangles in `k + 2` dimensions from the points
  with signs `a` to those with signs `b`.
* `FurtherTheorems.FramedCurves.IsIsotopic`: their isotopies.
-/

open Set HigherBord

namespace FurtherTheorems

variable {k : ℕ}

namespace FramedCurves

/-- The index of the height. -/
abbrev height : Fin (k + 2) := Fin.last (k + 1)

/-- The index of the row. -/
abbrev row : Fin (k + 2) := (Fin.last k).castSucc

/-- The indices of the depths. -/
abbrev depth (j : Fin k) : Fin (k + 2) := j.castSucc.castSucc

end FramedCurves

open FramedCurves

namespace NormalFraming

variable {M N : Set (EuclideanSpace ℝ (Fin (k + 2)))}

/-- Over the heights in `s` the curves run vertically, with constant bases. -/
def IsUpright (F : NormalFraming (k + 1) M) (s : Set ℝ) : Prop :=
  ∀ x : M, x.1 height ∈ s → ∀ t ∈ s,
    ∃ h : mapCoord height (fun _ => t) x.1 ∈ M, F.frame ⟨_, h⟩ = F.frame x

/-- The curves meet the height `t` in points that stand in a row, in the middle of the depths, with
the signs `a` from left to right.  At a positive point the basis is the standard one, and at a
negative point it is reflected along the row. -/
def HasSigns (F : NormalFraming (k + 1) M) (t : ℝ) (a : List Bool) : Prop :=
  ∃ p : Fin a.length → M, StrictMono (fun i => (p i).1 row) ∧ range p = {x | x.1 height = t} ∧
    ∀ i, (∀ j, (p i).1 (depth j) = 1 / 2) ∧ ∀ j, F.frame (p i) j =
      (bif a.get i then id else coordReflection row) (EuclideanSpace.single j.castSucc 1)

/-- Two sets of framed curves have the same points in `s`, with the same bases. -/
def EqOn (F : NormalFraming (k + 1) M) (G : NormalFraming (k + 1) N)
    (s : Set (EuclideanSpace ℝ (Fin (k + 2)))) : Prop :=
  ∀ x ∈ s, (x ∈ M ↔ x ∈ N) ∧ ∀ (h : x ∈ M) (h' : x ∈ N), F.frame ⟨x, h⟩ = G.frame ⟨x, h'⟩

end NormalFraming

/-- A framed `1`-tangle in `k + 2` dimensions from the points with signs `a` to those with signs
`b`: curves in the cube `[0, 1]^(k + 2)` that end at these points of its bottom and its top, with a
trivialisation of their normal bundle.  Every compact curve that is embedded in the closed cube with
its boundary in the bottom and the top, and with a trivialisation of its normal bundle, is isotopic
to one of these (`FurtherTheorems.FramedCurves.IsCubeTangle.exists_framedCurves`), and the part of
these in the cube is such a curve (`FurtherTheorems.FramedCurves.exists_isCubeTangle`).  Below and
above the cube the curves are continued by vertical half-lines with constant bases.  The signs
determine the framed points at the ends up to isotopy (`FurtherTheorems.FramedPoints.exists_hasSigns`,
`FurtherTheorems.FramedPoints.HasSigns.isIsotopic`).

See more: baez-dolan-higher-dimensional-algebra-tqft p.23
See more: baez-dolan-higher-dimensional-algebra-tqft p.24
Convention: the framing is one trivialisation, where the source takes its homotopy class, and the curves keep off the side walls, which up to isotopy is the same. They leave bottom and top vertically, at points in a row with the standard basis or its reflection; every framed 0-tangle can be so moved. -/
structure FramedCurves (k : ℕ) (a b : List Bool) where
  /-- The curves and their continuations. -/
  carrier : Set (EuclideanSpace ℝ (Fin (k + 2)))
  isClosed_carrier : IsClosed carrier
  mem_Ioo (x) (hx : x ∈ carrier) (i : Fin (k + 1)) : x i.castSucc ∈ Ioo (0 : ℝ) 1
  /-- The trivialisation of the normal bundle. -/
  framing : NormalFraming (k + 1) carrier
  isUpright_bottom : framing.IsUpright (Iic 0)
  isUpright_top : framing.IsUpright (Ici 1)
  hasSigns_bottom : framing.HasSigns 0 a
  hasSigns_top : framing.HasSigns 1 b

namespace FramedCurves

variable {a b c d e f : List Bool}

/-- The set that the curves of a family sweep out in space and time. -/
def track (F : ℝ → FramedCurves k a b) : Set (EuclideanSpace ℝ (Fin (k + 2)) × ℝ) :=
  {y | y.1 ∈ (F y.2).carrier}

/-- Two framed tangles are isotopic when a smooth family of framed tangles leads from one to the
other. For tangles with the same ends this is the usual notion: an isotopy of the space that moves
no point off the open cube carries the curves of one to those of the other, and the framing of one
to a framing that is homotopic to that of the other with fixed ends
(`FurtherTheorems.FramedCurves.isIsotopic_iff_exists_diffeomorph`). If the two have the same ends,
these can be kept fixed (`FurtherTheorems.FramedCurves.IsIsotopic.exists_runs`).

See more: baez-dolan-higher-dimensional-algebra-tqft p.24
Convention: the ends may move along the row in the meantime, which the source leaves open; tangles with the same ends are isotopic exactly when they are so with fixed ends. -/
def IsIsotopic (M N : FramedCurves k a b) : Prop :=
  ∃ F : ℝ → FramedCurves k a b, F 0 = M ∧ F 1 = N ∧ IsClosed (track F) ∧
    (∀ y ∈ track F, IsSubmersiveOnAt 2 (track F) (LinearMap.snd ℝ _ ℝ) ⊤ y) ∧
    Continuous fun y : track F => (F y.1.2).framing.frame ⟨y.1.1, y.2⟩

/-- The tangle `L` is `M` up to some height and `N` from there on. -/
def IsStack (L : FramedCurves k a b) (M : FramedCurves k c d) (N : FramedCurves k e f) : Prop :=
  ∃ t ∈ Ioo (0 : ℝ) 1, M.framing.IsUpright (Ici t) ∧ N.framing.IsUpright (Iic t) ∧
    L.framing.EqOn M.framing {x | x height ≤ t} ∧ L.framing.EqOn N.framing {x | t ≤ x height}

/-- The tangle `L` consists of `M` on the left and `N` on the right of a vertical wall. -/
def IsBeside (L : FramedCurves k a b) (M : FramedCurves k c d) (N : FramedCurves k e f) : Prop :=
  ∃ r, (∀ x ∈ M.carrier, x row < r) ∧ (∀ x ∈ N.carrier, r < x row) ∧
    L.framing.EqOn M.framing {x | x row ≤ r} ∧ L.framing.EqOn N.framing {x | r ≤ x row}

/-- The tangle `M` is the mirror image of `N`, with the height reversed. -/
def IsMirror (M : FramedCurves k a b) (N : FramedCurves k c d) : Prop :=
  ∃ h : M.carrier = mapCoord height (1 - ·) ⁻¹' N.carrier, ∀ (x : M.carrier) j,
    M.framing.frame x j = coordReflection height (N.framing.frame ⟨_, h.le x.2⟩ j)

/-- The framing is that of the projection to the plane of the row and the height: up to tangent
vectors, it contains the unit vectors of the depths. -/
def IsBlackboard (M : FramedCurves k a b) : Prop :=
  ∀ (x : M.carrier) (j : Fin k), EuclideanSpace.single (depth j) 1 - M.framing.frame x j.castSucc ∈
    tangentSpace M.carrier (x : EuclideanSpace ℝ (Fin (k + 2)))

/-- The tangle is a planar arc that comes down from the top, turns once and goes up again: nothing
ends at the bottom, and only one point has a horizontal tangent. -/
def IsCup (M : FramedCurves k a b) : Prop :=
  a = [] ∧ M.IsBlackboard ∧ (∀ x ∈ M.carrier, ∀ j, x (depth j) = 1 / 2) ∧
    ∃! x, x ∈ M.carrier ∧ ∀ v ∈ tangentSpace M.carrier x, v height = 0

/-- The tangle consists of two rising curves that change places, and where they cross in
projection the one that comes from the left lies deeper. -/
def IsCrossing (M : FramedCurves k a b) : Prop :=
  M.IsBlackboard ∧ ∃ (p q : ℝ → EuclideanSpace ℝ (Fin (k + 2))) (j : Fin k),
    M.carrier = range p ∪ range q ∧ Continuous p ∧ Continuous q ∧
    (∀ t, p t height = t ∧ q t height = t) ∧ p 0 row < q 0 row ∧ q 1 row < p 1 row ∧
    ∀ t, p t row = q t row → q t (depth j) < p t (depth j)

end FramedCurves

end FurtherTheorems
