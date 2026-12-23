import Canon.CobordismLow.Framed.Composition
import Canon.CobordismLow.Framed.TwoBordism
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Whiskering of framed 2-bordisms by framed 1-bordisms

A 2-bordism is whiskered on the left by a 1-bordism `M` by putting `M` before it, moved in time
by the length of `M`. It is whiskered on the right by `N` by following it with the product of the
line with `N`, which starts at a time `c s` that varies with the height `s` from the length of the
source to that of the target and lies beyond the surface in between. The sliding changes the frame
of the product by its differential, which is switched off on the collars of `N`, where the
framing stays constant.

## Main definitions

* `CobordismLow.FramedTwoBordism.IsWhiskerLeft`: whiskering on the left.
* `CobordismLow.FramedTwoBordism.IsWhiskerRight`: whiskering on the right.
-/

open Set Topology Filter
open scoped ContDiff

noncomputable section

namespace CobordismLow

namespace FramedSurface

/-- The points whose time is less than `c` of their height. -/
def leftOfCurve (c : ℝ → ℝ) : Set SurfaceSpace := {q | q.2.1 < c q.1}

/-- The points whose time is more than `c` of their height. -/
def rightOfCurve (c : ℝ → ℝ) : Set SurfaceSpace := {q | c q.1 < q.2.1}

/-- The point whose time is less by `c` of the height. -/
def unshear (c : ℝ → ℝ) (q : SurfaceSpace) : SurfaceSpace := (q.1, (q.2.1 - c q.1, q.2.2))

/-- The frame of `A` slid in time by `c` of the height: a vector with height component `a` gets
`μ r * a * deriv c s` added to its time component, where `s` is the height and `r` the time
before sliding. For `μ = 1` this is the differential of the sliding. -/
def shearFrame (A : FramedSurface) (c μ : ℝ → ℝ) (q : SurfaceSpace) : Fin 2 → SurfaceSpace :=
  fun i ↦ A.frame (unshear c q) i +
    (0, (μ (q.2.1 - c q.1) * (A.frame (unshear c q) i).1 * deriv c q.1, 0))

end FramedSurface

namespace FramedTwoBordism

open FramedSurface

variable {X Y Z : FramedPoints}

/-- A smooth non-negative function of the height that is `L` far below and `L'` far above. -/
def IsProfile (L L' : ℝ) (c : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ c ∧ (∀ s, 0 ≤ c s) ∧ ∃ K, (∀ s, s ≤ -K → c s = L) ∧ ∀ s, K ≤ s → c s = L'

/-- A profile is smooth. -/
theorem IsProfile.contDiff {L L' : ℝ} {c : ℝ → ℝ} (h : IsProfile L L' c) : ContDiff ℝ ∞ c := h.1

/-- A profile is nowhere negative. -/
theorem IsProfile.nonneg {L L' : ℝ} {c : ℝ → ℝ} (h : IsProfile L L' c) (s : ℝ) : 0 ≤ c s :=
  h.2.1 s

/-- A profile is constant far below and far above. -/
theorem IsProfile.exists_eq {L L' : ℝ} {c : ℝ → ℝ} (h : IsProfile L L' c) :
    ∃ K, (∀ s, s ≤ -K → c s = L) ∧ ∀ s, K ≤ s → c s = L' :=
  h.2.2

/-- `U` is `M` followed by `S`: it is the product on `M` up to some time after the length of `M`
and `S` moved in time by that length from some time before it on.

See more: pstragowski-dualizable-objects-bicategories p.60
Convention: horizontal gluing is given by the two whiskerings; the first bordism is continued up to some time past its length, where both pieces are the sheet of the middle object, so no choice is made. -/
def IsWhiskerLeft (M : FramedBordism X Y) {N N' : FramedBordism Y Z} (S : FramedTwoBordism N N')
    (U : FramedTwoBordism (M.comp N) (M.comp N')) : Prop :=
  ∃ η > 0, AgreeOn (beforeTime (M.length + η)) U.toSurface M.toSurface ∧
    AgreeOn (afterTime (M.length - η)) U.toSurface (S.toSurface.translate 0 M.length)

/-- `U` is `S` followed by `N`: for a profile `c` from the length of the source to that of the
target, beyond which `S` is the sheet, it is `S` up to some time after `c s` at each height `s`
and the product on `N` slid by `c` from some time before it on, with a framing that is constant on
the collar of `N` at its start.

See more: pstragowski-dualizable-objects-bicategories p.60
Convention: as a surface over a plane has ends of possibly different lengths, the glued copy of the cylinder on N is slid by a profile; its framing is pushed forward by the sliding and, on the collars, changed back to the constant one, so composites are determined up to isomorphism-isotopy. -/
def IsWhiskerRight {M M' : FramedBordism X Y} (S : FramedTwoBordism M M') (N : FramedBordism Y Z)
    (U : FramedTwoBordism (M.comp N) (M'.comp N)) : Prop :=
  ∃ c μ : ℝ → ℝ, ∃ η > 0, IsProfile M.length M'.length c ∧ ContDiff ℝ ∞ μ ∧
    (∀ r < η, μ r = 0) ∧
    AgreeOn (rightOfCurve fun s ↦ c s - η) S.toSurface Y.sheet ∧
    AgreeOn (leftOfCurve fun s ↦ c s + η) U.toSurface S.toSurface ∧
    ∀ q ∈ rightOfCurve (fun s ↦ c s - η),
      (q ∈ U.toSurface.carrier ↔ unshear c q ∈ N.toSurface.carrier) ∧
        U.toSurface.frame q = N.toSurface.shearFrame c μ q

end FramedTwoBordism

end CobordismLow
