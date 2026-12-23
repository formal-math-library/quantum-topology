/-
Families of curves with boundary on a threefold that acquire a node.
-/
import Canon.Lemmas.BareCurves.Linear.Adapted
import Canon.Lemmas.BareCurves.Linear.Transport

/-!
# Families of curves that acquire a node

Holomorphic curves with boundary on a threefold tend to a curve with a node, or to one with an
interior point on the threefold.  Off small discs at the node they are near the limit curve, and so
are sections and operators; over the thin parts of the curves sections are compared with sections
over the discs. The signs of the curves are computed from these data.

## Main definitions

* `BareCurves.Pinching J' i u I v`: the curves `v r` tend to `u` for `r → 0`.
* `BareCurves.Pinching.operator`: the operators that link their signs to the sign of `u`.

This file contains definitions for lemmas only.
-/

open Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- **A pinching** of the curves `v r`, for `r > 0` and `r → 0`, to the curve `u`.  Off the set
`disc`, a union of small discs in the domain of `u`, they are near `u`, and `map r` identifies the
domains; the rest of the domain of `v r` is its thin part.  With the terms `term r` of order zero
the linearised equation commutes over the thin part with the rotation `turn r`, which extends the
rotation `I` along `u`.  Solutions over the thin part are near sections `z` over the discs with a
pole, which enters the equation by `pole`; its coefficient `x` is the residue, and `jump z` is about
`ratio r * x`. -/
structure Pinching (J' : ℝ → EndoField E X) (i : M → X) (u : S → X) (I : S → E →L[ℝ] E)
    (v : ℝ → BareMap (range i)) where
  /-- The curves as maps of the domain of `u`. -/
  path : ℝ → S → X
  /-- The domain of `u` off the discs as a part of the domains of the curves. -/
  map : ∀ r, S → (v r).carrier
  /-- The inverse of this map. -/
  inv : ∀ r, (v r).carrier → S
  /-- The discs. -/
  disc : Set S
  /-- Larger discs. -/
  largeDisc : Set S
  /-- Transport of tangent vectors to the curves. -/
  transport : ℝ → S → E →L[ℝ] E
  /-- The inverse of the transport. -/
  transportInv : ℝ → S → E →L[ℝ] E
  /-- Rotations of the normal planes of the curves. -/
  turn : ∀ r, (v r).carrier → E →L[ℝ] E
  /-- Terms of order zero over the thin parts. -/
  term : ∀ r, (v r).carrier → E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E
  /-- The ratio between the jump and the residue. -/
  ratio : ℝ → ℝ
  /-- The residue of a section over the thin part. -/
  residue : ∀ r, ((v r).carrier → E) → ℝ
  /-- The jump of a section at the node. -/
  jump : (S → E) → ℝ
  /-- The image of a section with a pole. -/
  pole : S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E
  isClosed_disc : IsClosed disc
  disc_subset : disc ⊆ interior largeDisc
  -- every component of `S` has points off the large discs
  nonempty_inter : ∀ p, (connectedComponent p ∩ (closure largeDisc)ᶜ).Nonempty
  path_zero : path 0 = u
  contMDiffAt_path : ∀ p ∈ (interior disc)ᶜ,
    ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞ (fun q : ℝ × S => path q.1 q.2) (0, p)
  isTransport : IsTransport J' i 0 path (interior disc)ᶜ transport transportInv
  isBorderedCurve : ∀ᶠ r in 𝓝[>] 0, IsBorderedCurve (J' r) i (v r).toFun
  contMDiffAt_map : ∀ᶠ r in 𝓝[>] 0, ∀ p ∈ (interior disc)ᶜ, ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ (map r) p ∧
    ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ (inv r) (map r p) ∧
    (∀ᶠ q in 𝓝 p, inv r (map r q) = q ∧ (v r).toFun (map r q) = path r q ∧
      (map r q ∈ (𝓡∂ 2).boundary (v r).carrier ↔ q ∈ (𝓡∂ 2).boundary S)) ∧
    ∀ᶠ q in 𝓝 (map r p), map r (inv r q) = q
  isBoundaryRotation : ∀ᶠ r in 𝓝[>] 0, IsBoundaryRotation (J' r) i (v r).toFun (turn r)
  turn_map : ∀ᶠ r in 𝓝[>] 0, ∀ p ∈ (interior disc)ᶜ, ∀ e,
    turn r (map r p) (transport r p e) = transport r p (I p e)
  term_mem : ∀ᶠ r in 𝓝[>] 0,
    term r ∈ bundlePotentials (J' r) (v r).toFun fun p => -(turn r p).comp (turn r p)
  term_map : ∀ᶠ r in 𝓝[>] 0, ∀ p ∈ (interior disc)ᶜ, term r (map r p) = 0
  commute : ∀ᶠ r in 𝓝[>] 0, ∀ w ∈ normalSections (v r).toFun i (turn r), ∀ p ∉ map r '' largeDiscᶜ,
    bundleOperator (J' r) (v r).toFun (fun p => -(turn r p).comp (turn r p)) (term r)
        (fun q => turn r q (w q)) p =
      (turn r p).comp (bundleOperator (J' r) (v r).toFun (fun p => -(turn r p).comp (turn r p))
        (term r) w p)
  -- over the discs the equation along `u` commutes with `I`, and its solutions continue uniquely
  normalOperator_one : ∀ z ∈ normalSections u i I, ∀ p ∈ largeDisc,
    normalOperator (J' 0) u I 1 z p = normalOperator (J' 0) u I 0 z p
  eq_zero : ∀ z ∈ normalSections u i I, (∀ p ∈ largeDisc, normalOperator (J' 0) u I 0 z p = 0) →
    (∀ p ∉ largeDisc, z p = 0) → z = 0
  exists_jump : ∃ z ∈ normalSections u i I,
    (∀ p ∈ largeDisc, normalOperator (J' 0) u I 0 z p = 0) ∧ jump z ≠ 0
  jump_eq : ∃ l ∈ pointForms S E, ∃ l' ∈ pointForms S E, jump = l - l'
  residue_mem : ∀ᶠ r in 𝓝[>] 0, residue r ∈ pointForms (v r).carrier E
  tendsto_ratio : Tendsto ratio (𝓝[>] 0) atTop
  pole_mem : pole ∈ bundleForms (J' 0) u (fun p => -(I p).comp (I p)) ∧ ∀ p ∉ disc, pole p = 0
  -- solutions over the thin parts
  splits : ∃ (m n : ℕ) (η : Fin m → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E)
    (l : Fin n → S → E →L[ℝ] ℝ) (C : ℝ),
    (∀ j, η j ∈ bundleForms (J' 0) u (fun p => -(I p).comp (I p)) ∧ ∀ p ∉ disc, η j p = 0) ∧
    (∀ k w, IsSmoothAlong u w → Continuous fun p => l k p (w p)) ∧
    ∀ ε > 0, ∀ᶠ r in 𝓝[>] 0, ∀ t ∈ Icc (0 : ℝ) 1, ∀ w ∈ normalSections (v r).toFun i (turn r),
      (∀ p ∉ map r '' largeDiscᶜ, bundleOperator (J' r) (v r).toFun
        (fun p => -(turn r p).comp (turn r p)) (fun p => t • term r p) w p = 0) →
      ∃ z ∈ normalSections u i I, ∃ (x : ℝ) (a : Fin m → S → ℝ),
        (∀ p ∉ disc, z p = transportInv r p (w (map r p))) ∧
        (∀ p ∈ largeDisc, normalOperator (J' 0) u I 0 z p + x • pole p = ∑ j, a j p • η j p) ∧
        (z = 0 → w = 0) ∧
        ∀ c : ℝ, (∀ k, ∀ p ∈ largeDisc \ disc, |l k p (z p)| ≤ c) →
          (∀ j p, |a j p| ≤ ε * c) ∧ |x| ≤ C * c ∧
            |jump z - t * ratio r * x| ≤ ε * (1 + t * ratio r) * c ∧ |residue r w - x| ≤ ε * c

/-- The normal operators of the curves of a pinching with `t` times the terms over the thin parts:
for `s = 0` all of the operator, and for `s = 1` its part that commutes with the rotation. -/
def Pinching.operator {J' : ℝ → EndoField E X} {i : M → X} {u : S → X} {I : S → E →L[ℝ] E}
    {v : ℝ → BareMap (range i)} (P : Pinching J' i u I v) (r t s : ℝ) (w : (v r).carrier → E)
    (p : (v r).carrier) : EuclideanSpace ℝ (Fin 2) →L[ℝ] E :=
  normalOperator (J' r) (v r).toFun (P.turn r) s w p + t • (P.term r p (w p) -
    (s / 2) • (P.term r p (w p) + (P.turn r p).comp (P.term r p (P.turn r p (w p)))))

end BareCurves

end
