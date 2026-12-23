/-
Holomorphic Whitney disks in an almost complex manifold and their moduli spaces.
-/
import Canon.HeegaardFloer.Holomorphic.WhitneyDisk
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Data.Set.Card
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Moduli spaces of holomorphic disks

Let `X` be a smooth manifold with a path `J_s`, `s ∈ [0, 1]`, of almost complex structures, and
let `Tα`, `Tβ` be subsets of `X`.  The closed unit disk without the points `±i` is identified
holomorphically with the strip `[0, 1] × ℝ`, the boundary arc of non-negative real part being the
line `s = 1` and the point `-i` the end `t = -∞`.  A Whitney disk `u` is holomorphic for the path
when, as a map of the strip, it satisfies `∂u/∂s + J_s ∂u/∂t = 0`.  Translations of the strip
act on the holomorphic disks of a homotopy class, and the orbits form the unparametrised moduli
space.

## Main definitions

* `HeegaardFloer.IsAlmostComplexPath I J`: the family `J` is a smooth path of almost complex
  structures.
* `HeegaardFloer.moduliSpace I J Tα Tβ x y φ`: the set `M_J(φ)` of the `J`-holomorphic disks in
  the class `φ`.
* `HeegaardFloer.unparametrizedModuli I J Tα Tβ x y φ`: the set `M_J(φ) / ℝ` of unparametrised
  `J`-holomorphic disks in the class `φ`.
-/

open scoped Manifold ContDiff

namespace HeegaardFloer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {X : Type*} [TopologicalSpace X] [ChartedSpace H X]

/-- The strip coordinate `s ∈ [0, 1]` of a point `z` of the closed unit disk other than `±i`,
for the holomorphic identification of the disk without `±i` with the strip `[0, 1] × ℝ` that
sends `s + i t` to `-i (e^{iπ(s + it)} - i) / (e^{iπ(s + it)} + i)`: the argument of
`i (1 + i z) / (1 - i z)` divided by `π`.  It is `1` on the boundary arc of positive real part
and `0` on the arc of negative real part; the point `-i` is the end `t = -∞` of the strip and
`i` the end `t = +∞`. -/
noncomputable def stripCoordinate (z : ℂ) : ℝ :=
  Complex.arg (Complex.I * (1 + Complex.I * z) / (1 - Complex.I * z)) / Real.pi

/-- A map of the closed unit disk, extended to the complex plane by its value at the centre. -/
noncomputable def diskExtension (u : C(Metric.closedBall (0 : ℂ) 1, X)) (z : ℂ) : X :=
  open Classical in
  if h : z ∈ Metric.closedBall (0 : ℂ) 1 then u ⟨z, h⟩
  else u ⟨0, Metric.mem_closedBall_self zero_le_one⟩

/-- The family `J` is a smooth path of almost complex structures on the manifold `X`: for every
`s ∈ [0, 1]` and every point `p`, the endomorphism `J_s` of the tangent space at `p` has square
`-1`, and `(s, v) ↦ J_s v` is a smooth map from `[0, 1] × TX` to the tangent bundle `TX`. -/
def IsAlmostComplexPath [IsManifold I ∞ X]
    (J : ℝ → ∀ p : X, TangentSpace I p →L[ℝ] TangentSpace I p) : Prop :=
  (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ (p : X) (v : TangentSpace I p), J s p (J s p v) = -v) ∧
    ContMDiffOn (𝓘(ℝ, ℝ).prod I.tangent) I.tangent ∞
      (fun a : ℝ × TangentBundle I X => (⟨a.2.1, J a.1 a.2.1 a.2.2⟩ : TangentBundle I X))
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ)

/-- The map `u` of the closed unit disk into the manifold `X` is *holomorphic* for the family
`J` of endomorphisms of the tangent spaces of `X` indexed by `s`: it is smooth on the open
disk and there, at every point `z`, its derivative `du` satisfies `du (i v) = J_s (du v)` for
`s` the strip coordinate of `z`.  In the coordinates `s + i t` of the strip this is the equation
`∂u/∂s + J_s ∂u/∂t = 0`. -/
def IsHolomorphicDisk (J : ℝ → ∀ p : X, TangentSpace I p →L[ℝ] TangentSpace I p)
    (u : C(Metric.closedBall (0 : ℂ) 1, X)) : Prop :=
  ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (diskExtension u) (Metric.ball 0 1) ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1,
      mfderiv 𝓘(ℝ, ℂ) I (diskExtension u) z Complex.I =
        J (stripCoordinate z) (diskExtension u z) (mfderiv 𝓘(ℝ, ℂ) I (diskExtension u) z (1 : ℂ))

/-- The *moduli space* `M_J(φ)` of the holomorphic disks in the class `φ` of Whitney disks from
`x` to `y`, for a smooth path `J_s`, `0 ≤ s ≤ 1`, of almost complex structures on the manifold
`X`: the set of the Whitney disks from `x` to `y` that represent `φ` and are `J`-holomorphic.

Here a Whitney disk is a continuous map `u` of the closed unit disk into `X` with `u(-i) = x`,
`u(i) = y`, which sends the boundary arc of non-negative real part into `Tα` and the arc of
non-positive real part into `Tβ`.  The disk without `±i` is identified with the strip
`[0, 1] × ℝ`, the arc of non-negative real part being the line `s = 1` and the points `-i`, `i`
the ends `t = -∞`, `t = +∞`; the map `u` is `J`-holomorphic when it is smooth in the open disk
and satisfies `∂u/∂s + J_s ∂u/∂t = 0` in the coordinates `s + i t` of the strip, that is,
`du ∘ i = J_s ∘ du` at the points of strip coordinate `s`.

See more: ozsvath-szabo-holomorphic-disks p.20
See more: manolescu-ozsvath-sarkar-combinatorial p.7 ; entries p.10266
Convention: `X` is any smooth manifold and `Tα`, `Tβ` any subsets (the sources take the symmetric product of a surface and the two tori of a Heegaard diagram); the set is empty when `J` is not a smooth path of almost complex structures; `Tα` lies over the arc `Re ≥ 0`. -/
def moduliSpace [IsManifold I ∞ X] (J : ℝ → ∀ p : X, TangentSpace I p →L[ℝ] TangentSpace I p)
    (Tα Tβ : Set X) (x y : X) (φ : WhitneyClass Tα Tβ x y) :
    Set C(Metric.closedBall (0 : ℂ) 1, X) :=
  {u | IsAlmostComplexPath I J ∧
    ∃ h : IsWhitneyDisk Tα Tβ x y u, Quot.mk _ ⟨u, h⟩ = φ ∧ IsHolomorphicDisk I J u}

/-- The map `v` is a *translate* of the map `u` of the closed unit disk: `v = u ∘ τ` for a
holomorphic automorphism `τ z = (z - i c) / (1 + i c z)` of the disk with `-1 < c < 1`.  These
are the automorphisms of the disk fixing `i` and `-i`; in the coordinates of the strip
`[0, 1] × ℝ` they are the translations in the direction of `ℝ`. -/
def IsTranslate (u v : C(Metric.closedBall (0 : ℂ) 1, X)) : Prop :=
  ∃ c : ℝ, |c| < 1 ∧ ∀ z z' : Metric.closedBall (0 : ℂ) 1,
    (z' : ℂ) * (1 + Complex.I * c * z) = z - Complex.I * c → v z = u z'

/-- The *unparametrised moduli space* `M_J(φ) / ℝ` of holomorphic disks in the class `φ` of
Whitney disks from `x` to `y`, for a smooth path `J_s`, `0 ≤ s ≤ 1`, of almost complex
structures on the manifold `X`: the set of the orbits, under the translations of the strip, of
the Whitney disks from `x` to `y` representing `φ` that are holomorphic for the path.

Here the closed unit disk without `±i` is identified with the strip `[0, 1] × ℝ`, the arc of
non-negative real part being the line `s = 1` and `-i` the end `t = -∞`; a map `u` is holomorphic
when it is smooth in the open disk and satisfies `∂u/∂s + J_s ∂u/∂t = 0` in the coordinates
`s + i t` of the strip, that is, `du ∘ i = J_s ∘ du`; and the translations of the strip are the
automorphisms `z ↦ (z - i c) / (1 + i c z)`, `-1 < c < 1`, of the disk.  Each orbit is given as
the set of the translates of one disk.

See more: ozsvath-szabo-holomorphic-disks p.20
See more: manolescu-ozsvath-sarkar-combinatorial p.7 ; entries p.10266
Convention: `X` is any smooth manifold and `Tα`, `Tβ` any subsets; the set is empty when `J` is not a smooth path of almost complex structures; the disks are continuous on the closed disk, which at `±i` is the sources' asymptotic condition, and smooth in its interior. -/
def unparametrizedModuli [IsManifold I ∞ X]
    (J : ℝ → ∀ p : X, TangentSpace I p →L[ℝ] TangentSpace I p)
    (Tα Tβ : Set X) (x y : X) (φ : WhitneyClass Tα Tβ x y) :
    Set (Set C(Metric.closedBall (0 : ℂ) 1, X)) :=
  {O | ∃ u ∈ moduliSpace I J Tα Tβ x y φ, O = {v | IsTranslate u v}}

end HeegaardFloer
