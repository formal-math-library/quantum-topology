import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.CategoryTheory.Action.Basic
import Mathlib.CategoryTheory.Comma.Over.Pullback

noncomputable section

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry

variable {C : Scheme.{u}} {W : Type*} [Group W]

/-- The fixed-point subscheme `X^w` of `w` on a `W`-scheme `X` over `C`: the pull-back of the
diagonal `X → X ×_C X` along `(𝟙, w)`.
See more: donagi-pantev-langlands-hitchin, §1.4.2, unnumbered.
Catalogue: rt-con-ramification-divisor-cameral-cover-labeled-roots. -/
def fixedLocus (X : Action (Over C) W) (w : W) : Scheme.{u} :=
  pullback (pullback.diagonal X.V.hom)
    (pullback.lift (𝟙 X.V.left) (Over.Hom.left (X.ρ w))
      (by rw [Category.id_comp]; exact (Over.w (X.ρ w)).symm))

/-- The immersion `X^w → X`.
See more: donagi-pantev-langlands-hitchin, §1.4.2, unnumbered.
Catalogue: rt-con-ramification-divisor-cameral-cover-labeled-roots. -/
def fixedLocusι (X : Action (Over C) W) (w : W) : fixedLocus X w ⟶ X.V.left :=
  pullback.snd _ _

/-- The inertia group of a point `x`: the `w ∈ W` with `x ∈ X^w`.
See more: donagi-pantev-langlands-hitchin, §1.4.2, unnumbered.
Catalogue: rt-def-simple-galois-ramification-cameral-cover. -/
def inertia (X : Action (Over C) W) (x : X.V.left) : Set W :=
  {w | x ∈ Set.range fun y : fixedLocus X w => fixedLocusι X w y}

/-- The subdivisor `D^α = X^{s_α}` of the ramification divisor labelled by the root `α`, as a
scheme over `X`.
See more: donagi-pantev-langlands-hitchin, §1.4.2, unnumbered.
Catalogue: rt-con-ramification-divisor-cameral-cover-labeled-roots. -/
def ramificationComponent (X : Action (Over C) W) {ι : Type*} (s : ι → W) (i : ι) :
    Over X.V.left :=
  Over.mk (fixedLocusι X (s i))

/-- The ramification divisor `D = ⨆_α D^α` as a scheme over `X`: the coproduct of the
`X^{s_α} → X`. Index each reflection once (one `α` per pair `±α`, e.g. the positive roots): an
index listed twice gives its summand twice. Under simple Galois ramification the summands are
pairwise disjoint in `X`.
See more: donagi-pantev-langlands-hitchin, §1.4.2, unnumbered.
Catalogue: rt-con-ramification-divisor-cameral-cover-labeled-roots. -/
def ramificationDivisor (X : Action (Over C) W) {ι : Type*} [Small.{u} ι] (s : ι → W) :
    Over X.V.left :=
  Over.mk (Sigma.desc fun i => fixedLocusι X (s i))

/-- The support of the ramification divisor `D = ⋃_α D^α`.
See more: donagi-pantev-langlands-hitchin, §1.4.2, unnumbered.
Catalogue: rt-con-ramification-divisor-cameral-cover-labeled-roots. -/
def cameralRamificationLocus (X : Action (Over C) W) {ι : Type*} (s : ι → W) : Set X.V.left :=
  ⋃ i, Set.range fun y : fixedLocus X (s i) => fixedLocusι X (s i) y

/-- `C̃⁰`: the complement of the ramification divisor.
See more: donagi-pantev-langlands-hitchin, §4.7.1, unnumbered.
Catalogue: rt-con-ramification-divisor-cameral-cover-labeled-roots. -/
def unramifiedLocus (X : Action (Over C) W) {ι : Type*} (s : ι → W) : Set X.V.left :=
  (cameralRamificationLocus X s)ᶜ

/-- A `W`-scheme over `C` has simple Galois ramification. `X` is reduced, and each inertia group
is trivial or `{1, s i}` for one index `i`. Each `X^{s i}` is reduced: the ramification points
have ramification index one. Reading `i` as a root needs `s` to list the reflections of a Weyl
group; the type does not impose this, nor that any `s i` is an involution. For surjective `s`
(e.g. `s = id`) the clause that a nontrivial inertia element is some `s i` is vacuous, leaving:
`X` reduced, every inertia group with at most two elements, and every `X^w` reduced.
See more: donagi-pantev-langlands-hitchin, §1.4.2, unnumbered.
Catalogue: rt-def-simple-galois-ramification-cameral-cover. -/
def HasSimpleGaloisRamification (X : Action (Over C) W) {ι : Type*} (s : ι → W) : Prop :=
  IsReduced X.V.left ∧
    (∀ (x : X.V.left) (w : W), w ∈ inertia X x → w ≠ 1 →
      (∃ i, w = s i) ∧ ∀ w' ∈ inertia X x, w' = 1 ∨ w' = w) ∧
    ∀ i, IsReduced (fixedLocus X (s i))

end AlgebraicGeometry
