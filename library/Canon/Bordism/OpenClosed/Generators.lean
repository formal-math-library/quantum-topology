/-
The generators of open-closed cobordisms.
-/
import Canon.Bordism.OpenClosed.Collared
import Canon.Lemmas.OpenClosedBordism.PlanarGenerators

/-!
# The generators

Ten open-closed cobordisms generate all others with cylinders, disjoint unions and permutations:
the disc and the pair of pants and their reverses for circles, the half disc and the hexagon which
merges two intervals and their reverses for intervals, and the zipper and its reverse between
the circle and the interval.

## Main definitions

* `OpenClosedBordism.reverse W`: the cobordism `W` read backwards.
* `OpenClosedBordism.IsPlanarEmbedding W ι`: `ι` embeds `W` in the oriented plane.
* `OpenClosedBordism.disc`, `cap`, `pants`, `copants`: the closed generators.
* `OpenClosedBordism.halfDisc`, `halfDiscCap`, `merge`, `split`: the open generators.
* `OpenClosedBordism.zipper`, `cozipper`: the generators between circle and interval.

## Implementation notes

Each generator is a cobordism with a standard planar model: a region of the plane, with the
orientation of the plane, and a parametrisation of each end. A cobordism is determined up to
equivalence by such a model (`OpenClosedBordism.equiv_of_isPlanarEmbedding`), so a generator may
be any cobordism which has it.
-/

open scoped Manifold ContDiff
open Set Function Manifold PlanarDomain

noncomputable section

namespace OpenClosedBordism

open CompactOrientedCurve (circleVal intervalVal)

variable {X Y : CompactOrientedCurve}

/-- The cobordism `W` from `X` to `Y` with the opposite orientation, a cobordism from `Y` to
`X`: the same surface and the same two embedded ends, so that the incoming end becomes the
outgoing one and the outgoing end the incoming one.

Convention: the surface's orientation is reversed and the two curves keep theirs, so this is the upside-down cobordism from `Y` to `X`, by which `Δ`, `ε` and `ι*` of (3.25) come from `μ`, `η` and `ι`; it is not the dual, a cobordism between the two curves with opposite orientations.

See more: atiyah-tqft-1988 p.8, lauda-pfeiffer-open-closed-strings p.18 -/
def reverse (W : OpenClosedBordism X Y) : OpenClosedBordism Y X where
  carrier := W.carrier
  orientation := -W.orientation
  inEnd := W.outEnd
  outEnd := W.inEnd
  exists_collars :=
    ⟨W.outCollar, W.inCollar,
      ⟨W.isLocalDiffeomorph_outCollar, W.injective_outCollar, W.reverses_outCollar,
        W.outCollar_zero⟩,
      ⟨W.isLocalDiffeomorph_inCollar, W.injective_inCollar, by
        rw [Manifold.Orientation.Reverses, Manifold.Orientation.neg_neg]
        exact W.preserves_inCollar, W.inCollar_zero⟩,
      W.disjoint_range.symm⟩
  corner_mem w hw := (W.corner_mem w hw).symm

/-- Reading equivalent cobordisms backwards gives equivalent cobordisms. -/
theorem Equiv.reverse {W W' : OpenClosedBordism X Y} (h : W.Equiv W') :
    W.reverse.Equiv W'.reverse := by
  obtain ⟨ψ, ho, hi, hj⟩ := h
  exact ⟨ψ, Manifold.Orientation.preserves_neg_neg_iff.2 ho, hj, hi⟩

/-- The map `ι` embeds the cobordism `W` in the plane: it is injective and smooth, smoothness of
maps into `W` is detected by composing with it, and it preserves orientation, the plane having
its standard orientation. -/
def IsPlanarEmbedding (W : OpenClosedBordism X Y) (ι : W.carrier → ℂ) : Prop :=
  (Injective ι ∧ ContMDiff quarterPlane 𝓘(ℝ, ℂ) ∞ ι ∧
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
      (J : ModelWithCorners ℝ E H) {M : Type} [TopologicalSpace M] [ChartedSpace H M]
      (f : M → W.carrier) (x : M),
      ContMDiffAt J 𝓘(ℝ, ℂ) ∞ (ι ∘ f) x → ContMDiffAt J quarterPlane ∞ f x) ∧
  W.orientation.Preserves planeOrientation ι

/-- A planar embedding is a smooth domain of the plane that preserves orientation. -/
theorem isPlanarEmbedding_iff {W : OpenClosedBordism X Y} {ι : W.carrier → ℂ} :
    W.IsPlanarEmbedding ι ↔
      IsSmoothDomain quarterPlane ι ∧ W.orientation.Preserves planeOrientation ι :=
  ⟨fun h => ⟨⟨h.1.1, h.1.2.1, fun {_} _ _ {_} _ J {_} _ _ f x => h.1.2.2 J f x⟩, h.2⟩,
    fun h => ⟨⟨h.1.injective, h.1.contMDiff, fun {_} _ _ {_} _ J {_} _ _ f x =>
      h.1.lift J f x⟩, h.2⟩⟩

/-- A planar embedding realises the surface as a smooth domain of the plane. -/
theorem IsPlanarEmbedding.isSmoothDomain {W : OpenClosedBordism X Y} {ι : W.carrier → ℂ}
    (h : W.IsPlanarEmbedding ι) : IsSmoothDomain quarterPlane ι :=
  (isPlanarEmbedding_iff.1 h).1

/-- Two cobordisms embedded in the plane with the same image and the same ends are equivalent. -/
theorem equiv_of_isPlanarEmbedding {W W' : OpenClosedBordism X Y} {ι : W.carrier → ℂ}
    {ι' : W'.carrier → ℂ} (h : W.IsPlanarEmbedding ι) (h' : W'.IsPlanarEmbedding ι')
    (hr : range ι = range ι') (hin : ∀ x, ι (W.inEnd x) = ι' (W'.inEnd x))
    (hout : ∀ y, ι (W.outEnd y) = ι' (W'.outEnd y)) : W.Equiv W' := by
  let e : W.carrier ≃ W'.carrier := (_root_.Equiv.ofInjective ι h.isSmoothDomain.injective).trans
    ((_root_.Equiv.setCongr hr).trans
      (_root_.Equiv.ofInjective ι' h'.isSmoothDomain.injective).symm)
  have he : ∀ w, ι' (e w) = ι w := fun w =>
    _root_.Equiv.apply_ofInjective_symm h'.isSmoothDomain.injective _
  have he' : ∀ w', ι (e.symm w') = ι' w' := fun w' => by
    rw [← he (e.symm w'), e.apply_symm_apply]
  let ψ : W.carrier ≃ₘ^∞⟮quarterPlane, quarterPlane⟯ W'.carrier :=
    { toEquiv := e
      contMDiff_toFun := h'.isSmoothDomain.contMDiff_of_comp (by
        rw [show ι' ∘ e = ι from funext he]
        exact h.isSmoothDomain.contMDiff)
      contMDiff_invFun := h.isSmoothDomain.contMDiff_of_comp (by
        rw [show ι ∘ e.symm = ι' from funext he']
        exact h'.isSmoothDomain.contMDiff) }
  refine ⟨ψ, fun w => ?_, fun x => h'.isSmoothDomain.injective ((he _).trans (hin x)),
    fun y => h'.isSmoothDomain.injective ((he _).trans (hout y))⟩
  refine Manifold.Orientation.PreservesAt.of_comp_left (h'.2 (ψ w)) ?_
    ((h'.isSmoothDomain.contMDiff _).mdifferentiableAt (by simp))
    ((ψ.contMDiff w).mdifferentiableAt (by simp))
  rw [show ι' ∘ ψ = ι from funext he]
  exact h.2 w

/-- The map `ι` identifies `W` with the standard disc: its image is the closed unit disc and the
outgoing circle goes to the unit circle by the inclusion. -/
def IsStandardDisc
    (W : OpenClosedBordism CompactOrientedCurve.empty CompactOrientedCurve.circle)
    (ι : W.carrier → ℂ) : Prop :=
  W.IsPlanarEmbedding ι ∧ range ι = Metric.closedBall 0 1 ∧ ∀ y, ι (W.outEnd y) = circleVal y

/-- A cobordism with the standard disc as model exists. -/
theorem exists_isStandardDisc : ∃ W ι, IsStandardDisc W ι :=
  let ⟨W, ι, h₁, h₂, h₃, h₄⟩ := exists_planarDisc
  ⟨W, ι, isPlanarEmbedding_iff.2 ⟨h₁, h₂⟩, h₃, h₄⟩

/-- The disc as a cobordism from the empty one-manifold to the circle: the closed unit disc of
the plane with the unit circle, counterclockwise, as outgoing end.

See more: lauda-pfeiffer-open-closed-strings p.18
Convention: fixed up to equivalence by `OpenClosedBordism.IsStandardDisc`. -/
def disc : OpenClosedBordism CompactOrientedCurve.empty CompactOrientedCurve.circle :=
  Classical.choose exists_isStandardDisc

/-- The disc as a cobordism from the circle to the empty one-manifold: the disc read backwards.

See more: lauda-pfeiffer-open-closed-strings p.18 -/
def cap : OpenClosedBordism CompactOrientedCurve.circle CompactOrientedCurve.empty :=
  (Classical.choose exists_isStandardDisc).reverse

/-- The map `ι` identifies `W` with the standard pair of pants: its image is the closed unit
disc without the open discs of radius `1 / 4` about `-1 / 2` and `1 / 2`, the two incoming
circles go to the circles about these points, in this order, and the outgoing one to the unit
circle, all counterclockwise. -/
def IsStandardPants
    (W : OpenClosedBordism (CompactOrientedCurve.circle.sum CompactOrientedCurve.circle)
      CompactOrientedCurve.circle) (ι : W.carrier → ℂ) : Prop :=
  W.IsPlanarEmbedding ι ∧
    range ι = {z | ‖z‖ ≤ 1 ∧ 1 / 4 ≤ ‖z + 1 / 2‖ ∧ 1 / 4 ≤ ‖z - 1 / 2‖} ∧
    (∀ x, ι (W.inEnd (Sum.inl x)) = -1 / 2 + circleVal x / 4) ∧
    (∀ x, ι (W.inEnd (Sum.inr x)) = 1 / 2 + circleVal x / 4) ∧
    ∀ y, ι (W.outEnd y) = circleVal y

/-- A cobordism with the standard pair of pants as model exists. -/
theorem exists_isStandardPants : ∃ W ι, IsStandardPants W ι :=
  let ⟨W, ι, h₁, h₂, h₃⟩ := exists_planarPants
  ⟨W, ι, isPlanarEmbedding_iff.2 ⟨h₁, h₂⟩, h₃⟩

/-- The pair of pants, from two circles to one: the closed unit disc without two open discs of
radius `1 / 4` about `∓1 / 2`, with the three standard parametrisations of its boundary circles.

See more: bcgp-non-semisimple-tqft p.26
Convention: fixed up to equivalence by `OpenClosedBordism.IsStandardPants`. -/
def pants : OpenClosedBordism (CompactOrientedCurve.circle.sum CompactOrientedCurve.circle)
    CompactOrientedCurve.circle :=
  Classical.choose exists_isStandardPants

/-- The pair of pants read backwards, from one circle to two.

See more: lauda-pfeiffer-open-closed-strings p.18 -/
def copants : OpenClosedBordism CompactOrientedCurve.circle
    (CompactOrientedCurve.circle.sum CompactOrientedCurve.circle) :=
  (Classical.choose exists_isStandardPants).reverse

/-- The map `ι` identifies `W` with the standard strip merging two intervals: its image is the
hexagon with vertices `1`, `2`, `3 + i`, `2 + 2i`, `1 + 2i` and `i`, the outgoing interval goes
to the bottom side and the incoming ones to the upper left and the upper right side, all from
left to right. -/
def IsStandardMerge
    (W : OpenClosedBordism (CompactOrientedCurve.interval.sum CompactOrientedCurve.interval)
      CompactOrientedCurve.interval) (ι : W.carrier → ℂ) : Prop :=
  W.IsPlanarEmbedding ι ∧
    range ι = {z | 0 ≤ z.im ∧ z.im ≤ 2 ∧ 1 ≤ z.re + z.im ∧ z.re + z.im ≤ 4 ∧
      z.im - z.re ≤ 1 ∧ z.re - z.im ≤ 2} ∧
    (∀ x, ι (W.inEnd (Sum.inl x)) = intervalVal x + (1 + intervalVal x) * Complex.I) ∧
    (∀ x, ι (W.inEnd (Sum.inr x)) = 2 + intervalVal x + (2 - intervalVal x) * Complex.I) ∧
    ∀ y, ι (W.outEnd y) = 1 + intervalVal y

/-- A cobordism with the standard merging strip as model exists. -/
theorem exists_isStandardMerge : ∃ W ι, IsStandardMerge W ι :=
  let ⟨W, ι, h₁, h₂, h₃⟩ := exists_planarStrip
  ⟨W, ι, isPlanarEmbedding_iff.2 ⟨h₁, h₂⟩, h₃⟩

/-- The flat strip which merges two intervals into one.

See more: lauda-pfeiffer-open-closed-strings p.18
Convention: fixed up to equivalence by `OpenClosedBordism.IsStandardMerge`. -/
def merge : OpenClosedBordism (CompactOrientedCurve.interval.sum CompactOrientedCurve.interval)
    CompactOrientedCurve.interval :=
  Classical.choose exists_isStandardMerge

/-- The merging strip read backwards: it splits one interval into two.

See more: lauda-pfeiffer-open-closed-strings p.18 -/
def split : OpenClosedBordism CompactOrientedCurve.interval
    (CompactOrientedCurve.interval.sum CompactOrientedCurve.interval) :=
  merge.reverse

/-- The map `ι` identifies `W` with the standard half disc: its image is the part `im z ≥ -1/2`
of the closed unit disc, and the outgoing interval goes affinely to the chord, from left to
right; the arc is free. -/
def IsStandardHalfDisc
    (W : OpenClosedBordism CompactOrientedCurve.empty CompactOrientedCurve.interval)
    (ι : W.carrier → ℂ) : Prop :=
  W.IsPlanarEmbedding ι ∧ range ι = {z | ‖z‖ ≤ 1 ∧ -1 / 2 ≤ z.im} ∧
    ∀ y, ι (W.outEnd y) = ((√3 / 2 * (2 * intervalVal y - 1) : ℝ) : ℂ) - Complex.I / 2

/-- A cobordism with the standard half disc as model exists. -/
theorem exists_isStandardHalfDisc : ∃ W ι, IsStandardHalfDisc W ι :=
  let ⟨W, ι, h₁, h₂, h₃, h₄⟩ := exists_planarHalfDisc
  ⟨W, ι, isPlanarEmbedding_iff.2 ⟨h₁, h₂⟩, h₃, h₄⟩

/-- The half disc, from the empty one-manifold to the interval.

See more: lauda-pfeiffer-open-closed-strings p.18
Convention: fixed up to equivalence by `OpenClosedBordism.IsStandardHalfDisc`. -/
def halfDisc : OpenClosedBordism CompactOrientedCurve.empty CompactOrientedCurve.interval :=
  Classical.choose exists_isStandardHalfDisc

/-- The half disc read backwards, from the interval to the empty one-manifold.

See more: lauda-pfeiffer-open-closed-strings p.18 -/
def halfDiscCap : OpenClosedBordism CompactOrientedCurve.interval CompactOrientedCurve.empty :=
  (Classical.choose exists_isStandardHalfDisc).reverse

/-- The map `ι` identifies `W` with the standard zipper: its image is the annulus between the
circle of radius `1 / 6` about `0` and the curve made of the arc and the chord of the standard
half disc; the incoming circle goes to the inner circle, counterclockwise, and the outgoing
interval to the chord, from left to right. -/
def IsStandardZipper
    (W : OpenClosedBordism CompactOrientedCurve.circle CompactOrientedCurve.interval)
    (ι : W.carrier → ℂ) : Prop :=
  W.IsPlanarEmbedding ι ∧ range ι = {z | ‖z‖ ≤ 1 ∧ -1 / 2 ≤ z.im ∧ 1 / 6 ≤ ‖z‖} ∧
    (∀ x, ι (W.inEnd x) = circleVal x / 6) ∧
    ∀ y, ι (W.outEnd y) = ((√3 / 2 * (2 * intervalVal y - 1) : ℝ) : ℂ) - Complex.I / 2

/-- A cobordism with the standard zipper as model exists. -/
theorem exists_isStandardZipper : ∃ W ι, IsStandardZipper W ι :=
  let ⟨W, ι, h₁, h₂, h₃⟩ := exists_planarZipper
  ⟨W, ι, isPlanarEmbedding_iff.2 ⟨h₁, h₂⟩, h₃⟩

/-- The zipper, from the circle to the interval: an annulus whose inner circle is incoming and
whose outer circle is made of the outgoing interval and one free arc.

See more: lauda-pfeiffer-open-closed-strings p.18
Convention: fixed up to equivalence by `OpenClosedBordism.IsStandardZipper`. -/
def zipper : OpenClosedBordism CompactOrientedCurve.circle CompactOrientedCurve.interval :=
  Classical.choose exists_isStandardZipper

/-- The zipper read backwards, from the interval to the circle.

See more: lauda-pfeiffer-open-closed-strings p.18 -/
def cozipper : OpenClosedBordism CompactOrientedCurve.interval CompactOrientedCurve.circle :=
  (Classical.choose exists_isStandardZipper).reverse

end OpenClosedBordism
