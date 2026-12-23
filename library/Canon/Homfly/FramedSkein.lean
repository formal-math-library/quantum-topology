/-
The framed HOMFLYPT skein module of an oriented 3-manifold.
-/
import Canon.Skein.FramedSkeinModule

/-!
# The framed HOMFLYPT skein module of an oriented 3-manifold

Let `M` be an oriented 3-manifold, `R` a commutative ring and `a z δ` three elements of `R`.  The
framed HOMFLYPT skein of `M` is the free `R`-module on the isotopy classes of framed oriented
links in `M`, the empty link included, modulo three local relations: `L₊ - L₋ = z L₀` at a
crossing, `L' = a L` when `L'` has one more positive twist in the framing of a component, and
`L ⊔ O = δ L` for a flat trivial circle `O` in a ball missing `L`.

The usual parameters are `a = v⁻¹`, `z = s - s⁻¹` and `δ = (v⁻¹ - v) / (s - s⁻¹)` in the ring of
rational functions of `v` and `s`, so that `δ = (a - a⁻¹) / z` is the value of the unknot; no
relation between `a`, `z` and `δ` is imposed here.

Framed oriented links are families of bands up to isotopy, as in `Skein.OrientedFramedLink`.

## Main definitions

* `Homfly.RunsAlong U b b'`: outside `U` the centre lines of `b` are centre lines of `b'`, run
  in the same direction.
* `Homfly.IsFramedSkeinTriple o bp bm bz`: the links form a triple `(L₊, L₋, L₀)`.
* `Homfly.circleBand φ`: the flat trivial circle in the ball `φ`.
* `Homfly.FramedSkein o a z δ`: the skein, with the class `Homfly.FramedSkein.mk o a z δ b hb`
  of a framed oriented link.
-/


noncomputable section

namespace Homfly

open scoped Manifold ContDiff
open Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Outside the set `U`, every point of a centre line of the family of bands `b` has around it a
piece of that line which is a piece of a centre line of `b'`, the parameter of the second being
an increasing function of the parameter of the first. -/
def RunsAlong {n m : ℕ} (U : Set M) (b : Fin n → ℝ × ℝ → M) (b' : Fin m → ℝ × ℝ → M) : Prop :=
  ∀ i s, b i (s, 0) ∉ U → ∃ (j : Fin m) (ε : ℝ) (ρ : ℝ → ℝ), 0 < ε ∧
    StrictMonoOn ρ (Set.Ioo (s - ε) (s + ε)) ∧
    ∀ u ∈ Set.Ioo (s - ε) (s + ε), b' j (ρ u, 0) = b i (u, 0)

variable [IsManifold I ∞ M]

/-- The framed oriented links `bp`, `bm`, `bz` form a skein triple `(L₊, L₋, L₀)` of the oriented
manifold `M`: there is an oriented coordinate ball `φ` such that

* inside the ball `bp` is the standard crossing, its two bands run lengthwise in the directions
  of the two axes with the first one on top, so that the crossing is positive;
* `bm` is `bp` outside the ball, and inside it the same two pieces have exchanged their heights;
* `bz` shows inside the ball the smoothing which joins each incoming end to the neighbouring
  outgoing end of the other strand, and outside the ball it covers the same points as `bp` and
  its centre lines are those of `bp`, run in the same directions.

See more: morton-samuelson-homflypt-skein-algebra p.8
Convention: the ball is a coordinate cube and the framing is the band, flat in the pictures except for the two small hills which separate the strands.
-/
def IsFramedSkeinTriple (o : Manifold.Orientation I M) {n m : ℕ} (bp bm : Fin n → ℝ × ℝ → M)
    (bz : Fin m → ℝ × ℝ → M) : Prop :=
  ∃ φ : EuclideanSpace ℝ (Fin 3) → M, IsOrientedBall o φ ∧
    IsBandFamily I bp ∧ IsBandFamily I bm ∧ IsBandFamily I bz ∧
    (∃ (i : Fin n) (t₀ c e : ℝ), 0 < c ∧ |e| = 1 ∧
      ∀ t ∈ Set.Icc (-3 : ℝ) 3, ∀ s ∈ Set.Icc (-1 : ℝ) 1,
        bp i (t₀ + c * t, e * s) = φ (overStrip (t, s)) ∧
          bm i (t₀ + c * t, e * s) = φ (oppositeUnderStrip (t, s))) ∧
    (∃ (j : Fin n) (t₀ c e : ℝ), 0 < c ∧ |e| = 1 ∧
      ∀ t ∈ Set.Icc (-3 : ℝ) 3, ∀ s ∈ Set.Icc (-1 : ℝ) 1,
        bp j (t₀ + c * t, e * s) = φ (underStrip (t, s)) ∧
          bm j (t₀ + c * t, e * s) = φ (oppositeOverStrip (t, s))) ∧
    bandSet bp ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall) ∧
    (∀ i s t, |t| ≤ 1 → bp i (s, t) ∉ φ '' standardBall → bm i (s, t) = bp i (s, t)) ∧
    bandSet bz ∩ φ '' standardBall = φ '' (zeroSmoothing ∩ standardBall) ∧
    bandSet bz \ φ '' standardBall = bandSet bp \ φ '' standardBall ∧
    RunsAlong (φ '' standardBall) bp bz ∧ RunsAlong (φ '' standardBall) bz bp

/-- The **small unknot** `O` in the coordinate ball `φ`, framed by the disc it bounds: the band
which is the image under `φ` of the flat ring `1 ≤ r ≤ 2` of the plane `z = 0`, run once
counterclockwise by the parameter of period `1`.

See more: standard textbooks
See more: ekholm-shende-skeins-branes p.6
Convention: the disc is the flat disc of a coordinate cube, so the circle has a fixed size and direction in that cube; the ball is given by its parametrisation `φ`, assumed to be a ball only where it is used. -/
def circleBand (φ : EuclideanSpace ℝ (Fin 3) → M) : Fin 1 → ℝ × ℝ → M :=
  fun _ p => φ (flatRing (2 * Real.pi * p.1, p.2))

variable {R : Type*} [CommRing R]

/-- The generators of the relations of the framed HOMFLYPT skein, in the free module on the
isotopy classes of framed oriented links: `L₊ - L₋ - z L₀` for the skein triples, `L' - a L` for
a positive twist in the framing of one component, and `L ⊔ O - δ L` for a flat trivial circle
`O` in a ball which misses `L`. -/
def framedRelators (o : Manifold.Orientation I M) (a z δ : R) :
    Set (OrientedLinkClass I M →₀ R) :=
  {x | ∃ (n m : ℕ) (bp bm : Fin n → ℝ × ℝ → M) (bz : Fin m → ℝ × ℝ → M)
      (hp : IsBandFamily I bp) (hm : IsBandFamily I bm) (hz : IsBandFamily I bz),
      IsFramedSkeinTriple o bp bm bz ∧
      x = Finsupp.single (OrientedLinkClass.mk bp hp) 1 -
        Finsupp.single (OrientedLinkClass.mk bm hm) 1 -
        z • Finsupp.single (OrientedLinkClass.mk bz hz) 1} ∪
    {x | ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → M) (k : Fin n) (c : ℝ × ℝ → M) (hb : IsBandFamily I b)
      (hc : IsBandFamily I (Function.update b k c)), IsFramingTwistAt o b k c ∧
      x = Finsupp.single (OrientedLinkClass.mk (Function.update b k c) hc) 1 -
        a • Finsupp.single (OrientedLinkClass.mk b hb) 1} ∪
    {x | ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → M) (φ : EuclideanSpace ℝ (Fin 3) → M)
      (hb : IsBandFamily I b) (hb' : IsBandFamily I (Fin.append b (circleBand φ))),
      IsOrientedBall o φ ∧ Disjoint (φ '' standardBall) (bandSet b) ∧
      x = Finsupp.single (OrientedLinkClass.mk (Fin.append b (circleBand φ)) hb') 1 -
        δ • Finsupp.single (OrientedLinkClass.mk b hb) 1}

/-- The framed HOMFLYPT skein of the oriented manifold `M` with parameters `a`, `z`, `δ` in the
commutative ring `R`: the free `R`-module on the isotopy classes of framed oriented links in `M`,
the empty link among them, modulo the submodule generated by `L₊ - L₋ - z L₀` for skein triples,
`L' - a L` for one more positive twist of the framing of a component, and `L ⊔ O - δ L` for a
split flat trivial circle `O`.  With `δ = (a - a⁻¹) / z` these are the three relations of Ekholm
and Shende; with `a = v⁻¹` and `z = s - s⁻¹` they are the switch and framing relations of Morton
and Samuelson, completed by the value of the circle beside the empty link.

See more: morton-samuelson-homflypt-skein-algebra p.8
See more: ekholm-shende-skeins-branes p.6
See more: ekholm-shende-skeins-branes p.12
Convention: δ stands for (a - a⁻¹)/z, the unknot of Ekholm-Shende's third relation; any three scalars are allowed. In connected M Morton-Samuelson's two relations give it beside a non-empty link, so only its empty-link case is added. Links lie in the interior; outside dimension 3 there are no relations.
-/
def FramedSkein (o : Manifold.Orientation I M) (a z δ : R) : Type _ :=
  (OrientedLinkClass I M →₀ R) ⧸ Submodule.span R (framedRelators o a z δ)
deriving AddCommGroup, Module R

/-- The class in the framed HOMFLYPT skein of the framed oriented link given by a family of
bands. -/
def FramedSkein.mk (o : Manifold.Orientation I M) (a z δ : R) {n : ℕ} (b : Fin n → ℝ × ℝ → M)
    (hb : IsBandFamily I b) : FramedSkein o a z δ :=
  Submodule.Quotient.mk (Finsupp.single (OrientedLinkClass.mk b hb) 1)

namespace FramedSkein

variable (o : Manifold.Orientation I M) (a z δ : R)

/-- Links of equal isotopy class have equal classes in the skein. -/
theorem mk_congr {n n' : ℕ} {b : Fin n → ℝ × ℝ → M} {b' : Fin n' → ℝ × ℝ → M}
    {hb : IsBandFamily I b} {hb' : IsBandFamily I b'}
    (h : OrientedLinkClass.mk b hb = OrientedLinkClass.mk b' hb') :
    mk o a z δ b hb = mk o a z δ b' hb' := by
  rw [mk, mk, h]

variable {o a z δ}

/-- The crossing relation `L₊ - L₋ = z L₀`. -/
theorem mk_triple {n m : ℕ} {bp bm : Fin n → ℝ × ℝ → M} {bz : Fin m → ℝ × ℝ → M}
    (hp : IsBandFamily I bp) (hm : IsBandFamily I bm) (hz : IsBandFamily I bz)
    (h : IsFramedSkeinTriple o bp bm bz) :
    mk o a z δ bp hp - mk o a z δ bm hm = z • mk o a z δ bz hz :=
  sub_eq_zero.1 <| (Submodule.Quotient.mk_eq_zero _).2 <| Submodule.subset_span <|
    Or.inl <| Or.inl ⟨n, m, bp, bm, bz, hp, hm, hz, h, rfl⟩

/-- The framing relation `L' = a L`. -/
theorem mk_twist {n : ℕ} {b : Fin n → ℝ × ℝ → M} {k : Fin n} {c : ℝ × ℝ → M}
    (hb : IsBandFamily I b) (hc : IsBandFamily I (Function.update b k c))
    (h : IsFramingTwistAt o b k c) :
    mk o a z δ (Function.update b k c) hc = a • mk o a z δ b hb :=
  sub_eq_zero.1 <| (Submodule.Quotient.mk_eq_zero _).2 <| Submodule.subset_span <|
    Or.inl <| Or.inr ⟨n, b, k, c, hb, hc, h, rfl⟩

/-- The relation `L ⊔ O = δ L` of a trivial circle. -/
theorem mk_circle {n : ℕ} {b : Fin n → ℝ × ℝ → M} {φ : EuclideanSpace ℝ (Fin 3) → M}
    (hb : IsBandFamily I b) (hb' : IsBandFamily I (Fin.append b (circleBand φ)))
    (hφ : IsOrientedBall o φ) (hd : Disjoint (φ '' standardBall) (bandSet b)) :
    mk o a z δ (Fin.append b (circleBand φ)) hb' = δ • mk o a z δ b hb :=
  sub_eq_zero.1 <| (Submodule.Quotient.mk_eq_zero _).2 <| Submodule.subset_span <|
    Or.inr ⟨n, b, φ, hb, hb', hφ, hd, rfl⟩

variable {P : Type*} [AddCommGroup P] [Module R P]

/-- Two linear maps on the skein which agree on the classes of links are equal. -/
theorem hom_ext {f g : FramedSkein o a z δ →ₗ[R] P}
    (h : ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → M) (hb : IsBandFamily I b),
      f (mk o a z δ b hb) = g (mk o a z δ b hb)) : f = g :=
  Submodule.linearMap_qext _ <| Finsupp.lhom_ext' fun c => LinearMap.ext_ring <| by
    induction c using Quotient.inductionOn with
    | _ L => exact h L.1 L.2.1 L.2.2

/-- The linear map on the skein given by a function of isotopy classes which satisfies the three
relations. -/
def lift (f : OrientedLinkClass I M → P)
    (htriple : ∀ (n m : ℕ) (bp bm : Fin n → ℝ × ℝ → M) (bz : Fin m → ℝ × ℝ → M)
      (hp : IsBandFamily I bp) (hm : IsBandFamily I bm) (hz : IsBandFamily I bz),
      IsFramedSkeinTriple o bp bm bz →
      f (OrientedLinkClass.mk bp hp) - f (OrientedLinkClass.mk bm hm) =
        z • f (OrientedLinkClass.mk bz hz))
    (htwist : ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → M) (k : Fin n) (c : ℝ × ℝ → M)
      (hb : IsBandFamily I b) (hc : IsBandFamily I (Function.update b k c)),
      IsFramingTwistAt o b k c →
      f (OrientedLinkClass.mk (Function.update b k c) hc) = a • f (OrientedLinkClass.mk b hb))
    (hcircle : ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → M) (φ : EuclideanSpace ℝ (Fin 3) → M)
      (hb : IsBandFamily I b) (hb' : IsBandFamily I (Fin.append b (circleBand φ))),
      IsOrientedBall o φ → Disjoint (φ '' standardBall) (bandSet b) →
      f (OrientedLinkClass.mk (Fin.append b (circleBand φ)) hb') =
        δ • f (OrientedLinkClass.mk b hb)) :
    FramedSkein o a z δ →ₗ[R] P :=
  Submodule.liftQ _ (Finsupp.linearCombination R f) <| Submodule.span_le.2 <| by
    rintro x ((⟨n, m, bp, bm, bz, hp, hm, hz, h, rfl⟩ | ⟨n, b, k, c, hb, hc, h, rfl⟩) |
      ⟨n, b, φ, hb, hb', hφ, hd, rfl⟩)
    · simp [htriple n m bp bm bz hp hm hz h]
    · simp [htwist n b k c hb hc h]
    · simp [hcircle n b φ hb hb' hφ hd]

/-- The value of `Homfly.FramedSkein.lift` on the class of a link. -/
theorem lift_mk (f : OrientedLinkClass I M → P) (h₁) (h₂) (h₃) {n : ℕ} (b : Fin n → ℝ × ℝ → M)
    (hb : IsBandFamily I b) :
    lift (o := o) (a := a) (z := z) (δ := δ) f h₁ h₂ h₃ (mk o a z δ b hb) =
      f (OrientedLinkClass.mk b hb) :=
  (Submodule.liftQ_apply _ _ _).trans (by simp)

end FramedSkein

end Homfly
