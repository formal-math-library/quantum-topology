/-
Links of a thickened Heegaard surface that are vertically framed over part of the surface, and
their signs in the first handlebody.
-/
import Canon.Lemmas.Topology.CircleDegree
import Canon.Lemmas.Knot.CurveLoop
import Canon.Export.Skein.ColouredLink
import Canon.WRT.HeegaardSplitting

/-!
# Framed links over the collars of curves of a Heegaard surface

## Main definitions

* `Export.IsVerticallyFramedOver b U`: over the region `U` of the surface the bands `b` of a framed link
  of the thickened surface are vertical.
* `Export.linkCollarSign s hb f`: `(-1)` to the total degree of `f` on the cores of the bands,
  pushed by the collar of the splitting `s` into the first handlebody.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Export

/-- The bands `b` in the thickened surface `F × ℝ` are **vertically framed over** the region `U`
of the surface: each segment of a band that has its middle, or any of its points, over `U` stands
on a single point of the surface, so that there the framing is parallel to the factor `ℝ`.
Outside `U` the bands are arbitrary; for `U` the whole surface this is the vertical framing
everywhere, and the bands can then be turned so that all of them point upwards.

See more: bonahon-wong-quantum-traces p.15
Convention: the vertical framing is asked over a region, the whole surface being the source's case; a framed link is the unordered set swept out by its bands, and a framing vector and its opposite sweep out one band, so the sense along `ℝ` is no datum of the link and is not recorded. -/
def IsVerticallyFramedOver {F : Type*} {n : ℕ} (b : Fin n → ℝ × ℝ → F × ℝ) (U : Set F) : Prop :=
  ∀ i t r, |r| ≤ 1 → ((b i (t, 0)).1 ∈ U ∨ (b i (t, r)).1 ∈ U) → (b i (t, r)).1 = (b i (t, 0)).1

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type*} [TopologicalSpace F] [ChartedSpace G₀ F] [IsManifold J ∞ F]
  {oF : Manifold.Orientation J F} {g : ℕ}

/-- The collar of the first handlebody is continuous. -/
theorem continuous_splittingCollar (s : WRT.HeegaardSplitting oF g) : Continuous s.collar :=
  (s.isLocalDiffeomorph.contMDiff.continuous.comp (continuous_fst.prodMk
    (continuous_const.div (continuous_const.add (Real.continuous_exp.comp continuous_snd))
      fun q => (add_pos one_pos (Real.exp_pos q.2)).ne'))).subtype_mk _

/-- The core of the `i`-th band, pushed by the collar into the first handlebody, as a loop. -/
def collarCoreLoop (s : WRT.HeegaardSplitting oF g) {n : ℕ} {b : Fin n → ℝ × ℝ → F × ℝ}
    (hb : Skein.IsBandFamily (J.prod 𝓘(ℝ, ℝ)) b) (i : Fin n) : C(Circle, s.lower) :=
  Knot.curveLoop (fun t => s.collar (b i (t / (2 * Real.pi), 0)))
    ((continuous_splittingCollar s).comp
      ((hb.1 i).continuous.comp ((continuous_id.div_const _).prodMk continuous_const)))
    fun t => by simp only [add_div, div_self Real.two_pi_pos.ne', hb.2.1]

/-- The sign of a framed link `L` of the thickened Heegaard surface, parametrised by the bands `b`
as in `Export.IsBandParametrisation`, at a
map `f` of the first handlebody to the circle: `(-1)` to the sum of the degrees of `f` on the
cores of the bands, sent by the collar of the boundary into that handlebody.  It is the class of
the link in `H₁(·; ℤ/2)` of the handlebody, read on the class of `f` modulo two.  For vertical
bands over a system of curves it is `Export.collarSign` of the curves.

See more: gilmer-masbaum-skein-surface-times-circle p.3
Convention: the class modulo two is given by its values on the maps to the circle, whose classes modulo two exhaust the first cohomology modulo two of a handlebody; the values lie in `{1, -1}`; the thickened surface enters the handlebody by the collar of the splitting. -/
def linkCollarSign (s : WRT.HeegaardSplitting oF g)
    {L : Skein.FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ)} {n : ℕ} {b : Fin n → ℝ × ℝ → F × ℝ}
    (hb : IsBandParametrisation L b) (f : C(s.lower, Circle)) : ℤˣ :=
  (-1) ^ ∑ i, Circle.degree (f.comp (collarCoreLoop s hb.1 i))

end Export

end
