/-
The gauge-fixed linearised Kapustin–Witten operator of a solution with a Nahm pole.
-/
import Canon.Gauge.NahmPole
import Canon.Gauge.NahmPole.UniformlyDegenerate

/-!
# The linearised operator at a Nahm pole

The gauge-fixed linearisation `L` at fields `(A, Φ)` on the interior, written in a chart and a
trivialisation, and the ellipticity of `y · L` as a uniformly degenerate operator.

## Main definitions

* `KapustinWitten.linearization g F φ i`: the operator `L` in a chart and a trivialisation.
* `KapustinWitten.IsEllipticUniformlyDegenerate o L₀`: an operator between these bundles, given
  in charts and trivialisations, is elliptic uniformly degenerate in all of them.
* `KapustinWitten.scaledLinearization g F`: the operator `L₀ = y · L` on functions.
* `KapustinWitten.IsEdgeElliptic g o F`: `y · L` is elliptic uniformly degenerate in all charts.
-/

open Set
open scoped Manifold ContDiff Bundle

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace KapustinWitten

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}
  {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G}

/-- The operator `L`, the **linearisation of the Kapustin–Witten equations at `(A, Φ)`**, a
connection on the bundle and a one-form with values in the adjoint bundle, augmented by the gauge
condition given by the formal adjoint of `u ↦ (d_A u, [Φ, u])`: in the chart `φ` and the
trivialisation `i`, at the interior point with coordinates `z`, it sends the jets of a pair
`(a, ϕ)` to the derivative of `KapustinWitten.equations` there and `−∇_A^μ a_μ − [Φ^μ, ϕ_μ]`.

See more: mazzeo-witten-nahm-pole-boundary p.6
See more: mazzeo-witten-nahm-pole-boundary p.42
Convention: adjoint for `−tr` and the volume of `g`, so minus the source's gauge condition; covariant divergences are those of `g`; four-forms are given by their multiples of the volume form; only the values of the fields enter, read in the oriented chart; values meant at interior points, fields zero elsewhere. -/
def linearization (g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x))
    (F : Fields P) (φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)) (i : P.ι) (z : Coord) :
    OneJet 𝔸 × OneJet 𝔸 → Target 𝔸 :=
  jetLinearization (gram g φ z) (divCoeff (gram g φ) (domain φ) z) (F.connectionIn φ i z)
    (F.higgsIn φ i z)

/-- The values at a point of pairs of one-forms with values in the Lie algebra. -/
def fieldValues (G : Submonoid 𝔸) : Submodule ℝ ((Fin 4 → 𝔸) × (Fin 4 → 𝔸)) where
  carrier := {p | ∀ ν, p.1 ν ∈ Submodule.span ℝ (Gauge.lieAlgebra G) ∧
    p.2 ν ∈ Submodule.span ℝ (Gauge.lieAlgebra G)}
  add_mem' h h' ν := ⟨add_mem (h ν).1 (h' ν).1, add_mem (h ν).2 (h' ν).2⟩
  zero_mem' _ := ⟨zero_mem _, zero_mem _⟩
  smul_mem' r _ h ν := ⟨Submodule.smul_mem _ r (h ν).1, Submodule.smul_mem _ r (h ν).2⟩

/-- The values at a point of a two-form and two scalars with values in the Lie algebra. -/
def equationValues (G : Submonoid 𝔸) : Submodule ℝ (Target 𝔸) where
  carrier := {v | (∀ μ ν, v.1 ν μ = -v.1 μ ν ∧ v.1 μ ν ∈ Submodule.span ℝ (Gauge.lieAlgebra G)) ∧
    v.2.1 ∈ Submodule.span ℝ (Gauge.lieAlgebra G) ∧ v.2.2 ∈ Submodule.span ℝ (Gauge.lieAlgebra G)}
  add_mem' h h' := ⟨fun μ ν => ⟨by simp [(h.1 μ ν).1, (h'.1 μ ν).1]; abel,
      add_mem (h.1 μ ν).2 (h'.1 μ ν).2⟩, add_mem h.2.1 h'.2.1, add_mem h.2.2 h'.2.2⟩
  zero_mem' := ⟨fun μ ν => ⟨by simp, zero_mem _⟩, zero_mem _, zero_mem _⟩
  smul_mem' r v h := ⟨fun μ ν => ⟨by simp [(h.1 μ ν).1], Submodule.smul_mem _ r (h.1 μ ν).2⟩,
    Submodule.smul_mem _ r h.2.1, Submodule.smul_mem _ r h.2.2⟩

variable (P) in
/-- An operator on the manifold from pairs of one-forms with values in the adjoint bundle to
two-forms and two scalars with values there, given by its expressions `L₀ φ i` in charts `φ` and
trivialisations `i`, is **elliptic uniformly degenerate**: in every oriented chart lying in a
member of the trivialising cover, where `y > 0`, its expression is that of an elliptic uniformly
degenerate differential operator with values in skew two-forms and two scalars in the Lie algebra.
Up to `y = 0` the coefficients of the derivatives are smooth and that of order zero is of class
`C^k`.  Operators with smooth coefficients are the case `k = ∞`.  By default `k = 0`, since at a
solution with a Nahm pole the zero order coefficient need not be differentiable at `y = 0`: asking
for smooth coefficients would exclude the source's own `y L` at some Nahm poles.  The charts are
oriented, as the expressions may use the orientation.

See more: mazzeo-witten-nahm-pole-boundary p.37
See more: mazzeo-witten-nahm-pole-boundary p.38
Convention: smooth coefficients, `k = ∞`, would exclude the source's own `y L` at some Nahm poles, so by default the zero order one need only be continuous at `y = 0`; given by expressions in oriented charts, not asked to fit together; first order, these bundles; chart's `y`; arguments differentiable, `y > 0`. In full: asking for smooth coefficients, `k = ∞`, would exclude the source's own `y L` at some Nahm poles, so by default the zero order one need only be continuous at `y = 0`; an operator is given by its expressions in oriented charts; ellipticity does not ask if they fit together; first order, these bundles; `y` is the chart's; arguments differentiable, `y > 0`. -/
def IsEllipticUniformlyDegenerate (o : Manifold.Orientation (𝓡∂ 4) W)
    (L₀ : OpenPartialHomeomorph W (EuclideanHalfSpace 4) → P.ι →
      (Coord → fieldValues G) → Coord → Target 𝔸) (k : ℕ∞ω := 0) : Prop :=
  ∀ φ, IsOrientedChart o φ → ∀ i : P.ι, φ.source ⊆ P.baseSet i →
    ∃ L : (Coord → fieldValues G) → Coord → equationValues G,
      IsEllipticUniformlyDegenerateOn φ L k ∧
      ∀ u : Coord → fieldValues G, ∀ z ∈ domain φ, 0 < z 3 → DifferentiableAt ℝ u z →
        (L u z : Target 𝔸) = L₀ φ i u z

open scoped Classical in
/-- The operator `L₀ = y · L` of the linearisation at `(A, Φ)`: in the chart `φ` and the
trivialisation `i` it sends a pair `(a, ϕ)`, given by its components as a function of the
coordinates, at a point with `y > 0` to `y` times `KapustinWitten.linearization` of the jets of
`(a, ϕ)` there.  The coefficients extend to `y = 0`, where the terms in `y ∂ᵤ` vanish: at such a
point of the chart the value is the zero order coefficient on the value of `(a, ϕ)`, which is the
limit from `y > 0` of `y` times `KapustinWitten.linearization` of the jets of that constant pair.

See more: mazzeo-witten-nahm-pole-boundary p.38
Convention: `y` is the last coordinate of the chart; derivatives that do not exist count as zero; values at `y > 0` are meant at differentiable arguments, those at `y = 0` at arguments differentiable up to the boundary; these are zero where the limit does not exist and off the chart. -/
def scaledLinearization (g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x))
    (F : Fields P) (φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)) (i : P.ι)
    (u : Coord → fieldValues G) (z : Coord) : Target 𝔸 :=
  let p : (Fin 4 → 𝔸) × (Fin 4 → 𝔸) := u z
  let interior : Filter Coord := nhdsWithin z (domain φ ∩ {w | 0 < w 3})
  let ofConstant : Coord → Target 𝔸 := fun w =>
    w 3 • linearization g F φ i w ((p.1, 0), (p.2, 0))
  if 0 < z 3 then
    z 3 • linearization g F φ i z
      ((p.1, fun μ => (fderiv ℝ u z (Pi.single μ 1) : (Fin 4 → 𝔸) × (Fin 4 → 𝔸)).1),
        (p.2, fun μ => (fderiv ℝ u z (Pi.single μ 1) : (Fin 4 → 𝔸) × (Fin 4 → 𝔸)).2))
  else if z ∈ domain φ ∧ ∃ v, Filter.Tendsto ofConstant interior (nhds v) then
    Filter.limUnder interior ofConstant
  else 0

/-- The operator `y · L` of the linearisation at `(A, Φ)` is an **elliptic uniformly degenerate
operator**: in every oriented chart lying in a member of the trivialising cover it sends pairs of
one-forms with values in the Lie algebra to two-forms and two scalars with values there, and is
there an elliptic uniformly degenerate differential operator.

See more: mazzeo-witten-nahm-pole-boundary p.38
Convention: `y` is the normal coordinate of the chart, which differs from any defining function of the boundary by a positive factor. -/
def IsEdgeElliptic (g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x))
    (o : Manifold.Orientation (𝓡∂ 4) W) (F : Fields P) : Prop :=
  ∀ φ, IsOrientedChart o φ → ∀ i : P.ι, φ.source ⊆ P.baseSet i →
    ∃ L : (Coord → fieldValues G) → Coord → equationValues G,
      IsEllipticUniformlyDegenerateOn φ L ∧
      ∀ u : Coord → fieldValues G, ∀ z ∈ domain φ, 0 < z 3 → DifferentiableAt ℝ u z →
        (L u z : Target 𝔸) = z 3 • linearization g F φ i z
          ((((u z : (Fin 4 → 𝔸) × (Fin 4 → 𝔸))).1,
              fun μ => (fderiv ℝ u z (Pi.single μ 1) : (Fin 4 → 𝔸) × (Fin 4 → 𝔸)).1),
            (((u z : (Fin 4 → 𝔸) × (Fin 4 → 𝔸))).2,
              fun μ => (fderiv ℝ u z (Pi.single μ 1) : (Fin 4 → 𝔸) × (Fin 4 → 𝔸)).2))

end KapustinWitten

end
