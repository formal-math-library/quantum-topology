/-
Glued half-lines of a contraction and curves along positive tangents.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.ContractionPoints
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.GluedPhase
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ParametrisedSign

/-!
# Glued half-lines along a contraction

At a broken exceptional solution small decaying sections at slowly moving parameters correct the
spliced paths to solutions of the equations at those parameters, and their transforms to the
temporal gauge are points of the moduli space of the contraction.  Curves in such a moduli space
are along positive tangents if each has at its point a kernel pair of sign one as velocity, read by
the phases of fields orthogonal to the orbits.

* `FarTopology.InstantonClosed.IsSegmentCorrection`: the sections.
* `FarTopology.InstantonClosed.IsSegmentHalfLine`: the sections with the points they give.
* `FarTopology.InstantonClosed.AreSegmentTangentsPositive`: the curves.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter MeasureTheory InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- The sections `v τ`, `τ₁ ≤ τ`, correct the paths `S τ` to solutions at the parameters `l τ`;
the distance of the parameters to `r₀`, the sections, their derivatives and their differences are
at most `ρ τ`, which tends to zero, with a weight on the time components, and the forms decay at
the rate `δ` uniformly in `τ`. -/
structure IsSegmentCorrection (e : OrientedFrame o) (F : ℝ → OrientedFrame o)
    (G : ℝ → ℝ → Form M → Form M) (r₀ : ℝ) (S : ℝ → ℝ → Form M) (δ τ₁ : ℝ) (ρ l : ℝ → ℝ)
    (v : ℝ → PairPath M) : Prop where
  /-- The rate is positive. -/
  pos : 0 < δ
  /-- The bound tends to zero. -/
  tendsto : Tendsto ρ atTop (𝓝 0)
  /-- The bound is bounded from `τ₁` on. -/
  bounded : ∃ C, ∀ τ, τ₁ ≤ τ → ρ τ ≤ C
  /-- The parameters are near the first one. -/
  parameter : ∀ τ, τ₁ ≤ τ → |l τ - r₀| ≤ ρ τ
  /-- The parameters are continuous. -/
  continuousOn_parameter : ContinuousOn l (Ici τ₁)
  /-- The corrections are decaying sections solving the equations. -/
  equation : ∀ τ, τ₁ ≤ τ → v τ ∈ sections e ∧ ∀ t i y,
    deriv (fun s => S τ s i y) t - pathField e F (G (l τ)) t (S τ t) i y +
      (pathLinearization e F (G (l τ)) (S τ) (v τ) t).2 i y -
      (pathRemainder e F (G (l τ)) t (S τ t) (v τ t)).2 i y = 0
  /-- The bounds. -/
  bound : ∀ τ, τ₁ ≤ τ → ∀ t y, ‖(v τ t).1 y‖ ≤ ρ τ * Real.exp (-δ * |t|) ∧
    ∀ i, ‖e.deriv i (v τ t).1 y‖ ≤ ρ τ * Real.exp (-δ * |t|) ∧ ‖(v τ t).2 i y‖ ≤ ρ τ ∧
      ∀ k, ‖e.deriv k ((v τ t).2 i) y‖ ≤ ρ τ
  /-- The speeds. -/
  speed : ∀ τ, τ₁ ≤ τ → ∀ τ' ∈ Icc τ (τ + 1), ∀ t y,
    ‖(v τ t).1 y - (v τ' t).1 y‖ ≤ ρ τ * |τ - τ'| * Real.exp (-δ * |t|) ∧
    ∀ i, ‖e.deriv i (v τ t).1 y - e.deriv i (v τ' t).1 y‖ ≤
        ρ τ * |τ - τ'| * Real.exp (-δ * |t|) ∧
      ‖(v τ t).2 i y - (v τ' t).2 i y‖ ≤ ρ τ * |τ - τ'| ∧
      ∀ k, ‖e.deriv k ((v τ t).2 i) y - e.deriv k ((v τ' t).2 i) y‖ ≤ ρ τ * |τ - τ'|
  /-- The forms decay in both directions. -/
  decay : ∃ C, ∀ τ, τ₁ ≤ τ → ∀ t i y, ‖(v τ t).2 i y‖ ≤ C * Real.exp (-δ * |t|) ∧
    ∀ k, ‖e.deriv k ((v τ t).2 i) y‖ ≤ C * Real.exp (-δ * |t|)

omit [MeasurableSpace M] [BorelSpace M] in
/-- A correction is one from every later length on. -/
theorem IsSegmentCorrection.mono {e : OrientedFrame o} {F : ℝ → OrientedFrame o}
    {G : ℝ → ℝ → Form M → Form M} {r₀ δ τ₁ τ₂ : ℝ} {S : ℝ → ℝ → Form M} {ρ l : ℝ → ℝ}
    {v : ℝ → PairPath M} (h : IsSegmentCorrection e F G r₀ S δ τ₁ ρ l v) (hτ : τ₁ ≤ τ₂) :
    IsSegmentCorrection e F G r₀ S δ τ₂ ρ l v where
  pos := h.pos
  tendsto := h.tendsto
  bounded := h.bounded.imp fun _ hC τ hτ' => hC τ (hτ.trans hτ')
  parameter τ hτ' := h.parameter τ (hτ.trans hτ')
  continuousOn_parameter := h.continuousOn_parameter.mono (Ici_subset_Ici.2 hτ)
  equation τ hτ' := h.equation τ (hτ.trans hτ')
  bound τ hτ' := h.bound τ (hτ.trans hτ')
  speed τ hτ' := h.speed τ (hτ.trans hτ')
  decay := h.decay.imp fun _ hC τ hτ' => hC τ (hτ.trans hτ')

variable {e e' : OrientedFrame o} {P : PerturbationFamily e} {π : P.Element}
  {P' : PerturbationFamily e'} {π' : P'.Element} {H : Homotopy P π P' π'}
  {K : Homotopy P' π' P π} {T : ℝ} {c : ℝ → ℝ → ℕ → ℝ} {F : ℝ → OrientedFrame o}
  {d : OrientationData P π} {a z : IrreducibleCriticalClass P π}

/-- The points `E τ` are the transforms to the temporal gauge, by `u τ`, of the paths `S τ`
corrected by `v τ`, at the parameters `l τ`, and they are uniformly near `S τ`. -/
structure IsSegmentHalfLine (r₀ : ℝ) (S : ℝ → ℝ → Form M) (δ τ₁ : ℝ) (ρ l : ℝ → ℝ)
    (v : ℝ → PairPath M) (E : ℝ → parametrisedModuli H K T c (fun _ => F) d a z)
    (u : ℝ → ℝ → M → ℍ[ℝ]) : Prop
    extends IsSegmentCorrection e F (contractionGradient H K T c) r₀ S δ τ₁ ρ l v where
  /-- The gauges solve the equation of the time components from one in the past. -/
  gauge : ∀ τ, τ₁ ≤ τ → IsSmoothFamily (fun t => (v τ t).1) ∧ (∀ t y, ((v τ t).1 y).re = 0) ∧
    IsSmoothFamily (u τ) ∧ (∀ t, u τ t ∈ gaugeGroup M) ∧
    (∀ t y, HasDerivAt (fun r => u τ r y) (-(v τ t).1 y * u τ t y) t) ∧
    (∀ y, Tendsto (fun t => u τ t y) atBot (𝓝 1)) ∧
    ∀ i y, Tendsto (fun t => e.deriv i (u τ t) y) atBot (𝓝 0)
  /-- The parameters of the points. -/
  fst : ∀ τ, τ₁ ≤ τ → (E τ).1.1 = l τ
  /-- The paths of the points are the transforms. -/
  snd : ∀ τ, τ₁ ≤ τ → ∀ t y i,
    (E τ).1.2 (t, y) i = gaugeTransform (F t) (u τ t) (S τ t + (v τ t).2) i y
  /-- The points depend continuously on the length. -/
  continuousOn : ContinuousOn E (Ici τ₁)
  /-- The points are uniformly near the paths. -/
  near : ∀ ε > 0, ∀ᶠ τ in atTop, ∀ t i y, ‖(E τ).1.2 (t, y) i - S τ t i y‖ ≤ ε

/-- The parameters along a half-line tend to that of the spliced paths. -/
theorem IsSegmentHalfLine.tendsto_fst {r₀ δ τ₁ : ℝ} {S : ℝ → ℝ → Form M} {ρ l : ℝ → ℝ}
    {v : ℝ → PairPath M} {E : ℝ → parametrisedModuli H K T c (fun _ => F) d a z}
    {u : ℝ → ℝ → M → ℍ[ℝ]} (h : IsSegmentHalfLine r₀ S δ τ₁ ρ l v E u) :
    Tendsto (fun τ => (E τ).1.1) atTop (𝓝 r₀) :=
  tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _)
    ((eventually_ge_atTop τ₁).mono fun τ hτ => by
      rw [h.fst τ hτ]
      exact h.parameter τ hτ) h.tendsto)

/-- The curves `G` are along positive tangents: each has at its point a kernel pair of a parameter
and a path which, for the framings of the ends, has sign one, and the phases of fields orthogonal
to the orbits change along it by their pairing with this pair. -/
def AreSegmentTangentsPositive (G : parametrisedModuli H K T c (fun _ => F) d a z → ℝ →
    parametrisedModuli H K T c (fun _ => F) d a z) : Prop :=
  ∀ x, ∃ (τ : ℝ) (k : PairPath M), k ∈ sections e ∧
    parametrisedLinearization e (fun _ => F) (contractionGradient H K T c) x.1.1
      (pathForm x.1.2) τ k = 0 ∧
    (∀ g ∈ gaugeGroup M, IsPathSolution e F (contractionGradient H K T c x.1.1) (d.rep a)
      (gaugeTransform e g (d.rep z)) (pathForm x.1.2) →
      IsParameterSign e
        (fun t => pathOperatorAt e F (contractionGradient H K T c x.1.1) t (pathForm x.1.2 t))
        (parameterColumn e (fun _ => F) (contractionGradient H K T c) x.1.1 (pathForm x.1.2))
        (d.framing a) ((d.framing z).transport (gaugeConj g) (gaugeConj g⁻¹)) τ k 1) ∧
    ∀ (f : OrientedFrame o) (χ : ℝ → ℝ) (R κ : ℝ) (V : ℝ → ℝ → Form M) (τ' : ℝ), Continuous χ →
      (∀ s, R < |s| → χ s = 0) → (∀ i, Continuous fun q : ℝ × M => V τ' q.1 i q.2) →
      (∀ s, |s| ≤ R → IsConnection (V τ' (κ * τ' + s)) ∧
        ∀ ψ : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ → l2Inner f (fun i y =>
          covDeriv (F (κ * τ' + s)) (pathForm x.1.2 (κ * τ' + s)) ψ i y)
            (V τ' (κ * τ' + s)) = 0) →
      HasDerivAt (fun r => neckPhase f χ κ V τ' (G x r).1.2)
        (-κ * ∫ s, χ s * l2Inner f (k (κ * τ' + s)).2 (V τ' (κ * τ' + s))) 0

end FarTopology.InstantonClosed

end
