/-
Slab charts of a Morse function on a two-dimensional bordism: the pieces.
-/
import Canon.Lemmas.Bordism.SlabChart
import Canon.Lemmas.Knot.Concordance.Height
import Canon.Lemmas.Bordism.MorsePeel
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Orientation.Descent
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Slab charts: the pieces

Vocabulary of the proof that a thick slab of a Morse function on a two-dimensional bordism has a
slab chart (`BordismB.IsMorseOn.exists_isSlabChart`).

## Main definitions

* `BordismB.IsPlaneDiffeoAt o d z`: the map `d : ℂ → W` is an oriented local diffeomorphism at
  `z`.
* `BordismB.IsSlabChartOn W f a b Q g ψ`: a slab chart of the part `Q` of `W`.
* `BordismB.IsBandChart W f a b c₀ c₁ Q g ψ`: a chart of the part `Q` on the strip whose height is
  the constant `c₀` for `u ≤ 0` and the constant `c₁` for `1 ≤ u`.
* `BordismB.IsIslandChart W f a b c Q G d`: a chart of the part `Q` on the complex plane whose
  height is the constant `c` outside the open unit disc.
* `BordismB.IsRawCylinder`, `BordismB.IsRawDisc`, `BordismB.IsRawPants`: maps of a closed band, of
  the closed unit disc, of the standard pair of pants `BordismB.pantsDomain` into `W` which are
  oriented local diffeomorphisms inside.

## Main results

* `BordismB.exists_plateau`: the plateau function.
* `BordismB.IsPlaneDiffeoAt.comp`, `BordismB.IsPlaneDiffeoAt.comp_of_det_neg`,
  `BordismB.IsStripDiffeoAt.comp`: changes of parameters.
-/

open Set Filter Topology
open scoped ContDiff Manifold

noncomputable section

namespace BordismB

variable {M N : ClosedOrientedManifold 1}

/-! ## Definitions -/

/-- The map `d` of the complex plane into the two-dimensional bordism `W` is, at the point `z`,
a local diffeomorphism which carries the standard orientation of the plane to the orientation
`o`. -/
def IsPlaneDiffeoAt {W : BordismB M N} (o : Manifold.Orientation (𝓡∂ 2) W.carrier)
    (d : ℂ → W.carrier) (z : ℂ) : Prop :=
  IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ d z ∧ PlanarDomain.planeOrientation.PreservesAt o d z

/-- `(g, ψ)` is a **slab chart of the part `Q`** of the two-dimensional bordism `W` between the
levels `a` and `b` of the function `f`: as a slab chart, except that `ψ` maps the part
`a < g < b` of the plane onto the points of `Q` between the levels. -/
structure IsSlabChartOn (W : BordismB M N) (f : W.carrier → ℝ) (a b : ℝ) (Q : Set W.carrier)
    (g : ℝ × ℝ → ℝ) (ψ : ℝ × ℝ → W.carrier) : Prop where
  /-- The function on the strip is a height function. -/
  isAnnulusHeight : Knot.IsAnnulusHeight g
  /-- The chart is invariant under the deck translations. -/
  apply_add_deck : ∀ (p : ℝ × ℝ) (k : ℤ), ψ (p + Knot.deck k) = ψ p
  /-- The chart carries the height of the strip to the function. -/
  apply_eq : ∀ p, g p ∈ Ioo a b → f (ψ p) = g p
  /-- Between the levels the chart identifies only deck translates. -/
  exists_eq_add_deck : ∀ p p', g p ∈ Ioo a b → g p' ∈ Ioo a b → ψ p = ψ p' →
    ∃ k : ℤ, p = p' + Knot.deck k
  /-- The chart maps the part between the levels onto the points of `Q` between the levels. -/
  image_eq : ψ '' {p | g p ∈ Ioo a b} = Q ∩ f ⁻¹' Ioo a b
  /-- Between the levels the chart is an oriented local diffeomorphism. -/
  isStripDiffeoAt : ∀ p, g p ∈ Ioo a b → IsStripDiffeoAt W.orientation ψ p

/-- `(g, ψ)` is a **band chart of the part `Q`** of `W` between the levels `a` and `b` of `f`:
as a slab chart of `Q`, except that the height `g` is any smooth periodic function with values
strictly between `0` and `1` which is the constant `c₀` on the half plane `u ≤ 0` and the
constant `c₁` on the half plane `1 ≤ u`. -/
structure IsBandChart (W : BordismB M N) (f : W.carrier → ℝ) (a b c₀ c₁ : ℝ) (Q : Set W.carrier)
    (g : ℝ × ℝ → ℝ) (ψ : ℝ × ℝ → W.carrier) : Prop where
  /-- The height is smooth. -/
  contDiff : ContDiff ℝ ∞ g
  /-- The height is invariant under the deck translations. -/
  add_deck : ∀ (p : ℝ × ℝ) (k : ℤ), g (p + Knot.deck k) = g p
  /-- The height is `c₀` on the lower half plane. -/
  eq_of_le : ∀ p : ℝ × ℝ, p.2 ≤ 0 → g p = c₀
  /-- The height is `c₁` on the upper half plane `1 ≤ u`. -/
  eq_of_ge : ∀ p : ℝ × ℝ, 1 ≤ p.2 → g p = c₁
  /-- The values of the height lie strictly between `0` and `1`. -/
  mem_Ioo : ∀ p, g p ∈ Ioo (0 : ℝ) 1
  /-- The chart is invariant under the deck translations. -/
  apply_add_deck : ∀ (p : ℝ × ℝ) (k : ℤ), ψ (p + Knot.deck k) = ψ p
  /-- The chart carries the height to the function. -/
  apply_eq : ∀ p, g p ∈ Ioo a b → f (ψ p) = g p
  /-- Between the levels the chart identifies only deck translates. -/
  exists_eq_add_deck : ∀ p p', g p ∈ Ioo a b → g p' ∈ Ioo a b → ψ p = ψ p' →
    ∃ k : ℤ, p = p' + Knot.deck k
  /-- The chart maps the part between the levels onto the points of `Q` between the levels. -/
  image_eq : ψ '' {p | g p ∈ Ioo a b} = Q ∩ f ⁻¹' Ioo a b
  /-- Between the levels the chart is an oriented local diffeomorphism. -/
  isStripDiffeoAt : ∀ p, g p ∈ Ioo a b → IsStripDiffeoAt W.orientation ψ p

/-- `(G, d)` is an **island chart of the part `Q`** of `W` between the levels `a` and `b` of
`f`: `G` is a smooth function on the complex plane with values strictly between `0` and `1`,
equal to the constant `c` outside the open unit disc, and `d` maps the part `a < G < b` of the
plane bijectively onto the points of `Q` between the levels, with `f ∘ d = G`, as an oriented
local diffeomorphism. -/
structure IsIslandChart (W : BordismB M N) (f : W.carrier → ℝ) (a b c : ℝ) (Q : Set W.carrier)
    (G : ℂ → ℝ) (d : ℂ → W.carrier) : Prop where
  /-- The height is smooth. -/
  contDiff : ContDiff ℝ ∞ G
  /-- The height is `c` outside the open unit disc. -/
  eq_of_le : ∀ z : ℂ, 1 ≤ ‖z‖ → G z = c
  /-- The values of the height lie strictly between `0` and `1`. -/
  mem_Ioo : ∀ z, G z ∈ Ioo (0 : ℝ) 1
  /-- The chart carries the height to the function. -/
  apply_eq : ∀ z, G z ∈ Ioo a b → f (d z) = G z
  /-- Between the levels the chart is injective. -/
  injOn : InjOn d {z | G z ∈ Ioo a b}
  /-- The chart maps the part between the levels onto the points of `Q` between the levels. -/
  image_eq : d '' {z | G z ∈ Ioo a b} = Q ∩ f ⁻¹' Ioo a b
  /-- Between the levels the chart is an oriented local diffeomorphism. -/
  isPlaneDiffeoAt : ∀ z, G z ∈ Ioo a b → IsPlaneDiffeoAt W.orientation d z

/-- `C` is a **raw cylinder** of the function `f` on `W` between the levels `lo` and `hi`: a
map of the closed band `0 ≤ u ≤ 1` of the plane into `W`, continuous there, invariant under the
deck translations and injective up to them, an oriented local diffeomorphism on the open band,
which sends the edge `u = 0` below the level `lo` and the edge `u = 1` above the level `hi`. -/
structure IsRawCylinder (W : BordismB M N) (f : W.carrier → ℝ) (lo hi : ℝ)
    (C : ℝ × ℝ → W.carrier) : Prop where
  /-- The map is invariant under the deck translations. -/
  apply_add_deck : ∀ (p : ℝ × ℝ) (k : ℤ), C (p + Knot.deck k) = C p
  /-- The map is continuous on the closed band. -/
  continuousOn : ContinuousOn C {p | p.2 ∈ Icc (0 : ℝ) 1}
  /-- On the open band the map is an oriented local diffeomorphism. -/
  isStripDiffeoAt : ∀ p : ℝ × ℝ, p.2 ∈ Ioo (0 : ℝ) 1 → IsStripDiffeoAt W.orientation C p
  /-- On the closed band the map identifies only deck translates. -/
  exists_eq_add_deck : ∀ p p' : ℝ × ℝ, p.2 ∈ Icc (0 : ℝ) 1 → p'.2 ∈ Icc (0 : ℝ) 1 → C p = C p' →
    ∃ k : ℤ, p = p' + Knot.deck k
  /-- The lower edge lies below the level `lo`. -/
  apply_zero : ∀ t : ℝ, f (C (t, 0)) ≤ lo
  /-- The upper edge lies above the level `hi`. -/
  apply_one : ∀ t : ℝ, hi ≤ f (C (t, 1))

/-- `d` is a **raw disc** in `W`: a map of the closed unit disc of the complex plane into `W`,
continuous and injective there, which is an oriented local diffeomorphism on the open disc. -/
structure IsRawDisc (W : BordismB M N) (d : ℂ → W.carrier) : Prop where
  /-- The map is continuous on the closed disc. -/
  continuousOn : ContinuousOn d (Metric.closedBall 0 1)
  /-- The map is injective on the closed disc. -/
  injOn : InjOn d (Metric.closedBall 0 1)
  /-- On the open disc the map is an oriented local diffeomorphism. -/
  isPlaneDiffeoAt : ∀ z ∈ Metric.ball (0 : ℂ) 1, IsPlaneDiffeoAt W.orientation d z

/-- The standard pair of pants in the complex plane: the closed unit disc with the open discs of
radius `1 / 12` about `-1 / 4` and `1 / 4` removed (the image of `BordismB.IsStandardPants`). -/
def pantsDomain : Set ℂ :=
  {z | ‖z‖ ≤ 1 ∧ 1 / 12 ≤ ‖z + 1 / 4‖ ∧ 1 / 12 ≤ ‖z - 1 / 4‖}

/-- `d` is a **raw pair of pants** in `W`: a map of the standard pair of pants of the complex
plane into `W`, continuous and injective there, which is an oriented local diffeomorphism at
its interior points. -/
structure IsRawPants (W : BordismB M N) (d : ℂ → W.carrier) : Prop where
  /-- The map is continuous on the pair of pants. -/
  continuousOn : ContinuousOn d pantsDomain
  /-- The map is injective on the pair of pants. -/
  injOn : InjOn d pantsDomain
  /-- At the interior points the map is an oriented local diffeomorphism. -/
  isPlaneDiffeoAt : ∀ z : ℂ, ‖z‖ < 1 → 1 / 12 < ‖z + 1 / 4‖ → 1 / 12 < ‖z - 1 / 4‖ →
    IsPlaneDiffeoAt W.orientation d z

/-! ## The plateau function -/

/-- **The plateau function.**  For `a' < c₀ < a < b < c₁ < b'` there is a smooth function
`μ` with values between `c₀` and `c₁` which is the identity on `[a, b]`, the constant `c₀` near
and below `a'`, the constant `c₁` near and above `b'`, and which takes a value in `(a, b)` only
at the points of `(a, b)`. -/
theorem exists_plateau {a' a b b' c₀ c₁ : ℝ} (h₀ : a' < c₀) (h₀' : c₀ < a) (hab : a < b)
    (h₁ : b < c₁) (h₁' : c₁ < b') :
    ∃ (μ : ℝ → ℝ) (δ : ℝ), 0 < δ ∧ ContDiff ℝ ∞ μ ∧ (∀ s, s ≤ a' + δ → μ s = c₀) ∧
      (∀ s, b' - δ ≤ s → μ s = c₁) ∧ (∀ s ∈ Icc a b, μ s = s) ∧ (∀ s, μ s ∈ Icc c₀ c₁) ∧
      ∀ s, μ s ∈ Ioo a b → s ∈ Ioo a b := by
  have hd₀ : 0 < a - c₀ := by linarith
  have hd₁ : 0 < c₁ - b := by linarith
  obtain ⟨σ₀, hσ₀⟩ : ∃ σ₀ : ℝ → ℝ, σ₀ = fun s => Real.smoothTransition ((s - c₀) / (a - c₀)) :=
    ⟨_, rfl⟩
  obtain ⟨σ₁, hσ₁⟩ : ∃ σ₁ : ℝ → ℝ, σ₁ = fun s => Real.smoothTransition ((s - b) / (c₁ - b)) :=
    ⟨_, rfl⟩
  have hσ₀s : ContDiff ℝ ∞ σ₀ := by
    rw [hσ₀]
    exact Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hσ₁s : ContDiff ℝ ∞ σ₁ := by
    rw [hσ₁]
    exact Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hσ₀0 : ∀ s, s ≤ c₀ → σ₀ s = 0 := fun s hs => by
    rw [hσ₀]
    exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hd₀.le)
  have hσ₀1 : ∀ s, a ≤ s → σ₀ s = 1 := fun s hs => by
    rw [hσ₀]
    exact Real.smoothTransition.one_of_one_le ((one_le_div hd₀).2 (by linarith))
  have hσ₁0 : ∀ s, s ≤ b → σ₁ s = 0 := fun s hs => by
    rw [hσ₁]
    exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hd₁.le)
  have hσ₁1 : ∀ s, c₁ ≤ s → σ₁ s = 1 := fun s hs => by
    rw [hσ₁]
    exact Real.smoothTransition.one_of_one_le ((one_le_div hd₁).2 (by linarith))
  have hσ₀I : ∀ s, 0 ≤ σ₀ s ∧ σ₀ s ≤ 1 := fun s => by
    rw [hσ₀]
    exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hσ₁I : ∀ s, 0 ≤ σ₁ s ∧ σ₁ s ≤ 1 := fun s => by
    rw [hσ₁]
    exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  refine ⟨fun s => (1 - σ₀ s) * c₀ + σ₀ s * ((1 - σ₁ s) * s + σ₁ s * c₁),
    min (c₀ - a') (b' - c₁), lt_min (by linarith) (by linarith), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((contDiff_const.sub hσ₀s).mul contDiff_const).add
      (hσ₀s.mul (((contDiff_const.sub hσ₁s).mul contDiff_id).add (hσ₁s.mul contDiff_const)))
  · intro s hs
    have hs' : s ≤ c₀ := by linarith [min_le_left (c₀ - a') (b' - c₁)]
    simp only [hσ₀0 s hs']
    ring
  · intro s hs
    have hs' : c₁ ≤ s := by linarith [min_le_right (c₀ - a') (b' - c₁)]
    simp only [hσ₀1 s (by linarith), hσ₁1 s hs']
    ring
  · intro s hs
    simp only [hσ₀1 s hs.1, hσ₁0 s hs.2]
    ring
  · intro s
    rcases le_or_gt s c₀ with hs | hs
    · simp only [hσ₀0 s hs]
      constructor <;> linarith
    · have hin : c₀ ≤ (1 - σ₁ s) * s + σ₁ s * c₁ ∧ (1 - σ₁ s) * s + σ₁ s * c₁ ≤ c₁ := by
        rcases le_or_gt s c₁ with hs1 | hs1
        · constructor <;> nlinarith [hσ₁I s]
        · simp only [hσ₁1 s hs1.le]
          constructor <;> linarith
      constructor <;> nlinarith [hσ₀I s]
  · intro s hs
    by_contra hcon
    rcases le_or_gt s a with hsa | hsa
    · rcases le_or_gt s c₀ with hs0 | hs0
      · simp only [hσ₀0 s hs0] at hs
        linarith [hs.1]
      · simp only [hσ₁0 s (by linarith)] at hs
        nlinarith [hs.1, hσ₀I s]
    · have hsb : b ≤ s := by
        by_contra h
        exact hcon ⟨hsa, not_le.1 h⟩
      simp only [hσ₀1 s hsa.le] at hs
      nlinarith [hs.2, hσ₁I s]

/-! ## Changes of parameters -/

/-- A map of the plane which is smooth near a point, with a differential of non-zero determinant
at the point, is a local diffeomorphism there. -/
theorem isLocalDiffeomorphAt_of_det_ne_zero {φ : ℂ → ℂ} {z : ℂ}
    (hφ : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ φ y) (hdet : (fderiv ℝ φ z).det ≠ 0) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ z := by
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    (BoundarylessManifold.isInteriorPoint' z) (hφ.mono fun y hy => hy.contMDiffAt) ?_
  rw [mfderiv_eq_fderiv]
  have hA : ((LinearMap.equivOfDetNeZero (fderiv ℝ φ z : ℂ →ₗ[ℝ] ℂ) hdet : ℂ ≃ₗ[ℝ] ℂ) :
      ℂ →ₗ[ℝ] ℂ) = (fderiv ℝ φ z : ℂ →ₗ[ℝ] ℂ) := LinearEquiv.coe_ofIsUnitDet _
  have hb := (LinearMap.equivOfDetNeZero (fderiv ℝ φ z : ℂ →ₗ[ℝ] ℂ) hdet).bijective
  have he : ⇑(LinearMap.equivOfDetNeZero (fderiv ℝ φ z : ℂ →ₗ[ℝ] ℂ) hdet) = ⇑(fderiv ℝ φ z) :=
    funext fun v => congrArg (fun L : ℂ →ₗ[ℝ] ℂ => L v) hA
  rw [he] at hb
  exact hb

/-- **Change of parameters of the plane.**  An oriented local diffeomorphism of the
plane into `W`, composed with a map of the plane which is smooth near a point with a
differential of positive determinant there, is an oriented local diffeomorphism at this
point. -/
theorem IsPlaneDiffeoAt.comp {W : BordismB M N} {o : Manifold.Orientation (𝓡∂ 2) W.carrier}
    {d : ℂ → W.carrier} {φ : ℂ → ℂ} {z : ℂ} (hd : IsPlaneDiffeoAt o d (φ z))
    (hφ : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ φ y) (hdet : 0 < (fderiv ℝ φ z).det) :
    IsPlaneDiffeoAt o (d ∘ φ) z := by
  have hloc := isLocalDiffeomorphAt_of_det_ne_zero hφ hdet.ne'
  refine ⟨IsLocalDiffeomorphAt.comp (𝓡∂ 2) W.carrier hloc hd.1, ?_⟩
  have hφo : PlanarDomain.planeOrientation.PreservesAt PlanarDomain.planeOrientation φ z :=
    Manifold.Orientation.preservesAt_ofModel_of_det_pos PlanarDomain.complexOrientation hdet
  exact hd.2.comp hφo (hd.1.mdifferentiableAt (by simp)) (hloc.mdifferentiableAt (by simp))

/-- **Reflection.**  An orientation-reversing local diffeomorphism of the plane into
`W`, composed with a map of the plane which is smooth near a point with a differential of
negative determinant there, is an oriented local diffeomorphism at this point. -/
theorem IsPlaneDiffeoAt.comp_of_det_neg {W : BordismB M N}
    {o : Manifold.Orientation (𝓡∂ 2) W.carrier}
    {d : ℂ → W.carrier} {φ : ℂ → ℂ} {z : ℂ} (hd : IsPlaneDiffeoAt (-o) d (φ z))
    (hφ : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ φ y) (hdet : (fderiv ℝ φ z).det < 0) :
    IsPlaneDiffeoAt o (d ∘ φ) z := by
  have hloc := isLocalDiffeomorphAt_of_det_ne_zero hφ hdet.ne
  refine ⟨IsLocalDiffeomorphAt.comp (𝓡∂ 2) W.carrier hloc hd.1, ?_⟩
  have hφo : PlanarDomain.planeOrientation.PreservesAt (-PlanarDomain.planeOrientation) φ z :=
    Manifold.Orientation.preservesAt_neg_of_det_mfderiv_neg rfl rfl (D := fderiv ℝ φ z)
      mfderiv_eq_fderiv hdet
  exact hd.2.of_neg_right.comp hφo (hd.1.mdifferentiableAt (by simp))
    (hloc.mdifferentiableAt (by simp))

/-- An oriented local diffeomorphism of the strip, in terms of the complex coordinate. -/
theorem isStripDiffeoAt_iff {W : BordismB M N} {o : Manifold.Orientation (𝓡∂ 2) W.carrier}
    {q : ℝ × ℝ → W.carrier} {p : ℝ × ℝ} :
    IsStripDiffeoAt o q p ↔ IsPlaneDiffeoAt o (q ∘ stripCoord) (stripCoord.symm p) := by
  rw [stripCoord_symm_apply]
  exact Iff.rfl

/-- **Change of parameters of the strip.**  The same in the coordinates `(t, u)`
of the strip: an oriented local diffeomorphism of the strip into `W`, composed with a map of the
plane of the parameters which is smooth near a point with a differential of positive determinant
there, is an oriented local diffeomorphism at this point. -/
theorem IsStripDiffeoAt.comp {W : BordismB M N} {o : Manifold.Orientation (𝓡∂ 2) W.carrier}
    {q : ℝ × ℝ → W.carrier} {τ : ℝ × ℝ → ℝ × ℝ} {p : ℝ × ℝ} (hq : IsStripDiffeoAt o q (τ p))
    (hτ : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ τ y) (hdet : 0 < (fderiv ℝ τ p).det) :
    IsStripDiffeoAt o (q ∘ τ) p := by
  rw [isStripDiffeoAt_iff] at hq ⊢
  have hfun : (q ∘ τ) ∘ stripCoord = (q ∘ stripCoord) ∘ (stripCoord.symm ∘ τ ∘ stripCoord) := by
    funext z
    simp
  rw [hfun]
  have hpt : (stripCoord.symm ∘ τ ∘ stripCoord) (stripCoord.symm p) = stripCoord.symm (τ p) := by
    simp
  refine IsPlaneDiffeoAt.comp (hpt ▸ hq) ?_ ?_
  · have h1 : Tendsto stripCoord (𝓝 (stripCoord.symm p)) (𝓝 p) := by
      have := stripCoord.continuous.continuousAt (x := stripCoord.symm p)
      rwa [ContinuousAt, ContinuousLinearEquiv.apply_symm_apply] at this
    filter_upwards [h1.eventually hτ] with y hy
    exact stripCoord.symm.contDiff.contDiffAt.comp y (hy.comp y stripCoord.contDiff.contDiffAt)
  · have hτd : DifferentiableAt ℝ τ (stripCoord (stripCoord.symm p)) := by
      rw [ContinuousLinearEquiv.apply_symm_apply]
      exact hτ.self_of_nhds.differentiableAt (by simp)
    have hd : fderiv ℝ (stripCoord.symm ∘ τ ∘ stripCoord) (stripCoord.symm p) =
        ((stripCoord.symm : ℝ × ℝ →L[ℝ] ℂ).comp (fderiv ℝ τ p)).comp
          (stripCoord : ℂ →L[ℝ] ℝ × ℝ) := by
      have h2 : HasFDerivAt (τ ∘ stripCoord) ((fderiv ℝ τ p).comp (stripCoord : ℂ →L[ℝ] ℝ × ℝ))
          (stripCoord.symm p) := by
        have h3 := hτd.hasFDerivAt
        rw [ContinuousLinearEquiv.apply_symm_apply] at h3
        have h4 : HasFDerivAt τ (fderiv ℝ τ p) (stripCoord (stripCoord.symm p)) := by
          rw [ContinuousLinearEquiv.apply_symm_apply]
          exact h3
        exact h4.comp _ stripCoord.hasFDerivAt
      exact (stripCoord.symm.hasFDerivAt.comp _ h2).fderiv
    rw [hd]
    have hconj : (((stripCoord.symm : ℝ × ℝ →L[ℝ] ℂ).comp (fderiv ℝ τ p)).comp
        (stripCoord : ℂ →L[ℝ] ℝ × ℝ) : ℂ →ₗ[ℝ] ℂ) =
        (stripCoord.symm.toLinearEquiv : ℝ × ℝ →ₗ[ℝ] ℂ) ∘ₗ (fderiv ℝ τ p : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) ∘ₗ
          (stripCoord.symm.toLinearEquiv.symm : ℂ →ₗ[ℝ] ℝ × ℝ) := by
      ext v
      rfl
    change 0 < LinearMap.det _
    rw [hconj, LinearMap.det_conj]
    exact hdet

end BordismB
