/-
Figures of framed curves and their images.
-/
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Figures of framed curves

The figure of a framed coloured curve consists of its points, each with the positive multiples of
the velocity and the positive multiples of the framing up to multiples of the velocity.  A map
which carries a curve onto another one increasingly and the framing into the class of the other
framing carries one figure onto the other.

## Main definitions

* `FieldTheoryResults.RTDefect.pushFigure`: the image of a set of coloured points with two vectors.
* `FieldTheoryResults.RTDefect.curveFigure`: the figure of a framed curve over a set of parameters.

## Main results

* `FieldTheoryResults.RTDefect.pushFigure_curveFigure`.
-/

open Set Function Filter Topology
open scoped Manifold

noncomputable section

universe u

namespace FieldTheoryResults.RTDefect

variable {C : Type u} {E H M E' H' M' E'' H'' M'' : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace M'] [ChartedSpace H' M']
  [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} [TopologicalSpace M''] [ChartedSpace H'' M'']

variable (I I') in
/-- The image of coloured points with two vectors under a map and its differential. -/
def pushFigure (f : M → M') (F : Set (Σ x : M, TangentSpace I x × TangentSpace I x × C)) :
    Set (Σ x : M', TangentSpace I' x × TangentSpace I' x × C) :=
  (fun z => ⟨f z.1, mfderiv I I' f z.1 z.2.1, mfderiv I I' f z.1 z.2.2.1, z.2.2.2⟩) '' F

variable (I) in
/-- The velocity of a curve. -/
def curveVel (γ : ℝ → M) (v : ℝ) : E :=
  mfderiv 𝓘(ℝ, ℝ) I γ v (1 : ℝ)

variable (I) in
/-- The figure of the curve `γ` framed by `w` and coloured by `col`, over the parameters in `J`. -/
def curveFigure (γ : ℝ → M) (w : ℝ → E) (col : C) (J : Set ℝ) :
    Set (Σ x : M, TangentSpace I x × TangentSpace I x × C) :=
  {z | ∃ v ∈ J, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
    z = ⟨γ v, a • curveVel I γ v,
      b • w v + c • curveVel I γ v, col⟩}

/-- Two coloured points with two vectors agree when points and vectors do. -/
theorem sigma_figure_ext {x x' : M} (h : x = x') {v v' w w' : E} (hv : v = v') (hw : w = w')
    (c : C) : (⟨x, (v, w, c)⟩ : Σ x : M, TangentSpace I x × TangentSpace I x × C) =
      ⟨x', (v', w', c)⟩ := by
  subst h hv hw
  rfl

/-- A point of the figure of a curve is on the curve. -/
theorem fst_mem_of_mem_curveFigure {γ : ℝ → M} {w : ℝ → E} {col : C} {J : Set ℝ}
    {z : Σ x : M, TangentSpace I x × TangentSpace I x × C}
    (hz : z ∈ curveFigure I γ w col J) : ∃ v ∈ J, z.1 = γ v := by
  obtain ⟨v, hv, -, -, -, -, -, rfl⟩ := hz
  exact ⟨v, hv, rfl⟩

/-- The figure over a set of points which the curve meets at the parameters in `K` only. -/
theorem sep_curveFigure {γ : ℝ → M} {w : ℝ → E} {col : C} {J K : Set ℝ} {A : Set M}
    (h : ∀ v ∈ J, (γ v ∈ A ↔ v ∈ K)) :
    {z ∈ curveFigure I γ w col J | z.1 ∈ A} = curveFigure I γ w col (J ∩ K) := by
  ext z
  constructor
  · rintro ⟨⟨v, hv, a, ha, b, hb, c, rfl⟩, hA⟩
    exact ⟨v, ⟨hv, (h v hv).1 hA⟩, a, ha, b, hb, c, rfl⟩
  · rintro ⟨v, ⟨hv, hK⟩, a, ha, b, hb, c, rfl⟩
    exact ⟨⟨v, hv, a, ha, b, hb, c, rfl⟩, (h v hv).2 hK⟩

/-- The image of an image is the image under the composite. -/
theorem pushFigure_pushFigure {f : M → M'} {g : M' → M''}
    {F : Set (Σ x : M, TangentSpace I x × TangentSpace I x × C)}
    (hf : ∀ z ∈ F, MDifferentiableAt I I' f z.1)
    (hg : ∀ z ∈ F, MDifferentiableAt I' I'' g (f z.1)) :
    pushFigure I' I'' g (pushFigure I I' f F) = pushFigure I I'' (g ∘ f) F := by
  rw [pushFigure, pushFigure, image_image]
  refine image_congr fun z hz => ?_
  rw [mfderiv_comp z.1 (hg z hz) (hf z hz)]
  rfl

/-- Maps which agree near the points of a figure have the same image of it. -/
theorem pushFigure_congr {f g : M → M'}
    {F : Set (Σ x : M, TangentSpace I x × TangentSpace I x × C)}
    (h : ∀ z ∈ F, f =ᶠ[𝓝 z.1] g) : pushFigure I I' f F = pushFigure I I' g F :=
  image_congr fun z hz => sigma_figure_ext (h z hz).self_of_nhds
    (congrArg (fun L : E →L[ℝ] E' => L z.2.1) (h z hz).mfderiv_eq)
    (congrArg (fun L : E →L[ℝ] E' => L z.2.2.1) (h z hz).mfderiv_eq) _

/-- The image of a figure under a map which is the identity near its points is the figure. -/
theorem pushFigure_eq_self {f : M → M}
    {F : Set (Σ x : M, TangentSpace I x × TangentSpace I x × C)}
    (h : ∀ z ∈ F, f =ᶠ[𝓝 z.1] id) : pushFigure I I f F = F := by
  rw [pushFigure_congr h]
  refine Eq.trans (image_congr fun z _ => ?_) (image_id F)
  simp [mfderiv_id]

/-- **A map carrying a framed curve increasingly onto another carries its figure onto the figure
of that one.** -/
theorem pushFigure_curveFigure {f : M → M'} {γ : ℝ → M} {γ' : ℝ → M'} {w : ℝ → E} {w' : ℝ → E'}
    {φ : ℝ → ℝ} {col : C} {J : Set ℝ}
    (hf : ∀ v ∈ J, MDifferentiableAt I I' f (γ v))
    (hγ : ∀ v ∈ J, MDifferentiableAt 𝓘(ℝ, ℝ) I γ v)
    (hγ' : ∀ v ∈ J, MDifferentiableAt 𝓘(ℝ, ℝ) I' γ' (φ v))
    (hφ : ∀ v ∈ J, ∃ d > (0 : ℝ), HasDerivAt φ d v)
    (heq : ∀ v ∈ J, f ∘ γ =ᶠ[𝓝 v] γ' ∘ φ)
    (hw : ∀ v ∈ J, ∃ β > (0 : ℝ), ∃ c : ℝ, (mfderiv I I' f (γ v) (w v) : E') =
      β • w' (φ v) + c • curveVel I' γ' (φ v)) :
    pushFigure I I' f (curveFigure I γ w col J) = curveFigure I' γ' w' col (φ '' J) := by
  have hT : ∀ v ∈ J, ∃ d > (0 : ℝ), (show E →L[ℝ] E' from mfderiv I I' f (γ v)) (curveVel I γ v) =
      d • curveVel I' γ' (φ v) := fun v hv => by
    obtain ⟨d, hd, hφd⟩ := hφ v hv
    refine ⟨d, hd, ?_⟩
    have h := (heq v hv).mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := I')
    rw [mfderiv_comp v (hf v hv) (hγ v hv), mfderiv_comp v (hγ' v hv)
      hφd.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, hφd.hasFDerivAt.fderiv] at h
    let A : ℝ →L[ℝ] E' := mfderiv 𝓘(ℝ, ℝ) I' γ' (φ v)
    refine (congrArg (fun L : ℝ →L[ℝ] E' => L 1) h).trans ?_
    show A (ContinuousLinearMap.toSpanSingleton ℝ d 1) = d • A 1
    rw [ContinuousLinearMap.toSpanSingleton_apply_one, ← map_smul, smul_eq_mul, mul_one]
  ext z
  constructor
  · rintro ⟨_, ⟨v, hv, a, ha, b, hb, c, rfl⟩, rfl⟩
    obtain ⟨d, hd, hvel⟩ := hT v hv
    obtain ⟨β, hβ, c', hwv⟩ := hw v hv
    let L : E →L[ℝ] E' := mfderiv I I' f (γ v)
    refine ⟨φ v, mem_image_of_mem φ hv, a * d, mul_pos ha hd, b * β, mul_pos hb hβ,
      b * c' + c * d, ?_⟩
    refine sigma_figure_ext (E := E') (I := I') (heq v hv).self_of_nhds ?_ ?_ col
    · show L (a • curveVel I γ v) = _
      rw [map_smul, show L (curveVel I γ v) = _ from hvel, smul_smul]
    · show L (b • w v + c • curveVel I γ v) = _
      rw [map_add, map_smul, map_smul, show L (w v) = _ from hwv,
        show L (curveVel I γ v) = _ from hvel]
      module
  · rintro ⟨_, ⟨v, hv, rfl⟩, a, ha, b, hb, c, rfl⟩
    obtain ⟨d, hd, hvel⟩ := hT v hv
    obtain ⟨β, hβ, c', hwv⟩ := hw v hv
    let L : E →L[ℝ] E' := mfderiv I I' f (γ v)
    refine ⟨_, ⟨v, hv, a / d, div_pos ha hd, b / β, div_pos hb hβ, (c - b / β * c') / d, rfl⟩, ?_⟩
    refine sigma_figure_ext (E := E') (I := I') (heq v hv).self_of_nhds ?_ ?_ col
    · show L ((a / d) • curveVel I γ v) = _
      rw [map_smul, show L (curveVel I γ v) = _ from hvel, smul_smul,
        div_mul_cancel₀ _ hd.ne']
    · show L ((b / β) • w v + ((c - b / β * c') / d) • curveVel I γ v) = _
      rw [map_add, map_smul, map_smul, show L (w v) = _ from hwv,
        show L (curveVel I γ v) = _ from hvel, smul_add, smul_smul, smul_smul,
        smul_smul, div_mul_cancel₀ _ hβ.ne', div_mul_cancel₀ _ hd.ne']
      module

end FieldTheoryResults.RTDefect

end
