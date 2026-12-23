/-
The Maurer–Cartan equation of a map to SL(2, ℂ).
-/
import Canon.Lemmas.Checks.ChernSimonsMetric.Algebra
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# The form `m⁻¹ dm` of a map to `SL(2, ℂ)`

For a map `m` with the entries `a`, `b`, `c`, `d` and determinant one the form `θ = m⁻¹ dm` has
traceless values.

## Main results

* `Checks.ChernSimonsMetric.fderiv_leftForm_sub`: the equation `dθ (u, v) = - [θ u, θ v]`.
-/

open Filter Topology
open scoped ContDiff

noncomputable section

namespace Checks.ChernSimonsMetric

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {a b c d : V → ℂ}

/-- The form `m⁻¹ dm` of the map `m` with the rows `(a, b)` and `(c, d)`. -/
def leftForm (a b c d : V → ℂ) (y : V) : V →L[ℝ] ℂ × ℂ × ℂ :=
  (d y • fderiv ℝ a y - b y • fderiv ℝ c y).prod
    ((d y • fderiv ℝ b y - b y • fderiv ℝ d y).prod (a y • fderiv ℝ c y - c y • fderiv ℝ a y))

/-- The form of a smooth map is smooth. -/
theorem contDiff_leftForm (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hc : ContDiff ℝ ∞ c)
    (hd : ContDiff ℝ ∞ d) : ContDiff ℝ ∞ (leftForm a b c d) := by
  have h : ∀ {f : V → ℂ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ (fderiv ℝ f) := fun hf =>
    hf.fderiv_right (by simp)
  have hp : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : V → V →L[ℝ] ℂ}
      {g : V → V →L[ℝ] F}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
      ContDiff ℝ ∞ fun y => (f y).prod (g y) := fun {F} _ _ {f g} hf hg =>
    (ContinuousLinearMap.prodₗᵢ (𝕜 := ℝ) (E := V) (F := ℂ) (G := F) ℝ).contDiff.comp
      (hf.prodMk hg)
  exact hp ((hd.smul (h ha)).sub (hb.smul (h hc))) (hp ((hd.smul (h hb)).sub (hb.smul (h hd)))
    ((ha.smul (h hc)).sub (hc.smul (h ha))))

/-- **The Maurer–Cartan equation** `dθ (u, v) = - [θ u, θ v]` of the form `θ = m⁻¹ dm`. -/
theorem fderiv_leftForm_sub (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hc : ContDiff ℝ ∞ c)
    (hd : ContDiff ℝ ∞ d) (hdet : ∀ y, a y * d y - b y * c y = 1) (y u v : V) :
    fderiv ℝ (leftForm a b c d) y u v - fderiv ℝ (leftForm a b c d) y v u =
      -bracket (leftForm a b c d y u) (leftForm a b c d y v) := by
  have h1 : ∀ {f : V → ℂ}, ContDiff ℝ ∞ f → HasFDerivAt f (fderiv ℝ f y) y := fun hf =>
    (hf.differentiable (by simp) y).hasFDerivAt
  have h2 : ∀ {f : V → ℂ}, ContDiff ℝ ∞ f → ∀ w,
      HasFDerivAt (fun z => fderiv ℝ f z w) ((fderiv ℝ (fderiv ℝ f) y).flip w) y := fun hf w => by
    have h := (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) y
    simpa using h.hasFDerivAt.clm_apply (hasFDerivAt_const w y)
  have hs : ∀ {f : V → ℂ}, ContDiff ℝ ∞ f → fderiv ℝ (fderiv ℝ f) y u v =
      fderiv ℝ (fderiv ℝ f) y v u := fun hf => hf.contDiffAt.isSymmSndFDerivAt (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out) u v
  have hΘ := (contDiff_leftForm ha hb hc hd).differentiable (by simp) y
  have hval : ∀ u v, fderiv ℝ (leftForm a b c d) y u v =
      fderiv ℝ (fun z => leftForm a b c d z v) y u := fun u v => by
    have h := hΘ.hasFDerivAt.clm_apply (hasFDerivAt_const v y)
    rw [h.fderiv]
    simp
  have hder : ∀ w, HasFDerivAt (fun z => leftForm a b c d z w) _ y := fun w =>
    (((h1 hd).mul (h2 ha w)).sub ((h1 hb).mul (h2 hc w))).prodMk
      ((((h1 hd).mul (h2 hb w)).sub ((h1 hb).mul (h2 hd w))).prodMk
        (((h1 ha).mul (h2 hc w)).sub ((h1 hc).mul (h2 ha w))))
  have hdet' : ∀ w, a y * fderiv ℝ d y w + d y * fderiv ℝ a y w =
      b y * fderiv ℝ c y w + c y * fderiv ℝ b y w := fun w => by
    have h := ((((h1 ha).mul (h1 hd)).sub ((h1 hb).mul (h1 hc))).unique
      ((hasFDerivAt_const (1 : ℂ) y).congr_of_eventuallyEq (Eventually.of_forall hdet)))
    have h' := DFunLike.congr_fun h w
    simp at h'
    linear_combination h'
  have e := hdet y
  have eu := hdet' u
  have ev := hdet' v
  rw [hval, hval, (hder v).fderiv, (hder u).fderiv]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [leftForm, bracket, hs ha, hs hb, hs hc, hs hd]
    grobner
  · simp [leftForm, bracket, hs ha, hs hb, hs hc, hs hd]
    grobner
  · simp [leftForm, bracket, hs ha, hs hb, hs hc, hs hd]
    grobner

end Checks.ChernSimonsMetric

end
