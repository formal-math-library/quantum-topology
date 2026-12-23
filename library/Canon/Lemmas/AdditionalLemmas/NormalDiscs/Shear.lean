import Canon.Lemmas.AdditionalLemmas.NormalDiscs.UnitNormal
import Canon.Lemmas.Manifold.AdaptedChart

/-!
# A shear of four-space

A map `f` of `ℝ⁴ × P` to `ℝ⁴` with `f (q, 0) = q` and two vectors `e` and `m q` of `P` give a map of
`ℝ⁴`, which moves the point `(q 0, q 1, 0, 0)` by the vector `q 2 • e + q 3 • m`.

## Main result

* `AdditionalLemmas.NormalDiscs.exists_equiv_hasFDerivAt`: its derivative is invertible where the last
  two coordinates of the velocities of `e` and `m` are independent.
-/

open Set Topology Filter
open scoped ContDiff

noncomputable section

namespace AdditionalLemmas.NormalDiscs

/-- The projection of `ℝ⁴` onto its first two coordinates. -/
def planeProj : E₄ →L[ℝ] E₄ :=
  (EuclideanSpace.proj 0).smulRight (EuclideanSpace.single 0 1) +
    (EuclideanSpace.proj 1).smulRight (EuclideanSpace.single 1 1)

/-- Its coordinates. -/
@[simp]
theorem planeProj_apply (q : E₄) (i : Fin (3 + 1)) : planeProj q i = ![q 0, q 1, 0, 0] i := by
  fin_cases i <;> simp [planeProj]

/-- It fixes the points of the plane. -/
theorem planeProj_eq_self {q : E₄} (h2 : q 2 = 0) (h3 : q 3 = 0) : planeProj q = q := by
  ext i
  fin_cases i <;> simp [h2, h3]

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- **The derivative of the shear is invertible.** -/
theorem exists_equiv_hasFDerivAt {f : E₄ × P → E₄} {q₀ : E₄} (h2 : q₀ 2 = 0) (h3 : q₀ 3 = 0)
    (hf : DifferentiableAt ℝ f (q₀, 0)) (hf0 : ∀ᶠ q in 𝓝 q₀, f (q, 0) = q) {e : P} {m : E₄ → P}
    (hm : DifferentiableAt ℝ m q₀)
    (hind : ∀ s t : ℝ, fderiv ℝ (fun c => f (q₀, c)) 0 (s • e + t • m q₀) 2 = 0 →
      fderiv ℝ (fun c => f (q₀, c)) 0 (s • e + t • m q₀) 3 = 0 → s = 0 ∧ t = 0) :
    ∃ A : E₄ ≃L[ℝ] E₄, HasFDerivAt (fun q => f (planeProj q, q 2 • e + q 3 • m (planeProj q)))
      (A : E₄ →L[ℝ] E₄) q₀ := by
  have hq₀ : planeProj q₀ = q₀ := planeProj_eq_self h2 h3
  set D : P →L[ℝ] E₄ := fderiv ℝ (fun c => f (q₀, c)) 0
  let f' : E₄ × P →L[ℝ] E₄ := fderiv ℝ f (q₀, 0)
  have hf' : HasFDerivAt f f' (q₀, 0) := hf.hasFDerivAt
  have h1 : ∀ v : E₄, f' (v, 0) = v := by
    have h : HasFDerivAt (fun q : E₄ => f (q, 0)) (f'.comp (ContinuousLinearMap.inl ℝ E₄ P)) q₀ :=
      HasFDerivAt.comp q₀ hf' (hasFDerivAt_prodMk_left q₀ (0 : P))
    have h' := h.unique ((hasFDerivAt_id q₀).congr_of_eventuallyEq hf0)
    exact fun v => DFunLike.congr_fun h' v
  have h4 : ∀ c : P, f' (0, c) = D c := by
    have h : HasFDerivAt (fun c : P => f (q₀, c)) (f'.comp (ContinuousLinearMap.inr ℝ E₄ P)) 0 :=
      HasFDerivAt.comp 0 hf' (hasFDerivAt_prodMk_right q₀ (0 : P))
    intro c
    rw [show D = _ from h.fderiv]
    rfl
  have hm' : DifferentiableAt ℝ (fun q => m (planeProj q)) q₀ :=
    DifferentiableAt.comp q₀ (by rwa [hq₀]) planeProj.differentiableAt
  let B : E₄ →L[ℝ] P := (EuclideanSpace.proj 2 : E₄ →L[ℝ] ℝ).smulRight e +
    (EuclideanSpace.proj 3 : E₄ →L[ℝ] ℝ).smulRight (m q₀)
  have h5 : HasFDerivAt (fun q : E₄ => q 2 • e + q 3 • m (planeProj q)) B q₀ := by
    have e2 : HasFDerivAt (fun q : E₄ => q 2 • e) ((EuclideanSpace.proj 2 : E₄ →L[ℝ] ℝ).smulRight e)
        q₀ := ((EuclideanSpace.proj 2 : E₄ →L[ℝ] ℝ).smulRight e).hasFDerivAt
    have e3 := ((EuclideanSpace.proj 3 : E₄ →L[ℝ] ℝ).hasFDerivAt (x := q₀)).smul hm'.hasFDerivAt
    refine (e2.add e3).congr_fderiv ?_
    ext v
    simp [B, hq₀, h3]
  have h6 : HasFDerivAt (fun q : E₄ => (planeProj q, q 2 • e + q 3 • m (planeProj q)))
      (planeProj.prod B) q₀ := planeProj.hasFDerivAt.prodMk h5
  have h7 : HasFDerivAt (fun q : E₄ => f (planeProj q, q 2 • e + q 3 • m (planeProj q)))
      (f'.comp (planeProj.prod B)) q₀ := by
    refine HasFDerivAt.comp q₀ ?_ h6
    simpa [hq₀, h2, h3] using hf'
  have h8 : ∀ v, f'.comp (planeProj.prod B) v = planeProj v + D (v 2 • e + v 3 • m q₀) := by
    intro v
    have : (planeProj v, B v) = (planeProj v, (0 : P)) + (0, B v) := by simp
    show f' (planeProj v, B v) = _
    rw [this, map_add, h1, h4]
    rfl
  have hinj : Function.Injective (f'.comp (planeProj.prod B)) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    rw [h8] at hv
    have e2 := congrArg (fun w : E₄ => w 2) hv
    have e3 := congrArg (fun w : E₄ => w 3) hv
    simp only [PiLp.add_apply, planeProj_apply, PiLp.zero_apply] at e2 e3
    obtain ⟨hs, ht⟩ := hind (v 2) (v 3) (by simpa using e2) (by simpa using e3)
    rw [hs, ht, zero_smul, zero_smul, add_zero, map_zero, add_zero] at hv
    rw [← planeProj_eq_self hs ht, hv]
  exact ⟨(LinearEquiv.ofInjectiveEndo (f'.comp (planeProj.prod B) : E₄ →ₗ[ℝ] E₄)
    hinj).toContinuousLinearEquiv, h7⟩

end AdditionalLemmas.NormalDiscs
