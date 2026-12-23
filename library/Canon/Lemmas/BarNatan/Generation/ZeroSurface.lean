/-
Cobordisms in the cylinder that are zero sets of functions, and their isotopies.
-/
import Canon.Lemmas.BarNatan.DiskCob3.Basic
import Canon.Lemmas.FurtherNotions.AnnularCobordism.MovingZeroSet
import Canon.Lemmas.TopManifold.RegularZero
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Cobordisms as zero sets of functions

A smooth cobordism in the cylinder over the disc is the zero set of a function on `ℂ × ℝ`, which
continues it by a vertical surface outside the cylinder.  A smooth homotopy of such functions with
regular zeros that keeps the zeros near the boundary of the cylinder gives an isotopy.

## Main definitions

* `BarNatan.DiskCob3.IsDefining B r ε F`: the function `F` defines a cobordism that is vertical over
  the circle of radius `r` and at the heights up to `ε` and from `1 - ε`.
* `BarNatan.DiskCob3.zeroSurface F`: the cobordism.
* `BarNatan.DiskCob3.IsDefining.level hF ht`: the smoothing at a regular level.

## Main results

* `BarNatan.DiskCob3.IsDefining.isCobordism`: the zero set is a cobordism.
* `BarNatan.DiskCob3.isotopic_zeroSurface`: homotopies of functions give isotopies.
-/

open Set Metric Topology Filter
open scoped ContDiff

noncomputable section

namespace BarNatan.DiskCob3

open CylinderCobordism (solidCylinder)
open EmbeddedCob3 (mem_solidCylinder)

variable {B : Set ℂ} {r ε : ℝ} {F : ℂ × ℝ → ℝ}

/-- The zeros of the function `F` in the solid cylinder. -/
def zeroSurface (F : ℂ × ℝ → ℝ) : Set (ℂ × ℝ) := {p | p ∈ solidCylinder ∧ F p = 0}

/-- The smooth function `F` on `ℂ × ℝ` has regular zeros; outside the disc of radius `r` they are
the points over the rays through the points of `B`, and at the heights up to `ε` and from `1 - ε`
they do not depend on the height. -/
structure IsDefining (B : Set ℂ) (r ε : ℝ) (F : ℂ × ℝ → ℝ) : Prop where
  finite : B.Finite
  subset_sphere : B ⊆ sphere 0 1
  lt_one : r < 1
  pos : 0 < ε
  contDiff : ContDiff ℝ ∞ F
  regular : ∀ p, F p = 0 → fderiv ℝ F p ≠ 0
  wall : ∀ z t, r < ‖z‖ → (F (z, t) = 0 ↔ z ∈ rays B)
  top : ∀ z t, 1 - ε ≤ t → (F (z, t) = 0 ↔ F (z, 1) = 0)
  bottom : ∀ z t, t ≤ ε → (F (z, t) = 0 ↔ F (z, 0) = 0)

/-- The zeros of `F` at the height `t` are regular zeros of the function at this height. -/
def IsRegularLevel (F : ℂ × ℝ → ℝ) (t : ℝ) : Prop :=
  ∀ z, F (z, t) = 0 → fderiv ℝ (fun w => F (w, t)) z ≠ 0

/-- The differential of the function at the height `t`. -/
theorem fderiv_level {z : ℂ} {t : ℝ} (hF : DifferentiableAt ℝ F (z, t)) :
    fderiv ℝ (fun w => F (w, t)) z = (fderiv ℝ F (z, t)).comp (.inl ℝ ℂ ℝ) :=
  (hF.hasFDerivAt.comp z (hasFDerivAt_prodMk_left z t)).fderiv

/-- The second differential of the function at the height `t`. -/
theorem fderiv_fderiv_level (hF : ContDiff ℝ ∞ F) (z : ℂ) (t : ℝ) (v : ℂ) :
    fderiv ℝ (fun w => fderiv ℝ (fun u => F (u, t)) w) z v =
      (fderiv ℝ (fderiv ℝ F) (z, t) (v, 0)).comp (.inl ℝ ℂ ℝ) := by
  have e : (fun w => fderiv ℝ (fun u => F (u, t)) w) =
      fun w => (fderiv ℝ F (w, t)).comp (.inl ℝ ℂ ℝ) :=
    funext fun w => fderiv_level (hF.differentiable (by simp) _)
  have hd : Differentiable ℝ (fderiv ℝ F) :=
    (hF.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  rw [e]
  exact congrArg (fun L : ℂ →L[ℝ] ℂ →L[ℝ] ℝ => L v)
    (((ContinuousLinearMap.compL ℝ ℂ (ℂ × ℝ) ℝ).flip (.inl ℝ ℂ ℝ)).hasFDerivAt.comp z
      ((hd (z, t)).hasFDerivAt.comp z (hasFDerivAt_prodMk_left (𝕜 := ℝ) z t))).fderiv

/-- At a critical point of its level a function with a differential depends on the height. -/
theorem fderiv_zero_one_ne_zero {z : ℂ} {t : ℝ} (hF : DifferentiableAt ℝ F (z, t))
    (h : fderiv ℝ F (z, t) ≠ 0) (h0 : fderiv ℝ (fun w => F (w, t)) z = 0) :
    fderiv ℝ F (z, t) (0, 1) ≠ 0 := fun h1 => by
  rw [fderiv_level hF] at h0
  refine h (ContinuousLinearMap.ext fun ⟨v, s⟩ => ?_)
  have e : ((v, s) : ℂ × ℝ) = (v, 0) + s • (0, 1) := by simp
  have h2 : fderiv ℝ F (z, t) (v, 0) = 0 := DFunLike.congr_fun h0 v
  rw [e, map_add, map_smul, h1, h2]
  simp

namespace IsDefining

theorem mono (hF : IsDefining B r ε F) {r' ε' : ℝ} (hr : r ≤ r') (hr' : r' < 1) (hε : 0 < ε')
    (hε' : ε' ≤ ε) : IsDefining B r' ε' F where
  finite := hF.finite
  subset_sphere := hF.subset_sphere
  lt_one := hr'
  pos := hε
  contDiff := hF.contDiff
  regular := hF.regular
  wall z t hz := hF.wall z t (hr.trans_lt hz)
  top z t ht := hF.top z t (by linarith)
  bottom z t ht := hF.bottom z t (by linarith)

theorem contDiff_level (hF : IsDefining B r ε F) (t : ℝ) : ContDiff ℝ ∞ fun w => F (w, t) :=
  hF.contDiff.comp (contDiff_prodMk_left t)

/-- The smoothing at a regular level. -/
def level (hF : IsDefining B r ε F) {t : ℝ} (ht : IsRegularLevel F t) : DiskCob3 B :=
  ⟨{z | ‖z‖ ≤ 1 ∧ F (z, t) = 0}, isSmoothing_of_radial hF.finite hF.subset_sphere
    ((isClosed_le continuous_norm continuous_const).inter
      (isClosed_eq (hF.contDiff_level t).continuous continuous_const))
    (fun _ hz => mem_closedBall_zero_iff.2 hz.1)
    ⟨r, hF.lt_one, fun z hz hz' => by
      rw [← hF.wall z t hz]
      exact and_iff_right hz'⟩
    fun z hz hz' => TopManifold.hasFlatChartAt_of_fderiv_ne_zero Complex.finrank_real_complex
      ((hF.contDiff_level t).contDiffAt.of_le (by simp)) (ht z hz.2) (by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz'] with w hw
        exact and_iff_right (le_of_lt hw))⟩

theorem mem_level (hF : IsDefining B r ε F) {t : ℝ} (ht : IsRegularLevel F t) {z : ℂ} :
    z ∈ (hF.level ht).curve ↔ ‖z‖ ≤ 1 ∧ F (z, t) = 0 := Iff.rfl

/-- The zero set of the function is a cobordism. -/
theorem isCobordism (hF : IsDefining B r ε F) {S S' : DiskCob3 B}
    (hS : ∀ z, ‖z‖ ≤ 1 → (F (z, 1) = 0 ↔ z ∈ S.curve))
    (hS' : ∀ z, ‖z‖ ≤ 1 → (F (z, 0) = 0 ↔ z ∈ S'.curve)) : IsCobordism S S' (zeroSurface F) := by
  refine IsCobordism.of_radial ((isClosed_closedBall.prod isClosed_Icc).inter
    (isClosed_eq hF.contDiff.continuous continuous_const)) (fun _ hp => hp.1)
    ⟨min ε 1, lt_min hF.pos one_pos, fun z t ht ht' => ?_⟩
    ⟨min ε 1, lt_min hF.pos one_pos, fun z t ht ht' => ?_⟩
    ⟨r, hF.lt_one, fun z t hz hz' ht ht' => ?_⟩ fun p hp hp' =>
      TopManifold.hasFlatChartAt_of_fderiv_ne_zero
        (by rw [Module.finrank_prod, Complex.finrank_real_complex, Module.finrank_self])
        (hF.contDiff.contDiffAt.of_le (by simp)) (hF.regular p hp.2) ?_
  · have h1 := min_le_left ε 1
    have h2 := min_le_right ε 1
    constructor
    · rintro ⟨h, h0⟩
      exact (hS z (mem_solidCylinder.1 h).1).1 ((hF.top z t (by linarith)).1 h0)
    · intro h
      have hz := mem_closedBall_zero_iff.1 (S.subset_closedBall h)
      exact ⟨mem_solidCylinder.2 ⟨hz, by linarith, ht'⟩,
        (hF.top z t (by linarith)).2 ((hS z hz).2 h)⟩
  · have h1 := min_le_left ε 1
    have h2 := min_le_right ε 1
    constructor
    · rintro ⟨h, h0⟩
      exact (hS' z (mem_solidCylinder.1 h).1).1 ((hF.bottom z t (by linarith)).1 h0)
    · intro h
      have hz := mem_closedBall_zero_iff.1 (S'.subset_closedBall h)
      exact ⟨mem_solidCylinder.2 ⟨hz, ht, by linarith⟩,
        (hF.bottom z t (by linarith)).2 ((hS' z hz).2 h)⟩
  · rw [← hF.wall z t hz]
    exact and_iff_right (mem_solidCylinder.2 ⟨hz', ht, ht'⟩)
  · filter_upwards [isOpen_openCylinder.mem_nhds hp'] with q hq
    exact and_iff_right (openCylinder_subset hq)

end IsDefining

/-- **Isotopies of zero sets.**  A smooth homotopy of functions with regular zeros that does not
change the zeros near the boundary of the cylinder gives an isotopy. -/
theorem isotopic_zeroSurface {F : ℝ → ℂ × ℝ → ℝ}
    (hF : ContDiff ℝ ∞ fun p : ℝ × (ℂ × ℝ) => F p.1 p.2) {K : Set (ℂ × ℝ)} (hK : IsCompact K)
    (hKO : K ⊆ openCylinder) (hfix : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∉ K, F s p = 0 ↔ F 0 p = 0)
    (hreg : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p, F s p = 0 → fderiv ℝ (F s) p ≠ 0) :
    Isotopic (zeroSurface (F 0)) (zeroSurface (F 1)) := by
  have hσ : ∀ s, Real.smoothTransition s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  obtain ⟨Θ, hΘ, h⟩ := FurtherNotions.exists_isSupportedFamily_of_regular
    (G := fun s => F (Real.smoothTransition s))
    (hF.comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd))
    isOpen_openCylinder hK hKO (fun s _ p hp => or_iff_not_imp_left.2 fun hpK u =>
      (hfix _ (hσ u) p hpK).2 ((hfix _ (hσ s) p hpK).1 hp)) fun s _ p _ hp => hreg _ (hσ s) p hp
  rw [Real.smoothTransition.zero, Real.smoothTransition.one] at h
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  let e : (ℂ × ℝ) ≃ₜ (ℂ × ℝ) :=
    { toFun := Θ 1
      invFun := Θ' 1
      left_inv := fun p => (hinv 1 p).1
      right_inv := fun p => (hinv 1 p).2
      continuous_toFun := (hΘ.contDiff 1).continuous
      continuous_invFun := (hΘ'.contDiff 1).continuous }
  have he : ∀ p ∉ openCylinder, e p = p := fun p hp => hΘ.eq_of_notMem 1 hp
  have hmem : ∀ p, e p ∈ solidCylinder ↔ p ∈ solidCylinder := fun p => by
    by_cases hp : p ∈ openCylinder
    · exact iff_of_true (openCylinder_subset (apply_mem_openCylinder he hp))
        (openCylinder_subset hp)
    · rw [he p hp]
  refine isotopic_iff.2 ⟨e, he, ?_⟩
  ext p
  obtain ⟨q, rfl⟩ := e.surjective p
  rw [e.injective.mem_set_image]
  exact and_congr (hmem q).symm (h q).symm

end BarNatan.DiskCob3
