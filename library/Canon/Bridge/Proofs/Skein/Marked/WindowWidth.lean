/-
The width of bands which are wide on windows and narrow elsewhere.
-/
import Canon.Bridge.Proofs.Skein.Marked.WindowGerm
import Canon.Lemmas.Skein.Pictures
import Canon.Lemmas.Skein.VerticalBandFamily

/-!
# Bands of variable width

Along the windows of a crossing a width equals `1`, away from them it is a small constant.  Maps
of the strips of the components which are immersed where the width allows, composed with this
change of width, are immersed.

## Main definitions and results

* `Skein.MarkedBridge.windowWidth`: the width.
* `Skein.MarkedBridge.injective_mfderivWithin_comp_width`: immersions composed with a width.
* `Skein.MarkedBridge.IsWindows.injective_mfderivWithin_strand`: the strips of the crossing in a
  chart are immersed.
-/

noncomputable section

open Set Filter Function Canon Canon.Skein
open scoped Manifold ContDiff Topology

namespace Skein.MarkedBridge

open StripSurgery KRel

/-- The cut-off of a window. -/
def windowBump : ContDiffBump (0 : ℝ) := ⟨7 / 2, 71 / 20, by norm_num, by norm_num⟩

theorem windowBump_of_le {X : ℝ} (hX : |X| ≤ 7 / 2) : windowBump X = 1 :=
  windowBump.one_of_mem_closedBall (by simpa [windowBump, Real.dist_eq] using hX)

theorem windowBump_of_ge {X : ℝ} (hX : 71 / 20 ≤ |X|) : windowBump X = 0 :=
  windowBump.zero_of_le_dist (by simpa [windowBump, Real.dist_eq] using hX)

variable {n m : ℕ} {M : Type*}

open Classical in
/-- The width: `1` on the windows, `ε` away from them. -/
def windowWidth (ι : Fin 2 → Fin n ⊕ Fin m) (τ v : Fin 2 → ℝ) (ε : ℝ) (k : Fin n ⊕ Fin m)
    (t : ℝ) : ℝ :=
  1 - (1 - ε) * ((1 - if ι 0 = k then windowBump (coord (τ 0) (v 0) t) else 0) *
    (1 - if ι 1 = k then windowBump (coord (τ 1) (v 1) t) else 0))

variable {φ : EuclideanSpace ℝ (Fin 3) → M} {K : Fin n ⊕ Fin m → ℝ → M}
  {ι : Fin 2 → Fin n ⊕ Fin m} {τ v : Fin 2 → ℝ} {ε : ℝ}

theorem windowWidth_of_mem {k : Fin n ⊕ Fin m} {w : Fin 2} {t : ℝ} (hw : ι w = k)
    (hX : |coord (τ w) (v w) t| ≤ 7 / 2) : windowWidth ι τ v ε k t = 1 := by
  rcases Fin.exists_fin_two.1 ⟨w, rfl⟩ with rfl | rfl <;>
    simp [windowWidth, hw, windowBump_of_le hX]

theorem windowWidth_of_forall {k : Fin n ⊕ Fin m} {t : ℝ}
    (h : ∀ w, ι w = k → 71 / 20 ≤ |coord (τ w) (v w) t|) : windowWidth ι τ v ε k t = ε := by
  have e : ∀ w, (1 - if ι w = k then windowBump (coord (τ w) (v w) t) else 0 : ℝ) = 1 := by
    intro w
    split_ifs with hw
    · rw [windowBump_of_ge (h w hw), sub_zero]
    · rw [sub_zero]
  simp [windowWidth, e 0, e 1]

theorem windowWidth_mem (hε : ε ≤ 1) (k : Fin n ⊕ Fin m) (t : ℝ) :
    windowWidth ι τ v ε k t ∈ Icc ε 1 := by
  have e : ∀ w, (1 - if ι w = k then windowBump (coord (τ w) (v w) t) else 0 : ℝ) ∈
      Icc (0 : ℝ) 1 := fun w => by
    split_ifs
    · exact ⟨sub_nonneg.2 windowBump.le_one, sub_le_self _ windowBump.nonneg⟩
    · simp
  obtain ⟨a0, a1⟩ := e 0
  obtain ⟨b0, b1⟩ := e 1
  constructor <;> unfold windowWidth <;>
    nlinarith [mul_nonneg a0 b0, mul_le_one₀ a1 b0 b1]

theorem windowWidth_add_one (k : Fin n ⊕ Fin m) (t : ℝ) :
    windowWidth ι τ v ε k (t + 1) = windowWidth ι τ v ε k t := by
  simp [windowWidth, coord_add_one]

theorem IsWindows.contDiff_windowWidth (h : IsWindows φ K ι τ v) (k : Fin n ⊕ Fin m) :
    ContDiff ℝ ∞ (windowWidth ι τ v ε k) := by
  have hw : ∀ w, ContDiff ℝ ∞ fun t => windowBump (coord (τ w) (v w) t) := fun w => by
    refine contDiff_iff_contDiffAt.2 fun t => ?_
    by_cases hX : |coord (τ w) (v w) t| ≤ 39 / 10
    · refine ContDiffAt.congr_of_eventuallyEq ?_
        ((h.eventually_coord_eq hX).mono fun s hs => congrArg windowBump hs)
      exact windowBump.contDiff.contDiffAt.comp t
        (((contDiffAt_id.sub contDiffAt_const).sub contDiffAt_const).div_const _)
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_const.eventually_lt (continuous_abs_coord (τ w)).continuousAt
        (show (71 / 20 : ℝ) < |coord (τ w) (v w) t| by linarith [not_le.1 hX])] with s hs
      exact windowBump_of_ge hs.le
  have hi : ∀ w, ContDiff ℝ ∞ fun t =>
      (1 - if ι w = k then windowBump (coord (τ w) (v w) t) else 0 : ℝ) := fun w => by
    split_ifs
    exacts [contDiff_const.sub (hw w), contDiff_const]
  exact contDiff_const.sub (contDiff_const.mul ((hi 0).mul (hi 1)))

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]

/-- An immersion composed with a change of width is an immersion. -/
theorem injective_mfderivWithin_comp_width {D' D : Set (ℝ × ℝ)} {G : ℝ × ℝ → F × ℝ}
    {W : ℝ → ℝ} {p : ℝ × ℝ} (hW : DifferentiableAt ℝ W p.1) (hW0 : W p.1 ≠ 0)
    (hm : MapsTo (fun q : ℝ × ℝ => (q.1, W q.1 * q.2)) D' D) (hu : UniqueDiffWithinAt ℝ D' p)
    (hG : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) thickeningModel G D (p.1, W p.1 * p.2))
    (hinj : Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel G D (p.1, W p.1 * p.2))) :
    Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel
      (fun q => G (q.1, W q.1 * q.2)) D' p) := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => W q.1)
      ((deriv W p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    hW.hasDerivAt.comp_hasFDerivAt p hasFDerivAt_fst
  have hΛ : HasFDerivAt (fun q : ℝ × ℝ => (q.1, W q.1 * q.2))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (W p.1 • ContinuousLinearMap.snd ℝ ℝ ℝ +
        p.2 • (deriv W p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ))) p :=
    hasFDerivAt_fst.prodMk (h1.mul hasFDerivAt_snd)
  have hc := mfderivWithin_comp (I := 𝓘(ℝ, ℝ × ℝ)) p (g := G)
    (f := fun q : ℝ × ℝ => (q.1, W q.1 * q.2)) hG
    hΛ.differentiableAt.mdifferentiableAt.mdifferentiableWithinAt hm hu.uniqueMDiffWithinAt
  rw [mfderivWithin_eq_fderivWithin, hΛ.hasFDerivWithinAt.fderivWithin hu] at hc
  rw [show (fun q : ℝ × ℝ => G (q.1, W q.1 * q.2)) = G ∘ fun q => (q.1, W q.1 * q.2) from rfl, hc]
  set L : ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (W p.1 •
    ContinuousLinearMap.snd ℝ ℝ ℝ + p.2 • (deriv W p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ)) with hL
  have hLinj : Injective L := fun x y hxy => by
    have e1 := congrArg Prod.fst hxy
    have e2 := congrArg Prod.snd hxy
    simp [hL] at e1 e2
    rw [e1] at e2
    exact Prod.ext e1 (mul_left_cancel₀ hW0 (by linarith))
  exact hinj.comp hLinj

variable [IsManifold (𝓡∂ 2) ∞ F] {φ : EuclideanSpace ℝ (Fin 3) → F × ℝ}
  {K : Fin n ⊕ Fin m → ℝ → F × ℝ}

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- A map of a strip which is a strip of the crossing read in a chart is immersed. -/
theorem IsWindows.injective_mfderivWithin_strand (h : IsWindows φ K ι τ v)
    (hsm : ContMDiff (𝓡 3) thickeningModel ∞ φ)
    (hinj : ∀ p, Injective (mfderiv (𝓡 3) thickeningModel φ p)) {G : ℝ × ℝ → F × ℝ} {w : Fin 2}
    {e : ℝ} (he : e ≠ 0) {D : Set (ℝ × ℝ)}
    (hG : ∀ q ∈ D, |coord (τ w) (v w) q.1| ≤ 37 / 10 →
      G q = φ (crossStrip w (coord (τ w) (v w) q.1, e * q.2)))
    {p : ℝ × ℝ} (hp : p ∈ D) (hu : UniqueDiffWithinAt ℝ D p)
    (hX : |coord (τ w) (v w) p.1| < 37 / 10) :
    Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel G D p) := by
  set k : ℝ := (round (p.1 - τ w) : ℝ)
  set q : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun x => crossStrip w ((x.1 - τ w - k) / v w, e * x.2) with hq
  have hev : G =ᶠ[𝓝[D] p] fun x => φ (q x) := by
    filter_upwards [nhdsWithin_le_nhds (continuousAt_fst.eventually
      ((h.eventually_coord_eq (hX.le.trans (by norm_num))).and
        ((continuous_abs_coord (τ w)).continuousAt.eventually_lt continuousAt_const hX))),
      self_mem_nhdsWithin] with x hx hxD
    rw [hG x hxD hx.2.le, hx.1]
  have hqd : DifferentiableAt ℝ q p :=
    ((contDiff_crossStrip w).comp ((((contDiff_fst.sub contDiff_const).sub
      contDiff_const).div_const _).prodMk (contDiff_const.mul contDiff_snd))).differentiable
        (by simp) p
  have hφq := ((hsm.mdifferentiableAt (x := q p) (by simp)).hasMFDerivAt.comp p
    hqd.hasFDerivAt.hasMFDerivAt).hasMFDerivWithinAt (s := D)
  rw [hev.mfderivWithin_eq (hev.self_of_nhdsWithin hp)]
  erw [hφq.mfderivWithin hu.uniqueMDiffWithinAt]
  refine (hinj _).comp ((injective_iff_map_eq_zero _).2 fun u hu0 => ?_)
  have hi : ∀ i : Fin 3, (EuclideanSpace.proj (𝕜 := ℝ) i) (fderiv ℝ q p u) = 0 := fun i => by
    rw [show fderiv ℝ q p u = 0 from hu0, map_zero]
  have h1 : HasFDerivAt (fun x => q x (crossAxis w))
      ((v w)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
    simp only [q, crossStrip_crossAxis, div_eq_inv_mul]
    exact ((hasFDerivAt_fst.sub_const _).sub_const _).const_mul _
  have h2 : HasFDerivAt (fun x => q x (sideAxis w))
      ((4 : ℝ)⁻¹ • (e • ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
    simp only [q, crossStrip_sideAxis, div_eq_inv_mul]
    exact (hasFDerivAt_snd.const_mul e).const_mul _
  have k1 := DFunLike.congr_fun (((EuclideanSpace.proj (𝕜 := ℝ) (crossAxis w)).hasFDerivAt.comp p
    hqd.hasFDerivAt).unique h1) u
  have k2 := DFunLike.congr_fun (((EuclideanSpace.proj (𝕜 := ℝ) (sideAxis w)).hasFDerivAt.comp p
    hqd.hasFDerivAt).unique h2) u
  have j1 : (v w)⁻¹ * (Prod.fst (α := ℝ) (β := ℝ) u) = 0 := k1.symm.trans (hi (crossAxis w))
  have j2 : (4 : ℝ)⁻¹ * (e * Prod.snd (α := ℝ) (β := ℝ) u) = 0 :=
    k2.symm.trans (hi (sideAxis w))
  exact Prod.ext ((mul_eq_zero.1 j1).resolve_left (inv_ne_zero (h.v_ne w)))
    ((mul_eq_zero.1 ((mul_eq_zero.1 j2).resolve_left (by norm_num))).resolve_left he)

end Skein.MarkedBridge
