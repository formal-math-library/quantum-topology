/-
The linearised equation along the lines of a collar.
-/
import Canon.InstantonFloer.Closed.Proofs.Casson.LayerStack
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.LayerLinear
import Canon.Lemmas.InstantonFloer.Closed.HessianLinear
import Canon.Lemmas.Manifold.BallChart

/-!
# Uniqueness along the lines of a collar

Outside the layers the linearised equation carries a form without component along the lines of a
collar parallel along them; across a layer `IsLayer.eq_zero_of_linearised` does the same.  Since
within a short interval of heights at most one layer of a stack is met, a solution vanishing on
one level of the collar vanishes on all.

## Main results

* `FarTopology.InstantonClosed.Casson.CollarLayers.eq_zero_of_linearised`: uniqueness.
-/

noncomputable section

open InstantonFloer.Closed MeasureTheory Metric Set Filter
open scoped Manifold ContDiff Quaternion Topology

namespace FarTopology.InstantonClosed.Casson

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} {A b : Form M}

/-- The pull-back is homogeneous in the vector. -/
theorem layerPullback_smul {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] (φ : P → M)
    (t v : P) (r : ℝ) : layerPullback e φ A t (r • v) = r • layerPullback e φ A t v := by
  have h := layerPullback_add_smul (e := e) (φ := φ) (A := A) t 0 v r
  have h0 := layerPullback_add_smul (e := e) (φ := φ) (A := A) t 0 0 1
  simp only [one_smul, add_zero] at h0
  rwa [zero_add, left_eq_add.1 h0, zero_add] at h

/-- The value on a line run at a constant speed is that on the line times the speed. -/
theorem alongCurve_comp_affine {q : ℝ → M} (hq : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ q) (d r σ : ℝ) :
    alongCurve e A (fun σ => q (d + r * σ)) σ = r • alongCurve e A q (d + r * σ) := by
  refine (alongCurve_comp (c := fun σ => d + r * σ) hq
    (((hasDerivAt_id σ).const_mul r).const_add d)).trans ?_
  rw [← smul_eq_mul r (1 : ℝ), layerPullback_smul q _ (1 : ℝ) r]
  rfl

variable {g : ℕ} {o' : Manifold.Orientation (𝓡 3) M} (C : CollarLayers o' g)

/-- The lines of a collar are smooth. -/
theorem CollarLayers.contMDiff_line (p : C.surface) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun σ => C.collar (p, σ) :=
  C.isLocalDiffeomorph.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)

variable (hA : IsConnection A) (hb : IsConnection b) {J : Set ℝ} (hJ : IsOpen J)
  (hline : ∀ p, ∀ σ ∈ J, alongCurve e b (fun σ => C.collar (p, σ)) σ = 0)
include hA hb hJ hline

/-- Off the layers a form without component along the lines which solves the linearised equation
and vanishes at one height of a line vanishes along it. -/
theorem CollarLayers.eq_zero_of_starCovCurl (p : C.surface) {l h c : ℝ} (hIJ : Icc l h ⊆ J)
    (hc : c ∈ Icc l h) (heq : ∀ σ ∈ Icc l h, ∀ a, starCovCurl e A b a (C.collar (p, σ)) = 0)
    (hzero : ∀ a, b a (C.collar (p, c)) = 0) {σ : ℝ} (hσ : σ ∈ Icc l h) (a : Fin 3) :
    b a (C.collar (p, σ)) = 0 := by
  obtain ⟨κ, hκ, -, hκ0⟩ := Manifold.exists_ballChart (E := EuclideanSpace ℝ (Fin 2)) p
  set ψ : ℝ × EuclideanSpace ℝ (Fin 2) → M := fun t => C.collar (κ t.2, t.1)
  have hψ : IsLocalDiffeomorph 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ ψ := fun t => by
    have hid : IsLocalDiffeomorph 𝓘(ℝ) 𝓘(ℝ) ∞ (id : ℝ → ℝ) :=
      (Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph
    let sw : (ℝ × EuclideanSpace ℝ (Fin 2)) ≃ₘ^∞⟮𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)),
        (𝓡 2).prod 𝓘(ℝ)⟯ (EuclideanSpace ℝ (Fin 2) × ℝ) :=
      { toFun := fun t => (t.2, t.1)
        invFun := fun t => (t.2, t.1)
        left_inv := fun t => rfl
        right_inv := fun t => rfl
        contMDiff_toFun := contDiff_snd.contMDiff.prodMk contDiff_fst.contMDiff
        contMDiff_invFun := contMDiff_snd.prodMk_space contMDiff_fst }
    exact IsLocalDiffeomorphAt.comp (𝓡 3) M
      (IsLocalDiffeomorphAt.comp ((𝓡 2).prod 𝓘(ℝ)) (C.surface × ℝ)
        (sw.isLocalDiffeomorph t) ((hκ.prodMap hid) _))
      (C.isLocalDiffeomorph _)
  have hz : ∀ σ, ψ (σ, 0) = C.collar (p, σ) := fun σ => by simp only [ψ, hκ0]
  have hv : ∀ t, t.1 ∈ J → layerPullback e ψ b t (layerVec 0) = 0 := fun t ht => by
    have hd : HasDerivAt (fun σ : ℝ => (σ, t.2)) (layerVec 0) t.1 :=
      HasDerivAt.prodMk (hasDerivAt_id t.1) (hasDerivAt_const t.1 t.2)
    exact (alongCurve_comp hψ.contMDiff hd).symm.trans (hline (κ t.2) t.1 ht)
  rw [← hz]
  refine eq_zero_of_layerPullback (layerJacobian_ne_zero e hψ _) (fun i => ?_) a
  refine eq_zero_of_parallel (α := fun r => layerPullback e ψ A (r, 0) (layerVec 0))
    (β := fun r => layerPullback e ψ b (r, 0) (layerVec i)) (l := l) (h := h)
    (fun r => re_layerPullback hA _ _) (fun r hr => ?_) hc ?_ hσ
  · have hd := (((contDiff_layerPullback (e := e) hψ.contMDiff hb (layerVec i)).differentiable
      (by simp)) (r, 0)).hasFDerivAt.comp_hasDerivAt (f := fun r : ℝ => (r, (0 : EuclideanSpace ℝ
        (Fin 2)))) r (HasDerivAt.prodMk (hasDerivAt_id r) (hasDerivAt_const r 0))
    have h2 : layerLinearCurvature e ψ A b (r, 0) (layerVec 0) (layerVec i) = 0 := by
      rw [layerLinearCurvature_eq hψ.contMDiff hA hb]
      exact Finset.sum_eq_zero fun k _ => by rw [hz, heq r hr k, smul_zero]
    have hv' : ∀ᶠ t in 𝓝 ((r, 0) : ℝ × EuclideanSpace ℝ (Fin 2)),
        layerPullback e ψ b t (layerVec 0) = 0 := by
      filter_upwards [continuousAt_fst.preimage_mem_nhds (hJ.mem_nhds (hIJ hr))] with t ht
        using hv t ht
    rw [layerLinearCurvature, Filter.EventuallyEq.fderiv_eq (f := fun _ => (0 : ℍ[ℝ])) hv',
      hv'.self_of_nhds] at h2
    refine (hd.congr_deriv (eq_neg_of_add_eq_zero_left ?_)).hasDerivWithinAt
    simpa [Ring.lie_def, layerVec] using h2
  · simp [layerPullback, hz, hzero]

variable [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] {N : ℕ}
  (T : Fin N → SU2Rep.TwistCurve g) (s : Fin N → ℝ) {ν : Fin N → Form M → Form M}
  (hν : ∀ k B, IsConnection B →
    IsGradient e ((C.isLayer_layerMap e (T k) (layerHeight k)).datum.eval e) B (ν k B))
include hν

/-- Within an interval of heights of length at most one half, which meets one layer at most, a
solution vanishing on one level vanishes. -/
theorem CollarLayers.eq_zero_of_linearised_short {l h c : ℝ} (hlh : h ≤ l + 1 / 2)
    (hIJ : Icc l h ⊆ J)
    (hc : c ∈ Icc l h)
    (heq : ∀ p, ∀ σ ∈ Icc l h, ∀ a, starCovCurl e A b a (C.collar (p, σ)) +
      ∑ k, s k • derivAlong (ν k) 1 A b a (C.collar (p, σ)) = 0)
    (hzero : ∀ p a, b a (C.collar (p, c)) = 0) (p : C.surface) {σ : ℝ} (hσ : σ ∈ Icc l h)
    (a : Fin 3) : b a (C.collar (p, σ)) = 0 := by
  -- a gradient only moves within the heights and over the band of its layer
  have hoff : ∀ k q τ, (∀ t, C.layerMap e (T k) (layerHeight k) t = C.collar (q, τ) →
      1 / 2 < ‖t.2‖) → ∀ a', derivAlong (ν k) 1 A b a' (C.collar (q, τ)) = 0 :=
    fun k q τ hk a' => IsLayer.derivAlong_gradient_eq_zero (hν k) hA hb
      (fun ⟨t, ⟨_, ht⟩, hx⟩ => (hk t hx).not_ge (mem_closedBall_zero_iff.1 ht)) a'
  have hfar : ∀ (k : Fin N) q τ, 1 / 2 < |τ - layerHeight k| → ∀ a',
      derivAlong (ν k) 1 A b a' (C.collar (q, τ)) = 0 := fun k q τ hk =>
    hoff k q τ fun t ht => by
    by_contra h'
    obtain ⟨q', h₁, hx, hh⟩ := C.exists_height_of_mem e (T k) (layerHeight k)
      ⟨t, ⟨trivial, mem_closedBall_zero_iff.2 (not_lt.1 h')⟩, rfl⟩
    rw [ht] at hx
    obtain ⟨-, rfl⟩ := Prod.ext_iff.1 (C.injective hx)
    exact absurd hk (not_lt.2 (abs_le.2 ⟨by linarith [hh.1], by linarith [hh.2]⟩))
  by_cases hk : ∃ k : Fin N, ∃ τ ∈ Icc l h, |τ - layerHeight k| ≤ 1 / 2
  · obtain ⟨k, τ₀, hτ₀, hk⟩ := hk
    have hone : ∀ q τ a', τ ∈ Icc l h →
        ∑ j, s j • derivAlong (ν j) 1 A b a' (C.collar (q, τ)) =
          s k • derivAlong (ν k) 1 A b a' (C.collar (q, τ)) := fun q τ a' hτ =>
      Finset.sum_eq_single k (fun j _ hj => by
        rw [hfar j q τ ?_ a', smul_zero]
        by_contra h'
        have h2 := two_le_abs_layerHeight_sub (fun hh => hj (Fin.ext hh))
        have h3 := abs_le.1 (not_lt.1 h')
        have h4 := abs_le.1 hk
        have : |layerHeight j - layerHeight k| < 2 := abs_lt.2
          ⟨by linarith [hτ.1, hτ.2, hτ₀.1, hτ₀.2], by linarith [hτ.1, hτ.2, hτ₀.1, hτ₀.2]⟩
        linarith) (by simp)
    by_cases hp : p ∈ range fun x : ℝ × ℝ => (C.band (T k)).band x
    · obtain ⟨⟨x, u⟩, rfl⟩ := hp
      set φ := C.layerMap e (T k) (layerHeight k)
      set sg := C.bandSign e (T k)
      have hsg : sg * sg = 1 := C.bandSign_mul_self e (T k)
      set L := min (sg * (l - layerHeight k)) (sg * (h - layerHeight k))
      set H := max (sg * (l - layerHeight k)) (sg * (h - layerHeight k))
      have hmem : ∀ v, v ∈ Icc L H ↔ layerHeight k + sg * v ∈ Icc l h := fun v => by
        have hlh' : l ≤ h := hc.1.trans hc.2
        rcases mul_self_eq_one_iff.1 hsg with h1 | h1 <;>
          · simp only [L, H, h1, mem_Icc, min_le_iff, le_max_iff]
            constructor
            · rintro ⟨h2 | h2, h3 | h3⟩ <;> constructor <;> linarith
            · rintro ⟨h2, h3⟩
              constructor <;> first | exact Or.inl (by linarith) | exact Or.inr (by linarith)
      have hinv : ∀ τ, layerHeight k + sg * (sg * (τ - layerHeight k)) = τ := fun τ => by
        rw [← mul_assoc, hsg]
        ring
      have hcL : sg * (c - layerHeight k) ∈ Icc L H := (hmem _).2 (by rwa [hinv])
      have hkey := IsLayer.eq_zero_of_linearised
        (hφ := C.isLayer_layerMap e (T k) (layerHeight k)) (hν k) hA hb
        (fun t t' ht => (C.injective_layerMap e (T k) _ ht).1)
        (fun t => layerJacobian_ne_zero e (C.isLocalDiffeomorph_layerMap e (T k) _) t) (s k)
        hcL (fun t => ?_) (fun t ht a' => ?_) (fun t ht a' => ?_)
        (t := (x, !₂[u, sg * (σ - layerHeight k)]))
        (show _ ∈ Icc L H from (hmem _).2 (by simpa [hinv] using hσ)) a
      · rw [C.layerMap_eq] at hkey
        simpa [sg, hinv] using hkey
      · intro ht0
        have hop : ∀ᶠ t in 𝓝 t, layerHeight k + sg * t.2 1 ∈ J :=
          (by fun_prop : Continuous fun t : ℝ × EuclideanSpace ℝ (Fin 2) =>
            layerHeight k + sg * t.2 1).continuousAt.preimage_mem_nhds
            (hJ.mem_nhds (hIJ ((hmem _).1 ht0)))
        filter_upwards [hop] with t hJt
        have hd : HasDerivAt (fun v : ℝ => (t.1, t.2 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
            v • EuclideanSpace.single (1 : Fin 2) 1)) (layerVec 2) (t.2 1) :=
          HasDerivAt.prodMk (hasDerivAt_const _ t.1)
            ((((hasDerivAt_id _).smul_const _).const_add _).congr_deriv (one_smul ℝ _))
        have ht : (t.1, t.2 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
            t.2 1 • EuclideanSpace.single (1 : Fin 2) 1) = t := by
          refine Prod.ext rfl ?_
          ext j
          fin_cases j <;> simp
        have h1 := alongCurve_comp (e := e) (A := b)
          (C.isLayer_layerMap e (T k) (layerHeight k)).contMDiff hd
        rw [ht] at h1
        rw [← h1, show φ ∘ (fun v : ℝ => (t.1, t.2 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
            v • EuclideanSpace.single (1 : Fin 2) 1)) = fun v =>
            C.collar ((C.band (T k)).band (t.1, t.2 0), layerHeight k + sg * v) from
          funext fun v => by simp [φ, sg, C.layerMap_eq],
          alongCurve_comp_affine (C.contMDiff_line _), hline _ _ hJt, smul_zero]
      · rw [C.layerMap_eq]
        have h1 := heq ((C.band (T k)).band (t.1, t.2 0)) _ ((hmem _).1 ht) a'
        rwa [hone _ _ _ ((hmem _).1 ht)] at h1
      · rw [C.layerMap_eq, ht, hinv]
        exact hzero _ a'
    · refine C.eq_zero_of_starCovCurl hA hb hJ hline p hIJ hc (fun τ hτ a' => ?_) (hzero p) hσ a
      have h1 := heq p τ hτ a'
      rwa [hone p τ a' hτ, hoff k p τ (fun t ht => absurd ⟨(t.1, t.2 0), ?_⟩ hp) a', smul_zero,
        add_zero] at h1
      rw [C.layerMap_eq] at ht
      exact congrArg Prod.fst (C.injective ht)
  · refine C.eq_zero_of_starCovCurl hA hb hJ hline p hIJ hc (fun τ hτ a' => ?_) (hzero p) hσ a
    have h1 := heq p τ hτ a'
    rwa [Finset.sum_eq_zero fun j _ => by
      rw [hfar j p τ (not_le.1 fun h' => hk ⟨j, τ, hτ, h'⟩) a', smul_zero], add_zero] at h1

/-- **Uniqueness along a collar**: a solution of the linearised equation of a stack of layers
without component along the lines which vanishes at one level vanishes at every level. -/
theorem CollarLayers.eq_zero_of_linearised {l h c : ℝ} (hIJ : Icc l h ⊆ J)
    (hc : c ∈ Icc l h)
    (heq : ∀ p, ∀ σ ∈ Icc l h, ∀ a, starCovCurl e A b a (C.collar (p, σ)) +
      ∑ k, s k • derivAlong (ν k) 1 A b a (C.collar (p, σ)) = 0)
    (hzero : ∀ p a, b a (C.collar (p, c)) = 0) (p : C.surface) {σ : ℝ} (hσ : σ ∈ Icc l h)
    (a : Fin 3) : b a (C.collar (p, σ)) = 0 := by
  suffices H : ∀ n : ℕ, ∀ τ ∈ Icc l h, |τ - c| ≤ n / 2 → ∀ q a', b a' (C.collar (q, τ)) = 0 by
    obtain ⟨n, hn⟩ := exists_nat_ge (2 * |σ - c|)
    exact H n σ hσ (by linarith) p a
  intro n
  induction n with
  | zero =>
    intro τ _ hτ
    rw [Nat.cast_zero, zero_div, abs_nonpos_iff, sub_eq_zero] at hτ
    exact hτ ▸ hzero
  | succ n ih =>
    intro τ hτ hd q a'
    rw [Nat.cast_succ, add_div] at hd
    rcases le_total c τ with h1 | h1
    · refine C.eq_zero_of_linearised_short hA hb hJ hline T s hν
        (l := max c (τ - 1 / 2)) (h := τ) (c := max c (τ - 1 / 2))
        (by linarith [le_max_right c (τ - 1 / 2)])
        (fun r hr => hIJ ⟨hc.1.trans ((le_max_left _ _).trans hr.1), hr.2.trans hτ.2⟩)
        ⟨le_rfl, max_le h1 (by linarith)⟩
        (fun q' r hr => heq q' r ⟨hc.1.trans ((le_max_left _ _).trans hr.1), hr.2.trans hτ.2⟩)
        (ih _ ⟨hc.1.trans (le_max_left _ _), (max_le h1 (by linarith)).trans hτ.2⟩ ?_) q
        ⟨max_le h1 (by linarith), le_rfl⟩ a'
      rw [abs_of_nonneg (sub_nonneg.2 (le_max_left _ _))]
      rw [abs_of_nonneg (sub_nonneg.2 h1)] at hd
      rcases max_cases c (τ - 1 / 2) with ⟨h2, -⟩ | ⟨h2, -⟩ <;>
        linarith [Nat.cast_nonneg (α := ℝ) n]
    · refine C.eq_zero_of_linearised_short hA hb hJ hline T s hν
        (l := τ) (h := min c (τ + 1 / 2)) (c := min c (τ + 1 / 2))
        (min_le_right _ _)
        (fun r hr => hIJ ⟨hτ.1.trans hr.1, hr.2.trans ((min_le_left _ _).trans hc.2)⟩)
        ⟨le_min h1 (by linarith), le_rfl⟩
        (fun q' r hr => heq q' r ⟨hτ.1.trans hr.1, hr.2.trans ((min_le_left _ _).trans hc.2)⟩)
        (ih _ ⟨hτ.1.trans (le_min h1 (by linarith)), (min_le_left _ _).trans hc.2⟩ ?_) q
        ⟨le_rfl, le_min h1 (by linarith)⟩ a'
      rw [abs_of_nonpos (sub_nonpos.2 (min_le_left _ _))]
      rw [abs_of_nonpos (sub_nonpos.2 h1)] at hd
      rcases min_cases c (τ + 1 / 2) with ⟨h2, -⟩ | ⟨h2, -⟩ <;>
        linarith [Nat.cast_nonneg (α := ℝ) n]

end FarTopology.InstantonClosed.Casson

end
