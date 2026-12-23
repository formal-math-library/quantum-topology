import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.PantsPieces.Chart

/-!
# Moving a disc onto a round disc

In a connected open set of an oriented surface an isotopy inside it carries a given closed disc and
its centre onto a round disc of an embedded plane and its centre. Two increasing reparametrisations
of the line with bounded range are recorded for writing windows.

## Main results

* `Canon.exists_moveDisc`: the isotopy.
* `Canon.boundedStretch`: an increasing bijection of the line onto a bounded interval fixing
  `±1/2`.
-/

noncomputable section

open Set Function Filter Topology Metric Module
open scoped Manifold ContDiff Pointwise

namespace Canon

/-- The increasing bijection of the line onto `(-k, k)` that fixes `±1/2`, for `1/2 < k`. -/
def boundedStretch (k x : ℝ) : ℝ := k * x / √(x ^ 2 + (k ^ 2 - 1 / 4))

section boundedStretch

variable {k : ℝ} (hk : 1 / 2 < k)

include hk

/-- The radicand is positive. -/
private theorem stretch_radicand_pos (x : ℝ) : 0 < x ^ 2 + (k ^ 2 - 1 / 4) := by
  nlinarith [sq_nonneg x, mul_pos (sub_pos.2 hk) (show (0 : ℝ) < k + 1 / 2 by linarith)]

/-- The stretch is smooth. -/
theorem contDiff_boundedStretch : ContDiff ℝ ∞ (boundedStretch k) :=
  (contDiff_const.mul contDiff_id).div
    (((contDiff_id.pow 2).add contDiff_const).sqrt fun x => (stretch_radicand_pos hk x).ne')
    fun x => (Real.sqrt_pos.2 (stretch_radicand_pos hk x)).ne'

/-- The derivative of the stretch is positive. -/
theorem deriv_boundedStretch_pos (x : ℝ) : 0 < deriv (boundedStretch k) x := by
  have hp := stretch_radicand_pos hk x
  have hs := Real.sqrt_pos.2 hp
  have hc : 0 < k ^ 2 - 1 / 4 := by
    nlinarith [mul_pos (sub_pos.2 hk) (show (0 : ℝ) < k + 1 / 2 by linarith)]
  have h : HasDerivAt (boundedStretch k)
      (k * (k ^ 2 - 1 / 4) / √(x ^ 2 + (k ^ 2 - 1 / 4)) ^ 3) x := by
    refine (((hasDerivAt_id' x).const_mul k).div
      (((hasDerivAt_pow 2 x).add_const (k ^ 2 - 1 / 4)).sqrt hp.ne') hs.ne').congr_deriv ?_
    have h2 := Real.sq_sqrt hp.le
    generalize √(x ^ 2 + (k ^ 2 - 1 / 4)) = S at hs h2 ⊢
    generalize hC : k ^ 2 - 1 / 4 = Q at h2 ⊢
    field_simp
    push_cast
    ring_nf
    linear_combination 2 * h2
  rw [h.deriv]
  exact div_pos (mul_pos (by linarith) hc) (by positivity)

/-- The stretch is strictly increasing. -/
theorem strictMono_boundedStretch : StrictMono (boundedStretch k) :=
  strictMono_of_deriv_pos (deriv_boundedStretch_pos hk)

/-- The stretch takes its values in `(-k, k)`. -/
theorem abs_boundedStretch_lt (x : ℝ) : |boundedStretch k x| < k := by
  have hs := Real.sqrt_pos.2 (stretch_radicand_pos hk x)
  rw [boundedStretch, abs_div, abs_mul, abs_of_pos hs, abs_of_pos (show 0 < k by linarith),
    div_lt_iff₀ hs]
  refine mul_lt_mul_of_pos_left ?_ (by linarith)
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (sq_nonneg x)
    (by nlinarith [mul_pos (sub_pos.2 hk) (show (0 : ℝ) < k + 1 / 2 by linarith)])

/-- The stretch fixes `1/2`. -/
theorem boundedStretch_half : boundedStretch k (1 / 2) = 1 / 2 := by
  rw [boundedStretch, show (1 / 2 : ℝ) ^ 2 + (k ^ 2 - 1 / 4) = k ^ 2 by ring,
    Real.sqrt_sq (by linarith)]
  field_simp

/-- The stretch fixes `-1/2`. -/
theorem boundedStretch_neg_half : boundedStretch k (-(1 / 2)) = -(1 / 2) := by
  rw [boundedStretch, show (-(1 / 2) : ℝ) ^ 2 + (k ^ 2 - 1 / 4) = k ^ 2 by ring,
    Real.sqrt_sq (by linarith)]
  field_simp

end boundedStretch

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]

/-- A disc of a connected open set is carried with its centre onto a round disc of an embedded
plane and its centre by an isotopy inside the set. -/
theorem exists_moveDisc (o : ManifoldOrientation (𝓡 2) M) {W : Set M} (hW : IsOpen W)
    (hWc : IsPreconnected W) {c : EuclideanSpace ℝ (Fin 2) → M}
    (hc : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ c) (hci : Injective c) (hcW : range c ⊆ W)
    {g : EuclideanSpace ℝ (Fin 2) → M} (hg : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ g)
    (hgi : Injective g) (q : EuclideanSpace ℝ (Fin 2)) {R r : ℝ} (hR : 0 < R) (hRr : R < r)
    (hgW : g '' ball q r ⊆ W) :
    ∃ Ψ : M ≃ₘ⟮𝓡 2, 𝓡 2⟯ M, (∀ x, x ∉ W → Ψ x = x) ∧ MapsTo Ψ W W ∧
      Ψ (c 0) = g q ∧ Ψ '' (c '' closedBall 0 1) = g '' closedBall q R ∧
      Ψ '' (c '' sphere 0 1) = g '' sphere q R := by
  have hc0 : c 0 ∈ W := hcW ⟨0, rfl⟩
  have hq : g q ∈ W := hgW ⟨q, mem_ball_self (hR.trans hRr), rfl⟩
  obtain ⟨Φ₁, hΦ₁, hΦ₁c⟩ := exists_isIsotopicToIdIn_apply_eq (n := 2) hW hWc hc0 hq
  obtain ⟨φ₁, hφ₁⟩ := hΦ₁.exists_diffeomorph
  have hc₁ : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (⇑φ₁ ∘ c) 0 :=
    (hc 0).comp (g := ⇑φ₁) (hg := φ₁.isLocalDiffeomorph _)
  obtain ⟨Φ₂, δ, hδ, hΦ₂, hΦ₂b, hΦ₂s⟩ := exists_roundDisc o hg hgi q hR hRr hc₁
    (show (⇑φ₁ ∘ c) 0 = g q by rw [comp_apply, hφ₁, hΦ₁c]) (zero_lt_one' ℝ)
  -- the disc is shrunk to the small radius
  obtain ⟨L, hL, hLe⟩ := LocalDiffeotopy.mem_extendableMaps_of_det_pos
    (A := δ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) (by
      rw [show (δ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).toLinearMap =
        δ • LinearMap.id from rfl,
        LinearMap.det_smul, LinearMap.det_id, mul_one]
      exact pow_pos hδ.1 _) 1
  have hLΨ := isIsotopicToIdIn_extendById_of_supported hc hci hcW hL
  have hΦ₂W := hΦ₂.mono hgW
  -- the centre is put at the centre
  have hL0 : extendById c L (c 0) = c 0 := by
    rw [extendById_apply hci, hLe 0 (mem_closedBall_self zero_le_one), map_zero]
  set p := Φ₂ (φ₁ (c 0))
  have hp : p ∈ g '' ball q R := by
    have h1 : p ∈ Φ₂ '' ((⇑φ₁ ∘ c) '' closedBall 0 δ) :=
      ⟨_, ⟨0, mem_closedBall_self hδ.1.le, rfl⟩, rfl⟩
    have h2 : p ∉ Φ₂ '' ((⇑φ₁ ∘ c) '' sphere 0 δ) := by
      rw [hΦ₂.bijective.1.mem_set_image]
      rintro ⟨v, hv, hvc⟩
      obtain rfl : v = 0 := hci (φ₁.injective hvc)
      rw [mem_sphere_zero_iff_norm, norm_zero] at hv
      exact hδ.1.ne hv
    rw [hΦ₂b] at h1
    rw [hΦ₂s, ← ball_union_sphere, image_union] at *
    exact h1.resolve_right h2
  obtain ⟨Φ₃, hΦ₃, hΦ₃p⟩ := exists_isIsotopicToIdIn_apply_eq (n := 2) (hg.isOpenMap _ isOpen_ball)
    ((convex_ball q R).isPreconnected.image g hg.contMDiff.continuous.continuousOn) hp
    ⟨q, mem_ball_self hR, rfl⟩
  have hΦ₃W := hΦ₃.mono ((image_mono (ball_subset_ball hRr.le)).trans hgW)
  have hall := hΦ₃W.comp (hΦ₂W.comp (hΦ₁.comp hLΨ))
  obtain ⟨Ψ, hΨ⟩ := hall.exists_diffeomorph
  refine ⟨Ψ, fun x hx => ?_, ?_, ?_, ?_, ?_⟩
  · rw [hΨ]
    exact hall.apply_of_notMem hx
  · rw [hΨ]
    exact hall.mapsTo
  · rw [hΨ]
    simp only [comp_apply, hL0]
    rw [show Φ₁ (c 0) = φ₁ (c 0) by rw [hφ₁]]
    exact hΦ₃p
  all_goals
    have hshrink : ∀ s ⊆ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
        extendById c L '' (c '' s) = c '' (δ • s) := fun s hs => by
      rw [← image_smul, image_image, image_image]
      exact image_congr fun x hx => by rw [extendById_apply hci, hLe x (hs hx)]; rfl
    have hfix : ∀ s ⊇ g '' sphere q R, s ⊆ g '' closedBall q R → (g '' ball q R ⊆ s ∨
        Disjoint (g '' ball q R) s) → Φ₃ '' s = s := fun s _ _ hs => by
      have hmap : MapsTo Φ₃ s s := fun x hx => by
        by_cases hxb : x ∈ g '' ball q R
        · rcases hs with hs | hs
          · exact hs (hΦ₃.mapsTo hxb)
          · exact absurd hx (disjoint_left.1 hs hxb)
        · rwa [hΦ₃.apply_of_notMem hxb]
      refine Subset.antisymm hmap.image_subset fun x hx => ?_
      obtain ⟨y, rfl⟩ := hΦ₃.bijective.2 x
      refine ⟨y, ?_, rfl⟩
      by_cases hyb : y ∈ g '' ball q R
      · rcases hs with hs | hs
        · exact hs hyb
        · exact absurd hx (disjoint_left.1 hs (hΦ₃.mapsTo hyb))
      · rwa [hΦ₃.apply_of_notMem hyb] at hx
    rw [hΨ, image_comp, image_comp, image_comp]
  · rw [hshrink _ subset_rfl, smul_closedBall' hδ.1.ne', smul_zero, Real.norm_of_nonneg hδ.1.le,
      mul_one, ← hφ₁, ← image_comp (⇑φ₁) c, hΦ₂b]
    exact hfix _ (image_mono sphere_subset_closedBall) subset_rfl
      (.inl (image_mono ball_subset_closedBall))
  · rw [hshrink _ sphere_subset_closedBall, smul_sphere' hδ.1.ne', smul_zero,
      Real.norm_of_nonneg hδ.1.le, mul_one, ← hφ₁, ← image_comp (⇑φ₁) c, hΦ₂s]
    exact hfix _ subset_rfl (image_mono sphere_subset_closedBall)
      (.inr ((disjoint_image_iff hgi).2 sphere_disjoint_ball.symm))

end Canon

end
