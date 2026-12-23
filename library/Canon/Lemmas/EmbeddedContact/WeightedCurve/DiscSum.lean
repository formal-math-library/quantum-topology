/-
The intersections of curves with a disc add up.
-/
import Canon.Lemmas.EmbeddedContact.Index.Reparametrisation
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Subsequences

/-!
# Discs that meet a curve in several points

## Main result

* `EmbeddedContact.TendstoCurve.eventually_eq_sum`: for curves that converge to a curve with
  multiplicities, the number of intersections with a disc is the sum over its points on the limit.
-/

open Filter Topology Function Metric Set FarFloer.Taubes
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {X : M → ℝ × Space →L[ℝ] ℝ × Space}
  {m : ℝ × M → ℕ} {Z : ℕ → Set (ℝ × M)} {c : ℕ → (ℂ → ℝ × M) → ℤ} {a : ℕ → ℝ}

/-- The differential of a smaller disc. -/
theorem pairDeriv_add_mul {D : ℂ → ℝ × M} {w z : ℂ} {ρ : ℝ}
    (hD : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) D (w + ρ * z)) (v : ℂ) :
    pairDeriv (fun z : ℂ => D (w + ρ * z)) z v = pairDeriv D (w + ρ * z) (ρ * v) := by
  have h1 : HasFDerivAt (fun z : ℂ => w + ρ * z) ((ρ : ℂ) • ContinuousLinearMap.id ℝ ℂ) z :=
    ((hasFDerivAt_id z).const_mul (ρ : ℂ)).const_add w
  have h2 := (hD.fst.hasMFDerivAt.comp z h1.hasMFDerivAt).mfderiv
  have h3 := (hD.snd.hasMFDerivAt.comp z h1.hasMFDerivAt).mfderiv
  exact Prod.ext (DFunLike.congr_fun h2 v) (DFunLike.congr_fun h3 v)

variable [IsManifold (𝓡 3) ∞ M]

/-- The sign of an intersection with a smaller disc. -/
theorem intersectionSign_add_mul {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    {φ : S → ℝ × M} {s : S} {D : ℂ → ℝ × M} {w : ℂ}
    (hD : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) D w) {ρ : ℝ} (hρ : ρ ≠ 0) :
    intersectionSign α φ (fun z : ℂ => D (w + ρ * z)) s 0 = intersectionSign α φ D s w := by
  obtain ⟨A, hA⟩ := exists_pairDeriv_eq φ s
  obtain ⟨B, hB⟩ := exists_pairDeriv_eq D w
  have h1 := sign_volume_mul (α := α) (φ s).2 A B one_ne_zero (Complex.ofReal_ne_zero.2 hρ)
  simp only [one_mul] at h1
  have h2 : w + ρ * (0 : ℂ) = w := by simp
  have h3 (v : ℂ) := pairDeriv_add_mul (z := 0) (by rwa [h2]) v
  simp only [h2] at h3
  simp only [intersectionSign, h3, hA, hB, mul_one, h1]

/-- **The intersections with a disc** that meets the limit in regular points, across it, add up. -/
theorem TendstoCurve.eventually_eq_sum (hc : ∀ n, IsDiscCount (Z n) (c n))
    (hZ : TendstoCurve α X univ Z c a m) {D : ℂ → ℝ × M}
    (hD : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ D) {F : Finset ℂ} (hF1 : ∀ w ∈ F, ‖w‖ < 1)
    (hF : ∀ z ∈ closedBall (0 : ℂ) 1, m (D z) ≠ 0 ↔ z ∈ F) {φ : ℂ → ℂ → ℝ × M}
    (hφ : ∀ w ∈ F, IsHolomorphicMap X (ball 0 1) (φ w) ∧ φ w 0 = D w ∧
      intersectionSign α (φ w) D 0 w ≠ 0 ∧ ∀ U ∈ 𝓝 (0 : ℂ), ∀ᶠ q in 𝓝 (D w), m q ≠ 0 →
        m q = m (D w) ∧ ∃ z ∈ U, φ w z = q) :
    ∀ᶠ n in atTop, c n (fun z => raise (a n) (D z)) =
      ∑ w ∈ F, intersectionSign α (φ w) D 0 w * m (D w) := by
  have hρ : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ w ∈ F, closedBall w ρ ⊆ ball 0 1 ∧
      ∀ w' ∈ F, w ≠ w' → Disjoint (closedBall w ρ) (closedBall w' ρ) := by
    refine (Finset.eventually_all _).2 fun w hw => ?_
    have h1 := sub_pos.2 (hF1 w hw)
    refine Eventually.and ?_ ((Finset.eventually_all _).2 fun w' hw' => ?_)
    · filter_upwards [Ioo_mem_nhdsGT h1] with ρ hρ
      exact closedBall_subset_ball' (by rw [dist_zero_right]; linarith [hρ.2])
    · by_cases h : w = w'
      · exact .of_forall fun ρ hne => absurd h hne
      · filter_upwards [Ioo_mem_nhdsGT (half_pos (dist_pos.2 h))] with ρ hρ _
        exact closedBall_disjoint_closedBall (by linarith [hρ.2])
  obtain ⟨ρ, hρ, hρ0⟩ := (hρ.and self_mem_nhdsWithin).exists
  have hρ0 : 0 < ρ := hρ0
  have hs (w : ℂ) : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ fun z : ℂ => D (w + ρ * z) :=
    hD.comp (by fun_prop : ContDiff ℝ ∞ fun z : ℂ => w + ρ * z).contMDiff
  have h1 : ∀ᶠ n in atTop, ∀ w ∈ F, c n (fun z => raise (a n) (D (w + ρ * z))) =
      intersectionSign α (φ w) D 0 w * m (D w) := by
    refine (Finset.eventually_all _).2 fun w hw => ?_
    obtain ⟨h2, h3, h4, h5⟩ := hφ w hw
    have h6 := intersectionSign_add_mul (α := α) (φ := φ w) (s := 0)
      (hD.mdifferentiable (by simp) w) hρ0.ne'
    have h7 := hZ.eventually_eq (φ w) (fun z => D (w + ρ * z)) h2 (hs w) (mapsTo_univ _ _)
      (by simp [h3]) (by rwa [h3]) (fun z hz => ?_) (by rwa [h6])
    · rwa [h6, h3] at h7
    · have hz' : w + ρ * z ∈ closedBall w ρ := by
        rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hρ0.le]
        exact mul_le_of_le_one_right hρ0.le (mem_closedBall_zero_iff.1 hz)
      rw [hF _ (ball_subset_closedBall ((hρ w hw).1 hz'))]
      refine ⟨fun h => ?_, fun h => by simpa [h] using hw⟩
      by_contra hne
      refine disjoint_left.1 ((hρ w hw).2 _ h ?_) hz' (mem_closedBall_self hρ0.le)
      simpa [hρ0.ne'] using hne
  have h2 : IsCompact (D '' (closedBall 0 1 \ ⋃ w ∈ F, ball w ρ)) :=
    ((isCompact_closedBall _ _).diff (isOpen_biUnion fun _ _ => isOpen_ball)).image hD.continuous
  have h3 : ∀ᶠ n in atTop, ∀ p ∈ D '' (closedBall 0 1 \ ⋃ w ∈ F, ball w ρ),
      raise (a n) p ∉ Z n := by
    refine hZ.eventually_notMem _ h2 (subset_univ _) ?_
    rintro _ ⟨z, hz, rfl⟩
    by_contra h
    exact hz.2 (mem_biUnion ((hF z hz.1).1 h) (mem_ball_self hρ0))
  filter_upwards [h1, h3] with n h1 h3
  have h4 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      (raise (a n) : ℝ × M → ℝ × M) := by
    have h (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3))
        (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ fun p : ℝ × M => (f p.1, p.2) := by
      have h' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × M => f p.1 :=
        hf.contMDiff.comp contMDiff_fst
      exact h'.prodMk contMDiff_snd
    exact h (fun t => t + a n) (by fun_prop)
  have h5 := h4.comp hD
  rw [(hc n).eq_sum (fun z => raise (a n) (D z)) (F.image fun w => (w, ρ))
    h5 ?_ ?_ fun z hz hZ => ?_]
  · rw [Finset.sum_image fun _ _ _ _ h => (Prod.mk.inj h).1]
    exact Finset.sum_congr rfl h1
  · rw [Finset.forall_mem_image]
    exact fun w hw => ⟨hρ0, (hρ w hw).1⟩
  · rw [Finset.coe_image]
    rintro _ ⟨w, hw, rfl⟩ _ ⟨w', hw', rfl⟩ hne
    exact (hρ w hw).2 w' hw' fun h => hne (h ▸ rfl)
  · by_contra! h
    refine h3 _ ⟨z, ⟨mem_closedBall_zero_iff.2 hz, fun hz' => ?_⟩, rfl⟩ hZ
    obtain ⟨w, hw, hz'⟩ := mem_iUnion₂.1 hz'
    exact h _ (Finset.mem_image_of_mem _ hw) hz'

end EmbeddedContact
