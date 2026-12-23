/-
The intersections of curves with a fixed surface pass to the limit.
-/
import Canon.Lemmas.EmbeddedContact.Index.AffineParameter
import Canon.Lemmas.EmbeddedContact.Index.Pieces
import Canon.Lemmas.EmbeddedContact.WeightedCurve.SimplePoints

/-!
# Intersections of a limit of curves with a fixed surface

## Main results

* `EmbeddedContact.IsResolution.eventually_sum_eq`: if a surface meets the limit only in simple
  points, across it, then it has as many intersections with the curves, with multiplicities, as with
  the limit.
-/

open Filter Function Manifold3 Metric Set Topology FarFloer.Taubes
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X : M → ℝ × Space →L[ℝ] ℝ × Space} {o : Manifold.Orientation (𝓡 3) M}
  {ψ : (x : M) → TangentSpace (𝓡 3) x} {U : Set ℂ} {g : ℂ → ℝ × M}

omit [IsManifold (𝓡 3) ∞ M] in
/-- A small disc in a surface is the restriction of a smooth map of the plane. -/
theorem exists_contMDiff_eq_add_mul (hg : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ g U) {w : ℂ}
    {ρ : ℝ} (hρ : 0 < ρ) (hU : ball w (2 * ρ) ⊆ U) : ∃ D : ℂ → ℝ × M,
      ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ D ∧ ∀ z, ‖z‖ ≤ 1 → D z = g (w + ρ * z) := by
  let β : ContDiffBump (0 : ℂ) := ⟨1, 2, one_pos, one_lt_two⟩
  have h1 (z : ℂ) : ‖β z • z‖ < 2 := by
    rcases lt_or_ge ‖z‖ 2 with h | h
    · rw [norm_smul, Real.norm_of_nonneg β.nonneg]
      exact (mul_le_of_le_one_left (norm_nonneg z) β.le_one).trans_lt h
    · rw [β.zero_of_le_dist (by rwa [dist_zero_right]), zero_smul, norm_zero]
      exact two_pos
  refine ⟨fun z => g (w + ρ * (β z • z)), contMDiffOn_univ.1 (hg.comp (contMDiffOn_univ.2
    (ContDiff.contMDiff ?_)) fun z _ => hU ?_), fun z hz => ?_⟩
  · exact contDiff_const.add (contDiff_const.mul (β.contDiff.smul contDiff_id))
  · rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hρ.le, mul_comm]
    exact mul_lt_mul_of_pos_right (h1 z) hρ
  · show g (w + ρ * (β z • z)) = g (w + ρ * z)
    rw [β.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hz), one_smul]

variable {C O : Set ℂ}

/-- A surface meets others in finitely many points, if it does so in simple points, across them. -/
theorem finite_setOf_fibre_nonempty [T2Space M] (hα : IsContactForm o α) {K : Type*} [Finite K]
    {v : K → Parametrisation M} (hv : ∀ k, IsFramedSurface α ψ (v k)) (hU : IsOpen U)
    (hg : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ g U) (hC : IsCompact C) (hCU : C ⊆ U)
    (hs : ∀ w ∈ C, (fibre v (g w)).Subsingleton)
    (htr : ∀ k, TransverseOn α (v k).map g ((v k).interior ×ˢ C)) :
    {w ∈ C | (fibre v (g w)).Nonempty}.Finite := by
  have h1 : {w | ¬(fibre v (g w)).Nonempty} ∈ codiscreteWithin C := by
    refine mem_codiscreteWithin.2 fun w hw => disjoint_principal_right.2 ?_
    have hgw : ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ g w :=
      hg.contMDiffAt (hU.mem_nhds (hCU hw))
    rcases (fibre v (g w)).eq_empty_or_nonempty with h1 | ⟨⟨k, z⟩, h1⟩
    · have h2 : ∅ ∈ 𝓝ˢ (fibre v (g w)) := by simp [h1]
      filter_upwards [nhdsWithin_le_nhds (hgw.continuousAt.eventually
        (eventually_fibre_subset hα hv h2))] with w' hw'
      exact fun h => h.2 (not_nonempty_iff_eq_empty.2 (subset_empty_iff.1 hw'))
    · obtain ⟨-, -, _, hvs, -⟩ := hv k
      obtain ⟨O, hO, N, hN, h2⟩ := mem_nhds_prod_iff.1
        (eventually_eq_of_intersectionSign_ne_zero hα (r := (z, w))
          ((hvs.contMDiffAt ((v k).isOpen_interior.mem_nhds h1.1)).of_le (by simp))
          (hgw.of_le (by simp)) h1.2 (htr k (z, w) ⟨h1.1, hw⟩ h1.2))
      have h3 : Sigma.mk k '' O ∈ 𝓝ˢ (fibre v (g w)) := by
        rw [(hs w hw).eq_singleton_of_mem h1, nhdsSet_singleton]
        exact isOpenMap_sigmaMk.image_mem_nhds hO
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hN, nhdsWithin_le_nhds
        (hgw.continuousAt.eventually (eventually_fibre_subset hα hv h3))] with w' hne hw'N hw' h
      obtain ⟨r, hr⟩ := not_not.1 h.2
      obtain ⟨z', hz', rfl⟩ := hw' hr
      exact hne (congrArg Prod.snd (h2 (mk_mem_prod hz' hw'N) hr.2))
  exact (hC.finite_sdiff_of_mem_codiscreteWithin h1).subset fun w hw => ⟨hw.1, fun h => h hw.2⟩

variable {p m : Set M →₀ ℕ} {𝒞 : Set (ℝ × M) →₀ ℕ} {v : ↥𝒞.support → Parametrisation M}
  {Z : ℕ → Set (ℝ × M)} {c : ℕ → (ℂ → ℝ × M) → ℤ} {a : ℕ → ℝ} {K : ℕ → Type*} [∀ n, Fintype (K n)]
  {u : ∀ n, K n → Parametrisation M} {d : ∀ n, K n → ℕ} {ψ' : (x : M) → TangentSpace (𝓡 3) x}
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}

/-- **Numbers of intersections with a fixed surface** pass to the limit. -/
theorem IsResolution.eventually_sum_eq [CompactSpace M] [T2Space M] (hα : IsContactForm o α)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hv : IsResolution α X p m 𝒞 v) (hψ : ∀ k, IsFramedSurface α ψ (v k))
    (h : TendstoCurve α X univ Z c a (currentWeight 𝒞))
    (hZ : ∀ n k, (u n k).image ⊆ Z n) (hc : ∀ n, CountsDiscs α (u n) (d n) (c n)) (hU : IsOpen U)
    (hg : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ g U) (hC : IsCompact C) (hCU : C ⊆ U)
    (hO : IsOpen O) (hOC : O ⊆ C) (hint : ∀ w ∈ C, (fibre v (g w)).Nonempty → w ∈ O)
    (hs : ∀ w ∈ C, (fibre v (g w)).Subsingleton)
    (htr : ∀ k, TransverseOn α (v k).map g ((v k).interior ×ˢ C)) :
    ∀ᶠ n in atTop, (∀ k, IsFramedSurface α ψ' (u n k)) → ∀ x : K n → ℤ,
      (∀ k, HasIntersectionNumber α ((u n k).interior ×ˢ O) (u n k).map
        (fun w => raise (a n) (g w)) (x k)) →
        ∑ k, d n k * x k = ∑ k : ↥𝒞.support, 𝒞 (k : Set (ℝ × M)) *
          intersectionCount α (v k).map g ((v k).interior ×ˢ C) := by
  classical
  obtain ⟨W, hW⟩ := (finite_setOf_fibre_nonempty hα hψ hU hg hC hCU hs htr).exists_finset
  have hr : ∀ w ∈ W, ∃ (S : Set (ℝ × M)) (σ : ℤ), ∃ r ∈ fibre v (g w), S = (r.1 : Set (ℝ × M)) ∧
      σ = intersectionSign α (v r.1).map g r.2 w := fun w hw =>
    let ⟨r, hr⟩ := ((hW w).1 hw).2
    ⟨_, _, r, hr, rfl, rfl⟩
  choose! S σ hSσ using hr
  -- small discs about the common points
  have h1 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ w ∈ W, ball w (2 * ρ) ⊆ O ∧
      ∀ w' ∈ W, w ≠ w' → Disjoint (closedBall w ρ) (closedBall w' ρ) := by
    refine (Finset.eventually_all _).2 fun w hw =>
      Eventually.and ?_ ((Finset.eventually_all _).2 fun w' hw' => ?_)
    · obtain ⟨δ, hδ, h1⟩ := Metric.isOpen_iff.1 hO w
        (hint w ((hW w).1 hw).1 ((hW w).1 hw).2)
      filter_upwards [Ioo_mem_nhdsGT (half_pos hδ)] with ρ hρ
      exact (ball_subset_ball (by linarith [hρ.2])).trans h1
    · by_cases h : w = w'
      · exact .of_forall fun ρ hne => absurd h hne
      · filter_upwards [Ioo_mem_nhdsGT (half_pos (dist_pos.2 h))] with ρ hρ _
        exact closedBall_disjoint_closedBall (by linarith [hρ.2])
  obtain ⟨ρ, hρ, hρ0⟩ := (h1.and self_mem_nhdsWithin).exists
  have hρ0 : 0 < ρ := hρ0
  have hD := fun w hw =>
    exists_contMDiff_eq_add_mul hg hρ0 ((hρ w hw).1.trans (hOC.trans hCU))
  have : Nonempty (ℂ → ℝ × M) := ⟨g⟩
  choose! D hDs hD using hD
  have hwρ {w z : ℂ} (hw : w ∈ W) (hz : ‖z‖ ≤ 1) : w + ρ * z ∈ closedBall w ρ := by
    rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hρ0.le]
    exact mul_le_of_le_one_right hρ0.le hz
  have hwC {w : ℂ} (hw : w ∈ W) : closedBall w ρ ⊆ O :=
    (closedBall_subset_ball (by linarith)).trans (hρ w hw).1
  have h1 : ∀ᶠ n in atTop, ∀ w ∈ W, c n (fun z => raise (a n) (D w z)) = 𝒞 (S w) * σ w := by
    refine (Finset.eventually_all _).2 fun w hw => ?_
    obtain ⟨r, hr, h1, h2⟩ := hSσ w hw
    have h3 : D w 0 = g w := by simpa using hD w hw 0 (by simp)
    have h4 : intersectionSign α (D w) (v r.1).map 0 r.2 = σ w := by
      have h4 : D w =ᶠ[𝓝 0] fun z => g (w + ρ * z) := by
        filter_upwards [closedBall_mem_nhds (0 : ℂ) one_pos] with z hz
        exact hD w hw z (mem_closedBall_zero_iff.1 hz)
      rw [intersectionSign_comm (h3.trans hr.2.symm), h2, ← intersectionSign_add_mul
        ((hg.contMDiffAt (hU.mem_nhds (hCU ((hW w).1 hw).1))).mdifferentiableAt (by simp)) hρ0.ne',
        intersectionSign, pairDeriv_congr h4]
      rfl
    rw [h1, ← h4]
    refine hv.eventually_eq hα hψ h (hDs w hw) (by rwa [h3]) (fun z hz r' hr' => ?_) ?_
    · rw [hD w hw z hz] at hr'
      have h5 := hwρ hw hz
      have h6 := (hW _).2 ⟨hOC (hwC hw h5), r', hr'⟩
      have h7 : w = w + ρ * z := by
        by_contra h7
        exact disjoint_left.1 ((hρ w hw).2 _ h6 h7) h5 (mem_closedBall_self hρ0.le)
      have h8 : z = 0 := by simpa [hρ0.ne'] using h7
      exact ⟨h8, hs w ((hW w).1 hw).1 (h7 ▸ hr') hr⟩
    · rw [h4, h2]
      exact htr r.1 (r.2, w) ⟨hr.1, ((hW w).1 hw).1⟩ hr.2
  -- there are no other common points
  have h2 : ∀ᶠ n in atTop, ∀ q ∈ g '' (C \ ⋃ w ∈ W, ball w ρ), raise (a n) q ∉ Z n := by
    refine h.eventually_notMem _ ((hC.diff (isOpen_biUnion fun _ _ =>
      isOpen_ball)).image_of_continuousOn (hg.continuousOn.mono (sdiff_subset.trans hCU)))
      (subset_univ _) ?_
    rintro _ ⟨w, hw, rfl⟩
    by_contra h2
    have h3 := (hW w).2 ⟨hw.1, hv.currentWeight_ne_zero_iff.1 h2⟩
    exact hw.2 (mem_biUnion h3 (mem_ball_self hρ0))
  have hraise (n : ℕ) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      (raise (a n) : ℝ × M → ℝ × M) := by
    have h3 (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3))
        (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ fun p : ℝ × M => (f p.1, p.2) := by
      have h4 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × M => f p.1 :=
        hf.contMDiff.comp contMDiff_fst
      exact h4.prodMk contMDiff_snd
    first
      | exact h3 (fun t => t + a n) (by fun_prop)
      | exact h3 (fun t => a n + t) (by fun_prop)
  have hgn (n : ℕ) : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (fun w => raise (a n) (g w)) U :=
    (hraise n).comp_contMDiffOn hg
  filter_upwards [h1, h2] with n h1 h2 hu x hx
  have h3 : ∀ w ∈ W, ∃ N : K n → ℤ, (∀ k, HasIntersectionNumber α ((u n k).interior ×ˢ ball w ρ)
      (u n k).map (fun w => raise (a n) (g w)) (N k)) ∧ 𝒞 (S w) * σ w = ∑ k, d n k * N k := by
    intro w hw
    have h3 (k : K n) (z : ℂ) (hz : ‖z‖ = 1) : raise (a n) (D w z) ∉ (u n k).image := fun h3 => by
      rw [hD w hw z hz.le] at h3
      refine h2 _ ⟨_, ⟨hOC (hwC hw (hwρ hw hz.le)), fun h4 => ?_⟩, rfl⟩ (hZ n k h3)
      obtain ⟨w', hw', h4⟩ := mem_iUnion₂.1 h4
      by_cases h5 : w = w'
      · rw [← h5, mem_ball_iff_norm, add_sub_cancel_left, norm_mul, hz, mul_one, Complex.norm_real,
          Real.norm_of_nonneg hρ0.le] at h4
        exact h4.ne rfl
      · exact disjoint_left.1 ((hρ w hw).2 w' hw' h5) (hwρ hw hz.le) (ball_subset_closedBall h4)
    obtain ⟨N, hN, h4⟩ := hc n _ ((hraise n).comp (hDs w hw)) h3
    refine ⟨N, fun k => ((hN k).congr (fun _ _ => rfl) fun r hr => ?_).of_add_mul hρ0,
      (h1 w hw).symm.trans h4⟩
    exact congrArg (raise (a n)) (hD w hw r.2 (mem_ball_zero_iff.1 hr.2).le)
  choose! N hN hNd using h3
  have h3 (k : K n) : x k = ∑ w ∈ W, N w k := by
    obtain ⟨_, -, _, hus, -⟩ := hu k
    have h4 := HasIntersectionNumber.biUnion (s := W) (fun w hw w' hw' hne => ?_)
      fun w hw => hN w hw k
    · refine (hx k).unique hα he ((u n k).isOpen_interior.prod hO)
        ((hus.continuousOn.comp continuousOn_fst fun r hr => hr.1).prodMk
          ((hgn n).continuousOn.comp continuousOn_snd fun r hr => hCU (hOC hr.2)))
        (h4.mono (iUnion₂_subset fun w hw => prod_mono subset_rfl
          (ball_subset_closedBall.trans (hwC hw))) fun r hr h5 => ?_)
      by_contra h6
      refine h2 (g r.2) ⟨r.2, ⟨hOC hr.2, fun h7 => h6 ?_⟩, rfl⟩
        (hZ n k ⟨r.1, hr.1, h5⟩)
      obtain ⟨w, hw, h7⟩ := mem_iUnion₂.1 h7
      exact mem_biUnion hw ⟨hr.1, h7⟩
    · exact (((hρ w hw).2 w' hw' hne).mono ball_subset_closedBall
        ball_subset_closedBall).set_prod_right _ _
  -- the common points by components
  have h4 (k : ↥𝒞.support) : intersectionCount α (v k).map g ((v k).interior ×ˢ C) =
      ∑ w ∈ W with S w = k, σ w := by
    have h4 {z : (v k).Domain} {w : ℂ} (hz : z ∈ (v k).interior) (hw : w ∈ C)
        (h : (v k).map z = g w) : w ∈ W ∧ S w = k ∧ intersectionSign α (v k).map g z w = σ w := by
      have h5 : ⟨k, z⟩ ∈ fibre v (g w) := ⟨hz, h⟩
      have h6 := (hW w).2 ⟨hw, _, h5⟩
      obtain ⟨r, hr, h7, h8⟩ := hSσ w h6
      obtain rfl := hs w hw hr h5
      exact ⟨h6, h7, h8.symm⟩
    rw [intersectionCount, ← finsum_mem_coe_finset]
    refine finsum_mem_eq_of_bijOn Prod.snd ⟨fun r hr => ?_, fun r hr r' hr' hrr' => ?_,
      fun w hw => ?_⟩ fun r hr => (h4 hr.1.1 hr.1.2 hr.2).2.2
    · obtain ⟨h5, h6, -⟩ := h4 hr.1.1 hr.1.2 hr.2
      exact Finset.mem_filter.2 ⟨h5, h6⟩
    · have h5 := hs r.2 hr.1.2 (show ⟨k, r.1⟩ ∈ fibre v (g r.2) from ⟨hr.1.1, hr.2⟩)
        (show ⟨k, r'.1⟩ ∈ fibre v (g r.2) from ⟨hr'.1.1, hr'.2.trans (congrArg g hrr'.symm)⟩)
      exact Prod.ext (eq_of_heq (Sigma.mk.inj h5).2) hrr'
    · obtain ⟨h5, h6⟩ := Finset.mem_filter.1 hw
      obtain ⟨r, hr, h7, -⟩ := hSσ w h5
      obtain rfl : r.1 = k := Subtype.ext (h7.symm.trans h6)
      exact ⟨(r.2, w), ⟨⟨hr.1, ((hW w).1 h5).1⟩, hr.2⟩, rfl⟩
  have h5 : ∀ w ∈ W, S w ∈ 𝒞.support := fun w hw => by
    obtain ⟨r, -, h5, -⟩ := hSσ w hw
    exact h5 ▸ r.1.2
  calc ∑ k, d n k * x k = ∑ w ∈ W, 𝒞 (S w) * σ w := by
        simp only [h3, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun w hw => (hNd w hw).symm
    _ = ∑ S' ∈ 𝒞.support, ∑ w ∈ W with S w = S', 𝒞 (S w) * σ w :=
        (Finset.sum_fiberwise_of_maps_to h5 _).symm
    _ = ∑ S' ∈ 𝒞.support, 𝒞 S' * ∑ w ∈ W with S w = S', σ w :=
        Finset.sum_congr rfl fun S' _ => by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun w hw => by rw [(Finset.mem_filter.1 hw).2]
    _ = _ := by
        simp only [h4]
        exact (Finset.sum_coe_sort 𝒞.support fun S' => 𝒞 S' * ∑ w ∈ W with S w = S', σ w).symm

end EmbeddedContact
