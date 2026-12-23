/-
The graphs of a small family of functions in bands, against transverse curves and their windows.
-/
import Canon.Lemmas.FloerApplications.Signs.Slide.Windows
import Canon.Lemmas.FloerApplications.Signs.Tangency.Levels
import Canon.Lemmas.FloerAnalysis.HS.TranslateWindows
import Canon.Lemmas.FloerAnalysis.Diag.AnalyticDataExists

/-!
# Small graphs and windows

The cores `b` of bands cross the curves `a`, with windows at the crossings.  The graphs of a smooth
periodic family of functions that vanishes at the parameter zero are, for small parameters, circles
that cross `a` transversally and miss the compact set of the windows, with one crossing in each
window and near the old one.  The circles of a thin slide are built from such graphs.

## Main results

* `FarFloer.Signs.IsWindowData.windowCount_eq`: angles of one window count alike.
* `FarFloer.Signs.eventually_translate_graphs`: the graphs, their crossings and the windows.
-/

noncomputable section

open Set Function Filter Topology HeegaardFloer HeegaardFloer.CurveFamily Manifold3
open FloerAnalysis FloerAnalysis.HS FloerAnalysis.Isotopy
open scoped Manifold ContDiff Real

namespace FarFloer.Signs

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}

/-- Angles in the window of a crossing count alike in all the windows of its circle. -/
theorem IsWindowData.windowCount_eq {a b : Fin d → Circle → S} {Q K : Set S} {circ : S → Fin d}
    {lo hi : S → ℝ} {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S}
    (hfar : IsWindowData a b Q K circ lo hi ch q) {p p' : S}
    (hp : p ∈ circleSet a ∩ circleSet b) (hp' : p' ∈ circleSet a ∩ circleSet b)
    (hc : circ p' = circ p) {s t : ℝ} (hs : s ∈ Ioo (lo p) (hi p)) (ht : t ∈ Ioo (lo p) (hi p)) :
    windowCount (lo p') (hi p') s = windowCount (lo p') (hi p') t := by
  obtain ⟨hlen, θ, hθ, -⟩ := hfar.window p' hp'
  rcases eq_or_ne p' p with rfl | he
  · rw [windowCount_eq_one hlen (Ioo_subset_Ico_self hs),
      windowCount_eq_one hlen (Ioo_subset_Ico_self ht)]
  have key : ∀ x ∈ Ioo (lo p) (hi p), windowCount (lo p') (hi p') x = 0 := fun x hx => by
    have hmod := toIcoMod_mem_Ico Real.two_pi_pos (lo p') x
    have hex : Circle.exp (toIcoMod Real.two_pi_pos (lo p') x) = Circle.exp x :=
      Circle.exp_eq_exp.2 ⟨-toIcoDiv Real.two_pi_pos (lo p') x, by
        rw [toIcoMod, zsmul_eq_mul]; push_cast; ring⟩
    rw [← windowCount_eq_of_exp_eq hex]
    refine windowCount_eq_zero (hθ.1.trans hθ.2).le ⟨le_of_not_gt fun hlt => he ?_, hmod.2⟩
    exact hfar.separated p' hp' p hp hc _ ⟨hmod.1, hlt.le⟩ x (Ioo_subset_Icc_self hx) hex
  rw [key s hs, key t ht]

variable [RiemannSurface S]

/-- A periodic family that vanishes at zero is, at small parameters, smooth and small with its
derivative. -/
theorem eventually_small_family {g : ℝ × ℝ → ℝ} {O : Set (ℝ × ℝ)} (hO : IsOpen O)
    (hmem : ∀ θ, ((0 : ℝ), θ) ∈ O) (hg : ContDiffOn ℝ ∞ g O)
    (hper : ∀ η, Periodic (fun θ => g (η, θ)) (2 * π)) (h0 : ∀ θ, g (0, θ) = 0) {τ : ℝ}
    (hτ : 0 < τ) :
    ∀ᶠ η in 𝓝 (0 : ℝ), ContDiff ℝ ∞ (fun θ => g (η, θ)) ∧ (∀ θ, |g (η, θ)| < τ) ∧
      ∀ θ, |deriv (fun u => g (η, u)) θ| < τ := by
  have hline : ∀ w : ℝ × ℝ, w ∈ O → HasDerivAt (fun u => g (w.1, u)) (fderiv ℝ g w (0, 1)) w.2 :=
    fun w hw => ((hg.differentiableOn (by simp) w hw).differentiableAt
      (hO.mem_nhds hw)).hasFDerivAt.comp_hasDerivAt w.2
        ((hasDerivAt_const w.2 w.1).prodMk (hasDerivAt_id w.2))
  have hder0 : ∀ θ, fderiv ℝ g (0, θ) (0, 1) = 0 := fun θ =>
    (hline _ (hmem θ)).unique (by simpa only [h0] using hasDerivAt_const θ (0 : ℝ))
  have key : ∀ θ ∈ Icc (0 : ℝ) (2 * π), ∀ᶠ w : ℝ × ℝ in 𝓝 (0, θ),
      w ∈ O ∧ |g w| < τ ∧ |fderiv ℝ g w (0, 1)| < τ := fun θ _ =>
    (hO.eventually_mem (hmem θ)).and
      (((hg.continuousOn.continuousAt (hO.mem_nhds (hmem θ))).abs.eventually_lt continuousAt_const
        (show |g (0, θ)| < τ by rw [h0]; simpa using hτ)).and
      ((((hg.continuousOn_fderiv_of_isOpen hO (by simp)).continuousAt
        (hO.mem_nhds (hmem θ))).clm_apply continuousAt_const).abs.eventually_lt continuousAt_const
        (show |fderiv ℝ g (0, θ) (0, 1)| < τ by rw [hder0]; simpa using hτ)))
  filter_upwards [isCompact_Icc.eventually_forall_of_forall_eventually
    (P := fun η θ => (η, θ) ∈ O ∧ |g (η, θ)| < τ ∧ |fderiv ℝ g (η, θ) (0, 1)| < τ) key] with η hη
  have hshift : ∀ θ, ∃ k : ℤ, θ + k * (2 * π) ∈ Icc (0 : ℝ) (2 * π) := fun θ => by
    refine ⟨-toIcoDiv Real.two_pi_pos 0 θ, Ico_subset_Icc_self ?_⟩
    have := toIcoMod_mem_Ico Real.two_pi_pos 0 θ
    rw [toIcoMod, zsmul_eq_mul, zero_add] at this
    rw [Int.cast_neg, neg_mul, ← sub_eq_add_neg]
    exact this
  have hp : ∀ k : ℤ, Periodic (fun θ => g (η, θ)) (k * (2 * π)) := fun k => (hper η).int_mul k
  refine ⟨contDiff_iff_contDiffAt.2 fun θ => ?_, fun θ => ?_, fun θ => ?_⟩
  · obtain ⟨k, hk⟩ := hshift θ
    rw [show (fun θ => g (η, θ)) = fun u => g (η, u + k * (2 * π)) from
      funext fun u => (hp k u).symm]
    exact (hg.contDiffAt (hO.mem_nhds (hη _ hk).1)).comp θ
      (contDiffAt_const.prodMk (contDiffAt_id.add contDiffAt_const))
  · obtain ⟨k, hk⟩ := hshift θ
    rw [show g (η, θ) = g (η, θ + k * (2 * π)) from (hp k θ).symm]
    exact (hη _ hk).2.1
  · obtain ⟨k, hk⟩ := hshift θ
    rw [show (fun u => g (η, u)) = fun u => g (η, u + k * (2 * π)) from
      funext fun u => (hp k u).symm, deriv_comp_add_const (fun u => g (η, u)),
      (hline (η, _) (hη _ hk).1).deriv]
    exact (hη _ hk).2.2

/-- **Small graphs cross in the windows.**  For small parameters the graphs in the bands are
circles that cross `a` transversally and miss `K`; their crossings correspond to those of the
cores, on the same circles, in the same windows and in the given neighbourhoods. -/
theorem eventually_translate_graphs [CompactSpace S] [Nonempty (Fin d)] {a b : Fin d → Circle → S}
    (ha : IsCurveFamily a)
    (hsm : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a k (Circle.exp θ))
    (hb : IsCurveFamily b) (hab : Crosses a b) {K₀ : Set S} {G : Fin d → ℝ × ℝ → S}
    (hG : IsBandFamily K₀ G) (hGb : ∀ i s, b i (Circle.exp s) = G i (s, 0))
    {Q K : Set S} {circ : S → Fin d} {lo hi : S → ℝ}
    {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S}
    (hfar : IsWindowData a b Q K circ lo hi ch q) {U : S → Set S}
    (hU : ∀ p ∈ circleSet a ∩ circleSet b, U p ∈ 𝓝 p) {g : Fin d → ℝ × ℝ → ℝ}
    {O : Fin d → Set (ℝ × ℝ)} (hO : ∀ i, IsOpen (O i)) (hmem : ∀ i θ, ((0 : ℝ), θ) ∈ O i)
    (hg : ∀ i, ContDiffOn ℝ ∞ (g i) (O i))
    (hper : ∀ i η, Periodic (fun θ => g i (η, θ)) (2 * π)) (h0 : ∀ i θ, g i (0, θ) = 0) :
    ∀ᶠ η in 𝓝 (0 : ℝ), ∃ c : Fin d → Circle → S,
      IsCurveFamily c ∧ (∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c i)) ∧
      Crosses a c ∧ (∀ i, range (c i) = range fun θ => G i (θ, g i (η, θ))) ∧
      Disjoint (circleSet c) K ∧ ∃ T : S → S,
        BijOn T (circleSet a ∩ circleSet b) (circleSet a ∩ circleSet c) ∧
        (∀ p ∈ circleSet a ∩ circleSet b, T p ∈ U p) ∧
        ∀ p ∈ circleSet a ∩ circleSet b, ∀ k,
          (p ∈ range (a k) → T p ∈ range (a k)) ∧ (p ∈ range (b k) → T p ∈ range (c k)) ∧
          ∀ θ θ', a k (Circle.exp θ) = p → a k (Circle.exp θ') = T p →
            ∀ p' ∈ circleSet a ∩ circleSet b, circ p' = k →
              windowCount (lo p') (hi p') θ' = windowCount (lo p') (hi p') θ := by
  obtain ⟨Q', K', circ', lo', hi', ch', q', -, hfar'⟩ :=
    exists_farData ha hb hab finite_empty (empty_subset _)
  -- neighbourhoods inside the windows
  set W : S → Set S := fun p => U p ∩
    (a (circ p) '' (Circle.exp '' Ioo (lo p) (hi p))ᶜ)ᶜ
  have hW : ∀ p ∈ circleSet a ∩ circleSet b, W p ∈ 𝓝 p := fun p hp => by
    refine inter_mem (hU p hp) (IsOpen.mem_nhds ?_ ?_)
    · exact (((isLocalHomeomorph_circleExp.isOpenMap _ isOpen_Ioo).isClosed_compl.isCompact.image
        (ha.continuous _)).isClosed).isOpen_compl
    · rintro ⟨z, hz, he⟩
      obtain ⟨-, θ, hθ, hθp⟩ := hfar.window p hp
      exact hz (ha.injective _ (he.trans hθp.symm) ▸ ⟨θ, hθ, rfl⟩)
  obtain ⟨τ, hτ, htr⟩ := exists_translate ha hb hab hG.isBand hGb hG.eq_of_apply_eq hfar' hW
  choose τK hτK hband using fun i => exists_pos_forall_notMem (hG.isBand i)
    hfar.isCompact.isClosed fun s hs =>
      disjoint_left.1 hfar.disjoint hs (mem_iUnion.2 ⟨i, _, hGb i s⟩)
  have hsmall : ∀ᶠ η in 𝓝 (0 : ℝ), ∀ i, ContDiff ℝ ∞ (fun θ => g i (η, θ)) ∧
      (∀ θ, |g i (η, θ)| < min (min τ (τK i)) 1) ∧
      ∀ θ, |deriv (fun u => g i (η, u)) θ| < min (min τ (τK i)) 1 := eventually_all.2 fun i =>
    eventually_small_family (hO i) (hmem i) (hg i) (hper i) (h0 i)
      (lt_min (lt_min hτ (hτK i)) one_pos)
  -- transversality is open
  have hcross : ∀ᶠ η in 𝓝 (0 : ℝ), ∀ i j, ∀ p ∈ Icc 0 (2 * π) ×ˢ Icc 0 (2 * π),
      a j (Circle.exp p.1) = G i (p.2, g i (η, p.2)) →
        signedArea (curveVelocity (fun σ => a j (Circle.exp σ)) p.1)
          (curveVelocity (fun u => G i (u, g i (η, u))) p.2) ≠ 0 := by
    refine eventually_all.2 fun i => eventually_all.2 fun j =>
      (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
        (P := fun η (p : ℝ × ℝ) => a j (Circle.exp p.1) = G i (p.2, g i (η, p.2)) →
          signedArea (curveVelocity (fun σ => a j (Circle.exp σ)) p.1)
            (curveVelocity (fun u => G i (u, g i (η, u))) p.2) ≠ 0) ?_
    rintro ⟨σ, θ⟩ -
    have hb1 : (fun u => G i (u, g i (0, u))) = fun u => b i (Circle.exp u) :=
      funext fun u => by rw [h0, hGb]
    refine eventually_transverse_graph (hG.isBand i) (hsm j) (z₀ := (0 : ℝ))
      (g' := fun w => fderiv ℝ (g i) w (0, 1))
      (((hO i).eventually_mem (hmem i θ)).mono fun w hw =>
        (((hg i).differentiableOn (by simp) w hw).differentiableAt
          ((hO i).mem_nhds hw)).hasFDerivAt.comp_hasDerivAt w.2
            ((hasDerivAt_const w.2 w.1).prodMk (hasDerivAt_id w.2)))
      ((hg i).continuousOn.continuousAt ((hO i).mem_nhds (hmem i θ)))
      ((((hg i).continuousOn_fderiv_of_isOpen (hO i) (by simp)).continuousAt
        ((hO i).mem_nhds (hmem i θ))).clm_apply continuousAt_const)
      (by rw [h0]; simp) fun he => ?_
    rw [hb1, RegionIndex.curveVelocity_comp_exp (ha.contMDiff j),
      RegionIndex.curveVelocity_comp_exp (hb.contMDiff i)]
    rw [h0, ← hGb] at he
    refine fun hz => hab j i _ _ he ?_
    rw [← hz]
    simp [signedArea]
    ring
  filter_upwards [hsmall, hcross] with η hη hηc
  have hgraph : ∀ i, IsSmallGraph (G i) 1 fun θ => G i (θ, g i (η, θ)) := fun i =>
    ⟨id, fun θ => g i (η, θ), contDiff_id, fun θ => by simp, fun θ => rfl, (hη i).1, hper i η,
      fun θ => ((hη i).2.1 θ).trans_le (min_le_right _ _),
      fun θ => ((hη i).2.2 θ).trans_le (min_le_right _ _), fun θ => rfl⟩
  have hsys := hG.isCircleSystem le_rfl hgraph
  set c : Fin d → Circle → S := fun i => Manifold.circleDescent fun θ => G i (θ, g i (η, θ))
  have hexp : ∀ i s, c i (Circle.exp s) = G i (s, g i (η, s)) := fun i =>
    Manifold.circleDescent_exp (hsys.periodic i)
  have hrange : ∀ i, range (c i) = range fun θ => G i (θ, g i (η, θ)) := fun i =>
    Manifold.range_circleDescent (hsys.periodic i)
  have hc : IsCurveFamily c := Diag.isCurveFamily_of_isSmoothEmbedding
    hsys.isSmoothEmbedding_circleDescent fun i j hij => by
      simp only [hrange]; exact hsys.disjoint hij
  obtain ⟨-, T, hT, hTW, hTk⟩ := htr (fun i θ => g i (η, θ))
    (fun i => (hη i).1.differentiable (by simp)) (fun i => hper i η)
    (fun i θ => ((hη i).2.1 θ).trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    (fun i θ => ((hη i).2.2 θ).trans_le ((min_le_left _ _).trans (min_le_left _ _))) c hc hexp
  refine ⟨c, hc, hsys.isSmoothEmbedding_circleDescent,
    fun j i s t hst => ?_, hrange, disjoint_left.2 fun x hx hK => ?_, T, hT,
    fun p hp => (hTW p hp).1, fun p hp k => ⟨(hTk p hp k).1, (hTk p hp k).2.1, ?_⟩⟩
  · obtain ⟨σ, rfl⟩ := Circle.exp_surjective s
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective t
    intro hz
    obtain ⟨σ', hσ', θ', hθ', he, harea⟩ := exists_tangency_mem_Icc (hsm j)
      (fun u => by simp [Circle.exp_add]) (hsys.contMDiff i) (hsys.periodic i)
      (show a j (Circle.exp σ) = G i (θ, g i (η, θ)) from hst.trans (hexp i θ))
      (by
        rw [RegionIndex.curveVelocity_comp_exp (ha.contMDiff j), ← funext (hexp i),
          RegionIndex.curveVelocity_comp_exp (hc.contMDiff i), ← hz]
        simp [signedArea]
        ring)
    exact hηc i j (σ', θ') ⟨hσ', hθ'⟩ he harea
  · obtain ⟨i, z, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨s, rfl⟩ := Circle.exp_surjective z
    exact hband i s _ (((hη i).2.1 s).trans_le ((min_le_left _ _).trans (min_le_right _ _)))
      (hexp i s ▸ hK)
  · intro θ θ' hθ hθ' p' hp' hcp
    obtain ⟨-, θ₀, hθ₀, hp₀⟩ := hfar.window p hp
    obtain rfl : circ p = k := by
      by_contra hne
      exact disjoint_left.1 (ha.disjoint hne) ⟨_, hp₀⟩ ⟨_, hθ⟩
    obtain ⟨t, ht, hte⟩ : Circle.exp θ' ∈ Circle.exp '' Ioo (lo p) (hi p) :=
      not_not.1 fun hn => (hTW p hp).2 ⟨_, hn, hθ'⟩
    rw [windowCount_eq_of_exp_eq hte.symm,
      windowCount_eq_of_exp_eq (ha.injective _ (hθ.trans hp₀.symm))]
    exact hfar.windowCount_eq hp hp' hcp ht hθ₀

end FarFloer.Signs
