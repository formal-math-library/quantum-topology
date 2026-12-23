/-
The equations of the complex surfaces near a curve, for two almost complex structures.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.CoreDistance
import Canon.Lemmas.EmbeddedContact.Nearby.GraphBounds

/-!
# Difference of the equations of two structures

We change the almost complex structure of a symplectisation in thin tubes about closed orbits, and
then once more in thinner tubes.  The equations of the complex surfaces near a holomorphic curve
change little.

## Main results

* `EmbeddedContact.exists_forall_norm_graphTerm_sub_le`: the difference of the two terms.
-/

universe u

open Complex EmbeddedContact.Flat FarFloer.Taubes Filter Manifold3 Metric Set
open Manifold (IsLocalAddition)
open scoped ContDiff Manifold Topology

noncomputable section

namespace EmbeddedContact

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {v : Parametrisation M} {σ : v.Domain → ℤˣ}
  {l : v.Domain → ℤ} {e : v.Domain → ℝ × Space} {Y : v.Domain → ℂ} {T : v.Domain → ℂ →L[ℝ] ℂ}
  {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ} {E : TangentBundle (𝓡 3) M → M}

/-- The terms of the equations over a part of the surface depend on the structures in the chart. -/
theorem IsNormalBox.exists_norm_graphTerm_sub_le {r : ℝ} {x₀ : M} {κ : ℂ → v.Domain} {Ω : Set ℂ}
    (h : IsNormalBox α J E v e Y r x₀ κ Ω) (B : ℝ) : ∃ K, 0 ≤ K ∧
      ∀ X X' : M → ℝ × Space →L[ℝ] ℝ × Space, ∀ ζ ∈ Ω, ∀ q : ℂ × ℂ × ℂ, ‖q‖ < r →
        let y := (normalDerivInChart α J E v e Y x₀ (κ ζ) q.1).1
        let N := normalStructure α J X E v e Y (κ ζ) q.1
        let N' := normalStructure α J X' E v e Y (κ ζ) q.1
        let D := ‖chartStructure X' x₀ y - chartStructure X x₀ y‖
        ‖chartStructure X x₀ y‖ ≤ B → ‖chartStructure X' x₀ y‖ ≤ B →
          ‖planeTerm N' q.2 - planeTerm N q.2‖ ≤ K * D ∧
          ‖planeSlope (N', q.2) - planeSlope (N, q.2)‖ ≤ K * D := by
  obtain ⟨K, hK0, hK⟩ := h.exists_norm_normalStructure_sub_le
  obtain ⟨L, hL⟩ := (contDiff_planeTerm.prodMk (contDiff_planeSlope
    (n := 1))).contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_closedBall 0 (max (K * B) r))
      (isCompact_closedBall 0 (max (K * B) r))
  refine ⟨L * K, by positivity, fun X X' ζ hζ q hq => ?_⟩
  intro y N N' D hX hX'
  have hq1 : ‖q.1‖ < r := (norm_fst_le q).trans_lt hq
  have h0 (X : M → ℝ × Space →L[ℝ] ℝ × Space) (hX : ‖chartStructure X x₀ y‖ ≤ B) :
      (normalStructure α J X E v e Y (κ ζ) q.1, q.2) ∈
        closedBall (0 : (ℂ × ℂ →L[ℝ] ℂ × ℂ) × ℂ × ℂ) (max (K * B) r) := by
    refine mem_closedBall_zero_iff.2 (max_le_max ?_ ((norm_snd_le q).trans hq.le))
    have h1 := hK 0 X ζ hζ q.1 hq1
    have h2 : normalStructure α J 0 E v e Y (κ ζ) q.1 = 0 := by simp [normalStructure]
    have h3 : chartStructure (0 : M → ℝ × Space →L[ℝ] ℝ × Space) x₀ y = 0 := by
      simp [chartStructure]
    rw [h2, sub_zero] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hK0)
    change ‖chartStructure X x₀ y - chartStructure 0 x₀ y‖ ≤ B
    rwa [h3, sub_zero]
  have h1 := hL.dist_le_mul _ (h0 X' hX') _ (h0 X hX)
  have h2 : dist (N', q.2) (N, q.2) ≤ K * D := by
    rw [Prod.dist_eq, dist_self, dist_eq_norm]
    exact max_le (hK X X' ζ hζ q.1 hq1) (by positivity)
  rw [mul_assoc]
  have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 L.2)
  rw [dist_eq_norm] at h3
  exact ⟨(norm_fst_le _).trans h3, (norm_snd_le _).trans h3⟩

variable {ι : Type*} {τ ρ : ι → ℝ} {Ψ : ι → ℝ × ℂ → M} {H : ι → ℝ × ℂ → ℝ}

/-- **The equations of two structures** that differ only in thin tubes are near each other.  They
agree over the parts of the discs off the tubes. -/
theorem exists_forall_norm_graphTerm_sub_le [Finite ι] [CompactSpace M] [T2Space M]
    (hα : IsContactForm o α) (hn : IsNondegenerateReeb α) (hJ : IsCompatibleStructure α J)
    (hE : IsLocalAddition E) (hv : IsFramedCurve α J v σ l e Y T A) (hτ : ∀ i, 0 < τ i)
    (hΨ : ∀ i, IsContactTube α (τ i) (ρ i) (Ψ i) (H i)) (C : ℝ) :
    ∃ K r δ₀ δ₁ : ℝ, 0 < r ∧ 0 < δ₀ ∧ 0 < δ₁ ∧ ∀ X X' : M → ℝ × Space →L[ℝ] ℝ × Space,
      IsInvariantStructure X → IsInvariantStructure X' → ∀ δ₂ ∈ Ioc 0 δ₀, ∀ δ ∈ Ioc 0 δ₂,
        ∀ η₀ η : ℝ, X = complexStructure α J ∨ IsTubeChange Ψ C η₀ δ₂ (complexStructure α J) X →
        IsTubeChange Ψ C η δ X X' → ∀ z ∈ v.interior, ∀ q : ℂ × ℂ × ℂ, ‖q‖ < r →
          let R := graphTerm α J X E v e Y z
          let R' := graphTerm α J X' E v e Y z
          ‖R' q - R q‖ ≤ K * min δ (‖q‖ + Real.exp (-δ₁ * |(v.map z).1|)) ∧
          (∀ P, ‖fderiv ℝ R' q (0, P) - fderiv ℝ R q (0, P)‖ ≤ K * δ * ‖P‖) ∧
          ((∀ i, ((constantMove α J E v e q.1).map z).2 ∉ Ψ i '' {p | ‖p.2‖ ≤ δ}) →
            R' =ᶠ[𝓝 q] R) := by
  obtain ⟨r, n, x₀, κ, Ω, hr, hbox, hcov⟩ := exists_isNormalBox hα hn hJ hE hv
  have hstable := isStableStructure_of_isContactForm hα hJ
  have hJs : IsInvariantStructure (complexStructure α J) :=
    ⟨hstable.contDiffOn_chartStructure, complexStructure_apply_apply hstable⟩
  choose U hU hUc hUT hmU using fun j => (hbox j).exists_isOpen
  choose K δ hδ hK using fun j => exists_chartStructure_bound hα hJ hτ hΨ C (x₀ j) (hUc j) (hUT j)
  choose K₀ hK₀ using fun j => (hUc j).exists_bound_of_continuousOn
    ((hJs.contDiffOn (x₀ j)).continuousOn.mono (hUT j))
  choose L hL0 hL using fun j => (hbox j).exists_norm_graphTerm_sub_le (max (K j) (K₀ j))
  obtain ⟨K₁, r₁, d₀, d₁, hr₁, hd₀, hd₁, hcore⟩ :=
    exists_forall_norm_le_add_exp hα hn hJ hE hv hτ hΨ
  obtain ⟨r₂, hr₂, hs⟩ := exists_forall_isInvertible_normalDeriv hα hn hJ hE hv
  obtain ⟨δ₀, ⟨⟨hδ₀, hδ₀ρ⟩, hδ₀d⟩, hδ₀0 : 0 < δ₀⟩ := (((eventually_all.2 fun j =>
    Ioo_mem_nhdsGT (hδ j)).and (eventually_all.2 fun i => Ioo_mem_nhdsGT (hΨ i).radius_pos)).and
      (Ioo_mem_nhdsGT hd₀)).and self_mem_nhdsWithin |>.exists
  obtain ⟨K₂, hK₂⟩ := (finite_range fun j => L j * K j).bddAbove
  rw [mem_upperBounds, forall_mem_range] at hK₂
  refine ⟨|K₂| * (1 + |K₁|), min r (min r₁ r₂), δ₀, d₁, lt_min hr (lt_min hr₁ hr₂), hδ₀0, hd₁,
    fun X X' hX hX' δ₂ hδ₂ δ hδ' η₀ η h h' z hz q hq => ?_⟩
  intro R R'
  obtain ⟨hqr, hqr₁, hqr₂⟩ : ‖q‖ < r ∧ ‖q‖ < r₁ ∧ ‖q‖ < r₂ := by simpa using hq
  obtain ⟨j, ζ, hζ, rfl⟩ := mem_iUnion.1 (hcov hz)
  set y := (normalDerivInChart α J E v e Y (x₀ j) (κ j ζ) q.1).1
  have hq1 : ‖q.1‖ ≤ ‖q‖ := norm_fst_le q
  have hy : y ∈ closure (U j) :=
    subset_closure (hmU j (ζ, q.1) ⟨hζ, mem_ball_zero_iff.2 (hq1.trans_lt hqr)⟩)
  have hy' : (extChartAt (𝓡 3) (x₀ j)).symm y = ((constantMove α J E v e q.1).map (κ j ζ)).2 :=
    (extChartAt (𝓡 3) (x₀ j)).left_inv ((hbox j).mem_source hζ (hq1.trans_lt hqr))
  have hδj := And.intro hδ₂.1 (hδ₂.2.trans (hδ₀ j).2.le)
  have hδδ := hδ'.2.trans hδ₂.2
  have h1 : ‖chartStructure X (x₀ j) y‖ ≤ max (K j) (K₀ j) := by
    rcases h with rfl | h
    · exact (hK₀ j y hy).trans (le_max_right _ _)
    · exact (hK j _ X hJs hX δ₂ hδj δ₂ ⟨hδ₂.1, le_rfl⟩ 0 η₀ (.inl rfl) h y hy).1.trans
        (le_max_left _ _)
  obtain ⟨h2, -, h3, h4⟩ := hK j X X' hX hX' δ₂ hδj δ hδ' η₀ η h h' y hy
  set D := ‖chartStructure X' (x₀ j) y - chartStructure X (x₀ j) y‖
  obtain ⟨h5, h6⟩ := hL j X X' ζ hζ q hqr h1 (h2.trans (le_max_left _ _))
  have hK0 : 0 ≤ K j := (norm_nonneg _).trans h2
  set a := ‖q‖ + Real.exp (-d₁ * |(v.map (κ j ζ)).1|)
  have ha : 0 ≤ a := by positivity
  have h7 : D ≤ K j * (|K₁| * a) := by
    by_cases hx : ∃ i, ∃ p : ℝ × ℂ, ‖p.2‖ < δ ∧ Ψ i p = (extChartAt (𝓡 3) (x₀ j)).symm y
    · obtain ⟨i, p, hp, hpx⟩ := hx
      refine (h4 i p.1 p.2 hpx).trans (mul_le_mul_of_nonneg_left ?_ hK0)
      refine (hcore _ hz q.1 (hq1.trans_lt hqr₁) i p (hp.le.trans (hδδ.trans hδ₀d.2.le))
        (hpx.trans hy')).trans (mul_le_mul (le_abs_self _) (add_le_add_left hq1 _) (by positivity)
          (abs_nonneg _))
    · have h8 : D = 0 := by
        rw [norm_eq_zero, sub_eq_zero, chartStructure, chartStructure, h'.eq_of_notMem]
        rintro i ⟨p, hp, hpx⟩
        exact hx ⟨i, p, hp, hpx⟩
      rw [h8]
      positivity
  have hR (X : M → ℝ × Space →L[ℝ] ℝ × Space) (hX : IsInvariantStructure X) :
      DifferentiableAt ℝ (graphTerm α J X E v e Y (κ j ζ)) q :=
    (contMDiffAt_iff_contDiffAt.1 (((hbox j).contMDiffAt_graphTerm (hX.contDiffOn _) hζ hqr).comp q
      (contMDiffAt_const.prodMk contMDiffAt_id))).differentiableAt (by simp)
  refine ⟨?_, fun P => ?_, fun hq' => ?_⟩
  · have h8 : ‖R' q - R q‖ ≤ K₂ * min δ (|K₁| * a) := by
      refine h5.trans ((mul_le_mul_of_nonneg_left (le_min h3 h7) (hL0 j)).trans ?_)
      rw [← mul_min_of_nonneg _ _ hK0, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hK₂ j) (le_min hδ'.1.le (by positivity))
    refine h8.trans ((mul_le_mul_of_nonneg_right (le_abs_self K₂)
      (le_min hδ'.1.le (by positivity))).trans ?_)
    rw [mul_assoc, mul_min_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 1 + |K₁|)]
    refine mul_le_mul_of_nonneg_left (min_le_min ?_ ?_) (abs_nonneg K₂) <;>
      nlinarith [abs_nonneg K₁, hδ'.1]
  · rw [fderiv_graphTerm_snd (hR X' hX'), fderiv_graphTerm_snd (hR X hX), ← sub_apply]
    refine ContinuousLinearMap.le_of_opNorm_le _ (h6.trans ((mul_le_mul_of_nonneg_left h3
      (hL0 j)).trans ?_)) P
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ((hK₂ j).trans ((le_abs_self K₂).trans ?_)) hδ'.1.le
    exact le_mul_of_one_le_right (abs_nonneg K₂) (le_add_of_nonneg_right (abs_nonneg K₁))
  · have h8 : ContinuousAt (fun w => ((constantMove α J E v e w).map (κ j ζ)).2) q.1 :=
      continuousAt_snd.comp (((hs _ hz q.1 (hq1.trans_lt hqr₂)).1.continuousAt).comp
        (f := fun w => (κ j ζ, w)) (continuousAt_const.prodMk continuousAt_id))
    have h9 : ∀ᶠ w in 𝓝 q.1, ∀ i,
        ((constantMove α J E v e w).map (κ j ζ)).2 ∉ Ψ i '' {p | ‖p.2‖ ≤ δ} :=
      eventually_all.2 fun i => h8.eventually_mem (((hΨ i).isClosed_image (hτ i)
        (hδδ.trans_lt (hδ₀ρ i).2)).isOpen_compl.mem_nhds (hq' i))
    filter_upwards [continuousAt_fst.eventually h9] with q' h
    change planeTerm _ _ = planeTerm _ _
    rw [normalStructure, normalStructure, h'.eq_of_notMem _ fun i ⟨p, hp, hpx⟩ =>
      h i ⟨p, mem_ofPred.2 (mem_ofPred.1 hp).le, hpx⟩]

end EmbeddedContact
