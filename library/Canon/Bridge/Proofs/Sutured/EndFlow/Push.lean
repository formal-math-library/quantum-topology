/-
Pushing the branches of a saddle of index one onto the orbits of a dense invariant set.
-/
import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.BranchStep

/-!
# Pushing the branches of a saddle into a dense invariant set

Let a function on a manifold, not necessarily compact, increase along a field off its zeros and
let an invariant set be dense.  Near each branch into a saddle of index one there is a point of
the set lower than the saddle, and the field can be pushed in two thin boxes above these points so
that they flow onto the two branches while their past stays the same.

## Main results

* `Sutured.EndFlow.exists_push_into_branches`: the change of the field.
-/

noncomputable section

open Set Filter Topology Real
open scoped Manifold ContDiff Topology

namespace Sutured.EndFlow

open Canon Canon.MorseDynamics

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M]
  [IsManifold (𝓡 (n + 1)) ∞ M] [T2Space M] {f : M → ℝ} {D : Set M}
  {X : M → EuclideanSpace ℝ (Fin (n + 1))}
  {φ : ℝ → M → M} {p : M} {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (n + 1)))}

/-- Arbitrarily near a branch there is a point of a dense invariant set. -/
private theorem exists_point_near_branch (hX : ContMDiff (𝓡 (n + 1)) (𝓡 (n + 1)).tangent ∞
      fun x => (⟨x, X x⟩ : TangentBundle (𝓡 (n + 1)) M))
    (hf : Continuous f) (hφ : IsFlowOf φ X) (hD : Dense D) (hDφ : ∀ t, ∀ y ∈ D, φ t y ∈ D)
    (hc : IsLinearChart X p 1 e)
      {r x₂ s η m : ℝ} (hr : coordBox r ⊆ e.target)
    (hs : s = 1 ∨ s = -1) (h2 : 0 < x₂) (h2r : x₂ < r) (hη : 0 < η)
    (hm : f (e.symm ((s * x₂) • EuclideanSpace.single 0 1)) < m) :
    ∃ y ∈ coordBox r, s * y 0 = x₂ ∧ ‖perp y‖ < η ∧ f (e.symm y) < m ∧ e.symm y ∈ D := by
  set ys : EuclideanSpace ℝ (Fin (n + 1)) := (s * x₂) • EuclideanSpace.single 0 1
  set L : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun z => linFlow 1 (log (s * z 0 / x₂)) z
  have hss : s * s = 1 := by rcases hs with e | e <;> simp [e]
  have habs : |s| = 1 := by rcases hs with e | e <;> simp [e]
  have hys0 : s * ys 0 = x₂ := by simp [ys, ← mul_assoc, hss]
  have hys : ys ∈ coordBox r := fun l => by
    rcases eq_or_ne l 0 with rfl | hl <;>
      simp [ys, abs_mul, abs_of_pos h2, h2r.le, (h2.trans h2r).le, *]
  have hys' : coordBox r ∈ 𝓝 ys := mem_of_superset (Metric.ball_mem_nhds ys (sub_pos.2 h2r))
    fun z hz l => by
      have hd := (PiLp.norm_apply_le (z - ys) l).trans (mem_ball_iff_norm.1 hz).le
      rw [PiLp.sub_apply, Real.norm_eq_abs] at hd
      have : |ys l| ≤ x₂ := by
        rcases eq_or_ne l 0 with rfl | hl <;> simp [ys, abs_mul, abs_of_pos h2, h2.le, *]
      linarith [abs_sub_abs_le_abs_sub (z l) (ys l)]
  have hcoord : Continuous fun z : EuclideanSpace ℝ (Fin (n + 1)) => s * z 0 := by fun_prop
  have hLc : ContinuousAt L ys :=
    (contDiff_linFlow (i := 1)).continuous.continuousAt.comp (f := fun z : EuclideanSpace ℝ
      (Fin (n + 1)) => (log (s * z 0 / x₂), z)) ((((hcoord.continuousAt).div_const x₂).log
        (by rw [hys0, div_self h2.ne']; exact one_ne_zero)).prodMk continuousAt_id)
  have hL : L ys = ys := by simp only [L, hys0, div_self h2.ne', log_one, linFlow_zero]
  have hperp : perp ys = 0 := by simp [perp, ys]
  have hgood : {z | s * z 0 / x₂ ∈ Ioi 0 ∧ z ∈ coordBox r ∧ L z ∈ coordBox r ∧
      ‖perp (L z)‖ < η ∧ f (e.symm (L z)) < m} ∈ 𝓝 ys := by
    refine Filter.inter_mem ((hcoord.div_const x₂).continuousAt.preimage_mem_nhds
      (Ioi_mem_nhds (by rw [hys0, div_self h2.ne']; exact one_pos))) (Filter.inter_mem hys'
      (Filter.inter_mem (hLc.preimage_mem_nhds (t := coordBox r) (hL.symm ▸ hys'))
        (Filter.inter_mem ?_ ?_)))
    · refine hLc.preimage_mem_nhds (t := {z | ‖perp z‖ < η}) ?_
      rw [hL]
      exact ((by unfold perp; fun_prop :
          Continuous fun z : EuclideanSpace ℝ (Fin (n + 1)) => ‖perp z‖)
        |>.continuousAt).preimage_mem_nhds (Iio_mem_nhds (by rw [hperp, norm_zero]; exact hη))
    · refine hLc.preimage_mem_nhds (t := {z | f (e.symm z) < m}) ?_
      rw [hL]
      exact ((hf.continuousAt).comp (e.continuousAt_symm (hr hys))).preimage_mem_nhds
        (Iio_mem_nhds hm)
  have hmem : e.source ∩ e ⁻¹' _ ∈ 𝓝 (e.symm ys) :=
    Filter.inter_mem (e.open_source.mem_nhds (e.map_target (hr hys)))
      ((e.continuousAt (e.map_target (hr hys))).preimage_mem_nhds
        (by rw [e.right_inv (hr hys)]; exact hgood))
  obtain ⟨d, ⟨hd, hpos, hd1, hd2, hd3, hd4⟩, hdD⟩ :=
    mem_closure_iff_nhds.1 (hD (e.symm ys)) _ hmem
  refine ⟨L (e d), hd2, ?_, hd3, hd4, ?_⟩
  · simp only [L, linFlow_apply, morseSign, Fin.val_zero, zero_lt_one, if_true, neg_mul, one_mul,
      exp_neg, exp_log hpos, inv_div]
    have : s * e d 0 ≠ 0 := fun h0 => by
      rw [h0, zero_div] at hpos
      exact lt_irrefl 0 (mem_Ioi.1 hpos)
    rw [mul_left_comm, div_mul_cancel₀ _ this]
  · rw [← hc.flow_eq hφ hX hr hd hd1 hd2]
    exact hDφ _ d hdD

/-- The field can be changed on a compact set, off a closed set and off the zeros, so that every
point tending to a given saddle of index one follows after the change a point of a dense
invariant set whose past is unchanged. -/
theorem exists_push_into_branches (hX : ContMDiff (𝓡 (n + 1)) (𝓡 (n + 1)).tangent ∞
      fun x => (⟨x, X x⟩ : TangentBundle (𝓡 (n + 1)) M))
    (hf : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ f) (hφ : IsFlowOf φ X)
    (hpos : ∀ z, X z ≠ 0 → 0 < differential (𝓡 (n + 1)) 𝓘(ℝ, ℝ) f z (X z))
    (hmono : ∀ z, Monotone fun t => f (φ t z)) (hlt : ∀ z, X z ≠ 0 → f z < f (φ 1 z))
    (hD : Dense D) (hDφ : ∀ t, ∀ y ∈ D, φ t y ∈ D) (hp : IsLinearZero X p 1)
    {G : Set M} (hG : IsClosed G) (hpG : p ∉ G) :
    ∃ (Z : M → EuclideanSpace ℝ (Fin (n + 1))) (K : Set M),
      ContMDiff (𝓡 (n + 1)) (𝓡 (n + 1)).tangent ∞
        (fun x => (⟨x, Z x⟩ : TangentBundle (𝓡 (n + 1)) M)) ∧
      IsCompact K ∧ Disjoint K G ∧ (∀ z ∉ K, Z z = 0) ∧
      (∀ z ∈ K, |differential (𝓡 (n + 1)) 𝓘(ℝ, ℝ) f z (Z z)| <
        differential (𝓡 (n + 1)) 𝓘(ℝ, ℝ) f z (X z)) ∧
      ∀ ψ, IsFlowOf ψ (fun z => X z + Z z) → ∀ x, x ≠ p →
        Tendsto (fun t => ψ t x) atTop (𝓝 p) →
        ∃ (y : M) (τ : ℝ), y ∈ D ∧ x = ψ τ y ∧ ∀ t ≤ 0, ψ t y = φ t y := by
  obtain ⟨e, hc⟩ := hp.exists_chart
  have hz0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ e.target :=
    hc.map_center ▸ e.map_source hc.mem_source
  have hsymm0 : e.symm 0 = p := by rw [← hc.map_center, e.left_inv hc.mem_source]
  obtain ⟨r, hr0, hr⟩ := exists_coordBox_subset (Filter.inter_mem (e.open_target.mem_nhds hz0)
    ((e.continuousAt_symm hz0).preimage_mem_nhds
      (hG.isOpen_compl.mem_nhds (by rwa [hsymm0]))))
  have hrt : coordBox r ⊆ e.target := fun y hy => (hr hy).1
  have hne : ∀ z ∈ e.source, z ≠ p → X z ≠ 0 := fun z hz hzp hzc =>
    hzp ((hc.eq_zero_iff hz).1 hzc)
  set x₂ := r / 2 with hx₂
  have hx₂0 : 0 < x₂ := half_pos hr0
  set ax : ℝ → ℝ → EuclideanSpace ℝ (Fin (n + 1)) := fun s u =>
    (s * u) • EuclideanSpace.single 0 1
  have hax : ∀ {s u : ℝ}, s = 1 ∨ s = -1 → |u| ≤ r → ax s u ∈ coordBox r := fun {s u} hs hu l => by
    rcases hs with rfl | rfl <;> rcases eq_or_ne l 0 with rfl | hl <;> simp [ax, hr0.le, *]
  have hlow : ∀ s, s = 1 ∨ s = -1 → f (e.symm (ax s x₂)) < f p := by
    intro s hs
    have hm : ax s x₂ ∈ coordBox r := hax hs (by rw [abs_of_pos hx₂0]; linarith)
    refine (hlt _ (hne _ (e.map_target (hrt hm)) fun hh => ?_)).trans_le
      ((hmono _).ge_of_tendsto ((hf.continuous.tendsto p).comp
        ((hc.tendsto_atTop_iff hφ hX hr0 hrt).2 ⟨0, ?_⟩)) 1)
    · have := congrArg (fun z => e z 0) hh
      simp only [e.right_inv (hrt hm), hc.map_center] at this
      rcases hs with rfl | rfl <;> simp [ax] at this <;> linarith
    · rw [hφ.map_zero, e.right_inv (hrt hm)]
      refine ⟨e.map_target (hrt hm), hm, fun l hl => ?_⟩
      rcases eq_or_ne l 0 with rfl | hl'
      · simp [morseSign] at hl
        norm_num at hl
      · simp [ax, hl']
  obtain ⟨m, hm1, hm2⟩ :=
    exists_between (max_lt (hlow 1 (Or.inl rfl)) (hlow (-1) (Or.inr rfl)))
  obtain ⟨r₁, hr₁, hr₁m⟩ := exists_coordBox_subset
    (((hf.continuous.continuousAt).comp (e.continuousAt_symm hz0)).preimage_mem_nhds
      (Ioi_mem_nhds (show m < (f ∘ e.symm) 0 by simpa [hsymm0] using hm2)))
  set x₁ := min r₁ x₂
  set x₀ := x₁ / 2 with hx₀
  set δ := x₁ / 2 with hδ'
  have hx₁0 : 0 < x₁ := lt_min hr₁ hx₂0
  have hx₁2 : x₁ ≤ x₂ := min_le_right _ _
  have hx₁r : x₁ ≤ r := hx₁2.trans (by linarith)
  have hx₀0 : 0 < x₀ := half_pos hx₁0
  have hx01 : x₀ < x₁ := half_lt_self hx₁0
  have hδ : 0 < δ := half_pos hx₁0
  set B : Set (EuclideanSpace ℝ (Fin (n + 1))) := box 1 x₀ x₁ δ ∪ box (-1) x₀ x₁ δ
  have hBbox : B ⊆ coordBox x₁ := fun y hy l => by
    have key : ∀ s, |s| = 1 → y ∈ box s x₀ x₁ δ → |y l| ≤ x₁ := by
      intro s hs hy
      by_cases hl : l = 0
      · rw [hl, ← one_mul |y 0|, ← hs, ← abs_mul, abs_le]
        exact ⟨by linarith [hy.1.1], hy.1.2⟩
      · have e' : y l = perp y l := by simp [perp, hl]
        rw [e']
        exact (PiLp.norm_apply_le _ l).trans (hy.2.trans (by linarith))
    rcases hy with hy | hy
    · exact key 1 abs_one hy
    · exact key (-1) (by simp) hy
  have hBr : B ⊆ coordBox r := fun y hy l => (hBbox hy l).trans hx₁r
  have hB0 : ∀ y ∈ B, y ≠ 0 := by
    rintro y hy rfl
    rcases hy with hy | hy <;> simp [box] at hy <;> linarith
  have hBm : ∀ y ∈ B, m < f (e.symm y) := fun y hy =>
    hr₁m fun l => (hBbox hy l).trans (min_le_left _ _)
  have hBc : IsCompact B := (isCompact_box abs_one).union (isCompact_box (by simp))
  have hcrit : ∀ z ∈ e.symm '' B, X z ≠ 0 := by
    rintro _ ⟨y, hy, rfl⟩
    refine hne _ (e.map_target (hrt (hBr hy))) fun hh => hB0 y hy ?_
    rw [← e.right_inv (hrt (hBr hy)), hh, hc.map_center]
  set g := f ∘ e.symm
  have hg : ContDiffOn ℝ ∞ g e.target :=
    (hf.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas hc.mem_atlas)).contDiffOn
  have hdf : ∀ z ∈ e.source, ∀ v, differential (𝓡 (n + 1)) 𝓘(ℝ, ℝ) f z v =
      fderiv ℝ g (e z) (differential (𝓡 (n + 1)) (𝓡 (n + 1)) e z v) := fun z hz =>
    differential_apply_of_eq_comp hc.mem_atlas hz
      ((hg.differentiableOn (by simp)).differentiableAt (e.open_target.mem_nhds (e.map_source hz)))
      fun y hy => congrArg f (e.left_inv hy).symm
  have hg' : ContinuousOn (fderiv ℝ g) B :=
    (hg.continuousOn_fderiv_of_isOpen e.open_target (by simp)).mono fun y hy => hrt (hBr hy)
  obtain ⟨c, hc0, hc'⟩ : ∃ c, 0 < c ∧ ∀ y ∈ B, c ≤ fderiv ℝ g y (saddleField y) := by
    refine hBc.exists_forall_le' (hg'.clm_apply (by unfold saddleField; fun_prop)) fun y hy => ?_
    have hyt := hrt (hBr hy)
    have := hpos _ (hcrit _ (mem_image_of_mem _ hy))
    rwa [hdf _ (e.map_target hyt), hc.differential_eq_saddleField (e.map_target hyt),
      e.right_inv hyt] at this
  obtain ⟨L, hL⟩ := hBc.exists_bound_of_continuousOn hg'
  obtain ⟨C, hC⟩ := exists_norm_pushField_le hx01
  set K := max L 0 * max C 0
  obtain ⟨η, hη0, hη1, hη2⟩ : ∃ η, 0 < η ∧ x₂ * η / x₀ ≤ min (δ / 2) r ∧
      K * (2 * (x₂ * η)) < c := by
    have hpos : 0 < min (δ / 2) r := lt_min (by linarith) hr0
    have hev₁ : ∀ᶠ η in 𝓝[>] (0 : ℝ), x₂ * η / x₀ ≤ min (δ / 2) r :=
      (((continuous_const.mul continuous_id).div_const x₀).tendsto' 0 0 (by simp)).mono_left
        nhdsWithin_le_nhds (eventually_le_nhds hpos)
    have hev₂ : ∀ᶠ η in 𝓝[>] (0 : ℝ), K * (2 * (x₂ * η)) < c :=
      ((continuous_const.mul (continuous_const.mul (continuous_const.mul continuous_id))).tendsto'
        0 0 (by simp)).mono_left nhdsWithin_le_nhds (eventually_lt_nhds hc0)
    exact (eventually_mem_nhdsWithin.and (hev₁.and hev₂)).exists
  have hpt : ∀ s, s = 1 ∨ s = -1 → ∃ y ∈ coordBox r, s * y 0 = x₂ ∧ ‖perp y‖ < η ∧
      f (e.symm y) < m ∧ e.symm y ∈ D := fun s hs => by
    refine exists_point_near_branch hX hf.continuous hφ hD hDφ hc hrt hs hx₂0 (by linarith) hη0 ?_
    rcases hs with rfl | rfl
    · exact (le_max_left _ _).trans_lt hm1
    · exact (le_max_right _ _).trans_lt hm1
  obtain ⟨y₁, hy₁⟩ := hpt 1 (Or.inl rfl)
  obtain ⟨y₂, hy₂⟩ := hpt (-1) (Or.inr rfl)
  set w := fun y => pushField 1 x₀ x₁ hδ (x₂ • perp y₁) y +
    pushField (-1) x₀ x₁ hδ (x₂ • perp y₂) y
  have hw0 : ∀ y ∉ B, w y = 0 := fun y hy => by
    simp only [w, pushField_eq_zero hx01 hδ fun h' => hy (Or.inl h'),
      pushField_eq_zero hx01 hδ fun h' => hy (Or.inr h'), add_zero]
  have hKt : B ⊆ e.target := hBr.trans hrt
  set Z := chartPush e w
  have hZ0 : ∀ z ∉ e.symm '' B, Z z = 0 := fun z hz => chartPush_eq_zero hw0 hz
  have hBM : IsCompact (e.symm '' B) := hBc.image_of_continuousOn (e.continuousOn_symm.mono hKt)
  have hwnorm : ∀ y, ‖w y‖ ≤ max C 0 * (2 * (x₂ * η)) := fun y => by
    have hb : ∀ s, ∀ z : EuclideanSpace ℝ (Fin (n + 1)), ‖perp z‖ < η →
        ‖pushField s x₀ x₁ hδ (x₂ • perp z) y‖ ≤ max C 0 * (x₂ * η) := fun s z hz => by
      refine (hC s hδ _ y).trans
        (mul_le_mul (le_max_left _ _) ?_ (norm_nonneg _) (le_max_right _ _))
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hx₂0]
      exact mul_le_mul_of_nonneg_left hz.le hx₂0.le
    calc ‖w y‖ ≤ max C 0 * (x₂ * η) + max C 0 * (x₂ * η) :=
          (norm_add_le _ _).trans (add_le_add (hb 1 y₁ hy₁.2.2.1) (hb (-1) y₂ hy₂.2.2.1))
      _ = _ := by ring
  have hZs := contMDiff_chartPush hc.mem_atlas ((contDiff_pushField (s := 1) (b := x₂ • perp y₁)
    (x₀ := x₀) (x₁ := x₁) hδ).add (contDiff_pushField hδ)) hKt hBc hw0
  have hY : ContMDiff (𝓡 (n + 1)) (𝓡 (n + 1)).tangent ∞
      fun z => (⟨z, X z + Z z⟩ : TangentBundle (𝓡 (n + 1)) M) := hX.add_section hZs
  have hsmall : ∀ z ∈ e.symm '' B, |differential (𝓡 (n + 1)) 𝓘(ℝ, ℝ) f z (Z z)| <
      differential (𝓡 (n + 1)) 𝓘(ℝ, ℝ) f z (X z) := by
    rintro _ ⟨y, hy, rfl⟩
    have hys := e.map_target (hKt hy)
    rw [hdf _ hys, hdf _ hys, differential_chartPush hc.mem_atlas w hys,
      hc.differential_eq_saddleField hys, e.right_inv (hKt hy)]
    refine lt_of_le_of_lt ?_ (lt_of_lt_of_le hη2 (hc' y hy))
    rw [← Real.norm_eq_abs, mul_assoc]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul ((hL y hy).trans (le_max_left _ _))
      (hwnorm y) (norm_nonneg _) (le_max_right _ _))
  refine ⟨Z, e.symm '' B, hZs, hBM, ?_, hZ0, hsmall, fun ψ hψ x hxp hx => ?_⟩
  · refine disjoint_left.2 ?_
    rintro _ ⟨y, hy, rfl⟩
    exact (hr (hBr hy)).2
  · -- the two points flow onto the two branches and come from sources
    have hpast : ∀ {y}, f (e.symm y) < m → ∀ t ≤ 0, ψ t (e.symm y) = φ t (e.symm y) := by
      intro y hym t ht
      have hε' : ∀ᶠ ε in 𝓝[>] (0 : ℝ), f (φ ε (e.symm y)) < m :=
        ((hf.continuous.comp
          (hφ.continuous.comp (continuous_id.prodMk continuous_const))).tendsto'
          0 _ (by simp [hφ.map_zero])).mono_left nhdsWithin_le_nhds (eventually_lt_nhds hym)
      obtain ⟨ε, hε0, hε⟩ := (eventually_mem_nhdsWithin.and hε').exists
      rw [mem_Ioi] at hε0
      refine hφ.eqOn_of_forall_eq hψ hY (a := t - 1) (b := ε) ⟨by linarith, hε0⟩
        (fun u hu => ?_) ⟨by linarith, by linarith⟩
      rw [hZ0 _ ?_, add_zero]
      rintro ⟨z, hz, hzu⟩
      have := hmono (e.symm y) hu.2.le
      simp only [← hzu] at this
      linarith [hBm z hz]
    have hYw : ∀ z ∈ e.source, differential (𝓡 (n + 1)) (𝓡 (n + 1)) e z (X z + Z z) =
        saddleField (e z) + w (e z) := fun z hz => by
      rw [map_add, hc.differential_eq_saddleField hz, differential_chartPush hc.mem_atlas w hz]
    have hfut : ∀ {s y}, s = 1 ∨ s = -1 → s * y 0 = x₂ → ‖perp y‖ < η →
        (∀ z, 0 < s * z 0 → w z = pushField s x₀ x₁ hδ (x₂ • perp y) z) →
        ∀ T, 0 ≤ T → x₂ * exp (-T) ≤ x₀ → ψ T (e.symm y) = e.symm (ax s (x₂ * exp (-T))) := by
      intro s y hs hy0 hyη hw T hT hT₀
      have hss : s * s = 1 := by rcases hs with e | e <;> simp [e]
      have hb : ‖x₂ • perp y‖ / x₀ ≤ x₂ * η / x₀ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hx₂0]
        gcongr
      refine flow_eq_pushCurve hc hY hψ hrt hs hx01 hx₀0 hx₁2 (by linarith) hδ
        (by simp [perp_apply_zero]) (hb.trans (hη1.trans (min_le_left _ _)))
        (hb.trans (hη1.trans (min_le_right _ _))) hYw hw ?_ hT hT₀
      rw [smul_smul, inv_mul_cancel₀ hx₂0.ne', one_smul, ← hy0, ← mul_assoc, hss, one_mul,
        smul_single_add_perp]
    have hw1 : ∀ z : EuclideanSpace ℝ (Fin (n + 1)), 0 < 1 * z 0 →
        w z = pushField 1 x₀ x₁ hδ (x₂ • perp y₁) z := fun z hz => by
      simp only [w]
      rw [pushField_eq_zero (s := -1) hx01 hδ fun hb => by linarith [hb.1.1], add_zero]
    have hw2 : ∀ z : EuclideanSpace ℝ (Fin (n + 1)), 0 < -1 * z 0 →
        w z = pushField (-1) x₀ x₁ hδ (x₂ • perp y₂) z := fun z hz => by
      simp only [w]
      rw [pushField_eq_zero (s := 1) hx01 hδ fun hb => by linarith [hb.1.1], zero_add]
    -- the orbit of `x` meets the axis in the unchanged part of the chart
    set ρ := x₀ / 2 with hρ
    have hρ0 : 0 < ρ := half_pos hx₀0
    have hρB : ∀ y ∈ coordBox ρ, y ∉ B := by
      intro y hy hyB
      rcases hyB with hyB | hyB <;> linarith [hyB.1.1, (abs_le.1 (hy 0)).1, (abs_le.1 (hy 0)).2]
    have hc₂ := hc.congr hBM.isClosed.isOpen_compl
      (fun hpB => hcrit p hpB ((hc.eq_zero_iff hc.mem_source).2 rfl))
      (show EqOn (fun z => X z + Z z) X (e.symm '' B)ᶜ from fun z hz => by
        simp only [hZ0 z hz, add_zero])
    have hρr : (coordBox ρ : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ coordBox r :=
      fun y hy l => (hy l).trans (by linarith)
    have hρt : coordBox ρ ⊆ (e.restr (e.symm '' B)ᶜ).target := fun y hy => by
      refine ⟨hrt (hρr hy), ?_⟩
      change e.symm y ∈ interior (e.symm '' B)ᶜ
      rw [hBM.isClosed.isOpen_compl.interior_eq]
      rintro ⟨y', hy', e'⟩
      exact hρB y hy (e.symm.injOn (hKt hy') (hrt (hρr hy)) e' ▸ hy')
    obtain ⟨t₁, ht₁, ht₁r, ht₁0⟩ := (hc₂.tendsto_atTop_iff hψ hY hρ0 hρt).1 hx
    rw [e.restr_source' _ hBM.isClosed.isOpen_compl] at ht₁
    set u := e (ψ t₁ x) 0
    have haxis : e (ψ t₁ x) = u • EuclideanSpace.single 0 1 := by
      ext l
      rcases eq_or_ne l 0 with rfl | hl
      · simp [u]
      · simpa [hl] using ht₁0 l (morseSign_one_of_ne hl)
    have hu : u ≠ 0 := fun hu0 => hxp <| by
      rw [hu0, zero_smul, ← hc.map_center] at haxis
      have := congrArg (ψ (-t₁)) (e.injOn ht₁.1 hc.mem_source haxis)
      rwa [hψ.neg_apply, hc₂.flow_center hψ hY] at this
    obtain ⟨s, hs, hsu⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ u = s * |u| := by
      rcases lt_or_gt_of_ne hu with h' | h'
      · exact ⟨-1, Or.inr rfl, by rw [abs_of_neg h']; ring⟩
      · exact ⟨1, Or.inl rfl, by rw [abs_of_pos h', one_mul]⟩
    set T := log (x₂ / ρ)
    have hT0 : 0 ≤ T := log_nonneg (by rw [one_le_div hρ0]; linarith)
    have hT' : x₂ * exp (-T) = ρ := by
      rw [exp_neg, exp_log (div_pos hx₂0 hρ0), inv_div]
      field_simp
    obtain ⟨y, hym, hq, hyT⟩ : ∃ y, f (e.symm y) < m ∧ e.symm y ∈ D ∧
        ψ T (e.symm y) = e.symm (ax s ρ) := by
      rcases hs with rfl | rfl
      · exact ⟨y₁, hy₁.2.2.2.1, hy₁.2.2.2.2,
          hT' ▸ hfut (Or.inl rfl) hy₁.2.1 hy₁.2.2.1 hw1 T hT0 (by linarith)⟩
      · exact ⟨y₂, hy₂.2.2.2.1, hy₂.2.2.2.2,
          hT' ▸ hfut (Or.inr rfl) hy₂.2.1 hy₂.2.2.1 hw2 T hT0 (by linarith)⟩
    set τ := log (ρ / |u|)
    have hlin : linFlow 1 τ (ax s ρ) = e (ψ t₁ x) := by
      rw [haxis]
      ext l
      rcases eq_or_ne l 0 with rfl | hl
      · simp only [linFlow_apply, morseSign, τ, ax]
        simp [exp_neg, exp_log (div_pos hρ0 (abs_pos.2 hu))]
        rw [hsu]
        field_simp
        simp [abs_mul]
        rcases hs with rfl | rfl <;> simp
      · simp [ax, hl]
    have haxρ : ax s ρ ∈ coordBox ρ := fun l => by
      rcases eq_or_ne l 0 with rfl | hl
      · rcases hs with rfl | rfl <;> simp [ax, abs_of_pos hρ0]
      · simp [ax, hl, hρ0.le]
    have hflow : ψ τ (ψ T (e.symm y)) = ψ t₁ x := by
      rw [hyT]
      have := hc₂.flow_symm hψ hY hρt haxρ (hlin ▸ ht₁r : linFlow 1 τ (ax s ρ) ∈ coordBox ρ)
      rw [show ψ τ (e.symm (ax s ρ)) = e.symm (linFlow 1 τ (ax s ρ)) from this, hlin,
        e.left_inv ht₁.1]
    refine ⟨e.symm y, τ + T - t₁, hq, ?_, hpast hym⟩
    rw [sub_eq_neg_add, hψ.map_add, hψ.map_add, hflow, hψ.neg_apply]

end Sutured.EndFlow
