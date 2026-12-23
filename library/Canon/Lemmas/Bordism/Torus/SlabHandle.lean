/-
A slab with one critical point.
-/
import Canon.Lemmas.Bordism.Torus.HandleSplit
import Canon.Lemmas.Bordism.Torus.SlabComposite
import Canon.Lemmas.Bordism.Torus.SlabHandlePiece
import Canon.Lemmas.Bordism.Torus.SlabRefunction
import Canon.Lemmas.Bordism.Torus.SlabRegular
import Canon.Lemmas.Bordism.Torus.SlabSplit
import Canon.Lemmas.Bordism.Torus.SlabSubmersion

/-!
# A slab with one critical point

A cell whose second function has one critical point over the box, exactly quadratic in a chart,
is, up to a path, a composite of regular slabs and one slab that is cut in the first direction
into a regular part and the union of a regular part and a handle.  So its value is an invertible
2-morphism when the handles have invertible values.

## Main results

* `HigherBord.StructuredSubset.IsTame.invVert_of_criticalPoint`: this conclusion.
-/

open Bundle Set Function Filter Metric CategoryTheory Simplicial Opposite HigherCat
  HigherCat.TwoFold
open scoped ContDiff Topology

namespace HigherBord

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1)}
  {Z : (symmMonoidalFun (PBordStrGamma F E n (1 + 1)) C).Obj}

/-- The slab round a critical value after the first function has been changed: cut at `c` it is
a regular part beside the union of a regular part and a handle. -/
private theorem invVert_of_split (hC : IsSymmetricMonoidalComplete C)
    (N : StructuredSubset F E n V) {p : V} (D : GraphChart n N.carrier p) {s t : V → ℝ}
    (hs : ContDiff ℝ ∞ s) (ht : ContDiff ℝ ∞ t) {Q G : EuclideanSpace ℝ (Fin n) → ℝ}
    (hQ : ContDiff ℝ ∞ Q) (hG : ContDiff ℝ ∞ G)
    (hQh : ∀ (a : ℝ) (u : EuclideanSpace ℝ (Fin n)), Q (a • u) = a ^ 2 * Q u)
    (hGb : ∀ u, -3 < G u) (hG0 : G 0 < 0) (hR : IsCompact {u | |Q u| ≤ 1 ∧ G u ≤ 1})
    (hsub : ∀ u, |Q u| ≤ 1 → |G u| ≤ 1 / 4 → Surjective ((fderiv ℝ G u).prod (fderiv ℝ Q u)))
    (hH : ∀ N₀ : StructuredSubset F E n (EuclideanSpace ℝ (Fin n)), N₀.carrier = univ →
      ∀ h : N₀.Fits (pairMap G Q) (Cuts.around (Cuts.two (-9 / 2) 0 (by norm_num))
        (Cuts.two (-3 / 4) (3 / 4) (by norm_num)) (show (0 : ℝ) < 1 / 4 by norm_num)),
        InvVert C Z (N₀.cell _ (contDiff_pairMap hG hQ) _ h))
    (htQ : ∀ u ∈ ball 0 D.radius, t (D.param u) = t p + Q u)
    {s₀ : V → ℝ} (hs₀ : Continuous s₀)
    {a κ x₀ c x₁ m₁ h r : ℝ} (ha : 0 < a) (hκ : 0 < κ) (hr : 0 < r) (hrh : r < h)
    (hrκ : r ≤ κ / 8) (hrG : r < -(κ * G 0)) (hha : h + r ≤ a ^ 2) (hxc : x₀ ≤ c) (hcx : c ≤ x₁)
    (hττ : t p - h ≤ t p + h) (hrm : c + r < m₁) (hm₁p : m₁ < s₀ p)
    (hσ : ∀ u, |Q u| ≤ 1 → G u ≤ 1 → a • u ∈ ball 0 D.radius ∧ m₁ < s₀ (D.param (a • u)) ∧
      x₀ + r < c + κ * G u ∧ ∀ᶠ v in 𝓝 u, s (D.param (a • v)) = c + κ * G v)
    (hT : N.IsTame s t (Cuts.three x₀ c x₁ hxc hcx) (Cuts.two (t p - h) (t p + h) hττ) r)
    (hreg : ∀ v ∈ N.closedBox s t (Cuts.three x₀ c x₁ hxc hcx)
      (Cuts.two (t p - h) (t p + h) hττ) r, v ≠ p → N.IsSubmersiveAt t v)
    (hleft : ∀ v ∈ N.closedBox s t (Cuts.three x₀ c x₁ hxc hcx)
      (Cuts.two (t p - h) (t p + h) hττ) r, s v ≤ c + r →
      (s₀ v ≤ c + r) ∨ ∃ u, |Q u| ≤ 1 ∧ G u ≤ 1 / 8 ∧ D.param (a • u) = v)
    (h' : N.Fits (pairMap s t) (Cuts.around (Cuts.two x₀ x₁ (hxc.trans hcx))
      (Cuts.two (t p - h) (t p + h) hττ) hr)) :
    InvVert C Z (N.cell _ (contDiff_pairMap hs ht) _ h') := by
  set σ : EuclideanSpace ℝ (Fin n) → V := fun u => D.param (a • u) with hσdef
  set g : V → EuclideanSpace ℝ (Fin n) := fun v => a⁻¹ • D.proj (v - p)
  have hgσ : ∀ u, g (σ u) = u := fun u => by
    simp only [g, σ, D.proj_param, smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
  have hσc : Continuous σ := D.contDiff_param.continuous.comp (continuous_const_smul a)
  set y := Cuts.two (t p - h) (t p + h) hττ
  set K := N.closedBox s t (Cuts.three x₀ c x₁ hxc hcx) y r
  have hσ0 : |Q 0| ≤ 1 ∧ G 0 ≤ 1 := ⟨by simp [show Q 0 = 0 by simpa using hQh 0 0], by linarith⟩
  have hsp : s p = c + κ * G 0 := by
    have := (hσ 0 hσ0.1 hσ0.2).2.2.2.self_of_nhds
    simpa [D.param_zero] using this
  refine N.invVert_cell_of_horizontal hs ht hr hC hxc hcx (hT.fits hs ht hr) (fun hl => ?_)
    (fun hf => ?_) h'
  · -- the left part
    -- the scaled ball and the part of the chart over it
    obtain ⟨ρ, hρ, hρa, hρR⟩ : ∃ ρ : ℝ, 0 < ρ ∧ a * ρ < D.radius ∧
        ∀ u, |Q u| ≤ 1 → G u ≤ 1 → ‖u‖ < ρ := by
      obtain ⟨u₀, hu₀, hmax⟩ := hR.exists_isMaxOn ⟨0, hσ0⟩ continuous_norm.continuousOn
      have hu₀r : a * ‖u₀‖ < D.radius := by
        simpa [norm_smul, abs_of_pos ha] using! (hσ u₀ hu₀.1 hu₀.2).1
      refine ⟨(‖u₀‖ + D.radius / a) / 2, ?_, ?_, fun u hu hu' => ?_⟩
      · linarith [norm_nonneg u₀, div_pos D.radius_pos ha]
      · rw [show a * ((‖u₀‖ + D.radius / a) / 2) = (a * ‖u₀‖ + D.radius) / 2 by field_simp]
        linarith
      · have hle : ‖u‖ ≤ ‖u₀‖ := hmax ⟨hu, hu'⟩
        have : ‖u₀‖ < D.radius / a := by rw [lt_div_iff₀ ha]; linarith
        linarith
    let O : Set (EuclideanSpace ℝ (Fin n)) :=
      {u | ∀ᶠ v in 𝓝 u, s (σ v) = c + κ * G v} ∩ (ball 0 ρ ∩ (s₀ ∘ σ) ⁻¹' Ioi m₁)
    have hO : IsOpen O := isOpen_setOfPred_eventually_nhds.inter
      (isOpen_ball.inter (isOpen_Ioi.preimage (hs₀.comp hσc)))
    have hRO : ∀ u, |Q u| ≤ 1 → G u ≤ 1 / 8 → u ∈ O := fun u hu hu' => by
      obtain ⟨-, hm, -, hev⟩ := hσ u hu (by linarith)
      exact ⟨hev, mem_ball_zero_iff.2 (hρR u hu (by linarith)), hm⟩
    set U₂ : Set V := D.nhd ∩ g ⁻¹' O with hU₂def
    have hU₂ : IsOpen U₂ := D.isOpen_nhd.inter (hO.preimage
      ((D.proj.continuous.comp (continuous_id.sub continuous_const)).const_smul a⁻¹))
    set U₁ : Set V := s₀ ⁻¹' Iio m₁
    have hU₁ : IsOpen U₁ := isOpen_Iio.preimage hs₀
    have hmem₂ : ∀ v ∈ N.carrier ∩ U₂, m₁ < s₀ v := fun v ⟨hv, hvn, hvO⟩ => by
      obtain ⟨-, he⟩ := D.param_proj hv hvn
      have : σ (g v) = v := by
        simp only [σ, g, smul_smul, mul_inv_cancel₀ ha.ne', one_smul, he]
      simpa [this] using hvO.2.2
    -- the two closed parts
    let K₂ : Set V := σ '' {u | |Q u| ≤ 1 ∧ G u ≤ 1 / 8}
    have hK₂ : IsCompact K₂ := (hR.of_isClosed_subset
      ((isClosed_le hQ.continuous.abs continuous_const).inter
        (isClosed_le hG.continuous continuous_const))
      fun u hu => ⟨hu.1, le_trans hu.2 (by norm_num)⟩).image hσc
    have hK₂U : K₂ ⊆ U₂ := by
      rintro _ ⟨u, hu, rfl⟩
      exact ⟨(D.param_mem (hσ u hu.1 (by linarith [hu.2])).1).2,
        show g (σ u) ∈ O by rw [hgσ]; exact hRO u hu.1 hu.2⟩
    have hdich : ∀ v ∈ N.carrier,
        (Cuts.around (Cuts.two x₀ c hxc) y hr).InBox (pairMap s t v) →
        v ∈ s₀ ⁻¹' Iic (c + r) ∨ v ∈ K₂ := fun v hv hb => by
      obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := Cuts.inBox_around_iff.1 hb
      replace h₂ : s v < c + r := h₂
      have hvK : v ∈ K :=
        ⟨hv, ⟨le_of_lt h₁, show s v ≤ x₁ + r by linarith⟩, le_of_lt h₃, le_of_lt h₄⟩
      rcases hleft v hvK h₂.le with h₅ | ⟨u, hu, hu', rfl⟩
      · exact Or.inl h₅
      · exact Or.inr ⟨u, ⟨hu, hu'⟩, rfl⟩
    have hK₁U : s₀ ⁻¹' Iic (c + r) ⊆ U₁ := fun v hv =>
      show s₀ v < m₁ from lt_of_le_of_lt hv hrm
    have hdisj : ∀ v ∈ N.carrier, v ∈ U₁ → v ∈ U₂ → False := fun v hv h₁ h₂ => by
      exact lt_asymm (show s₀ v < m₁ from h₁) (hmem₂ v ⟨hv, h₂⟩)
    have hl₁ : (N.restrict U₁ hU₁).Fits (pairMap s t) (Cuts.around (Cuts.two x₀ c hxc) y hr) :=
      hl.restrict_of_subset hU₁ (isClosed_Iic.preimage hs₀) hK₁U fun v hv hb =>
        (hdich v hv.1 hb).resolve_right fun h => hdisj v hv.1 hv.2 (hK₂U h)
    have hl₂ : (N.restrict U₂ hU₂).Fits (pairMap s t) (Cuts.around (Cuts.two x₀ c hxc) y hr) :=
      hl.restrict_of_subset hU₂ hK₂.isClosed hK₂U fun v hv hb =>
        (hdich v hv.1 hb).resolve_left fun h => hdisj v hv.1 (hK₁U h) hv.2
    refine N.invVert_cell_of_two_pieces hC _ hl hU₁ hU₂ ?_
      (fun v hv hb => (hdich v hv hb).imp (fun h => hK₁U h) fun h => hK₂U h) hl₁ hl₂ ?_ ?_
    · exact Set.disjoint_left.2 fun v h₁ h₂ => hdisj v h₁.1 h₁.2 h₂.2
    · refine StructuredSubset.invVert_cell_pairMap_of_submersive hC _ hs ht hl₁ fun v hv hb => ?_
      obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := Cuts.inBox_around_iff.1 hb
      have hvK : v ∈ K := ⟨hv.1,
        ⟨le_of_lt h₁, show s v ≤ x₁ + r by linarith [show s v < c + r from h₂]⟩,
        le_of_lt h₃, le_of_lt h₄⟩
      have hvp : v ≠ p := by
        rintro rfl
        have : s₀ v < m₁ := hv.2
        linarith
      obtain ⟨u, hu, hne⟩ := hreg v hvK hvp
      exact ⟨u, (tangentSpace_inter_of_isOpen hU₁ hv.2).symm ▸ hu, hne⟩
    · exact N.invVert_restrict_of_handle hC D hs ht hQ hG hQh hGb hR hsub hH htQ ha hκ hr hrh hrκ
        hha hxc hττ (fun u hu hu' => (hσ u hu hu').2.2.1) hO (fun u hu => hu.1.self_of_nhds) hρ hρa
        (fun u hu => (mem_ball_zero_iff.1 hu.2.1).le) hRO hU₂ hU₂def hl₂
  · -- the right part
    refine N.invVert_cell_pairMap_of_submersive hC hs ht hf fun v hv hb => ?_
    obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := Cuts.inBox_around_iff.1 hb
    replace h₁ : c - r < s v := h₁
    refine hreg v ⟨hv, ⟨show x₀ - r ≤ s v by linarith, le_of_lt h₂⟩, le_of_lt h₃, le_of_lt h₄⟩ ?_
    rintro rfl
    linarith

/-- **A slab with one critical point.**  If the handles have invertible values, so has a cell
whose second function has over the closed box one critical point, inside it, with a chart in which
it is exactly quadratic. -/
theorem StructuredSubset.IsTame.invVert_of_criticalPoint (hC : IsSymmetricMonoidalComplete C)
    (hHandle : HasInvertibleHandles C Z) {N : StructuredSubset F E n V} {s t : V → ℝ}
    (hs : ContDiff ℝ ∞ s) (ht : ContDiff ℝ ∞ t) {x y : Fin (1 + 1) →o ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hT : N.IsTame s t x y δ) {p : V} (hsp : x 0 + δ < s p ∧ s p < x 1 - δ)
    (htp : y 0 + δ < t p ∧ t p < y 1 - δ)
    (hreg : ∀ v ∈ N.closedBox s t x y δ, v ≠ p → N.IsSubmersiveAt t v)
    (D : GraphChart n N.carrier p) (w : Fin n → ℝ) (hw : ∀ i, w i = 1 ∨ w i = -1)
    (htQ : ∀ u ∈ ball 0 D.radius, t (D.param u) = t p + ∑ i, w i * u i ^ 2) :
    InvVert C Z (N.cell _ (contDiff_pairMap hs ht) _ (hT.fits hs ht hδ)) := by
  obtain ⟨G, hG, hGb, hG0, hR, hsub, hH⟩ := hHandle w hw
  set Q : EuclideanSpace ℝ (Fin n) → ℝ := fun u => ∑ i, w i * u i ^ 2
  have hQ : ContDiff ℝ ∞ Q := contDiff_sum_mul_sq w
  have hQh : ∀ (a : ℝ) (u : EuclideanSpace ℝ (Fin n)), Q (a • u) = a ^ 2 * Q u := fun a u => by
    simp only [Q, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp; ring
  -- split off the scaled region
  obtain ⟨a, κ, s', W, ha, hκ, hs', hW, hWO, hout, hin, hnear, hlevel⟩ :=
    D.exists_handleSplit hs ht hQ hG htQ hQh hR
      (fun u hu hu' => hsub u hu (by rw [hu']; norm_num)) (m₀ := x 0 + δ / 4) (c := x 0 + δ / 2)
      (m₁ := x 0 + 3 * δ / 4) (m₂ := x 1 - δ / 4) (by linarith) (by linarith) (by linarith [hsp.1])
      (by linarith [hsp.2]) (isOpen_Ioo.preimage ht.continuous : IsOpen (t ⁻¹' Ioo (y 0) (y 1)))
      ⟨by linarith [htp.1], by linarith [htp.2]⟩
  set c := x 0 + δ / 2 with hcdef
  have hinM : ∀ v ∈ N.carrier ∩ W, s v ∈ Ioo (x 0 + δ / 4) (x 1 - δ / 4) ∧
      s' v ∈ Ioo (x 0 + δ / 4) (x 1 - δ / 4) := fun v hv => by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hin v hv
    exact ⟨⟨by linarith, h₂⟩, h₃, h₄⟩
  obtain ⟨T₀, -⟩ := hT.exists_refunction hs hs' ht hδ hW.isClosed hout hinM (r := δ / 4)
    (by linarith) le_rfl
  -- the slab
  obtain ⟨h, hh, hha, hhδ⟩ : ∃ h : ℝ, 0 < h ∧ 2 * h ≤ a ^ 2 ∧ 2 * h ≤ δ :=
    ⟨min (a ^ 2) δ / 2, by positivity, by linarith [min_le_left (a ^ 2) δ],
      by linarith [min_le_right (a ^ 2) δ]⟩
  set τ := t p
  set K : Set V := N.carrier ∩ {v | s' v ∈ Icc (x 0 - δ / 4) (x 1 + δ / 4) ∧
    t v ∈ Icc (τ - 2 * h) (τ + 2 * h)} with hKdef
  have hKbox : K ⊆ N.closedBox s' t x y (δ / 4) := fun v hv => ⟨hv.1, hv.2.1,
    ⟨by linarith [hv.2.2.1, htp.1], show t v ≤ y 1 + δ / 4 by linarith [hv.2.2.2, htp.2]⟩⟩
  have hK : IsCompact K :=
    N.isCompact_setOf_mem_Icc hs'.continuous ht.continuous T₀.isCompact (fun v hv => hv.1)
      fun v hv h₁ h₂ => hKbox ⟨hv, h₁, h₂⟩
  have hbox : ∀ v ∈ N.closedBox s' t x y (δ / 4), v ∈ N.closedBox s t x y δ := by
    intro v ⟨hv, hsv, htv⟩
    refine ⟨hv, ?_, ⟨by linarith [htv.1], by linarith [htv.2]⟩⟩
    by_cases hvW : v ∈ W
    · obtain ⟨⟨h₁, h₂⟩, -⟩ := hinM v ⟨hv, hvW⟩
      exact ⟨by linarith, show s v ≤ x 1 + δ by linarith⟩
    · rw [← hout v hvW]
      exact ⟨by linarith [hsv.1],
          show s' v ≤ x 1 + δ by linarith [show s' v ≤ x 1 + δ / 4 from hsv.2]⟩
  have hjc : ∀ v ∈ K, s' v = c → N.IsJointlySubmersiveAt s' t v := by
    intro v hv hvc
    rcases (hlevel v hv.1 (abs_le.2 ⟨by linarith [hv.2.2.1], by linarith [hv.2.2.2]⟩)).2 hvc with
      ⟨hvW, hsc⟩ | hj
    · have he : s' =ᶠ[𝓝 v] s := by
        filter_upwards [hW.isClosed.isOpen_compl.mem_nhds hvW] with u hu
        exact hout u hu
      simp only [IsJointlySubmersiveAt, he.fderiv_eq]
      exact hT.jointly v (hbox v (hKbox hv)) ⟨0, by
        rw [hsc, hcdef, add_sub_cancel_left, abs_of_pos (by linarith)]; linarith⟩
    · exact hj
  obtain ⟨η, hη, hηj⟩ := N.exists_radius_isJointlySubmersiveAt hs' ht hK (fun v hv => hv.1) hjc
  -- the two parts below the level
  obtain ⟨η', hη', hηl⟩ : ∃ η' : ℝ, 0 < η' ∧ ∀ v ∈ K, s' v ≤ c + η' →
      v ∈ s ⁻¹' Iio (x 0 + 3 * δ / 4) ∨
        v ∈ D.nhd ∩ {v | ∀ᶠ u in 𝓝 (a⁻¹ • D.proj (v - p)),
          s' (D.param (a • u)) = c + κ * G u} := by
    let U : Set V := s ⁻¹' Iio (x 0 + 3 * δ / 4) ∪ (D.nhd ∩ {v | ∀ᶠ u in
      𝓝 (a⁻¹ • D.proj (v - p)), s' (D.param (a • u)) = c + κ * G u})
    have hU : IsOpen U := (isOpen_Iio.preimage hs.continuous).union (D.isOpen_nhd.inter
      (isOpen_setOfPred_eventually_nhds.preimage
        ((D.proj.continuous.comp (continuous_id.sub continuous_const)).const_smul a⁻¹)))
    rcases (K \ U).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun v hv _ => sdiff_eq_empty.1 he hv⟩
    · obtain ⟨z, hz, hmin⟩ := (hK.diff hU).exists_isMinOn hne hs'.continuous.continuousOn
      have hzc : c < s' z := by
        refine not_le.1 fun hle => hz.2 ?_
        rcases (hlevel z hz.1.1 (abs_le.2 ⟨by linarith [hz.1.2.2.1], by
          linarith [hz.1.2.2.2]⟩)).1 hle with ⟨-, h₁⟩ | ⟨u, hu, hu', rfl⟩
        · exact Or.inl (show s z < x 0 + 3 * δ / 4 by linarith)
        · obtain ⟨hb, -, hev⟩ := hnear u hu (by linarith)
          refine Or.inr ⟨(D.param_mem hb).2, ?_⟩
          show ∀ᶠ v in 𝓝 (a⁻¹ • D.proj (D.param (a • u) - p)), _
          rwa [D.proj_param, smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
      refine ⟨(s' z - c) / 2, by linarith, fun v hv hle => by_contra fun hvU => ?_⟩
      have : s' z ≤ s' v := hmin ⟨hv, hvU⟩
      linarith
  obtain ⟨r, hr, hr₁, hr₂, hr₃, hr₄, hr₅, hr₆⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ δ / 8 ∧ r ≤ h / 2 ∧
      r ≤ κ / 8 ∧ r ≤ η ∧ r ≤ η' ∧ r ≤ -(κ * G 0) / 2 := by
    have hκG : 0 < -(κ * G 0) := by nlinarith
    refine ⟨min (min (δ / 8) (h / 2)) (min (min (κ / 8) η) (min η' (-(κ * G 0) / 2))), ?_⟩
    simp [hδ, hh, hκ, hη, hη', hκG]
  obtain ⟨T₁, hπ⟩ := hT.exists_refunction hs hs' ht hδ hW.isClosed hout hinM hr (by linarith)
  rw [invVert_congr hC hπ]
  have hx : Cuts.two (x 0) (x 1) (x.monotone (Fin.zero_le _)) = x :=
    OrderHom.ext _ _ (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
  have hy : Cuts.two (y 0) (y 1) (y.monotone (Fin.zero_le _)) = y :=
    OrderHom.ext _ _ (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
  have hsub₁ : N.closedBox s' t x y r ⊆ N.closedBox s t x y δ := fun v hv =>
    hbox v ⟨hv.1, ⟨by linarith [hv.2.1.1], by linarith [hv.2.1.2]⟩,
      ⟨by linarith [hv.2.2.1], by linarith [hv.2.2.2]⟩⟩
  have hτ₀ : y 0 ≤ τ - h := by linarith [htp.1]
  have hττ : τ - h ≤ τ + h := by linarith
  have hτ₁ : τ + h ≤ y 1 := by linarith [htp.2]
  have hne : ∀ v : V, h / 2 ≤ |t v - τ| → v ≠ p := fun v hv he => by
    rw [he, sub_self, abs_zero] at hv
    linarith
  -- vertical cuts
  have hvert : ∀ y₀ d y₂ : ℝ, ∀ (h₀ : y₀ ≤ d) (h₂ : d ≤ y₂), y 0 ≤ y₀ → y₂ ≤ y 1 →
      (∀ v, |t v - y₀| ≤ r ∨ |t v - d| ≤ r ∨ |t v - y₂| ≤ r → v ≠ p) →
      N.IsTame s' t x (Cuts.three y₀ d y₂ h₀ h₂) r := by
    intro y₀ d y₂ h₀ h₂ hy₀ hy₂ hp'
    have hs₃ : N.closedBox s' t x (Cuts.three y₀ d y₂ h₀ h₂) r ⊆ N.closedBox s' t x y r :=
      fun v hv => ⟨hv.1, hv.2.1, ⟨by linarith [show y₀ - r ≤ t v from hv.2.2.1],
        show t v ≤ y 1 + r by linarith [show t v ≤ y₂ + r from hv.2.2.2]⟩⟩
    refine T₁.mono hs'.continuous ht.continuous hs₃ (fun j v hv hj => T₁.jointly v (hs₃ hv) ⟨j, hj⟩)
      fun j v hv hj => hreg v (hsub₁ (hs₃ hv)) (hp' v ?_)
    fin_cases j
    exacts [Or.inl hj, Or.inr (Or.inl hj), Or.inr (Or.inr hj)]
  have hlow : N.IsTame s' t x (Cuts.three (y 0) (τ - h) (y 1) hτ₀ (hττ.trans hτ₁)) r :=
    hvert _ _ _ _ _ le_rfl le_rfl fun v hv => hne v <| by
      rcases hv with hv | hv | hv <;> obtain ⟨h₁, h₂⟩ := abs_le.1 hv <;> rw [le_abs]
      · exact Or.inr (by linarith [htp.1])
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith [htp.2])
  have hhigh : N.IsTame s' t x (Cuts.three (τ - h) (τ + h) (y 1) hττ hτ₁) r :=
    hvert _ _ _ _ _ hτ₀ le_rfl fun v hv => hne v <| by
      rcases hv with hv | hv | hv <;> obtain ⟨h₁, h₂⟩ := abs_le.1 hv <;> rw [le_abs]
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
      · exact Or.inl (by linarith [htp.2])
  have hwhole : ∀ hf : N.Fits (pairMap s' t)
      (Cuts.around x (Cuts.two (y 0) (y 1) (hτ₀.trans (hττ.trans hτ₁))) hr),
      InvVert C Z (N.cell _ (contDiff_pairMap hs' ht) _ hf) := by
    refine N.invVert_cell_of_vertical hs' ht hr hC hτ₀ (hττ.trans hτ₁) (hlow.fits hs' ht hr)
      (fun hf => ?_) (fun hf => ?_)
    · refine N.invVert_cell_pairMap_of_submersive hC hs' ht hf fun v hv hb => ?_
      obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := Cuts.inBox_around_iff.1 hb
      replace h₄ : t v < τ - h + r := h₄
      exact hreg v (hsub₁ ⟨hv, ⟨le_of_lt h₁, le_of_lt h₂⟩, le_of_lt h₃,
        show t v ≤ y 1 + r by linarith⟩) (hne v (le_abs.2 (Or.inr (by linarith))))
    refine N.invVert_cell_of_vertical hs' ht hr hC hττ hτ₁ (hhigh.fits hs' ht hr)
      (fun hf => ?_) (fun hf => ?_) hf
    swap
    · refine N.invVert_cell_pairMap_of_submersive hC hs' ht hf fun v hv hb => ?_
      obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := Cuts.inBox_around_iff.1 hb
      replace h₃ : τ + h - r < t v := h₃
      exact hreg v (hsub₁ ⟨hv, ⟨le_of_lt h₁, le_of_lt h₂⟩,
        show y 0 - r ≤ t v by linarith, le_of_lt h₄⟩) (hne v (le_abs.2 (Or.inl (by linarith))))
    -- the slab round the critical value, cut at `c`
    have hxc : x 0 ≤ c := by linarith
    have hcx : c ≤ x 1 := by linarith [hsp.1, hsp.2]
    have hsubK : N.closedBox s' t (Cuts.three (x 0) c (x 1) hxc hcx)
        (Cuts.two (τ - h) (τ + h) hττ) r ⊆ K := fun v ⟨hv, hsv, htv⟩ =>
      ⟨hv, ⟨by linarith [show x 0 - r ≤ s' v from hsv.1],
        by linarith [show s' v ≤ x 1 + r from hsv.2]⟩,
        ⟨by linarith [show τ - h - r ≤ t v from htv.1],
        by linarith [show t v ≤ τ + h + r from htv.2]⟩⟩
    have hsub₂ : N.closedBox s' t (Cuts.three (x 0) c (x 1) hxc hcx)
        (Cuts.two (τ - h) (τ + h) hττ) r ⊆ N.closedBox s' t x y r := fun v ⟨hv, hsv, htv⟩ =>
      ⟨hv, hsv, ⟨by linarith [show τ - h - r ≤ t v from htv.1],
        show t v ≤ y 1 + r by linarith [show t v ≤ τ + h + r from htv.2]⟩⟩
    have T₃ : N.IsTame s' t (Cuts.three (x 0) c (x 1) hxc hcx) (Cuts.two (τ - h) (τ + h) hττ)
        r := by
      refine T₁.mono hs'.continuous ht.continuous hsub₂ (fun j v hv hj => ?_) fun j v hv hj => ?_
      · fin_cases j
        exacts [T₁.jointly v (hsub₂ hv) ⟨0, hj⟩, hηj v (hsubK hv) (hj.trans hr₄),
          T₁.jointly v (hsub₂ hv) ⟨1, hj⟩]
      · refine hreg v (hsub₁ (hsub₂ hv)) (hne v ?_)
        obtain ⟨h₁, h₂⟩ := abs_le.1 hj
        fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Cuts.two_zero, Cuts.two_one] at h₁ h₂
        · exact le_abs.2 (Or.inr (by linarith))
        · exact le_abs.2 (Or.inl (by linarith))
    have key := invVert_of_split hC N D hs' ht hQ hG hQh hGb hG0 hR hsub hH htQ hs.continuous
      (x₀ := x 0) (c := c) (x₁ := x 1) (m₁ := x 0 + 3 * δ / 4) ha hκ hr (by linarith) hr₃
      (by nlinarith) (by linarith) hxc hcx hττ (by linarith) (by linarith [hsp.1])
      (fun u hu hu' => ?_) T₃ (fun v hv hvp => hreg v (hsub₁ (hsub₂ hv)) hvp) (fun v hv hle => ?_)
    · simp only [hx] at key
      exact key hf
    · obtain ⟨hb, hW', hev⟩ := hnear u hu hu'
      obtain ⟨h₁, -, h₂, -⟩ := hin _ ⟨(D.param_mem hb).1, hW'⟩
      rw [hev.self_of_nhds] at h₂
      exact ⟨hb, h₁, by linarith, hev⟩
    · rcases hηl v (hsubK hv) (by linarith) with h₁ | ⟨hvn, hev⟩
      · refine Or.inl ?_
        have hvW : v ∉ W := fun hvW => by
          have h₂ := (hin v ⟨hv.1, hvW⟩).1
          exact lt_asymm (show s v < x 0 + 3 * δ / 4 from h₁) h₂
        rwa [← hout v hvW]
      · obtain ⟨hball, he⟩ := D.param_proj hv.1 hvn
        set u := a⁻¹ • D.proj (v - p)
        have hau : a • u = D.proj (v - p) := by simp [u, smul_smul, ha.ne']
        have hσu : D.param (a • u) = v := by rw [hau, he]
        refine Or.inr ⟨u, ?_, ?_, hσu⟩
        · have h₁ : t v = τ + a ^ 2 * Q u := by
            rw [← hQh, ← hσu]
            exact htQ _ (hau ▸ hball)
          refine abs_le.2 ⟨?_, ?_⟩
          · exact le_of_mul_le_mul_left
              (by linarith [show τ - h - r ≤ t v from hv.2.2.1]) (pow_pos ha 2)
          · exact le_of_mul_le_mul_left
              (by linarith [show t v ≤ τ + h + r from hv.2.2.2]) (pow_pos ha 2)
        · have h₁ : s' v = c + κ * G u := by
            rw [← hσu]
            exact (show ∀ᶠ u' in 𝓝 u, _ from hev).self_of_nhds
          exact le_of_mul_le_mul_left (by linarith) hκ
  simp only [hy] at hwhole
  exact hwhole (T₁.fits hs' ht hr)

end HigherBord
