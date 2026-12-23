/-
Bands straightened near the cores of a crossing.
-/
import Canon.Bridge.Proofs.Skein.Marked.WindowBands

/-!
# Bands straightened on windows

A good link whose axis has windows along the two strands of a crossing, framed there by the
verticals of the chart, gives maps of the strips of its components which keep the cores, are
transversal to the framings, are thin bands of the link near the ends, and are the strips of the
crossing on the middles of the windows.

## Main results

* `Skein.MarkedBridge.IsTransversalAt.comp_width`: transversality survives a change of width.
* `Skein.MarkedBridge.exists_window_germ`: the straightened maps.
-/

noncomputable section

open Set Filter Function Canon Canon.Skein
open scoped Manifold ContDiff Topology

namespace Skein.MarkedBridge

open StripSurgery KRel

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] {n m : ℕ}

/-- Near a core the strip is the whole product. -/
theorem stripDom_eventuallyEq (k : Fin n ⊕ Fin m) (t : ℝ) :
    stripDom k =ᶠ[𝓝 ((t, 0) : ℝ × ℝ)] (coreDom k ×ˢ univ : Set (ℝ × ℝ)) := by
  cases k with
  | inl i => exact (show stripDom (m := m) (Sum.inl i) = coreDom (m := m) (Sum.inl i) ×ˢ univ from
      univ_prod_univ.symm) ▸ EventuallyEq.rfl
  | inr j =>
    filter_upwards [continuousAt_snd.eventually
      (Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) (show (0 : ℝ) < 1 by norm_num))] with p hp
    exact eq_iff_iff.2 ⟨fun h => ⟨h.1, mem_univ _⟩, fun h => ⟨h.1, hp⟩⟩

/-- A change of width keeps a band transversal. -/
theorem IsTransversalAt.comp_width {k : Fin n ⊕ Fin m} {G : ℝ × ℝ → F × ℝ}
    {h : ℝ × ℝ → ℝ} {t ρ : ℝ} {w : Vec3}
    (hw : IsTransversalAt (stripDom k) G t w) (ht : t ∈ coreDom k)
    (hG : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) thickeningModel G (stripDom k) (t, 0))
    (h0 : h (t, 0) = 0) (hh : HasFDerivAt h (ρ • ContinuousLinearMap.snd ℝ ℝ ℝ) (t, 0))
    (hρ : ρ ≠ 0) :
    IsTransversalAt (stripDom k) (fun p => G (p.1, h p)) t w := by
  set D : Set (ℝ × ℝ) := coreDom k ×ˢ univ
  have e : ∀ g : ℝ × ℝ → F × ℝ, mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel g (stripDom k) (t, 0) =
      mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel g D (t, 0) :=
    fun g => mfderivWithin_congr_set (stripDom_eventuallyEq k t)
  have hG' : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) thickeningModel G D ((t, 0) : ℝ × ℝ) :=
    (mdifferentiableWithinAt_congr_set (stripDom_eventuallyEq k t)).1 hG
  have hu : UniqueDiffWithinAt ℝ D ((t, 0) : ℝ × ℝ) := by
    refine UniqueDiffOn.prod ?_ uniqueDiffOn_univ _ ⟨ht, mem_univ _⟩
    cases k with
    | inl i => exact uniqueDiffOn_univ
    | inr j => exact uniqueDiffOn_Icc zero_lt_one
  have hΛ : HasFDerivAt (fun p : ℝ × ℝ => (p.1, h p)) ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (ρ • ContinuousLinearMap.snd ℝ ℝ ℝ)) (t, 0) := hasFDerivAt_fst.prodMk hh
  have hm : MapsTo (fun p : ℝ × ℝ => (p.1, h p)) D D := fun p hp => ⟨hp.1, mem_univ _⟩
  have hd : ∀ u, (mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel (fun p => G (p.1, h p)) D (t, 0) u :
      Vec3) = mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel G D (t, 0) (u.1, ρ * u.2) := by
    intro u
    have hc := mfderivWithin_comp (I := 𝓘(ℝ, ℝ × ℝ)) ((t, 0) : ℝ × ℝ) (g := G)
      (f := fun p : ℝ × ℝ => (p.1, h p)) (by rw [h0]; exact hG')
      hΛ.differentiableAt.mdifferentiableAt.mdifferentiableWithinAt hm hu.uniqueMDiffWithinAt
    rw [mfderivWithin_eq_fderivWithin, hΛ.hasFDerivWithinAt.fderivWithin hu] at hc
    rw [show (fun p : ℝ × ℝ => G (p.1, h p)) = G ∘ fun p => (p.1, h p) from rfl, hc, h0]
    rfl
  unfold IsTransversalAt at hw ⊢
  rw [e] at hw ⊢
  erw [hd ((1 : ℝ), (0 : ℝ)), hd ((0 : ℝ), (1 : ℝ))]
  simp only [mul_zero, mul_one]
  have h2 : (mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel G D (t, 0) ((0 : ℝ), ρ) : Vec3) =
      ρ • (mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel G D (t, 0) ((0 : ℝ), (1 : ℝ)) : Vec3) :=
    (congrArg (fun u => (mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel G D (t, 0) u : Vec3))
      (by simp : ((0 : ℝ), ρ) = ρ • ((0 : ℝ), (1 : ℝ)))).trans (map_smul _ _ _)
  rw [h2]
  exact linearIndependent_smul_middle hw hρ

variable [IsManifold (𝓡∂ 2) ∞ F] {B : Set F} {c : Fin n → ℝ × ℝ → F × ℝ}
  {a : Fin m → ℝ × ℝ → F × ℝ} {loop : Fin n → ℝ → FramedPoint F}
  {arc : Fin m → ℝ → FramedPoint F} {φ : EuclideanSpace ℝ (Fin 3) → F × ℝ}
  {ι : Fin 2 → Fin n ⊕ Fin m} {τ v : Fin 2 → ℝ}

/-- The bands of a good link are transversal to the framings of an axis along their middles. -/
theorem IsAxis.isTransversalAt (h : IsGoodParam B c a) (hT : IsAxis B c a loop arc)
    (h0 : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (arc j t).proj = a j (t, 0)) {k : Fin n ⊕ Fin m} {t : ℝ}
    (ht : t ∈ coreDom k) :
    IsTransversalAt (stripDom k) (Sum.elim c a k) t (curveVector loop arc k t) := by
  cases k with
  | inl i => exact isTransversalAt_inl_iff.2 (hT.2.2.1 i t)
  | inr j =>
    have hz : coreLevel B (a j) = fun _ => 0 := coreLevel_eq_zero (h.1.2.2.1 j) fun b => by
      rw [← h0 j _ (endTime_mem b)]
      exact hT.1.end_mem j b
    have := (hT.2.2.2.2 j).2.1 t ht
    rw [hz] at this
    exact isTransversalAt_inr_iff.2 this

/-- **Straightened maps of the strips.** -/
theorem exists_window_germ (h : IsGoodParam B c a) (hT : IsAxis B c a loop arc)
    (h0 : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (arc j t).proj = a j (t, 0))
    (hemb : Topology.IsOpenEmbedding φ) (hsm : ContMDiff (𝓡 3) thickeningModel ∞ φ)
    (hbij : ∀ p, Bijective (mfderiv (𝓡 3) thickeningModel φ p))
    (hint : ∀ p, (𝓡∂ 2).IsInteriorPoint (φ p).1)
    (hW : IsWindows φ (curvePoint loop arc) ι τ v)
    (hvert : ∀ w X, |X| ≤ 39 / 10 → ∃ d : ℝ, d ≠ 0 ∧
      curveVector loop arc (ι w) (τ w + v w * X) =
        d • mfderiv (𝓡 3) thickeningModel φ (crossStrip w (X, 0)) Canon.Skein.vertical) :
    ∃ (G : Fin n ⊕ Fin m → ℝ × ℝ → F × ℝ) (e : Fin 2 → ℝ) (ρ : ℝ), 0 < ρ ∧ ρ ≤ 1 / 2 ∧
      (∀ w, |e w| = 1) ∧
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ (G k) (coreDom k ×ˢ univ)) ∧
      (∀ i t s, G (Sum.inl i) (t + 1, s) = G (Sum.inl i) (t, s)) ∧
      (∀ k, ∀ t ∈ coreDom k, G k (t, 0) = curvePoint loop arc k t) ∧
      (∀ k, ∀ t ∈ coreDom k, IsTransversalAt (stripDom k) (G k) t (curveVector loop arc k t)) ∧
      (∀ w, ∀ t ∈ coreDom (ι w), |coord (τ w) (v w) t| ≤ 37 / 10 → ∀ s,
        G (ι w) (t, s) = φ (crossStrip w (coord (τ w) (v w) t, e w * s))) ∧
      ∀ j, ∀ p ∈ bandRect, p.1 = 0 ∨ p.1 = 1 →
        G (Sum.inr j) =ᶠ[𝓝[bandRect] p] thinArc ρ 0 a j := by
  obtain ⟨⟨hbs, -, huniq, -⟩, -⟩ := id h
  have hinv : ∀ p, invFun φ (φ p) = p := leftInverse_invFun hemb.injective
  set band : Fin n ⊕ Fin m → ℝ × ℝ → F × ℝ := Sum.elim c a
  have hbsm : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ (band k) (stripDom k) := by
    rintro (i | j)
    exacts [(hbs.1.1 i).contMDiffOn, hbs.2.1 j]
  have hband0 : ∀ k, ∀ t ∈ coreDom k, band k (t, 0) = curvePoint loop arc k t := by
    rintro (i | j) t ht
    exacts [(hT.2.1 i t).symm, (h0 j t ht).symm]
  -- thin enough to see the windows in the chart
  have hwin : ∀ w, ∀ᶠ u in 𝓝 (0 : ℝ), ∀ X ∈ Icc (-(39 / 10) : ℝ) (39 / 10),
      band (ι w) (τ w + v w * X, u) ∈ range φ := by
    intro w
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun X hX => ?_
    have hm := hW.mem w X (abs_le.2 hX)
    have hn : stripDom (ι w) ∈ 𝓝 ((τ w + v w * X, 0) : ℝ × ℝ) := by
      refine Filter.mem_of_superset (prod_mem_nhds (mem_interior_iff_mem_nhds.1 hm)
        (Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) (show (0 : ℝ) < 1 by norm_num))) ?_
      exact fun p hp => mem_stripDom hp.1 hp.2
    have hc : ContinuousAt (fun z : ℝ × ℝ => band (ι w) (τ w + v w * z.2, z.1)) (0, X) :=
      ContinuousAt.comp (g := band (ι w)) (f := fun z : ℝ × ℝ => (τ w + v w * z.2, z.1))
        ((hbsm (ι w)).continuousOn.continuousAt hn) (by fun_prop)
    refine hc.preimage_mem_nhds (hemb.isOpen_range.mem_nhds ?_)
    rw [hband0 _ _ (interior_subset hm), hW.core_eq w X (abs_le.2 hX)]
    exact mem_range_self _
  obtain ⟨η, hη, hηw⟩ := Metric.eventually_nhds_iff.1 (eventually_all.2 hwin)
  set ρ := min (η / 3) (1 / 2)
  have hρ : 0 < ρ := lt_min (by linarith) (by norm_num)
  have hρ2 : ρ ≤ 1 / 2 := min_le_right _ _
  have hclamp : ∀ s, |ρ * clamp s| ≤ 1 ∧ |ρ * clamp s| < η := fun s => by
    have hle : ρ * |clamp s| ≤ ρ * 2 := mul_le_mul_of_nonneg_left (abs_clamp_le s) hρ.le
    rw [abs_mul, abs_of_pos hρ]
    exact ⟨by linarith, by linarith [min_le_left (η / 3) (1 / 2 : ℝ)]⟩
  set B₀ : Fin n ⊕ Fin m → ℝ × ℝ → F × ℝ := fun k p => band k (p.1, ρ * clamp p.2)
  have hΛ : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1, ρ * clamp p.2) :=
    contDiff_fst.prodMk (contDiff_const.mul (contDiff_clamp.comp contDiff_snd))
  have hmaps : ∀ k : Fin n ⊕ Fin m,
      MapsTo (fun p : ℝ × ℝ => (p.1, ρ * clamp p.2)) (coreDom k ×ˢ univ) (stripDom k) :=
    fun k p hp => mem_stripDom hp.1 (abs_le.1 (hclamp p.2).1)
  have hBs : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ (B₀ k) (coreDom k ×ˢ univ) :=
    fun k => (hbsm k).comp hΛ.contMDiff.contMDiffOn (hmaps k)
  have hBper : ∀ i t s, B₀ (Sum.inl i) (t + 1, s) = B₀ (Sum.inl i) (t, s) :=
    fun i t s => hbs.1.2.1 i t _
  have hc0 : clamp 0 = 0 := clamp_of_abs_le (by norm_num)
  have hB0 : ∀ k, ∀ t ∈ coreDom k, B₀ k (t, 0) = curvePoint loop arc k t := fun k t ht => by
    simp only [B₀, hc0, mul_zero, hband0 k t ht]
  have hBT : ∀ k, ∀ t ∈ coreDom k,
      IsTransversalAt (stripDom k) (B₀ k) t (curveVector loop arc k t) := by
    intro k t ht
    refine IsTransversalAt.comp_width (h := fun p => ρ * clamp p.2)
      (IsAxis.isTransversalAt h hT h0 ht) ht ((hbsm k).mdifferentiableOn (by simp) _
        (mem_stripDom ht (by norm_num))) (by simp [hc0]) ?_ hρ.ne'
    refine ((hasFDerivAt_snd (𝕜 := ℝ) (p := (t, (0 : ℝ)))).const_mul ρ).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd.eventually
      (Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) (show (0 : ℝ) < 1 by norm_num))] with p hp
    rw [clamp_of_abs_le ((abs_le.2 hp).trans (by norm_num))]
  -- the windows read in the chart
  set g : Fin 2 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun w p => invFun φ (B₀ (ι w) (τ w + v w * p.1, p.2))
  have hran : ∀ w X s, |X| ≤ 39 / 10 → B₀ (ι w) (τ w + v w * X, s) ∈ range φ := fun w X s hX =>
    hηw (by simpa [Real.dist_eq] using (hclamp s).2) w X (abs_le.1 hX)
  have hdom : ∀ w X s, |X| ≤ 39 / 10 →
      (coreDom (ι w) ×ˢ univ : Set (ℝ × ℝ)) ∈ 𝓝 (τ w + v w * X, s) :=
    fun w X s hX => prod_mem_nhds (mem_interior_iff_mem_nhds.1 (hW.mem w X hX)) univ_mem
  have hgs : ∀ w X s, |X| ≤ 39 / 10 → ContDiffAt ℝ ∞ (g w) (X, s) := by
    intro w X s hX
    obtain ⟨q, hq⟩ := hran w X s hX
    have h1 : ContMDiffAt thickeningModel (𝓡 3) ∞ (invFun φ) (B₀ (ι w) (τ w + v w * X, s)) :=
      hq ▸ Canon.contMDiffAt_invFun hsm hemb (hbij q)
    refine (h1.comp (X, s) (ContMDiffAt.comp (g := B₀ (ι w))
      (f := fun p : ℝ × ℝ => (τ w + v w * p.1, p.2)) (X, s)
      ((hBs (ι w)).contMDiffAt (hdom w X s hX)) ?_)).contDiffAt
    exact ((contDiff_const.add (contDiff_const.mul contDiff_fst)).prodMk
      contDiff_snd).contMDiff.contMDiffAt
  have hg0 : ∀ w X, |X| ≤ 39 / 10 → g w (X, 0) = crossStrip w (X, 0) := fun w X hX => by
    simp only [g, hB0 _ _ (interior_subset (hW.mem w X hX)), hW.core_eq w X hX, hinv]
  set S : Fin 2 → ℝ → ℝ := fun w X => fderiv ℝ (g w) (X, 0) (0, 1) (sideAxis w)
  have hside : ∀ w X, |X| < 39 / 10 → S w X ≠ 0 := by
    intro w X hX
    obtain ⟨d, hd, hdv⟩ := hvert w X hX.le
    have hm := interior_subset (hW.mem w X hX.le)
    have hmem : ((τ w + v w * X, 0) : ℝ × ℝ) ∈ stripDom (ι w) := mem_stripDom hm (by norm_num)
    have e : (τ w + v w * X - τ w) / v w = X := by
      rw [add_sub_cancel_left, mul_div_cancel_left₀ _ (hW.v_ne w)]
    have hev : B₀ (ι w) =ᶠ[𝓝[stripDom (ι w)] (τ w + v w * X, 0)]
        fun p => φ (g w ((p.1 - τ w) / v w, p.2)) := by
      filter_upwards [nhdsWithin_le_nhds (((hBs (ι w)).continuousOn.continuousAt
        (hdom w X 0 hX.le)).preimage_mem_nhds
          (hemb.isOpen_range.mem_nhds (hran w X 0 hX.le)))] with p hp
      obtain ⟨r, u⟩ := p
      have e' : τ w + v w * ((r - τ w) / v w) = r := by
        rw [mul_div_cancel₀ _ (hW.v_ne w)]; ring
      simp only [g, e', invFun_eq (f := φ) hp]
    have hlin := hBT (ι w) _ hm
    rw [IsTransversalAt, hdv] at hlin
    have := (linearIndependent_strand_iff hsm (fun p => (hbij p).1)
      (uniqueDiffOn_stripDom _ _ hmem) (hW.v_ne w) hmem hev (w := w)
      (by rw [e]; exact (hgs w X 0 hX.le).differentiableAt (by simp))
      (by
        rw [e]
        filter_upwards [continuous_abs.continuousAt.eventually_lt continuousAt_const hX] with Y hY
        exact hg0 w Y hY.le) hd).1 (by rw [e]; exact hlin)
    rwa [e] at this
  have hScont : ∀ w, ContinuousOn (S w) (Ioo (-(39 / 10) : ℝ) (39 / 10)) := fun w X hX => by
    have h1 : ContinuousAt (fun p => fderiv ℝ (g w) p) ((X, 0) : ℝ × ℝ) :=
      ((hgs w X 0 (abs_le.2 ⟨hX.1.le, hX.2.le⟩)).fderiv_right (m := 0) (by simp)).continuousAt
    have h2 : ContinuousAt (fun Y : ℝ => fderiv ℝ (g w) (Y, 0) ((0 : ℝ), (1 : ℝ))) X :=
      (h1.comp (f := fun Y : ℝ => ((Y, 0) : ℝ × ℝ)) (by fun_prop)).clm_apply continuousAt_const
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (sideAxis w)).continuous.continuousAt.comp
      h2).continuousWithinAt
  set e : Fin 2 → ℝ := fun w => if 0 < S w 0 then 1 else -1
  have he : ∀ w, |e w| = 1 := fun w => by simp only [e]; split_ifs <;> simp
  have hpos : ∀ w X, |X| < 39 / 10 → 0 < e w * S w X := by
    intro w X hX
    have hI : ∀ Y : ℝ, |Y| < 39 / 10 → Y ∈ Ioo (-(39 / 10) : ℝ) (39 / 10) := fun Y hY => abs_lt.1 hY
    have h00 : 0 < e w * S w 0 := by
      rcases (hside w 0 (by norm_num)).lt_or_gt with hl | hg
      · simp only [e, hl.not_gt, if_false]; linarith
      · simp only [e, hg, if_true, one_mul]
    by_contra hle
    obtain ⟨Y, hY, hY0⟩ := isPreconnected_Ioo.intermediate_value (hI X hX) (hI 0 (by norm_num))
      (continuousOn_const.mul (hScont w)) ⟨not_lt.1 hle, h00.le⟩
    rcases mul_eq_zero.1 hY0 with h' | h'
    · exact one_ne_zero (((he w).symm.trans (congrArg abs h')).trans abs_zero)
    · exact hside w Y (abs_lt.2 hY) h'
  -- the maps straightened
  let χ : ContDiffBump (0 : ℝ) := ⟨37 / 10, 38 / 10, by norm_num, by norm_num⟩
  set f : Fin 2 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun w p =>
    (1 - χ p.1) • g w p + χ p.1 • crossStrip w (p.1, e w * p.2) with hf
  have hfs : ∀ w X s, |X| ≤ 39 / 10 → ContDiffAt ℝ ∞ (f w) (X, s) := fun w X s hX => by
    have hχ : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => χ p.1) (X, s) :=
      χ.contDiff.contDiffAt.comp (X, s) contDiffAt_fst
    exact ((contDiffAt_const.sub hχ).smul (hgs w X s hX)).add (hχ.smul
      ((contDiff_crossStrip w).contDiffAt.comp (X, s)
        (contDiffAt_fst.prodMk (contDiffAt_const.mul contDiffAt_snd))))
  have hagree : ∀ w X s, 38 / 10 ≤ |X| → |X| < 39 / 10 →
      φ (f w (X, s)) = B₀ (ι w) (τ w + v w * X, s) := fun w X s h1 h2 => by
    have hz : χ X = 0 := χ.zero_of_le_dist (by simpa [Real.dist_eq] using h1)
    simp only [f, hz, sub_zero, one_smul, zero_smul, add_zero, g]
    exact invFun_eq (hran w X s h2.le)
  have hcore : ∀ w X, |X| < 39 / 10 → f w (X, 0) = crossStrip w (X, 0) := fun w X hX => by
    simp only [f, hg0 w X hX.le, mul_zero, ← add_smul, sub_add_cancel, one_smul]
  have hfside : ∀ w X, |X| < 39 / 10 → fderiv ℝ (f w) (X, 0) (0, 1) (sideAxis w) ≠ 0 := by
    intro w X hX
    have hline : HasDerivAt (fun s : ℝ => ((X, s) : ℝ × ℝ)) (0, 1) 0 :=
      (hasDerivAt_const (0 : ℝ) X).prodMk (hasDerivAt_id (0 : ℝ))
    have hp := fun q : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) =>
      (fun hq : DifferentiableAt ℝ q ((X, 0) : ℝ × ℝ) =>
        (EuclideanSpace.proj (𝕜 := ℝ) (sideAxis w)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
          (hq.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline))
    have h1 := hp (f w) ((hfs w X 0 hX.le).differentiableAt (by simp))
    have h2 := hp (g w) ((hgs w X 0 hX.le).differentiableAt (by simp))
    have h3 : HasDerivAt (fun s : ℝ => (1 - χ X) * g w (X, s) (sideAxis w) + χ X * (e w * s / 4))
        ((1 - χ X) * S w X + χ X * (e w * 1 / 4)) 0 :=
      (h2.const_mul _).add ((((hasDerivAt_id (0 : ℝ)).const_mul (e w)).div_const 4).const_mul _)
    have h4 := h1.unique (h3.congr_of_eventuallyEq (Eventually.of_forall fun s => by simp [f]))
    have he2 : e w * e w = 1 := by rw [← abs_mul_abs_self, he w, one_mul]
    have hkey : 0 < e w * ((1 - χ X) * S w X + χ X * (e w * 1 / 4)) := by
      have h5 : e w * ((1 - χ X) * S w X + χ X * (e w * 1 / 4)) =
          (1 - χ X) * (e w * S w X) + χ X * (1 / 4) := by
        linear_combination (χ X / 4) * he2
      rw [h5]
      have := hpos w X hX
      rcases (χ.le_one (x := X)).lt_or_eq with hc | hc
      · have := χ.nonneg (x := X); nlinarith
      · rw [hc]; norm_num
    intro h0'
    have h6 : (1 - χ X) * S w X + χ X * (e w * 1 / 4) = 0 := h4.symm.trans h0'
    rw [h6, mul_zero] at hkey
    exact hkey.false
  refine ⟨glueWindows φ ι τ v B₀ f, e, ρ, hρ, hρ2, he,
    hW.contMDiffOn_glue hemb.injective hsm hBs hBper hagree (fun w X s hX => hfs w X s hX.le),
    IsWindows.glue_periodic hBper, fun k t ht => hW.glue_core hemb.injective hBper hagree hcore
      hB0 ht, fun k t ht => hW.isTransversalAt_glue hemb.injective hsm hbij hBper hagree
        (fun w X hX => (hfs w X 0 hX.le).differentiableAt (by simp)) hcore hfside
        (fun i t => congrArg FramedPoint.vector (hT.1.loops.periodic i t)) hvert ht
        fun _ => hBT k t ht, fun w t ht hX s => ?_, fun j p hp he' => ?_⟩
  · have hone : χ (coord (τ w) (v w) t) = 1 :=
      χ.one_of_mem_closedBall (by simpa [Real.dist_eq] using hX)
    rw [glueWindows_of_mem hW hemb.injective ht (hX.trans_lt (by norm_num))]
    simp [f, hone]
  · obtain ⟨x, y⟩ := p
    rcases glueWindows_eventually (f := f) hW hemb.injective hBper hagree
      (k := Sum.inr j) (t := x) hp.1 y with ⟨w, hwk, hX, -⟩ | ⟨-, hev⟩
    · exfalso
      have hx : x ∈ coreDom (ι w) := hwk ▸ hp.1
      have hc := hW.core_eq' hx hX.le
      obtain ⟨b, rfl⟩ : ∃ b, endTime b = x := by
        rcases he' with h' | h' <;> simp only at h' <;> subst h'
        exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
      rw [hwk] at hc
      exact ((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint _).1 (hT.1.end_boundary j b)
        ((congrArg Prod.fst hc :) ▸ hint _)
    · refine (hev.filter_mono (nhdsWithin_mono _ fun q hq => ⟨hq.1, mem_univ _⟩)).trans ?_
      refine eventuallyEq_nhdsWithin_of_eqOn fun q hq => ?_
      show a j (q.1, ρ * clamp q.2) = thinArc ρ 0 a j (q.1, q.2)
      rw [thinArc_apply, clamp_of_abs_le ((abs_le.2 hq.2).trans (by norm_num))]
      simp

end Skein.MarkedBridge
