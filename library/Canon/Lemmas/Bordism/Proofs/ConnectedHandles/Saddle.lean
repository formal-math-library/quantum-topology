/-
A saddle of index one from a minimum of a band to a lower minimum.
-/
import Canon.Lemmas.Bordism.Proofs.ConnectedHandles.Band
import Canon.Lemmas.Bordism.Proofs.ConnectedHandles.NegativeCoordinates

/-!
# A saddle to a lower minimum

If a connected band contains a minimum and the branches into its saddles of index one come from
minima, one of these saddles has branches from a minimum of the band and from a lower minimum.
Otherwise the question whether an orbit comes from the given minimum has a locally constant answer
on the orbits that come from minima or enter from below.  These are dense near every critical
point, and near one of index at least two the answer cannot change, so it is constant on the band.

## Main results

* `HandleCalculus.IsHeightBand.exists_saddle_to_lower_minimum`: the saddle.
-/

noncomputable section

open Set Function Filter Canon Metric
open scoped Manifold ContDiff Topology

namespace HandleCalculus.IsHeightBand

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M] [IsManifold (𝓡 (n + 1)) ∞ M] [T2Space M]
  {f : M → ℝ} {O : Set M} {b c : ℝ} {X : M → EuclideanSpace ℝ (Fin (n + 1))} {φ : ℝ → M → M}

/-- Backwards an orbit through the band stays in it up to its limit or goes below the band. -/
theorem mem_or_exists_lt_of_tendsto_atBot (hband : IsHeightBand (n + 1) f O b c)
    (h : IsGradientLike f X) (hf : IsMorseFunction (𝓡 (n + 1)) f) (hφ : IsFlowOf φ X)
    {x v : M} (hx : x ∈ O) (hv : IsCriticalPoint (𝓡 (n + 1)) f v)
    (hlim : Tendsto (fun t => φ t x) atBot (𝓝 v)) : v ∈ O ∨ ∃ t, f (φ t x) < b := by
  by_cases hlow : ∃ t, f (φ t x) < b
  · exact Or.inr hlow
  simp only [not_exists, not_lt] at hlow
  refine Or.inl (hband.mem_of_isCriticalPoint (mem_closure_of_tendsto hlim ?_) hv)
  by_cases hxc : IsCriticalPoint (𝓡 (n + 1)) f x
  · exact Eventually.of_forall fun t => by rwa [h.flow_eq_self hφ hxc]
  filter_upwards [eventually_le_atBot 0] with t ht
  have hsub := hband.subset_of_isPreconnected (S := (fun u => φ u x) '' Iic 0)
    (isPreconnected_Iic.image _
      (hφ.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn) (by
      rintro _ ⟨u, hu, rfl⟩
      refine ⟨(hlow (u - 1)).trans_lt (h.strictMono_height hφ hf.1 hxc (sub_lt_self _ zero_lt_one)),
          ?_⟩
      exact ((h.monotone_height hφ hf.1 x (mem_Iic.1 hu)).trans_eq (by simp [hφ.map_zero])).trans_lt
        (hband.mem_Ioo x hx).2)
    ⟨x, ⟨0, self_mem_Iic, hφ.map_zero x⟩, hx⟩
  exact hsub ⟨t, ht, rfl⟩

variable [CompactSpace M]

/-- A minimum in a connected band forces a saddle of index one in the band with branches from a
minimum of the band and from a lower minimum. -/
theorem exists_saddle_to_lower_minimum (hband : IsHeightBand (n + 1) f O b c)
    (h : IsGradientLike f X) (hf : IsMorseFunction (𝓡 (n + 1)) f) (hφ : IsFlowOf φ X)
    (hn : 1 ≤ n) (hinj : InjOn f ({z | IsCriticalPoint (𝓡 (n + 1)) f z} ∩ O))
    (hbr : ∀ x q, IsLinearZero X q 1 → x ≠ q → Tendsto (fun t => φ t x) atTop (𝓝 q) →
      ∃ u, IsLinearZero X u 0 ∧ Tendsto (fun t => φ t x) atBot (𝓝 u))
    {p : M} (hp : IsLinearZero X p 0) (hpO : p ∈ O) :
    ∃ p₀ p' q x x', IsLinearZero X p₀ 0 ∧ IsLinearZero X p' 0 ∧ IsLinearZero X q 1 ∧ p₀ ∈ O ∧
      q ∈ O ∧ f p' < f p₀ ∧
      Tendsto (fun t => φ t x) atBot (𝓝 p₀) ∧ Tendsto (fun t => φ t x) atTop (𝓝 q) ∧
      Tendsto (fun t => φ t x') atBot (𝓝 p') ∧ Tendsto (fun t => φ t x') atTop (𝓝 q) := by
  by_contra hno
  choose a ha hlim using h.exists_tendsto_atBot hφ hf
  have hcr : ∀ {z i}, IsLinearZero X z i → IsCriticalPoint (𝓡 (n + 1)) f z := fun hz =>
    h.isCriticalPoint_of_field_eq_zero hz.field_eq_zero
  have haflow : ∀ t x, a (φ t x) = a x := fun t x =>
    tendsto_nhds_unique ((hφ.tendsto_atBot_iff_flow t).1 (hlim _)) (hlim x)
  have hafix : ∀ {x}, IsCriticalPoint (𝓡 (n + 1)) f x → a x = x := fun {x} hx =>
    tendsto_nhds_unique (hlim x) (by simp [h.flow_eq_self hφ hx])
  have hle : ∀ x t, f (a x) ≤ f (φ t x) := fun x t =>
    (h.monotone_height hφ hf.1 x).le_of_tendsto ((hf.1.continuous.tendsto _).comp (hlim x)) t
  have hout : ∀ {x t}, f (φ t x) < b → a x ∉ O := fun {x t} hxt hO =>
    ((hband.mem_Ioo _ hO).1.trans_le (hle x t)).not_gt hxt
  -- the two branches of a saddle of the band come from the given minimum together
  have hsame : ∀ {q x x' v}, IsLinearZero X q 1 → q ∈ O → IsLinearZero X v 0 →
      Tendsto (fun t => φ t x) atBot (𝓝 p) → Tendsto (fun t => φ t x) atTop (𝓝 q) →
      Tendsto (fun t => φ t x') atBot (𝓝 v) → Tendsto (fun t => φ t x') atTop (𝓝 q) → v = p := by
    intro q x x' v hq hqO hv hb ht hb' ht'
    by_contra hne
    have hvp : ¬f v < f p := fun hlt => hno ⟨p, v, q, x, x', hp, hv, hq, hpO, hqO, hlt, hb, ht,
      hb', ht'⟩
    by_cases hvO : v ∈ O
    · exact hno ⟨v, p, q, x', x, hv, hp, hq, hvO, hqO, lt_of_le_of_ne (not_lt.1 hvp)
        (fun e => hne (hinj ⟨hcr hv, hvO⟩ ⟨hcr hp, hpO⟩ e.symm)), hb', ht', hb, ht⟩
    · obtain ⟨T, hT⟩ := (ht'.eventually (hband.isOpen.eventually_mem hqO)).exists
      rcases hband.mem_or_exists_lt_of_tendsto_atBot h hf hφ hT (hcr hv)
        ((hφ.tendsto_atBot_iff_flow T).2 hb') with hvO' | ⟨t, ht⟩
      · exact hvO hvO'
      · refine hvp ((lt_of_le_of_lt ?_ ht).trans (hband.mem_Ioo p hpO).1)
        have := hle (φ T x') t
        rwa [haflow, tendsto_nhds_unique (hlim x') hb'] at this
  -- the answers near a point: `A P` is where it is `P`
  set R : Set M := {x | x ∈ O ∧ (a x ∉ O ∨ IsLinearZero X (a x) 0)}
  set A : Prop → Set M := fun P =>
    {z | ∃ U, IsOpen U ∧ z ∈ U ∧ U ⊆ O ∧ U ⊆ closure R ∧ ∀ y ∈ U ∩ R, (a y = p ↔ P)}
  have hAopen : ∀ P, IsOpen (A P) := fun P => isOpen_iff_forall_mem_open.2
    fun z ⟨U, hU, hz, hU'⟩ => ⟨U, fun w hw => ⟨U, hU, hw, hU'⟩, hU, hz⟩
  have hAiff : ∀ {z P Q}, z ∈ A P → z ∈ A Q → (P ↔ Q) := by
    rintro z P Q ⟨U, hU, hz, -, hUR, hUP⟩ ⟨U', hU', hz', -, -, hUQ⟩
    obtain ⟨y, hy, hyR⟩ := mem_closure_iff.1 (hUR hz) _ (hU.inter hU') ⟨hz, hz'⟩
    exact (hUP y ⟨hy.1, hyR⟩).symm.trans (hUQ y ⟨hy.2, hyR⟩)
  have hAR : ∀ {x}, x ∈ R → x ∈ A (a x = p) := by
    rintro x ⟨hxO, hx⟩
    obtain ⟨N, hN, hxN, hNR⟩ : ∃ N, IsOpen N ∧ x ∈ N ∧
        ∀ y ∈ N ∩ O, y ∈ R ∧ (a y = p ↔ a x = p) := by
      rcases hx with hx | hx
      · obtain ⟨t, ht⟩ := (hband.mem_or_exists_lt_of_tendsto_atBot h hf hφ hxO (ha x)
          (hlim x)).resolve_left hx
        refine ⟨{y | f (φ t y) < b}, isOpen_lt (hf.1.continuous.comp
          (hφ.contMDiff_time t).continuous) continuous_const, ht, fun y hy =>
          ⟨⟨hy.2, Or.inl (hout hy.1)⟩, iff_of_false (fun e => hout hy.1 (e ▸ hpO))
            fun e => hx (e ▸ hpO)⟩⟩
      · refine ⟨{y | Tendsto (fun t => φ t y) atBot (𝓝 (a x))},
          hx.isOpen_setOf_tendsto_atBot hφ h.1, hlim x, fun y hy => ?_⟩
        have e : a y = a x := tendsto_nhds_unique (hlim y) hy.1
        exact ⟨⟨hy.2, Or.inr (e ▸ hx)⟩, by rw [e]⟩
    exact ⟨N ∩ O, hN.inter hband.isOpen, ⟨hxN, hxO⟩, inter_subset_right,
      fun y hy => subset_closure (hNR y hy).1, fun y hy => (hNR y hy.1).2⟩
  have hmove : ∀ {z t P}, z ∈ O → φ t z ∈ A P → z ∈ A P := by
    rintro z t P hz ⟨U, hU, hzU, hUO, hUR, hUP⟩
    have hcont := (hφ.contMDiff_time t).continuous
    refine ⟨φ t ⁻¹' U ∩ O, (hU.preimage hcont).inter hband.isOpen, ⟨hzU, hz⟩, inter_subset_right,
      fun w hw => mem_closure_iff.2 fun N hN hwN => ?_, fun y hy => ?_⟩
    · obtain ⟨v, hv, hvR⟩ := mem_closure_iff.1 (hUR hw.1) (φ (-t) ⁻¹' (N ∩ O) ∩ U)
        (((hN.inter hband.isOpen).preimage (hφ.contMDiff_time (-t)).continuous).inter hU)
        ⟨by simpa [hφ.neg_apply] using ⟨hwN, hw.2⟩, hw.1⟩
      exact ⟨φ (-t) v, hv.1.1, hv.1.2, by rw [haflow]; exact hvR.2⟩
    · rw [← haflow t y]
      exact hUP _ ⟨hy.1.1, hUO hy.1.1, by rw [haflow]; exact hy.2.2⟩
  have hlimmove : ∀ {z P}, z ∈ O → a z ∈ A P → z ∈ A P := fun {z P} hz hP =>
    let ⟨_, ht⟩ := ((hlim z).eventually ((hAopen P).eventually_mem hP)).exists
    hmove hz ht
  -- on a connected set of points with an answer the answer is constant
  have hconst : ∀ {S : Set M}, IsPreconnected S → (∀ z ∈ S, ∃ P, z ∈ A P) →
      ∃ P, S ⊆ A P := fun {S} hS hSA => by
    refine (hS.subset_or_subset (hAopen True) (hAopen False) (disjoint_left.2 fun z hz hz' =>
      (hAiff hz hz').1 trivial) fun z hz => ?_).elim (fun hs => ⟨_, hs⟩) fun hs => ⟨_, hs⟩
    obtain ⟨P, hP⟩ := hSA z hz
    by_cases hP' : P
    · exact Or.inl ((eq_true hP') ▸ hP)
    · exact Or.inr ((eq_false hP') ▸ hP)
  -- every critical point of the band has an answer
  have hcrit : ∀ q, IsCriticalPoint (𝓡 (n + 1)) f q → q ∈ O → ∃ P, q ∈ A P := by
    by_contra! hbad
    obtain ⟨q, ⟨hq, hqO, hqA⟩, hmin⟩ := Set.exists_min_image
      {q | IsCriticalPoint (𝓡 (n + 1)) f q ∧ q ∈ O ∧ ∀ P, q ∉ A P} f
      (hf.finite_setOf_isCriticalPoint.subset fun q hq => hq.1)
      (let ⟨q, h1, h2, h3⟩ := hbad; ⟨q, h1, h2, h3⟩)
    obtain ⟨i, χ, hχ, hlin⟩ := h.2.2 q hq
    have hchart : IsLinearChart X q i χ := ⟨hχ.1, hχ.2.1, hχ.2.2.1, hlin⟩
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · exact hqA _ (hAR ⟨hqO, Or.inr (by
        rw [hafix hq]
        exact ⟨Nat.zero_le _, χ, hχ.1, hχ.2.1, hχ.2.2.1, hlin⟩)⟩)
    obtain ⟨r, hr0, hr⟩ := exists_coordBox_subset
      (χ.open_target.mem_nhds (hχ.2.2.1 ▸ χ.map_source hχ.2.1))
    have hq0 : χ.symm 0 = q := by rw [← hχ.2.2.1, χ.left_inv hχ.2.1]
    have hnear : ∀ᶠ y in 𝓝 (0 : EuclideanSpace ℝ (Fin (n + 1))),
        y ∈ χ.target ∧ χ.symm y ∈ O :=
      (χ.open_target.eventually_mem (hχ.2.2.1 ▸ χ.map_source hχ.2.1)).and
        ((χ.continuousAt_symm (hχ.2.2.1 ▸ χ.map_source hχ.2.1)).eventually
          (hband.isOpen.eventually_mem (by rwa [hq0])))
    obtain ⟨ρ₀, hρ₀, hball⟩ := Metric.eventually_nhds_iff_ball.1 hnear
    set ρ := min ρ₀ r
    have hρ : 0 < ρ := lt_min hρ₀ hr0
    have hb : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) ρ, y ∈ χ.target ∧ χ.symm y ∈ O :=
      fun y hy => hball y (ball_subset_ball (min_le_left _ _) hy)
    have hbox : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) ρ, y ∈ coordBox r :=
      fun y hy l => by
        simpa using (PiLp.norm_apply_le y l).trans
          ((mem_ball_zero_iff.1 hy).le.trans (min_le_right _ _))
    have hS : ∀ y ∈ negativeBall i ρ, ∃ P, χ.symm y ∈ A P := fun y hy => by
      obtain ⟨s, hs, hneg⟩ := exists_linFlow_morseForm_neg hy (min_le_right ρ₀ r)
      have hzO := (hb y hy.1).2
      by_cases hao : a (χ.symm y) ∈ O
      · have hlt : f (a (χ.symm y)) < f q := by
          refine (hle _ s).trans_lt ?_
          rw [hchart.flow_symm hφ h.1 hr (hbox y hy.1) hs, hχ.2.2.2 _ (χ.map_target (hr hs)),
            χ.right_inv (hr hs)]
          exact add_lt_of_neg_right _ hneg
        obtain ⟨P, hP⟩ : ∃ P, a (χ.symm y) ∈ A P := by
          by_contra! hh
          exact (hmin _ ⟨ha _, hao, hh⟩).not_gt hlt
        exact ⟨P, hlimmove hzO hP⟩
      · exact ⟨_, hAR ⟨hzO, Or.inl hao⟩⟩
    have hcont : ContinuousOn χ.symm (negativeBall i ρ) :=
      χ.continuousOn_symm.mono fun y hy => (hb y hy.1).1
    obtain ⟨P, hP⟩ : ∃ P, ∀ y ∈ negativeBall i ρ, χ.symm y ∈ A P := by
      rcases Nat.lt_or_ge i 2 with hi2 | hi2
      · obtain rfl : i = 1 := by omega
        have hq1 : IsLinearZero X q 1 := ⟨by omega, χ, hχ.1, hχ.2.1, hχ.2.2.1, hlin⟩
        have hhalf : ∀ s : ℝ, |s| = 1 → ∃ v, IsLinearZero X v 0 ∧
            (∃ x, Tendsto (fun t => φ t x) atBot (𝓝 v) ∧ Tendsto (fun t => φ t x) atTop (𝓝 q)) ∧
            χ.symm '' halfBall 0 ρ s ⊆ A (v = p) := fun s hs => by
          set w : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single 0 (s * (ρ / 2))
          have hss : s * s = 1 := by rw [← abs_mul_abs_self s, hs, one_mul]
          have hwn : ‖w‖ < ρ := by simp [w, hs, abs_of_pos hρ, half_lt_self hρ]
          have hwmem : w ∈ halfBall 0 ρ s :=
            ⟨mem_ball_zero_iff.2 hwn, by simp [w, ← mul_assoc, hss, hρ]⟩
          have hsub : ∀ y ∈ halfBall (n := n) 0 ρ s, y ∈ negativeBall 1 ρ := fun y hy =>
            ⟨hy.1, 0, by simp, fun e => lt_irrefl (0 : ℝ) <| by
              have h2 : 0 < s * y 0 := hy.2
              rwa [e, mul_zero] at h2⟩
          have hwr := hbox w hwmem.1
          have htop : Tendsto (fun t => φ t (χ.symm w)) atTop (𝓝 q) :=
            (hchart.tendsto_atTop_iff hφ h.1 hr0 hr).2 ⟨0, by
              rw [hφ.map_zero, χ.right_inv (hr hwr)]
              refine ⟨χ.map_target (hr hwr), hwr, fun l hl => ?_⟩
              have : l ≠ 0 := fun e => by subst e; simp [morseSign] at hl; norm_num at hl
              simp [w, this]⟩
          have hne : χ.symm w ≠ q := fun e => by
            have h1 := congrArg (fun z => χ z 0) e
            simp only [χ.right_inv (hr hwr), hχ.2.2.1] at h1
            simp [w, hρ.ne'] at h1
            rw [h1, abs_zero] at hs
            exact zero_ne_one hs
          obtain ⟨v, hv, hvb⟩ := hbr _ q hq1 hne htop
          have hav : a (χ.symm w) = v := tendsto_nhds_unique (hlim _) hvb
          have hwA : χ.symm w ∈ A (v = p) :=
            hav ▸ hAR ⟨(hb w hwmem.1).2, Or.inr (hav.symm ▸ hv)⟩
          obtain ⟨Q, hQ⟩ := hconst ((isPreconnected_halfBall 0 ρ s).image _
            (hcont.mono hsub)) (by rintro _ ⟨y, hy, rfl⟩; exact hS y (hsub y hy))
          refine ⟨v, hv, ⟨_, hvb, htop⟩, fun z hz => ?_⟩
          rw [← propext (hAiff (hQ ⟨w, hwmem, rfl⟩) hwA)]
          exact hQ hz
        obtain ⟨v, hv, ⟨x, hxb, hxt⟩, hpos⟩ := hhalf 1 abs_one
        obtain ⟨v', hv', ⟨x', hxb', hxt'⟩, hneg⟩ := hhalf (-1) (by simp)
        have hiff : (v' = p) = (v = p) := propext
          ⟨fun e => hsame hq1 hqO hv (e ▸ hxb') hxt' hxb hxt,
            fun e => hsame hq1 hqO hv' (e ▸ hxb) hxt hxb' hxt'⟩
        refine ⟨v = p, fun y hy => ?_⟩
        obtain ⟨hyb, l, hl, hly⟩ := hy
        obtain rfl : l = 0 := Fin.ext (by simpa using hl)
        rcases hly.lt_or_gt with h' | h'
        · exact hiff ▸ hneg ⟨y, ⟨hyb, by simpa using h'⟩, rfl⟩
        · exact hpos ⟨y, ⟨hyb, by simpa using h'⟩, rfl⟩
      · obtain ⟨P, hP⟩ := hconst ((isPreconnected_negativeBall hi2 hn hρ).image _ hcont)
          (by rintro _ ⟨y, hy, rfl⟩; exact hS y hy)
        exact ⟨P, fun y hy => hP ⟨y, hy, rfl⟩⟩
    -- the answer extends to the critical point
    set U := χ.source ∩ χ ⁻¹' ball 0 ρ
    have hUcl : U ⊆ closure (χ.symm '' negativeBall i ρ) := fun z hz => by
      rw [← χ.left_inv hz.1]
      exact mem_closure_image (χ.continuousAt_symm (χ.map_source hz.1))
        (subset_closure_negativeBall hi hz.2)
    have hUO : U ⊆ O := fun z hz => by simpa [χ.left_inv hz.1] using (hb _ hz.2).2
    refine hqA P ⟨U, χ.isOpen_inter_preimage isOpen_ball, ⟨hχ.2.1, by simp [hχ.2.2.1, hρ]⟩, hUO,
      hUcl.trans (closure_minimal ?_ isClosed_closure), fun z hz => ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨W, -, hW, -, hWR, -⟩ := hP y hy
      exact hWR hW
    · obtain ⟨w, hw, y, hy, rfl⟩ :=
        mem_closure_iff.1 (hUcl hz.1) _ (hAopen (a z = p)) (hAR hz.2)
      exact hAiff hw (hP y hy)
  -- so all points of the band have the same answer, unlike the given minimum and the lower end
  obtain ⟨P, hP⟩ := hconst hband.isPreconnected fun z hz => by
    by_cases hzO : a z ∈ O
    · obtain ⟨P, hP⟩ := hcrit _ (ha z) hzO
      exact ⟨P, hlimmove hz hP⟩
    · exact ⟨_, hAR ⟨hz, Or.inl hzO⟩⟩
  have hpR : a p = p := hafix (hcr hp)
  have hP1 : P := (hAiff (hP hpO) (hAR ⟨hpO, Or.inr (hpR.symm ▸ hp)⟩)).2 hpR
  obtain ⟨m, hm, hmin⟩ := Set.exists_min_image ({z | IsCriticalPoint (𝓡 (n + 1)) f z} ∩ O) f
    (hf.finite_setOf_isCriticalPoint.subset inter_subset_left) ⟨p, hcr hp, hpO⟩
  obtain ⟨w, hw, hwb⟩ := hband.exists_eq_low
  obtain ⟨z, hz, hzO⟩ := mem_closure_iff.1 hw {z | f z < f m}
    (isOpen_lt hf.1.continuous continuous_const) (show f w < f m from
      hwb.trans_lt (hband.mem_Ioo m hm.2).1)
  have hzout : a z ∉ O := fun hO => by
    have h1 := hmin _ ⟨ha z, hO⟩
    have h2 := hle z 0
    simp only [hφ.map_zero, mem_ofPred_eq] at h2 hz
    exact hz.not_ge (h1.trans h2)
  exact hzout (((hAiff (hP hzO) (hAR ⟨hzO, Or.inl hzout⟩)).1 hP1).symm ▸ hpO)

end HandleCalculus.IsHeightBand
