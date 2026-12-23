import Canon.CobordismLow.DimensionOne.Proofs.Open.Member

/-!
# Following the paths of a framing

A path of the framing on a segment is followed at all nearby starting points, continuously, and
nearby points of one member are joined by short paths.

## Main results

* `CobordismLow.DimensionOne.IsTangentField.exists_follow`, `exists_followPath`: nearby paths.
* `CobordismLow.DimensionOne.exists_shortPath`: short paths between nearby points of one member.
-/

open Set Filter Topology Canon.Bordism

namespace CobordismLow.DimensionOne

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P : Type*} [MetricSpace P] {S : Set (E × P)} {v : E × P → E} {s : P} {γ η : ℝ → E}
  {c d d' : ℝ}

omit [FiniteDimensional ℝ E] [MetricSpace P] in
/-- A flow path on two adjacent segments is one on their union. -/
theorem IsFlowPath.union_Icc (hcd : c ≤ d) (hdd' : d ≤ d') (h : IsFlowPath S v s γ (Icc c d))
    (h' : IsFlowPath S v s γ (Icc d d')) : IsFlowPath S v s γ (Icc c d') := by
  intro x hx
  rcases lt_trichotomy x d with hlt | rfl | hgt
  · exact ⟨(h x ⟨hx.1, hlt.le⟩).1, (h x ⟨hx.1, hlt.le⟩).2.mono_of_mem_nhdsWithin
      (mem_of_superset (inter_mem_nhdsWithin _ (Iio_mem_nhds hlt))
        fun y hy ↦ ⟨hy.1.1, (mem_Iio.1 hy.2).le⟩)⟩
  · refine ⟨(h x ⟨hcd, le_rfl⟩).1, ?_⟩
    rw [← Icc_union_Icc_eq_Icc hcd hdd']
    exact (h x ⟨hcd, le_rfl⟩).2.union (h' x ⟨le_rfl, hdd'⟩).2
  · exact ⟨(h' x ⟨hgt.le, hx.2⟩).1, (h' x ⟨hgt.le, hx.2⟩).2.mono_of_mem_nhdsWithin
      (mem_of_superset (inter_mem_nhdsWithin _ (Ioi_mem_nhds hgt))
        fun y hy ↦ ⟨(mem_Ioi.1 hy.2).le, hy.1.2⟩)⟩

/-- A flow path on a segment is followed continuously from the nearby starting points. -/
theorem IsTangentField.exists_follow (hv : IsTangentField S v) (hcd : c ≤ d)
    (hγ : IsFlowPath S v s γ (Icc c d)) :
    ∃ (V : Set (E × P)) (Γ : ℝ × (E × P) → E), IsOpen V ∧ (γ c, s) ∈ V ∧
      ContinuousOn Γ (Icc c d ×ˢ (V ∩ S)) ∧
      (∀ q ∈ V ∩ S, Γ (c, q) = q.1 ∧ IsFlowPath S v q.2 (fun x ↦ Γ (x, q)) (Icc c d)) ∧
      ∀ x ∈ Icc c d, Γ (x, (γ c, s)) = γ x := by
  classical
  set Good : ℝ → Prop := fun t ↦ ∃ (V : Set (E × P)) (Γ : ℝ × (E × P) → E),
    IsOpen V ∧ (γ c, s) ∈ V ∧ ContinuousOn Γ (Icc c t ×ˢ (V ∩ S)) ∧
      ∀ q ∈ V ∩ S, Γ (c, q) = q.1 ∧ IsFlowPath S v q.2 (fun x ↦ Γ (x, q)) (Icc c t)
  set A := {t ∈ Icc c d | Good t}
  have hcA : c ∈ A := by
    refine ⟨⟨le_rfl, hcd⟩, univ, fun z ↦ z.2.1, isOpen_univ, trivial,
      (continuous_fst.comp continuous_snd).continuousOn, fun q hq ↦ ⟨rfl, fun x hx ↦ ⟨hq.2, ?_⟩⟩⟩
    have hxc : x = c := le_antisymm hx.2 hx.1
    subst hxc
    rw [Icc_self]
    exact HasFDerivWithinAt.of_finite (finite_singleton x)
  have hbdd : BddAbove A := ⟨d, fun t ht ↦ ht.1.2⟩
  set T := sSup A
  have hT : T ∈ Icc c d := ⟨le_csSup hbdd hcA, csSup_le ⟨c, hcA⟩ fun t ht ↦ ht.1.2⟩
  obtain ⟨W, δ, τ, F, hW, hpW, hδ, -, hF, hFpath, -, -⟩ := hv.exists_flowBox (hγ T hT).1
  have hev : ∀ᶠ x in 𝓝[Icc c d] T, (γ x, s) ∈ W :=
    ((hγ T hT).2.continuousWithinAt.prodMk continuousWithinAt_const).preimage_mem_nhdsWithin
      (hW.mem_nhds hpW)
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
  set ε := min ε₀ δ / 2 with hεdef
  have hε : 0 < ε := by positivity
  have hεε₀ : ε < ε₀ := by linarith [min_le_left ε₀ δ, hεdef]
  have hεδ : 2 * ε ≤ δ := by linarith [min_le_right ε₀ δ, hεdef]
  obtain ⟨t, htA, htT⟩ := exists_lt_of_lt_csSup ⟨c, hcA⟩ (show T - ε < T by linarith)
  have htle : t ≤ T := le_csSup hbdd htA
  obtain ⟨⟨hct, htd⟩, V, Γ, hV, hpV, hΓ, hΓpath⟩ := htA
  have hsubI : Icc c t ⊆ Icc c d := Icc_subset_Icc_right htd
  have hagree : EqOn (fun x ↦ Γ (x, (γ c, s))) γ (Icc c t) :=
    (hΓpath _ ⟨hpV, (hγ c ⟨le_rfl, hcd⟩).1⟩).2.eqOn hv isPreconnected_Icc
      (hγ.mono hsubI) ⟨le_rfl, hct⟩
      (hΓpath _ ⟨hpV, (hγ c ⟨le_rfl, hcd⟩).1⟩).1
  have htW : (γ t, s) ∈ W := hball ⟨by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith, hct, htd⟩
  set t' := min d (T + ε / 2)
  have htt' : t ≤ t' := le_min htd (by linarith)
  have ht'δ : t' - t < δ := by linarith [min_le_right d (T + ε / 2)]
  have hend : ContinuousOn (fun q ↦ ((Γ (t, q), q.2) : E × P)) (V ∩ S) :=
    (hΓ.comp (continuous_const.prodMk continuous_id).continuousOn
      fun q hq ↦ ⟨⟨hct, le_rfl⟩, hq⟩).prodMk continuousOn_snd
  obtain ⟨V₁, hV₁, hV₁eq⟩ := continuousOn_iff'.1 hend W hW
  let Γ' : ℝ × (E × P) → E := fun z ↦
    if z.1 ≤ t then Γ z else F (z.1 - t, (Γ (t, z.2), z.2.2))
  have hmemV : ∀ q ∈ (V ∩ V₁) ∩ S, q ∈ V ∩ S ∧ (Γ (t, q), q.2) ∈ W ∩ S := fun q hq ↦
    ⟨⟨hq.1.1, hq.2⟩, (hV₁eq.symm.subset ⟨hq.1.2, hq.1.1, hq.2⟩).1,
      ((hΓpath q ⟨hq.1.1, hq.2⟩).2 t ⟨hct, le_rfl⟩).1⟩
  have hgood : Good t' := by
    refine ⟨V ∩ V₁, Γ', hV.inter hV₁, ⟨hpV, ?_⟩, ?_, fun q hq ↦ ?_⟩
    · have : (γ c, s) ∈ (fun q ↦ ((Γ (t, q), q.2) : E × P)) ⁻¹' W ∩ (V ∩ S) :=
        ⟨show (Γ (t, (γ c, s)), s) ∈ W by
          rw [show Γ (t, (γ c, s)) = γ t from hagree ⟨hct, le_rfl⟩]; exact htW,
          hpV, (hγ c ⟨le_rfl, hcd⟩).1⟩
      exact (hV₁eq.subset this).1
    · refine ContinuousOn.if (p := fun z : ℝ × (E × P) ↦ z.1 ≤ t) ?_ ?_ ?_
      · rintro z ⟨hz, hzf⟩
        have hzt : z.1 = t := by
          have h := frontier_le_subset_eq (f := fun z : ℝ × (E × P) ↦ z.1) (g := fun _ ↦ t)
            continuous_fst continuous_const hzf
          exact h
        obtain ⟨-, hW'⟩ := hmemV z.2 hz.2
        change Γ z = F (z.1 - t, (Γ (t, z.2), z.2.2))
        rw [hzt, sub_self, (hFpath _ hW').1, ← hzt]
      · refine hΓ.mono ?_
        rw [closure_eq_iff_isClosed.2 (isClosed_le continuous_fst continuous_const)]
        exact fun z hz ↦ ⟨⟨hz.1.1.1, hz.2⟩, (hmemV z.2 hz.1.2).1⟩
      · refine ContinuousOn.comp hF (ContinuousOn.prodMk
          (continuous_fst.sub continuous_const).continuousOn ?_) ?_
        · exact hend.comp continuousOn_snd fun z hz ↦ (hmemV z.2 hz.1.2).1
        · intro z hz
          have hzt : t ≤ z.1 := by
            have : closure {z : ℝ × (E × P) | ¬ z.1 ≤ t} ⊆ {z | t ≤ z.1} :=
              closure_minimal (fun z hz ↦ (lt_of_not_ge hz).le)
                (isClosed_le continuous_const continuous_fst)
            exact this hz.2
          exact ⟨⟨by linarith, lt_of_le_of_lt (by linarith [hz.1.1.2]) ht'δ⟩, (hmemV z.2 hz.1.2).2⟩
    · obtain ⟨hq', hW'⟩ := hmemV q hq
      have hleft : EqOn (fun x ↦ Γ' (x, q)) (fun x ↦ Γ (x, q)) (Icc c t) := fun x hx ↦ if_pos hx.2
      refine ⟨(if_pos hct).trans (hΓpath q hq').1,
        IsFlowPath.union_Icc hct htt' ((hΓpath q hq').2.congr hleft) ?_⟩
      have hright : EqOn (fun x ↦ Γ' (x, q)) (fun x ↦ F (x + -t, (Γ (t, q), q.2)))
          (Icc t t') := fun x hx ↦ by
        rcases hx.1.eq_or_lt with rfl | hlt
        · simp [Γ', (hFpath _ hW').1]
        · simp [Γ', not_le.2 hlt, sub_eq_add_neg]
      refine (((hFpath _ hW').2.comp_add (-t)).mono fun x hx ↦ ?_).congr hright
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hTd : t' = d := by
    refine min_eq_left (le_of_not_gt fun hlt ↦ ?_)
    have : t' ∈ A := ⟨⟨hct.trans htt', min_le_left _ _⟩, hgood⟩
    have h := le_csSup hbdd this
    rw [show t' = T + ε / 2 from min_eq_right hlt.le] at h
    linarith
  obtain ⟨V', Γ₁, hV', hp', hΓ₁, hpath₁⟩ := hTd ▸ hgood
  exact ⟨V', Γ₁, hV', hp', hΓ₁, hpath₁,
    (hpath₁ _ ⟨hp', (hγ c ⟨le_rfl, hcd⟩).1⟩).2.eqOn hv isPreconnected_Icc hγ ⟨le_rfl, hcd⟩
      (hpath₁ _ ⟨hp', (hγ c ⟨le_rfl, hcd⟩).1⟩).1⟩

variable {m : ℕ} {k : Fin 1 → ℕ} {a : SimplexCategory} {σ : BordismFamily 1 m k a.len}
  {φ : Framing σ.total} {s₀ : Canon.TopologicalSimplex a.len}

/-- A path of the framing on a segment is followed continuously from the nearby starting
points. -/
theorem exists_followPath {δ : ℝ → Canon.Bordism.Ambient 1} (hcd : c ≤ d)
    (hδ : IsFramingPath φ s₀ δ (Icc c d)) :
    ∃ (V : Set (Point 1 a.len)) (Γ : ℝ × Point 1 a.len → Canon.Bordism.Ambient 1), IsOpen V ∧
      (δ c, s₀) ∈ V ∧ ContinuousOn Γ (Icc c d ×ˢ (V ∩ σ.total)) ∧
      (∀ p ∈ V ∩ σ.total,
        Γ (c, p) = p.1 ∧ IsFramingPath φ p.2 (fun x ↦ Γ (x, p)) (Icc c d)) ∧
      ∀ x ∈ Icc c d, Γ (x, (δ c, s₀)) = δ x := by
  obtain ⟨N, hN, hS⟩ := σ.isBordismFamily_total.exists_chart
  obtain ⟨V, G, hV, hpV, hG, hGpath, hGeq⟩ :=
    (isTangentField_coordField (φ := φ) hN hS).exists_follow hcd (hδ.isFlowPath hN)
  let pr : Point 1 a.len → ((Fin N → ℝ) × (Fin 1 → ℝ)) × Canon.TopologicalSimplex a.len :=
    fun p ↦ (projLinear 1 N p.1, p.2)
  have hpr : Continuous pr :=
    ((projLinear 1 N).continuous.comp continuous_fst).prodMk continuous_snd
  have hprS : ∀ p ∈ σ.total, pr p ∈ inclPoint N ⁻¹' σ.total := fun p hp ↦
    mem_preimage_inclPoint_iff hN (e := p.1) (s := p.2) hp
  refine ⟨pr ⁻¹' V, fun z ↦ inclLinear 1 N (G (z.1, pr z.2)), hV.preimage hpr, hpV,
    (inclLinear 1 N).continuous.comp_continuousOn (hG.comp
      (continuous_fst.prodMk (hpr.comp continuous_snd)).continuousOn
      fun z hz ↦ ⟨hz.1, hz.2.1, hprS _ hz.2.2⟩), fun p hp ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨h₀, hpath⟩ := hGpath (pr p) ⟨hp.1, hprS p hp.2⟩
    refine ⟨?_, hpath.isFramingPath hN⟩
    change inclLinear 1 N (G (c, pr p)) = p.1
    rw [h₀]
    exact inclLinear_projLinear_of_mem hN hp.2
  · change inclLinear 1 N (G (x, pr (δ c, s₀))) = δ x
    rw [show G (x, pr (δ c, s₀)) = projLinear 1 N (δ x) from hGeq x hx]
    exact inclLinear_projLinear_of_mem hN (hδ.mem hx)

/-- Near a point two points of one member are joined by a short path of the framing. -/
theorem exists_shortPath {p : Point 1 a.len} (hp : p ∈ σ.total) {O : Set (Point 1 a.len)}
    (hO : O ∈ 𝓝 p) :
    ∃ W : Set (Point 1 a.len), W ∈ 𝓝 p ∧ ∀ q ∈ W, q ∈ σ.total → ∀ q' ∈ W, q' ∈ σ.total →
      q'.2 = q.2 → q.1 ≠ q'.1 → ∃ γ c d, c < d ∧ IsFramingPath φ q.2 γ (Icc c d) ∧
        ((γ c = q.1 ∧ γ d = q'.1) ∨ (γ c = q'.1 ∧ γ d = q.1)) ∧
        ∀ x ∈ Icc c d, (γ x, q.2) ∈ O := by
  obtain ⟨N, hN, hS⟩ := σ.isBordismFamily_total.exists_chart
  obtain ⟨W, δ, τ, F, hW, hpW, hδ, hτ, hF, hFpath, hpairs, -⟩ :=
    (isTangentField_coordField (φ := φ) hN hS).exists_flowBox
      (p := (projLinear 1 N p.1, p.2)) (mem_preimage_inclPoint_iff hN (e := p.1) (s := p.2) hp)
  set q₀ : ((Fin N → ℝ) × (Fin 1 → ℝ)) × Canon.TopologicalSimplex a.len :=
    (projLinear 1 N p.1, p.2)
  have hq₀S : q₀ ∈ inclPoint N ⁻¹' σ.total :=
    mem_preimage_inclPoint_iff hN (e := p.1) (s := p.2) hp
  let f : ℝ × (((Fin N → ℝ) × (Fin 1 → ℝ)) × Canon.TopologicalSimplex a.len) → Point 1 a.len :=
    fun z ↦ (inclLinear 1 N (F z), z.2.2)
  have hf : ContinuousOn f (Ioo (-δ) δ ×ˢ (W ∩ inclPoint N ⁻¹' σ.total)) :=
    ((inclLinear 1 N).continuous.comp_continuousOn hF).prodMk
      (continuous_snd.comp continuous_snd).continuousOn
  have hf0 : f (0, q₀) = p := by
    refine Prod.ext ?_ rfl
    change inclLinear 1 N (F (0, q₀)) = p.1
    rw [(hFpath q₀ ⟨hpW, hq₀S⟩).1]
    exact inclLinear_projLinear_of_mem hN hp
  have hmem₀ : ((0 : ℝ), q₀) ∈ Ioo (-δ) δ ×ˢ (W ∩ inclPoint N ⁻¹' σ.total) :=
    ⟨⟨by linarith, hδ⟩, hpW, hq₀S⟩
  have hev : ∀ᶠ z in 𝓝[Ioo (-δ) δ ×ˢ (W ∩ inclPoint N ⁻¹' σ.total)] ((0 : ℝ), q₀), f z ∈ O :=
    (hf _ hmem₀).preimage_mem_nhdsWithin (hf0.symm ▸ hO)
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 (eventually_nhdsWithin_iff.1 hev)
  obtain ⟨η, hη, hηA⟩ := Metric.mem_nhds_iff.1 hA
  set η' := min η δ
  have hτp : ∀ᶠ q in 𝓝 q₀, |τ q - τ q₀| < η' / 2 := by
    have h := (hτ.continuousAt (hW.mem_nhds hpW)).tendsto.eventually
      (Metric.ball_mem_nhds (τ q₀) (show 0 < η' / 2 by positivity))
    exact h.mono fun q hq ↦ by simpa [Real.dist_eq] using hq
  let pr : Point 1 a.len → ((Fin N → ℝ) × (Fin 1 → ℝ)) × Canon.TopologicalSimplex a.len :=
    fun x ↦ (projLinear 1 N x.1, x.2)
  have hpr : Continuous pr :=
    ((projLinear 1 N).continuous.comp continuous_fst).prodMk continuous_snd
  refine ⟨pr ⁻¹' (B ∩ W ∩ {q | |τ q - τ q₀| < η' / 2}),
    hpr.continuousAt.preimage_mem_nhds (inter_mem (inter_mem hB (hW.mem_nhds hpW)) hτp),
    fun q hq hqT q' hq' hqT' hs hne ↦ ?_⟩
  have key : ∀ q ∈ pr ⁻¹' (B ∩ W ∩ {q | |τ q - τ q₀| < η' / 2}), q ∈ σ.total →
      ∀ q' ∈ pr ⁻¹' (B ∩ W ∩ {q | |τ q - τ q₀| < η' / 2}), q' ∈ σ.total → q'.2 = q.2 →
      τ (pr q) < τ (pr q') → ∃ γ c d, c < d ∧ IsFramingPath φ q.2 γ (Icc c d) ∧
        γ c = q.1 ∧ γ d = q'.1 ∧ ∀ x ∈ Icc c d, (γ x, q.2) ∈ O := by
    intro q hq hqT q' hq' hqT' hs hlt
    have hqS : pr q ∈ inclPoint N ⁻¹' σ.total :=
      mem_preimage_inclPoint_iff hN (e := q.1) (s := q.2) hqT
    have hqS' : pr q' ∈ inclPoint N ⁻¹' σ.total :=
      mem_preimage_inclPoint_iff hN (e := q'.1) (s := q'.2) hqT'
    obtain ⟨hd, hval⟩ := hpairs (pr q) ⟨hq.1.2, hqS⟩ (pr q') ⟨hq'.1.2, hqS'⟩ hs
    obtain ⟨h0, hpath⟩ := hFpath (pr q) ⟨hq.1.2, hqS⟩
    set L := τ (pr q') - τ (pr q) with hL
    have hLη : L < η' := by
      have h₁ := abs_lt.1 (show |τ (pr q) - τ q₀| < η' / 2 from hq.2)
      have h₂ := abs_lt.1 (show |τ (pr q') - τ q₀| < η' / 2 from hq'.2)
      linarith [h₁.1, h₂.2]
    have hsub : Icc 0 L ⊆ Ioo (-δ) δ := fun x hx ↦
      ⟨by linarith [hx.1], by linarith [hx.2, min_le_right η δ]⟩
    refine ⟨fun x ↦ inclLinear 1 N (F (x, pr q)), 0, L, sub_pos.2 hlt,
      (hpath.mono hsub).isFramingPath hN, ?_, ?_, fun x hx ↦
        hAB (show ((x : ℝ), pr q) ∈ A ×ˢ B from ⟨hηA ?_, hq.1.1⟩) ⟨hsub hx, hq.1.2, hqS⟩⟩
    · change inclLinear 1 N (F (0, pr q)) = q.1
      rw [h0]
      exact inclLinear_projLinear_of_mem hN hqT
    · change inclLinear 1 N (F (L, pr q)) = q'.1
      rw [hval]
      exact inclLinear_projLinear_of_mem hN hqT'
    · rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact ⟨by linarith [hx.1], by linarith [hx.2, min_le_left η δ]⟩
  rcases lt_trichotomy (τ (pr q)) (τ (pr q')) with hlt | heq | hlt
  · obtain ⟨γ, c, d, hcd, hγ, h₁, h₂, hO'⟩ := key q hq hqT q' hq' hqT' hs hlt
    exact ⟨γ, c, d, hcd, hγ, Or.inl ⟨h₁, h₂⟩, hO'⟩
  · refine absurd ?_ hne
    have hqS : pr q ∈ inclPoint N ⁻¹' σ.total :=
      mem_preimage_inclPoint_iff hN (e := q.1) (s := q.2) hqT
    have hqS' : pr q' ∈ inclPoint N ⁻¹' σ.total :=
      mem_preimage_inclPoint_iff hN (e := q'.1) (s := q'.2) hqT'
    obtain ⟨-, hval⟩ := hpairs (pr q) ⟨hq.1.2, hqS⟩ (pr q') ⟨hq'.1.2, hqS'⟩ hs
    rw [← heq, sub_self, (hFpath (pr q) ⟨hq.1.2, hqS⟩).1] at hval
    rw [← inclLinear_projLinear_of_mem hN hqT, ← inclLinear_projLinear_of_mem hN hqT']
    exact congrArg (inclLinear 1 N) hval
  · obtain ⟨γ, c, d, hcd, hγ, h₁, h₂, hO'⟩ := key q' hq' hqT' q hq hqT hs.symm hlt
    rw [hs] at hγ hO'
    exact ⟨γ, c, d, hcd, hγ, Or.inr ⟨h₁, h₂⟩, hO'⟩

end CobordismLow.DimensionOne
