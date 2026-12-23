import Canon.Bridge.Proofs.Knot.Movie.SaddleShape
import Mathlib.Topology.Order.IntermediateValue

/-!
# The profile of a saddle at the time of the change

At the time `τ` of the change the profile of a saddle is nowhere negative, and where it is nought
the time is stationary on the surface. These coordinates form an interval, from which the time
along the middle line of the parallelogram moves away to the side on which the profile is cut.

## Main results

* `Canon.LinkCobordism.IsSaddleShape.isCriticalPoint_of_zero`;
* `Canon.LinkCobordism.IsSaddleShape.exists_zero_interval`;
* `Canon.LinkCobordism.IsSaddleShape.eventually_valley`.
-/

noncomputable section

open Set Filter Topology Function
open scoped ContDiff

namespace Canon.LinkCobordism.IsSaddleShape

variable {e : (ℝ × ℝ) ≃ᴬ[ℝ] ℝ × ℝ} {h : ℝ} {L₀ L₁ : Link} {S : LinkCobordism L₀ L₁} {τ σ : ℝ}
  {γ : ℝ → ℝ → ℝ} {p : SpaceTime}

/-- There are times arbitrarily near that of the change on either side. -/
theorem exists_time_near (hS : S.IsSaddleShape e h τ σ γ) {s : ℝ} (hs : s = 1 ∨ s = -1) {N : Set ℝ}
    (hN : N ∈ 𝓝 τ) : ∃ t ∈ N, t ∈ Icc (0 : ℝ) 1 ∧ 0 < s * (σ * (t - τ)) := by
  have hlim : Tendsto (fun d : ℝ => τ + s * σ * d) (𝓝[>] 0) (𝓝 τ) :=
    (Continuous.tendsto' (by fun_prop) 0 τ (by simp)).mono_left nhdsWithin_le_nhds
  obtain ⟨d, hd, hd0 : 0 < d⟩ := ((hlim.eventually (inter_mem hN
    (Icc_mem_nhds hS.time_mem.1 hS.time_mem.2))).and self_mem_nhdsWithin).exists
  refine ⟨_, hd.1, hd.2, ?_⟩
  rcases hs with rfl | rfl <;> rcases hS.sign with rfl | rfl <;> simpa using hd0

/-- At the time of the change the profile is nowhere negative. -/
theorem mem_profileDomain_time (hS : S.IsSaddleShape e h τ σ γ) {q : ℝ}
    (hq : q ∈ Icc (-1 : ℝ) 1) : (q, τ) ∈ profileDomain γ := by
  rw [← hS.continuousOn_profile.1.closure_eq, mem_closure_iff_nhds]
  intro N hN
  obtain ⟨t, ht, ht01, hside⟩ := hS.exists_time_near (.inr rfl)
    ((Continuous.prodMk_right q).continuousAt.preimage_mem_nhds hN)
  exact ⟨(q, t), ht, hq, ht01, (hS.through t ht01 (by linarith) q hq).le⟩

/-- The zeros at the time of the change are inside. -/
theorem mem_Ioo_of_zero (hS : S.IsSaddleShape e h τ σ γ) {q : ℝ} (hq : q ∈ Icc (-1 : ℝ) 1)
    (hz : γ q τ = 0) : q ∈ Ioo (-1 : ℝ) 1 := by
  have hne : ∀ u : ℝ, (u = 1 ∨ u = -1) → q ≠ u := fun u hu e' => by
    subst e'
    rw [hS.profile_edge hu (Ioo_subset_Icc_self hS.time_mem)] at hz
    exact absurd hz (hS.profile_edge_zero_pos hu).ne'
  exact ⟨hq.1.lt_of_ne (hne _ (.inr rfl)).symm, hq.2.lt_of_ne (hne _ (.inl rfl))⟩

/-- The point of a zero lies on the surface over the open square. -/
theorem squarePoint_zero_mem (hS : S.IsSaddleShape e h τ σ γ) {q : ℝ} (hq : q ∈ Icc (-1 : ℝ) 1)
    (hz : γ q τ = 0) :
    ((0 : ℝ), q) ∈ interior profileSquare ∧ squarePoint e h (0, q) τ ∈ S.carrier := by
  have hi : ((0 : ℝ), q) ∈ interior profileSquare :=
    interior_profileSquare ▸ ⟨⟨by norm_num, by norm_num⟩, hS.mem_Ioo_of_zero hq hz⟩
  exact ⟨hi, (hS.squarePoint_mem_iff (interior_subset hi) (Ioo_subset_Icc_self hS.time_mem)).2
    (by simp [hz])⟩

/-- No three coordinates are zeros of the profile at one time other than that of the change. -/
theorem not_three_zeros (hS : S.IsSaddleShape e h τ σ γ) {t a b c : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hne : t ≠ τ) (ha : a ∈ Icc (-1 : ℝ) 1) (hb : b ∈ Icc (-1 : ℝ) 1) (hc : c ∈ Icc (-1 : ℝ) 1)
    (hza : γ a t = 0) (hzb : γ b t = 0) (hzc : γ c t = 0) (hab : a < b) (hbc : b < c) :
    False := by
  rcases lt_trichotomy (σ * (t - τ)) 0 with hs | hs | hs
  · exact (hS.through t ht hs a ha).ne' hza
  · exact hne (by rcases hS.sign with rfl | rfl <;> linarith)
  · obtain ⟨q₁, q₂, -, -, -, hiff⟩ := hS.cut t ht hs
    rcases (hiff a ha).2.1 hza with rfl | rfl <;> rcases (hiff b hb).2.1 hzb with rfl | rfl <;>
      rcases (hiff c hc).2.1 hzc with rfl | rfl <;> linarith

/-- Between two zeros the profile is negative. -/
theorem neg_between (hS : S.IsSaddleShape e h τ σ γ) {t a b c : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hne : t ≠ τ) (ha : a ∈ Icc (-1 : ℝ) 1) (hb : b ∈ Icc (-1 : ℝ) 1) (hza : γ a t = 0)
    (hzb : γ b t = 0) (hac : a < c) (hcb : c < b) : γ c t < 0 := by
  have hc : c ∈ Icc (-1 : ℝ) 1 := ⟨ha.1.trans hac.le, hcb.le.trans hb.2⟩
  rcases lt_trichotomy (σ * (t - τ)) 0 with hs | hs | hs
  · exact absurd hza (hS.through t ht hs a ha).ne'
  · exact absurd (by rcases hS.sign with rfl | rfl <;> linarith) hne
  · obtain ⟨q₁, q₂, -, h₁₂, -, hiff⟩ := hS.cut t ht hs
    refine (hiff c hc).1.2 ?_
    rcases (hiff a ha).2.1 hza with rfl | rfl <;> rcases (hiff b hb).2.1 hzb with rfl | rfl <;>
      constructor <;> linarith

/-- A point of the middle line has its time on the side of the cut. -/
theorem side_nonneg_of_zero (hS : S.IsSaddleShape e h τ σ γ) {q t : ℝ} (hq : q ∈ Icc (-1 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) (hz : γ q t = 0) : 0 ≤ σ * (t - τ) := by
  by_contra hlt
  exact (hS.through t ht (not_le.1 hlt) q hq).ne' hz

/-- The time is stationary at the points of the zeros at the time of the change. -/
theorem isCriticalPoint_of_zero (hS : S.IsSaddleShape e h τ σ γ) {q : ℝ}
    (hq : q ∈ Icc (-1 : ℝ) 1) (hz : γ q τ = 0) : S.IsCriticalPoint (squarePoint e h (0, q) τ) := by
  obtain ⟨hi, hP⟩ := hS.squarePoint_zero_mem hq hz
  set P := squarePoint e h ((0 : ℝ), q) τ with hPdef
  have hcP : squareCoords e P = (0, q) := squareCoords_squarePoint _ _
  refine ⟨hP, ?_⟩
  let sh : SpaceTime →L[ℝ] ℝ × ℝ := (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).prod
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)))).comp (ContinuousLinearMap.fst ℝ _ ℝ)
  set A : SpaceTime →L[ℝ] ℝ × ℝ := e.symm.toContinuousAffineMap.contLinear.comp sh
  have hA : ∀ w, squareCoords e w = A w + e.symm 0 := fun w =>
    congrFun e.symm.toContinuousAffineMap.decomp (shadowPoint w)
  let A₁ : SpaceTime →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp A
  let A₂ : SpaceTime →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp A
  let T₀ : SpaceTime →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ _ ℝ
  have hτ : P.2 ∈ Ioo (0 : ℝ) 1 := hS.time_mem
  have hflat := hS.eventually_flat (p := P) (by rw [hcP]; exact hi)
  -- the surface near the point, seen from the coordinates
  have hnear : ∀ O ∈ 𝓝 P, ∀ π : SpaceTime →L[ℝ] ℝ × ℝ,
      (∀ v ∈ tangentSpan S.carrier P, π v = 0 → v = 0) → π = A₁.prod T₀ ∨ π = A₂.prod T₀ →
      ∃ w ∈ O ∩ S.carrier, squareCoords e w ∈ interior profileSquare ∧ σ * (w.2 - τ) < 0 ∧
        ((π = A₁.prod T₀ → (squareCoords e w).1 = 0) ∧ (π = A₂.prod T₀ → (squareCoords e w).2 =
            q)) := by
    intro O hO π hπ hcase
    obtain ⟨-, -, -, honto⟩ := exists_projection_nhds hP hτ π hπ
    obtain ⟨O', hO'sub, hO', hPO'⟩ := eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hflat)
    have hmem := honto _ (inter_mem hO (hO'.mem_nhds hPO'))
    have hfix : π P = ((π P).1, τ) := Prod.ext rfl (by rcases hcase with rfl | rfl <;> simp [T₀, P])
    have hpre : (fun t : ℝ => ((π P).1, t)) ⁻¹' (π '' ((O ∩ O') ∩ S.carrier)) ∈ 𝓝 τ :=
      (Continuous.prodMk_right _).continuousAt.preimage_mem_nhds (hfix ▸ hmem)
    obtain ⟨t, ⟨w, ⟨⟨hwO, hwO'⟩, hwS⟩, hw⟩, -, hside⟩ := hS.exists_time_near (.inr rfl) hpre
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hw
    refine ⟨w, ⟨hwO, hwS⟩, (hO'sub w hwO' hwS).1, ?_, fun e' => ?_, fun e' => ?_⟩
    · have : w.2 = t := by rcases hcase with rfl | rfl <;> simpa [T₀] using h₂
      rw [this]; linarith
    · subst e'
      have h₁' : (A w).1 = (A P).1 := h₁
      rw [hA, Prod.fst_add, h₁', ← Prod.fst_add, ← hA, hcP]
    · subst e'
      have h₁' : (A w).2 = (A P).2 := h₁
      rw [hA, Prod.snd_add, h₁', ← Prod.snd_add, ← hA, hcP]
  by_cases hinj₁ : ∀ v ∈ tangentSpan S.carrier P, A₁.prod T₀ v = 0 → v = 0
  · -- points of the middle line before the change
    obtain ⟨w, ⟨-, hwS⟩, hwi, hside, hw, -⟩ := hnear univ univ_mem _ hinj₁ (.inl rfl)
    have hsq := (hS.height_and_sq hwS (interior_subset hwi)).2
    rw [hw rfl] at hsq
    exact absurd hside (not_lt.2 (hS.side_nonneg_of_zero (interior_subset hwi).2
      (S.mem_slab w hwS) (by simpa using hsq.symm)))
  by_cases hinj₂ : ∀ v ∈ tangentSpan S.carrier P, A₂.prod T₀ v = 0 → v = 0
  · -- two points with one coordinate and one time
    exfalso
    obtain ⟨O, hO, hinjO, -⟩ := exists_projection_nhds hP hτ _ hinj₂
    set mir : SpaceTime → SpaceTime := fun w =>
      squarePoint e h (-(squareCoords e w).1, (squareCoords e w).2) w.2
    have hmirc : Continuous mir := (continuous_squarePoint e h).comp
      ((((continuous_squareCoords e).fst.neg).prodMk (continuous_squareCoords e).snd).prodMk
        continuous_snd)
    have hmir : mir P = P := by simp [mir, hcP, P]
    obtain ⟨w, ⟨⟨hwO, hwO'⟩, hwS⟩, hwi, hside, -, hw⟩ :=
      hnear (O ∩ mir ⁻¹' O) (inter_mem hO (hmirc.continuousAt.preimage_mem_nhds (hmir.symm ▸ hO)))
        _ hinj₂ (.inr rfl)
    set z := squareCoords e w
    have hz' : (-z.1, z.2) ∈ profileSquare :=
      ⟨⟨by linarith [(interior_subset hwi).1.2], by linarith [(interior_subset hwi).1.1]⟩,
        (interior_subset hwi).2⟩
    have hsq := (hS.height_and_sq hwS (interior_subset hwi)).2
    have hmS : mir w ∈ S.carrier := (hS.squarePoint_mem_iff hz' (S.mem_slab w hwS)).2 (by simpa
        using hsq)
    have heq : mir w = w := hinjO ⟨hwO', hmS⟩ ⟨hwO, hwS⟩ (by
      have hAm : (squareCoords e (mir w)).2 = z.2 := by simp [mir, z]
      simp only [z, hA, Prod.snd_add, add_left_inj] at hAm
      refine Prod.ext ?_ (by simp [T₀, mir])
      exact hAm)
    have hz0 : z.1 = 0 := by
      have := congrArg (fun v => (squareCoords e v).1) heq
      simp [mir, z] at this ⊢
      linarith
    rw [show squareCoords e w = z from rfl, hz0] at hsq
    exact absurd hside (not_lt.2 (hS.side_nonneg_of_zero (interior_subset hwi).2
      (S.mem_slab w hwS) (by simpa using hsq.symm)))
  -- the plane is horizontal
  intro u hu
  push Not at hinj₁ hinj₂
  obtain ⟨v₁, hv₁, hv₁', hv₁0⟩ := hinj₁
  obtain ⟨v₂, hv₂, hv₂', hv₂0⟩ := hinj₂
  by_contra hu2
  let Q : SpaceTime →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).comp (ContinuousLinearMap.fst ℝ _ ℝ)
  have hker : tangentSpan S.carrier P ≤ LinearMap.ker Q.toLinearMap :=
    tangentSpan_le_ker Q.hasFDerivAt (hflat.mono fun w hw => hw.2.1)
  have hzero : ∀ v ∈ tangentSpan S.carrier P, A v = 0 → v.2 = 0 → v = 0 := fun v hv hAv hv2 => by
    have hs : shadowPoint v = 0 := e.symm.toAffineEquiv.linear.map_eq_zero_iff.1 hAv
    refine Prod.ext ?_ hv2
    ext i
    fin_cases i
    exacts [congrArg Prod.fst hs, congrArg Prod.snd hs, hker hv]
  have a₁ : (A v₁).1 = 0 ∧ v₁.2 = 0 := Prod.ext_iff.1 hv₁'
  have a₂ : (A v₂).2 = 0 ∧ v₂.2 = 0 := Prod.ext_iff.1 hv₂'
  have b₁ : (A v₁).2 ≠ 0 := fun b => hv₁0 (hzero _ hv₁ (Prod.ext a₁.1 b) a₁.2)
  have b₂ : (A v₂).1 ≠ 0 := fun b => hv₂0 (hzero _ hv₂ (Prod.ext b a₂.1) a₂.2)
  obtain ⟨c₀, c₁, hli, heq, -⟩ := S.exists_curves hP
  have hrank : Module.finrank ℝ (tangentSpan S.carrier P) = 2 := by
    rw [heq, ← Matrix.range_cons_cons_empty, finrank_span_eq_card hli]
    simp
  have hind : LinearIndependent ℝ ![(⟨v₁, hv₁⟩ : tangentSpan S.carrier P), ⟨v₂, hv₂⟩, ⟨u, hu⟩] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg' : g 0 • v₁ + g 1 • v₂ + g 2 • u = 0 := by
      simpa [Fin.sum_univ_three] using congrArg Subtype.val hg
    have e₂ : g 2 = 0 := by
      have := congrArg Prod.snd hg'
      simp [a₁.2, a₂.2] at this
      exact this.resolve_right hu2
    rw [e₂, zero_smul, add_zero] at hg'
    have e₀ : g 0 = 0 := by
      have := congrArg (fun v => (A v).2) hg'
      simp [a₂.1] at this
      exact this.resolve_right b₁
    have e₁ : g 1 = 0 := by
      have := congrArg (fun v => (A v).1) hg'
      simp [a₁.1] at this
      exact this.resolve_right b₂
    exact Fin.forall_fin_succ.2 ⟨e₀, Fin.forall_fin_succ.2 ⟨e₁, Fin.forall_fin_one.2 e₂⟩⟩
  have : FiniteDimensional ℝ (tangentSpan S.carrier P) :=
    Module.finite_of_finrank_eq_succ hrank
  have := hind.fintype_card_le_finrank
  rw [hrank] at this
  simp at this

/-- Beside a zero at the time of the change the middle line of the graph has the later zeros. -/
theorem exists_zero_right (hS : S.IsSaddleShape e h τ σ γ) {q : ℝ} (hq : q ∈ Icc (-1 : ℝ) 1)
    (hz : γ q τ = 0) (hnear : ∀ η > 0, ∃ z ∈ Ioo q (q + η), γ z τ ≠ 0) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∀ t, 0 < σ * (t - τ) → σ * (t - τ) < ε →
      ∃ z ∈ Ioo q (q + η), z ∈ Icc (-1 : ℝ) 1 ∧ γ z t = 0 := by
  obtain ⟨hi, -⟩ := hS.squarePoint_zero_mem hq hz
  obtain ⟨U, f, hG, -, hU⟩ := hS.exists_squareGraph (hS.isCriticalPoint_of_zero hq hz)
    (by rw [squareCoords_squarePoint]; exact hi) hS.time_mem
  have hm : ((0 : ℝ), q) ∈ U := by simpa using hG.mem
  have hfq : f (0, q) = τ := by simpa using hG.apply_coords
  obtain ⟨ζ, hζ, hball⟩ := Metric.mem_nhds_iff.1
    ((Continuous.prodMk_right (0 : ℝ)).continuousAt.preimage_mem_nhds (hG.isOpen.mem_nhds hm))
  obtain ⟨z₀, hz₀, hne⟩ := hnear (min η ζ) (lt_min hη hζ)
  have hzz : z₀ < q + η ∧ z₀ < q + ζ :=
    ⟨hz₀.2.trans_le (by linarith [min_le_left η ζ]),
      hz₀.2.trans_le (by linarith [min_le_right η ζ])⟩
  have hsub : ∀ z ∈ Icc q z₀, ((0 : ℝ), z) ∈ U := fun z hz' => hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hz'.1, hz'.2, hzz.2])
  have hzero : ∀ z ∈ Icc q z₀, z ∈ Icc (-1 : ℝ) 1 ∧ γ z (f (0, z)) = 0 := fun z hz' => by
    obtain ⟨hzs, -, he⟩ := hU _ (hsub z hz')
    exact ⟨hzs.2, by simpa using he.symm⟩
  have hcont : ContinuousOn (fun z => σ * (f (0, z) - τ)) (Icc q z₀) :=
    continuousOn_const.mul ((hG.contDiffOn.continuousOn.comp (Continuous.prodMk_right
        0).continuousOn
      hsub).sub continuousOn_const)
  have hend := right_mem_Icc.2 hz₀.1.le
  have hpos : 0 < σ * (f (0, z₀) - τ) := by
    refine (hS.side_nonneg_of_zero (hzero _ hend).1 (hU _ (hsub _ hend)).2.1
      (hzero _ hend).2).lt_of_ne fun h0 => hne ?_
    have : f (0, z₀) = τ := by rcases hS.sign with rfl | rfl <;> linarith
    rw [← this]
    exact (hzero _ hend).2
  refine ⟨_, hpos, fun t ht htε => ?_⟩
  obtain ⟨z, hzI, hzt : σ * (f (0, z) - τ) = σ * (t - τ)⟩ :=
    intermediate_value_Icc hz₀.1.le hcont (show σ * (t - τ) ∈ Icc _ _ from
      ⟨by simpa [hfq] using ht.le, htε.le⟩)
  have hft : f (0, z) = t := by rcases hS.sign with rfl | rfl <;> linarith
  refine ⟨z, ⟨hzI.1.lt_of_ne fun e' => ?_, hzI.2.trans_lt hzz.1⟩, (hzero z hzI).1,
    hft ▸ (hzero z hzI).2⟩
  rw [← e', hfq] at hft
  rw [← hft] at ht
  simp at ht

/-- On the other side likewise. -/
theorem exists_zero_left (hS : S.IsSaddleShape e h τ σ γ) {q : ℝ} (hq : q ∈ Icc (-1 : ℝ) 1)
    (hz : γ q τ = 0) (hnear : ∀ η > 0, ∃ z ∈ Ioo (q - η) q, γ z τ ≠ 0) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∀ t, 0 < σ * (t - τ) → σ * (t - τ) < ε →
      ∃ z ∈ Ioo (q - η) q, z ∈ Icc (-1 : ℝ) 1 ∧ γ z t = 0 := by
  obtain ⟨ε, hε, hev⟩ := hS.reverse.exists_zero_right (q := -q)
    ⟨by linarith [hq.2], by linarith [hq.1]⟩ (by simpa using hz) (fun ζ hζ => by
      obtain ⟨z, hz', hne⟩ := hnear ζ hζ
      exact ⟨-z, ⟨by linarith [hz'.2], by linarith [hz'.1]⟩, by simpa using hne⟩) hη
  refine ⟨ε, hε, fun t ht htε => ?_⟩
  obtain ⟨z, hz', hzI, hzt⟩ := hev t ht htε
  exact ⟨-z, ⟨by linarith [hz'.2], by linarith [hz'.1]⟩,
    ⟨by linarith [hzI.2], by linarith [hzI.1]⟩, hzt⟩

/-- The zeros at the time of the change form an interval. -/
theorem exists_zero_interval (hS : S.IsSaddleShape e h τ σ γ) :
    ∃ a b, a ≤ b ∧ -1 < a ∧ b < 1 ∧ (∀ q ∈ Icc (-1 : ℝ) 1, γ q τ = 0 ↔ q ∈ Icc a b) := by
  obtain ⟨hD, hcont⟩ := hS.continuousOn_profile
  have hτ : τ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hS.time_mem
  -- the zeros over all times
  set Z₀ := profileDomain γ ∩ (fun x => γ x.1 x.2) ⁻¹' {0}
  have hZ₀ : IsCompact Z₀ := (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
    (hcont.preimage_isClosed_of_isClosed hD isClosed_singleton) fun x hx => ⟨hx.1.1, hx.1.2.1⟩
  obtain ⟨⟨q₀, t₀⟩, ⟨⟨hq₀, -, -⟩, hz₀⟩, rfl : t₀ = τ⟩ : τ ∈ Prod.snd '' Z₀ := by
    rw [← (hZ₀.image continuous_snd).isClosed.closure_eq, mem_closure_iff_nhds]
    intro N hN
    obtain ⟨t, ht, ht01, hside⟩ := hS.exists_time_near (.inl rfl) hN
    obtain ⟨q₁, q₂, h₁, h₁₂, h₂, hiff⟩ := hS.cut t ht01 (by linarith)
    have hq₁ : q₁ ∈ Icc (-1 : ℝ) 1 := ⟨h₁.le, by linarith⟩
    have h0 : γ q₁ t = 0 := (hiff q₁ hq₁).2.2 (.inl rfl)
    exact ⟨t, ht, (q₁, t), ⟨⟨hq₁, ht01, h0.ge⟩, h0⟩, rfl⟩
  set τ := t₀
  set Z := {q ∈ Icc (-1 : ℝ) 1 | γ q τ = 0} with hZdef
  have hZc : IsCompact Z := by
    have : Z = Icc (-1 : ℝ) 1 ∩ (fun q => (q, τ)) ⁻¹' Z₀ := by
      ext q
      exact ⟨fun hq => ⟨hq.1, hS.mem_profileDomain_time hq.1, hq.2⟩, fun hq => ⟨hq.1, hq.2.2⟩⟩
    rw [this]
    exact isCompact_Icc.inter_right (hZ₀.isClosed.preimage (by fun_prop))
  obtain ⟨a, ha, hale⟩ := hZc.exists_isLeast ⟨q₀, hq₀, hz₀⟩
  obtain ⟨b, hb, hbge⟩ := hZc.exists_isGreatest ⟨q₀, hq₀, hz₀⟩
  refine ⟨a, b, hale hb, (hS.mem_Ioo_of_zero ha.1 ha.2).1, (hS.mem_Ioo_of_zero hb.1 hb.2).2,
    fun q hq => ⟨fun hz => ⟨hale ⟨hq, hz⟩, hbge ⟨hq, hz⟩⟩, fun hq' => by_contra fun hne => ?_⟩⟩
  obtain ⟨a', ⟨ha', ha'q⟩, ha'max⟩ := (hZc.inter_right isClosed_Iic).exists_isGreatest
    (⟨a, ha, hq'.1⟩ : (Z ∩ Iic q).Nonempty)
  obtain ⟨b', ⟨hb', hqb'⟩, hb'min⟩ := (hZc.inter_right isClosed_Ici).exists_isLeast
    (⟨b, hb, hq'.2⟩ : (Z ∩ Ici q).Nonempty)
  have hlt₁ : a' < q := lt_of_le_of_ne ha'q fun e' => hne (e' ▸ ha'.2)
  have hlt₂ : q < b' := lt_of_le_of_ne hqb' fun e' => hne (e'.symm ▸ hb'.2)
  obtain ⟨ε₁, hε₁, hev₁⟩ := hS.exists_zero_right ha'.1 ha'.2 (fun ζ hζ => by
    refine ⟨(a' + min (a' + ζ) q) / 2, ⟨?_, ?_⟩, fun hz => ?_⟩
    · linarith [lt_min (show a' < a' + ζ by linarith) hlt₁]
    · linarith [min_le_left (a' + ζ) q]
    · have hmem : (a' + min (a' + ζ) q) / 2 ∈ Icc (-1 : ℝ) 1 :=
        ⟨by linarith [ha'.1.1, lt_min (show a' < a' + ζ by linarith) hlt₁],
          by linarith [hq.2, min_le_right (a' + ζ) q]⟩
      have : (a' + min (a' + ζ) q) / 2 ≤ a' :=
        ha'max ⟨⟨hmem, hz⟩, show _ ≤ q by linarith [min_le_right (a' + ζ) q]⟩
      linarith [lt_min (show a' < a' + ζ by linarith) hlt₁])
    (η := (q - a') / 2) (by linarith)
  obtain ⟨ε₂, hε₂, hev₂⟩ := hS.exists_zero_left hb'.1 hb'.2 (fun ζ hζ => by
    refine ⟨(b' + max (b' - ζ) q) / 2, ⟨?_, ?_⟩, fun hz => ?_⟩
    · linarith [le_max_left (b' - ζ) q]
    · linarith [max_lt (show b' - ζ < b' by linarith) hlt₂]
    · have hmem : (b' + max (b' - ζ) q) / 2 ∈ Icc (-1 : ℝ) 1 :=
        ⟨by linarith [hq.1, le_max_right (b' - ζ) q],
          by linarith [hb'.1.2, max_lt (show b' - ζ < b' by linarith) hlt₂]⟩
      have : b' ≤ (b' + max (b' - ζ) q) / 2 :=
        hb'min ⟨⟨hmem, hz⟩, show q ≤ _ by linarith [le_max_right (b' - ζ) q]⟩
      linarith [max_lt (show b' - ζ < b' by linarith) hlt₂])
    (η := (b' - q) / 2) (by linarith)
  -- the time has an extremum at the point over `q`
  have hqD := hS.mem_profileDomain_time hq
  obtain ⟨hsq, hPS⟩ := hS.squarePoint_sqrt_mem hqD
  set p₀ := Real.sqrt (γ q τ)
  have hp₀ : 0 < p₀ := Real.sqrt_pos.2 (hqD.2.2.lt_of_ne (Ne.symm hne))
  set P := squarePoint e h (p₀, q) τ
  have hi : (p₀, q) ∈ interior profileSquare := by
    rw [interior_profileSquare]
    refine ⟨⟨by linarith, ?_⟩, by linarith [ha'.1.1], by linarith [hb'.1.2]⟩
    exact (Real.sqrt_lt' one_pos).2 (by simpa using hS.lt_one τ hτ q hq)
  have hmax : ∀ᶠ w in 𝓝[S.carrier] P, σ * (w.2 - τ) ≤ 0 := by
    filter_upwards [hS.eventually_flat (p := P) (by simpa [P] using hi),
      eventually_nhdsWithin_of_eventually_nhds
        ((continuous_squareCoords e).snd.continuousAt.eventually
          (Metric.ball_mem_nhds _ (lt_min (half_pos (sub_pos.2 hlt₁)) (half_pos (sub_pos.2
              hlt₂))))),
      eventually_nhdsWithin_of_eventually_nhds
        (((continuous_const.mul (continuous_snd.sub continuous_const)).continuousAt
          (f := fun w : SpaceTime => σ * (w.2 - τ))).eventually_lt continuousAt_const
          (show σ * (P.2 - τ) < min ε₁ ε₂ by simpa [P] using lt_min hε₁ hε₂)),
      self_mem_nhdsWithin] with w ⟨hwi, _, hwsq⟩ hwq hwt hwS
    by_contra hpos
    push Not at hpos
    have hwne : w.2 ≠ τ := fun e' => by simp [e'] at hpos
    obtain ⟨z₁, hz₁, hz₁I, hz₁0⟩ := hev₁ w.2 hpos (hwt.trans_le (min_le_left _ _))
    obtain ⟨z₂, hz₂, hz₂I, hz₂0⟩ := hev₂ w.2 hpos (hwt.trans_le (min_le_right _ _))
    rw [Real.dist_eq, abs_lt] at hwq
    simp only [P, squareCoords_squarePoint] at hwq
    have := hS.neg_between (S.mem_slab w hwS) hwne hz₁I hz₂I hz₁0 hz₂0
      (c := (squareCoords e w).2)
      (by linarith [hz₁.2, hwq.1, min_le_left ((q - a') / 2) ((b' - q) / 2)])
      (by linarith [hz₂.1, hwq.2, min_le_right ((q - a') / 2) ((b' - q) / 2)])
    linarith [sq_nonneg (squareCoords e w).1]
  have hcrit : S.IsCriticalPoint P := by
    refine (isShearCritical_zero_iff (B := fun _ => (0 : ℝ)) hPS).1
      (isShearCritical_of_isLocalExtrOn (differentiable_const _) hPS hS.time_mem ?_)
    rcases hS.sign with rfl | rfl
    · exact .inr (hmax.mono fun w hw => show w.2 + _ ≤ τ + _ by simpa using hw)
    · exact .inl (hmax.mono fun w hw => show τ + _ ≤ w.2 + _ by simpa using hw)
  obtain ⟨U, f, hG, -, hU⟩ := hS.exists_squareGraph hcrit (by simpa [P] using hi) hS.time_mem
  have hm : (p₀, q) ∈ U := by simpa [P] using hG.mem
  have hfP : f (p₀, q) = τ := by simpa [P] using hG.apply_coords
  have hsub : ∀ᶠ r in 𝓝 p₀, 0 < r ∧ (r, q) ∈ U ∧ σ * (f (r, q) - τ) ≤ 0 := by
    have hline : ContinuousAt (fun r : ℝ => (r, q)) p₀ := by fun_prop
    have hfc : ContinuousAt f (p₀, q) := hG.contDiffOn.continuousOn.continuousAt
        (hG.isOpen.mem_nhds hm)
    have ht : Tendsto (fun r : ℝ => squarePoint e h (r, q) (f (r, q))) (𝓝 p₀) (𝓝[S.carrier] P) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, (hline.eventually (hG.isOpen.mem_nhds hm)).mono
        fun r hr => hG.mem_carrier _ hr⟩
      have := ((continuous_squarePoint e h).continuousAt (x := ((p₀, q), τ))).tendsto.comp
        ((hline.prodMk (hfc.comp (f := fun r : ℝ => (r, q)) hline)).tendsto.trans
          (by simp [hfP]))
      exact this
    exact (eventually_gt_nhds hp₀).and ((hline.eventually (hG.isOpen.mem_nhds hm)).and
      ((ht.eventually hmax).mono fun r hr => by simpa using hr))
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff_ball.1 hsub
  have hI : ∀ r ∈ Icc (p₀ - η / 2) (p₀ + η / 2), r ∈ Metric.ball p₀ η := fun r hr => by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hr.1, hr.2]
  have hfc : ContinuousOn (fun r => σ * f (r, q)) (Icc (p₀ - η / 2) (p₀ + η / 2)) :=
    continuousOn_const.mul (hG.contDiffOn.continuousOn.comp (by fun_prop)
      fun r hr => (hball r (hI r hr)).2.1)
  have hinj : InjOn (fun r => σ * f (r, q)) (Icc (p₀ - η / 2) (p₀ + η / 2)) := by
    intro r hr u hu (he : σ * f (r, q) = σ * f (u, q))
    have he' : f (r, q) = f (u, q) := mul_left_cancel₀
      (by rcases hS.sign with rfl | rfl <;> norm_num) he
    have hsq := (hU _ (hball r (hI r hr)).2.1).2.2
    rw [he', ← (hU _ (hball u (hI u hu)).2.1).2.2] at hsq
    exact (pow_left_inj₀ (hball r (hI r hr)).1.le (hball u (hI u hu)).1.le two_ne_zero).1 hsq
  have hmid : p₀ ∈ Icc (p₀ - η / 2) (p₀ + η / 2) := ⟨by linarith, by linarith⟩
  have hle : ∀ r ∈ Icc (p₀ - η / 2) (p₀ + η / 2), σ * f (r, q) ≤ σ * f (p₀, q) := fun r hr => by
    have := (hball r (hI r hr)).2.2
    rw [hfP]
    linarith
  rcases hfc.strictMonoOn_of_injOn_Icc' (by linarith) hinj with hmo | hmo
  · exact absurd (hle _ (right_mem_Icc.2 (by linarith)))
      (not_le.2 (hmo hmid (right_mem_Icc.2 (by linarith)) (by linarith)))
  · exact absurd (hle _ (left_mem_Icc.2 (by linarith)))
      (not_le.2 (hmo (left_mem_Icc.2 (by linarith)) hmid (by linarith)))

/-- Left of a point of the interval of zeros the time on the middle line comes back to that of the
change. -/
theorem eventually_valley_left (hS : S.IsSaddleShape e h τ σ γ) {a b m q : ℝ}
    (hiff : ∀ u ∈ Icc (-1 : ℝ) 1, γ u τ = 0 ↔ u ∈ Icc a b) (hab : a ≤ b) (hb : b < 1)
    (hm : m ≤ b) (hq : q ∈ Icc (-1 : ℝ) 1) (hz : γ q τ = 0) :
    ∀ᶠ x in 𝓝[S.carrier] squarePoint e h (0, q) τ ×ˢ 𝓝[S.carrier] squarePoint e h (0, q) τ,
      (squareCoords e x.1).1 = 0 → (squareCoords e x.2).1 = 0 →
        (squareCoords e x.1).2 ≤ (squareCoords e x.2).2 → (squareCoords e x.2).2 ≤ m →
          σ * x.2.2 ≤ σ * x.1.2 := by
  obtain ⟨hi, -⟩ := hS.squarePoint_zero_mem hq hz
  set P := squarePoint e h ((0 : ℝ), q) τ
  obtain ⟨U, f, hG, -, hU⟩ := hS.exists_squareGraph (hS.isCriticalPoint_of_zero hq hz)
    (by rw [squareCoords_squarePoint]; exact hi) hS.time_mem
  have hm0 : ((0 : ℝ), q) ∈ U := by simpa [P] using hG.mem
  have hfq : f (0, q) = τ := by simpa [P] using hG.apply_coords
  obtain ⟨hqa, hqb⟩ := (hiff q hq).1 hz
  have hbI : b ∈ Icc (-1 : ℝ) 1 := ⟨hq.1.trans hqb, hb.le⟩
  obtain ⟨ε, hε, hright⟩ := hS.exists_zero_right hbI ((hiff b hbI).2 ⟨hab, le_rfl⟩) (fun ζ hζ => by
    refine ⟨b + min ζ (1 - b) / 2, ⟨?_, ?_⟩, fun h0 => ?_⟩
    · linarith [lt_min hζ (sub_pos.2 hb)]
    · linarith [min_le_left ζ (1 - b)]
    · have := (hiff _ ⟨by linarith [hbI.1, lt_min hζ (sub_pos.2 hb)],
        by linarith [min_le_right ζ (1 - b)]⟩).1 h0
      linarith [this.2, lt_min hζ (sub_pos.2 hb)]) one_pos
  set g : ℝ → ℝ := fun u => f (0, u)
  have hline : Continuous fun u : ℝ => ((0 : ℝ), u) := Continuous.prodMk_right 0
  have hgU : ∀ᶠ u in 𝓝 q, ((0 : ℝ), u) ∈ U := hline.continuousAt.eventually (hG.isOpen.mem_nhds hm0)
  have hgc : ContinuousAt g q :=
    (hG.contDiffOn.continuousOn.continuousAt (hG.isOpen.mem_nhds hm0)).comp hline.continuousAt
  have hon : ∀ᶠ u in 𝓝 q, u ∈ Icc a b → u ∈ Icc (-1 : ℝ) 1 → g u = τ := by
    have ht : Tendsto (fun u => squarePoint e h ((0 : ℝ), u) τ) (𝓝 q) (𝓝 P) :=
      ((continuous_squarePoint e h).comp (hline.prodMk continuous_const)).tendsto q
    filter_upwards [ht.eventually (eventually_nhdsWithin_iff.1 hG.eventually_mem)] with u hu hu' huI
    obtain ⟨-, hpt⟩ := hu (hS.squarePoint_zero_mem huI ((hiff u huI).2 hu')).2
    simpa [g] using (congrArg Prod.snd hpt).symm
  have hsmall : ∀ᶠ u in 𝓝 q, σ * (g u - τ) < ε :=
    (continuousAt_const.mul (hgc.sub continuousAt_const)).eventually_lt continuousAt_const
      (by simp [g, hfq, hε])
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hgU.and (hon.and hsmall))
  have hevc : ∀ᶠ w in 𝓝[S.carrier] P, (squareCoords e w).2 ∈ Metric.ball q η ∧
      w = squarePoint e h (squareCoords e w) (f (squareCoords e w)) := by
    refine (eventually_nhdsWithin_of_eventually_nhds ?_).and (hG.eventually_mem.mono fun w hw =>
        hw.2)
    exact (continuous_squareCoords e).snd.continuousAt.eventually
      (show Metric.ball q η ∈ 𝓝 (squareCoords e P).2 by
        rw [show (squareCoords e P).2 = q by simp [P]]; exact Metric.ball_mem_nhds q hη)
  filter_upwards [hevc.prod_mk hevc] with x ⟨⟨h₁b, h₁⟩, h₂b, h₂⟩ e₁ e₂ hle hlem
  have hv : ∀ w : SpaceTime, w = squarePoint e h (squareCoords e w) (f (squareCoords e w)) →
      (squareCoords e w).1 = 0 → w.2 = g (squareCoords e w).2 := fun w hw hw0 => by
    rw [congrArg Prod.snd hw]
    exact congrArg f (Prod.ext hw0 rfl)
  rw [hv _ h₁ e₁, hv _ h₂ e₂]
  set u₁ := (squareCoords e x.1).2
  set u₂ := (squareCoords e x.2).2
  have hball' : ∀ u ∈ Metric.ball q η, u ∈ Icc (-1 : ℝ) 1 ∧ γ u (g u) = 0 ∧ 0 ≤ σ * (g u - τ) := by
    intro u hu
    obtain ⟨hs, hgt, he⟩ := hU _ (hball u hu).1
    have he' : γ u (g u) = 0 := by simpa using he.symm
    exact ⟨hs.2, he', hS.side_nonneg_of_zero hs.2 hgt he'⟩
  rcases le_or_gt a u₁ with h₁a | h₁a
  · rw [(hball u₁ h₁b).2.1 ⟨h₁a, (hle.trans hlem).trans hm⟩ (hball' u₁ h₁b).1,
      (hball u₂ h₂b).2.1 ⟨h₁a.trans hle, hlem.trans hm⟩ (hball' u₂ h₂b).1]
  rcases le_or_gt a u₂ with h₂a | h₂a
  · rw [(hball u₂ h₂b).2.1 ⟨h₂a, hlem.trans hm⟩ (hball' u₂ h₂b).1]
    linarith [(hball' u₁ h₁b).2.2]
  -- left of the interval
  have hab' : ∀ u ∈ Icc u₁ a, u ∈ Metric.ball q η := fun u hu => by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at h₁b ⊢
    constructor <;> linarith [hu.1, hu.2]
  have hleft : ∀ u ∈ Icc u₁ a, u ≠ a → g u ≠ τ := fun u hu hne e' => by
    have := ((hiff u (hball' u (hab' u hu)).1).1 (e' ▸ (hball' u (hab' u hu)).2.1)).1
    exact hne (le_antisymm hu.2 this)
  have hinj : InjOn (fun u => σ * g u) (Icc u₁ a) := by
    intro u hu v hv' (he : σ * g u = σ * g v)
    have he' : g u = g v := mul_left_cancel₀ (by rcases hS.sign with rfl | rfl <;> norm_num) he
    by_contra hne
    wlog hlt : u < v generalizing u v
    · exact this hv' hu he.symm he'.symm (Ne.symm hne) ((not_lt.1 hlt).lt_of_ne (Ne.symm hne))
    have huτ := hleft u hu (hlt.trans_le hv'.2).ne
    have hpos : 0 < σ * (g u - τ) := (hball' u (hab' u hu)).2.2.lt_of_ne fun h0 =>
      huτ (by rcases hS.sign with rfl | rfl <;> linarith)
    obtain ⟨z, hz', hzI, hz0⟩ := hright (g u) hpos (hball u (hab' u hu)).2.2
    exact hS.not_three_zeros (hU _ (hball u (hab' u hu)).1).2.1 huτ
      (hball' u (hab' u hu)).1 (hball' v (hab' v hv')).1 hzI (hball' u (hab' u hu)).2.1
      (show γ v (g u) = 0 by rw [he']; exact (hball' v (hab' v hv')).2.1) hz0 hlt (by linarith
          [hv'.2, hz'.1])
  have hgcI : ContinuousOn (fun u => σ * g u) (Icc u₁ a) :=
    continuousOn_const.mul (hG.contDiffOn.continuousOn.comp hline.continuousOn
      fun u hu => (hball u (hab' u hu)).1)
  have hga : g a = τ :=
    (hball a (hab' a (right_mem_Icc.2 h₁a.le))).2.1 ⟨le_rfl, hab⟩
      (hball' a (hab' a (right_mem_Icc.2 h₁a.le))).1
  rcases hgcI.strictMonoOn_of_injOn_Icc' h₁a.le hinj with hmo | hmo
  · have := hmo (left_mem_Icc.2 h₁a.le) (right_mem_Icc.2 h₁a.le) h₁a
    simp only [hga] at this
    linarith [(hball' u₁ h₁b).2.2]
  · exact hmo.antitoneOn (left_mem_Icc.2 h₁a.le) ⟨hle, h₂a.le⟩ hle

/-- About a point of the interval of zeros the time on the middle line is a valley on the side of
the cut. -/
theorem eventually_valley (hS : S.IsSaddleShape e h τ σ γ) {a b m q : ℝ}
    (hiff : ∀ u ∈ Icc (-1 : ℝ) 1, γ u τ = 0 ↔ u ∈ Icc a b) (ha : -1 < a) (hb : b < 1)
    (hm : m ∈ Icc a b) (hq : q ∈ Icc (-1 : ℝ) 1) (hz : γ q τ = 0) :
    ∀ᶠ x in 𝓝[S.carrier] squarePoint e h (0, q) τ ×ˢ 𝓝[S.carrier] squarePoint e h (0, q) τ,
      (squareCoords e x.1).1 = 0 → (squareCoords e x.2).1 = 0 →
        (squareCoords e x.1).2 ≤ (squareCoords e x.2).2 →
          ((squareCoords e x.2).2 ≤ m → σ * x.2.2 ≤ σ * x.1.2) ∧
            (m ≤ (squareCoords e x.1).2 → σ * x.1.2 ≤ σ * x.2.2) := by
  have hab : a ≤ b := hm.1.trans hm.2
  have hr := hS.reverse.eventually_valley_left (a := -b) (b := -a) (m := -m) (q := -q)
    (fun u hu => by
      rw [hiff (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩, mem_Icc, mem_Icc]
      constructor <;> intro hh <;> constructor <;> linarith [hh.1, hh.2])
    (by linarith) (by linarith) (by linarith [hm.1]) ⟨by linarith [hq.2], by linarith [hq.1]⟩
    (by simpa using hz)
  rw [show squarePoint (reverseSecond.trans e) h ((0 : ℝ), -q) τ = squarePoint e h (0, q) τ by
    show squarePoint e h (reverseSecond (0, -q)) τ = _
    rw [reverseSecond_apply, neg_neg]] at hr
  have hl := hS.eventually_valley_left hiff hab hb hm.2 hq hz
  have hswap := (tendsto_snd.prodMk tendsto_fst).eventually hr
  filter_upwards [hl, hswap] with x hx hx' e₁ e₂ hle
  refine ⟨hx e₁ e₂ hle, fun hmle => hx' e₂ e₁ (neg_le_neg hle) (neg_le_neg hmle)⟩

end Canon.LinkCobordism.IsSaddleShape

end
