/-
Progressive isotopies do not change the reading of a string diagram.
-/
import Canon.Lemmas.DefectTQFT.Gray.StringDiagram.Lists
import Canon.Lemmas.DefectTQFT.Gray.StringDiagram.Reading

/-!
# The reading is invariant under progressive isotopies

A line that meets the height of a vertex still does so a short time later. So the numbers of lines
below and above a vertex do not drop, and since they are bounded by the words at the sides they stay
the same.

* `StringDiagram.IsProgressiveIsotopic.reading_eq`
-/

open CategoryTheory Set Filter Topology Function
open scoped unitInterval

universe u

namespace DefectTQFT.StringDiagram

variable {D : DefectData₃.{u}} {a b : D.D3}
  {G : ∀ {c d : D.D3}, SurfaceWord D c d → SurfaceWord D c d → Type u}

/-- The inverse of a continuous bijection from a compact set is continuous. -/
theorem continuousOn_invFunOn {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    [Nonempty X] {f : X → Y} {K : Set X} {L : Set Y} (hK : IsCompact K) (hf : ContinuousOn f K)
    (h : BijOn f K L) : ContinuousOn (invFunOn f K) L := by
  refine continuousOn_iff_isClosed.2 fun C hC => ⟨f '' (K ∩ C),
    ((hK.inter_right hC).image_of_continuousOn (hf.mono inter_subset_left)).isClosed, ?_⟩
  ext q
  refine and_congr_left fun hq => ⟨fun hqC => ?_, ?_⟩
  · exact ⟨_, ⟨h.surjOn.mapsTo_invFunOn hq, hqC⟩, h.surjOn.rightInvOn_invFunOn hq⟩
  · rintro ⟨p, hp, rfl⟩
    change invFunOn f K (f p) ∈ C
    rw [h.injOn.leftInvOn_invFunOn hp.1]
    exact hp.2

/-- If near every point of a finite set `S` there are points of the sets `T t`, then these have at
least as many points. -/
theorem eventually_ncard_le {ι X : Type*} [TopologicalSpace X] [T2Space X] {F : Filter ι}
    {S : Set X} {T : ι → Set X} (hS : S.Finite) (hT : ∀ t, (T t).Finite)
    (h : ∀ x ∈ S, ∀ U ∈ 𝓝 x, ∀ᶠ t in F, ∃ y ∈ T t, y ∈ U) : ∀ᶠ t in F, S.ncard ≤ (T t).ncard := by
  obtain ⟨U, hU, hd⟩ := hS.t2_separation
  filter_upwards [(eventually_all_finite hS).2 fun x hx =>
    h x hx (U x) ((hU x).2.mem_nhds (hU x).1)] with t ht
  choose! y hy hyU using ht
  refine ncard_le_ncard_of_injOn y hy (fun x hx x' hx' e => ?_) (hT t)
  by_contra hne
  exact disjoint_left.1 (hd hx hx' hne) (hyU x hx) (e ▸ hyU x' hx')

section

variable {f g : SurfaceWord D a b} {φ : (Fin 2 → I) → StratumLabel G}
  {Φ : I → (Fin 2 → I) → StratumLabel G} {h : I → (Fin 2 → I) → Fin 2 → I} {t₀ : I}

/-- The points of the lines and vertices move continuously. -/
theorem tendsto_isotopy
    (hc : ContinuousOn (fun q : I × (Fin 2 → I) => h q.1 q.2) (univ ×ˢ {q | (φ q).dim < 2}))
    (hid : ∀ q, (φ q).dim < 2 → h t₀ q = q) {q : Fin 2 → I} (hq : (φ q).dim < 2) (i : Fin 2) :
    Tendsto (fun t => h t q i) (𝓝 t₀) (𝓝 (q i)) := by
  have : Continuous fun t => h t q :=
    hc.comp_continuous (f := fun t => (t, q)) (by fun_prop) fun t => ⟨trivial, hq⟩
  exact ((continuous_apply i).comp this).tendsto' _ _ (congrFun (hid q hq) i)

/-- A line at the height of a vertex is still there a short time later. -/
theorem eventually_exists_line (hφ : IsStringDiagram f g φ)
    (hc : ContinuousOn (fun q : I × (Fin 2 → I) => h q.1 q.2) (univ ×ˢ {q | (φ q).dim < 2}))
    (hid : ∀ q, (φ q).dim < 2 → h t₀ q = q) (hlab : ∀ t q, (φ q).dim < 2 → Φ t (h t q) = φ q)
    {v : Fin 2 → I} (hv : (φ v).dim = 0) {x : I} (hx : (φ ![x, v 1]).dim = 1) {U : Set I}
    (hU : U ∈ 𝓝 x) : ∀ᶠ t in 𝓝 t₀, ∃ z ∈ U, (Φ t ![z, h t v 1]).dim = 1 := by
  obtain ⟨P, H, rfl⟩ := hφ.exists_isSweep
  have hv1 := H.mem_Ioo_of_dim hv
  have hx1 : (x : ℝ) ∈ Ioo (0 : ℝ) 1 := ((H.slice (v 1)).mem (↑x, _)
    ((H.slice _).mem_iff.2 ⟨rfl, hx.trans_lt one_lt_two⟩)).1
  obtain ⟨c, hxc⟩ : ∃ c, paint a (P (v 1)) x = .line c := by
    rcases hk : paint a (P (v 1)) x with _ | c | _
    · exact absurd ((congrArg _ hk).symm.trans hx) (by simp [StratumLabel.dim])
    · exact ⟨c, rfl⟩
    · exact absurd ((congrArg _ hk).symm.trans hx) (by simp [StratumLabel.dim])
  obtain ⟨γ, hγ, hγx, hγP⟩ := H.eventually_line hxc
  set r : ℝ → Fin 2 → I := fun y => ![projIcc 0 1 zero_le_one (γ y), projIcc 0 1 zero_le_one y]
  have hr : Continuous r := by
    have := continuous_projIcc (h := zero_le_one (α := ℝ))
    have := hγ.continuous
    fun_prop
  have hr0 : r (v 1) = ![x, v 1] := by simp [r, hγx]
  have hrc : ∀ᶠ y in 𝓝 (v 1 : ℝ), sweepDiagram a P (r y) = .line c := by
    have h1 := hγ.continuous.tendsto' _ _ hγx
    filter_upwards [(tendsto_id.prodMk_nhds h1).eventually hγP,
      h1.eventually (Ioo_mem_nhds hx1.1 hx1.2), Ioo_mem_nhds hv1.1 hv1.2] with y hy hy1 hy2
    have e0 : ((r y 0 : I) : ℝ) = γ y := by simp [r, projIcc_of_mem _ (Ioo_subset_Icc_self hy1)]
    have e1 : ((r y 1 : I) : ℝ) = y := by simp [r, projIcc_of_mem _ (Ioo_subset_Icc_self hy2)]
    rw [sweepDiagram, e0, e1]
    exact hy.trans (by simp [paint])
  have hrK : ∀ {y : ℝ}, sweepDiagram a P (r y) = .line c → (sweepDiagram a P (r y)).dim < 2 :=
    fun hy => by rw [hy]; exact one_lt_two
  have hlim : Tendsto (fun q : I × ℝ => h q.1 (r q.2)) (𝓝 (t₀, ↑(v 1))) (𝓝 ![x, v 1]) := by
    have h0 := hrK hrc.self_of_nhds
    have h1 := hc (t₀, r (v 1)) ⟨trivial, h0⟩
    rw [ContinuousWithinAt, hid _ h0, hr0] at h1
    refine h1.comp (f := fun q : I × ℝ => (q.1, r q.2)) (tendsto_nhdsWithin_iff.2
      ⟨Continuous.tendsto' (by fun_prop) _ _ (by rw [hr0]), ?_⟩)
    exact (continuous_snd.tendsto (t₀, (v 1 : ℝ))).eventually hrc |>.mono fun q hq =>
      ⟨trivial, hrK hq⟩
  have h1 := hlim.eventually
    ((continuous_apply (0 : Fin 2)).tendsto' ![x, v 1] x rfl |>.eventually hU)
  rw [nhds_prod_eq, eventually_prod_iff] at h1
  obtain ⟨pa, hpa, pb, hpb, hp⟩ := h1
  obtain ⟨u₁, u₂, hu, hu', hS⟩ := exists_Icc_mem_subset_of_mem_nhds
    (hpb.and (hrc.and (Ioo_mem_nhds hv1.1 hv1.2)))
  rw [Icc_mem_nhds_iff] at hu'
  have hlim1 : ∀ q, (sweepDiagram a P q).dim < 2 → Tendsto (fun t => h t q 1) (𝓝 t₀) (𝓝 (q 1)) :=
    fun q hq => tendsto_isotopy hc hid hq 1
  have hr1 : ∀ y ∈ Icc u₁ u₂, ((r y 1 : I) : ℝ) = y := fun y hy => by
    simp [r, projIcc_of_mem _ (Ioo_subset_Icc_self (hS hy).2.2)]
  have hu₁ := left_mem_Icc.2 (hu.1.trans hu.2)
  have hu₂ := right_mem_Icc.2 (hu.1.trans hu.2)
  filter_upwards [hpa, (hlim1 _ (hrK (hS hu₁).2.1)).eventually_lt (hlim1 v (hv.trans_lt two_pos))
      (Subtype.coe_lt_coe.1 ((hr1 u₁ hu₁).trans_lt hu'.1)),
    (hlim1 v (hv.trans_lt two_pos)).eventually_lt (hlim1 _ (hrK (hS hu₂).2.1))
      (Subtype.coe_lt_coe.1 (hu'.2.trans_eq (hr1 u₂ hu₂).symm))] with t hta h1 h2
  have hcont : ContinuousOn (fun y => h t (r y) 1) (Icc u₁ u₂) := by
    refine (continuous_apply 1).comp_continuousOn
      (hc.comp (f := fun y => (t, r y)) ?_ fun y hy => ?_)
    · fun_prop
    · exact ⟨trivial, hrK (hS hy).2.1⟩
  obtain ⟨y, hy, hyv⟩ := intermediate_value_Icc (hu.1.trans hu.2) hcont ⟨h1.le, h2.le⟩
  refine ⟨h t (r y) 0, hp hta (hS hy).1, ?_⟩
  have e : ![h t (r y) 0, h t v 1] = h t (r y) := by
    funext i
    fin_cases i
    exacts [rfl, hyv.symm]
  rw [e, hlab t _ (hrK (hS hy).2.1), (hS hy).2.1]
  rfl

/-- The numbers of lines below and above a vertex do not drop for a short time. -/
theorem eventually_counts_le (hφ : IsStringDiagram f g φ) (hΦ : ∀ t, IsStringDiagram f g (Φ t))
    (hc : ContinuousOn (fun q : I × (Fin 2 → I) => h q.1 q.2) (univ ×ˢ {q | (φ q).dim < 2}))
    (hid : ∀ q, (φ q).dim < 2 → h t₀ q = q) (hlab : ∀ t q, (φ q).dim < 2 → Φ t (h t q) = φ q)
    {v : Fin 2 → I} (hv : (φ v).dim = 0) : ∀ᶠ t in 𝓝 t₀,
      {x | x < v 0 ∧ (φ ![x, v 1]).dim = 1}.ncard ≤
        {x | x < h t v 0 ∧ (Φ t ![x, h t v 1]).dim = 1}.ncard ∧
      {x | v 0 < x ∧ (φ ![x, v 1]).dim = 1}.ncard ≤
        {x | h t v 0 < x ∧ (Φ t ![x, h t v 1]).dim = 1}.ncard := by
  have hlt : ∀ {k : StratumLabel G}, k.dim = 1 → k.dim < 2 := fun h => h.trans_lt one_lt_two
  have hlim := tendsto_isotopy hc hid (hv.trans_lt two_pos) 0
  refine (eventually_ncard_le ((hφ.finite_segment _).subset fun x hx => hlt hx.2)
    (fun t => ((hΦ t).finite_segment _).subset fun x hx => hlt hx.2) fun x hx U hU => ?_).and
    (eventually_ncard_le ((hφ.finite_segment _).subset fun x hx => hlt hx.2)
    (fun t => ((hΦ t).finite_segment _).subset fun x hx => hlt hx.2) fun x hx U hU => ?_)
  · obtain ⟨m, hxm, hmv⟩ := exists_between hx.1
    filter_upwards [eventually_exists_line hφ hc hid hlab hv hx.2 (inter_mem hU (Iio_mem_nhds hxm)),
      hlim.eventually (lt_mem_nhds hmv)] with t ⟨y, hy, hyt⟩ ht
    exact ⟨y, ⟨lt_trans hy.2 ht, hyt⟩, hy.1⟩
  · obtain ⟨m, hvm, hmx⟩ := exists_between hx.1
    filter_upwards [eventually_exists_line hφ hc hid hlab hv hx.2 (inter_mem hU (Ioi_mem_nhds hmx)),
      hlim.eventually (gt_mem_nhds hvm)] with t ⟨y, hy, hyt⟩ ht
    exact ⟨y, ⟨lt_trans ht hy.2, hyt⟩, hy.1⟩

/-- The reading does not change for a short time. -/
theorem eventually_reading_eq (hφ : IsStringDiagram f g φ) (hΦ : ∀ t, IsStringDiagram f g (Φ t))
    (hc : ContinuousOn (fun q : I × (Fin 2 → I) => h q.1 q.2) (univ ×ˢ {q | (φ q).dim < 2}))
    (hid : ∀ q, (φ q).dim < 2 → h t₀ q = q)
    (hb : ∀ t, BijOn (h t) {q | (φ q).dim < 2} {q | (Φ t q).dim < 2} ∧
      ∀ q, (φ q).dim < 2 → Φ t (h t q) = φ q) {X : StepSequence G f g} (hX : IsReading X φ)
    {Y : I → StepSequence G f g} (hY : ∀ t, IsReading (Y t) (Φ t)) : ∀ᶠ t in 𝓝 t₀, X = Y t := by
  have hfin : {q | (φ q).dim = 0}.Finite := hφ.isLocallyProgressiveSquare.finite_points
  have hlt : ∀ {q : Fin 2 → I}, (φ q).dim = 0 → (φ q).dim < 2 := fun h => h.trans_lt two_pos
  have h1 : ∀ᶠ t in 𝓝 t₀, ∀ p ∈ {q | (φ q).dim = 0}, ∀ q ∈ {q | (φ q).dim = 0}, p 1 < q 1 →
      h t p 1 < h t q 1 :=
    (eventually_all_finite hfin).2 fun p hp => (eventually_all_finite hfin).2 fun q hq => by
      by_cases hpq : p 1 < q 1
      · exact ((tendsto_isotopy hc hid (hlt hp) 1).eventually_lt (tendsto_isotopy hc hid (hlt hq) 1)
          hpq).mono fun t ht _ => ht
      · exact .of_forall fun t ht => absurd ht hpq
  have h2 := (eventually_all_finite hfin).2 fun p hp =>
    eventually_counts_le hφ hΦ hc hid (fun t => (hb t).2) hp
  filter_upwards [h1, h2] with t h1 h2
  refine hX.eq_of_bijOn (hY t) (κ := h t) ⟨fun q hq => ?_, (hb t).1.injOn.mono fun q hq => hlt hq,
    fun q hq => ?_⟩ (fun p q hp hq => h1 p hp q hq) fun p hp =>
      ⟨(h2 p hp).1, ((hb t).2 p (hlt hp)).symm, (h2 p hp).2⟩
  · exact (congrArg _ ((hb t).2 q (hlt hq))).trans hq
  · obtain ⟨p, hp, rfl⟩ := (hb t).1.surjOn (show (Φ t q).dim < 2 from hq.trans_lt two_pos)
    exact ⟨p, (congrArg _ ((hb t).2 p hp)).symm.trans hq, rfl⟩

/-- **Progressive isotopies do not change the reading.** -/
theorem IsProgressiveIsotopic.reading_eq {ψ : (Fin 2 → I) → StratumLabel G}
    (H : IsProgressiveIsotopic f g φ ψ) {X Y : StepSequence G f g} (hX : IsReading X φ)
    (hY : IsReading Y ψ) : X = Y := by
  obtain ⟨Φ, h, hΦ, rfl, rfl, hid, hc, hb⟩ := H
  have hread : ∀ t, ∃ Z : StepSequence G f g, IsReading Z (Φ t) := fun t => by
    obtain ⟨P, hP, e⟩ := (hΦ t).exists_isSweep
    rw [e]
    exact hP.exists_isReading
  choose Z hZ using hread
  rw [hX.unique (hZ 0), hY.unique (hZ 1)]
  refine isPreconnected_univ.induction₂ (fun s t => Z s = Z t) (fun t₀ _ => ?_)
    (fun _ _ _ _ _ _ => Eq.trans) (fun _ _ _ _ => Eq.symm) (mem_univ 0) (mem_univ 1)
  refine nhdsWithin_le_nhds ?_
  have hK : IsCompact {q | (Φ 0 q).dim < 2} := by
    have := ((hΦ 0).isLocallyProgressiveSquare.isClosed_skeleton 1).isCompact
    simpa only [Nat.lt_succ_iff] using this
  have hct : ContinuousOn (h t₀) {q | (Φ 0 q).dim < 2} :=
    hc.comp (f := fun q => (t₀, q)) (by fun_prop) fun q hq => ⟨trivial, hq⟩
  have hinv := (hb t₀).1.invOn_invFunOn
  have hi := (hb t₀).1.symm hinv.symm
  have hic := continuousOn_invFunOn hK hct (hb t₀).1
  refine eventually_reading_eq (hΦ t₀) hΦ
    (h := fun t => h t ∘ invFunOn (h t₀) {q | (Φ 0 q).dim < 2}) ?_ (fun q hq => hinv.2 hq)
    (fun t => ⟨(hb t).1.comp hi, fun q hq => ?_⟩) (hZ t₀) hZ
  · refine hc.comp (f := fun q : I × (Fin 2 → I) =>
      (q.1, invFunOn (h t₀) {q | (Φ 0 q).dim < 2} q.2)) ?_ fun q hq => ⟨trivial, hi.mapsTo hq.2⟩
    exact continuousOn_fst.prodMk (hic.comp continuousOn_snd fun q hq => hq.2)
  · rw [Function.comp_apply, (hb t).2 _ (hi.mapsTo hq), ← (hb t₀).2 _ (hi.mapsTo hq), hinv.2 hq]

end

end DefectTQFT.StringDiagram
