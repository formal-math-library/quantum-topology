/-
High levels in a slit ring.
-/
import Canon.Lemmas.DefectTQFT.FRS.Net.Slit.Crossing

/-!
# High levels in a slit ring

A closed set which is a transversal curve at each of its points on the boundary of a slit ring is a
transversal curve on every high level of the squared norm of the coordinates, and what is beyond
such a level retracts along the curves onto the level.

## Main results

* `DefectTQFT.Net.exists_slit_level`: the statement.
-/

open Set Metric Real Filter
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.Net

variable {c : Plane} {α r R : ℝ}

/-- The closed ring is the slit ring with its boundary. -/
theorem slitSet_union_slitBoundary :
    slitSet c α r R ∪ slitBoundary c α r R = {z | dist z c ∈ Icc r R} := by
  ext z
  refine ⟨fun h => h.elim (fun h => Ioo_subset_Icc_self h.1) fun h => h.1, fun hz => ?_⟩
  by_cases hb : z ∈ slitBoundary c α r R
  · exact Or.inr hb
  · have h' : dist z c ≠ r ∧ dist z c ≠ R ∧ dist z c + slitFrame c α z 0 ≠ 0 := by
      simpa [slitBoundary, hz.1, hz.2] using hb
    refine Or.inl ⟨⟨hz.1.lt_of_ne' h'.1, hz.2.lt_of_ne h'.2.1⟩, lt_of_le_of_ne ?_ h'.2.2.symm⟩
    have := sq_slitFrame (c := c) (α := α) z
    nlinarith [dist_nonneg (x := z) (y := c), sq_nonneg (slitFrame c α z 1)]

/-- The ring misses its boundary. -/
theorem disjoint_slitSet_slitBoundary : Disjoint (slitSet c α r R) (slitBoundary c α r R) :=
  disjoint_left.2 fun _ hz hb =>
    hb.2.elim (fun e => hz.1.1.ne' e) fun h => h.elim (fun e => hz.1.2.ne e) fun e => hz.2.ne' e

/-- The boundary is compact. -/
theorem isCompact_slitBoundary : IsCompact (slitBoundary c α r R) := by
  refine (isCompact_closedBall c R).of_isClosed_subset ?_ fun z hz => mem_closedBall.2 hz.1.2
  have hd : Continuous fun z : Plane => dist z c := by fun_prop
  exact (isClosed_Icc.preimage hd).inter ((isClosed_eq hd continuous_const).union
    ((isClosed_eq hd continuous_const).union
      (isClosed_eq (hd.add (contDiff_slitFrame 0).continuous) continuous_const)))

/-- **High levels.** -/
theorem exists_slit_level (hr : 0 < r) (hrR : r < R) {G : Set Plane} (hG : IsClosed G)
    (h : ∀ p ∈ G ∩ slitBoundary c α r R, IsSlitCrossing G c α r R p) :
    ∃ H₀ > 0, ∀ H ≥ H₀,
      (∀ q ∈ G ∩ slitSet c α r R, slitNorm c α r R q = H → ∃ (γ : ℝ → Plane) (t : ℝ),
        γ t = q ∧ ContDiffAt ℝ ∞ γ t ∧ deriv (fun s => slitNorm c α r R (γ s)) t ≠ 0 ∧
        ∀ᶠ w in 𝓝[>] (0 : ℝ), ContDiffOn ℝ ∞ γ (Icc (t - w) (t + w)) ∧
          InjOn γ (Icc (t - w) (t + w)) ∧
          ∀ᶠ z in 𝓝 q, z ∈ G ↔ ∃ s ∈ Icc (t - w) (t + w), γ s = z) ∧
      (IsPreconnected (G ∩ slitSet c α r R) →
        IsPreconnected (G ∩ {z ∈ slitSet c α r R | slitNorm c α r R z ≤ H})) ∧
      ((G ∩ slitBoundary c α r R).Nonempty →
        ∃ q ∈ G ∩ slitSet c α r R, slitNorm c α r R q = H) := by
  classical
  set S := slitSet c α r R
  set Φ := slitNorm c α r R
  set B := G ∩ slitBoundary c α r R
  choose! γ₀ η₀ hη₀ hγ₀ hγs hγinj hγloc hγside hγin using
    fun p hp => (h p hp).exists_stub hr hrR
  have hσsq : ∀ σ ∈ ({1, -1} : Set ℝ), σ = 1 ∨ σ = -1 := fun σ hσ => hσ
  have hsides : ∀ s : ℝ, s ≠ 0 → ∃ σ ∈ ({1, -1} : Set ℝ), s = σ * |s| := fun s hs => by
    rcases lt_or_gt_of_ne hs with h1 | h1
    · exact ⟨-1, Or.inr rfl, by rw [abs_of_neg h1]; ring⟩
    · exact ⟨1, Or.inl rfl, by rw [abs_of_pos h1, one_mul]⟩
  -- the points on the boundary are finitely many
  have hBfin : B.Finite := by
    refine (isCompact_slitBoundary.inter_left hG).finite (isDiscrete_iff_nhdsNE.2 fun p hp => ?_)
    rw [nhdsWithin, inf_assoc, inf_principal, ← empty_mem_iff_bot, mem_inf_principal]
    filter_upwards [hγloc p hp (η₀ p / 2) ⟨half_pos (hη₀ p hp), half_lt_self (hη₀ p hp)⟩] with z hz
    rintro ⟨hne, hzG, hzb⟩
    obtain ⟨s, hs, rfl⟩ := hz.1 hzG
    have hs0 : s ≠ 0 := fun e => hne (by rw [e, hγ₀ p hp]; rfl)
    obtain ⟨σ, hσ, hse⟩ := hsides s hs0
    have ht : |s| ∈ Ioc 0 (η₀ p) := ⟨abs_pos.2 hs0, by linarith [hη₀ p hp]⟩
    rw [hse] at hzb
    rcases hγside p hp σ hσ with ho | hi
    · exact ho _ ht (Or.inr hzb)
    · exact disjoint_left.1 disjoint_slitSet_slitBoundary (hi _ ht).1 hzb
  obtain ⟨U, hU, hUd⟩ := hBfin.t2_separation
  -- a short piece of each curve and a neighbourhood
  have hpiece : ∀ p ∈ B, ∃ η ∈ Ioo 0 (η₀ p), ∃ V, IsOpen V ∧ p ∈ V ∧ V ⊆ U p ∧
      (∀ s ∈ Icc (-η) η, γ₀ p s ∈ G ∩ U p) ∧ ∀ z ∈ V ∩ G, ∃ s, |s| < η ∧ γ₀ p s = z :=
      fun p hp => by
    obtain ⟨V₀, hV₀, hV₀o, hpV₀⟩ := _root_.eventually_nhds_iff.1
      ((hγloc p hp (η₀ p / 2) ⟨half_pos (hη₀ p hp), half_lt_self (hη₀ p hp)⟩).and
        ((hU p).2.eventually_mem (hU p).1))
    have hc : ContinuousAt (γ₀ p) 0 :=
      (hγs p hp 0 ⟨by linarith [hη₀ p hp], (hη₀ p hp).le⟩).continuousAt
    obtain ⟨e, he, hesub⟩ := Metric.eventually_nhds_iff.1
      (hc.eventually_mem (hV₀o.mem_nhds (by rw [hγ₀ p hp]; exact hpV₀)))
    set η := min e (η₀ p / 2) / 2
    have := hη₀ p hp
    have hη : 0 < η := by positivity
    have hηlt : η < e ∧ η < η₀ p / 2 := by
      have h1 := min_le_left e (η₀ p / 2)
      have h2 := min_le_right e (η₀ p / 2)
      constructor <;> simp only [η] <;> linarith
    obtain ⟨V, hV, hVo, hpV⟩ := _root_.eventually_nhds_iff.1
      ((hγloc p hp η ⟨hη, by linarith [hηlt.2]⟩).and (hV₀o.eventually_mem hpV₀))
    refine ⟨η, ⟨hη, by linarith [hηlt.2]⟩, V, hVo, hpV, fun z hz => (hV₀ z (hV z hz).2).2,
      fun s hs => ?_, fun z hz => (hV z hz.1).1.1 hz.2⟩
    have hmem : γ₀ p s ∈ V₀ := hesub (by
      rw [Real.dist_eq, sub_zero, abs_lt]
      constructor <;> linarith [hs.1, hs.2, hηlt.1])
    exact ⟨(hV₀ _ hmem).1.2 ⟨s, by rw [abs_lt]; constructor <;> linarith [hs.1, hs.2, hηlt.2], rfl⟩,
      (hV₀ _ hmem).2⟩
  choose! η hη V hVo hpV hVU hγG hVG using hpiece
  -- the part away from the boundary, and the ends of the pieces, are below a level
  set K := (G ∩ {z | dist z c ∈ Icc r R}) \ ⋃ p ∈ B, V p
  have hKc : IsCompact K :=
    (((isCompact_closedBall c R).of_isClosed_subset
      (isClosed_Icc.preimage (by fun_prop : Continuous fun z : Plane => dist z c))
      fun z hz => mem_closedBall.2 hz.2).inter_left hG).diff (isOpen_biUnion hVo)
  have hKS : K ⊆ S := fun z hz => by
    rcases (slitSet_union_slitBoundary (c := c) (α := α) (r := r) (R := R)).symm.subset hz.1.2 with
      hs | hs
    · exact hs
    · exact absurd (mem_iUnion₂.2 ⟨z, ⟨hz.1.1, hs⟩, hpV z ⟨hz.1.1, hs⟩⟩) hz.2
  have hΦc : ContinuousOn Φ S := continuousOn_slitNorm hr
  obtain ⟨H₁, hH₁⟩ := hKc.bddAbove_image (hΦc.mono hKS)
  obtain ⟨H₂, hH₂⟩ := ((hBfin.prod (toFinite ({1, -1} : Set ℝ))).image
    fun x : Plane × ℝ => Φ (γ₀ x.1 (x.2 * η x.1))).bddAbove
  refine ⟨max (max H₁ H₂) 0 + 1, by linarith [le_max_right (max H₁ H₂) (0 : ℝ)], fun H hH => ?_⟩
  have hH' : H₁ < H ∧ H₂ < H := by
    have := le_max_left (max H₁ H₂) (0 : ℝ)
    have := le_max_left H₁ H₂
    have := le_max_right H₁ H₂
    constructor <;> linarith
  set Inside : Plane → ℝ → Prop := fun p σ => p ∈ B ∧ σ ∈ ({1, -1} : Set ℝ) ∧
    ∀ t ∈ Ioc 0 (η p), γ₀ p (σ * t) ∈ S
  have hσt : ∀ {p σ}, p ∈ B → σ ∈ ({1, -1} : Set ℝ) → ∀ {t}, t ∈ Icc 0 (η p) →
      σ * t ∈ Icc (-η p) (η p) := fun {p σ} hp hσ {t} ht => by
    rcases hσsq σ hσ with rfl | rfl <;> constructor <;> linarith [ht.1, ht.2]
  have hI0 : ∀ {p}, p ∈ B → Icc (-η p) (η p) ⊆ Icc (-η₀ p) (η₀ p) := fun {p} hp =>
    Icc_subset_Icc (by linarith [(hη p hp).2]) (hη p hp).2.le
  have hanti : ∀ {p σ}, Inside p σ → StrictAntiOn (fun t => Φ (γ₀ p (σ * t))) (Ioc 0 (η p)) := by
    rintro p σ ⟨hp, hσ, hin⟩
    have hd : ∀ t ∈ Ioc 0 (η p), deriv (fun t => Φ (γ₀ p (σ * t))) t < 0 := fun t ht => by
      have ht' : t ∈ Ioc 0 (η₀ p) := ⟨ht.1, ht.2.trans (hη p hp).2.le⟩
      rcases hγside p hp σ hσ with ho | hi
      · exact absurd (Or.inl (hin t ht)) (ho t ht')
      · exact (hi t ht').2
    refine strictAntiOn_of_deriv_neg (convex_Ioc _ _) (fun t ht => ?_) fun t ht =>
      hd t (interior_subset ht)
    exact (differentiableAt_of_deriv_ne_zero (hd t ht).ne).continuousAt.continuousWithinAt
  -- a point beyond the level is on a piece
  have hbeyond : ∀ q ∈ G ∩ S, H₁ < Φ q → ∃ p σ t, Inside p σ ∧ t ∈ Ioo 0 (η p) ∧
      γ₀ p (σ * t) = q ∧ V p ∈ 𝓝 q := by
    rintro q ⟨hqG, hqS⟩ hq
    have hqK : q ∉ K := fun hK => (hH₁ (mem_image_of_mem _ hK)).not_gt hq
    obtain ⟨p, hp, hqV⟩ : ∃ p ∈ B, q ∈ V p := by
      by_contra hcon
      push Not at hcon
      exact hqK ⟨⟨hqG, Ioo_subset_Icc_self hqS.1⟩, fun h' => by
        obtain ⟨p, hp, hqp⟩ := mem_iUnion₂.1 h'
        exact hcon p hp hqp⟩
    obtain ⟨s, hs, hse⟩ := hVG p hp q ⟨hqV, hqG⟩
    have hs0 : s ≠ 0 := fun e => by
      rw [e, hγ₀ p hp] at hse
      exact disjoint_left.1 disjoint_slitSet_slitBoundary hqS (hse ▸ hp.2)
    obtain ⟨σ, hσ, hse'⟩ := hsides s hs0
    refine ⟨p, σ, |s|, ⟨hp, hσ, fun t ht => ?_⟩, ⟨abs_pos.2 hs0, hs⟩, by rw [← hse', hse],
      (hVo p hp).mem_nhds hqV⟩
    rcases hγside p hp σ hσ with ho | hi
    · refine absurd (Or.inl ?_) (ho |s| ⟨abs_pos.2 hs0, hs.le.trans (hη p hp).2.le⟩)
      rw [← hse', hse]
      exact hqS
    · exact (hi t ⟨ht.1, ht.2.trans (hη p hp).2.le⟩).1
  -- the representation is unique
  have huniq : ∀ {p σ t p' σ' t'}, Inside p σ → Inside p' σ' → t ∈ Ioc 0 (η p) →
      t' ∈ Ioc 0 (η p') → γ₀ p (σ * t) = γ₀ p' (σ' * t') → p = p' ∧ σ = σ' ∧ t = t' := by
    rintro p σ t p' σ' t' ⟨hp, hσ, -⟩ ⟨hp', hσ', -⟩ ht ht' he
    have hpp : p = p' := by
      by_contra hne
      exact disjoint_left.1 (hUd hp hp' hne)
        (hγG p hp _ (hσt hp hσ (Ioc_subset_Icc_self ht))).2
        (he ▸ (hγG p' hp' _ (hσt hp' hσ' (Ioc_subset_Icc_self ht'))).2)
    subst hpp
    have hst := hγinj p hp (hI0 hp (hσt hp hσ (Ioc_subset_Icc_self ht)))
      (hI0 hp (hσt hp hσ' (Ioc_subset_Icc_self ht'))) he
    rcases hσsq σ hσ with rfl | rfl <;> rcases hσsq σ' hσ' with rfl | rfl
    · exact ⟨rfl, rfl, by linarith⟩
    · linarith [ht.1, ht'.1]
    · linarith [ht.1, ht'.1]
    · exact ⟨rfl, rfl, by linarith⟩
  -- each piece inside reaches the level once
  have hreach : ∀ {p σ}, Inside p σ → ∃ τ ∈ Ioo 0 (η p), Φ (γ₀ p (σ * τ)) = H := by
    rintro p σ ⟨hp, hσ, hin⟩
    have hend : Φ (γ₀ p (σ * η p)) < H :=
      (hH₂ (mem_image_of_mem (fun x : Plane × ℝ => Φ (γ₀ x.1 (x.2 * η x.1)))
        (show (p, σ) ∈ B ×ˢ ({1, -1} : Set ℝ) from ⟨hp, hσ⟩))).trans_lt hH'.2
    have hc : ∀ t ∈ Icc 0 (η p), ContinuousAt (fun t => γ₀ p (σ * t)) t := fun t ht =>
      (hγs p hp _ (hI0 hp (hσt hp hσ ht))).continuousAt.comp (f := fun t => σ * t) (by fun_prop)
    have hcl : IsClosed {z ∈ S | Φ z ≤ H} := (slit_isCompact_level hr hrR H).isClosed
    have hp0 : γ₀ p (σ * 0) ∉ {z ∈ S | Φ z ≤ H} := fun hz => by
      rw [mul_zero, hγ₀ p hp] at hz
      exact disjoint_left.1 disjoint_slitSet_slitBoundary hz.1 hp.2
    obtain ⟨t₀, ht₀, hlt⟩ : ∃ t₀ ∈ Ioo 0 (η p), H < Φ (γ₀ p (σ * t₀)) := by
      have hev := nhdsWithin_le_nhds (s := Ioi (0 : ℝ))
        ((hc 0 ⟨le_rfl, (hη p hp).1.le⟩).eventually_mem (hcl.isOpen_compl.mem_nhds hp0))
      obtain ⟨t₀, h1, h2⟩ := ((eventually_of_mem hev fun t ht => ht).and
        (Ioo_mem_nhdsGT (hη p hp).1)).exists
      exact ⟨t₀, h2, not_le.1 fun hle => h1 ⟨hin t₀ ⟨h2.1, h2.2.le⟩, hle⟩⟩
    have hcont : ContinuousOn (fun t => Φ (γ₀ p (σ * t))) (Icc t₀ (η p)) :=
      hΦc.comp (fun t ht => (hc t ⟨ht₀.1.le.trans ht.1, ht.2⟩).continuousWithinAt)
        fun t ht => hin t ⟨ht₀.1.trans_le ht.1, ht.2⟩
    obtain ⟨τ, hτ, hτH⟩ := intermediate_value_Ioo' ht₀.2.le hcont ⟨hend, hlt⟩
    exact ⟨τ, ⟨ht₀.1.trans hτ.1, hτ.2⟩, hτH⟩
  -- near such a point the set is the curve
  have hlocal : ∀ {p σ t}, Inside p σ → t ∈ Ioo 0 (η p) → V p ∈ 𝓝 (γ₀ p (σ * t)) → ∀ w > 0,
      ∀ᶠ z in 𝓝 (γ₀ p (σ * t)), z ∈ G → ∃ s, |s - σ * t| < w ∧ s ∈ Icc (-η p) (η p) ∧
        γ₀ p s = z := by
    rintro p σ t ⟨hp, hσ, -⟩ ht hV' w hw
    set far := γ₀ p '' (Icc (-η p) (η p) \ Ioo (σ * t - w) (σ * t + w))
    have hfar : IsClosed far := ((isCompact_Icc.diff isOpen_Ioo).image_of_continuousOn
      fun s hs => (hγs p hp s (hI0 hp hs.1)).continuousAt.continuousWithinAt).isClosed
    have hnot : γ₀ p (σ * t) ∉ far := by
      rintro ⟨s, hs, he⟩
      rw [hγinj p hp (hI0 hp hs.1) (hI0 hp (hσt hp hσ (Ioo_subset_Icc_self ht))) he] at hs
      exact hs.2 ⟨by linarith, by linarith⟩
    filter_upwards [hV', hfar.isOpen_compl.mem_nhds hnot] with z hzV hz hzG
    obtain ⟨s, hs, rfl⟩ := hVG p hp z ⟨hzV, hzG⟩
    have hsI : s ∈ Icc (-η p) (η p) := abs_le.1 hs.le
    refine ⟨s, abs_lt.2 ?_, hsI, rfl⟩
    by_contra hcon
    exact hz ⟨s, ⟨hsI, fun h' => hcon ⟨by linarith [h'.1], by linarith [h'.2]⟩⟩, rfl⟩
  refine ⟨?_, fun hconn => ?_, ?_⟩
  · rintro q hq hqH
    obtain ⟨p, σ, t, hI, ht, rfl, hVq⟩ := hbeyond q hq (hH'.1.trans_eq hqH.symm)
    obtain ⟨hp, hσ, hin⟩ := hI
    set w₀ := min t (η p - t) / 2
    have hw₀ : 0 < w₀ := by have := ht.1; have := sub_pos.2 ht.2; positivity
    refine ⟨γ₀ p, σ * t, rfl,
      hγs p hp _ (hI0 hp (hσt hp hσ (Ioo_subset_Icc_self ht))), fun h0 => ?_, ?_⟩
    · rcases hγside p hp σ hσ with ho | hi
      · exact ho t ⟨ht.1, ht.2.le.trans (hη p hp).2.le⟩ (Or.inl hq.2)
      · have := (hi t ⟨ht.1, ht.2.le.trans (hη p hp).2.le⟩).2
        rw [deriv_comp_mul_left σ (fun u => Φ (γ₀ p u)) t, h0, smul_zero] at this
        exact lt_irrefl _ this
    filter_upwards [Ioo_mem_nhdsGT hw₀] with w hw
    have hwin : ∀ s ∈ Icc (σ * t - w) (σ * t + w), s ∈ Icc (-η p) (η p) := fun s hs => by
      have h1 := min_le_left t (η p - t)
      have h2 := min_le_right t (η p - t)
      have h3 := ht.1
      have h4 : w < min t (η p - t) / 2 := hw.2
      rcases hσsq σ hσ with rfl | rfl <;> constructor <;> linarith [hs.1, hs.2]
    refine ⟨fun s hs => (hγs p hp s (hI0 hp (hwin s hs))).contDiffWithinAt,
      (hγinj p hp).mono fun s hs => hI0 hp (hwin s hs), ?_⟩
    filter_upwards [hlocal ⟨hp, hσ, hin⟩ ht hVq w hw.1] with z hz
    refine ⟨fun hzG => ?_, fun ⟨s, hs, hse⟩ => hse ▸ (hγG p hp s (hwin s hs)).1⟩
    obtain ⟨s, hs, -, hse⟩ := hz hzG
    exact ⟨s, ⟨by linarith [(abs_lt.1 hs).1], by linarith [(abs_lt.1 hs).2]⟩, hse⟩
  · -- retract onto the sublevel
    set T := G ∩ {z ∈ S | Φ z ≤ H}
    have hrep : ∀ z ∈ G ∩ S, ∃ q ∈ T, (Φ z ≤ H → q = z) ∧ ∀ p σ t τ, Inside p σ →
        t ∈ Ioc 0 (η p) → τ ∈ Ioo 0 (η p) → Φ (γ₀ p (σ * τ)) = H → γ₀ p (σ * t) = z → H ≤ Φ z →
        q = γ₀ p (σ * τ) := by
      intro z hz
      by_cases hle : Φ z ≤ H
      · refine ⟨z, ⟨hz.1, hz.2, hle⟩, fun _ => rfl, fun p σ t τ hI ht hτ hτH he hge => ?_⟩
        rw [← he, (hanti hI).injOn ht (Ioo_subset_Ioc_self hτ)
          (by simp only [he, hτH]; exact le_antisymm hle hge)]
      · obtain ⟨p, σ, t, hI, ht, he, -⟩ := hbeyond z hz (hH'.1.trans (not_le.1 hle))
        obtain ⟨τ, hτ, hτH⟩ := hreach hI
        refine ⟨γ₀ p (σ * τ), ⟨(hγG p hI.1 _ (hσt hI.1 hI.2.1 (Ioo_subset_Icc_self hτ))).1,
          hI.2.2 τ (Ioo_subset_Ioc_self hτ), hτH.le⟩, fun h => absurd h hle,
          fun p' σ' t' τ' hI' ht' hτ' hτH' he' _ => ?_⟩
        obtain ⟨rfl, rfl, -⟩ := huniq hI hI' (Ioo_subset_Ioc_self ht) ht' (he.trans he'.symm)
        rw [(hanti hI).injOn (Ioo_subset_Ioc_self hτ) (Ioo_subset_Ioc_self hτ')
          (hτH.trans hτH'.symm)]
    choose! ret hretT hretid hretarc using hrep
    have himg : ret '' (G ∩ S) = T := by
      refine Subset.antisymm (image_subset_iff.2 fun z hz => hretT z hz) fun z hz =>
        ⟨z, ⟨hz.1, hz.2.1⟩, hretid z ⟨hz.1, hz.2.1⟩ hz.2.2⟩
    rw [← himg]
    refine hconn.image ret fun x hx => ?_
    have hΦx : ContinuousWithinAt Φ (G ∩ S) x := (hΦc x hx.2).mono inter_subset_right
    rcases lt_or_ge (Φ x) H with hlt | hge
    · refine continuousWithinAt_id.congr_of_eventuallyEq ?_ (hretid x hx hlt.le)
      filter_upwards [hΦx.eventually (eventually_lt_nhds hlt), self_mem_nhdsWithin] with z hz hzm
      exact hretid z hzm hz.le
    · obtain ⟨p, σ, t, hI, ht, he, hVx⟩ := hbeyond x hx (hH'.1.trans_le hge)
      obtain ⟨τ, hτ, hτH⟩ := hreach hI
      subst he
      have hnear : ∀ᶠ z in 𝓝[G ∩ S] γ₀ p (σ * t),
          (Φ z ≤ H → ret z = z) ∧ (H ≤ Φ z → ret z = γ₀ p (σ * τ)) := by
        filter_upwards [nhdsWithin_le_nhds (hlocal hI ht hVx t ht.1),
          self_mem_nhdsWithin] with z hz hzm
        refine ⟨hretid z hzm, fun hzH => ?_⟩
        obtain ⟨s, hs, hsI, rfl⟩ := hz hzm.1
        have hse : σ * (σ * s) = s := by
          rcases hσsq σ hI.2.1 with rfl | rfl <;> ring
        refine hretarc _ hzm p σ (σ * s) τ hI ?_ hτ hτH (by rw [hse]) hzH
        obtain ⟨hs1, hs2⟩ := abs_lt.1 hs
        rcases hσsq σ hI.2.1 with rfl | rfl <;> constructor <;>
          linarith [hsI.1, hsI.2, ht.1]
      rcases hge.lt_or_eq with hgt | heq
      · refine (continuousWithinAt_const (b := γ₀ p (σ * τ))).congr_of_eventuallyEq ?_
          (hretarc _ hx p σ t τ hI (Ioo_subset_Ioc_self ht) hτ hτH rfl hge)
        filter_upwards [hnear, hΦx.eventually (eventually_gt_nhds hgt)] with z hz hzH
        exact hz.2 hzH.le
      · have hτt : γ₀ p (σ * τ) = γ₀ p (σ * t) := by
          rw [(hanti hI).injOn (Ioo_subset_Ioc_self hτ) (Ioo_subset_Ioc_self ht)
            (hτH.trans heq)]
        have hx' : ret (γ₀ p (σ * t)) = γ₀ p (σ * t) := hretid _ hx heq.ge
        rw [Metric.continuousWithinAt_iff']
        intro ε hε
        filter_upwards [hnear, nhdsWithin_le_nhds (Metric.ball_mem_nhds _ hε)] with z hz hzb
        rw [hx']
        rcases le_total (Φ z) H with h1 | h1
        · rw [hz.1 h1]; exact hzb
        · rw [hz.2 h1, hτt, dist_self]; exact hε
  · rintro ⟨p, hp⟩
    obtain ⟨σ, hσ, hin⟩ := hγin p hp
    have hI : Inside p σ := ⟨hp, hσ, fun t ht => hin t ⟨ht.1, ht.2.trans (hη p hp).2.le⟩⟩
    obtain ⟨τ, hτ, hτH⟩ := hreach hI
    exact ⟨_, ⟨(hγG p hp _ (hσt hp hσ (Ioo_subset_Icc_self hτ))).1,
      hI.2.2 τ (Ioo_subset_Ioc_self hτ)⟩, hτH⟩

end DefectTQFT.Net

end
