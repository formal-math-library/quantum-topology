/-
The way along which a tail over a disc is tucked away.
-/
import Canon.FoamCategories.Ball.Proofs.Insertions.Tuckable
import Canon.FoamCategories.Ball.Proofs.Sliding.GenericMotion

/-!
# Tucking routes

From a place of a tail that can be tucked a smooth route leads to its end in the open disc, off
the obstacle.  It agrees with the tail next to both of its ends.

## Main results

* `Canon.Link.IsTuckable.exists_route`.
-/

noncomputable section

open Set Filter Topology Metric
open scoped ContDiff

namespace Canon

/-- An open round disc is convex. -/
theorem convex_openRoundDisc (c : ℝ × ℝ) (r : ℝ) : Convex ℝ (openRoundDisc c r) := by
  intro x hx y hy α β hα hβ hαβ
  simp only [openRoundDisc, mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul] at hx hy ⊢
  obtain rfl : β = 1 - α := by linarith
  have h0 : 0 ≤ α * (1 - α) * ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2) := by positivity
  rcases hα.eq_or_lt with rfl | hα'
  · simpa using hy
  · nlinarith [mul_lt_mul_of_pos_left hx hα', mul_le_mul_of_nonneg_left hy.le hβ]

/-- Points of the open disc joined in the closed one off a closed set are joined in the open one
off it. -/
theorem joinedIn_openRoundDisc_diff {c : ℝ × ℝ} {r : ℝ} (hr : 0 < r) {K : Set (ℝ × ℝ)}
    (hK : IsClosed K) {a b : ℝ × ℝ} (h : JoinedIn (roundDisc c r \ K) a b)
    (ha : a ∈ openRoundDisc c r) (hb : b ∈ openRoundDisc c r) :
    JoinedIn (openRoundDisc c r \ K) a b := by
  set γ := h.somePath with hγ
  obtain ⟨ε, hε, hεK⟩ := (isCompact_range γ.continuous).exists_cthickening_subset_open
    hK.isOpen_compl (range_subset_iff.2 fun u => (h.somePath_mem u).2)
  set ν := min (1 / 2) (ε / (2 * r)) with hν
  have hν0 : 0 < ν := lt_min (by norm_num) (by positivity)
  have hν1 : ν ≤ 1 / 2 := min_le_left _ _
  have hνr : ν * r < ε := by
    have h₁ : ν * (2 * r) ≤ ε := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    nlinarith
  set φ : ℝ × ℝ → ℝ × ℝ := fun y => c + (1 - ν) • (y - c) with hφ
  have hclose : ∀ y ∈ roundDisc c r, dist (φ y) y < ε := fun y hy => by
    have h₁ : ‖y - c‖ ≤ r := by
      have hy' : (y.1 - c.1) ^ 2 + (y.2 - c.2) ^ 2 ≤ r ^ 2 := hy
      rw [Prod.norm_def]
      simp only [Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
      exact max_le (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (y.2 - c.2)]) hr.le)
        (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (y.1 - c.1)]) hr.le)
    have e : φ y - y = -(ν • (y - c)) := by simp only [hφ]; module
    rw [dist_eq_norm, e, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hν0]
    exact (mul_le_mul_of_nonneg_left h₁ hν0.le).trans_lt hνr
  have hin : ∀ y ∈ roundDisc c r, φ y ∈ openRoundDisc c r := fun y hy => by
    have hy' : (y.1 - c.1) ^ 2 + (y.2 - c.2) ^ 2 ≤ r ^ 2 := hy
    simp only [hφ, openRoundDisc, mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul, Prod.fst_sub, Prod.snd_sub, add_sub_cancel_left]
    nlinarith [mul_le_mul_of_nonneg_left hy' (sq_nonneg (1 - ν)), sq_pos_of_pos hr,
      mul_pos hν0 (sq_pos_of_pos hr)]
  have hball : ∀ y ∈ range γ, ball y ε ⊆ Kᶜ := fun y hy x hx =>
    hεK (mem_cthickening_of_dist_le x y ε _ hy (le_of_lt hx))
  have hnear : ∀ y ∈ range γ, y ∈ openRoundDisc c r →
      JoinedIn (openRoundDisc c r \ K) y (φ y) := by
    rintro y ⟨u, rfl⟩ hy
    have hd := (h.somePath_mem u).1
    have hconv : Convex ℝ (openRoundDisc c r ∩ ball (γ u) ε) :=
      (convex_openRoundDisc c r).inter (convex_ball _ _)
    exact ((hconv.isPathConnected ⟨γ u, hy, mem_ball_self hε⟩).joinedIn _
      ⟨hy, mem_ball_self hε⟩ _ ⟨hin _ hd, hclose _ hd⟩).mono fun x hx =>
        ⟨hx.1, hball _ (mem_range_self u) hx.2⟩
  have hmid : JoinedIn (openRoundDisc c r \ K) (φ a) (φ b) :=
    ⟨γ.map (by fun_prop : Continuous φ), fun u =>
      ⟨hin _ (h.somePath_mem u).1, hball _ (mem_range_self u) (hclose _ (h.somePath_mem u).1)⟩⟩
  exact ((hnear a ⟨0, γ.source⟩ ha).trans hmid).trans (hnear b ⟨1, γ.target⟩ hb).symm

namespace Link

variable {L : Link} {c : ℝ × ℝ} {r : ℝ} {m : ℕ} {comp : Fin m → Fin L.numComponents}
  {lo hi : Fin m → ℝ} {j₀ : Fin m} {t : ℝ} {e : Bool} {p : ℝ}

/-- A direction squares to one. -/
theorem tailSign_mul_self (e : Bool) : tailSign e * tailSign e = 1 := by
  cases e <;> simp [tailSign]

/-- The obstacle is closed. -/
theorem isClosed_tuckObstacle (L : Link) (comp : Fin m → Fin L.numComponents) (lo hi : Fin m → ℝ)
    (j₀ : Fin m) (t : ℝ) (e : Bool) : IsClosed (L.tuckObstacle comp lo hi j₀ t e) := by
  refine ((isCompact_iUnion fun j => isCompact_iUnion fun _ => isCompact_Icc.image
    (L.contDiff_shadow_infty _).continuous).union
      (IsCompact.image ?_ (L.contDiff_shadow_infty _).continuous)).isClosed
  have he : Icc (lo j₀) (hi j₀) \ tailParams (lo j₀) (hi j₀) t e =
      Icc (lo j₀) (hi j₀) ∩ {s | tailSign e * s ≤ tailSign e * t} := by
    ext s
    simp +contextual [tailParams, not_lt]
  rw [he]
  exact isCompact_Icc.inter_right (isClosed_le (by fun_prop) continuous_const)

/-- A point of an arc that is not on the tail is in the obstacle. -/
theorem shadow_mem_tuckObstacle {j : Fin m} {u : ℝ} (hu : u ∈ Icc (lo j) (hi j))
    (hnot : ¬ (j = j₀ ∧ u ∈ tailParams (lo j₀) (hi j₀) t e)) :
    L.shadow (comp j) u ∈ L.tuckObstacle comp lo hi j₀ t e := by
  by_cases hj : j = j₀
  · subst hj
    exact .inr (mem_image_of_mem _ ⟨hu, fun h => hnot ⟨rfl, h⟩⟩)
  · exact .inl (mem_iUnion₂.2 ⟨j, hj, mem_image_of_mem _ hu⟩)

/-- **A route for the tail.**  From a place of it, up to which it meets no obstacle, to its end,
`len` further, leads a smooth route in the open disc off the obstacle that is the tail itself next
to both ends. -/
theorem IsTuckable.exists_route (h : L.IsTuckable c r comp lo hi j₀ t e p) :
    ∃ (p' len δ : ℝ) (q : ℝ → ℝ × ℝ), 0 < δ ∧ 4 * δ < len ∧
      (∀ s ∈ Icc (lo j₀) (hi j₀), tailSign e * (s - p') ≤ len) ∧
      (∀ x ∈ Icc 0 len, p' + tailSign e * x ∈ tailParams (lo j₀) (hi j₀) t e) ∧
      (∀ s ∈ tailParams (lo j₀) (hi j₀) t e, tailSign e * (s - p') ≤ 0 →
        L.shadow (comp j₀) s ∉ L.tuckObstacle comp lo hi j₀ t e) ∧
      (∀ x ∈ Ioo 0 len, L.shadow (comp j₀) (p' + tailSign e * x) ∈ openRoundDisc c r) ∧
      L.sqDist c (comp j₀) (p' + tailSign e * len) = r ^ 2 ∧
      ContDiff ℝ ∞ q ∧
      (∀ x, x ≤ δ ∨ len - δ ≤ x → q x = L.shadow (comp j₀) (p' + tailSign e * x)) ∧
      (∀ x ∈ Icc 0 len, q x ∉ L.tuckObstacle comp lo hi j₀ t e) ∧
      ∀ x ∈ Icc δ (len - δ), q x ∈ openRoundDisc c r := by
  set σ := tailSign e with hσ
  set K := L.tuckObstacle comp lo hi j₀ t e with hK
  set E := if e then hi j₀ else lo j₀ with hEdef
  set T := tailParams (lo j₀) (hi j₀) t e with hT
  have hσσ : σ * σ = 1 := tailSign_mul_self e
  have hne : ∀ i s, L.sqDist c i s = r ^ 2 → L.radialSpeed c i s ≠ 0 := fun i s hs =>
    (h.rim i s hs).1
  have hEI : E ∈ ({lo j₀, hi j₀} : Set ℝ) := by cases e <;> simp [hEdef]
  have hmax : ∀ s ∈ Icc (lo j₀) (hi j₀), σ * s ≤ σ * E := fun s hs => by
    cases e <;> simp [hσ, hEdef, tailSign, hs.1, hs.2]
  have hEIcc : E ∈ Icc (lo j₀) (hi j₀) := by
    cases e <;> simp [hEdef, (h.isRimArcs.lt j₀).le]
  -- a place strictly before the end
  obtain ⟨p', hp'T, hp'E, hfree, hjoin⟩ : ∃ p' ∈ T, σ * p' < σ * E ∧
      (∀ s ∈ T, σ * s ≤ σ * p' → L.shadow (comp j₀) s ∉ K) ∧
      JoinedIn (roundDisc c r \ K) (L.shadow (comp j₀) p') (L.shadow (comp j₀) E) := by
    rcases (hmax p h.place_mem.1).eq_or_lt with hpE | hpE
    swap
    · exact ⟨p, h.place_mem, hpE, h.free, h.joined⟩
    have hEp : E = p := by
      have := congrArg (σ * ·) hpE
      simpa [← mul_assoc, hσσ] using this.symm
    have htE : σ * t < σ * E := hpE ▸ h.place_mem.2
    have hsub : segment ℝ ((t + E) / 2) E ⊆ T := fun s hs => by
      rw [segment_eq_image'] at hs
      obtain ⟨θ, hθ, rfl⟩ := hs
      refine ⟨(convex_Icc _ _).add_smul_sub_mem ?_ hEIcc hθ, ?_⟩
      · exact ⟨by linarith [h.mem_arc.1, hEIcc.1], by linarith [h.mem_arc.2, hEIcc.2]⟩
      · simp only [smul_eq_mul]
        nlinarith [mul_nonneg hθ.1 (sub_nonneg.2 htE.le)]
    have hmid := hsub (left_mem_segment ℝ _ _)
    refine ⟨_, hmid, by linarith,
      fun s hs hle => h.free s hs (by rw [← hσ, hpE]; exact hmax s hs.1),
      (((convex_segment ((t + E) / 2) E).isPathConnected ⟨_, left_mem_segment ℝ _ _⟩).image
        (L.contDiff_shadow_infty (comp j₀)).continuous).joinedIn _
        (mem_image_of_mem _ (left_mem_segment ℝ _ _)) _
        (mem_image_of_mem _ (right_mem_segment ℝ _ _)) |>.mono ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨h.isRimArcs.mem_disc j₀ s (hsub hs).1,
      h.free s (hsub hs) (by rw [← hσ, hpE]; exact hmax s (hsub hs).1)⟩
  set len := σ * (E - p') with hlen
  have hlen0 : 0 < len := by rw [hlen, mul_sub]; linarith
  have hend : p' + σ * len = E := by rw [hlen, ← mul_assoc, hσσ]; ring
  set P : ℝ → ℝ × ℝ := fun x => L.shadow (comp j₀) (p' + σ * x) with hP
  have hPs : ContDiff ℝ ∞ P := (L.contDiff_shadow_infty _).comp (by fun_prop)
  have hmemT : ∀ x ∈ Icc 0 len, p' + σ * x ∈ T := fun x hx => by
    refine ⟨?_, ?_⟩
    · cases e <;> simp [hlen, hσ, hEdef, tailSign] at hx ⊢ <;>
        constructor <;> linarith [hp'T.1.1, hp'T.1.2, hx.1, hx.2]
    · have := hp'T.2
      rw [mul_add, ← mul_assoc, hσσ]
      linarith [hx.1]
  have hopen : ∀ x ∈ Ioo 0 len, P x ∈ openRoundDisc c r := fun x hx => by
    have hT' := hmemT x (Ioo_subset_Icc_self hx)
    refine (show L.sqDist c (comp j₀) (p' + σ * x) ≤ r ^ 2 from
      h.isRimArcs.mem_disc j₀ _ hT'.1).lt_of_ne fun he => ?_
    have hor := h.isRimArcs.eq_or_eq_of_mem_rim hne hT'.1 he
    have h₁ := hT'.2
    have h₂ : σ * (p' + σ * x) < σ * E := by
      rw [← hend, mul_add, mul_add, ← mul_assoc, ← mul_assoc, hσσ]; linarith [hx.2]
    rcases hor with e' | e' <;> rw [e'] at h₁ h₂ <;>
      cases e <;> simp [hσ, hEdef, tailSign] at h₁ h₂ <;>
      linarith [h.mem_arc.1, h.mem_arc.2]
  have hcl : IsClosed K := L.isClosed_tuckObstacle comp lo hi j₀ t e
  -- next to both ends the tail is off the obstacle
  obtain ⟨δ, hδ, hδlen, hδK⟩ : ∃ δ > 0, 4 * δ < len ∧
      ∀ x, |x| ≤ 2 * δ ∨ |x - len| ≤ 2 * δ → P x ∉ K := by
    have key : ∀ x₀, P x₀ ∉ K → ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x, |x - x₀| ≤ 2 * δ → P x ∉ K := by
      intro x₀ hx₀
      obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1
        (hPs.continuous.continuousAt.eventually (hcl.isOpen_compl.mem_nhds hx₀))
      filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds (half_pos hε))] with δ hδ x hx
      exact hb (by rw [Real.dist_eq]; linarith)
    have h₀ : P 0 ∉ K := by
      simpa [hP] using hfree p' hp'T le_rfl
    have h₁ : P len ∉ K := by
      simpa [hP, hend] using hjoin.target_mem.2
    have hpos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioi (0 : ℝ) := eventually_mem_nhdsWithin
    have hsmall : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < len / 4 := Eventually.filter_mono nhdsWithin_le_nhds
      (eventually_lt_nhds (by linarith))
    obtain ⟨δ, hδ, hlt, e₀, e₁⟩ := (hpos.and (hsmall.and ((key 0 h₀).and (key len h₁)))).exists
    exact ⟨δ, hδ, by linarith, fun x hx => hx.elim
      (fun hx => e₀ x (by rwa [sub_zero])) (e₁ x)⟩
  have hU : IsOpen (openRoundDisc c r \ K) := (isOpen_openRoundDisc c r).sdiff hcl
  have hpiece : ∀ a b, 0 ≤ a → a ≤ b → b ≤ len → (∀ x ∈ Icc a b, P x ∉ K) →
      JoinedIn (roundDisc c r \ K) (P a) (P b) := fun a b ha hab hb hx =>
    (((convex_Icc a b).isPathConnected (nonempty_Icc.2 hab)).image hPs.continuous).joinedIn _
      (mem_image_of_mem _ (left_mem_Icc.2 hab)) _ (mem_image_of_mem _ (right_mem_Icc.2 hab))
      |>.mono (image_subset_iff.2 fun x hxI => ⟨h.isRimArcs.mem_disc j₀ _
        (hmemT x ⟨ha.trans hxI.1, hxI.2.trans hb⟩).1, hx x hxI⟩)
  have hj : JoinedIn (roundDisc c r \ K) (P (2 * δ)) (P (len - 2 * δ)) := by
    have e₁ := hpiece 0 (2 * δ) le_rfl (by linarith) (by linarith)
      fun x hx => hδK x (.inl (abs_le.2 ⟨by linarith [hx.1], hx.2⟩))
    have e₂ := hpiece (len - 2 * δ) len (by linarith) (by linarith) le_rfl
      fun x hx => hδK x (.inr (abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩))
    have e₃ : JoinedIn (roundDisc c r \ K) (P 0) (P len) := by simpa [hP, hend] using hjoin
    exact (e₁.symm.trans e₃).trans e₂.symm
  obtain ⟨q, hq, hqP, hqU⟩ := exists_contDiff_detour hPs hU (a₀ := δ) (a₁ := 2 * δ)
    (b₁ := len - 2 * δ) (b₂ := len - δ) (by linarith) (by linarith) (by linarith)
    (fun x hx => ⟨hopen x ⟨by linarith [hx.1], by linarith [hx.2]⟩,
      hδK x (.inl (abs_le.2 ⟨by linarith [hx.1], hx.2⟩))⟩)
    (fun x hx => ⟨hopen x ⟨by linarith [hx.1], by linarith [hx.2]⟩,
      hδK x (.inr (abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩))⟩)
    (joinedIn_openRoundDisc_diff h.radius_pos hcl hj (hopen _ ⟨by linarith, by linarith⟩)
      (hopen _ ⟨by linarith, by linarith⟩))
  refine ⟨p', len, δ, q, hδ, hδlen, fun s hs => ?_, hmemT, fun s hs hle => hfree s hs ?_,
    hopen, by rw [hend]; exact h.isRimArcs.rim j₀ E hEI, hq, hqP, fun x hx => ?_,
    fun x hx => (hqU x hx).1⟩
  · rw [hlen, mul_sub, mul_sub]; linarith [hmax s hs]
  · rw [mul_sub] at hle; linarith
  · by_cases hx' : x ∈ Icc δ (len - δ)
    · exact (hqU x hx').2
    · rcases not_and_or.1 hx' with h' | h'
      · rw [hqP x (.inl (not_le.1 h').le)]
        exact hδK x (.inl (abs_le.2 ⟨by linarith [hx.1], by linarith [not_le.1 h']⟩))
      · rw [hqP x (.inr (not_le.1 h').le)]
        exact hδK x (.inr (abs_le.2 ⟨by linarith [not_le.1 h'], by linarith [hx.2]⟩))

end Link

end Canon

end
