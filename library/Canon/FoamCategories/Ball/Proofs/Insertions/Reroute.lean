/-
A tail over a disc is tucked away under everything.
-/
import Canon.FoamCategories.Ball.Proofs.Insertions.SwitchedArcs
import Canon.FoamCategories.Ball.Proofs.Insertions.TuckRoute
import Canon.FoamCategories.Ball.Proofs.Straightenings

/-!
# Tucking tails away

A tail that can be tucked is first pushed below everything and then moved along its route, inside
the disc and under all that it passes.  The arcs then descend.  After a motion to general position
the surface traced backwards is a fine column without critical points from a link with descending
arcs to the given one.

## Main results

* `Canon.Link.IsTuckable.exists_tuckingMotion`;
* `FloerLinks.LocalMaps.exists_rerouting`: **arcs with a tail that can be tucked are joined by
  a column to descending ones.**
-/

noncomputable section

open Set Filter Topology Function Real
open scoped ContDiff

namespace Canon.Link

variable {L : Link} {c : ℝ × ℝ} {r : ℝ} {m : ℕ} {comp : Fin m → Fin L.numComponents}
  {lo hi : Fin m → ℝ} {j₀ : Fin m} {t : ℝ} {e : Bool} {p : ℝ}

/-- A smooth function that vanishes up to `a` and from `b` on has derivative zero there. -/
private theorem deriv_eq_zero_of_rest {d : ℝ → ℝ} (hd : ContDiff ℝ ∞ d) {a b x : ℝ}
    (h0 : ∀ y, y ≤ a ∨ b ≤ y → d y = 0) (hx : x ≤ a ∨ b ≤ x) : deriv d x = 0 := by
  have hdx := ((hd.differentiable (by simp)) x).hasDerivAt
  rcases hx with hx | hx
  · exact (uniqueDiffWithinAt_Iic x).eq_deriv _ hdx.hasDerivWithinAt
      ((hasDerivWithinAt_const x (Iic x) (0 : ℝ)).congr
        (fun y hy => h0 y (.inl (le_trans hy hx))) (h0 x (.inl hx)))
  · exact (uniqueDiffWithinAt_Ici x).eq_deriv _ hdx.hasDerivWithinAt
      ((hasDerivWithinAt_const x (Ici x) (0 : ℝ)).congr
        (fun y hy => h0 y (.inr (le_trans hx hy))) (h0 x (.inr hx)))

/-- Some radius short of `r` exceeds a continuous function that is below `r ^ 2` on a compact
set. -/
private theorem eventually_sq_gt {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsCompact S)
    {f : X → ℝ} (hf : ContinuousOn f S) {r : ℝ} (h : ∀ x ∈ S, f x < r ^ 2) :
    ∀ᶠ r₁ in 𝓝[<] r, ∀ x ∈ S, f x < r₁ ^ 2 := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨x₀, hx₀, hle⟩ := hS.exists_isMaxOn hne hf
  filter_upwards [Eventually.filter_mono nhdsWithin_le_nhds
    ((continuous_pow 2).continuousAt.eventually (lt_mem_nhds (h x₀ hx₀)))] with r₁ h₁ x hx
  exact (hle hx).trans_lt h₁

/-- **A tail that can be tucked is tucked away by a motion inside the disc, after which the arcs
descend.** -/
theorem IsTuckable.exists_tuckingMotion (h : L.IsTuckable c r comp lo hi j₀ t e p) :
    ∃ (r₁ : ℝ) (F : CurveFamily) (eF : Fin L.numComponents ≃ Fin F.numComponents),
      0 < r₁ ∧ r₁ < r ∧ L.IsRestingMotion c r₁ F eF ∧
      Nonempty ((F.link (τ := 1) ⟨zero_le_one, le_rfl⟩).DescendingArcs c r m) := by
  obtain ⟨p', len, δ, q, hδ, hδlen, hle, hT, hfree, hopen, hend, hq, hqP, hqK, hqin⟩ :=
    h.exists_route
  have H := h.isRimArcs
  set σ := tailSign e with hσ
  have hσσ : σ * σ = 1 := tailSign_mul_self e
  have hσneg : -σ = 1 ∨ -σ = -1 := by cases e <;> simp [hσ, tailSign]
  set i₀ := comp j₀ with hi₀
  set ξ : ℝ → ℝ := fun s => σ * (s - p') with hξdef
  have hξs : ∀ s, p' + σ * ξ s = s := fun s => by
    simp only [hξdef, ← mul_assoc, hσσ]; ring
  have hξx : ∀ x, ξ (p' + σ * x) = x := fun x => by
    simp only [hξdef, add_sub_cancel_left, ← mul_assoc, hσσ, one_mul]
  have hξc : ContDiff ℝ ∞ ξ := by fun_prop
  have hTI : ∀ {x}, x ∈ Icc 0 len → p' + σ * x ∈ Icc (lo j₀) (hi j₀) := fun hx => (hT _ hx).1
  have hout : ∀ s, s ∉ Ioo (lo j₀) (hi j₀) → ξ s ≤ 0 ∨ len ≤ ξ s := fun s hs => by
    by_contra! hx
    have hI := hTI (Ioo_subset_Icc_self ⟨hx.1, hx.2⟩)
    have hd := hopen (ξ s) ⟨hx.1, hx.2⟩
    rw [hξs] at hI hd
    have hend' : s ∈ ({lo j₀, hi j₀} : Set ℝ) := by
      rcases not_and_or.1 hs with h' | h'
      exacts [.inl (le_antisymm (not_lt.1 h') hI.1), .inr (le_antisymm hI.2 (not_lt.1 h'))]
    exact (show L.sqDist c i₀ s < r ^ 2 from hd).ne (H.rim j₀ s hend')
  set z : Fin L.numComponents → ℝ → ℝ := fun i s => L.curve i s 2 with hzdef
  have hzs : ∀ i, ContDiff ℝ ∞ (z i) := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp (L.smooth i)
  -- a level below all
  obtain ⟨m₀, hm₀⟩ : ∃ m₀, ∀ j, ∀ u ∈ Icc (lo j) (hi j), m₀ ≤ z (comp j) u := by
    obtain ⟨m₀, hm₀⟩ := (isCompact_iUnion fun j => (isCompact_Icc (a := lo j) (b := hi j)).image
      (hzs (comp j)).continuous).bddBelow
    exact ⟨m₀, fun j u hu => hm₀ (mem_iUnion.2 ⟨j, mem_image_of_mem _ hu⟩)⟩
  set P : ℝ → ℝ × ℝ := fun x => L.shadow i₀ (p' + σ * x) with hPdef
  have hPs : ContDiff ℝ ∞ P := (L.contDiff_shadow_infty _).comp (by fun_prop)
  set D : ℝ × ℝ → ℝ := fun y => (y.1 - c.1) ^ 2 + (y.2 - c.2) ^ 2 with hDdef
  have hDc : Continuous D := by fun_prop
  -- the radius of all that moves, and the length of the ends that keep their heights
  obtain ⟨r', ⟨hr'0, hr'⟩, hr'r⟩ : ∃ r', (0 < r' ∧ ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc δ (len - δ),
      D (P z.2 + z.1 • (q z.2 - P z.2)) < r' ^ 2) ∧ r' < r := by
    refine (((Eventually.filter_mono nhdsWithin_le_nhds (eventually_gt_nhds h.radius_pos)).and
      (eventually_sq_gt (isCompact_Icc.prod isCompact_Icc) ?_ fun z hz => ?_)).and
        eventually_mem_nhdsWithin).exists
    · exact (hDc.comp ((hPs.continuous.comp continuous_snd).add (continuous_fst.smul
        ((hq.continuous.comp continuous_snd).sub
          (hPs.continuous.comp continuous_snd))))).continuousOn
    · exact (convex_openRoundDisc c r).add_smul_sub_mem
        (hopen _ ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩) (hqin _ hz.2) hz.1
  obtain ⟨η', hη', hη'δ, hnear⟩ : ∃ η' > 0, 4 * η' ≤ δ ∧
      ∀ x, |x - len| ≤ 2 * η' → r' ^ 2 < D (P x) := by
    have hlim : r' ^ 2 < D (P len) := by
      refine lt_of_lt_of_eq (pow_lt_pow_left₀ hr'r hr'0.le two_ne_zero) ?_
      simpa [hDdef, hPdef, sqDist, hi₀] using hend.symm
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1
      ((hDc.comp hPs.continuous).continuousAt.eventually (lt_mem_nhds hlim))
    refine ⟨min (ε / 3) (δ / 4), lt_min (by linarith) (by linarith),
      by linarith [min_le_right (ε / 3) (δ / 4)], fun x hx => hb ?_⟩
    rw [Real.dist_eq]; linarith [min_le_left (ε / 3) (δ / 4)]
  obtain ⟨r₁, ⟨hr'r₁, hr₁⟩, hr₁r⟩ : ∃ r₁, (r' < r₁ ∧
      ∀ x ∈ Icc η' (len - η'), D (P x) < r₁ ^ 2) ∧ r₁ < r :=
    (((Eventually.filter_mono nhdsWithin_le_nhds (eventually_gt_nhds hr'r)).and
      (eventually_sq_gt isCompact_Icc (hDc.comp hPs.continuous).continuousOn fun x hx =>
        hopen x ⟨by linarith [hx.1], by linarith [hx.2]⟩)).and eventually_mem_nhdsWithin).exists
  set g : ℝ → ℝ := fun x => m₀ - 1 - x with hg
  set wt : ℝ → ℝ := fun x => endsWeight 0 len η' x with hwt
  have hwt0 : ∀ x, x ≤ η' ∨ len - η' ≤ x → wt x = 0 := fun x hx =>
    endsWeight_eq_zero hη' (by rwa [zero_add])
  have hwt1 : ∀ x, 2 * η' ≤ x → x ≤ len - 2 * η' → wt x = 1 := fun x h₁ h₂ =>
    endsWeight_eq_one hη' (by rwa [zero_add]) h₂
  have hwtm : ∀ x, wt x ∈ Icc (0 : ℝ) 1 := fun x => endsWeight_mem _ _ _ _
  have hqP' : ∀ x, x ≤ δ ∨ len - δ ≤ x → q x - P x = 0 := fun x hx => sub_eq_zero.2 (hqP x hx)
  -- the displacements
  set d₁ : ℝ → ℝ := fun x => (q x - P x).1 with hd₁
  set d₂ : ℝ → ℝ := fun x => (q x - P x).2 with hd₂
  have hd₁s : ContDiff ℝ ∞ d₁ := (hq.sub hPs).fst
  have hd₂s : ContDiff ℝ ∞ d₂ := (hq.sub hPs).snd
  have hd₁0 : ∀ x, x ≤ δ ∨ len - δ ≤ x → d₁ x = 0 := fun x hx => by simp only [hd₁, hqP' x hx]; rfl
  have hd₂0 : ∀ x, x ≤ δ ∨ len - δ ≤ x → d₂ x = 0 := fun x hx => by simp only [hd₂, hqP' x hx]; rfl
  have hdisp : ∀ d : ℝ → ℝ, ContDiff ℝ ∞ d → (∀ x, x ≤ δ ∨ len - δ ≤ x → d x = 0) →
      ∃ W : Fin L.numComponents → ℝ → ℝ, (∀ i, ContDiff ℝ ∞ (W i)) ∧ (∀ i, Periodic (W i) 1) ∧
      (∀ j, ∀ s ∈ Icc (lo j) (hi j), W (comp j) s = if j = j₀ then d (ξ s) else 0) ∧
      (∀ i s, L.shadow i s ∉ roundDisc c r → W i s = 0) ∧
      ∀ j, ∀ s ∈ Icc (lo j) (hi j), ¬ (j = j₀ ∧ ξ s ∈ Ioo δ (len - δ)) →
        deriv (W (comp j)) s = 0 := fun d hd hd0 => by
    obtain ⟨W, hW, hWper, hWeq, hW0⟩ := H.exists_displacement
      (f := fun j s => if j = j₀ then d (ξ s) else 0)
      (fun j => by split_ifs <;> [exact hd.comp hξc; exact contDiff_const])
      fun j s hs => by
        split_ifs with hj
        · subst hj
          exact hd0 _ ((hout s hs).imp (fun h' => by linarith) fun h' => by linarith)
        · rfl
    refine ⟨W, hW, hWper, hWeq, hW0, fun j s hs hnot => ?_⟩
    have h₁ := ((hW (comp j)).differentiable (by simp) s).hasDerivAt.hasDerivWithinAt
      (s := Icc (lo j) (hi j))
    have h₂ : HasDerivWithinAt (fun u => if j = j₀ then d (ξ u) else 0) 0
        (Icc (lo j) (hi j)) s := by
      split_ifs with hj
      · have hx : ξ s ≤ δ ∨ len - δ ≤ ξ s := by
          by_contra! hx
          exact hnot ⟨hj, hx⟩
        have hdd : HasDerivAt d 0 (ξ s) :=
          deriv_eq_zero_of_rest hd hd0 hx ▸ (hd.differentiable (by simp) _).hasDerivAt
        have := hdd.comp s (((hasDerivAt_id s).sub_const p').const_mul σ)
        rw [zero_mul] at this
        exact this.hasDerivWithinAt
      · exact hasDerivWithinAt_const _ _ _
    exact (uniqueDiffOn_Icc (H.lt j) s hs).eq_deriv _ h₁ (h₂.congr (hWeq j) (hWeq j s hs))
  obtain ⟨W₁, hW₁, hW₁per, hW₁eq, hW₁0, hW₁d⟩ := hdisp d₁ hd₁s hd₁0
  obtain ⟨W₂, hW₂, hW₂per, hW₂eq, hW₂0, hW₂d⟩ := hdisp d₂ hd₂s hd₂0
  obtain ⟨Wh, hWh, hWhper, hWheq, hWh0⟩ := H.exists_displacement
    (f := fun j s => if j = j₀ then wt (ξ s) * (g (ξ s) - z i₀ s) else 0)
    (fun j => by
      split_ifs
      · exact ((contDiff_endsWeight _ _ _).comp hξc).mul
          ((contDiff_const.sub hξc).sub (hzs i₀))
      · exact contDiff_const)
    fun j s hs => by
      split_ifs with hj
      · subst hj
        rw [hwt0 _ ((hout s hs).imp (fun h' => by linarith) fun h' => by linarith), zero_mul]
      · rfl
  set Wp : Fin L.numComponents → ℝ → ℝ × ℝ := fun i s => (W₁ i s, W₂ i s) with hWp
  have hWps : ∀ i, ContDiff ℝ ∞ (Wp i) := fun i => (hW₁ i).prodMk (hW₂ i)
  have hWpj : ∀ x ∈ Icc 0 len, Wp i₀ (p' + σ * x) = q x - P x := fun x hx => by
    simp only [hWp, hi₀, hW₁eq j₀ _ (hTI hx), hW₂eq j₀ _ (hTI hx), if_true, hξx, hd₁, hd₂]
  have hWhj : ∀ x ∈ Icc 0 len,
      Wh i₀ (p' + σ * x) = wt x * (g x - z i₀ (p' + σ * x)) := fun x hx => by
    simp only [hi₀, hWheq j₀ _ (hTI hx), if_true, hξx]
  have hWpk : ∀ i s (k : ℤ), Wp i (s + k) = Wp i s := fun i s k => by
    simp only [hWp, show W₁ i (s + k) = W₁ i s by simpa using (hW₁per i).int_mul k s,
      show W₂ i (s + k) = W₂ i s by simpa using (hW₂per i).int_mul k s]
  have hWhk : ∀ i s (k : ℤ), Wh i (s + k) = Wh i s := fun i s k => by
    simpa using (hWhper i).int_mul k s
  -- all rests but the segment
  have hrest : ∀ i (s : ℝ), (∀ k : ℤ, i = i₀ → s + k ∈ Icc (lo j₀) (hi j₀) → ξ (s + k) < 0) →
      Wp i s = 0 ∧ Wh i s = 0 := fun i s hs => by
    by_cases hd : L.shadow i s ∈ roundDisc c r
    swap
    · exact ⟨by simp [hWp, hW₁0 i s hd, hW₂0 i s hd], hWh0 i s hd⟩
    obtain ⟨j, k, rfl, hk⟩ := H.cover i s (h.leaves i) hd
    rw [← hWpk _ s k, ← hWhk _ s k]
    simp only [hWp, hW₁eq j _ hk, hW₂eq j _ hk, hWheq j _ hk]
    split_ifs with hj
    · subst hj
      have hneg := hs k rfl hk
      have hδ' : ξ (s + k) ≤ δ := by linarith
      have hη'' : ξ (s + k) ≤ η' := by linarith
      simp [hd₁0 _ (.inl hδ'), hd₂0 _ (.inl hδ'), hwt0 _ (.inl hη'')]
    · simp
  set s₁ : ℝ → ℝ := fun τ => smoothTransition (2 * τ) with hs₁
  set s₂ : ℝ → ℝ := fun τ => smoothTransition (2 * τ - 1) with hs₂
  have hs₁m : ∀ τ, s₁ τ ∈ Icc (0 : ℝ) 1 := fun τ =>
    ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  have hs₂m : ∀ τ, s₂ τ ∈ Icc (0 : ℝ) 1 := fun τ =>
    ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  have hstage : ∀ τ, s₂ τ ≠ 0 → s₁ τ = 1 := fun τ hτ => smoothTransition.one_of_one_le (by
    by_contra hlt
    exact hτ (smoothTransition.zero_of_nonpos (by linarith [not_le.1 hlt])))
  set Pl : Fin L.numComponents → ℝ × ℝ → ℝ × ℝ :=
    fun i w => L.shadow i w.2 + s₂ w.1 • Wp i w.2 with hPl
  set Z : Fin L.numComponents → ℝ × ℝ → ℝ := fun i w => z i w.2 + s₁ w.1 * Wh i w.2 with hZ
  have hPls : ∀ i, ContDiff ℝ ∞ (Pl i) := fun i =>
    ((L.contDiff_shadow_infty i).comp contDiff_snd).add
      ((smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_fst).sub contDiff_const)).smul
        ((hWps i).comp contDiff_snd))
  have hZs : ∀ i, ContDiff ℝ ∞ (Z i) := fun i =>
    ((hzs i).comp contDiff_snd).add
      ((smoothTransition.contDiff.comp (contDiff_const.mul contDiff_fst)).mul
        ((hWh i).comp contDiff_snd))
  have hPk : ∀ i τ s (k : ℤ), Pl i (τ, s + k) = Pl i (τ, s) := fun i τ s k => by
    simp only [hPl, hWpk, L.shadow_add_int]
  have hZk : ∀ i τ s (k : ℤ), Z i (τ, s + k) = Z i (τ, s) := fun i τ s k => by
    simp only [hZ, hzdef, hWhk, L.curve_add_int]
  have hPx : ∀ τ, ∀ x ∈ Icc 0 len, Pl i₀ (τ, p' + σ * x) = P x + s₂ τ • (q x - P x) :=
    fun τ x hx => by simp only [hPl, hWpj x hx]; rfl
  have hZx : ∀ τ, ∀ x ∈ Icc 0 len, Z i₀ (τ, p' + σ * x) =
      z i₀ (p' + σ * x) + s₁ τ * (wt x * (g x - z i₀ (p' + σ * x))) :=
    fun τ x hx => by simp only [hZ, hWhj x hx]
  have hmoved : ∀ τ, ∀ x ∈ Icc 0 len, x ∈ Ioo δ (len - δ) → s₁ τ = 1 →
      Z i₀ (τ, p' + σ * x) = g x := fun τ x hx hI h1 => by
    rw [hZx τ x hx, h1, hwt1 x (by linarith [hI.1]) (by linarith [hI.2])]; ring
  have hstill : ∀ τ, ∀ x ∈ Icc 0 len, ¬ (s₂ τ ≠ 0 ∧ x ∈ Ioo δ (len - δ)) →
      Pl i₀ (τ, p' + σ * x) = P x := fun τ x hx hn => by
    rw [hPx τ x hx]
    rcases not_and_or.1 hn with h' | h'
    · rw [not_not.1 h', zero_smul, add_zero]
    · rw [hqP' x (by simpa [not_lt, or_iff_not_imp_left] using h'), smul_zero, add_zero]
  have hmix : ∀ τ, ∀ x ∈ Ioo δ (len - δ), D (Pl i₀ (τ, p' + σ * x)) < r' ^ 2 := fun τ x hx => by
    rw [hPx τ x ⟨by linarith [hx.1], by linarith [hx.2]⟩]
    exact hr' (s₂ τ, x) ⟨hs₂m τ, Ioo_subset_Icc_self hx⟩
  have hdisc : ∀ τ, ∀ x ∈ Icc 0 len, Pl i₀ (τ, p' + σ * x) ∈ roundDisc c r := fun τ x hx => by
    by_cases hI : x ∈ Ioo δ (len - δ)
    · exact ((hmix τ x hI).trans (pow_lt_pow_left₀ hr'r hr'0.le two_ne_zero)).le
    · rw [hstill τ x hx fun h' => hI h'.2]
      exact H.mem_disc j₀ _ (hTI hx)
  have hgz : ∀ x ∈ Icc 0 len, g x < z i₀ (p' + σ * x) := fun x hx => by
    have := hm₀ j₀ _ (hTI hx)
    simp only [hg, hi₀]; linarith [hx.1]
  have hZle : ∀ τ, ∀ x ∈ Icc 0 len, Z i₀ (τ, p' + σ * x) ≤ z i₀ (p' + σ * x) := fun τ x hx => by
    rw [hZx τ x hx]
    have : 0 ≤ s₁ τ * (wt x * (z i₀ (p' + σ * x) - g x)) :=
      mul_nonneg (hs₁m τ).1 (mul_nonneg (hwtm x).1 (sub_nonneg.2 (hgz x hx).le))
    linarith
  -- the segment stays below the rest
  have hbelow : ∀ τ, ∀ x ∈ Icc 0 len, ∀ j, ∀ u ∈ Icc (lo j) (hi j), ¬ (j = j₀ ∧ 0 ≤ ξ u) →
      Pl i₀ (τ, p' + σ * x) = L.shadow (comp j) u → Z i₀ (τ, p' + σ * x) < z (comp j) u := by
    intro τ x hx j u hu hnot he
    by_cases hmv : s₂ τ ≠ 0 ∧ x ∈ Ioo δ (len - δ)
    · rw [hmoved τ x hx hmv.2 (hstage τ hmv.1)]
      have := hm₀ j u hu
      simp only [hg]; linarith [hx.1]
    · rw [hstill τ x hx hmv] at he
      refine (hZle τ x hx).trans_lt (h.tail_under _ (hT x hx) j u hu he fun ⟨hj, hxu⟩ => ?_)
      exact hnot ⟨hj.symm, by rw [← hxu, hξx]; exact hx.1⟩
  -- on the segment the later is the lower
  have horder : ∀ τ, ∀ x ∈ Icc 0 len, ∀ x' ∈ Icc 0 len, x < x' →
      Pl i₀ (τ, p' + σ * x) = Pl i₀ (τ, p' + σ * x') →
      Z i₀ (τ, p' + σ * x') < Z i₀ (τ, p' + σ * x) := by
    intro τ x hx x' hx' hlt he
    have hlow : s₂ τ ≠ 0 → g x ≤ Z i₀ (τ, p' + σ * x) := fun hτ => by
      rw [hZx τ x hx, hstage τ hτ]
      linarith [mul_nonneg (sub_nonneg.2 (hwtm x).2) (sub_nonneg.2 (hgz x hx).le)]
    by_cases hm' : s₂ τ ≠ 0 ∧ x' ∈ Ioo δ (len - δ)
    · rw [hmoved τ x' hx' hm'.2 (hstage τ hm'.1)]
      exact (show g x' < g x by simp only [hg]; linarith).trans_le (hlow hm'.1)
    rw [hstill τ x' hx' hm'] at he
    by_cases hm : s₂ τ ≠ 0 ∧ x ∈ Ioo δ (len - δ)
    · rcases le_or_gt x' (len - 2 * η') with hle' | hgt
      · rw [hZx τ x' hx', hstage τ hm.1, hwt1 x' (by linarith [hm.2.1]) hle']
        calc z i₀ (p' + σ * x') + 1 * (1 * (g x' - z i₀ (p' + σ * x'))) = g x' := by ring
          _ < g x := by simp only [hg]; linarith
          _ ≤ _ := hlow hm.1
      · have h₁ := hmix τ x hm.2
        rw [he] at h₁
        exact absurd h₁ (not_lt.2 (hnear x' (abs_le.2
          ⟨by linarith, by linarith [hx'.2]⟩)).le)
    · rw [hstill τ x hx hm] at he
      have hne : p' + σ * x ≠ p' + σ * x' := fun h' => hlt.ne (by
        have := congrArg ξ h'
        rwa [hξx, hξx] at this)
      exact absurd (h.tail_under _ (hT x hx) j₀ _ (hTI hx') he fun h' => hne h'.2)
        (h.tail_under _ (hT x' hx') j₀ _ (hTI hx) he.symm fun h' => hne h'.2.symm).not_gt
  -- a parameter is on the segment or rests
  have hsplit : ∀ i (s : ℝ), (∃ x ∈ Icc 0 len, ∃ k : ℤ, i = i₀ ∧ s + k = p' + σ * x) ∨
      ((∀ k : ℤ, i = i₀ → s + k ∈ Icc (lo j₀) (hi j₀) → ξ (s + k) < 0) ∧
        Wp i s = 0 ∧ Wh i s = 0) := fun i s => by
    by_cases hs : ∀ k : ℤ, i = i₀ → s + k ∈ Icc (lo j₀) (hi j₀) → ξ (s + k) < 0
    · exact .inr ⟨hs, hrest i s hs⟩
    · push Not at hs
      obtain ⟨k, hi, hk, hx⟩ := hs
      exact .inl ⟨ξ (s + k), ⟨hx, hle _ hk⟩, k, hi, (hξs _).symm⟩
  have hmeet : ∀ τ, ∀ x ∈ Icc 0 len, ∀ i (u : ℝ),
      (∀ k : ℤ, i = i₀ → u + k ∈ Icc (lo j₀) (hi j₀) → ξ (u + k) < 0) →
      Pl i₀ (τ, p' + σ * x) = L.shadow i u → Z i₀ (τ, p' + σ * x) < z i u := by
    intro τ x hx i u hu he
    obtain ⟨j, k, rfl, hk⟩ := H.cover i u (h.leaves i) (he ▸ hdisc τ x hx)
    have := hbelow τ x hx j _ hk (fun h' => (hu k (by rw [h'.1]) (h'.1 ▸ hk)).not_ge h'.2)
      (by rw [L.shadow_add_int]; exact he)
    simpa only [hzdef, L.curve_add_int] using this
  have hZd : ∀ τ, s₁ τ = 1 → ∀ s (k : ℤ), ξ (s + k) ∈ Ioo δ (len - δ) →
      HasDerivAt (fun u => Z i₀ (τ, u)) (-σ) s := fun τ hτ s k hx => by
    have hgd : HasDerivAt (fun u => g (ξ (u + k))) (-σ) s :=
      ((((hasDerivAt_id s).add_const (k : ℝ)).sub_const p').const_mul σ |>.const_sub (m₀ - 1)
        ).congr_deriv (by simp)
    refine hgd.congr_of_eventuallyEq (eventually_of_mem
      ((isOpen_Ioo.preimage (hξc.continuous.comp (continuous_add_const (k : ℝ)))).mem_nhds hx)
        fun u (hu : ξ (u + k) ∈ Ioo δ (len - δ)) => ?_)
    have hu' : ξ (u + k) ∈ Icc 0 len := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    show Z i₀ (τ, u) = g (ξ (u + k))
    rw [← hmoved τ _ hu' hu hτ, hξs, hZk]
  have hWpd : ∀ i s, deriv (Wp i) s = 0 ∨
      ∃ k : ℤ, i = i₀ ∧ s + k ∈ Icc (lo j₀) (hi j₀) ∧ ξ (s + k) ∈ Ioo δ (len - δ) := fun i s => by
    have hpair : deriv (Wp i) s = (deriv (W₁ i) s, deriv (W₂ i) s) :=
      ((((hW₁ i).differentiable (by simp) s).hasDerivAt).prodMk
        ((hW₂ i).differentiable (by simp) s).hasDerivAt).deriv
    by_cases hd : L.shadow i s ∈ roundDisc c r
    swap
    · refine .inl ((Filter.EventuallyEq.deriv_eq ?_).trans (deriv_const s (0 : ℝ × ℝ)))
      filter_upwards [(L.contDiff_shadow_infty i).continuous.continuousAt.eventually
        ((isClosed_le hDc continuous_const).isOpen_compl.mem_nhds hd)] with u hu
      simp [hWp, hW₁0 i u hu, hW₂0 i u hu]
    obtain ⟨j, k, rfl, hk⟩ := H.cover i s (h.leaves i) hd
    by_cases hm : j = j₀ ∧ ξ (s + k) ∈ Ioo δ (len - δ)
    · obtain ⟨rfl, hm⟩ := hm
      exact .inr ⟨k, rfl, hk, hm⟩
    · have hk' : ∀ W : ℝ → ℝ, Periodic W 1 → deriv W (s + k) = deriv W s := fun W hW => by
        rw [← deriv_comp_add_const (f := W)]
        exact congrArg (fun f => deriv f s) (funext fun u => by simpa using hW.int_mul k u)
      refine .inl ?_
      rw [hpair, ← hk' _ (hW₁per _), ← hk' _ (hW₂per _), hW₁d j _ hk hm, hW₂d j _ hk hm]
      rfl
  have hdP : ∀ i τ s,
      deriv (fun u => Pl i (τ, u)) s = deriv (L.shadow i) s + s₂ τ • deriv (Wp i) s := fun i τ s =>
    (((L.contDiff_shadow_infty i).differentiable (by simp) s).hasDerivAt.add
      (((hWps i).differentiable (by simp) s).hasDerivAt.const_smul (s₂ τ))).deriv
  let F : CurveFamily :=
    { numComponents := L.numComponents
      plane := Pl
      height := Z
      contDiff_plane := hPls
      contDiff_height := hZs
      periodic_plane := fun i τ s => by simpa using hPk i τ s 1
      periodic_height := fun i τ s => by simpa using hZk i τ s 1
      injective := fun τ _ i i' s u hP' hZ' => by
        rcases hsplit i s with ⟨x, hx, k, rfl, hk⟩ | ⟨hs, hWs, hVs⟩ <;>
          rcases hsplit i' u with ⟨x', hx', k', hi', hk'⟩ | ⟨hu, hWu, hVu⟩
        · subst hi'
          rw [← hPk _ τ s k, ← hPk _ τ u k', hk, hk'] at hP'
          rw [← hZk _ τ s k, ← hZk _ τ u k', hk, hk'] at hZ'
          rcases lt_trichotomy x x' with hlt | rfl | hlt
          · exact absurd hZ'.symm (horder τ x hx x' hx' hlt hP').ne
          · exact ⟨rfl, k - k', by push_cast; linarith⟩
          · exact absurd hZ' (horder τ x' hx' x hx hlt hP'.symm).ne
        · rw [← hPk _ τ s k, hk] at hP'
          rw [← hZk _ τ s k, hk] at hZ'
          refine absurd hZ' (lt_of_lt_of_eq (hmeet τ x hx i' u hu ?_) ?_).ne
          · simpa [hPl, hWu] using hP'
          · simp [hZ, hVu]
        · subst hi'
          rw [← hPk _ τ u k', hk'] at hP'
          rw [← hZk _ τ u k', hk'] at hZ'
          refine absurd hZ'.symm (lt_of_lt_of_eq (hmeet τ x' hx' i s hs ?_) ?_).ne
          · simpa [hPl, hWs] using hP'.symm
          · simp [hZ, hVs]
        · refine L.eq_imp i i' s u ?_
          ext l
          fin_cases l
          · exact congrArg Prod.fst
              (show L.shadow i s = L.shadow i' u by simpa [hPl, hWs, hWu] using hP')
          · exact congrArg Prod.snd
              (show L.shadow i s = L.shadow i' u by simpa [hPl, hWs, hWu] using hP')
          · simpa [hZ, hVs, hVu, hzdef] using hZ'
      immersed := fun τ _ i s => by
        rw [← (hasDerivAt_param ((hPls i).differentiable (by simp) (τ, s))).deriv,
          ← (hasDerivAt_param ((hZs i).differentiable (by simp) (τ, s))).deriv, hdP]
        rcases hWpd i s with h0 | ⟨k, rfl, -, hx⟩
        · exact .inl (by rw [h0, smul_zero, add_zero]; exact h.isGeneric.immersed i s)
        by_cases hτ : s₂ τ = 0
        · exact .inl (by rw [hτ, zero_smul, add_zero]; exact h.isGeneric.immersed _ s)
        · refine .inr ?_
          rw [(hZd τ (hstage τ hτ) s k hx).deriv]
          rcases hσneg with e' | e' <;> rw [e'] <;> norm_num }
  -- where it rests
  have hrest₁ : ∀ i s, L.shadow i s ∉ openRoundDisc c r₁ → Wp i s = 0 ∧ Wh i s = 0 := by
    intro i s hs
    rcases hsplit i s with ⟨x, hx, k, rfl, hk⟩ | ⟨-, hW⟩
    swap
    · exact hW
    rw [← hWpk _ s k, ← hWhk _ s k, hk, hWpj x hx, hWhj x hx]
    have hx' : x < η' ∨ len - η' < x := by
      by_contra! hx'
      refine hs ?_
      rw [← L.shadow_add_int _ s k, hk]
      exact hr₁ x hx'
    rw [hqP' x (hx'.imp (fun h' => by linarith) fun h' => by linarith),
      hwt0 x (hx'.imp le_of_lt le_of_lt), zero_mul]
    exact ⟨rfl, rfl⟩
  have hsub₁ : r₁ ^ 2 < r ^ 2 := pow_lt_pow_left₀ hr₁r (hr'0.trans hr'r₁).le two_ne_zero
  have hF : L.IsRestingMotion c r₁ F (Equiv.refl _) := by
    refine ⟨fun i s => ?_, fun τ i s hs => ?_, fun τ i s hs => ?_⟩
    · simp [F, hPl, hZ, hs₁, hs₂, hzdef, smoothTransition.zero_of_nonpos]
    · obtain ⟨h₁, h₂⟩ := hrest₁ i s hs
      simp [F, hPl, hZ, hzdef, h₁, h₂]
    · show Pl i (τ, s) ∈ openRoundDisc c r₁
      rcases hsplit i s with ⟨x, hx, k, rfl, hk⟩ | ⟨-, hW, -⟩
      · rw [← hPk _ τ s k, hk]
        by_cases hI : x ∈ Ioo δ (len - δ)
        · exact (hmix τ x hI).trans (pow_lt_pow_left₀ hr'r₁ hr'0.le two_ne_zero)
        · rw [hstill τ x hx fun h' => hI h'.2]
          show L.shadow i₀ (p' + σ * x) ∈ _
          rwa [← hk, L.shadow_add_int]
      · simpa [hPl, hW] using hs
  refine ⟨r₁, F, Equiv.refl _, hr'0.trans hr'r₁, hr₁r, hF, ?_⟩
  -- the link at the end
  set A := F.link (τ := 1) ⟨zero_le_one, le_rfl⟩ with hA
  have hs₁1 : s₁ 1 = 1 := smoothTransition.one_of_one_le (by norm_num)
  have hs₂1 : s₂ 1 = 1 := smoothTransition.one_of_one_le (by norm_num)
  have hAs : ∀ i : Fin L.numComponents, A.shadow i = fun s => Pl i (1, s) := fun i =>
    CurveFamily.link_shadow (F := F) ⟨zero_le_one, le_rfl⟩ i
  have hAz : ∀ (i : Fin L.numComponents) (s : ℝ), A.curve i s 2 = Z i (1, s) := fun i s =>
    CurveFamily.link_height (F := F) ⟨zero_le_one, le_rfl⟩ i s
  have hArest : ∀ (i : Fin L.numComponents) (s : ℝ), L.shadow i s ∉ openRoundDisc c r₁ →
      A.shadow i s = L.shadow i s ∧ A.curve i s 2 = L.curve i s 2 := fun i s hs => by
    obtain ⟨h₁, h₂⟩ := hrest₁ i s hs
    rw [hAs, hAz]; simp [hPl, hZ, hzdef, h₁, h₂]
  have hAmem : ∀ (i : Fin L.numComponents) (s : ℝ), A.shadow i s ∈ roundDisc c r →
      L.shadow i s ∈ roundDisc c r := fun i s hs => by
    by_contra hn
    rw [(hArest i s fun h' => hn ((show L.sqDist c i s < r₁ ^ 2 from h').trans hsub₁).le).1] at hs
    exact hn hs
  have hAout : ∀ (i : Fin L.numComponents) (s : ℝ), r₁ ^ 2 < D (A.shadow i s) →
      L.shadow i s ∉ openRoundDisc c r₁ :=
    fun i s hs h' => by
      rw [hAs] at hs
      exact hs.not_gt (hF.inside 1 i s h')
  have hArim : ∀ j, ∀ u ∈ ({lo j, hi j} : Set ℝ),
      L.shadow (comp j) u ∉ openRoundDisc c r₁ := fun j u hu h' =>
    ((show L.sqDist c (comp j) u < r₁ ^ 2 from h').trans hsub₁).ne (H.rim j u hu)
  have h' : A.IsRimArcs c r comp lo hi := by
    refine ⟨H.lt, fun j u hu => ?_, fun j u hu => ?_, fun j j' s hs u hu he => ?_,
      fun i u hw hu => ?_⟩
    · rw [(hArest _ _ (hArim j u hu)).1]; exact H.rim j u hu
    · by_cases hm : L.shadow (comp j) u ∈ openRoundDisc c r₁
      · rw [hAs]
        exact ((show D (Pl (comp j) (1, u)) < r₁ ^ 2 from hF.inside 1 _ u hm).trans hsub₁).le
      · rw [(hArest _ _ hm).1]; exact H.mem_disc j u hu
    · obtain ⟨hj, k, rfl⟩ := A.eq_imp _ _ s u he
      exact H.eq_imp j j' s hs _ hu (by rw [← show comp j = comp j' from hj, L.curve_add_int])
    · exact H.cover i u (h.leaves i) (hAmem i u hu)
  have hleave : ∀ i, ∃ w, A.shadow i w ∉ roundDisc c r := fun i => by
    obtain ⟨w, hw⟩ := h.leaves i
    refine ⟨w, ?_⟩
    rwa [(hArest i w fun h' => hw ((show L.sqDist c i w < r₁ ^ 2 from h').trans hsub₁).le).1]
  have hclean : A.HasCleanRim c r := fun i s hs => by
    have hs' := hAout i s (hsub₁.trans_eq (Eq.symm hs))
    have e₀ := (hArest i s hs').1
    have hLs : L.sqDist c i s = r ^ 2 := by
      show D (L.shadow i s) = r ^ 2
      rw [← e₀]; exact hs
    refine ⟨?_, fun l u hlu => ?_⟩
    · have hev : ∀ᶠ u in 𝓝 s, A.shadow i u = L.shadow i u := by
        filter_upwards [(L.continuous_sqDist c i).continuousAt.eventually
          (lt_mem_nhds (hsub₁.trans_eq hLs.symm))] with u hu
        exact (hArest i u fun h' => hu.not_gt h').1
      rw [radialSpeed, Filter.EventuallyEq.deriv_eq hev, e₀]
      exact (h.rim i s hLs).1
    · have hu' := hAout l u (by rw [← hlu]; exact hsub₁.trans_eq (Eq.symm hs))
      obtain ⟨el, ez⟩ := hArest l u hu'
      have := (h.rim i s hLs).2 l u (by rw [← e₀, ← el]; exact hlu)
      ext k
      fin_cases k
      exacts [congrArg Prod.fst hlu, congrArg Prod.snd hlu,
        ((hArest i s hs').2.trans (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) this)).trans
          ez.symm]
  -- the ranks
  obtain ⟨rk, hrk⟩ := h.exists_rank
  have hAx : ∀ x ∈ Icc 0 len, A.shadow i₀ (p' + σ * x) = q x := fun x hx => by
    rw [hAs]
    show Pl i₀ (1, p' + σ * x) = q x
    rw [hPx 1 x hx, hs₂1, one_smul, add_sub_cancel]
  have hcase : ∀ j, ∀ s ∈ Icc (lo j) (hi j), (j = j₀ ∧ 0 ≤ ξ s) ∨
      ((¬ (j = j₀ ∧ 0 ≤ ξ s)) ∧ A.shadow (comp j) s = L.shadow (comp j) s ∧
        A.curve (comp j) s 2 = z (comp j) s) := fun j s hs => by
    by_cases hx : j = j₀ ∧ 0 ≤ ξ s
    · exact .inl hx
    refine .inr ⟨hx, ?_⟩
    obtain ⟨h₁, h₂⟩ := hrest (comp j) s fun k hi hk => by
      obtain ⟨rfl, hk'⟩ := H.eq_imp j j₀ s hs _ hk (by rw [← hi₀, ← hi, L.curve_add_int])
      exact lt_of_not_ge fun h0 => hx ⟨rfl, hk' ▸ h0⟩
    rw [hAs, hAz]; simp [hPl, hZ, h₁, h₂]
  refine h'.exists_descendingArcs_of_order h.radius_pos hclean hleave rk
    (fun j => if j = j₀ then -σ else 1) (fun j => by
      split_ifs
      exacts [hσneg, .inl rfl]) (fun j j' s hs u hu he hlt => ?_) fun j s hs => ?_
  · rcases hcase j s hs with ⟨rfl, hxs⟩ | ⟨hns, es, es'⟩ <;>
      rcases hcase j' u hu with ⟨hj', hxu⟩ | ⟨hnu, eu, eu'⟩
    · subst hj'
      refine .inr ⟨rfl, ?_⟩
      simp only [if_true]
      have hlt' : ξ u < ξ s := by
        rcases lt_trichotomy (ξ u) (ξ s) with h₁ | h₁ | h₁
        · exact h₁
        · rw [← hξs s, ← hξs u, h₁] at hlt
          exact absurd hlt (lt_irrefl _)
        · refine absurd hlt (not_lt.2 (le_of_lt ?_))
          have hord := horder 1 (ξ s) ⟨hxs, hle s hs⟩ (ξ u) ⟨hxu, hle u hu⟩ h₁
            (by rw [hξs, hξs, ← hi₀] at *; simpa only [hAs] using he)
          rw [hξs, hξs] at hord
          simpa only [hAz] using hord
      simp only [hξdef] at hlt'
      linarith
    · have hsI : ξ s ∈ Icc 0 len := ⟨hxs, hle s hs⟩
      have hK : L.shadow (comp j') u ∉ L.tuckObstacle comp lo hi j t e := by
        rw [← eu, ← he]
        have := hqK _ hsI
        rwa [← hAx _ hsI, hξs] at this
      have hj' : j' = j ∧ u ∈ tailParams (lo j) (hi j) t e := by
        by_contra hn
        exact hK (shadow_mem_tuckObstacle hu hn)
      obtain ⟨rfl, -⟩ := hj'
      refine .inr ⟨rfl, ?_⟩
      simp only [if_true]
      have hxu : ξ u < 0 := lt_of_not_ge fun h0 => hnu ⟨rfl, h0⟩
      simp only [hξdef] at hxu hxs
      linarith
    · subst hj'
      have hb := hbelow 1 (ξ u) ⟨hxu, hle u hu⟩ j s hs hns
        (by rw [hξs, ← es]; simpa only [hAs] using he.symm)
      rw [hξs, ← hAz, ← es'] at hb
      exact absurd hlt hb.not_gt
    · rw [es, eu] at he
      rw [es', eu'] at hlt
      have hTfree : ∀ j, ∀ v ∈ Icc (lo j) (hi j), ¬ (j = j₀ ∧ 0 ≤ ξ v) →
          j = j₀ ∧ v ∈ tailParams (lo j₀) (hi j₀) t e →
            L.shadow (comp j) v ∉ L.tuckObstacle comp lo hi j₀ t e := fun j v _ hn hv => by
        obtain ⟨rfl, hv⟩ := hv
        exact hfree v hv (le_of_lt (lt_of_not_ge fun h0 => hn ⟨rfl, h0⟩))
      refine .inl (hrk j j' s hs u hu (fun hst => ?_) (fun hut => ?_) he hlt)
      · by_cases hut : j' = j₀ ∧ u ∈ tailParams (lo j₀) (hi j₀) t e
        · obtain ⟨rfl, hst⟩ := hst
          obtain ⟨rfl, hut⟩ := hut
          exact hlt.not_gt (h.tail_under u hut _ s hs he.symm fun h' => by
            rw [h'.2] at hlt; exact lt_irrefl _ hlt)
        · exact hTfree j s hs hns hst (he ▸ shadow_mem_tuckObstacle hu hut)
      · by_cases hst : j = j₀ ∧ s ∈ tailParams (lo j₀) (hi j₀) t e
        · obtain ⟨rfl, hst⟩ := hst
          obtain ⟨rfl, hut⟩ := hut
          exact hlt.not_gt (h.tail_under u hut _ s hs he.symm fun h' => by
            rw [h'.2] at hlt; exact lt_irrefl _ hlt)
        · exact hTfree j' u hu hnu hut (he ▸ shadow_mem_tuckObstacle hs hst)
  · rcases hWpd (comp j) s with h0 | ⟨k, hi, hk, hx⟩
    · refine .inl ?_
      rw [hAs, hdP, h0, smul_zero, add_zero]
      exact h.isGeneric.immersed _ s
    · obtain ⟨rfl, -⟩ := H.eq_imp j j₀ s hs _ hk (by rw [← hi₀, ← hi, L.curve_add_int])
      refine .inr ?_
      rw [if_pos rfl, show (fun u => A.curve (comp j) u 2) = fun u => Z i₀ (1, u) from
        funext fun u => hAz _ u, (hZd 1 hs₁1 s k hx).deriv]
      nlinarith

/-- At the end of a motion inside the disc of a link in general position the link is in general
position off the disc. -/
theorem IsRestingMotion.isGeneric_off {F : CurveFamily} {r₁ : ℝ}
    {eF : Fin L.numComponents ≃ Fin F.numComponents} (hF : L.IsRestingMotion c r₁ F eF)
    (hL : L.IsGeneric) (hr : 0 ≤ r₁) (hle : r₁ ≤ r) :
    let A := F.link (τ := 1) ⟨zero_le_one, le_rfl⟩
    (∀ i s, A.shadow i s ∉ roundDisc c r → deriv (A.shadow i) s ≠ 0) ∧
    (∀ p q o : Fin A.numComponents × ℝ, p.2 ∈ Ico (0 : ℝ) 1 → q.2 ∈ Ico (0 : ℝ) 1 →
      o.2 ∈ Ico (0 : ℝ) 1 → A.shadow p.1 p.2 ∉ roundDisc c r →
      A.shadow p.1 p.2 = A.shadow q.1 q.2 → A.shadow p.1 p.2 = A.shadow o.1 o.2 →
      p = q ∨ p = o ∨ q = o) ∧
    ∀ p q : Fin A.numComponents × ℝ, p.2 ∈ Ico (0 : ℝ) 1 → q.2 ∈ Ico (0 : ℝ) 1 →
      p ≠ q → A.shadow p.1 p.2 ∉ roundDisc c r → A.shadow p.1 p.2 = A.shadow q.1 q.2 →
      planeCross (deriv (A.shadow p.1) p.2) (deriv (A.shadow q.1) q.2) ≠ 0 := by
  intro A
  have hAs : ∀ i, A.shadow i = fun s => F.plane i (1, s) := fun i => CurveFamily.link_shadow _ i
  have hsq : r₁ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hr hle 2
  have key : ∀ i s, A.shadow i s ∉ roundDisc c r →
      A.shadow i s = L.shadow (eF.symm i) s ∧
        deriv (A.shadow i) s = deriv (L.shadow (eF.symm i)) s := fun i s hs => by
    obtain ⟨i, rfl⟩ := eF.surjective i
    rw [eF.symm_apply_apply]
    have hn : L.shadow i s ∉ openRoundDisc c r₁ := fun h' => hs (mem_of_eq_of_mem
      (congrFun (hAs (eF i)) s) (le_of_lt (lt_of_lt_of_le (hF.inside 1 i s h') hsq)))
    have e₀ : A.shadow (eF i) s = L.shadow i s :=
      (congrFun (hAs (eF i)) s).trans (hF.outside 1 i s hn).1
    refine ⟨e₀, Filter.EventuallyEq.deriv_eq ?_⟩
    rw [e₀] at hs
    filter_upwards [(L.continuous_sqDist c i).continuousAt.eventually
      (lt_mem_nhds (lt_of_not_ge hs))] with u hu
    exact (congrFun (hAs (eF i)) u).trans (hF.outside 1 i u fun h' =>
      (lt_of_lt_of_le (show L.sqDist c i u < r₁ ^ 2 from h') hsq).not_gt hu).1
  have hinj : Injective (Prod.map eF.symm (id : ℝ → ℝ)) := eF.symm.injective.prodMap injective_id
  refine ⟨fun i s hs => ?_, fun p q o hp hq ho hs h₁ h₂ => ?_, fun p q hp hq hne hs h₁ => ?_⟩
  · rw [(key i s hs).2]; exact hL.immersed _ s
  · have hq' := key q.1 q.2 (h₁ ▸ hs)
    have ho' := key o.1 o.2 (h₂ ▸ hs)
    rw [(key _ _ hs).1, hq'.1] at h₁
    rw [(key _ _ hs).1, ho'.1] at h₂
    exact (hL.double (Prod.map eF.symm id p) (Prod.map eF.symm id q) (Prod.map eF.symm id o)
      hp hq ho h₁ h₂).imp (fun w => hinj w) (Or.imp (fun w => hinj w) fun w => hinj w)
  · have hq' := key q.1 q.2 (h₁ ▸ hs)
    rw [(key _ _ hs).1, hq'.1] at h₁
    rw [(key _ _ hs).2, hq'.2]
    exact hL.transverse (Prod.map eF.symm id p) (Prod.map eF.symm id q) hp hq
      (fun w => hne (hinj w)) h₁

end Canon.Link

namespace FloerLinks.LocalMaps

/-- **A link over a disc with a tail that can be tucked is joined by a fine column without
critical points to one with descending arcs.** -/
theorem exists_rerouting {X : Canon.DrawnDiagram} {c : ℝ × ℝ} {r : ℝ} {m : ℕ}
    {comp : Fin m → Fin X.link.numComponents} {lo hi : Fin m → ℝ} {j₀ : Fin m} {t : ℝ} {e : Bool}
    {p : ℝ} (h : X.link.IsTuckable c r comp lo hi j₀ t e p) :
    ∃ (X₀ : Canon.DrawnDiagram) (S : Canon.LinkCobordism X₀.link X.link),
      Nonempty (X₀.link.DescendingArcs c r m) ∧ S.IsFine ∧
      (∀ p ∈ S.carrier, ¬ S.IsCriticalPoint p) ∧ S.IsColumn c r 0 1 := by
  obtain ⟨r₁, F₁, e₁, hr₁, hlt₁, hF₁, ⟨A₁⟩⟩ := h.exists_tuckingMotion
  obtain ⟨himm, hdouble, htrans⟩ := hF₁.isGeneric_off h.isGeneric hr₁.le hlt₁.le
  obtain ⟨r₂, F₂, e₂, hr₂, hlt₂, hF₂, hgen, ⟨A⟩⟩ :=
    A₁.exists_genericMotion himm hdouble htrans
  obtain ⟨F, eF, hF, hlink⟩ := (hF₁.mono hr₁.le (le_max_left r₁ r₂)).exists_trans
    (hF₂.mono hr₂.le (le_max_right r₁ r₂))
  rw [← hlink] at hgen A
  obtain ⟨S, hfine, hreg, hcol⟩ := exists_column h.radius_pos h.rim hF
    (hr₁.le.trans (le_max_left r₁ r₂)) (max_lt hlt₁ hlt₂) hgen
  obtain ⟨D, hD⟩ := hgen.exists_isProjectionOf
  obtain ⟨V⟩ := hD.nonempty_drawing
  exact ⟨⟨_, D, V⟩, S, ⟨A⟩, hfine, hreg, hcol⟩

end FloerLinks.LocalMaps

end
