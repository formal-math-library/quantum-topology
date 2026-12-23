/-
Descending arcs have levelled turns.
-/
import Canon.FoamCategories.Ball.Proofs.Insertions.LevelledTurn
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.Straighten.Motion

/-!
# Existence of levelled turns

First the heights of descending arcs are moved linearly to heights that grow along the numbering
and along each arc, which keeps the order at every double point; then the legs turn.

## Main results

* `Canon.Link.DescendingArcs.exists_isLevelledTurn`.
-/

noncomputable section

open Set Filter Topology Function
open scoped ContDiff

namespace Canon.Link.DescendingArcs

variable {L : Link} {c : ℝ × ℝ} {r r₂ : ℝ} {m : ℕ} (A : L.DescendingArcs c r₂ m)

/-- A derivative recurs after a period. -/
private theorem hasDerivAt_add_of_periodic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {d : E} {t k : ℝ} (h : HasDerivAt f d t) (hk : ∀ u, f (u + k) = f u) :
    HasDerivAt f d (t + k) :=
  (HasDerivAt.comp_sub_const (f := f) (a := k) (t + k)
    (by rwa [add_sub_cancel_right])).congr_of_eventuallyEq
    (Eventually.of_forall fun u => by simpa using hk (u - k))

/-- Heights that grow along the numbering and along each arc. -/
private theorem exists_levels : ∃ g : Fin m → ℝ → ℝ, (∀ j, ContDiff ℝ ∞ (g j)) ∧
    (∀ j s, HasDerivAt (g j) (A.dir j) s) ∧
    ∀ j j', ∀ s ∈ Icc (A.lo j) (A.hi j), ∀ u ∈ Icc (A.lo j') (A.hi j'),
      (j < j' ∨ j = j' ∧ A.dir j * s < A.dir j * u) → g j s < g j' u := by
  set M := ∑ l, (|A.lo l| + |A.hi l|) with hM
  set g := fun (j : Fin m) (s : ℝ) => (2 * M + 1) * (j : ℕ) + A.dir j * s with hg
  have habs : ∀ j, ∀ s ∈ Icc (A.lo j) (A.hi j), |A.dir j * s| ≤ M := by
    intro j s hs
    refine le_trans ?_ (Finset.single_le_sum (f := fun l => |A.lo l| + |A.hi l|)
      (fun l _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ j))
    rw [abs_mul, show |A.dir j| = 1 by rcases A.dir_eq j with h | h <;> simp [h], one_mul, abs_le]
    constructor <;> linarith [hs.1, hs.2, neg_abs_le (A.lo j), le_abs_self (A.hi j),
      abs_nonneg (A.lo j), abs_nonneg (A.hi j)]
  refine ⟨g, fun j => by rw [hg]; fun_prop, fun j s => ?_, fun j j' s hs u hu h => ?_⟩
  · simpa [hg] using ((hasDerivAt_id s).const_mul (A.dir j)).const_add
      ((2 * M + 1) * ((j : ℕ) : ℝ))
  · rcases h with h | ⟨rfl, h⟩
    · have h1 : ((j : ℕ) : ℝ) + 1 ≤ (j' : ℕ) := by exact_mod_cast h
      have hM0 : 0 ≤ 2 * M + 1 := by linarith [(abs_nonneg _).trans (habs j s hs)]
      simp only [hg]
      linarith [mul_le_mul_of_nonneg_left h1 hM0, (abs_le.1 (habs j s hs)).2,
        (abs_le.1 (habs j' u hu)).1]
    · simp only [hg]; linarith

/-- The height of a link is smooth. -/
private theorem contDiff_height (i : Fin L.numComponents) :
    ContDiff ℝ ∞ fun t => L.curve i t 2 :=
  (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp (L.smooth i)

/-- Levelled heights: unchanged away from the arcs, the levels within the radius. -/
private theorem exists_levelling {R : ℝ} (hR : R ^ 2 < r₂ ^ 2) :
    ∃ (g : Fin m → ℝ → ℝ) (W : Fin L.numComponents → ℝ → ℝ),
      (∀ j s, HasDerivAt (g j) (A.dir j) s) ∧
      (∀ j j', ∀ s ∈ Icc (A.lo j) (A.hi j), ∀ u ∈ Icc (A.lo j') (A.hi j'),
        (j < j' ∨ j = j' ∧ A.dir j * s < A.dir j * u) → g j s < g j' u) ∧
      (∀ i, ContDiff ℝ ∞ (W i)) ∧ (∀ i, Periodic (W i) 1) ∧
      (∀ j, ∀ s ∈ Icc (A.lo j) (A.hi j), L.sqDist c (A.comp j) s ≤ R ^ 2 →
        ∀ᶠ t in 𝓝 s, W (A.comp j) t = g j t - L.curve (A.comp j) t 2) ∧
      ∀ i s, r₂ ^ 2 < L.sqDist c i s → W i s = 0 := by
  obtain ⟨g, hgs, hgd, hlt⟩ := exists_levels A
  obtain ⟨η, hη, hfar⟩ : ∃ η > 0, ∀ j, ∀ s ∈ Icc (A.lo j) (A.hi j),
      L.sqDist c (A.comp j) s ≤ R ^ 2 → A.lo j + 2 * η < s ∧ s < A.hi j - 2 * η := by
    have hball : ∀ (i : Fin L.numComponents) (x : ℝ), R ^ 2 < L.sqDist c i x →
        ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ s, |s - x| ≤ 2 * η → R ^ 2 < L.sqDist c i s := by
      intro i x h
      obtain ⟨ε, hε, hP⟩ := Metric.eventually_nhds_iff.1
        ((L.continuous_sqDist c i).continuousAt.eventually (lt_mem_nhds h))
      filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds (half_pos hε))] with η hη s hs
      exact hP (by rw [Real.dist_eq]; linarith)
    obtain ⟨η, hlo, hhi, hη⟩ :=
      (((eventually_all.2 fun j => hball _ _ ((A.sqDist_lo j).symm ▸ hR)) :
        ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ j s, |s - A.lo j| ≤ 2 * η →
          R ^ 2 < L.sqDist c (A.comp j) s).and
      (((eventually_all.2 fun j => hball _ _ ((A.sqDist_hi j).symm ▸ hR)) :
        ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ j s, |s - A.hi j| ≤ 2 * η →
          R ^ 2 < L.sqDist c (A.comp j) s).and
        eventually_mem_nhdsWithin)).exists
    refine ⟨η, hη, fun j s hs hd => ⟨?_, ?_⟩⟩ <;> by_contra hn
    · exact (hlo j s (abs_le.2 ⟨by linarith [hs.1, hη.out], by linarith [not_lt.1 hn]⟩)).not_ge hd
    · exact (hhi j s (abs_le.2 ⟨by linarith [not_lt.1 hn], by linarith [hs.2, hη.out]⟩)).not_ge hd
  obtain ⟨W, hW, hWper, hWeq, hW0⟩ := A.exists_displacement
    (lo' := fun j => A.lo j + η / 2) (hi' := fun j => A.hi j - η / 2)
    (fun j => by linarith) (fun j => by linarith)
    (f := fun j w => endsWeight (A.lo j) (A.hi j) η w.2 * (g j w.2 - L.curve (A.comp j) w.2 2))
    (fun j => ((contDiff_endsWeight _ _ _).comp contDiff_snd).mul
      (((hgs j).comp contDiff_snd).sub ((contDiff_height _).comp contDiff_snd)))
    (fun j τ s hs => by
      rw [endsWeight_eq_zero hη, zero_mul]
      rcases not_and_or.1 hs with h | h <;> [left; right] <;> dsimp only at h ⊢ <;> linarith)
  refine ⟨g, fun i s => W i (0, s), hgd, hlt, fun i => (hW i).comp (by fun_prop),
    fun i s => hWper i 0 s, fun j s hs hd => ?_, fun i s hd => hW0 i 0 s fun j hj k hk => ?_⟩
  · obtain ⟨h1, h2⟩ := hfar j s hs hd
    filter_upwards [Ioo_mem_nhds h1 h2] with t ht
    rw [hWeq j 0 t ⟨by linarith [ht.1], by linarith [ht.2]⟩,
      endsWeight_eq_one hη ht.1.le ht.2.le, one_mul]
  · have hmem : L.shadow (A.comp j) (s + k) ∈ roundDisc c r₂ :=
      A.shadow_mem ⟨by linarith [hk.1], by linarith [hk.2]⟩
    rw [hj, L.shadow_add_int] at hmem
    exact absurd (hmem : L.sqDist c i s ≤ r₂ ^ 2) hd.not_ge

/-- **Descending arcs have a levelled turn** through any angles that vanish outside the region
between the rim of a core and a larger radius. -/
theorem exists_isLevelledTurn {a b : Fin m → ℝ} (hC : A.IsCore r a b) {R : ℝ} (hrR : r ≤ R)
    (hR : R < r₂) {V : Fin L.numComponents → ℝ → ℝ} (hV : ∀ i, ContDiff ℝ ∞ (V i))
    (hVper : ∀ i, Periodic (V i) 1)
    (hV0 : ∀ i s, L.sqDist c i s ∉ Ioo (r ^ 2) (R ^ 2) → V i s = 0) :
    ∃ μ G, A.IsLevelledTurn R V μ G := by
  have hR2 : R ^ 2 < r₂ ^ 2 := pow_lt_pow_left₀ hR (hC.pos.le.trans hrR) two_ne_zero
  have hr2 : r ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hC.pos.le hrR 2
  obtain ⟨g, W, hgd, hlt, hW, hWper, hWeq, hW0⟩ := exists_levelling A hR2
  set lam := fun τ : ℝ => Real.smoothTransition (2 * (1 - τ)) with hlam
  set μ := fun τ : ℝ => Real.smoothTransition (1 - 2 * τ) with hμ
  set P := fun i τ s => turnAbout c (μ τ * V i s) (L.shadow i s) with hP
  set H := fun i τ s => L.curve i s 2 + lam τ * W i s with hH
  set G : Fin L.numComponents → ℝ → ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun i τ s => !₂[(P i τ s).1, (P i τ s).2, H i τ s] with hG
  have hstage : ∀ τ, μ τ ≠ 0 → lam τ = 1 := fun τ h =>
    Real.smoothTransition.one_of_one_le (by
      by_contra hlt
      exact h (Real.smoothTransition.zero_of_nonpos (by linarith [not_le.1 hlt])))
  have hGs : ∀ i, ContDiff ℝ ∞ (uncurry (G i)) := fun i => by
    have hsh := (L.contDiff_shadow_infty i).comp (contDiff_snd (E := ℝ) (F := ℝ))
    have hμs : ContDiff ℝ ∞ fun q : ℝ × ℝ => μ q.1 * V i q.2 :=
      (Real.smoothTransition.contDiff.comp (by fun_prop)).mul ((hV i).comp contDiff_snd)
    have hPs : ContDiff ℝ ∞ fun q : ℝ × ℝ => P i q.1 q.2 :=
      (contDiff_turnAbout c).comp (hμs.prodMk hsh)
    have hHs : ContDiff ℝ ∞ fun q : ℝ × ℝ => H i q.1 q.2 :=
      ((contDiff_height i).comp contDiff_snd).add
        ((Real.smoothTransition.contDiff.comp (by fun_prop)).mul ((hW i).comp contDiff_snd))
    refine contDiff_euclidean.2 fun l => ?_
    fin_cases l
    exacts [hPs.fst, hPs.snd, hHs]
  have hGper : ∀ i τ, Periodic (G i τ) 1 := fun i τ s => by
    have hsh : L.shadow i (s + 1) = L.shadow i s := by simpa using L.shadow_add_int i s 1
    simp only [hG, hP, hH, hVper i s, hWper i s, L.periodic i s, hsh]
  have hPk : ∀ i τ s (k : ℤ), G i τ (s + k) = G i τ s := fun i τ s k => by
    simpa using (hGper i τ).int_mul k s
  -- the heights within the radius
  have hHeq : ∀ j τ, ∀ s ∈ Icc (A.lo j) (A.hi j), L.sqDist c (A.comp j) s ≤ R ^ 2 →
      ∀ᶠ t in 𝓝 s, H (A.comp j) τ t = (1 - lam τ) * L.curve (A.comp j) t 2 + lam τ * g j t :=
    fun j τ s hs hd => by
      filter_upwards [hWeq j s hs hd] with t ht
      simp only [hH, ht]
      ring
  have hlt' : ∀ j j' τ, ∀ s ∈ Icc (A.lo j) (A.hi j), L.sqDist c (A.comp j) s ≤ R ^ 2 →
      ∀ u ∈ Icc (A.lo j') (A.hi j'), L.sqDist c (A.comp j') u ≤ R ^ 2 →
      (j < j' ∨ j = j' ∧ A.dir j * s < A.dir j * u) →
      (lam τ = 1 ∨ L.shadow (A.comp j) s = L.shadow (A.comp j') u) →
      H (A.comp j) τ s < H (A.comp j') τ u := by
    intro j j' τ s hs hsd u hu hud hord hcase
    rw [(hHeq j τ s hs hsd).self_of_nhds, (hHeq j' τ u hu hud).self_of_nhds]
    have hg' := hlt j j' s hs u hu hord
    have h0 : 0 ≤ lam τ := Real.smoothTransition.nonneg _
    rcases hcase with h | h
    · rw [h]; linarith
    · have hz := A.later_higher j j' s hs u hu hord h
      rcases (Real.smoothTransition.le_one (2 * (1 - τ))).eq_or_lt with e | e
      · rw [show lam τ = 1 from e]; linarith
      · nlinarith [mul_lt_mul_of_pos_left hz (sub_pos.2 e : 0 < 1 - lam τ),
          mul_le_mul_of_nonneg_left hg'.le h0]
  have hsq : ∀ i τ s, ((P i τ s).1 - c.1) ^ 2 + ((P i τ s).2 - c.2) ^ 2 = L.sqDist c i s :=
    fun i τ s => sqDist_turnAbout c _ _
  refine ⟨μ, G, hGs, hGper, fun i τ t h0 => ?imm, fun i i' τ s t he => ?inj, fun i => ?fin, ?zero,
    fun _ _ _ => rfl, fun j j' s hs hsd u hu hud hord => ?high, fun j s hs hd => ?climb⟩
  case fin =>
    have hμ1 : μ 1 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
    have hlam1 : lam 1 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
    funext s
    ext l
    fin_cases l <;> simp [hG, hP, hH, hlam1, hμ1, shadow]
  case zero => simp [hμ]
  case high => exact hlt' j j' 0 s hs hsd u hu hud hord (.inl (hstage 0 (by simp [hμ])))
  case climb =>
    have hd' : HasDerivAt (fun t => G (A.comp j) 0 t 2) (A.dir j) s :=
      (hgd j s).congr_of_eventuallyEq <| by
        filter_upwards [hHeq j 0 s hs hd] with t ht
        exact ht.trans (by rw [hstage 0 (by simp [hμ])]; ring)
    rw [hd'.deriv]
    rcases A.dir_eq j with e | e <;> simp [e]
  case inj =>
    have hPe : P i τ s = P i' τ t :=
      Prod.ext (congrArg (fun x => x 0) he) (congrArg (fun x => x 1) he)
    have hHe : H i τ s = H i' τ t := congrArg (fun x => x 2) he
    have hd : L.sqDist c i s = L.sqDist c i' t := by rw [← hsq i τ s, ← hsq i' τ t, hPe]
    by_cases hout : r₂ ^ 2 < L.sqDist c i s
    · have hout' := hd ▸ hout
      have hnot : ∀ {i s}, r₂ ^ 2 < L.sqDist c i s → V i s = 0 := fun h =>
        hV0 _ _ fun hm => (hm.2.trans hR2).not_gt h
      simp only [hP, hnot hout, hnot hout', mul_zero, turnAbout_zero] at hPe
      simp only [hH, hW0 _ _ hout, hW0 _ _ hout', mul_zero, add_zero] at hHe
      refine L.eq_imp i i' s t ?_
      ext l
      fin_cases l
      exacts [congrArg Prod.fst hPe, congrArg Prod.snd hPe, hHe]
    obtain ⟨j, rfl, k, hk⟩ := A.cover i s (not_lt.1 hout)
    obtain ⟨j', rfl, k', hk'⟩ := A.cover i' t
      (show L.sqDist c i' t ≤ r₂ ^ 2 from hd ▸ not_lt.1 hout)
    suffices h : j = j' ∧ s + k = t + k' by
      obtain ⟨rfl, h⟩ := h
      exact ⟨rfl, k - k', by push_cast; linarith⟩
    have he' : G (A.comp j) τ (s + k) = G (A.comp j') τ (t + k') := by rw [hPk, hPk]; exact he
    set S := s + (k : ℝ)
    set U := t + (k' : ℝ)
    have hPe : P (A.comp j) τ S = P (A.comp j') τ U :=
      Prod.ext (congrArg (fun x => x 0) he') (congrArg (fun x => x 1) he')
    have hHe : H (A.comp j) τ S = H (A.comp j') τ U := congrArg (fun x => x 2) he'
    have hd : L.sqDist c (A.comp j) S = L.sqDist c (A.comp j') U := by
      rw [← hsq _ τ S, ← hsq _ τ U, hPe]
    by_contra hne
    -- within the radius the later is the higher, outside nothing meets
    have horder : L.sqDist c (A.comp j) S ≤ R ^ 2 →
        ¬ (lam τ = 1 ∨ L.shadow (A.comp j) S = L.shadow (A.comp j') U) := by
      intro hRd hcase
      have hcase' : lam τ = 1 ∨ L.shadow (A.comp j') U = L.shadow (A.comp j) S :=
        hcase.imp_right Eq.symm
      rcases lt_trichotomy j j' with h | rfl | h
      · exact (hlt' j j' τ S hk hRd U hk' (hd ▸ hRd) (.inl h) hcase).ne hHe
      · rcases lt_trichotomy (A.dir j * S) (A.dir j * U) with h | h | h
        · exact (hlt' j j τ S hk hRd U hk' (hd ▸ hRd) (.inr ⟨rfl, h⟩) hcase).ne hHe
        · exact hne ⟨rfl, mul_left_cancel₀ (by rcases A.dir_eq j with e | e <;> simp [e]) h⟩
        · exact (hlt' j j τ U hk' (hd ▸ hRd) S hk hRd (.inr ⟨rfl, h⟩) hcase').ne hHe.symm
      · exact (hlt' j' j τ U hk' (hd ▸ hRd) S hk hRd (.inl h) hcase').ne hHe.symm
    by_cases hmove : μ τ ≠ 0 ∧ L.sqDist c (A.comp j) S ∈ Ioo (r ^ 2) (R ^ 2)
    · exact horder hmove.2.2.le (.inl (hstage τ hmove.1))
    · have hsh : L.shadow (A.comp j) S = L.shadow (A.comp j') U := by
        rcases not_and_or.1 hmove with h | h
        · simpa [hP, not_not.1 h] using hPe
        · simpa [hP, hV0 _ _ h, hV0 _ _ (hd ▸ h)] using hPe
      by_cases hRd : L.sqDist c (A.comp j) S ≤ R ^ 2
      · exact horder hRd (.inr hsh)
      · exact hne (hC.simple j j' S hk U hk' hsh fun hm =>
          hRd (le_of_lt (lt_of_lt_of_le ((hC.mem_iff j S hk).2 hm) hr2)))
  case imm =>
    have hcd : ContDiff ℝ ∞ (G i τ) := (hGs i).comp (contDiff_const.prodMk contDiff_id)
    have hd : HasDerivAt (G i τ) 0 t := h0 ▸ (hcd.differentiable (by simp) t).hasDerivAt
    have hl : ∀ l : Fin 3, HasDerivAt (fun u => G i τ u l) 0 t := fun l => by
      have := (EuclideanSpace.proj (𝕜 := ℝ) l).hasFDerivAt.comp_hasDerivAt t hd
      rw [map_zero] at this
      exact this
    have hPd : HasDerivAt (fun u => P i τ u) ((0 : ℝ), (0 : ℝ)) t := (hl 0).prodMk (hl 1)
    have hHd : HasDerivAt (fun u => H i τ u) 0 t := hl 2
    have hrad : L.radialSpeed c i t = 0 := by
      have := radial_deriv_turnAbout (c := c)
        (((hV i).differentiable (by simp) t).const_mul (μ τ))
        ((L.contDiff_shadow_infty i).differentiable (by simp) t)
      rw [show deriv (fun u => turnAbout c (μ τ * V i u) (L.shadow i u)) t = ((0 : ℝ), (0 : ℝ))
        from hPd.deriv] at this
      simpa [radialSpeed] using this.symm
    by_cases hout : r₂ ^ 2 < L.sqDist c i t
    · have hev : ∀ᶠ u in 𝓝 t, r₂ ^ 2 < L.sqDist c i u :=
        (L.continuous_sqDist c i).continuousAt.eventually (lt_mem_nhds hout)
      refine L.deriv_ne_zero i t (HasDerivAt.deriv ?_)
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [hev] with u hu
      ext l
      fin_cases l <;> simp [hG, hP, hH, hW0 _ _ hu, hV0 i u fun hm => (hm.2.trans hR2).not_gt hu,
        shadow]
    obtain ⟨j, rfl, k, hk⟩ := A.cover i t (not_lt.1 hout)
    have hspeed : L.radialSpeed c (A.comp j) (t + k) = 0 := by
      have hder : deriv (L.shadow (A.comp j)) t = deriv (L.shadow (A.comp j)) (t + k) := by
        rw [← deriv_comp_add_const (f := L.shadow (A.comp j)) (x := t) (a := (k : ℝ))]
        exact congrArg (fun f => deriv f t) (funext fun u => (L.shadow_add_int _ u k).symm)
      simp only [radialSpeed, L.shadow_add_int, ← hder] at hrad ⊢
      exact hrad
    by_cases hin : t + k ∈ Ioo (a j) (b j)
    · have hd2 : L.sqDist c (A.comp j) (t + k) < r ^ 2 := (hC.mem_iff j _ hk).2 hin
      have hdk : L.sqDist c (A.comp j) t = L.sqDist c (A.comp j) (t + k) := by
        simp only [sqDist, L.shadow_add_int]
      have hV' : ∀ᶠ u in 𝓝 t, V (A.comp j) u = 0 :=
        ((L.continuous_sqDist c _).continuousAt.eventually (gt_mem_nhds (hdk ▸ hd2))).mono
          fun u hu => hV0 _ _ fun hm => hm.1.not_gt hu
      have hshadow : deriv (L.shadow (A.comp j)) (t + k) = 0 := by
        have h' : HasDerivAt (L.shadow (A.comp j)) ((0 : ℝ), (0 : ℝ)) t :=
          hPd.congr_of_eventuallyEq (hV'.mono fun u hu => by simp [hP, hu])
        have h'' := hasDerivAt_add_of_periodic h' fun u => L.shadow_add_int _ u k
        exact h''.deriv
      rcases A.steady j _ hk with h | h
      · exact h hshadow
      have hHt : HasDerivAt (fun u => H (A.comp j) τ u) 0 (t + k) :=
        hasDerivAt_add_of_periodic hHd fun u => congrArg (fun x => x 2) (hPk (A.comp j) τ u k)
      have hform : HasDerivAt (fun u => H (A.comp j) τ u)
          ((1 - lam τ) * deriv (fun u => L.curve (A.comp j) u 2) (t + k) + lam τ * A.dir j)
          (t + k) :=
        ((((contDiff_height (L := L) _).differentiable (by simp) _).hasDerivAt.const_mul _).add
          ((hgd j _).const_mul _)).congr_of_eventuallyEq
          (hHeq j τ _ hk (hd2.le.trans hr2))
      have e0 := hHt.unique hform
      have h01 : 0 ≤ lam τ := Real.smoothTransition.nonneg _
      have h11 : lam τ ≤ 1 := Real.smoothTransition.le_one _
      have hd3 : A.dir j * A.dir j = 1 := by rcases A.dir_eq j with e | e <;> simp [e]
      have e1 : (1 - lam τ) * (A.dir j * deriv (fun u => L.curve (A.comp j) u 2) (t + k)) +
          lam τ = 0 := by linear_combination (-(A.dir j)) * e0 - lam τ * hd3
      rcases h01.eq_or_lt with e | e
      · rw [← e] at e1; linarith
      · nlinarith [mul_nonneg (sub_nonneg.2 h11) h.le]
    · rcases not_and_or.1 hin with h | h
      · exact (hC.speed_neg j _ ⟨hk.1, not_lt.1 h⟩).ne hspeed
      · exact (hC.speed_pos j _ ⟨not_lt.1 h, hk.2⟩).ne' hspeed

end Canon.Link.DescendingArcs

end
