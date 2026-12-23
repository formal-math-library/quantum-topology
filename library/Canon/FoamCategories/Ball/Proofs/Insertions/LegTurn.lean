/-
Turns of legs next to a rim with one height for each leg.
-/
import Canon.FoamCategories.Ball.Proofs.Insertions.Surface
import Canon.FoamCategories.Ball.Proofs.Insertions.SwitchedArcs
import Canon.FoamCategories.Ball.Proofs.Insertions.Twist

/-!
# Turns of legs with levels

The legs of arcs over a disc meet nothing between its rim and a larger one.  So the heights of
each leg can be brought to a level of its own, whatever the order of the crossings inside, and
then the legs turn through any angles without meeting one another.

## Main results

* `Canon.Link.DescendingArcs.exists_legTurn`.
-/

noncomputable section

open Set Filter Topology Function
open scoped ContDiff

namespace Canon.Link.DescendingArcs

variable {L : Link} {c : ℝ × ℝ} {r r₂ : ℝ} {m : ℕ} {z : Fin L.numComponents → ℝ → ℝ}
  {hz : ∀ i, ContDiff ℝ ∞ (z i)} {hper : ∀ i, Periodic (z i) 1}
  {himm : ∀ i t, deriv (L.shadow i) t ≠ 0}
  {hinj : ∀ i j s t, L.shadow i s = L.shadow j t → z i s = z j t → i = j ∧ ∃ k : ℤ, t = s + k}
  (A : (L.lifted z hz hper himm hinj).DescendingArcs c r₂ m) {a b : Fin m → ℝ}

/-- **Legs turn at levels of their own.**  Let `A` be arcs with a core of a link with the picture
of `L`, with no crossing of `L` next to the ends of the core.  For any angles that vanish outside
the region between the core and a larger radius and any different levels of the legs, some moving
curves turn `L` by these angles, start with each leg at its level there and with the crossings
of the core as in `L`. -/
theorem exists_legTurn (hC : A.IsCore r a b) {η : ℝ} (hη : 0 < η)
    (hlen : ∀ j, 4 * η < b j - a j)
    (hsimple : ∀ j j', ∀ s ∈ Icc (a j) (b j), s < a j + 2 * η ∨ b j - 2 * η < s →
      ∀ u ∈ Icc (a j') (b j'), L.shadow (A.comp j) s = L.shadow (A.comp j') u → j = j' ∧ s = u)
    {R : ℝ} (hrR : r < R) (hR : R < r₂) {V : Fin L.numComponents → ℝ → ℝ}
    (hV : ∀ i, ContDiff ℝ ∞ (V i)) (hVper : ∀ i, Periodic (V i) 1)
    (hV0 : ∀ i s, L.sqDist c i s ∉ Ioo (r ^ 2) (R ^ 2) → V i s = 0)
    {ℓ : Fin m × Bool → ℝ} (hℓ : Injective ℓ) :
    ∃ (μ : ℝ → ℝ) (G : Fin L.numComponents → ℝ → ℝ → EuclideanSpace ℝ (Fin 3)),
      L.IsTurnMotion c r V μ G ∧ μ 0 = 1 ∧ (∀ i, G i 1 = L.curve i) ∧
      (∀ x, ∀ s ∈ A.legParams a b x, L.sqDist c (A.comp x.1) s ≤ R ^ 2 →
        G (A.comp x.1) 0 s 2 = ℓ x) ∧
      ∀ j j', ∀ s ∈ Icc (a j) (b j), ∀ u ∈ Icc (a j') (b j'), ¬ (j = j' ∧ s = u) →
        L.shadow (A.comp j) s = L.shadow (A.comp j') u →
          G (A.comp j) 0 s 2 = L.curve (A.comp j) s 2 := by
  have hR2 : R ^ 2 < r₂ ^ 2 := pow_lt_pow_left₀ hR (hC.pos.trans hrR).le two_ne_zero
  have hcur : ∀ i, ContDiff ℝ ∞ fun t => L.curve i t 2 := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp (L.smooth i)
  -- a length within which the legs are further out than `R`
  obtain ⟨δ, hδ, hδη, hlo, hhi⟩ : ∃ δ > 0, δ ≤ η ∧
      (∀ j, ∀ s ∈ Icc (A.lo j) (A.lo j + 2 * δ), R ^ 2 < L.sqDist c (A.comp j) s) ∧
      ∀ j, ∀ s ∈ Icc (A.hi j - 2 * δ) (A.hi j), R ^ 2 < L.sqDist c (A.comp j) s := by
    have hball : ∀ (i : Fin L.numComponents) (x : ℝ), R ^ 2 < L.sqDist c i x →
        ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ s, |s - x| ≤ 2 * δ → R ^ 2 < L.sqDist c i s := by
      intro i x h
      obtain ⟨ε, hε, hP⟩ := Metric.eventually_nhds_iff.1
        ((L.continuous_sqDist c i).continuousAt.eventually (lt_mem_nhds h))
      filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds (half_pos hε))] with δ hδ s hs
      exact hP (by rw [Real.dist_eq]; linarith)
    have hlo : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ j, ∀ s, |s - A.lo j| ≤ 2 * δ →
        R ^ 2 < L.sqDist c (A.comp j) s :=
      eventually_all.2 fun j => hball _ _ (hR2.trans_le (A.sqDist_lo j).ge)
    have hhi : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ j, ∀ s, |s - A.hi j| ≤ 2 * δ →
        R ^ 2 < L.sqDist c (A.comp j) s :=
      eventually_all.2 fun j => hball _ _ (hR2.trans_le (A.sqDist_hi j).ge)
    obtain ⟨δ, hδ, hδη, hlo, hhi⟩ := (eventually_mem_nhdsWithin.and
      ((Eventually.filter_mono nhdsWithin_le_nhds (eventually_le_nhds hη)).and
        (hlo.and hhi))).exists
    exact ⟨δ, hδ, hδη, fun j s hs => hlo j s (abs_le.2 ⟨by linarith [hs.1, hδ.out], by
      linarith [hs.2]⟩), fun j s hs => hhi j s (abs_le.2 ⟨by linarith [hs.1], by
      linarith [hs.2, hδ.out]⟩)⟩
  set w := fun (x : Fin m × Bool) (s : ℝ) => if x.2 then endsWeight (b x.1 - 3 * δ) (A.hi x.1) δ s
    else endsWeight (A.lo x.1) (a x.1 + 3 * δ) δ s with hw
  obtain ⟨W, hW, hWper, hWeq, hW0⟩ := A.exists_displacement
    (lo' := fun j => A.lo j + δ / 2) (hi' := fun j => A.hi j - δ / 2)
    (fun j => by linarith) (fun j => by linarith)
    (f := fun j q => w (j, false) q.2 * (ℓ (j, false) - L.curve (A.comp j) q.2 2) +
      w (j, true) q.2 * (ℓ (j, true) - L.curve (A.comp j) q.2 2))
    (fun j => by
      simp only [hw, if_true, Bool.false_eq_true, if_false]
      exact (((contDiff_endsWeight _ _ _).comp contDiff_snd).mul
        (contDiff_const.sub ((hcur _).comp contDiff_snd))).add
        (((contDiff_endsWeight _ _ _).comp contDiff_snd).mul
        (contDiff_const.sub ((hcur _).comp contDiff_snd))))
    (fun j τ s hs => by
      have := hC.lt_b j
      have := hC.lo_lt j
      have := hC.b_lt j
      have := hlen j
      simp only [hw, if_true, Bool.false_eq_true, if_false]
      rcases not_and_or.1 hs with h | h <;>
        rw [endsWeight_eq_zero hδ (by first | (left; linarith) | (right; linarith)), zero_mul,
          zero_add, endsWeight_eq_zero hδ (by first | (left; linarith) | (right; linarith)),
          zero_mul])
  set Ω := fun i s => L.curve i s 2 + W i (0, s) with hΩ
  -- the heights on the legs and at the crossings of the core
  have hleg : ∀ x, ∀ s ∈ A.legParams a b x, L.sqDist c (A.comp x.1) s ≤ R ^ 2 →
      Ω (A.comp x.1) s = ℓ x := by
    rintro ⟨j, e⟩ s hs hd
    have hsI := (legParams_subset hC _ hs).1
    have := hlen j
    have h₁ : A.lo j + 2 * δ ≤ s := by
      by_contra hn
      exact (hlo j s ⟨hsI.1, (not_le.1 hn).le⟩).not_ge hd
    have h₂ : s ≤ A.hi j - 2 * δ := by
      by_contra hn
      exact (hhi j s ⟨(not_le.1 hn).le, hsI.2⟩).not_ge hd
    simp only [hΩ, hWeq j 0 s hsI, hw, if_true, Bool.false_eq_true, if_false]
    cases e <;> simp only [legParams, Bool.false_eq_true, if_false, if_true] at hs
    · rw [endsWeight_eq_one hδ h₁ (by linarith [hs.2]),
        endsWeight_eq_zero hδ (.inl (by linarith [hs.2]))]
      ring
    · rw [endsWeight_eq_zero hδ (.inr (by linarith [hs.1])),
        endsWeight_eq_one hδ (by linarith [hs.1]) h₂]
      ring
  have hmid : ∀ j, ∀ s ∈ Icc (a j) (b j), a j + 2 * η ≤ s → s ≤ b j - 2 * η →
      Ω (A.comp j) s = L.curve (A.comp j) s 2 := by
    intro j s hs h₁ h₂
    have := hC.lo_lt j
    have := hC.b_lt j
    simp only [hΩ, hWeq j 0 s ⟨by linarith [hs.1], by linarith [hs.2]⟩, hw, if_true,
      Bool.false_eq_true, if_false]
    rw [endsWeight_eq_zero hδ (.inr (by linarith)), endsWeight_eq_zero hδ (.inl (by linarith))]
    ring
  have hcross : ∀ j j', ∀ s ∈ Icc (a j) (b j), ∀ u ∈ Icc (a j') (b j'), ¬ (j = j' ∧ s = u) →
      L.shadow (A.comp j) s = L.shadow (A.comp j') u →
        Ω (A.comp j) s = L.curve (A.comp j) s 2 := by
    intro j j' s hs u hu hne he
    refine hmid j s hs ?_ ?_ <;> by_contra hn
    exacts [hne (hsimple j j' s hs (.inl (not_le.1 hn)) u hu he),
      hne (hsimple j j' s hs (.inr (not_le.1 hn)) u hu he)]
  set lam := fun τ : ℝ => Real.smoothTransition (2 * (1 - τ)) with hlam
  set μ := fun τ : ℝ => Real.smoothTransition (1 - 2 * τ) with hμ
  set P := fun i τ s => turnAbout c (μ τ * V i s) (L.shadow i s) with hP
  set H := fun i τ s => L.curve i s 2 + lam τ * W i (0, s) with hH
  set G : Fin L.numComponents → ℝ → ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun i τ s => !₂[(P i τ s).1, (P i τ s).2, H i τ s] with hG
  have hμ0 : μ 0 = 1 := by simp [hμ]
  have hlam0 : lam 0 = 1 := by
    simp only [hlam]
    exact Real.smoothTransition.one_of_one_le (by norm_num)
  have hstage : ∀ τ, μ τ ≠ 0 → lam τ = 1 := fun τ h =>
    Real.smoothTransition.one_of_one_le (by
      by_contra hlt
      exact h (Real.smoothTransition.zero_of_nonpos (by linarith [not_le.1 hlt])))
  have hG0 : ∀ i s, G i 0 s 2 = Ω i s := fun i s => by simp [hG, hH, hΩ, hlam0]
  have hGs : ∀ i, ContDiff ℝ ∞ (uncurry (G i)) := fun i => by
    have hsh := (L.contDiff_shadow_infty i).comp (contDiff_snd (E := ℝ) (F := ℝ))
    have hμs : ContDiff ℝ ∞ fun q : ℝ × ℝ => μ q.1 * V i q.2 :=
      (Real.smoothTransition.contDiff.comp (by fun_prop)).mul ((hV i).comp contDiff_snd)
    have hPs : ContDiff ℝ ∞ fun q : ℝ × ℝ => P i q.1 q.2 :=
      (contDiff_turnAbout c).comp (hμs.prodMk hsh)
    have hHs : ContDiff ℝ ∞ fun q : ℝ × ℝ => H i q.1 q.2 :=
      ((hcur i).comp contDiff_snd).add
        ((Real.smoothTransition.contDiff.comp (by fun_prop)).mul
          ((hW i).comp (contDiff_const.prodMk contDiff_snd)))
    refine contDiff_euclidean.2 fun l => ?_
    fin_cases l
    exacts [hPs.fst, hPs.snd, hHs]
  have hGper : ∀ i τ, Periodic (G i τ) 1 := fun i τ s => by
    have hsh : L.shadow i (s + 1) = L.shadow i s := by simpa using L.shadow_add_int i s 1
    simp only [hG, hP, hH, hVper i s, hWper i 0 s, L.periodic i s, hsh]
  have hsq : ∀ i τ s, ((P i τ s).1 - c.1) ^ 2 + ((P i τ s).2 - c.2) ^ 2 = L.sqDist c i s :=
    fun i τ s => sqDist_turnAbout c _ _
  refine ⟨μ, G, ⟨hGs, hGper, fun i τ t h0 => ?imm, fun i i' τ s t he => ?inj, hV,
    fun _ _ _ => rfl, fun i s hd => hV0 i s fun h => hd.not_gt h.1⟩, hμ0, fun i => ?fin,
    fun x s hs hd => (hG0 _ _).trans (hleg x s hs hd),
    fun j j' s hs u hu hne he => (hG0 _ _).trans (hcross j j' s hs u hu hne he)⟩
  case fin =>
    have hμ1 : μ 1 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
    have hlam1 : lam 1 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
    funext s
    ext l
    fin_cases l <;> simp [hG, hP, hH, hlam1, hμ1, shadow]
  case inj =>
    have hPe : P i τ s = P i' τ t :=
      Prod.ext (congrArg (fun x => x 0) he) (congrArg (fun x => x 1) he)
    have hHe : H i τ s = H i' τ t := congrArg (fun x => x 2) he
    have hd : L.sqDist c i s = L.sqDist c i' t := by rw [← hsq i τ s, ← hsq i' τ t, hPe]
    have hsame : L.shadow i s = L.shadow i' t → W i (0, s) = 0 → W i' (0, t) = 0 →
        i = i' ∧ ∃ k : ℤ, t = s + k := fun hsh h₁ h₂ => by
      refine L.eq_imp i i' s t ?_
      simp only [hH, h₁, h₂, mul_zero, add_zero] at hHe
      ext l
      fin_cases l
      exacts [congrArg Prod.fst hsh, congrArg Prod.snd hsh, hHe]
    by_cases hout : r₂ ^ 2 < L.sqDist c i s
    · have hzero : ∀ {i s}, r₂ ^ 2 < L.sqDist c i s → V i s = 0 ∧ W i (0, s) = 0 := fun {i s} h =>
        ⟨hV0 _ _ fun hm => (hm.2.trans hR2).not_gt h, hW0 i 0 s fun j hj k hk => by
          have hmem : L.shadow (A.comp j) (s + k) ∈ roundDisc c r₂ :=
            A.shadow_mem ⟨by linarith [hk.1], by linarith [hk.2]⟩
          rw [hj, L.shadow_add_int] at hmem
          exact absurd (hmem : L.sqDist c i s ≤ r₂ ^ 2) h.not_ge⟩
      refine hsame ?_ (hzero hout).2 (hzero (hd ▸ hout)).2
      simpa [hP, (hzero hout).1, (hzero (hd ▸ hout)).1] using hPe
    obtain ⟨j, rfl, k, hk⟩ := A.cover i s (not_lt.1 hout)
    obtain ⟨j', rfl, k', hk'⟩ := A.cover i' t
      (show L.sqDist c i' t ≤ r₂ ^ 2 from hd ▸ not_lt.1 hout)
    have hGk : ∀ i τ s (k : ℤ), G i τ (s + k) = G i τ s := fun i τ s k => by
      simpa using (hGper i τ).int_mul k s
    suffices h : j = j' ∧ s + k = t + k' by
      obtain ⟨rfl, h⟩ := h
      exact ⟨rfl, k - k', by push_cast; linarith⟩
    have he' : G (A.comp j) τ (s + k) = G (A.comp j') τ (t + k') := by rw [hGk, hGk]; exact he
    set S := s + (k : ℝ)
    set U := t + (k' : ℝ)
    have hPe : P (A.comp j) τ S = P (A.comp j') τ U :=
      Prod.ext (congrArg (fun x => x 0) he') (congrArg (fun x => x 1) he')
    have hHe : H (A.comp j) τ S = H (A.comp j') τ U := congrArg (fun x => x 2) he'
    have hd : L.sqDist c (A.comp j) S = L.sqDist c (A.comp j') U := by
      rw [← hsq _ τ S, ← hsq _ τ U, hPe]
    by_cases hmove : μ τ ≠ 0 ∧ L.sqDist c (A.comp j) S ∈ Ioo (r ^ 2) (R ^ 2)
    · obtain ⟨e, hS⟩ := exists_legParams hk fun h =>
        hmove.2.1.not_gt ((hC.mem_iff j S hk).2 h)
      obtain ⟨e', hU⟩ := exists_legParams hk' fun h =>
        hmove.2.1.not_gt (hd ▸ (hC.mem_iff j' U hk').2 h)
      have hℓe : ℓ (j, e) = ℓ (j', e') := by
        rw [← hleg (j, e) S hS hmove.2.2.le, ← hleg (j', e') U hU (hd ▸ hmove.2.2.le)]
        simpa [hH, hΩ, hstage τ hmove.1] using hHe
      obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ hℓ hℓe
      exact ⟨rfl, injOn_sqDist_leg hC (j, e) hS hU hd⟩
    have hsh : L.shadow (A.comp j) S = L.shadow (A.comp j') U := by
      rcases not_and_or.1 hmove with h | h
      · simpa [hP, not_not.1 h] using hPe
      · simpa [hP, hV0 _ _ h, hV0 _ _ (hd ▸ h)] using hPe
    by_contra hne
    have hin : S ∈ Ioo (a j) (b j) := by
      by_contra h
      exact hne (hC.simple j j' S hk U hk' hsh h)
    have hin' : U ∈ Ioo (a j') (b j') := (hC.mem_iff j' U hk').1 (by
      show L.shadow (A.comp j') U ∈ openRoundDisc c r
      rw [← hsh]
      exact (hC.mem_iff j S hk).2 hin)
    have e₁ := hcross j j' S (Ioo_subset_Icc_self hin) U (Ioo_subset_Icc_self hin') hne hsh
    have e₂ := hcross j' j U (Ioo_subset_Icc_self hin') S (Ioo_subset_Icc_self hin)
      (fun h => hne ⟨h.1.symm, h.2.symm⟩) hsh.symm
    simp only [hΩ, add_eq_left] at e₁ e₂
    simp only [hH, e₁, e₂, mul_zero, add_zero] at hHe
    obtain ⟨hi, k₀, hk₀⟩ := L.eq_imp (A.comp j) (A.comp j') S U (by
      ext l
      fin_cases l
      exacts [congrArg Prod.fst hsh, congrArg Prod.snd hsh, hHe])
    obtain ⟨rfl, e⟩ := A.inj j j' S hk U hk' (by
      rw [hk₀, hi]
      exact ((L.lifted z hz hper himm hinj).curve_add_int _ S k₀).symm)
    exact hne ⟨rfl, e⟩
  case imm =>
    have hcd : ContDiff ℝ ∞ (G i τ) := (hGs i).comp (contDiff_const.prodMk contDiff_id)
    have hd : HasDerivAt (G i τ) 0 t := h0 ▸ (hcd.differentiable (by simp) t).hasDerivAt
    have hl : ∀ l : Fin 3, HasDerivAt (fun u => G i τ u l) 0 t := fun l => by
      have := (EuclideanSpace.proj (𝕜 := ℝ) l).hasFDerivAt.comp_hasDerivAt t hd
      rw [map_zero] at this
      exact this
    have hPd : HasDerivAt (fun u => P i τ u) ((0 : ℝ), (0 : ℝ)) t := (hl 0).prodMk (hl 1)
    have hrad : L.radialSpeed c i t = 0 := by
      have := radial_deriv_turnAbout (c := c)
        (((hV i).differentiable (by simp) t).const_mul (μ τ))
        ((L.contDiff_shadow_infty i).differentiable (by simp) t)
      rw [show deriv (fun u => turnAbout c (μ τ * V i u) (L.shadow i u)) t = ((0 : ℝ), (0 : ℝ))
        from hPd.deriv] at this
      simpa [radialSpeed] using this.symm
    refine himm i t ?_
    refine (hPd.congr_of_eventuallyEq ?_).deriv
    have hne : L.sqDist c i t ∉ Icc (r ^ 2) (R ^ 2) := fun hm => by
      obtain ⟨j, rfl, k, hk⟩ := A.cover i t (hm.2.trans hR2.le)
      obtain ⟨e, hS⟩ := exists_legParams hk fun h => by
        have h' : L.sqDist c (A.comp j) (t + k) < r ^ 2 := (hC.mem_iff j _ hk).2 h
        simp only [sqDist, L.shadow_add_int] at h'
        exact hm.1.not_gt h'
      refine radialSpeed_leg_ne hC (j, e) hS ?_
      show L.radialSpeed c (A.comp j) (t + k) = 0
      simpa only [radialSpeed, L.shadow_add_int, L.deriv_shadow_add_int] using hrad
    filter_upwards [(L.continuous_sqDist c i).continuousAt.preimage_mem_nhds
      (isClosed_Icc.isOpen_compl.mem_nhds hne)] with u hu
    simp [hP, hV0 i u fun h => hu (Ioo_subset_Icc_self h)]

end Canon.Link.DescendingArcs

end
