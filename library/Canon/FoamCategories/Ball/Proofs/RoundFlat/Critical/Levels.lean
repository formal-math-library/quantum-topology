/-
The levels of a flat column with one critical point.
-/
import Canon.FoamCategories.Ball.Proofs.RoundFlat.CriticalPlaces
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.HandleColumns
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.CarriedPoints

/-!
# Levels about an extremum

A flat column whose one critical point is over the disc, that has no points over the rim and is
empty over the disc at one end lies between the time of that point and the other end, reaches that
time only there, and its levels in between are carried onto the last one by the motions of the
columns in between.

## Main results

* `FloerLinks.EventValues.IsFlatOver.isGenericOver_disc`: general position off the critical
  times.
* `FloerLinks.EventValues.IsFlatOver.exists_extremumLevels`: **the levels about an extremum.**
-/

noncomputable section

open FoamCat Set Filter Canon Canon.LinkCobordism
open scoped Topology Manifold

namespace FloerLinks.EventValues

variable {n m : ℕ}
  {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
  {S : Knot.LinkCobordism K L} {V : Set (ℝ × ℝ)} {z₀ : ℝ} {c : ℝ × ℝ} {r : ℝ}

/-- The picture of a column that is flat over a neighbourhood of the disc is in general position
at every time at which no point over the disc is critical. -/
theorem IsFlatOver.isGenericOver_disc (h : IsFlatOver S V z₀)
    (hsub : Canon.roundDisc c r ⊆ interior V) (hcol : S.toSlab.IsColumn c r 0 1) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1)
    (hreg : ∀ p, S.toSlab.IsCriticalPoint p → p.2 = τ → shadowPoint p ∉ Canon.roundDisc c r) :
    S.toSlab.IsGenericOver τ univ := by
  obtain ⟨hout₁, hout₂, hout₃⟩ := hcol.generic_outside τ hτ
  have hopen : ∀ {q : SpaceTime}, shadowPoint q ∈ Canon.openRoundDisc c r →
      planeProj q.1 ∈ interior V := fun {q} hq => hsub (le_of_lt (α := ℝ) hq)
  -- over one place of the open disc there is one point
  have hone : ∀ {p q : SpaceTime}, p ∈ S.toSlab.carrier → q ∈ S.toSlab.carrier → q.2 = p.2 →
      shadowPoint p = shadowPoint q → shadowPoint p ∈ Canon.openRoundDisc c r → q = p :=
    fun {p q} hp hq ht he hd =>
      h.eq_of_planeProj_eq hp hq (interior_subset (hopen hd)) ht he.symm
  refine ⟨fun p ⟨hp, hpt, _⟩ => ?_, fun p ⟨hp, hpt, _⟩ q ⟨hq, hqt, _⟩ he hne => ?_,
    fun p ⟨hp, hpt, _⟩ q ⟨hq, hqt, _⟩ x ⟨hx, hxt, _⟩ he he' => ?_⟩
  · by_cases hd : shadowPoint p ∈ Canon.openRoundDisc c r
    · refine ⟨fun hcr => hreg p hcr hpt (le_of_lt (α := ℝ) hd), fun v hv hv2 hv1 => ?_⟩
      have hev : ∀ᶠ q in 𝓝[S.toSlab.carrier] p, q.1 2 = p.1 2 := by
        have hmem : ∀ᶠ q in 𝓝[S.toSlab.carrier] p, planeProj q.1 ∈ interior V :=
          mem_nhdsWithin_of_mem_nhds ((SphereLoops.continuous_planeProj.comp
            continuous_fst).continuousAt.eventually (isOpen_interior.mem_nhds (hopen hd)))
        filter_upwards [hmem, self_mem_nhdsWithin] with q hq hqS
        exact (h.height q.2 ⟨hqS.2.1, hqS.2.2⟩ q.1 (interior_subset hq) hqS.1).trans
          (h.height p.2 ⟨hp.2.1, hp.2.2⟩ p.1 (interior_subset (hopen hd)) hp.1).symm
      have h2 : v.1 2 = 0 := tangentSpan_le_ker
        ((EuclideanSpace.proj (2 : Fin 3)).comp
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ)).hasFDerivAt hev hv
      obtain ⟨h0, h1⟩ := Prod.mk.inj hv1
      refine Prod.ext ?_ hv2
      ext i
      fin_cases i
      exacts [h0, h1, h2]
    · exact hout₁ p ⟨hp, hpt, hd⟩
  · by_cases hd : shadowPoint p ∈ Canon.openRoundDisc c r
    · exact absurd (hone hp hq (hqt.trans hpt.symm) he hd).symm hne
    · exact hout₂ p ⟨hp, hpt, hd⟩ q ⟨hq, hqt, show shadowPoint q ∉ _ from he ▸ hd⟩ he hne
  · by_cases hd : shadowPoint p ∈ Canon.openRoundDisc c r
    · exact .inl (hone hp hq (hqt.trans hpt.symm) he hd).symm
    · exact hout₃ p ⟨hp, hpt, hd⟩ q ⟨hq, hqt, show shadowPoint q ∉ _ from he ▸ hd⟩ x
        ⟨hx, hxt, show shadowPoint x ∉ _ from he' ▸ hd⟩ he he'

/-- **The levels about an extremum**: over the disc the column lies between the time of the
critical point and the end where it is not empty, and a map carries its levels in between
bijectively onto the one at that end. -/
theorem IsFlatOver.exists_extremumLevels (h : IsFlatOver S V z₀)
    (hsub : Canon.roundDisc c r ⊆ interior V) (hcol : S.toSlab.IsColumn c r 0 1)
    {p : SpaceTime} (hp : p ∈ S.toSlab.columnPiece c r 0 1) (hpcrit : S.toSlab.IsCriticalPoint p)
    (honly : ∀ q ∈ S.toSlab.columnPiece c r 0 1, S.toSlab.IsCriticalPoint q → q = p)
    (hnorim : ∀ q ∈ S.toSlab.carrier,
      (q.1 0 - c.1) ^ 2 + (q.1 1 - c.2) ^ 2 ≠ r ^ 2)
    {e : ℝ} (he : e = 0 ∨ e = 1)
    (hempty : ∀ q ∈ S.toSlab.columnPiece c r 0 1, q.2 ≠ 1 - e)
    {P : Set Trace.Space}
    (hP : P = {x | x.2 ∈ Icc (0 : ℝ) 1 ∧ x.1 ∈ Canon.roundDisc c r ∧
      ∃ y, planeProj y = x.1 ∧ (y, x.2) ∈ S.carrier}) :
    IsCompact P ∧ (shadowPoint p, p.2) ∈ P ∧ p.2 ∈ Ioo (0 : ℝ) 1 ∧
      (∀ x ∈ P, x.2 ∈ uIcc p.2 e) ∧ (∀ x ∈ P, x.2 = p.2 → x = (shadowPoint p, p.2)) ∧
      ∃ q : Trace.Space → ℝ × ℝ, ContinuousOn q (P \ {(shadowPoint p, p.2)}) ∧
        (∀ x ∈ P, x.2 = e → q x = x.1) ∧
        (∀ x ∈ P, x ≠ (shadowPoint p, p.2) → (q x, e) ∈ P) ∧
        (∀ x ∈ P, ∀ x' ∈ P, x ≠ (shadowPoint p, p.2) → x' ≠ (shadowPoint p, p.2) →
          x.2 = x'.2 → q x = q x' → x = x') ∧
        ∀ τ ∈ uIcc p.2 e, τ ≠ p.2 → ∀ z, (z, e) ∈ P → ∃ x ∈ P, x.2 = τ ∧ q x = z := by
  classical
  set t₀ := p.2
  have ht₀ : t₀ ∈ Ioo (0 : ℝ) 1 := snd_mem_Ioo_of_isCriticalPoint hpcrit
  have hmemP : ∀ {x : Trace.Space}, x ∈ P ↔
      ∃ y ∈ S.toSlab.columnPiece c r 0 1, (shadowPoint y, y.2) = x := fun {x} => by
    rw [hP]
    constructor
    · rintro ⟨ht, hd, y, hy, hS⟩
      exact ⟨(y, x.2), ⟨⟨hS, ht⟩, show planeProj y ∈ _ from hy ▸ hd, ht⟩, Prod.ext hy rfl⟩
    · rintro ⟨y, ⟨hy, hd, ht⟩, rfl⟩
      exact ⟨ht, hd, y.1, rfl, hy.1⟩
  have hlift : ∀ {y y' : SpaceTime}, y ∈ S.toSlab.columnPiece c r 0 1 →
      y' ∈ S.toSlab.columnPiece c r 0 1 →
      (shadowPoint y', y'.2) = (shadowPoint y, y.2) → y' = y := fun {y y'} hy hy' e =>
    h.eq_of_planeProj_eq hy.1 hy'.1 (interior_subset (hsub hy.2.1)) (Prod.mk.inj e).2
      (Prod.mk.inj e).1
  have hsc : Continuous shadowPoint := by unfold shadowPoint; fun_prop
  have hpiece : IsCompact (S.toSlab.columnPiece c r 0 1) :=
    S.toSlab.isCompact.inter_right (((isClosed_le (by fun_prop) continuous_const :
      IsClosed (Canon.roundDisc c r)).preimage hsc).inter (isClosed_Icc.preimage continuous_snd))
  have hcompact : IsCompact P := by
    convert hpiece.image (hsc.prodMk continuous_snd) using 1
    exact Set.ext fun x => hmemP.trans (mem_image _ _ _).symm
  -- the first time over the disc is that of the critical point
  have hext : ∀ y ∈ S.toSlab.columnPiece c r 0 1,
      (e = 1 ∧ ∀ z ∈ S.toSlab.columnPiece c r 0 1, y.2 ≤ z.2) ∨
        (e = 0 ∧ ∀ z ∈ S.toSlab.columnPiece c r 0 1, z.2 ≤ y.2) → y = p := by
    intro y hy hmin
    refine honly y hy (by_contra fun hreg => ?_)
    have hnhds : ∀ᶠ z in 𝓝[S.toSlab.carrier] y, z ∈ S.toSlab.columnPiece c r 0 1 := by
      have hyd : shadowPoint y ∈ Canon.openRoundDisc c r :=
        lt_of_le_of_ne (α := ℝ) hy.2.1 (hnorim y hy.1)
      have ho : IsOpen (Canon.openRoundDisc c r) := isOpen_lt (by fun_prop) continuous_const
      filter_upwards [mem_nhdsWithin_of_mem_nhds
        (hsc.continuousAt.preimage_mem_nhds (ho.mem_nhds hyd)), self_mem_nhdsWithin] with z hz hzS
      exact ⟨hzS, le_of_lt (α := ℝ) hz, hzS.2⟩
    rcases hmin with ⟨rfl, hmin⟩ | ⟨rfl, hmax⟩
    · refine not_isLocalMinOn_time hy.1 hreg (hy.2.2.1.lt_of_ne fun e' => ?_)
        (hnhds.mono fun z hz => hmin z hz)
      exact hempty y hy (by linarith)
    · refine not_isLocalMaxOn_time hy.1 hreg (hy.2.2.2.lt_of_ne fun e' => ?_)
        (hnhds.mono fun z hz => hmax z hz)
      exact hempty y hy (by linarith)
  have hbound : ∀ y ∈ S.toSlab.columnPiece c r 0 1, y.2 ∈ uIcc t₀ e := by
    intro y hy
    rcases he with rfl | rfl
    · obtain ⟨z, hz, hzmax⟩ := hpiece.exists_isMaxOn ⟨p, hp⟩ continuous_snd.continuousOn
      obtain rfl := hext z hz (.inr ⟨rfl, fun w hw => hzmax hw⟩)
      exact mem_uIcc.2 (.inr ⟨hy.2.2.1, hzmax hy⟩)
    · obtain ⟨z, hz, hzmin⟩ := hpiece.exists_isMinOn ⟨p, hp⟩ continuous_snd.continuousOn
      obtain rfl := hext z hz (.inl ⟨rfl, fun w hw => hzmin hw⟩)
      exact mem_uIcc.2 (.inl ⟨hzmin hy, hy.2.2.2⟩)
  have hrangeP : ∀ x ∈ P, x.2 ∈ uIcc t₀ e := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := hmemP.1 hx
    exact hbound y hy
  have honlyP : ∀ x ∈ P, x.2 = t₀ → x = (shadowPoint p, t₀) := fun x hx hxt => by
    obtain ⟨y, hy, rfl⟩ := hmemP.1 hx
    have hyt : y.2 = t₀ := hxt
    rw [hext y hy (he.elim
      (fun he => .inr ⟨he, fun z hz => hyt ▸ ?_⟩) fun he => .inl ⟨he, fun z hz => hyt ▸ ?_⟩)]
    all_goals
      have := hbound z hz
      rw [he, mem_uIcc] at this
      rcases this with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> linarith [ht₀.1, ht₀.2]
  refine ⟨hcompact, hmemP.2 ⟨p, hp, rfl⟩, ht₀, hrangeP, honlyP, ?_⟩
  -- times between that of the point and the end
  set a : ℕ → ℝ := fun k => t₀ + (e - t₀) / (k + 1)
  have ha0 : a 0 = e := by simp [a]
  have hane : e - t₀ ≠ 0 := by
    rcases he with rfl | rfl <;> linarith [ht₀.1, ht₀.2]
  have hamem : ∀ k, a k ∈ uIcc t₀ e ∧ a k ≠ t₀ := fun k => by
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    refine ⟨?_, fun h' => div_ne_zero hane hk.ne' (by simpa [a] using h')⟩
    have h₁ : (e - t₀) / (k + 1) = (e - t₀) * (1 / (k + 1)) := by ring
    have h₂ : (1 : ℝ) / (k + 1) ≤ 1 := (div_le_one hk).2 (by linarith [k.cast_nonneg (α := ℝ)])
    have h₃ : (0 : ℝ) ≤ 1 / (k + 1) := by positivity
    rw [mem_uIcc]
    simp only [a, h₁]
    rcases he with rfl | rfl
    · exact .inr ⟨by nlinarith [ht₀.1], by nlinarith [ht₀.1]⟩
    · exact .inl ⟨by nlinarith [ht₀.2], by nlinarith [ht₀.2]⟩
  -- a time on the side of the end is passed by the times
  have hreach : ∀ τ ∈ uIcc t₀ e, τ ≠ t₀ → ∃ k, |a k - t₀| < |τ - t₀| := fun τ _ hτ => by
    obtain ⟨k, hk⟩ := exists_nat_gt (|e - t₀| / |τ - t₀|)
    refine ⟨k, ?_⟩
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hτ' : 0 < |τ - t₀| := abs_pos.2 (sub_ne_zero.2 hτ)
    rw [show a k - t₀ = (e - t₀) / (k + 1) by simp [a], abs_div, abs_of_pos hk1,
      div_lt_iff₀ hk1]
    rw [div_lt_iff₀ hτ'] at hk
    nlinarith
  have hbetween : ∀ {τ k}, τ ∈ uIcc t₀ e → |a k - t₀| ≤ |τ - t₀| → τ ∈ uIcc (a k) e :=
    fun {τ k} hτ hk => by
      obtain ⟨hm, -⟩ := hamem k
      rw [mem_uIcc] at hτ hm ⊢
      rcases he with rfl | rfl
      · rcases hτ with hτ | hτ <;> rcases hm with hm | hm <;>
          first
          | linarith [ht₀.1]
          | (rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)] at hk
             exact .inr ⟨hτ.1, by linarith⟩)
      · rcases hτ with hτ | hτ <;> rcases hm with hm | hm <;>
          first
          | linarith [ht₀.2]
          | (rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at hk
             exact .inl ⟨by linarith, hτ.2⟩)
  have hstep : ∀ k, uIcc (a (k + 1)) e ⊆ uIcc t₀ e ∧
      (∀ τ ∈ uIcc (a (k + 1)) e, τ ≠ t₀) ∧ uIcc (a k) e ⊆ uIcc (a (k + 1)) e ∧
      ∀ τ ∈ uIcc (a (k + 1)) e, τ ∈ uIcc (a k) e ∨ τ ∈ uIcc (a (k + 1)) (a k) := fun k => by
    obtain ⟨hm, hne⟩ := hamem (k + 1)
    refine ⟨uIcc_subset_uIcc hm right_mem_uIcc, fun τ hτ => ?_, ?_,
      fun τ hτ => (uIcc_subset_uIcc_union_uIcc hτ).symm⟩
    · rw [mem_uIcc] at hτ hm
      intro h'
      subst h'
      rcases he with rfl | rfl <;> rcases hm with hm | hm <;> rcases hτ with hτ | hτ <;>
        first
        | linarith [ht₀.1, ht₀.2]
        | exact hne (by linarith)
    · refine uIcc_subset_uIcc (hbetween (hamem k).1 ?_) right_mem_uIcc
      simp only [a, add_sub_cancel_left, abs_div, abs_of_pos (show (0 : ℝ) < k + 1 by positivity),
        Nat.cast_add, Nat.cast_one, abs_of_pos (show (0 : ℝ) < k + 1 + 1 by positivity)]
      gcongr
      linarith
  have hgen : ∀ τ ∈ Icc (0 : ℝ) 1, τ ≠ t₀ → S.toSlab.IsGenericOver τ univ := fun τ hτ hne =>
    h.isGenericOver_disc hsub hcol hτ fun q hq hqt hqd => hne (hqt ▸
      congrArg Prod.snd (honly q ⟨hq.1, hqd, hqt.symm ▸ hτ⟩ hq))
  have he01 : e ∈ Icc (0 : ℝ) 1 := by rcases he with rfl | rfl <;> simp
  have h01 : uIcc t₀ e ⊆ Icc (0 : ℝ) 1 := uIcc_subset_Icc (Ioo_subset_Icc_self ht₀) he01
  -- a large disc
  obtain ⟨R, hR⟩ := ((S.toSlab.isCompact.image hsc).union
    (Canon.isCompact_roundDisc c r)).isBounded.subset_closedBall 0
  have hbig : ∀ x : ℝ × ℝ, x ∈ shadowPoint '' S.toSlab.carrier ∪ Canon.roundDisc c r →
      x ∈ Canon.openRoundDisc (0, 0) (2 * |R| + 1) := fun x hx => by
    have hn : ‖x‖ ≤ |R| := (mem_closedBall_zero_iff.1 (hR hx)).trans (le_abs_self R)
    obtain ⟨h1, h2⟩ := max_le_iff.1 (Prod.norm_def x ▸ hn)
    rw [Real.norm_eq_abs] at h1 h2
    have := pow_le_pow_left₀ (abs_nonneg _) h1 2
    have := pow_le_pow_left₀ (abs_nonneg _) h2 2
    show (x.1 - 0) ^ 2 + (x.2 - 0) ^ 2 < (2 * |R| + 1) ^ 2
    simp only [sub_zero, sq_abs] at *
    nlinarith [abs_nonneg R, sq_abs R]
  -- the maps between consecutive times
  have hmap : ∀ k, ∃ Φ : Trace.Space → Trace.Space, Continuous Φ ∧
      (∀ x, x.2 = a k → Φ x = x) ∧
      (∀ x ∈ P, x.2 ∈ uIcc (a (k + 1)) (a k) → Φ x ∈ P ∧ (Φ x).2 = a k) ∧
      (∀ x x', x.2 = x'.2 → Φ x = Φ x' → x = x') ∧
      ∀ τ ∈ uIcc (a (k + 1)) (a k), ∀ z, (z, a k) ∈ P →
        ∃ x ∈ P, x.2 = τ ∧ Φ x = (z, a k) := by
    intro k
    have hne : a (k + 1) ≠ a k := fun h' => by
      simp only [a, add_right_inj] at h'
      push_cast at h'
      field_simp at h'
      linarith
    have hlt : min (a (k + 1)) (a k) < max (a (k + 1)) (a k) := min_lt_max.2 hne
    obtain ⟨hs₁, hs₂, hs₃, -⟩ := hstep k
    have hI : Icc (min (a (k + 1)) (a k)) (max (a (k + 1)) (a k)) ⊆ uIcc (a (k + 1)) e :=
      uIcc_subset_uIcc left_mem_uIcc (hs₃ left_mem_uIcc)
    have hgen' : ∀ τ ∈ Icc (min (a (k + 1)) (a k)) (max (a (k + 1)) (a k)),
        S.toSlab.IsGenericOver τ univ := fun τ hτ => hgen τ (h01 (hs₁ (hI hτ))) (hs₂ τ (hI hτ))
    have hcol' := hcol.restrict (h01 (hs₁ (hI (left_mem_Icc.2 hlt.le)))).1 hlt
      (h01 (hs₁ (hI (right_mem_Icc.2 hlt.le)))).2 (hgen' _ (left_mem_Icc.2 hlt.le))
      (hgen' _ (right_mem_Icc.2 hlt.le))
    obtain ⟨M⟩ := hcol'.exists_motion (c₀ := (0, 0)) (ρ := 2 * |R| + 1)
      (fun q hq _ => hbig _ (.inl (mem_image_of_mem _ hq))) (fun x hx => hbig x (.inr hx))
    have hcarry : ∀ x ∈ P, x.2 ∈ uIcc (a (k + 1)) (a k) → ∀ σ ∈ uIcc (a (k + 1)) (a k),
        M.planeFlow (σ - x.2) x ∈ P := fun x hx ht σ hσ => by
      obtain ⟨y, hy, rfl⟩ := hmemP.1 hx
      obtain ⟨hy', hyt, -⟩ := M.orbit_mem hy.1 ht (.inr hgen') hσ
      refine hmemP.2 ⟨_, ⟨hy', ?_, hy'.2⟩, Prod.ext (M.shadowPoint_flow _ _) ?_⟩
      · rw [M.shadowPoint_flow, M.mem_roundDisc_iff]
        exact hy.2.1
      · rw [hyt, M.planeFlow_time]
        ring
    refine ⟨fun x => M.planeFlow (a k - x.2) x, M.continuous_planeFlow.comp
      ((continuous_const.sub continuous_snd).prodMk continuous_id), fun x hx => ?_,
      fun x hx ht => ⟨hcarry x hx ht _ right_mem_uIcc, by rw [M.planeFlow_time]; ring⟩,
      fun x x' ht he' => ?_, fun τ hτ z hz => ?_⟩
    · show M.planeFlow (a k - x.2) x = x
      rw [hx, sub_self, M.planeFlow_zero]
    · have := congrArg (M.planeFlow (-(a k - x.2))) he'
      simpa only [← ht, ← M.planeFlow_add, neg_add_cancel, M.planeFlow_zero] using this
    · refine ⟨_, hcarry _ hz right_mem_uIcc τ hτ, by rw [M.planeFlow_time]; ring, ?_⟩
      beta_reduce
      rw [← M.planeFlow_add, M.planeFlow_time,
        show a k - (a k + (τ - a k)) + (τ - a k) = 0 by ring, M.planeFlow_zero]
  choose Φ hΦc hΦid hΦmaps hΦinj hΦsurj using hmap
  let q : ℕ → Trace.Space → ℝ × ℝ := fun k => Nat.recOn k (fun x => x.1)
    fun k qk x => if x.2 ∈ uIcc (a k) e then qk x else qk (Φ k x)
  have hqsucc : ∀ k x, q (k + 1) x = if x.2 ∈ uIcc (a k) e then q k x else q k (Φ k x) :=
    fun _ _ => rfl
  have hclosedQ : ∀ u v, IsClosed (P ∩ {x | x.2 ∈ uIcc u v}) := fun u v =>
    hcompact.isClosed.inter (isClosed_Icc.preimage continuous_snd)
  have key : ∀ k, ContinuousOn (q k) (P ∩ {x | x.2 ∈ uIcc (a k) e}) ∧
      (∀ x ∈ P, x.2 ∈ uIcc (a k) e → (q k x, e) ∈ P) ∧
      (∀ x ∈ P, ∀ x' ∈ P, x.2 ∈ uIcc (a k) e → x.2 = x'.2 → q k x = q k x' → x = x') ∧
      (∀ τ ∈ uIcc (a k) e, ∀ z, (z, e) ∈ P → ∃ x ∈ P, x.2 = τ ∧ q k x = z) ∧
      ∀ x, x.2 = e → q k x = x.1 := by
    intro k
    induction k with
    | zero =>
      simp only [ha0, uIcc_self, mem_singleton_iff]
      exact ⟨continuous_fst.continuousOn, fun x hx ht => by rwa [← ht],
        fun x _ x' _ _ ht hq => Prod.ext hq ht,
        fun τ hτ z hz => ⟨(z, e), hz, hτ.symm, rfl⟩, fun _ _ => rfl⟩
    | succ k ih =>
      obtain ⟨hc, hm, hi, hs, hid⟩ := ih
      obtain ⟨hs₁, hs₂, hs₃, hs₄⟩ := hstep k
      have hnew : ∀ x ∈ P, x.2 ∈ uIcc (a (k + 1)) (a k) → q (k + 1) x = q k (Φ k x) :=
        fun x _ ht => by
          rw [hqsucc]
          split_ifs with hold
          · have : x.2 = a k := by
              have hkm : a k ∈ uIcc (a (k + 1)) e := hs₃ left_mem_uIcc
              rw [mem_uIcc] at ht hold hkm
              rcases ht with ht | ht <;> rcases hold with hold | hold <;>
                  rcases hkm with h' | h' <;>
                linarith
            rw [hΦid k x this]
          · rfl
      refine ⟨?_, fun x hx ht => ?_, fun x hx x' hx' ht htt hq => ?_, fun τ hτ z hz => ?_,
        fun x hx => by rw [hqsucc, if_pos (hx ▸ right_mem_uIcc), hid x hx]⟩
      · have h₁ : ContinuousOn (q (k + 1)) (P ∩ {x | x.2 ∈ uIcc (a k) e}) :=
          hc.congr fun x hx => by rw [hqsucc, if_pos (show x.2 ∈ uIcc (a k) e from hx.2)]
        have hto : MapsTo (Φ k) (P ∩ {x | x.2 ∈ uIcc (a (k + 1)) (a k)})
            (P ∩ {x | x.2 ∈ uIcc (a k) e}) := fun x hx => by
          obtain ⟨g₁, g₂⟩ := hΦmaps k x hx.1 hx.2
          exact ⟨g₁, by simp [g₂]⟩
        have h₂ : ContinuousOn (q (k + 1)) (P ∩ {x | x.2 ∈ uIcc (a (k + 1)) (a k)}) :=
          (hc.comp (hΦc k).continuousOn hto).congr fun x hx => hnew x hx.1 hx.2
        refine (h₁.union_of_isClosed h₂ (hclosedQ _ _) (hclosedQ _ _)).mono ?_
        rintro x ⟨hx, ht⟩
        exact (hs₄ _ ht).imp (fun h' => ⟨hx, h'⟩) fun h' => ⟨hx, h'⟩
      · rcases hs₄ _ ht with ht | ht
        · rw [hqsucc, if_pos ht]
          exact hm x hx ht
        · obtain ⟨h₁, h₂⟩ := hΦmaps k x hx ht
          rw [hnew x hx ht]
          exact hm _ h₁ (h₂.symm ▸ left_mem_uIcc)
      · rcases hs₄ _ ht with ht | ht
        · rw [hqsucc, hqsucc, if_pos ht, if_pos (htt ▸ ht)] at hq
          exact hi x hx x' hx' ht htt hq
        · obtain ⟨h₁, h₂⟩ := hΦmaps k x hx ht
          obtain ⟨h₁', h₂'⟩ := hΦmaps k x' hx' (htt ▸ ht)
          rw [hnew x hx ht, hnew x' hx' (htt ▸ ht)] at hq
          exact hΦinj k x x' htt
            (hi _ h₁ _ h₁' (h₂.symm ▸ left_mem_uIcc) (h₂.trans h₂'.symm) hq)
      · rcases hs₄ _ hτ with hτ | hτ
        · obtain ⟨x, hx, ht, hq⟩ := hs τ hτ z hz
          exact ⟨x, hx, ht, by rw [hqsucc, if_pos (ht ▸ hτ), hq]⟩
        · obtain ⟨y, hy, hyt, hq⟩ := hs (a k) left_mem_uIcc z hz
          obtain ⟨x, hx, ht, hΦx⟩ := hΦsurj k τ hτ y.1 (hyt ▸ hy)
          refine ⟨x, hx, ht, ?_⟩
          rw [hnew x hx (ht ▸ hτ), hΦx, ← hyt]
          exact hq
  have hmono : ∀ {j k}, j ≤ k → ∀ x, x.2 ∈ uIcc (a j) e →
      q k x = q j x ∧ x.2 ∈ uIcc (a k) e := fun {j k} hjk => by
    induction k, hjk using Nat.le_induction with
    | base => exact fun x hx => ⟨rfl, hx⟩
    | succ k _ ih =>
      intro x hx
      obtain ⟨h₁, h₂⟩ := ih x hx
      exact ⟨by rw [hqsucc, if_pos h₂, h₁], (hstep k).2.2.1 h₂⟩
  let qf : Trace.Space → ℝ × ℝ := fun x =>
    if hx : ∃ k, x.2 ∈ uIcc (a k) e then q (Nat.find hx) x else x.1
  have hqf : ∀ {k x}, x.2 ∈ uIcc (a k) e → qf x = q k x := fun {k x} hx => by
    simp only [qf, dif_pos (show ∃ k, x.2 ∈ uIcc (a k) e from ⟨k, hx⟩)]
    exact ((hmono (Nat.find_min' _ hx) x
        (Nat.find_spec (⟨k, hx⟩ : ∃ j, x.2 ∈ uIcc (a j) e))).1).symm
  have hcov : ∀ x ∈ P, x ≠ (shadowPoint p, t₀) → ∃ k, |a k - t₀| < |x.2 - t₀| :=
    fun x hx hne => hreach _ (hrangeP x hx) fun h' => hne (honlyP x hx h')
  refine ⟨qf, fun x hx => ?_, fun x hx ht => ?_, fun x hx hne => ?_,
    fun x hx x' hx' hne hne' ht hq => ?_, fun τ hτ hne z hz => ?_⟩
  · obtain ⟨k, hk⟩ := hcov x hx.1 hx.2
    have hnear : {y : Trace.Space | |a k - t₀| < |y.2 - t₀|} ∈ 𝓝 x :=
      (isOpen_lt continuous_const (continuous_snd.sub continuous_const).abs).mem_nhds hk
    refine ContinuousWithinAt.mono_of_mem_nhdsWithin
      ((((key k).1.congr fun y hy => hqf hy.2) x ⟨hx.1, hbetween (hrangeP x hx.1) hk.le⟩)) ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds hnear, self_mem_nhdsWithin] with y hy hyP
    exact ⟨hyP.1, hbetween (hrangeP y hyP.1) (le_of_lt hy)⟩
  · have hk : x.2 ∈ uIcc (a 0) e := by rw [ht]; exact right_mem_uIcc
    rw [hqf hk]
    exact (key 0).2.2.2.2 x ht
  · obtain ⟨k, hk⟩ := hcov x hx hne
    have hk' := hbetween (hrangeP x hx) hk.le
    rw [hqf hk']
    exact (key k).2.1 x hx hk'
  · obtain ⟨k, hk⟩ := hcov x hx hne
    have hk' := hbetween (hrangeP x hx) hk.le
    rw [hqf hk', hqf (k := k) (ht ▸ hk')] at hq
    exact (key k).2.2.1 x hx x' hx' hk' ht hq
  · obtain ⟨k, hk⟩ := hreach τ hτ hne
    obtain ⟨x, hx, ht, hq⟩ := (key k).2.2.2.1 τ (hbetween hτ hk.le) z hz
    exact ⟨x, hx, ht, by rw [hqf (ht ▸ hbetween hτ hk.le), hq]⟩

end FloerLinks.EventValues

end
