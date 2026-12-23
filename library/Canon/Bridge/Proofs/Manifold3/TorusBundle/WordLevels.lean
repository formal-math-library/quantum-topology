import Canon.Other.Proofs.Lemmas.Braid.SeifertModel.ClosureOn
import Canon.Other.Proofs.Lemmas.Braid.StrandSystem.Labels

/-!
# Strand systems read off in words with levels

A pure strand system which between chosen times has the levels of words, the strands in front at
the higher level, and at these times the orders which the words leave, is a closure of the braid of
the words on the circles of its points.

## Main results

* `Canon.StrandSystem.isIsotopicMatching_of_hasLevels`: equal levels and orders give isotopic
  links, the component through each point kept.
* `Canon.StrandSystem.range_curve_componentOf`: the components of a pure system.
* `Canon.StrandSystem.isClosureOn_of_words`: the criterion.
-/

noncomputable section

open Set Function

namespace Canon.StrandSystem

variable {n : ℕ}

/-- Two systems are joined when the segments between them keep the points apart. -/
private theorem isIsotopicMatching_of_segments (P Q : StrandSystem n) (hperm : Q.perm = P.perm)
    (h : ∀ t p q, p ≠ q → ∀ u ∈ Icc (0 : ℝ) 1,
      (1 - u) • (P.point p t - P.point q t) + u • (Q.point p t - Q.point q t) ≠ 0) :
    P.toLink.IsIsotopicMatching Q.toLink P.componentOf Q.componentOf := by
  refine isIsotopicMatching_of_family
    (H := fun u p t => (1 - u) • P.point p t + u • Q.point p t)
    (fun p => ?_) (fun u _ p t => ?_) (fun u hu t p q e => ?_) (fun p t => by simp)
    (fun p t => by simp) hperm
  · exact ((contDiff_const.sub contDiff_fst).smul ((P.contDiff p).comp contDiff_snd)).add
      (contDiff_fst.smul ((Q.contDiff p).comp contDiff_snd))
  · simp only [P.point_add_one, Q.point_add_one, hperm]
  · by_contra hne
    refine h t p q hne u hu ?_
    simp only [smul_sub]
    linear_combination (norm := module) e

private theorem forall_int {σ : Equiv.Perm (Fin n)} {Z : Fin n → ℝ → ℝ}
    (hZ : ∀ p t, Z p (t + 1) = Z (σ p) t) (t : ℝ) (k : ℤ) (p : Fin n) :
    Z p (t + k) = Z ((σ ^ k) p) t := by
  induction k using Int.induction_on generalizing p with
  | zero => simp
  | succ k ih =>
    push_cast at ih ⊢
    rw [← add_assoc, hZ, ih, zpow_add_one, Equiv.Perm.mul_apply]
  | pred k ih =>
    push_cast at ih ⊢
    have h' := hZ (σ.symm p) (t + (-(k : ℝ) - 1))
    rw [show t + (-(k : ℝ) - 1) + 1 = t + -(k : ℝ) by ring, Equiv.apply_symm_apply, ih] at h'
    rw [← h', zpow_sub_one, Equiv.Perm.mul_apply]
    rfl

variable {m : ℕ} {τ σ : Fin (m + 1) → ℝ} {h : Fin m → Fin n → ℝ}

/-- Systems with the same levels and the same orders at the same times have isotopic links, the
component through each point kept. -/
private theorem isIsotopicMatching_of_hasLevels_eq_times (P Q : StrandSystem n)
    (hperm : Q.perm = P.perm) (hτ : StrictMono τ) (h0 : τ 0 = 0) (h1 : τ (Fin.last m) = 1)
    (hh : ∀ k, Injective (h k)) (hP : P.HasLevels τ h) (hQ : Q.HasLevels τ h)
    (hord : ∀ i p q, (P.point p (τ i)).1 < (P.point q (τ i)).1 →
      (Q.point p (τ i)).1 < (Q.point q (τ i)).1) :
    P.toLink.IsIsotopicMatching Q.toLink P.componentOf Q.componentOf := by
  obtain ⟨Z, hZ, hZ1, hZk⟩ := exists_levels P.perm hτ h0 h1 h
  have hZint := forall_int hZ1
  have key : ∀ R : StrandSystem n, R.perm = P.perm → R.HasLevels τ h → ∀ t p q, p ≠ q →
      (R.point p t).1 = (R.point q t).1 →
        0 < ((R.point p t).2 - (R.point q t).2) * (Z p t - Z q t) := by
    intro R hR hl
    refine forall_of_unit (σ := P.perm) (fun t k p q hpq e => ?_) fun t ht p q hpq e => ?_
    · rw [R.point_add_intCast, R.point_add_intCast, hR] at e
      simpa only [R.point_add_intCast, hZint, hR] using hpq e
    · obtain ⟨k, hk⟩ := exists_interval (by rwa [h0, h1] : t ∈ Ico (τ 0) (τ (Fin.last m)))
      rcases hk.1.eq_or_lt with rfl | hlt
      · exact absurd (hl.1 _ e) hpq
      obtain ⟨c, hc, hcZ⟩ := hZk k t ⟨hlt, hk.2⟩
      have := mul_pos hc (hl.2 k t ⟨hlt, hk.2⟩ p q hpq e)
      rw [hcZ, hcZ]
      linarith
  -- the systems with the levels for heights
  let lift : ∀ R : StrandSystem n, R.perm = P.perm → R.HasLevels τ h → StrandSystem n :=
    fun R hR hl =>
    { perm := R.perm
      point := fun p t => ((R.point p t).1, Z p t)
      contDiff := fun p => (R.contDiff p).fst.prodMk (hZ p)
      point_add_one := fun p t => by simp [R.point_add_one, hZ1, hR]
      injective := fun t p q e => by
        simp only [Prod.mk.injEq] at e
        by_contra hne
        simpa [e.2] using key R hR hl t p q hne e.1 }
  have hside : ∀ (R : StrandSystem n) (hR : R.perm = P.perm) (hl : R.HasLevels τ h),
      R.toLink.IsIsotopicMatching (lift R hR hl).toLink R.componentOf
        (lift R hR hl).componentOf := fun R hR hl =>
    isIsotopicMatching_of_segments R (lift R hR hl) rfl fun t p q hne u hu e => by
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
      simp [lift] at e1 e2
      exact segment_ne_zero (key R hR hl t p q hne (by linarith)) hu e2
  refine (hside P rfl hP).trans ((isIsotopicMatching_of_segments _ _
    (show (lift Q hperm hQ).perm = (lift P rfl hP).perm from hperm) ?_).trans
      (hside Q hperm hQ).symm)
  intro t p q hne u hu e
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
  simp [lift] at e1 e2
  have eZ : Z p t = Z q t := by linarith
  refine segment_ne_zero ?_ hu e1
  refine forall_of_unit (σ := P.perm) (F := fun t p q => Z p t = Z q t →
    0 < ((P.point p t).1 - (P.point q t).1) * ((Q.point p t).1 - (Q.point q t).1))
    (fun t k p q hpq eq => ?_) (fun t ht p q hpq eq => ?_) t p q hne eZ
  · rw [hZint, hZint] at eq
    rw [P.point_add_intCast, P.point_add_intCast, Q.point_add_intCast, Q.point_add_intCast, hperm]
    exact hpq eq
  · obtain ⟨k, hk⟩ := exists_interval (by rwa [h0, h1] : t ∈ Ico (τ 0) (τ (Fin.last m)))
    rcases hk.1.eq_or_lt with rfl | hlt
    · rcases lt_or_gt_of_ne ((hP.1 k.castSucc).ne hpq) with hl | hl
      · exact mul_pos_of_neg_of_neg (sub_neg.2 hl) (sub_neg.2 (hord _ _ _ hl))
      · exact mul_pos (sub_pos.2 hl) (sub_pos.2 (hord _ _ _ hl))
    obtain ⟨c, hc, hcZ⟩ := hZk k t ⟨hlt, hk.2⟩
    rw [hcZ, hcZ] at eq
    exact absurd (hh k (mul_left_cancel₀ hc.ne' eq)) hpq

/-- Systems with the same levels and the same orders at corresponding times have isotopic links,
the component through each point kept. -/
theorem isIsotopicMatching_of_hasLevels (P Q : StrandSystem n) (hperm : Q.perm = P.perm)
    (hτ : StrictMono τ) (hσ : StrictMono σ) (hτ0 : τ 0 = 0) (hτ1 : τ (Fin.last m) = 1)
    (hσ0 : σ 0 = 0) (hσ1 : σ (Fin.last m) = 1) (hh : ∀ k, Injective (h k))
    (hP : P.HasLevels τ h) (hQ : Q.HasLevels σ h)
    (hord : ∀ i p q, (P.point p (τ i)).1 < (P.point q (τ i)).1 →
      (Q.point p (σ i)).1 < (Q.point q (σ i)).1) :
    P.toLink.IsIsotopicMatching Q.toLink P.componentOf Q.componentOf := by
  obtain ⟨g, hg, hg1, hgτ, hgk⟩ := exists_timeChange hτ hσ hτ0 hτ1 hσ0 hσ1
  let R : StrandSystem n :=
    { perm := Q.perm
      point := fun p t => Q.point p (g t)
      contDiff := fun p => (Q.contDiff p).comp hg
      point_add_one := fun p t => by simp [hg1, Q.point_add_one]
      injective := fun t => Q.injective _ }
  refine (isIsotopicMatching_of_hasLevels_eq_times P R hperm hτ hτ0 hτ1 hh hP
    ⟨fun i => ?_, fun k t ht => hQ.2 k _ (hgk k t ht)⟩ fun i p q hlt => ?_).trans
    (isIsotopicMatching_of_family (P := Q) (Q := R)
      (H := fun u p t => Q.point p ((1 - u) * t + u * g t))
      (fun p => (Q.contDiff p).comp (by fun_prop))
      (fun u _ p t => by
        rw [hg1, show (1 - u) * (t + 1) + u * (g t + 1) = (1 - u) * t + u * g t + 1 by ring,
          Q.point_add_one])
      (fun u _ t => Q.injective _) (fun p t => by simp) (fun p t => by simp [R]) rfl).symm
  · show Injective fun p => (Q.point p (g (τ i))).1
    rw [hgτ]
    exact hQ.1 i
  · show (Q.point p (g (τ i))).1 < (Q.point q (g (τ i))).1
    rw [hgτ]
    exact hord i p q hlt

/-- In a pure system the component through a point is swept out by it. -/
theorem range_curve_componentOf (P : StrandSystem n) (hperm : P.perm = 1) (p : Fin n) :
    range (P.toLink.curve (P.componentOf p)) = range fun t => sweep t (P.point p t) := by
  set d : P.Component := Quotient.mk _ p
  have hout : d.out = p := by
    obtain ⟨i, hi⟩ : P.perm.SameCycle d.out p := Quotient.exact (Quotient.out_eq d)
    simpa [hperm] using hi
  show range (P.toLink.curve (P.componentEquiv d)) = _
  rw [P.curve_componentEquiv]
  have h1 : P.turnCount d = 1 := by
    rw [turnCount, minimalPeriod_eq_one_iff_isFixedPt]
    show P.perm d.out = d.out
    simp [hperm]
  exact congrArg range (funext fun t => by simp [sweptCurve, h1, hout])

/-- A pure system is a closure, on the circles of its points, of the product of words whose levels
and orders it has between and at chosen times, the rank of a strand lower in front. -/
theorem isClosureOn_of_words (P : StrandSystem n) (hperm : P.perm = 1) (hτ : StrictMono τ)
    (hτ0 : τ 0 = 0) (hτ1 : τ (Fin.last m) = 1) (B : Fin m → BraidWord n)
    (hne : ∀ k, B k ≠ []) (ρ : Fin m → Fin n → ℤ) (hρ : ∀ k, Injective (ρ k))
    (hB : ∀ k, BraidWord.FrontOrdered (B k) (ρ k)) (r : Fin (m + 1) → Equiv.Perm (Fin n))
    (hr0 : r 0 = 1)
    (hstep : ∀ k, r k.succ = (BraidGroup.toPerm (BraidGroup.ofWord (B k)))⁻¹ * r k.castSucc)
    (hord : ∀ i p q, r i p < r i q → (P.point p (τ i)).1 < (P.point q (τ i)).1)
    (hlev : ∀ k, ∀ t ∈ Ioo (τ k.castSucc) (τ k.succ), ∀ p q, p ≠ q →
      (P.point p t).1 = (P.point q t).1 →
        0 < ((P.point p t).2 - (P.point q t).2) *
          ((ρ k (r k.castSucc q) : ℝ) - ρ k (r k.castSucc p))) :
    (BraidGroup.ofWord (List.ofFn B).flatten).IsClosureOn fun p =>
      range fun t => sweep t (P.point p t) := by
  set w : BraidWord n := (List.ofFn B).flatten with hw
  let pre : ℕ → BraidWord n := fun i => ((List.ofFn B).take i).flatten
  have hsplit : ∀ i, w = pre i ++ ((List.ofFn B).drop i).flatten := fun i => by
    rw [← List.flatten_append, List.take_append_drop]
  have hpreS : ∀ k : Fin m, pre ((k : ℕ) + 1) = pre k ++ B k := fun k => by
    simp [pre, List.take_add_one]
  have hlast : pre m = w := by simp [pre, hw, List.take_of_length_le]
  have htake : ∀ i, w.take (pre i).length = pre i := fun i => by
    conv_lhs => arg 2; rw [hsplit i]
    rw [List.take_left]
  have hpos : ∀ i : Fin (m + 1), (BraidWord.track (pre i)).perm = r i := by
    intro i
    induction i using Fin.induction with
    | zero => simp [pre, hr0, BraidWord.track]
    | succ k ih =>
      rw [Fin.val_succ, hpreS, BraidWord.track_append_perm, ← Fin.val_castSucc k, ih, hstep]
      rfl
  -- the two systems have the orders of the identity at the start and at the end
  have hrlast : r (Fin.last m) = 1 := by
    have hmono : StrictMono (r (Fin.last m)).symm := fun a b hab => by
      by_contra hle
      have h1 := hord (Fin.last m) _ _ (show r (Fin.last m) ((r (Fin.last m)).symm a) <
        r (Fin.last m) ((r (Fin.last m)).symm b) by simpa using hab)
      rcases (not_lt.1 hle).eq_or_lt with e | hlt
      · exact hab.ne ((r (Fin.last m)).symm.injective e.symm)
      · have h2 := hord 0 _ _ (by rw [hr0]; exact hlt)
        rw [hτ1] at h1
        have e : ∀ a, P.point a 1 = P.point a 0 := fun a => by
          simpa [hperm] using P.point_add_one a 0
        rw [hτ0, ← e, ← e] at h2
        exact lt_asymm h1 h2
    exact Equiv.ext fun a => by
      have := congrFun ((hmono.range_inj strictMono_id).1
        (by rw [range_id]; exact (r (Fin.last m)).symm.surjective.range_eq)) (r (Fin.last m) a)
      simpa using this.symm
  have hQperm : w.closedSystem.perm = P.perm := by
    rw [hperm, ← hrlast, ← hpos (Fin.last m), Fin.val_last, hlast]
    rfl
  -- the times
  set L : ℝ := (w.length : ℝ) + 1 with hL
  have hL0 : 0 < L := w.succ_length_pos
  let σ : Fin (m + 1) → ℝ := fun i =>
    if i = Fin.last m then 1 else ((pre i).length : ℝ) / L
  have hlen : ∀ k : Fin m, (pre k).length < (pre ((k : ℕ) + 1)).length := fun k => by
    rw [hpreS, List.length_append]
    have := List.length_pos_of_ne_nil (hne k)
    omega
  have hσs : StrictMono σ := Fin.strictMono_iff_lt_succ.2 fun k => by
    have hk : k.castSucc ≠ Fin.last m := (Fin.castSucc_lt_last k).ne
    simp only [σ, if_neg hk, Fin.val_castSucc, Fin.val_succ]
    split_ifs
    · rw [div_lt_one hL0]
      have : ((pre k).length : ℝ) ≤ w.length := by
        exact_mod_cast (by rw [hsplit k, List.length_append]; exact Nat.le_add_right _ _ :
          (pre k).length ≤ w.length)
      linarith
    · exact div_lt_div_of_pos_right (by exact_mod_cast hlen k) hL0
  have hσ0 : σ 0 = 0 := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact absurd (hτ1.symm.trans hτ0) one_ne_zero
    · simp [σ, Fin.ext_iff, hm.ne, pre]
  have hσ1 : σ (Fin.last m) = 1 := by simp [σ]
  have hσmem : ∀ i, σ i ∈ Icc (0 : ℝ) 1 := fun i =>
    ⟨hσ0 ▸ hσs.monotone (Fin.zero_le i), hσ1 ▸ hσs.monotone (Fin.le_last i)⟩
  have hQx : ∀ i p, w.closedSystem.point p (σ i) = base (r i p) := fun i p => by
    rcases eq_or_ne i (Fin.last m) with rfl | hi
    · rw [hσ1, hrlast, ← zero_add (1 : ℝ), w.closedSystem.point_add_one, hQperm, hperm,
        BraidWord.closedSystem_point w _ (by simp), zero_mul]
      exact (BraidWord.track w).before _ _ le_rfl
    · rw [BraidWord.closedSystem_point w _ (hσmem i)]
      simp only [σ, if_neg hi, ← hL, div_mul_cancel₀ _ hL0.ne']
      rw [BraidWord.track_point_natCast w (by
        rw [hsplit i, List.length_append]; exact Nat.le_add_right _ _), htake, hpos]
  have hQlev : w.closedSystem.HasLevels σ fun k p => -(ρ k (r k.castSucc p) : ℝ) := by
    refine ⟨fun i p q e => ?_, fun k t ht p q hpq e => ?_⟩
    · simp only [hQx] at e
      exact (r i).injective (Fin.ext (by simpa [base] using e))
    · have htm : t ∈ Icc (0 : ℝ) 1 :=
        ⟨(hσmem _).1.trans ht.1.le, ht.2.le.trans (hσmem _).2⟩
      have hlo : ((pre k).length : ℝ) < t * L := by
        have h1 := ht.1
        simp only [σ, if_neg (Fin.castSucc_lt_last k).ne, Fin.val_castSucc,
          div_lt_iff₀ hL0] at h1
        exact h1
      set suf := ((List.ofFn B).drop ((k : ℕ) + 1)).flatten with hsuf
      have hw' : w = pre k ++ (B k ++ suf) := by
        rw [← List.append_assoc, ← hpreS]
        exact hsplit _
      have hpt : ∀ x, w.closedSystem.point x t =
          (BraidWord.track (B k)).point (r k.castSucc x) (t * L - (pre k).length) := fun x => by
        rw [BraidWord.closedSystem_point w _ htm, ← hL]
        conv_lhs => rw [hw', BraidWord.track_append_point]
        rw [Track.appendAt_point_of_ge _ _ (d := ((pre k).length : ℝ)) le_rfl hlo.le, ← Fin.val_castSucc k, hpos,
          Fin.val_castSucc]
        rcases eq_or_ne k.succ (Fin.last m) with e' | e'
        · have hk : (k : ℕ) + 1 = m := by simpa [Fin.ext_iff] using e'
          rw [show suf = [] by simp [suf, hk, List.drop_of_length_le], List.append_nil]
        · rw [BraidWord.track_append_point,
            Track.appendAt_point_of_le _ _ (d := ((B k).length : ℝ)) le_rfl]
          have h2 := ht.2
          simp only [σ, if_neg e', Fin.val_succ, lt_div_iff₀ hL0, hpreS, List.length_append]
            at h2
          push_cast at h2
          linarith
      simp only [hpt] at e ⊢
      have := (hB k).depth (p := r k.castSucc p) (q := r k.castSucc q)
        (u := t * L - (pre k).length) (by simpa [BraidWord.track] using e)
        ((r k.castSucc).injective.ne hpq)
      simp only [BraidWord.track]
      linarith
  obtain ⟨e, ψ, c, hc, he⟩ := isIsotopicMatching_of_hasLevels P w.closedSystem hQperm hτ hσs hτ0
    hτ1 hσ0 hσ1 (h := fun k p => -(ρ k (r k.castSucc p) : ℝ))
    (fun k p q e => (r k.castSucc).injective (hρ k (by simpa using e)))
    ⟨fun i p q e => by
      rcases lt_trichotomy (r i p) (r i q) with h' | h' | h'
      · exact absurd e (hord i p q h').ne
      · exact (r i).injective h'
      · exact absurd e.symm (hord i q p h').ne,
      fun k t ht p q hpq e => by simpa [neg_add_eq_sub] using hlev k t ht p q hpq e⟩ hQlev
    fun i p q hlt => by
      rw [hQx, hQx]
      rcases lt_trichotomy (r i p) (r i q) with h' | h' | h'
      · simpa [base] using h'
      · exact absurd hlt (by simp [(r i).injective h'])
      · exact absurd hlt (hord i q p h').not_gt
  obtain ⟨hg, hlab⟩ := w.exists_isLabelledClosure_closedLink
  have hbij : Bijective w.componentAt := by
    refine ⟨fun p q e => ?_, w.componentAt_surjective⟩
    have h1 := (w.componentAt_eq_iff p q).1 e
    have h2 : BraidGroup.toPerm (BraidGroup.ofWord w) = 1 := inv_eq_one.1 (hQperm.trans hperm)
    rw [h2] at h1
    exact Equiv.Perm.sameCycle_one.1 h1
  refine (BraidGroup.IsClosureOn.map ⟨_, _, hlab, hbij, fun p => rfl⟩ ψ.symm).congr fun p => ?_
  rw [← range_curve_componentOf P hperm p]
  show ψ.symm.toFun 1 '' range (w.closedLink.curve (w.componentAt p)) = _
  rw [show w.componentAt p = e (P.componentOf p) from (he p).symm, ← range_comp]
  refine Subset.antisymm (range_subset_iff.2 fun s => ⟨(c (P.componentOf p)).symm.toFun s, ?_⟩)
    (range_subset_iff.2 fun s => ⟨(c (P.componentOf p)).toFun s, ?_⟩)
  · show P.toLink.curve (P.componentOf p) _ = ψ.symm.toFun 1 _
    have := hc (P.componentOf p) ((c (P.componentOf p)).symm.toFun s)
    rw [show (c (P.componentOf p)).toFun ((c (P.componentOf p)).symm.toFun s) = s from
      (c (P.componentOf p)).toFun_symm s] at this
    erw [← this]
    exact (ψ.left_inv 1 _).symm
  · show ψ.symm.toFun 1 (w.closedLink.curve (e (P.componentOf p)) _) = _
    erw [← hc (P.componentOf p) s]
    exact ψ.left_inv 1 _

end Canon.StrandSystem

end
