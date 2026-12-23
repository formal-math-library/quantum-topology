import Canon.Other.Proofs.Lemmas.Braid.StrandSystem.Words

/-!
# Tracks deformed into one another

One track deforms to another when a smooth family of motions of distinct points, resting outside
some interval of time, leads from the first to the second. Deformations may be run one after the
other, respect the concatenation and the rescaling of tracks, and give isotopic closures.

## Main definitions

* `Canon.StrandSystem.Track.Deforms`: one track deforms to another.

## Main results

* `Canon.StrandSystem.Track.Deforms.appendAt`: concatenation respects deformations.
* `Canon.StrandSystem.Track.deforms_of_isDepthOrdered`: tracks with one order in depth.
* `Canon.StrandSystem.Track.Deforms.isIsotopicMatching_close`: closures.
-/

noncomputable section

open Set Function
open scoped ContDiff
open Real (smoothTransition)

namespace Canon.StrandSystem.Track

variable {n : ℕ} {T T' S S' U : Track n}

/-- A smooth family of motions of distinct points with fixed rest outside some interval of time
leads from `T` to `S`. -/
def Deforms (T S : Track n) : Prop :=
  T.perm = S.perm ∧ ∃ (E : ℝ) (H : ℝ → Fin n → ℝ → ℝ × ℝ),
    (∀ p, ContDiff ℝ ∞ fun x : ℝ × ℝ => H x.1 p x.2) ∧
    (∀ u p t, t ≤ 0 → H u p t = base p) ∧
    (∀ u p t, E ≤ t → H u p t = base (T.perm p)) ∧
    (∀ u t, Injective fun p => H u p t) ∧
    (∀ p t, H 0 p t = T.point p t) ∧ ∀ p t, H 1 p t = S.point p t

lemma smoothTransition_mem (u : ℝ) : smoothTransition u ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg u, smoothTransition.le_one u⟩

/-- A family with the parameter between `0` and `1` is a deformation. -/
theorem deforms_of_family (hperm : T.perm = S.perm) (E : ℝ) (H : ℝ → Fin n → ℝ → ℝ × ℝ)
    (hH : ∀ p, ContDiff ℝ ∞ fun x : ℝ × ℝ => H x.1 p x.2)
    (hb : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p t, t ≤ 0 → H u p t = base p)
    (ha : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p t, E ≤ t → H u p t = base (T.perm p))
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, Injective fun p => H u p t)
    (h₀ : ∀ p t, H 0 p t = T.point p t) (h₁ : ∀ p t, H 1 p t = S.point p t) : T.Deforms S :=
  ⟨hperm, E, fun u => H (smoothTransition u),
    fun p => (hH p).comp ((smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd),
    fun u => hb _ (smoothTransition_mem u), fun u => ha _ (smoothTransition_mem u),
    fun u => hinj _ (smoothTransition_mem u),
    fun p t => by simp [smoothTransition.zero, h₀],
    fun p t => by simp [smoothTransition.one, h₁]⟩

/-- Tracks with the same points deform to one another. -/
theorem deforms_of_point_eq (hperm : T.perm = S.perm) (h : ∀ p t, S.point p t = T.point p t) :
    T.Deforms S :=
  deforms_of_family hperm T.len (fun _ => T.point) (fun p => (T.contDiff p).comp contDiff_snd)
    (fun _ _ => T.before) (fun _ _ => T.after) (fun _ _ => T.injective) (fun _ _ => rfl)
    fun p t => (h p t).symm

/-- Deformations may be run backwards. -/
theorem Deforms.symm (h : T.Deforms S) : S.Deforms T := by
  obtain ⟨hp, E, H, hH, hb, ha, hi, h₀, h₁⟩ := h
  exact ⟨hp.symm, E, fun u => H (1 - u),
    fun p => (hH p).comp (((contDiff_const (c := (1 : ℝ))).sub contDiff_fst).prodMk contDiff_snd),
    fun u => hb _, fun u p t ht => hp ▸ ha _ p t ht, fun u => hi _,
    fun p t => by simp [h₁], fun p t => by simp [h₀]⟩

/-- Deformations may be run one after the other. -/
theorem Deforms.trans (h : T.Deforms S) (h' : S.Deforms U) : T.Deforms U := by
  obtain ⟨hp, E, H, hH, hb, ha, hi, h₀, h₁⟩ := h
  obtain ⟨hp', E', H', hH', hb', ha', hi', h₀', h₁'⟩ := h'
  refine ⟨hp.trans hp', max E E', fun u p t => H (smoothTransition (2 * u)) p t +
    H' (smoothTransition (2 * u - 1)) p t - S.point p t, fun p => ?_, fun u p t ht => ?_,
    fun u p t ht => ?_, fun u t => ?_, fun p t => ?_, fun p t => ?_⟩
  · exact (((hH p).comp ((smoothTransition.contDiff.comp (contDiff_const.mul contDiff_fst)).prodMk
      contDiff_snd)).add ((hH' p).comp ((smoothTransition.contDiff.comp
        ((contDiff_const.mul contDiff_fst).sub contDiff_const)).prodMk contDiff_snd))).sub
      ((S.contDiff p).comp contDiff_snd)
  · simp [hb _ p t ht, hb' _ p t ht, S.before p t ht]
  · simp [ha _ p t ((le_max_left _ _).trans ht), ha' _ p t ((le_max_right _ _).trans ht), ← h₁,
      hp]
  · beta_reduce
    rcases le_or_gt (2 * u) 1 with h | h
    · simp only [smoothTransition.zero_of_nonpos (show 2 * u - 1 ≤ 0 by linarith), h₀',
        add_sub_cancel_right]
      exact hi _ t
    · simp only [smoothTransition.one_of_one_le h.le, h₁, add_sub_cancel_left]
      exact hi' _ t
  · simp [smoothTransition.zero_of_nonpos, h₀, h₀']
  · simp [smoothTransition.one_of_one_le, show (1 : ℝ) ≤ 2 - 1 by norm_num, h₁, h₁']

/-- A track run at another speed deforms to it. -/
theorem deforms_of_rescale (hperm : T.perm = S.perm) {c : ℝ} (hc : 0 < c)
    (h : ∀ p t, S.point p t = T.point p (c * t)) : T.Deforms S := by
  have hm : 0 < min 1 c := lt_min one_pos hc
  have key : ∀ u ∈ Icc (0 : ℝ) 1, min 1 c ≤ 1 - u + u * c := fun u hu => by
    nlinarith [mul_le_mul_of_nonneg_left (min_le_right 1 c) hu.1,
      mul_le_mul_of_nonneg_left (min_le_left 1 c) (sub_nonneg.2 hu.2)]
  refine deforms_of_family hperm (T.len / min 1 c)
    (fun u p t => T.point p ((1 - u + u * c) * t))
    (fun p => (T.contDiff p).comp (by fun_prop))
    (fun u hu p t ht => T.before p _ (mul_nonpos_of_nonneg_of_nonpos
      (hm.le.trans (key u hu)) ht))
    (fun u hu p t ht => T.after p _ ?_) (fun u _ t => T.injective _) (fun p t => by simp)
    fun p t => by simp [h]
  calc T.len = min 1 c * (T.len / min 1 c) := by rw [mul_comm, div_mul_cancel₀ _ hm.ne']
    _ ≤ (1 - u + u * c) * t :=
        mul_le_mul (key u hu) ht (div_nonneg T.len_nonneg hm.le) (hm.le.trans (key u hu))

/-- A concatenation may start its second track later or earlier. -/
theorem deforms_appendAt (T S : Track n) {d d' : ℝ} (hd : T.len ≤ d) (hd' : T.len ≤ d') :
    (T.appendAt S d hd).Deforms (T.appendAt S d' hd') := by
  have he : ∀ u ∈ Icc (0 : ℝ) 1, T.len ≤ (1 - u) * d + u * d' := fun u hu => by
    nlinarith [hu.1, hu.2]
  refine deforms_of_family rfl (max d d' + S.len)
    (fun u p t => T.point p t +
      (S.point (T.perm p) (t - ((1 - u) * d + u * d')) - base (T.perm p)))
    (fun p => ((T.contDiff p).comp contDiff_snd).add
      (((S.contDiff _).comp (by fun_prop)).sub contDiff_const))
    (fun u hu p t ht => (T.appendAt S _ (he u hu)).before p t ht)
    (fun u hu p t ht => (T.appendAt S _ (he u hu)).after p t ?_)
    (fun u hu t => (T.appendAt S _ (he u hu)).injective t)
    (fun p t => by simp [Track.appendAt]) fun p t => by simp [Track.appendAt]
  show (1 - u) * d + u * d' + S.len ≤ t
  nlinarith [hu.1, hu.2, le_max_left d d', le_max_right d d']

/-- Concatenation respects deformations. -/
theorem Deforms.appendAt (h : T.Deforms T') (h' : S.Deforms S') {d d' : ℝ} (hd : T.len ≤ d)
    (hd' : T'.len ≤ d') : (T.appendAt S d hd).Deforms (T'.appendAt S' d' hd') := by
  obtain ⟨hp, E, H, hH, hb, ha, hi, h₀, h₁⟩ := h
  obtain ⟨hp', E', H', hH', hb', ha', hi', h₀', h₁'⟩ := h'
  set D : ℝ := max E (max d d')
  have hdD : d ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hdD' : d' ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  refine (deforms_appendAt T S hd (hd.trans hdD)).trans
    (Deforms.trans ?_ (deforms_appendAt T' S' (hd'.trans hdD') hd'))
  have hD : 0 ≤ D := T.len_nonneg.trans (hd.trans hdD)
  refine ⟨by simp [Track.appendAt, hp, hp'], max D (D + E'), fun u p t =>
    H u p t + (H' u (T.perm p) (t - D) - base (T.perm p)), fun p => ?_, fun u p t ht => ?_,
    fun u p t ht => ?_, fun u t p q e => ?_, fun p t => ?_, fun p t => ?_⟩
  · exact (hH p).add (((hH' _).comp (contDiff_fst.prodMk
      (contDiff_snd.sub contDiff_const))).sub contDiff_const)
  · simp [hb u p t ht, hb' u _ (t - D) (by linarith)]
  · simp [Track.appendAt, ha u p t ((le_max_left E _).trans ((le_max_left _ _).trans ht)),
      ha' u _ (t - D) (by linarith [le_max_right D (D + E')])]
  · beta_reduce at e
    rcases le_or_gt t D with ht | ht
    · simp only [hb' u _ _ (sub_nonpos.2 ht), sub_self, add_zero] at e
      exact hi u t e
    · simp only [ha u _ t ((le_max_left E _).trans ht.le), add_sub_cancel] at e
      exact T.perm.injective (hi' u _ e)
  · simp [Track.appendAt, h₀, h₀']
  · simp [Track.appendAt, h₁, h₁', hp]

/-- Tracks with the same permutation and one order in depth deform to one another. -/
theorem deforms_of_isDepthOrdered {r : Fin n → ℤ} (hr : Injective r) (hT : T.IsDepthOrdered r)
    (hS : S.IsDepthOrdered r) (hperm : S.perm = T.perm) : T.Deforms S := by
  obtain ⟨H, hH, hb, ha, hi, h₀, h₁⟩ := exists_family_of_isDepthOrdered hr hT hS hperm
    (E := max T.len S.len + 1) (by linarith [T.len_nonneg, le_max_left T.len S.len])
    (by linarith [le_max_left T.len S.len]) (by linarith [le_max_right T.len S.len])
  exact deforms_of_family hperm.symm _ H hH hb ha hi h₀ h₁

/-- A deformation between pure tracks of at most one unit of time gives a family in that unit. -/
theorem Deforms.exists_family_unit (h : T.Deforms S) (hp : T.perm = 1) (hT : T.len ≤ 1)
    (hS : S.len ≤ 1) : ∃ G : ℝ → Fin n → ℝ → ℝ × ℝ,
      (∀ p, ContDiff ℝ ∞ fun x : ℝ × ℝ => G x.1 p x.2) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ p t, t ≤ 0 ∨ 1 ≤ t → G u p t = base p) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ t, Injective fun p => G u p t) ∧
      (∀ p t, G 0 p t = T.point p t) ∧ ∀ p t, G 1 p t = S.point p t := by
  obtain ⟨hq, E, H, hH, hb, ha, hi, h₀, h₁⟩ := h
  set a : ℝ := max 1 E
  have ha₁ : 1 ≤ a := le_max_left _ _
  let v : ℝ → ℝ := fun u => smoothTransition (3 * u - 1)
  let l : ℝ → ℝ := fun u =>
    1 + (a - 1) * (smoothTransition (3 * u) * (1 - smoothTransition (3 * u - 2)))
  have hl : ∀ u, 1 ≤ l u := fun u => le_add_of_nonneg_right (mul_nonneg (sub_nonneg.2 ha₁)
    (mul_nonneg (smoothTransition.nonneg _) (sub_nonneg.2 (smoothTransition.le_one _))))
  refine ⟨fun u p t => H (v u) p (l u * t),
    fun p => (hH p).comp (f := fun x : ℝ × ℝ => (v x.1, l x.1 * x.2)) (by fun_prop),
    fun u _ p t ht => ?_, fun u _ t => hi _ _, fun p t => ?_, fun p t => ?_⟩
  · rcases ht with ht | ht
    · exact hb _ p _ (mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans (hl u)) ht)
    have hlt : 1 ≤ l u * t := one_le_mul_of_one_le_of_one_le (hl u) ht
    -- away from the two ends of the family the time is stretched over the whole of it
    rcases le_or_gt (3 * u) 1 with h | h
    · simp only [v, smoothTransition.zero_of_nonpos (show 3 * u - 1 ≤ 0 by linarith), h₀,
        T.after p _ (hT.trans hlt), hp, Equiv.Perm.one_apply]
    rcases le_or_gt 2 (3 * u) with h' | h'
    · simp only [v, smoothTransition.one_of_one_le (show 1 ≤ 3 * u - 1 by linarith), h₁,
        S.after p _ (hS.trans hlt), ← hq, hp, Equiv.Perm.one_apply]
    have e : l u = a := by
      simp [l, smoothTransition.one_of_one_le h.le,
        smoothTransition.zero_of_nonpos (show 3 * u - 2 ≤ 0 by linarith)]
    simp only [e, ha _ p (a * t) ((le_max_right 1 E).trans
      (le_mul_of_one_le_right (zero_le_one.trans ha₁) ht)), hp, Equiv.Perm.one_apply]
  · simp [v, l, smoothTransition.zero_of_nonpos, h₀]
  · simp [v, l, smoothTransition.one_of_one_le, show (1 : ℝ) ≤ 3 - 1 by norm_num,
      show (1 : ℝ) ≤ 3 - 2 by norm_num, h₁]

/-- Deformed tracks have isotopic closures with any periods, the component through each point
kept. -/
theorem Deforms.isIsotopicMatching_close (h : T.Deforms S) {L L' : ℝ} (hTL : T.len ≤ L)
    (hL : 0 < L) (hSL : S.len ≤ L') (hL' : 0 < L') :
    (T.close L hTL hL).toLink.IsIsotopicMatching (S.close L' hSL hL').toLink
      (T.close L hTL hL).componentOf (S.close L' hSL hL').componentOf := by
  obtain ⟨hp, E, H, hH, hb, ha, hi, h₀, h₁⟩ := h
  set M : ℝ := max 1 (max E (max T.len S.len))
  have hM : 0 < M := one_pos.trans_le (le_max_left _ _)
  have hEM : E ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hTM : T.len ≤ M :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hSM : S.len ≤ M :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine (T.isIsotopicMatching_close hTL hL hTM hM).trans
    (Link.IsIsotopicMatching.trans ?_ (S.isIsotopicMatching_close hSM hM hSL hL'))
  exact isIsotopicMatching_close_of_family (fun u p t => H u p (t * M))
    (fun p => (hH p).comp (contDiff_fst.prodMk (contDiff_snd.mul contDiff_const)))
    (fun u _ p t ht => hb u p _ (mul_nonpos_of_nonpos_of_nonneg ht hM.le))
    (fun u _ p t ht => ha u p _ (hEM.trans (le_mul_of_one_le_left hM.le ht)))
    (fun u _ t => hi u _) (fun p t => h₀ p _) fun p t => h₁ p _

end Canon.StrandSystem.Track

end
