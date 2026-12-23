/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.Positivity.RankTwo

/-!
# The number in the highest degree of a product in two orders

A product of good elementary maps in any order and a product in the order of the slopes agree up
to a degree `v₀`, each next to an elementary map of the degree `v₀` itself. Then the number of
this map on the sorted side is at least that on the other side: sorting only adds non-negative
numbers at `v₀`, and below `v₀` the numbers of sorted products are determined.

## Main statements

* `Cluster.Positivity.Slope.perm_filter_of_agree`;
* `Cluster.Positivity.Slope.exists_add_of_agree_top`.
-/

namespace Cluster.Positivity

open Finset

variable {σ V : Type*} [AddCommGroup V]

namespace SkewForm

variable (S : SkewForm σ V)

/-- Members with the number zero do not matter. -/
theorem prodMap_filter_ne_zero (l : List ((σ →₀ ℕ) × ℚ)) :
    S.prodMap (l.filter fun e => e.2 ≠ 0) = S.prodMap l := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨v, c⟩ := e
    by_cases hc : c = 0
    · subst hc
      rw [List.filter_cons_of_neg (by simp), ih, prodMap_cons, elem_zero, one_mul]
    · rw [List.filter_cons_of_pos (by simpa using hc), prodMap_cons, prodMap_cons, ih]

end SkewForm

open Classical in
/-- The sum of the numbers in a degree is the number of its member. -/
theorem sum_filter_eq_of_nodup_fst {l : List ((σ →₀ ℕ) × ℚ)} (hl : (l.map Prod.fst).Nodup)
    {v : σ →₀ ℕ} {c : ℚ} (h : (v, c) ∈ l) :
    ((l.filter fun x => x.1 = v).map Prod.snd).sum = c := by
  have h1 : l.filter (fun x => x.1 = v) = [(v, c)] := by
    refine List.perm_singleton.1 ((List.perm_ext_iff_of_nodup ((List.Nodup.of_map _ hl).filter _)
      (List.nodup_singleton _)).2 fun x => ?_)
    rw [List.mem_filter, List.mem_singleton, decide_eq_true_eq]
    exact ⟨fun ⟨hx, hx'⟩ => List.inj_on_of_nodup_map hl hx h hx',
      fun hx => ⟨hx ▸ h, by rw [hx]⟩⟩
  rw [h1]
  simp

namespace Slope

variable {S : SkewForm σ V} (Z : Slope S)

open Classical in
/-- Sorted products without repeated degrees that agree on a lower set have the same non-zero
members there. -/
theorem perm_filter_of_agree {D : Set (σ →₀ ℕ)} (hD : IsLowerSet D)
    (hnd : ∀ v : σ →₀ ℕ, v ≠ 0 → ∃ m, S.normal v m ≠ 0) {l l' : List ((σ →₀ ℕ) × ℚ)}
    (hl : ∀ e ∈ l, e.1 ∈ Z.carrier ∧ e.1 ≠ 0) (hl' : ∀ e ∈ l', e.1 ∈ Z.carrier ∧ e.1 ≠ 0)
    (hs : Z.Sorted l) (hs' : Z.Sorted l') (hn : (l.map Prod.fst).Nodup)
    (hn' : (l'.map Prod.fst).Nodup) (h : MonomialMap.Agree D (S.prodMap l) (S.prodMap l')) :
    (l.filter fun e => e.2 ≠ 0 ∧ e.1 ∈ D).Perm (l'.filter fun e => e.2 ≠ 0 ∧ e.1 ∈ D) := by
  suffices key : ∀ v ∈ D, v ≠ 0 → ∀ c ≠ (0 : ℚ), (v, c) ∈ l ↔ (v, c) ∈ l' by
    refine (List.perm_ext_iff_of_nodup ((List.Nodup.of_map _ hn).filter _)
      ((List.Nodup.of_map _ hn').filter _)).2 fun e => ?_
    simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun ⟨he, hc, hv⟩ => ⟨(key e.1 hv (hl e he).2 e.2 hc).1 he, hc, hv⟩,
      fun ⟨he, hc, hv⟩ => ⟨(key e.1 hv (hl' e he).2 e.2 hc).2 he, hc, hv⟩⟩
  intro v
  induction v using WellFoundedLT.induction with
  | _ v ih =>
    intro hvD hv0
    set num : List ((σ →₀ ℕ) × ℚ) → ℚ := fun k => ((k.filter fun x => x.1 = v).map Prod.snd).sum
      with hnum
    set low : List ((σ →₀ ℕ) × ℚ) → List ((σ →₀ ℕ) × ℚ) := fun k =>
      ((k.filter fun e => e.1 ≠ v).filter fun e => e.1 ∈ Set.Iic v).filter fun e => e.2 ≠ 0
      with hlow
    have hsort : ∀ k, Z.Sorted k → Z.Sorted (low k) := fun k hk =>
      ((hk.filter _).filter _).filter _
    have hperm : (low l).Perm (low l') := by
      refine (List.perm_ext_iff_of_nodup ((((List.Nodup.of_map _ hn).filter _).filter _).filter _)
        ((((List.Nodup.of_map _ hn').filter _).filter _).filter _)).2 fun e => ?_
      simp only [List.mem_filter, decide_eq_true_eq, Set.mem_Iic]
      refine ⟨fun ⟨⟨⟨he, hne⟩, hle⟩, hc⟩ => ⟨⟨⟨?_, hne⟩, hle⟩, hc⟩,
        fun ⟨⟨⟨he, hne⟩, hle⟩, hc⟩ => ⟨⟨⟨?_, hne⟩, hle⟩, hc⟩⟩
      · exact (ih e.1 (lt_of_le_of_ne hle hne) (hD hle hvD) (hl e he).2 e.2 hc).1 he
      · exact (ih e.1 (lt_of_le_of_ne hle hne) (hD hle hvD) (hl' e he).2 e.2 hc).2 he
    have hnum_eq : num l = num l' := by
      obtain ⟨m, hm⟩ := hnd v hv0
      have e := h m v hvD
      rw [S.coeff_prodMap hv0 l, S.coeff_prodMap hv0 l',
        S.agree_prodMap_filter (isLowerSet_Iic v) (l.filter fun e => e.1 ≠ v) m v Set.self_mem_Iic,
        S.agree_prodMap_filter (isLowerSet_Iic v) (l'.filter fun e => e.1 ≠ v) m v
          Set.self_mem_Iic, ← S.prodMap_filter_ne_zero, ← S.prodMap_filter_ne_zero
            (List.filter _ (List.filter _ l'))] at e
      have e' : num l * S.normal v m + MvPowerSeries.coeff v ((S.prodMap (low l)).toFun m) =
          num l' * S.normal v m + MvPowerSeries.coeff v ((S.prodMap (low l')).toFun m) := by
        simp only [hnum, hlow]
        convert e
      rw [Z.prodMap_eq_of_perm (fun x hx => (hl x (by
          simp only [hlow, List.mem_filter] at hx
          exact hx.1.1.1)).1) hperm (hsort l hs) (hsort l' hs')] at e'
      exact mul_right_cancel₀ hm (by linarith)
    have hmem : ∀ k : List ((σ →₀ ℕ) × ℚ), (k.map Prod.fst).Nodup → ∀ c ≠ (0 : ℚ),
        ((v, c) ∈ k ↔ num k = c) := fun k hk c hc =>
      ⟨fun hck => sum_filter_eq_of_nodup_fst hk hck, fun hck => by
        by_contra hck'
        by_cases hex : ∃ c', (v, c') ∈ k
        · obtain ⟨c', hc'⟩ := hex
          exact hck' (by simp only [hnum] at hck; rwa [← hck, sum_filter_eq_of_nodup_fst hk hc'])
        · simp only [hnum] at hck
          rw [List.filter_eq_nil_iff.2 fun x hx hxv => hex ⟨x.2, by
            simp only [decide_eq_true_eq] at hxv
            exact hxv ▸ hx⟩] at hck
          exact hc hck.symm⟩
    intro c hc
    rw [hmem l hn c hc, hmem l' hn' c hc, hnum_eq]

/-- If good maps below `v₀`, in any order, and maps in the order of the slopes agree up to `v₀`
next to maps of degree `v₀`, the number at `v₀` on the sorted side is the other one plus a
non-negative number with integer exponents on `L`. -/
theorem exists_add_of_agree_top {L : AddSubgroup V} (hL : ∀ u, S.expo u ∈ L)
    (hnd : ∀ v : σ →₀ ℕ, v ≠ 0 → ∃ m, S.normal v m ≠ 0) {v₀ : σ →₀ ℕ} (hv₀ : v₀ ≠ 0)
    {lp lm : List ((σ →₀ ℕ) × ℚ)} (hp : ∀ e ∈ lp, Z.Good L e)
    (hm : ∀ e ∈ lm, e.1 ∈ Z.carrier ∧ e.1 ≠ 0 ∧ e.1 ≠ v₀) (hms : Z.Sorted lm) {a b : ℚ}
    (h : MonomialMap.Agree (Set.Iic v₀) (S.elem (v₀, a) * S.prodMap lp)
      (S.elem (v₀, b) * S.prodMap lm)) :
    ∃ s, b = a + s ∧ 0 ≤ s ∧ ∀ m ∈ L, ∃ k : ℤ, s * S.normal v₀ m = k := by
  classical
  have hlow := isLowerSet_Iic v₀
  have hsub : Set.Iic v₀ ⊆ Z.level (Z.weight v₀) := fun v (hv : v ≤ v₀) =>
    Z.isLowerSet_level _ hv (show Z.weight v₀ ≤ Z.weight v₀ from le_rfl)
  obtain ⟨l₁, h₁, hs₁, hag₁⟩ := Z.exists_sorted_good hL (Z.weight v₀) lp hp
  obtain ⟨lp', hp', hsp, hnp, hep⟩ := Z.exists_nodup (P := Z.Good L)
    (fun _ _ _ => Good.add Z) (fun e he => (h₁ e he).1) hs₁ h₁
  obtain ⟨lm', hm', hsm, hnm, hem⟩ := Z.exists_nodup
    (P := fun e => e.1 ∈ Z.carrier ∧ e.1 ≠ 0 ∧ e.1 ≠ v₀) (fun _ _ _ h _ => h)
    (fun e he => (hm e he).1) hms hm
  set s := ((lp'.filter fun e => e.1 = v₀).map Prod.snd).sum
  set R := lp'.filter fun e => e.1 ≠ v₀
  have hs : 0 ≤ s := List.sum_nonneg fun x hx => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    exact (hp' e (List.mem_filter.1 he).1).1.2.2.1
  have hsI : ∀ m ∈ L, ∃ k : ℤ, s * S.normal v₀ m = k := fun m hmL => by
    refine List.sum_induction (l := (lp'.filter fun e => e.1 = v₀).map Prod.snd)
      (fun x => ∃ k : ℤ, x * S.normal v₀ m = k) ?_ ⟨0, by simp⟩ fun x hx => ?_
    · rintro x y ⟨k, hk⟩ ⟨k', hk'⟩
      exact ⟨k + k', by rw [add_mul, hk, hk']; push_cast; rfl⟩
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
      obtain ⟨k, hk⟩ := (hp' e (List.mem_filter.1 he).1).1.2.2.2 m hmL
      rw [show e.1 = v₀ by simpa using (List.mem_filter.1 he).2] at hk
      exact ⟨k, hk⟩
  have hR : MonomialMap.Agree (Set.Iic v₀) (S.elem (v₀, a + s) * S.prodMap R)
      (S.elem (v₀, b) * S.prodMap lm') := by
    refine MonomialMap.Agree.trans ?_ (hem ▸ h)
    rw [← S.elem_mul_elem, mul_assoc]
    refine (MonomialMap.Agree.refl _).mul hlow ?_
    refine MonomialMap.Agree.symm ((hag₁.mono hsub).trans ?_)
    rw [hep]
    exact S.agree_prodMap_gather hv₀ lp'
  have hIio : IsLowerSet (Set.Iio v₀) := isLowerSet_Iio v₀
  have hbelow : MonomialMap.Agree (Set.Iio v₀) (S.prodMap R) (S.prodMap lm') := by
    have h1 : ∀ c (F : MonomialMap S), MonomialMap.Agree (Set.Iio v₀) (S.elem (v₀, c) * F) F :=
      fun c F => by
        refine ((S.agree_elem_one hIio (e := (v₀, c)) (lt_irrefl v₀)).mul hIio
          (MonomialMap.Agree.refl F)).trans ?_
        rw [one_mul]
        exact MonomialMap.Agree.refl F
    exact ((h1 _ _).symm.trans (hR.mono Set.Iio_subset_Iic_self)).trans (h1 _ _)
  have hRmem : ∀ e ∈ R, e.1 ∈ Z.carrier ∧ e.1 ≠ 0 := fun e he =>
    ⟨(hp' e (List.mem_filter.1 he).1).1.1, (hp' e (List.mem_filter.1 he).1).1.2.1⟩
  have hperm := Z.perm_filter_of_agree hIio hnd hRmem (fun e he => ⟨(hm' e he).1.1, (hm' e he).1.2.1⟩)
    (hsp.filter _) hsm (List.Nodup.sublist (List.Sublist.map _ List.filter_sublist) hnp) hnm hbelow
  have hrest : MonomialMap.Agree (Set.Iic v₀) (S.prodMap R) (S.prodMap lm') := by
    have hto : ∀ k : List ((σ →₀ ℕ) × ℚ), (∀ e ∈ k, e.1 ≠ v₀) → MonomialMap.Agree (Set.Iic v₀)
        (S.prodMap k) (S.prodMap (k.filter fun e => e.2 ≠ 0 ∧ e.1 ∈ Set.Iio v₀)) := fun k hk => by
      refine (S.agree_prodMap_filter hlow k).trans ?_
      rw [← S.prodMap_filter_ne_zero, List.filter_filter]
      rw [List.filter_congr (q := fun e => decide (e.2 ≠ 0 ∧ e.1 ∈ Set.Iio v₀)) fun e he => by
        simp [lt_iff_le_and_ne, hk e he]]
      exact MonomialMap.Agree.refl _
    refine (hto R fun e he => by simpa using (List.mem_filter.1 he).2).trans ?_
    refine MonomialMap.Agree.trans ?_ (hto lm' fun e he => (hm' e he).1.2.2).symm
    intro m ν _
    have hp2 := Z.prodMap_eq_of_perm (fun e he => (hRmem e (List.mem_filter.1 he).1).1) hperm
      ((hsp.filter _).filter _) (hsm.filter _)
    convert congrArg (fun F : MonomialMap S => MvPowerSeries.coeff ν (F.toFun m)) hp2
  obtain ⟨m, hm₀⟩ := hnd v₀ hv₀
  have e := (((MonomialMap.Agree.refl (S.elem (v₀, a + s))).mul hlow hrest).symm.trans hR) m v₀
    Set.self_mem_Iic
  have hc : ∀ c, MvPowerSeries.coeff v₀ ((S.elem (v₀, c) * S.prodMap lm').toFun m) =
      c * S.normal v₀ m + MvPowerSeries.coeff v₀ ((S.prodMap lm').toFun m) := fun c => by
    rw [← S.prodMap_cons, S.coeff_prodMap hv₀, List.filter_cons_of_pos (by simp),
      List.filter_cons_of_neg (by simp), List.filter_eq_nil_iff.2 (fun x hx => by
        simpa using (hm' x hx).1.2.2), List.filter_eq_self.2 fun x hx => by
        simpa using (hm' x hx).1.2.2]
    simp
  rw [hc, hc] at e
  exact ⟨s, (mul_right_cancel₀ hm₀
    (show b * S.normal v₀ m = (a + s) * S.normal v₀ m by linarith)), hs, hsI⟩

end Slope

end Cluster.Positivity
