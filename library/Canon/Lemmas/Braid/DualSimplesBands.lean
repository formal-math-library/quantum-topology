import Canon.Lemmas.Braid.DualSimplesCycles
import Canon.Lemmas.Braid.DualSummit

/-!
# A dual simple element is determined by its cycles

The band generators below a simple element are those of two strands on one cycle of its
permutation, and one simple element is a prefix of another exactly when its cycles lie inside
those of the other.

## Main results

* `Braid.DualSimples.band_le_mul`: if `b * a` is simple for band generators `a`, `b`, then `a`
  is one of its prefixes.
* `Braid.DualSimples.band_le_iff_sameCycle`: the band generators below a simple element.
* `Braid.DualSimples.dualPrefixLE_iff_setoid_le`: the prefix order on simple elements.
* `Braid.DualSimples.sameCycle_band_inv_mul_dualGarside_iff`: the two cycles of `a⁻¹ δ`.
-/

open Equiv

namespace Braid.DualSimples

open BraidGroup

variable {n : ℕ}

/-- If `b * a = a * c` for a product of band generators `c`, then `a` is a prefix of `b * a`. -/
theorem le_mul_of_eq {a b c : BraidGroup n} (hc : c ∈ bandSubmonoid n) (h : b * a = a * c) :
    dualPrefixLE a (b * a) := by
  rwa [dualPrefixLE, h, inv_mul_cancel_left]

/-- For `r < s < t` the common value of the three products of two band generators has each of
the three band generators as a prefix. -/
theorem band_le_triangle {r s t : Fin n} (hrs : r < s) (hst : s < t) :
    dualPrefixLE (band t r) (band t r * band t s) ∧
      dualPrefixLE (band t s) (band t r * band t s) ∧
        dualPrefixLE (band s r) (band t r * band t s) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [dualPrefixLE, inv_mul_cancel_left]
    exact band_mem_bandSubmonoid _ _
  · exact le_mul_of_eq (band_mem_bandSubmonoid s r) (band_mul_band hrs hst).symm
  · rw [band_mul_band' hrs hst, dualPrefixLE, inv_mul_cancel_left]
    exact band_mem_bandSubmonoid _ _

/-- If two band generators with a common strand `l` have a simple product, both edges at the
third strand of their triangle are prefixes of it. -/
theorem band_le_mul_of_common {k l j : Fin n} (hkl : k ≠ l) (hkj : k ≠ j) (hlj : l ≠ j)
    (h : band k l * band l j ∈ Garside.simples (bandGenerators n) (dualGarside n)) :
    dualPrefixLE (band l j) (band k l * band l j) ∧
      dualPrefixLE (band k j) (band k l * band l j) := by
  rcases lt_or_gt_of_ne hkl with hlt | hlt
  · rw [band_comm k l] at h ⊢
    have hj := (mem_Ioc_iff_of_mul_mem_simples hlt h).1 ⟨hlt, le_rfl⟩
    have hjl : j < l := lt_of_le_of_ne hj.2 hlj.symm
    obtain ⟨-, h2, h3⟩ := band_le_triangle hj.1 hjl
    rw [band_comm k j]
    exact ⟨h2, h3⟩
  · have hj := mem_Ioc_iff_of_mul_mem_simples hlt h
    have hout : ¬ (l < j ∧ j ≤ k) := fun hj' => lt_irrefl l (hj.2 hj').1
    rcases lt_or_gt_of_ne hlj with hlj' | hlj'
    · have hkj' : k < j := lt_of_le_of_ne (le_of_not_gt fun hjk => hout ⟨hlj', hjk.le⟩) hkj
      obtain ⟨h1, h2, -⟩ := band_le_triangle hlt hkj'
      rw [band_comm l j, band_comm k j]
      rw [← band_mul_band' hlt hkj']
      exact ⟨h1, h2⟩
    · obtain ⟨h1, -, h3⟩ := band_le_triangle hlj' hlt
      rw [band_mul_band hlj' hlt]
      exact ⟨h3, h1⟩

/-- If the product `b * a` of two band generators is simple, `a` is a prefix of it. -/
theorem band_le_mul {k l x y : Fin n}
    (h : band k l * band x y ∈ Garside.simples (bandGenerators n) (dualGarside n)) :
    dualPrefixLE (band x y) (band k l * band x y) := by
  by_cases hxy : x = y
  · subst hxy
    rw [band_self, one_le_iff, mul_one]
    exact band_mem_bandSubmonoid k l
  by_cases hkl : k = l
  · subst hkl
    rw [band_self, one_mul]
    exact dualPrefixLE_refl _
  by_cases hlx : l = x
  · subst hlx
    by_cases hky : k = y
    · subst hky
      exact le_mul_of_eq (band_mem_bandSubmonoid l k) (by rw [band_comm k l])
    · exact (band_le_mul_of_common hkl hky hxy h).1
  by_cases hly : l = y
  · subst hly
    rw [band_comm x l] at h ⊢
    by_cases hkx : k = x
    · subst hkx
      exact le_mul_of_eq (band_mem_bandSubmonoid l k) (by rw [band_comm k l])
    · exact (band_le_mul_of_common hkl hkx (Ne.symm hxy) h).1
  by_cases hkx : k = x
  · subst hkx
    rw [band_comm k l] at h ⊢
    exact (band_le_mul_of_common (Ne.symm hkl) hly hxy h).1
  by_cases hky : k = y
  · subst hky
    rw [band_comm k l, band_comm x k] at h ⊢
    exact (band_le_mul_of_common (Ne.symm hkl) hlx (Ne.symm hxy) h).1
  have main : ∀ p q u v : Fin n, p < q → v < u → u ≠ p → u ≠ q → v ≠ p → v ≠ q →
      band q p * band u v ∈ Garside.simples (bandGenerators n) (dualGarside n) →
        band q p * band u v = band u v * band q p := by
    intro p q u v hpq hvu hup huq hvp hvq h
    refine band_commute hpq hvu ?_
    have hside := mem_Ioc_iff_of_mul_mem_simples hpq h
    simp only [ne_eq, Fin.ext_iff, Fin.lt_def, Fin.le_def] at *
    rw [show ((q : ℤ) - u) * ((q : ℤ) - v) * ((p : ℤ) - u) * ((p : ℤ) - v) =
      ((q : ℤ) - u) * ((p : ℤ) - u) * (((q : ℤ) - v) * ((p : ℤ) - v)) by ring]
    by_cases hu : p.val < u.val ∧ u.val ≤ q.val
    · have hv := hside.1 hu
      exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by omega) (by omega))
        (mul_neg_of_pos_of_neg (by omega) (by omega))
    · have hv : ¬ (p.val < v.val ∧ v.val ≤ q.val) := fun h' => hu (hside.2 h')
      have aux : ∀ z : ℕ, z ≠ p.val → z ≠ q.val → ¬ (p.val < z ∧ z ≤ q.val) →
          0 < ((q : ℤ) - z) * ((p : ℤ) - z) := fun z h1 h2 h3 => by
        rcases lt_or_gt_of_ne h1 with hz | hz
        · exact mul_pos (by omega) (by omega)
        · exact mul_pos_of_neg_of_neg (by omega) (by omega)
      exact mul_pos (aux u hup huq hu) (aux v hvp hvq hv)
  have hcomm : band k l * band x y = band x y * band k l := by
    rcases lt_or_gt_of_ne hkl with hkl' | hkl' <;> rcases lt_or_gt_of_ne hxy with hxy' | hxy'
    · rw [band_comm k l, band_comm x y] at h ⊢
      exact main k l y x hkl' hxy' (Ne.symm hky) (Ne.symm hly) (Ne.symm hkx) (Ne.symm hlx) h
    · rw [band_comm k l] at h ⊢
      exact main k l x y hkl' hxy' (Ne.symm hkx) (Ne.symm hlx) (Ne.symm hky) (Ne.symm hly) h
    · rw [band_comm x y] at h ⊢
      exact main l k y x hkl' hxy' (Ne.symm hly) (Ne.symm hky) (Ne.symm hlx) (Ne.symm hkx) h
    · exact main l k x y hkl' hxy' (Ne.symm hlx) (Ne.symm hkx) (Ne.symm hly) (Ne.symm hky) h
  exact le_mul_of_eq (band_mem_bandSubmonoid k l) hcomm

/-- A simple element other than `1` begins with a band generator. -/
theorem exists_band_le {t : BraidGroup n} (ht : t ∈ bandSubmonoid n) (h1 : t ≠ 1) :
    ∃ k l : Fin n, k ≠ l ∧ dualPrefixLE (band k l) t := by
  obtain ⟨Q, hQ, rfl⟩ := exists_list_of_mem_bandSubmonoid ht
  cases Q with
  | nil => exact absurd rfl h1
  | cons a Q =>
    refine ⟨a.1, a.2, (hQ a (by simp)).ne', ?_⟩
    rw [List.map_cons, List.prod_cons, dualPrefixLE, inv_mul_cancel_left]
    exact Submonoid.list_prod_mem _ fun z hz => by
      obtain ⟨w, -, rfl⟩ := List.mem_map.1 hz
      exact band_mem_bandSubmonoid _ _

/-- Two strands on one cycle of a simple element give a band generator below it. -/
theorem band_le_of_sameCycle : ∀ (m : ℕ) (t : BraidGroup n),
    t ∈ Garside.simples (bandGenerators n) (dualGarside n) → dualRank t ≤ m →
      ∀ i j, (toPerm n t).SameCycle i j → dualPrefixLE (band i j) t := by
  intro m
  induction m with
  | zero =>
    intro t ht hm i j h
    obtain rfl : t = 1 := DualGarside.eq_one_of_exponentSum_eq_zero ht.1
      (le_antisymm (by simpa [dualRank] using hm) (DualGarside.toAdd_exponentSum_nonneg ht.1))
    rw [map_one, Perm.sameCycle_one] at h
    subst h
    rw [band_self]
    exact dualPrefixLE_refl _
  | succ m ih =>
    intro t ht hm i j h
    by_cases h1 : t = 1
    · subst h1
      rw [map_one, Perm.sameCycle_one] at h
      subst h
      rw [band_self]
      exact dualPrefixLE_refl _
    -- what a prefix `band k l` gives
    have step : ∀ k l : Fin n, k ≠ l → dualPrefixLE (band k l) t →
        (band k l)⁻¹ * t ∈ Garside.simples (bandGenerators n) (dualGarside n) ∧
        (∀ x y, (toPerm n ((band k l)⁻¹ * t)).SameCycle x y →
          band k l * band x y ∈ Garside.simples (bandGenerators n) (dualGarside n) ∧
            dualPrefixLE (band k l * band x y) t) ∧
        ∀ u v, (toPerm n t).SameCycle u v →
          (toPerm n ((band k l)⁻¹ * t)).SameCycle u v ∨
          ((toPerm n ((band k l)⁻¹ * t)).SameCycle u k ∧
            (toPerm n ((band k l)⁻¹ * t)).SameCycle v l) ∨
          ((toPerm n ((band k l)⁻¹ * t)).SameCycle u l ∧
            (toPerm n ((band k l)⁻¹ * t)).SameCycle v k) := by
      intro k l hkl hle
      have h1b : dualPrefixLE 1 (band k l) := one_le_iff.2 (band_mem_bandSubmonoid k l)
      have ht' := inv_mul_mem_simples ht h1b hle (dualPrefixLE_refl t)
      refine ⟨ht', fun x y hxy => ?_, fun u v huv => ?_⟩
      · have hb : dualPrefixLE (band x y) ((band k l)⁻¹ * t) := by
          refine ih _ ht' ?_ x y hxy
          rw [dualRank_inv_mul, dualRank_band hkl]
          push_cast at hm ⊢
          omega
        have hmul : dualPrefixLE (band k l * band x y) t := by
          rw [dualPrefixLE, mul_inv_rev, mul_assoc]
          exact hb
        exact ⟨mem_simples_of_le ht
          (one_le_iff.2 (mul_mem (band_mem_bandSubmonoid k l) (band_mem_bandSubmonoid x y))) hmul,
          hmul⟩
      · refine ((sameCycle_band_mul_iff hkl (one_le_iff.2 ht'.1) ?_).2 u v).1 ?_
        · rwa [mul_inv_cancel_left]
        · rwa [mul_inv_cancel_left]
    have shared : ∀ k l v : Fin n, k ≠ l → dualPrefixLE (band k l) t →
        (toPerm n t).SameCycle l v →
          dualPrefixLE (band l v) t ∧ dualPrefixLE (band k v) t := by
      intro k l v hkl hle hlv
      by_cases hkv : k = v
      · subst hkv
        rw [band_self, band_comm l k]
        exact ⟨hle, one_le_iff.2 ht.1⟩
      by_cases hlv' : l = v
      · subst hlv'
        rw [band_self]
        exact ⟨one_le_iff.2 ht.1, hle⟩
      obtain ⟨-, hmul, hmerge⟩ := step k l hkl hle
      rcases hmerge l v hlv with h' | ⟨-, h'⟩ | ⟨-, h'⟩
      · obtain ⟨hs, hle'⟩ := hmul l v h'
        obtain ⟨ha, hb⟩ := band_le_mul_of_common hkl hkv hlv' hs
        exact ⟨dualPrefixLE_trans ha hle', dualPrefixLE_trans hb hle'⟩
      · obtain ⟨hs, hle'⟩ := hmul l v h'.symm
        obtain ⟨ha, hb⟩ := band_le_mul_of_common hkl hkv hlv' hs
        exact ⟨dualPrefixLE_trans ha hle', dualPrefixLE_trans hb hle'⟩
      · obtain ⟨hs, hle'⟩ := hmul k v h'.symm
        rw [band_comm k l] at hs hle'
        obtain ⟨ha, hb⟩ := band_le_mul_of_common (Ne.symm hkl) hlv' hkv hs
        exact ⟨dualPrefixLE_trans hb hle', dualPrefixLE_trans ha hle'⟩
    obtain ⟨k, l, hkl, hle⟩ := exists_band_le ht.1 h1
    obtain ⟨-, hmul, hmerge⟩ := step k l hkl hle
    have hklc := sameCycle_of_band_le ht hle
    have split : ∀ k l : Fin n, k ≠ l → dualPrefixLE (band k l) t →
        (toPerm n t).SameCycle k l → (toPerm n t).SameCycle i k →
        (toPerm n t).SameCycle j l → k ≠ j → dualPrefixLE (band i j) t := by
      intro k l hkl hle hc hik hjl hkj
      have hkj' := (shared k l j hkl hle hjl.symm).2
      rw [band_comm k j] at hkj'
      have hki : (toPerm n t).SameCycle k i := hik.symm
      have h2 := (shared j k i (Ne.symm hkj) hkj' hki).2
      rwa [band_comm i j]
    obtain ⟨hn, -⟩ := sameCycle_band_mul_iff hkl (one_le_iff.2 (step k l hkl hle).1.1)
      (by rwa [mul_inv_cancel_left])
    have up : ∀ u v, (toPerm n ((band k l)⁻¹ * t)).SameCycle u v → (toPerm n t).SameCycle u v :=
      fun u v huv => by
        have h' := ((sameCycle_band_mul_iff hkl (one_le_iff.2 (step k l hkl hle).1.1)
          (by rwa [mul_inv_cancel_left])).2 u v).2 (Or.inl huv)
        rwa [mul_inv_cancel_left] at h'
    rcases hmerge i j h with h' | ⟨hi, hj⟩ | ⟨hi, hj⟩
    · obtain ⟨hs, hle'⟩ := hmul i j h'
      exact dualPrefixLE_trans (band_le_mul hs) hle'
    · exact split k l hkl hle hklc (up _ _ hi) (up _ _ hj)
        fun hkj => hn (hkj ▸ hj)
    · refine split l k (Ne.symm hkl) (by rwa [band_comm]) hklc.symm (up _ _ hi) (up _ _ hj)
        fun hlj => hn ?_
      subst hlj
      exact hj.symm

/-- The band generators below a simple element are those of two strands on one of its cycles. -/
theorem band_le_iff_sameCycle {t : BraidGroup n}
    (ht : t ∈ Garside.simples (bandGenerators n) (dualGarside n)) (i j : Fin n) :
    dualPrefixLE (band i j) t ↔ (toPerm n t).SameCycle i j :=
  ⟨sameCycle_of_band_le ht,
    band_le_of_sameCycle (dualRank t).toNat t ht (Int.self_le_toNat _) i j⟩

/-- The prefix order on simple elements is the inclusion of cycles. -/
theorem dualPrefixLE_iff_setoid_le {s t : BraidGroup n}
    (hs : s ∈ Garside.simples (bandGenerators n) (dualGarside n))
    (ht : t ∈ Garside.simples (bandGenerators n) (dualGarside n)) :
    dualPrefixLE s t ↔
      Perm.SameCycle.setoid (toPerm n s) ≤ Perm.SameCycle.setoid (toPerm n t) := by
  refine ⟨setoid_le_of_dualPrefixLE (one_le_iff.2 hs.1) ht, ?_⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, dualRank s ≤ m := ⟨_, Int.self_le_toNat _⟩
  induction m generalizing s t with
  | zero =>
    intro _
    obtain rfl : s = 1 := DualGarside.eq_one_of_exponentSum_eq_zero hs.1
      (le_antisymm (by simpa [dualRank] using hm) (DualGarside.toAdd_exponentSum_nonneg hs.1))
    exact one_le_iff.2 ht.1
  | succ m ih =>
    intro hle
    by_cases h1 : s = 1
    · subst h1
      exact one_le_iff.2 ht.1
    obtain ⟨k, l, hkl, hks⟩ := exists_band_le hs.1 h1
    have hkt : dualPrefixLE (band k l) t :=
      (band_le_iff_sameCycle ht k l).2 (hle (sameCycle_of_band_le hs hks))
    have h1b : dualPrefixLE 1 (band k l) := one_le_iff.2 (band_mem_bandSubmonoid k l)
    have hs' := inv_mul_mem_simples hs h1b hks (dualPrefixLE_refl s)
    have ht' := inv_mul_mem_simples ht h1b hkt (dualPrefixLE_refl t)
    have hcyc : Perm.SameCycle.setoid (toPerm n ((band k l)⁻¹ * s)) ≤
        Perm.SameCycle.setoid (toPerm n ((band k l)⁻¹ * t)) := by
      intro x y hxy
      by_cases hxy' : x = y
      · subst hxy'; exact Setoid.refl' _ _
      have hb : dualPrefixLE (band x y) ((band k l)⁻¹ * s) :=
        (band_le_iff_sameCycle hs' x y).2 hxy
      have hab : dualPrefixLE (band k l * band x y) s := by
        rw [dualPrefixLE, mul_inv_rev, mul_assoc]; exact hb
      have habs := mem_simples_of_le hs
        (one_le_iff.2 (mul_mem (band_mem_bandSubmonoid k l) (band_mem_bandSubmonoid x y))) hab
      obtain ⟨hn, hup⟩ := sameCycle_band_mul_iff hkl (one_le_iff.2 hs'.1)
        (by rwa [mul_inv_cancel_left])
      simp only [mul_inv_cancel_left] at hup
      have hxs : (toPerm n s).SameCycle x y := (hup x y).2 (Or.inl hxy)
      have hbt : dualPrefixLE (band x y) t := (band_le_iff_sameCycle ht x y).2 (hle hxs)
      -- `band k l * band x y` is the least common multiple of its two band generators
      obtain ⟨w, hw1, hw2, hwmin⟩ := bandSubmonoid_exists_lcm
        ⟨band k l, band_mem_bandSubmonoid k l⟩ ⟨band x y, band_mem_bandSubmonoid x y⟩
      rw [bandSubmonoid_dvd_iff] at hw1 hw2
      have hwab : dualPrefixLE (w : BraidGroup n) (band k l * band x y) := by
        have := hwmin ⟨band k l * band x y,
          mul_mem (band_mem_bandSubmonoid k l) (band_mem_bandSubmonoid x y)⟩
          (Dvd.intro ⟨band x y, band_mem_bandSubmonoid x y⟩ rfl)
          ((bandSubmonoid_dvd_iff _ _).2 (band_le_mul habs))
        exact (bandSubmonoid_dvd_iff _ _).1 this
      have hwt : dualPrefixLE (w : BraidGroup n) t := by
        have := hwmin ⟨t, ht.1⟩ ((bandSubmonoid_dvd_iff _ _).2 hkt)
          ((bandSubmonoid_dvd_iff _ _).2 hbt)
        exact (bandSubmonoid_dvd_iff _ _).1 this
      have hweq : (w : BraidGroup n) = band k l * band x y := by
        have e1 := dualRank_inv_mul (w : BraidGroup n) (band k l * band x y)
        have e2 := dualRank_inv_mul (band k l) (w : BraidGroup n)
        have e3 : 0 ≤ dualRank ((band k l)⁻¹ * (w : BraidGroup n)) :=
          DualGarside.toAdd_exponentSum_nonneg hw1
        have e0 : dualRank (band k l * band x y) = 2 := by
          rw [dualRank_mul, dualRank_band hkl, dualRank_band hxy']; norm_num
        rw [e0] at e1
        rw [dualRank_band hkl] at e2
        by_cases e4 : dualRank ((w : BraidGroup n)⁻¹ * (band k l * band x y)) = 0
        · exact inv_mul_eq_one.1 (DualGarside.eq_one_of_exponentSum_eq_zero hwab e4)
        · exfalso
          have e5 : 0 ≤ dualRank ((w : BraidGroup n)⁻¹ * (band k l * band x y)) :=
            DualGarside.toAdd_exponentSum_nonneg hwab
          have hw : band k l = w :=
            inv_mul_eq_one.1 (DualGarside.eq_one_of_exponentSum_eq_zero hw1
              (show dualRank ((band k l)⁻¹ * (w : BraidGroup n)) = 0 by omega))
          have e6 : band x y = band k l := by
            refine inv_mul_eq_one.1 (DualGarside.eq_one_of_exponentSum_eq_zero hw2
              (show dualRank ((band x y)⁻¹ * (w : BraidGroup n)) = 0 by
                rw [dualRank_inv_mul, dualRank_band hxy', ← hw, dualRank_band hkl]; omega)) |>.trans
              hw.symm
          refine hn ?_
          have hswap := congrArg (fun g => toPerm n g k) e6
          simp only [toPerm_band, Equiv.swap_apply_left] at hswap
          rw [Equiv.swap_apply_def] at hswap
          split_ifs at hswap with hkx hky
          · exact ((hkx.sameCycle _).trans hxy).trans (hswap.sameCycle _)
          · exact ((hky.sameCycle _).trans (Setoid.symm' _ hxy)).trans (hswap.sameCycle _)
          · exact absurd hswap hkl
      have h2 : dualPrefixLE (band x y) ((band k l)⁻¹ * t) := by
        rw [hweq, dualPrefixLE, mul_inv_rev, mul_assoc] at hwt
        exact hwt
      exact sameCycle_of_band_le ht' h2
    have h := ih hs' ht' ?_ hcyc
    · unfold dualPrefixLE at h ⊢
      rwa [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at h
    · rw [dualRank_inv_mul, dualRank_band hkl]
      push_cast at hm ⊢
      omega

/-- For `p < q` the cycles of the permutation of `a⁻¹ δ`, `a` the band generator of `q` and `p`,
are the interval `(p, q]` and its complement. -/
theorem sameCycle_band_inv_mul_dualGarside_iff {p q : Fin n} (hpq : p < q) (x y : Fin n) :
    (toPerm n ((band q p)⁻¹ * dualGarside n)).SameCycle x y ↔
      (p < x ∧ x ≤ q ↔ p < y ∧ y ≤ q) := by
  classical
  refine ⟨sameCycle_band_inv_mul_dualGarside hpq, fun h => ?_⟩
  have ht : (band q p)⁻¹ * dualGarside n ∈ Garside.simples (bandGenerators n) (dualGarside n) :=
    inv_mul_mem_simples (dual_dualGarside_mem_simples n)
      (one_le_iff.2 (band_mem_bandSubmonoid q p)) (mem_simples_iff.1 (band_mem_simples q p)).2
      (dualPrefixLE_refl _)
  have hcard := card_cycles_add_dualRank q.pos ht
  rw [dualRank_inv_mul, dualRank_band hpq.ne',
    show dualRank (dualGarside n) = ((n - 1 : ℕ) : ℤ) from toAdd_exponentSum_dualGarside n]
    at hcard
  let f : Quotient (Perm.SameCycle.setoid (toPerm n ((band q p)⁻¹ * dualGarside n))) → Bool :=
    Quotient.lift (fun z => decide (p < z ∧ z ≤ q))
      fun a b hab => decide_eq_decide.2 (sameCycle_band_inv_mul_dualGarside hpq hab)
  have hf : Function.Surjective f := by
    rintro (_ | _)
    · exact ⟨Quotient.mk _ p, decide_eq_false fun h => lt_irrefl p h.1⟩
    · exact ⟨Quotient.mk _ q, decide_eq_true ⟨hpq, le_rfl⟩⟩
  have hbij := hf.bijective_of_nat_card_le (by
    rw [Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
    have := q.isLt
    omega)
  exact Quotient.exact (hbij.injective (a₁ := Quotient.mk _ x) (a₂ := Quotient.mk _ y)
    (decide_eq_decide.2 h))

end Braid.DualSimples
