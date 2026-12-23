/-
Recognition of the projective special linear Lie superalgebras by their roots.
-/
import Canon.Lemmas.ComparisonTheorems.BasicClassical.Recognition
import Canon.Lemmas.LieSuper.Kac.RootLaws

/-!
# Recognition of `psl(n|n)` by its roots, for `n ≥ 3`

The roots of `psl(n|n)` are the differences of `n + n` vectors, as for the matrices of
supertrace zero, but the space that they span has one dimension less.  For `n ≥ 3` this makes no
difference for the brackets: the sum of two roots is a root only where it is one for the matrices,
with the single exception of two odd roots of `psl(3|3)` whose sum is an odd root, and there the
bracket vanishes because it is even.

## Main statements

* `ComparisonTheorems.BasicClassical.isPsl_of_rootSet`: a simple metrized Lie superalgebra whose root
  spaces are lines and whose roots are those of `sl(n|n)`, `n ≥ 3`, is isomorphic to `psl(n|n)`.
-/

open Matrix LieSuperalgebraB LieSuper

namespace ComparisonTheorems.BasicClassical

variable {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L]
  {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L} {H : Submodule K L}

section Combinatorics

variable [CharZero K] {I : Type*} [DecidableEq I] {ε : I → ZMod 2}

/-- A sign is not zero. -/
theorem sign_ne_zero (K : Type*) [Field K] (a : ZMod 2) : sign K a ≠ 0 := fun h0 => by
  have h1 := sign_mul_self K a
  rw [h0, mul_zero] at h1
  exact zero_ne_one h1

/-- The diagonals of two pairs `(i, j)` and `(l, m)` with `j ≠ l` and `i ≠ m` do not add up to a
constant when there are at least five indices. -/
theorem signedDiag_add_ne [Fintype I] (hI : 5 ≤ Fintype.card I) {i j l m : I} (hij : i ≠ j)
    (him : i ≠ m) (h : ∀ p q, signedDiag K ε i j p + signedDiag K ε l m p =
      signedDiag K ε i j q + signedDiag K ε l m q) : False := by
  obtain ⟨q, hq⟩ : ∃ q, q ∉ ({i, j, l, m} : Finset I) := by
    by_contra hcon
    push Not at hcon
    have h1 : (Finset.univ : Finset I).card ≤ 4 :=
      (Finset.card_le_card fun q _ => hcon q).trans Finset.card_le_four
    rw [Finset.card_univ] at h1
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
  have h1 := h i q
  simp only [signedDiag, if_true, if_neg hij, if_neg him, if_neg hq.1, if_neg hq.2.1,
    if_neg hq.2.2.1, if_neg hq.2.2.2, mul_zero, sub_zero, add_zero, mul_one] at h1
  split_ifs at h1 with h2
  · subst h2
    have h3 : (2 : K) * sign K (ε i) = 0 := by linear_combination h1
    exact mul_ne_zero two_ne_zero (sign_ne_zero K _) h3
  · exact sign_ne_zero K (ε i) (by linear_combination h1)

/-- For two pairs `(i, j)` and `(l, m)` with `j ≠ l` and `i ≠ m` and a third pair `(s, t)` of the
total degree of the first two, the diagonals of the first two do not add up to that of the third
plus a constant, when there are at least six indices. -/
theorem signedDiag_add_sub_ne [Fintype I] (hI : 6 ≤ Fintype.card I) {i j l m s t : I}
    (hij : i ≠ j) (hlm : l ≠ m) (hst : s ≠ t) (hjl : j ≠ l) (him : i ≠ m)
    (hpar : ε s + ε t = (ε i + ε j) + (ε l + ε m))
    (h : ∀ p q, signedDiag K ε i j p + signedDiag K ε l m p - signedDiag K ε s t p =
      signedDiag K ε i j q + signedDiag K ε l m q - signedDiag K ε s t q) : False := by
  by_cases hex : ∃ q, q ∉ ({i, j, l, m, s, t} : Finset I)
  · obtain ⟨q, hq⟩ := hex
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
    obtain ⟨hqi, hqj, hql, hqm, hqs, hqt⟩ := hq
    have hq0 : signedDiag K ε i j q + signedDiag K ε l m q - signedDiag K ε s t q = 0 := by
      simp only [signedDiag, if_neg hqi, if_neg hqj, if_neg hql, if_neg hqm, if_neg hqs,
        if_neg hqt, mul_zero, sub_zero, add_zero]
    -- a first index of one of the first two pairs is the first index of the third
    have key : ∀ a b : I, sign K (ε a) + sign K (ε b) * (if a = b then 1 else 0) -
        (sign K (ε s) * (if a = s then 1 else 0) - sign K (ε t) * (if a = t then 1 else 0)) = 0 →
        a = s := by
      intro a b hab
      by_contra has
      rw [if_neg has, mul_zero, zero_sub, sub_neg_eq_add] at hab
      have ha := sign_ne_zero K (ε a)
      split_ifs at hab with h1 h2 h2
      · subst h1 h2
        exact mul_ne_zero three_ne_zero ha (by linear_combination hab)
      · subst h1
        exact mul_ne_zero two_ne_zero ha (by linear_combination hab)
      · subst h2
        exact mul_ne_zero two_ne_zero ha (by linear_combination hab)
      · exact ha (by linear_combination hab)
    have h1 : i = s := key i l (by
      have h2 := (h i q).trans hq0
      simpa only [signedDiag, if_true, if_neg hij, if_neg him, mul_one, mul_zero, sub_zero]
        using h2)
    have h2 : l = s := key l i (by
      have h2 := (h l q).trans hq0
      simp only [signedDiag, if_true, if_neg hlm, if_neg (Ne.symm hjl), mul_one, mul_zero,
        sub_zero] at h2
      linear_combination h2)
    have h3 := (h i q).trans hq0
    subst h1 h2
    simp only [signedDiag, if_true, if_neg hij, if_neg him, if_neg hst, mul_one, mul_zero,
      sub_zero] at h3
    exact sign_ne_zero K (ε l) (by linear_combination h3)
  · push Not at hex
    -- the six indices are different
    let f : Fin 6 → I := ![i, j, l, m, s, t]
    have hf : Function.Surjective f := by
      intro q
      have hq := hex q
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩, ⟨5, rfl⟩]
    have hcard : Fintype.card (Fin 6) = Fintype.card I :=
      le_antisymm (by rwa [Fintype.card_fin]) (Fintype.card_le_of_surjective f hf)
    have hinj : Function.Injective f :=
      ((Fintype.bijective_iff_surjective_and_card f).2 ⟨hf, hcard⟩).1
    have hil : i ≠ l := hinj.ne (by decide : (0 : Fin 6) ≠ 2)
    have his : i ≠ s := hinj.ne (by decide : (0 : Fin 6) ≠ 4)
    have hit : i ≠ t := hinj.ne (by decide : (0 : Fin 6) ≠ 5)
    have hjm : j ≠ m := hinj.ne (by decide : (1 : Fin 6) ≠ 3)
    have hjs : j ≠ s := hinj.ne (by decide : (1 : Fin 6) ≠ 4)
    have hjt : j ≠ t := hinj.ne (by decide : (1 : Fin 6) ≠ 5)
    have hls : l ≠ s := hinj.ne (by decide : (2 : Fin 6) ≠ 4)
    have hlt : l ≠ t := hinj.ne (by decide : (2 : Fin 6) ≠ 5)
    have hms : m ≠ s := hinj.ne (by decide : (3 : Fin 6) ≠ 4)
    have hmt : m ≠ t := hinj.ne (by decide : (3 : Fin 6) ≠ 5)
    have h1 := h i j
    have h2 := h l m
    have h3 := h s t
    simp only [signedDiag, if_true, hij, hij.symm, hlm, hlm.symm, hst, hst.symm, hjl, hjl.symm,
      him, him.symm, hil, hil.symm, his, his.symm, hit, hit.symm, hjm, hjm.symm, hjs, hjs.symm,
      hjt, hjt.symm, hls, hls.symm, hlt, hlt.symm, hms, hms.symm, hmt, hmt.symm, if_false, mul_one,
      mul_zero, sub_zero, zero_sub, add_zero, zero_add, sub_neg_eq_add] at h1 h2 h3
    have h4 := congrArg (sign K) hpar
    simp only [sign_add] at h4
    have h5 := sign_mul_self K (ε i)
    have h6 := sign_mul_self K (ε l)
    have h7 := sign_mul_self K (ε s)
    have e1 : sign K (ε j) = -sign K (ε i) := by linear_combination h1
    have e2 : sign K (ε m) = -sign K (ε l) := by linear_combination h2
    have e3 : sign K (ε t) = -sign K (ε s) := by linear_combination -h3
    rw [e1, e2, e3] at h4
    have h8 : (2 : K) = 0 := by
      linear_combination -h4 - h7 - (sign K (ε l) * sign K (ε l)) * h5 - h6
    exact two_ne_zero h8

end Combinatorics

section Roots

variable [CharZero K] [FiniteDimensional K L] {n : ℕ} {ε δ : Fin (n + 1) → Module.Dual K H} {c : K}

omit [CharZero K] in
/-- The pairings of the differences of the vectors `ε i` and `δ j` are those of the matrices of
supertrace zero, when this holds for the differences `ε i - δ j`. -/
theorem weightForm_sub_sub (hH : g.IsCartanSubspace H) (h : g.IsMetrized B)
    (hform : ∀ i j k l, weightForm B H (ε i - δ j) (ε k - δ l) =
      c * ((if i = k then 1 else 0) - (if j = l then 1 else 0)))
    (i j k l : Fin (n + 1) ⊕ Fin (n + 1)) :
    weightForm B H (Sum.elim ε δ i - Sum.elim ε δ j) (Sum.elim ε δ k - Sum.elim ε δ l) =
      c * (signedDiag K (blockParity (Fin (n + 1)) (Fin (n + 1))) i j k -
        signedDiag K (blockParity (Fin (n + 1)) (Fin (n + 1))) i j l) := by
  obtain ⟨u, hu⟩ : ∃ u : Fin (n + 1) → Fin (n + 1) → Module.Dual K H, ∀ i j, u i j = ε i - δ j :=
    ⟨_, fun _ _ => rfl⟩
  have hW : ∀ i j k l, hH.weightBilin h (u i j) (u k l) =
      c * ((if i = k then 1 else 0) - (if j = l then 1 else 0)) := fun i j k l => by
    rw [hH.weightBilin_apply, hu, hu, hform]
  -- the differences with `δ 0`
  let f : Fin (n + 1) ⊕ Fin (n + 1) → Module.Dual K H :=
    Sum.elim (fun a => u a 0) (fun b => u 0 0 - u 0 b)
  have hf : ∀ i j, Sum.elim ε δ i - Sum.elim ε δ j = f i - f j := by
    rintro (i | i) (j | j) <;> simp only [f, Sum.elim_inl, Sum.elim_inr, hu] <;> abel
  have hff : ∀ i k, hH.weightBilin h (f i) (f k) =
      c * (sign K (blockParity (Fin (n + 1)) (Fin (n + 1)) i) * (if k = i then 1 else 0) +
        (if i = Sum.inr 0 then 1 else 0) + (if k = Sum.inr 0 then 1 else 0) - 1) := by
    have hcomm : ∀ a b : Fin (n + 1), (if a = b then (1 : K) else 0) = if b = a then 1 else 0 :=
      fun a b => by simp only [eq_comm]
    rintro (i | i) (k | k) <;>
      simp only [f, Sum.elim_inl, Sum.elim_inr, map_sub, LinearMap.sub_apply, hW, blockParity,
        sign_zero, sign_one, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, if_false, if_true]
    · rw [hcomm i k]
      ring
    · rw [hcomm 0 k]
      ring
    · rw [hcomm 0 k, hcomm i 0]
      ring
    · rw [hcomm 0 k, hcomm i 0, hcomm i k]
      ring
  rw [← hH.weightBilin_apply h, hf i j, hf k l]
  simp only [map_sub, LinearMap.sub_apply, hff, signedDiag]
  ring

/-- The root space of a root of degree `i` has the degree `i`. -/
theorem weightSpace_le_part_of_mem_rootSet (hH : g.IsCartanSubspace H) (h : g.IsMetrized B)
    (hz : ∀ x : L, g.bracket x = 0 → x = 0) {i : ZMod 2} {a : Module.Dual K H}
    (ha : a ∈ g.rootSet H i) : g.weightSpace H a ≤ g.part i := by
  rcases zmod_two_cases i with rfl | rfl
  · exact hH.weightSpace_le_part_zero h hz ha.1 ha.2
  · refine hH.weightSpace_le_part_one_of_inf_part_zero_eq_bot ?_
    by_contra h0
    exact hH.notMem_rootSet_one h hz ⟨ha.1, h0⟩ ha

/-- **The root spaces of `psl(n|n)` behave like the lines of the matrix units**, for `n ≥ 3`. -/
theorem isRootLines_of_rootSet (hH : g.IsCartanSubspace H) (h : g.IsMetrized B)
    (hz : ∀ x : L, g.bracket x = 0 → x = 0) (hn : 2 ≤ n) (hc : c ≠ 0)
    (hform : ∀ i j k l, weightForm B H (ε i - δ j) (ε k - δ l) =
      c * ((if i = k then 1 else 0) - (if j = l then 1 else 0)))
    (heven : ∀ v, v ∈ g.rootSet H 0 ↔
      (∃ i k, i ≠ k ∧ v = ε i - ε k) ∨ ∃ j l, j ≠ l ∧ v = δ j - δ l)
    (hodd : ∀ v, v ∈ g.rootSet H 1 ↔ ∃ i j, v = ε i - δ j ∨ v = δ j - ε i) :
    IsRootLines g B H (blockParity (Fin (n + 1)) (Fin (n + 1))) (Sum.elim ε δ) c
      fun i j => g.weightSpace H (Sum.elim ε δ i - Sum.elim ε δ j) := by
  set e : Fin (n + 1) ⊕ Fin (n + 1) → Module.Dual K H := Sum.elim ε δ with he
  set p := blockParity (Fin (n + 1)) (Fin (n + 1)) with hp
  have hroot : ∀ i j, i ≠ j → e i - e j ∈ g.rootSet H (p i + p j) := by
    rintro (i | i) (j | j) hij
    · exact (heven _).2 (Or.inl ⟨i, j, fun h1 => hij (congrArg _ h1), rfl⟩)
    · exact (hodd _).2 ⟨i, j, Or.inl rfl⟩
    · exact (hodd _).2 ⟨j, i, Or.inr rfl⟩
    · exact (heven _).2 (Or.inr ⟨i, j, fun h1 => hij (congrArg _ h1), rfl⟩)
  have hinv : ∀ (π : ZMod 2) (a : Module.Dual K H), a ∈ g.rootSet H π →
      ∃ i j, i ≠ j ∧ p i + p j = π ∧ a = e i - e j := by
    intro π a ha
    rcases zmod_two_cases π with rfl | rfl
    · rcases (heven a).1 ha with ⟨i, k, hik, rfl⟩ | ⟨j, l, hjl, rfl⟩
      · exact ⟨Sum.inl i, Sum.inl k, fun h1 => hik (Sum.inl_injective h1), rfl, rfl⟩
      · exact ⟨Sum.inr j, Sum.inr l, fun h1 => hjl (Sum.inr_injective h1), rfl, rfl⟩
    · rcases (hodd a).1 ha with ⟨i, j, rfl | rfl⟩
      · exact ⟨Sum.inl i, Sum.inr j, Sum.inl_ne_inr, rfl, rfl⟩
      · exact ⟨Sum.inr j, Sum.inl i, Sum.inr_ne_inl, rfl, rfl⟩
  have hcard : 6 ≤ Fintype.card (Fin (n + 1) ⊕ Fin (n + 1)) := by
    rw [Fintype.card_sum, Fintype.card_fin]
    omega
  have hsub := weightForm_sub_sub hH h hform
  refine ⟨hc, hsub, fun i j _ => le_rfl, fun i j hij =>
    weightSpace_le_part_of_mem_rootSet hH h hz (hroot i j hij), fun i j l _ _ _ u hu v hv => ?_,
    fun i j l m hij hlm hjl him u hu v hv => ?_, fun i j hij => ?_⟩
  · have h1 := g.bracket_mem_weightSpace hH.le_part_zero hu hv
    rwa [sub_add_sub_cancel] at h1
  · by_contra h0
    have hw := g.bracket_mem_weightSpace hH.le_part_zero hu hv
    have hpar := g.bracket_mem _ _ _ _
      (weightSpace_le_part_of_mem_rootSet hH h hz (hroot i j hij) hu)
      (weightSpace_le_part_of_mem_rootSet hH h hz (hroot l m hlm) hv)
    have key : ∀ a b, weightForm B H ((e i - e j) + (e l - e m)) (e a - e b) =
        c * ((signedDiag K p i j a + signedDiag K p l m a) -
          (signedDiag K p i j b + signedDiag K p l m b)) := fun a b => by
      rw [← hH.weightBilin_apply h, map_add, LinearMap.add_apply, hH.weightBilin_apply,
        hH.weightBilin_apply, hsub, hsub]
      ring
    by_cases hγ : (e i - e j) + (e l - e m) = 0
    · refine signedDiag_add_ne (K := K) (ε := p) (by omega) hij him (l := l) fun a b => ?_
      have h1 := key a b
      rw [hγ, ← hH.weightBilin_apply h, map_zero, LinearMap.zero_apply, eq_comm, mul_eq_zero] at h1
      exact sub_eq_zero.1 (h1.resolve_left hc)
    · obtain ⟨s, t, hst, hpst, hγst⟩ :=
        hinv _ _ ⟨hγ, (Submodule.ne_bot_iff _).2 ⟨_, ⟨hw, hpar⟩, h0⟩⟩
      refine signedDiag_add_sub_ne (K := K) hcard hij hlm hst hjl him hpst fun a b => ?_
      have h1 := key a b
      rw [hγst, hsub] at h1
      linear_combination -mul_left_cancel₀ hc h1
  · obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hroot i j hij).2
    obtain ⟨v, hv, huv⟩ := hH.exists_form_ne_zero h hu.1 hu0
    rw [neg_sub] at hv
    exact ⟨u, hu.1, v, hv, huv⟩

/-- **Recognition of `psl(n|n)` by its roots, for `n ≥ 3`.**  A simple metrized Lie superalgebra
whose root spaces are lines and whose roots, with their pairings, are those of `sl(n|n)`, is
isomorphic to `psl(n|n)`. -/
theorem isPsl_of_rootSet (hs : g.IsSimple) (hH : g.IsCartanSubspace H) (h : g.IsMetrized B)
    (hone : ∀ a : Module.Dual K H, a ≠ 0 → ∀ v ∈ g.weightSpace H a, v ≠ 0 →
      ∀ w ∈ g.weightSpace H a, ∃ t : K, w = t • v)
    (hn : 2 ≤ n) (hc : c ≠ 0)
    (hform : ∀ i j k l, weightForm B H (ε i - δ j) (ε k - δ l) =
      c * ((if i = k then 1 else 0) - (if j = l then 1 else 0)))
    (heven : ∀ v, v ∈ g.rootSet H 0 ↔
      (∃ i k, i ≠ k ∧ v = ε i - ε k) ∨ ∃ j l, j ≠ l ∧ v = δ j - δ l)
    (hodd : ∀ v, v ∈ g.rootSet H 1 ↔ ∃ i j, v = ε i - δ j ∨ v = δ j - ε i) : g.IsPsl (n + 1) := by
  have R := isRootLines_of_rootSet hH h
    (fun _ => eq_zero_of_bracket_eq_zero hs) hn hc hform heven hodd
  refine R.isPsl hs hH h (by omega) (fun i j hij u hu hu0 v hv => ?_) (eq_top_iff.2 ?_)
  · obtain ⟨t, rfl⟩ :=
      hone _ (R.sub_ne_zero (IsRootLines.exists_ne_ne (by omega)) hij) u hu hu0 v hv
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u)
  · rw [← hH.iSup_weightSpace]
    have hle : ∀ i j : Fin (n + 1) ⊕ Fin (n + 1), i ≠ j →
        g.weightSpace H (Sum.elim ε δ i - Sum.elim ε δ j) ≤ H ⊔ ⨆ i, ⨆ j, ⨆ (_ : i ≠ j),
          g.weightSpace H (Sum.elim ε δ i - Sum.elim ε δ j) := fun i j hij =>
      le_sup_of_le_right (le_iSup_of_le i (le_iSup_of_le j (le_iSup_of_le hij le_rfl)))
    refine iSup_le fun a => ?_
    by_cases ha : a = 0
    · rw [ha, hH.weightSpace_zero]
      exact le_sup_left
    by_cases ha' : g.weightSpace H a = ⊥
    · rw [ha']
      exact bot_le
    rcases hH.mem_rootSet_union_iff.2 ⟨ha, ha'⟩ with h1 | h1
    · rcases (heven a).1 h1 with ⟨i, k, hik, rfl⟩ | ⟨j, l, hjl, rfl⟩
      · exact hle (Sum.inl i) (Sum.inl k) fun h2 => hik (Sum.inl_injective h2)
      · exact hle (Sum.inr j) (Sum.inr l) fun h2 => hjl (Sum.inr_injective h2)
    · rcases (hodd a).1 h1 with ⟨i, j, rfl | rfl⟩
      · exact hle (Sum.inl i) (Sum.inr j) Sum.inl_ne_inr
      · exact hle (Sum.inr j) (Sum.inl i) Sum.inr_ne_inl

end Roots

end ComparisonTheorems.BasicClassical
