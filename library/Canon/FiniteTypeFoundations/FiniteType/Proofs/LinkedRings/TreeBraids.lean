/-
The braids of trees are removable when the braid of the linear tree is.
-/
import Canon.FiniteTypeFoundations.FiniteType.Proofs.LinkedRings.Patterns

/-!
# Braids of trees

When the Brunnian braid of a degree is removable from all lists of bands, its lower relatives are
absorbed over the patterns of the missing levels, so the braids of all trees of the degree are
removable.

## Main results

* `FiniteTypeFoundations.LinkedRings.treeSubgroup_le_removable`
-/

open CategoryTheory MonoidalCategory
open Canon (BraidGroup BraidWord)
open Canon.BraidGroup (ofWord toPerm natGen inclusion shift doubleLast insertBeforeLast lastLoops
  treeSubgroup loopTerm)
open scoped commutatorElement

universe v u

noncomputable section

namespace FiniteTypeFoundations.LinkedRings

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- Straight strands on both sides keep a braid pure. -/
private theorem toPerm_shift : ∀ {k m n : ℕ} (h : k + m ≤ n) {x : BraidGroup m},
    toPerm x = 1 → toPerm (shift k h x) = 1
  | 0, m, n, h, x, hx => by
    rw [show shift 0 h = inclusion (show m ≤ n by omega) from
      Canon.BraidGroup.hom_ext fun i => by simp]
    exact Canon.BraidGroup.toPerm_inclusion _ _ hx
  | k + 1, m, 0, h, _, _ => absurd h (by omega)
  | k + 1, m, n + 1, h, x, hx => by
    have hk := Canon.BraidGroup.toPerm_inclusion n.le_succ _
      (toPerm_shift (show k + m ≤ n by omega) hx)
    rw [shift_succ_eq_conj (show k + m ≤ n by omega), map_mul, map_mul, hk, mul_one, map_inv,
      mul_inv_cancel]

/-- The braid of the linear tree of the next degree. -/
private theorem ofWord_brunnian_succ (d : ℕ) :
    ofWord (BraidWord.brunnianWord (d + 1)) =
      ⁅inclusion (d + 2).le_succ (ofWord (BraidWord.brunnianWord d)),
        natGen (d + 3) (d + 1) ^ 2⁆ := by
  have e : Canon.BraidGroup.lastLoop (d + 2) (Fin.last (d + 1)) = natGen (d + 3) (d + 1) ^ 2 :=
    Canon.BraidGroup.lastLoop_last
  have he : ((List.finRange (d + 2)).filter fun j => decide (Fin.last (d + 1) < j)) = [] :=
    List.filter_eq_nil_iff.2 fun j _ => by simp [Fin.le_last]
  have hl : BraidWord.lastClasp (Fin.last (d + 1)) =
      [(Fin.last (d + 1), true), (Fin.last (d + 1), true)] := by
    simp only [BraidWord.lastClasp, he, List.reverse_nil, List.map_nil, List.nil_append,
      List.append_nil]
  rw [← e, ← BraidWord.ofWord_grow, hl]
  rfl

private theorem ofWord_brunnian_zero :
    ofWord (BraidWord.brunnianWord 0) = natGen 2 0 ^ 2 := by
  simp [BraidWord.brunnianWord, ofWord, Canon.BraidGroup.natGen_of_lt, pow_two]

/-- The braid of a linear tree is pure. -/
theorem toPerm_brunnian : ∀ d, toPerm (ofWord (BraidWord.brunnianWord d)) = 1
  | 0 => by rw [ofWord_brunnian_zero, Canon.BraidGroup.toPerm_natGen_sq]
  | d + 1 => by
    rw [ofWord_brunnian_succ, map_commutatorElement, Canon.BraidGroup.toPerm_natGen_sq,
      commutatorElement_one_right]

/-- The braid of the linear tree of the next degree, shifted. -/
private theorem shift_brunnian_succ (k d : ℕ) :
    shift k (le_refl (k + (d + 3))) (ofWord (BraidWord.brunnianWord (d + 1))) =
      ⁅inclusion (k + (d + 2)).le_succ
          (shift k (le_refl (k + (d + 2))) (ofWord (BraidWord.brunnianWord d))),
        natGen (k + (d + 3)) (k + (d + 1)) ^ 2⁆ := by
  have hi : (shift k (le_refl (k + (d + 3)))).comp (inclusion (d + 2).le_succ) =
      (inclusion (k + (d + 2)).le_succ).comp (shift k (le_refl (k + (d + 2)))) :=
    Canon.BraidGroup.hom_ext fun i => by simp
  rw [ofWord_brunnian_succ, map_commutatorElement, map_pow,
    Canon.BraidGroup.shift_natGen _ (show d + 1 < d + 3 - 1 by omega)]
  exact congrArg (⁅·, _⁆) (DFunLike.congr_fun hi _)

private theorem shift_brunnian_zero (k : ℕ) :
    shift k (le_refl (k + 2)) (ofWord (BraidWord.brunnianWord 0)) = natGen (k + 2) k ^ 2 := by
  rw [ofWord_brunnian_zero, map_pow, Canon.BraidGroup.shift_natGen _ (show 0 < 2 - 1 by omega)]
  rfl

private theorem natGen_sq_conj {K : ℕ} :
    natGen (K + 3) (K + 1) * natGen (K + 3) K ^ 2 * (natGen (K + 3) (K + 1))⁻¹ =
      (natGen (K + 3) K)⁻¹ * natGen (K + 3) (K + 1) ^ 2 * natGen (K + 3) K := by
  have hb : natGen (K + 3) K * natGen (K + 3) (K + 1) * natGen (K + 3) K =
      natGen (K + 3) (K + 1) * natGen (K + 3) K * natGen (K + 3) (K + 1) :=
    Canon.BraidGroup.natGen_braid (by omega)
  set s := natGen (K + 3) K
  set u := natGen (K + 3) (K + 1)
  rw [← conj_pow, show u * s * u⁻¹ = s⁻¹ * u * s by
    calc u * s * u⁻¹ = s⁻¹ * (s * u * s) * u⁻¹ := by group
      _ = _ := by rw [hb]; group]
  simp [pow_two, mul_assoc]

/-- The double of the shifted braid of a linear tree is the braid with a strand inserted, between
braids away from the last strand. -/
private theorem exists_double_eq (k d : ℕ) :
    ∃ P R : BraidGroup (k + (d + 1) + 1), toPerm P = 1 ∧ toPerm R = 1 ∧
      doubleLast (k + (d + 1))
          (shift k (le_refl (k + (d + 2))) (ofWord (BraidWord.brunnianWord d))) =
        inclusion (k + (d + 1) + 1).le_succ P *
          insertBeforeLast (k + (d + 1) + 1)
            (shift k (le_refl (k + (d + 2))) (ofWord (BraidWord.brunnianWord d))) *
          inclusion (k + (d + 1) + 1).le_succ R := by
  rcases d with _ | e
  · refine ⟨natGen (k + 2) k ^ 2, 1, Canon.BraidGroup.toPerm_natGen_sq _ _, map_one _, ?_⟩
    rw [shift_brunnian_zero, Canon.BraidGroup.doubleLast_natGen_sq,
      Canon.BraidGroup.insertBeforeLast_apply, map_pow,
      Canon.BraidGroup.inclusion_natGen (k + 2).le_succ (show k < k + 2 - 1 by omega),
      natGen_sq_conj, map_one, mul_one]
    group
  set K := k + (e + 1)
  set y := shift k (le_refl (k + (e + 2))) (ofWord (BraidWord.brunnianWord e))
  set a := natGen (K + 2) K ^ 2
  have hy : toPerm y = 1 :=
    toPerm_shift _ (toPerm_brunnian e)
  have ha : toPerm a = 1 := Canon.BraidGroup.toPerm_natGen_sq _ _
  have hY : toPerm (inclusion (K + 1).le_succ y) = 1 := Canon.BraidGroup.toPerm_inclusion _ _ hy
  have keep : ∀ {z : BraidGroup (K + 2)}, toPerm z = 1 →
      toPerm z (Fin.last (K + 1)) = Fin.last (K + 1) := fun hz => by rw [hz]; rfl
  refine ⟨⁅inclusion (K + 1).le_succ y, a⁆ * a, a⁻¹, ?_, by rw [map_inv, ha, inv_one], ?_⟩
  · rw [map_mul, map_commutatorElement, ha, commutatorElement_one_right, mul_one]
  rw [shift_brunnian_succ]
  show doubleLast (K + 1) ⁅inclusion (K + 1).le_succ y, a⁆ =
    inclusion (K + 2).le_succ (⁅inclusion (K + 1).le_succ y, a⁆ * a) *
      insertBeforeLast (K + 2) ⁅inclusion (K + 1).le_succ y, a⁆ *
        inclusion (K + 2).le_succ a⁻¹
  have hc : Commute (inclusion (K + 2).le_succ (inclusion (K + 1).le_succ y))
      (natGen (K + 3) (K + 1)) := by
    rw [Canon.BraidGroup.inclusion_inclusion]
    exact Canon.BraidGroup.commute_inclusion _
      (fun a ha => Canon.BraidGroup.commute_natGen (Or.inl (by omega))) y
  rw [commutatorElement_def (inclusion (K + 1).le_succ y) a,
    Canon.BraidGroup.doubleLast_mul _ (keep (by rw [map_inv, ha, inv_one])),
    Canon.BraidGroup.doubleLast_mul _ (keep (by rw [map_inv, hY, inv_one])),
    Canon.BraidGroup.doubleLast_mul _ (keep ha), Canon.BraidGroup.doubleLast_inv (keep hY),
    Canon.BraidGroup.doubleLast_inv (keep ha), Canon.BraidGroup.doubleLast_inclusion,
    Canon.BraidGroup.doubleLast_natGen_sq, Canon.BraidGroup.insertBeforeLast_apply]
  simp only [map_mul, map_inv, a, map_pow,
    Canon.BraidGroup.inclusion_natGen (K + 2).le_succ (show K < K + 2 - 1 by omega)]
  set Y := inclusion (K + 2).le_succ (inclusion (K + 1).le_succ y)
  set s := natGen (K + 3) K
  set u := natGen (K + 3) (K + 1)
  have hu : u * s ^ 2 * u⁻¹ = s⁻¹ * u ^ 2 * s := natGen_sq_conj
  calc Y * (s * u ^ 2 * s) * Y⁻¹ * (s * u ^ 2 * s)⁻¹
      = Y * (s ^ 2 * (u * s ^ 2 * u⁻¹)) * Y⁻¹ * (s ^ 2 * (u * s ^ 2 * u⁻¹))⁻¹ := by
        rw [hu]; group
    _ = Y * s ^ 2 * Y⁻¹ * ((Y * u) * s ^ 2 * (Y * u)⁻¹) * (u * (s ^ 2)⁻¹ * u⁻¹) *
        (s ^ 2)⁻¹ := by group
    _ = _ := by rw [hc.eq]; group

variable {v w : C} {α : Type*} {Ψ : (v ⟶ w) → α} {n : ℕ}

/-- Without its last band the braid of a linear tree is trivial. -/
private theorem lastMap_unit (k d : ℕ) {L : List C} (hL : L.length = k + (d + 1)) :
    lastMap (shift k (le_refl (k + (d + 2))) (ofWord (BraidWord.brunnianWord d))) L (𝟙_ C) =
      𝟙 _ := by
  have hclasp : ∀ (K : ℕ) (L : List C), L.length = K + 1 →
      lastMap (natGen (K + 2) K ^ 2) L (𝟙_ C) = 𝟙 _ := by
    intro K L' hL'
    obtain ⟨L₀, q, rfl⟩ := (List.eq_nil_or_concat' L').resolve_left (by rintro rfl; simp at hL')
    obtain rfl : L₀.length = K := by simpa using hL'
    rw [lastMap_clasp]
    simp [Pivotal.monodromy, braiding_tensorUnit_left, braiding_tensorUnit_right]
  rcases d with _ | e
  · rw [shift_brunnian_zero]
    exact hclasp k L hL
  set K := k + (e + 1)
  have hy : toPerm (shift k (le_refl (k + (e + 2))) (ofWord (BraidWord.brunnianWord e))) = 1 :=
    toPerm_shift _ (toPerm_brunnian e)
  set y := shift k (le_refl (k + (e + 2))) (ofWord (BraidWord.brunnianWord e))
  have hY : toPerm (inclusion (K + 1).le_succ y) = 1 := Canon.BraidGroup.toPerm_inclusion _ _ hy
  have ha : toPerm (natGen (K + 2) K ^ 2) = 1 := Canon.BraidGroup.toPerm_natGen_sq _ _
  rw [shift_brunnian_succ]
  show lastMap ⁅inclusion (K + 1).le_succ y, natGen (K + 2) K ^ 2⁆ L (𝟙_ C) = _
  have hi : lastMap (natGen (K + 2) K ^ 2)⁻¹ L (𝟙_ C) = 𝟙 _ := by
    have h := (lastMap_comp_inv (C := C) ha hL (𝟙_ C)).1
    rwa [hclasp K L hL, Category.id_comp] at h
  rw [commutatorElement_def, lastMap_mul (by simp [hY, ha]) (by simp [ha]) hL, hi, Category.id_comp,
    lastMap_mul (by simp [hY, ha]) (by simp [hY]) hL, lastMap_mul hY ha hL, hclasp K L hL,
    Category.id_comp]
  exact (lastMap_comp_inv hY hL _).2

variable [LeftRigidCategory C]
variable (hB : ofWord (BraidWord.brunnianWord n) ∈ removable Ψ (n + 2))

include hB in
/-- The braid of a linear tree of degree `n - j` on the last strands is absorbed over the patterns
of level `j`. -/
theorem shift_brunnian_mem_absorbed : ∀ {j d k : ℕ}, d + j = n →
    shift k (le_refl (k + (d + 2))) (ofWord (BraidWord.brunnianWord d)) ∈
      absorbed Ψ j (k + (d + 1))
  | 0, d, k, h => by
    obtain rfl : d = n := by simpa using h
    exact removable_le_absorbed_zero _ (shift_mem_removable _ hB)
  | j + 1, d, k, h => by
    set M := k + (d + 1)
    obtain ⟨P, R, hP, hR, hdouble⟩ : ∃ P R : BraidGroup (M + 1), toPerm P = 1 ∧ toPerm R = 1 ∧ _ :=
      exists_double_eq k d
    set x := shift k (le_refl (k + (d + 2))) (ofWord (BraidWord.brunnianWord d)) with hxdef
    have hx : toPerm x = 1 :=
      toPerm_shift _ (toPerm_brunnian d)
    have hd : toPerm (doubleLast M x) = 1 := by
      rw [hdouble, map_mul, map_mul, Canon.BraidGroup.toPerm_inclusion _ _ hP,
        Canon.BraidGroup.toPerm_inclusion _ _ hR, Canon.BraidGroup.insertBeforeLast_apply]
      simp [Canon.BraidGroup.toPerm_inclusion _ _ hx]
    refine mem_absorbed_succ hx hd (fun L hL => lastMap_unit k d hL) ?_
    set A := natGen (M + 3) (M + 1) ^ 2
    have comm : ∀ b : BraidGroup (M + 1),
        Commute (inclusion (M + 2).le_succ (inclusion (M + 1).le_succ b)) A := fun b => by
      rw [Canon.BraidGroup.inclusion_inclusion]
      exact (Canon.BraidGroup.commute_inclusion _
        (fun a ha => Canon.BraidGroup.commute_natGen (Or.inl (by omega))) b).pow_right 2
    -- the commutator of the inserted braid is a conjugate of the next one
    have hins : ⁅inclusion (M + 2).le_succ (insertBeforeLast (M + 1) x), A⁆ ∈
        absorbed Ψ j (M + 2) := by
      have key : ∀ (K : ℕ), K = M + 2 → ∀ h₁ : k + 1 + (d + 2) ≤ K,
          ⁅inclusion K.le_succ (shift (k + 1) h₁ (ofWord (BraidWord.brunnianWord d))),
            natGen (K + 1) (K - 1) ^ 2⁆ ∈ absorbed Ψ j K := by
        intro K hK h₁
        obtain rfl : K = k + 1 + (d + 2) := by omega
        have ih := shift_brunnian_mem_absorbed (j := j) (d := d + 1) (k := k + 1) (by omega)
        rw [shift_brunnian_succ] at ih
        exact ih
      have h₁ := key (M + 2) rfl (by omega)
      rw [shift_succ_eq_conj (show k + (d + 2) ≤ M + 1 by omega),
        show ascend (M + 1) = inclusion (M + 1).le_succ (ascend M) * natGen (M + 2) M from rfl]
        at h₁
      have h₂ := conj_inclusion_mem_absorbed h₁ (inclusion (M + 1).le_succ (ascend M))⁻¹
      convert h₂ using 1
      set H := inclusion (M + 2).le_succ (inclusion (M + 1).le_succ (ascend M)) with hHdef
      have hH := comm (ascend M)
      rw [map_inv, ← hHdef, inv_inv, Canon.BraidGroup.insertBeforeLast_apply]
      show _ = H⁻¹ * ⁅inclusion (M + 2).le_succ _, A⁆ * H
      simp only [map_mul, map_inv, ← hHdef, commutatorElement_def]
      set Q := inclusion (M + 2).le_succ (inclusion (M + 1).le_succ x)
      set U := inclusion (M + 2).le_succ (natGen (M + 2) M)
      calc U * Q * U⁻¹ * A * (U * Q * U⁻¹)⁻¹ * A⁻¹
          = U * Q * U⁻¹ * (H⁻¹ * A * H) * (U * Q * U⁻¹)⁻¹ * (H⁻¹ * A * H)⁻¹ := by
            rw [show H⁻¹ * A * H = A by
              rw [mul_assoc, ← (show Commute H A from hH).eq, inv_mul_cancel_left]]
        _ = H⁻¹ * (H * U * Q * (H * U)⁻¹ * A * (H * U * Q * (H * U)⁻¹)⁻¹ * A⁻¹) * H := by group
        _ = _ := by rfl
    rw [hdouble]
    set P' := inclusion (M + 2).le_succ (inclusion (M + 1).le_succ P)
    set Q := inclusion (M + 2).le_succ (insertBeforeLast (M + 1) x)
    set R' := inclusion (M + 2).le_succ (inclusion (M + 1).le_succ R)
    have h' := conj_inclusion_mem_absorbed hins (inclusion (M + 1).le_succ P)
    convert h' using 1
    simp only [map_mul, commutatorElement_def]
    show P' * Q * R' * A * (P' * Q * R')⁻¹ * A⁻¹ = P' * (Q * A * Q⁻¹ * A⁻¹) * P'⁻¹
    calc P' * Q * R' * A * (P' * Q * R')⁻¹ * A⁻¹
        = P' * Q * (R' * A) * R'⁻¹ * Q⁻¹ * P'⁻¹ * A⁻¹ := by group
      _ = P' * Q * A * Q⁻¹ * (P'⁻¹ * A⁻¹) := by rw [(show Commute R' A from comm R).eq]; group
      _ = _ := by rw [((show Commute P' A from comm P).inv_left.inv_right).eq]; group

include hB in
/-- The part of each degree on the loops is absorbed over the complementary level. -/
theorem loopTerm_le_absorbed : ∀ {d : ℕ}, d ≤ n → ∀ M, loopTerm d M ≤ absorbed Ψ (n - d) M
  | 0, _, M => by
    rw [show loopTerm 0 M = (lastLoops M).range from rfl, lastLoops,
      FreeGroup.range_lift_eq_closure, Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    obtain ⟨k, rfl⟩ : ∃ k, M = k + 1 := ⟨M - 1, by have := i.isLt; omega⟩
    have h := shift_brunnian_mem_absorbed hB (j := n) (d := 0) (k := k) (by omega)
    rw [shift_brunnian_zero] at h
    obtain ⟨b, hb, -⟩ := Canon.BraidGroup.exists_loopAction_of_le (Fin.le_last i)
    have e := Canon.BraidGroup.lastLoops_loopAction b (FreeGroup.of i)
    simp only [hb, lastLoops, FreeGroup.lift_apply_of, Canon.BraidGroup.lastLoop_last] at e
    have := conj_inclusion_mem_absorbed h b⁻¹
    rw [map_inv, e] at this
    simpa [mul_assoc] using this
  | d + 1, hd, M => by
    refine Subgroup.commutator_le.2 fun _ hY g hg => ?_
    obtain ⟨y, hy, rfl⟩ := hY
    rw [lastLoops, FreeGroup.range_lift_eq_closure] at hg
    have pure : ∀ a ∈ Subgroup.closure (Set.range (Canon.BraidGroup.lastLoop M)), toPerm a = 1 :=
      fun a ha => MonoidHom.mem_ker.1 (Canon.BraidGroup.lastLoops_range_le_pure
        (show a ∈ (lastLoops M).range by rwa [lastLoops, FreeGroup.range_lift_eq_closure]))
    induction hg using Subgroup.closure_induction with
    | one => simp
    | mem g hg =>
      obtain ⟨i, rfl⟩ := hg
      obtain ⟨K, rfl⟩ : ∃ K, M = K + 1 := ⟨M - 1, by have := i.isLt; omega⟩
      obtain ⟨b, hb, -⟩ := Canon.BraidGroup.exists_loopAction_of_le (Fin.le_last i)
      have e := Canon.BraidGroup.lastLoops_loopAction b (FreeGroup.of i)
      simp only [hb, lastLoops, FreeGroup.lift_apply_of, Canon.BraidGroup.lastLoop_last] at e
      have hy' := (Canon.BraidGroup.treeSubgroup_normal d (K + 1)).conj_mem _ hy b
      have hρ := loopTerm_le_absorbed (d := d) (by omega) (K + 1)
        (Canon.BraidGroup.doublingExcess_mem_loopTerm hy')
      rw [show n - d = n - (d + 1) + 1 by omega] at hρ
      have h := conj_inclusion_mem_absorbed
        (commutator_mem_absorbed (Canon.BraidGroup.toPerm_of_mem_treeSubgroup hy') hρ) b⁻¹
      convert h using 1
      rw [e, map_inv, map_mul, map_mul, map_inv]
      simp only [commutatorElement_def]
      group
    | mul a c ha _ iha ihc =>
      rw [show ⁅inclusion M.le_succ y, a * c⁆ = ⁅inclusion M.le_succ y, a⁆ *
          (a * ⁅inclusion M.le_succ y, c⁆ * a⁻¹) by simp only [commutatorElement_def]; group]
      exact mul_mem iha (conj_mem_absorbed ihc (pure a ha))
    | inv a ha ih =>
      rw [show ⁅inclusion M.le_succ y, a⁻¹⁆ = a⁻¹ * ⁅inclusion M.le_succ y, a⁆⁻¹ * (a⁻¹)⁻¹ by
        simp only [commutatorElement_def]; group]
      exact conj_mem_absorbed (inv_mem ih) (by rw [map_inv, pure a ha, inv_one])

include hB in
/-- **The braids of the trees of the degree are removable.** -/
theorem treeSubgroup_le_removable (hn : 1 ≤ n) : ∀ m, treeSubgroup n m ≤ removable Ψ m
  | 0 => by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    exact bot_le
  | m + 1 => by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    refine Subgroup.normalClosure_le_normal fun x hx => absorbed_zero_le_removable _ ?_
    simpa using loopTerm_le_absorbed hB (d := k + 1) le_rfl m hx

end FiniteTypeFoundations.LinkedRings

end
