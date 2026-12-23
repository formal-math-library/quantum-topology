/-
Bistellar moves of fillings carry orientations.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Capped
import Canon.Lemmas.DefectTQFT.Pachner.Away.RelativeCycle

/-!
# Orientations along moves that keep the boundary

An orientation relative to `B` extends to a cycle of the capped complex. A bistellar move that
keeps `B` carries this cycle to one, which restricts to an orientation: on a new top simplex the
value is that of the old top simplex across the ridge they share. The boundary does not change.
So moves carry orientations, whether or not the filling is full.

* `DefectTQFT.IsOrientation.isTopCycle_capped`: the extension.
* `DefectTQFT.IsOrientation.exists_of_isExchange`: one move.
-/

open Finset Function Pachner
open DefectTQFT.Away (Agree IsTopCycle IsRelativeCycle coneCycle baseCycle)

namespace DefectTQFT

variable {V : Type*} [DecidableEq V] {B K L : Set (Finset V)} {d : ℕ}
  {ω : (Fin (d + 1) → V) → ℤ}

/-- An orientation is a relative cycle for the set of all vertices. -/
theorem IsOrientation.isRelativeCycle_univ (h : IsOrientation d B K ω) :
    IsRelativeCycle Set.univ d K ω :=
  ⟨h.mem_of_ne_zero, h.finite, h.alternating, fun _ hf => absurd (Set.subset_univ _) hf⟩

/-- An orientation extends to a cycle of the capped complex. -/
theorem IsOrientation.isTopCycle_capped (h : IsOrientation d B K ω) (hK : IsFiniteComplex K) :
    IsTopCycle d (capped B K) (coneCycle ω) := by
  have hc := h.isRelativeCycle_univ.isTopCycle_coneCycle hK
  refine ⟨fun g hg => ?_, hc.finite, hc.alternating, hc.boundary⟩
  obtain ⟨hinj, hm, -⟩ := hc.mem_of_ne_zero g hg
  refine ⟨hinj, hm, fun hn => ?_⟩
  obtain ⟨i, -, hi⟩ := mem_image.1 hn
  set τ := Equiv.swap (0 : Fin (d + 1)) i
  have hsome : ∀ k : Fin d, (g (τ k.succ)).isSome := fun k => by
    rw [Option.isSome_iff_ne_none, ← hi]
    exact fun e => Fin.succ_ne_zero k
      (τ.injective ((hinj e).trans (Equiv.swap_apply_left 0 i).symm))
  set f : Fin d → V := fun k => (g (τ k.succ)).get (hsome k)
  have hgf : g ∘ τ = Fin.cons none (some ∘ f) := funext fun k => by
    cases k using Fin.cases with
    | zero => simp [τ, hi]
    | succ k => simp [f]
  have hne : ∑ᶠ x, ω (Fin.cons x f) ≠ 0 := fun e => hg <| by
    have h0 := hc.alternating g τ
    rw [hgf, Away.coneCycle_cons_none, e, neg_zero, eq_comm, mul_eq_zero] at h0
    exact h0.resolve_left (by simp)
  have himg : eraseNone (univ.image g) = univ.image f := by
    ext x
    simp only [mem_eraseNone, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨j, hj⟩
      obtain ⟨k, hk⟩ := Fin.exists_succ_eq.2 (show τ j ≠ 0 from fun e => by
        have : j = i := τ.injective (e.trans (Equiv.swap_apply_right 0 i).symm)
        simp [this, hi] at hj)
      refine ⟨k, Option.some_injective _ ?_⟩
      simp [f, hk, τ, Equiv.swap_apply_self, hj]
    · rintro ⟨k, rfl⟩
      exact ⟨τ k.succ, (Option.some_get _).symm⟩
  exact himg ▸ by_contra fun hB => hne (h.boundary f hB)

/-- **A bistellar move carries an orientation** to one that agrees with it off the move and has
the same boundary. -/
theorem IsOrientation.exists_of_isExchange (h : IsOrientation d B K ω) (hK : IsFiniteComplex K)
    (hB : IsFiniteComplex B) (hBK : B ⊆ K) {A Q : Finset V} (hAQ : IsExchange K A Q)
    (hadm : IsAdmissible (some (d + 1)) K A Q) (hA : A ∉ B) :
    ∃ ω', IsOrientation d B (exchange K A Q) ω' ∧ Agree A Q ω ω' ∧
      ∀ f : Fin d → V, ∑ᶠ x, ω' (Fin.cons x f) = ∑ᶠ x, ω (Fin.cons x f) := by
  obtain ⟨hcard, hempty⟩ := hadm _ rfl
  have hinj : Injective (some : V → Option V) := Option.some_injective V
  have hX := isFiniteComplex_capped hK fun _ _ => hB.mem_of_subset
  obtain ⟨hex, e⟩ := isExchange_capped hAQ hBK fun t _ hm =>
    absurd (hB.mem_of_subset hm subset_union_left) hA
  rw [exchange_eq_self (fun _ _ => hB.mem_of_subset) hA] at e
  have hadm' : IsAdmissible (some (d + 1)) (capped B K) (A.image some) (Q.image some) := by
    intro D hD
    obtain rfl := Option.mem_some.1 hD
    rw [card_image_of_injective _ hinj, card_image_of_injective _ hinj]
    refine ⟨hcard, fun w hAw hQw ⟨hw, hn⟩ => ?_⟩
    rw [eraseNone_union, eraseNone_image_some] at hw hn
    have hnw : none ∉ w := fun h =>
      hA (hB.mem_of_subset (hn (mem_union_right _ h)) subset_union_left)
    have h0 := hempty (eraseNone w)
      (disjoint_left.2 fun x hxA hxw => disjoint_left.1 hAw (mem_image_of_mem _ hxA)
        (mem_eraseNone.1 hxw))
      (disjoint_left.2 fun x hxQ hxw => disjoint_left.1 hQw (mem_image_of_mem _ hxQ)
        (mem_eraseNone.1 hxw)) hw
    refine eq_empty_of_forall_notMem fun x hx => ?_
    cases x with
    | none => exact hnw hx
    | some y => exact notMem_empty y (h0 ▸ mem_eraseNone.2 hx)
  obtain ⟨Ω, hΩ, hag⟩ := (h.isTopCycle_capped hK).exists_agree hX hex hadm'
  rw [← e] at hΩ
  have hbase := hΩ.isRelativeCycle_baseCycle (P := Set.univ) fun _ _ _ => Set.subset_univ _
  rw [base_capped] at hbase
  have hQK : ∀ t ∈ K, ¬Q ⊆ t := fun t ht hs => hAQ.not_mem (hK.mem_of_subset ht hs)
  have hagree : Agree A Q ω (baseCycle Ω) := by
    intro g hAg hQg
    have key : ∀ C : Finset V, C.image some ⊆ univ.image (some ∘ g) → C ⊆ univ.image g :=
      fun C hC => (image_subset_image_iff hinj).1 (by rwa [image_image])
    exact (hag (some ∘ g) (fun hs => hAg (key A hs)) fun hs => hQg (key Q hs)).trans
      (Away.coneCycle_some g)
  have hbd : ∀ f : Fin d → V,
      ∑ᶠ x, baseCycle Ω (Fin.cons x f) = ∑ᶠ x, ω (Fin.cons x f) := fun f => by
    rw [Away.finsum_baseCycle_cons hΩ, ← neg_inj, neg_neg, ← Away.coneCycle_cons_none]
    by_cases hs : A.image some ⊆ univ.image (Fin.cons none (some ∘ f) : Fin (d + 1) → Option V) ∨
        Q.image some ⊆ univ.image (Fin.cons none (some ∘ f) : Fin (d + 1) → Option V)
    swap
    · rw [not_or] at hs
      exact hag _ hs.1 hs.2
    -- at the apex neither complex has a simplex with `A` or `Q`
    have hnone : none ∈ univ.image (Fin.cons none (some ∘ f) : Fin (d + 1) → Option V) :=
      mem_image.2 ⟨0, mem_univ 0, rfl⟩
    have hmem : ∀ {M : Set (Finset V)}, B ⊆ M →
        univ.image (Fin.cons none (some ∘ f) : Fin (d + 1) → Option V) ∈ capped B M → False := by
      intro M _ hm
      rcases hs with hs | hs
      · exact hA (hB.mem_of_subset (hm.2 hnone) fun x hx =>
          mem_eraseNone.2 (hs (mem_image_of_mem _ hx)))
      · exact hQK _ (hBK (hm.2 hnone)) fun x hx =>
          mem_eraseNone.2 (hs (mem_image_of_mem _ hx))
    have hBL : B ⊆ exchange K A Q := fun t ht =>
      ⟨fun hs => hA (hB.mem_of_subset ht hs), Or.inl (hBK ht)⟩
    rw [not_not.1 (mt (fun h' => (hΩ.mem_of_ne_zero _ h').2) (hmem hBL)),
      not_not.1 (mt (fun h' => ((h.isTopCycle_capped hK).mem_of_ne_zero _ h').2) (hmem hBK))]
  refine ⟨baseCycle Ω, ⟨hbase.mem_of_ne_zero, hbase.finite, fun g hg hmem => ?_,
    hbase.alternating, fun f hf => (hbd f).trans (h.boundary f hf)⟩, hagree, hbd⟩
  by_cases hQg : Q ⊆ univ.image g
  swap
  · rw [hagree g hmem.1 hQg]
    refine h.natAbs_eq g hg (hmem.2.elim id fun hm => ?_)
    exact hK.mem_of_subset (hAQ.union_mem' hQg hm) subset_union_right
  -- a new simplex omits one vertex of `A`
  have hm := hmem.2.resolve_left fun hm => hQK _ hm hQg
  have hsub := (ssubset_of_mem_exchange hK hempty hmem.1 hm).subset
  have hcg : (univ.image g).card = d + 1 := by
    rw [card_image_of_injective _ hg, card_univ, Fintype.card_fin]
  obtain ⟨a, haA, hag'⟩ := not_subset.1 hmem.1
  have hall : insert a (univ.image g) = A ∪ Q := eq_of_subset_of_card_le
    (insert_subset (mem_union_left _ haA) hsub)
    (by rw [card_insert_of_notMem hag', hcg, card_union_of_disjoint hAQ.disjoint, hcard])
  obtain ⟨q, hq⟩ := hAQ.nonempty_right
  obtain ⟨i, -, hi⟩ := mem_image.1 (hQg hq)
  set τ := Equiv.swap (0 : Fin (d + 1)) i
  set r : Fin d → V := Fin.tail (g ∘ τ)
  have hgr : g ∘ τ = Fin.cons q r := by
    rw [← Fin.cons_self_tail (g ∘ τ)]
    simp [τ, hi, r]
  have hinj' : Injective (Fin.cons q r : Fin (d + 1) → V) := hgr ▸ hg.comp τ.injective
  have himg : ∀ x, univ.image (Fin.cons x r : Fin (d + 1) → V) = insert x (univ.image r) :=
    fun x => by
      ext y
      simp [Fin.exists_fin_succ, eq_comm]
  have hgimg : univ.image g = insert q (univ.image r) := by
    rw [← himg, ← hgr, ← image_image, image_univ_equiv]
  have hqr : q ∉ univ.image r := fun h => by
    obtain ⟨k, -, hk⟩ := mem_image.1 h
    exact Fin.succ_ne_zero k (hinj' (show (Fin.cons q r : Fin (d + 1) → V) k.succ =
      (Fin.cons q r : Fin (d + 1) → V) 0 by simp [hk]))
  -- its ridge lies in the simplex that omits `q` instead
  have har : a ∉ univ.image r := fun h => hag' (hgimg ▸ mem_insert_of_mem h)
  have haq : a ≠ q := fun e => disjoint_left.1 hAQ.disjoint haA (e ▸ hq)
  have hold : insert a (univ.image r) ∈ K := by
    have e' : insert a (univ.image r) = A ∪ (A ∪ Q).erase q := by
      rw [← hall, hgimg, Finset.insert_comm, erase_insert (by simp [hqr, haq.symm])]
      refine (union_eq_right.2 fun y hy => ?_).symm
      have := hall.symm ▸ mem_union_left Q hy
      rw [hgimg, Finset.insert_comm] at this
      exact (mem_insert.1 this).resolve_left fun e => disjoint_left.1 hAQ.disjoint hy (e ▸ hq)
    rw [e']
    refine hAQ.union_mem' (fun hs => notMem_erase q _ (hs hq)) (hK.mem_of_subset hAQ.mem ?_)
    intro y hy
    simp only [mem_union, mem_sdiff, mem_erase] at hy
    tauto
  have hold_inj : Injective (Fin.cons a r : Fin (d + 1) → V) := by
    refine Fin.cons_injective_iff.2 ⟨fun ⟨k, hk⟩ => har (mem_image.2 ⟨k, mem_univ k, hk⟩), ?_⟩
    exact (Fin.cons_injective_iff.1 hinj').2
  have hab := h.natAbs_eq _ hold_inj ((himg a).symm ▸ hold)
  have hsum := hbd r
  have heq : baseCycle Ω (Fin.cons q r) = ω (Fin.cons a r) := by
    have hne : ∀ x, x ≠ q → x ≠ a → baseCycle Ω (Fin.cons x r) = ω (Fin.cons x r) := 
        fun x hxq hxa =>
      hagree _ (fun hs => har ((mem_insert.1 (himg x ▸ hs haA)).resolve_left (Ne.symm hxa)))
        fun hs => hqr ((mem_insert.1 (himg x ▸ hs hq)).resolve_left (Ne.symm hxq))
    have h1 : baseCycle Ω (Fin.cons a r) = 0 := by_contra fun h' => by
      refine (hbase.mem_of_ne_zero _ h').2.1 fun y hy => ?_
      rw [himg]
      have := hall.symm ▸ mem_union_left Q hy
      rw [hgimg, Finset.insert_comm] at this
      exact (mem_insert.1 this).resolve_left fun e => disjoint_left.1 hAQ.disjoint hy (e ▸ hq)
    have h2 : ω (Fin.cons q r) = 0 := by_contra fun h' => by
      refine hQK _ (h.mem_of_ne_zero _ h').2 ?_
      rwa [himg, ← hgimg]
    classical
    set s := (Away.finite_support_cons hbase.finite r).toFinset ∪
      (Away.finite_support_cons h.finite r).toFinset ∪ {q, a} with hs
    rw [finsum_eq_sum_of_support_subset _ (s := s) (fun x hx => by simp [hs, mem_support.1 hx]),
      finsum_eq_sum_of_support_subset _ (s := s) (fun x hx => by simp [hs, mem_support.1 hx]),
      ← sub_eq_zero, ← sum_sub_distrib,
      ← sum_subset (show {q, a} ⊆ s from subset_union_right) (fun x _ hx => by
        simp only [mem_insert, mem_singleton, not_or] at hx
        rw [hne x hx.1 hx.2, sub_self]), sum_pair haq.symm, h1, h2] at hsum
    omega
  have hgτ := hbase.alternating g τ
  rw [hgr, heq] at hgτ
  rw [hgτ, Int.natAbs_mul, Int.units_natAbs, one_mul] at hab
  exact hab

end DefectTQFT
