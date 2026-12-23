import Canon.Bridge.Proofs.Stellar.Chains
import Mathlib.Tactic.Abel

/-!
# Top cycles under starring of edges

A cycle of a complex gives one of the complex with an edge starred at a new vertex: a simplex at
the edge becomes the two in which the new vertex stands for one of the ends.  Every cycle of the
starred complex comes from exactly one cycle in this way, and the push-forwards along choices in
the carriers are the same.

## Main results

* `Canon.Stellar.starChain`, `Canon.Stellar.IsCycle.starChain`: the cycle of the starred complex.
* `Canon.Stellar.IsCycle.push_starChain`: its push-forward.
* `Canon.Stellar.bijOn_push_starEdge`: bijective push-forwards are kept.
-/

open Function

namespace Canon.Stellar

variable {U V : Type*} {m : ℕ}

/-- Pushing the zero chain gives zero. -/
theorem push_zero (φ : U → V) : push φ (0 : (Fin m → U) →₀ ℤ) = 0 :=
  Finsupp.mapDomain_zero

/-- Pushing commutes with differences. -/
theorem push_sub (φ : U → V) (c d : (Fin m → U) →₀ ℤ) : push φ (c - d) = push φ c - push φ d :=
  map_sub (Finsupp.mapDomain.addMonoidHom _) c d

/-- Relabelling commutes with filtering by an invariant predicate. -/
theorem mapDomain_filter {ι : Type*} {p : ι → Prop} [DecidablePred p] (e : ι → ι)
    (he : Bijective e) (hp : ∀ s, p (e s) ↔ p s) (f : ι →₀ ℤ) :
    (f.filter p).mapDomain e = (f.mapDomain e).filter p := by
  refine Finsupp.ext fun t => ?_
  obtain ⟨s, rfl⟩ := he.2 t
  rw [Finsupp.mapDomain_apply he.1, Finsupp.filter_apply, Finsupp.filter_apply,
    Finsupp.mapDomain_apply he.1]
  simp only [hp]

/-- Pushing commutes with exchanging vertices. -/
theorem mapDomain_swap_push (φ : U → V) (c : (Fin (m + 1) → U) →₀ ℤ) (i j : Fin (m + 1)) :
    (push φ c).mapDomain (· ∘ Equiv.swap i j) = push φ (c.mapDomain (· ∘ Equiv.swap i j)) := by
  rw [push, push, ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  rfl

/-- Pushing commutes with forgetting the first vertex. -/
theorem mapDomain_tail_push (φ : U → V) (c : (Fin (m + 1) → U) →₀ ℤ) :
    (push φ c).mapDomain Fin.tail = push φ (c.mapDomain Fin.tail) := by
  rw [push, push, ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  rfl

/-- Pushing commutes with negation. -/
theorem push_neg (φ : U → V) (c : (Fin m → U) →₀ ℤ) : push φ (-c) = -push φ c :=
  map_neg (Finsupp.mapDomain.addMonoidHom _) c

variable [DecidableEq U] {A : Set (Finset U)} {u v w : U} {c d : (Fin (m + 1) → U) →₀ ℤ}

/-- The chain with each simplex at the edge `uv` replaced by its two halves at `w`. -/
noncomputable def starChain (u v w : U) (c : (Fin (m + 1) → U) →₀ ℤ) :
    (Fin (m + 1) → U) →₀ ℤ :=
  c.filter (fun s => ¬ {u, v} ⊆ Finset.univ.image s) +
    (push (update id u w) (c.filter fun s => {u, v} ⊆ Finset.univ.image s) +
      push (update id v w) (c.filter fun s => {u, v} ⊆ Finset.univ.image s))

namespace IsCycle

/-- Differences of cycles are cycles. -/
theorem sub (hc : IsCycle A c) (hd : IsCycle A d) : IsCycle A (c - d) where
  mapDomain_swap i j hij := by
    rw [Finsupp.mapDomain_sub, hc.mapDomain_swap i j hij, hd.mapDomain_swap i j hij]
    abel
  mapDomain_tail := by
    rw [Finsupp.mapDomain_sub, hc.mapDomain_tail, hd.mapDomain_tail, sub_zero]
  image_mem s hs := (Finset.mem_union.1 (Finsupp.support_sub hs)).elim (hc.image_mem s)
    (hd.image_mem s)

/-- Exchanging the ends of an edge changes the sign of the simplices at the edge. -/
theorem push_swap_filter (hc : IsCycle A c) (huv : u ≠ v) :
    Stellar.push (Equiv.swap u v) (c.filter fun s => {u, v} ⊆ Finset.univ.image s) =
      -c.filter fun s => {u, v} ⊆ Finset.univ.image s := by
  refine Finsupp.ext fun t => ?_
  have ht : t = Equiv.swap u v ∘ (Equiv.swap u v ∘ t) := funext fun i => by simp
  conv_lhs => rw [ht]
  rw [Stellar.push, Finsupp.mapDomain_apply (Equiv.injective _).comp_left, Finsupp.neg_apply,
    Finsupp.filter_apply, Finsupp.filter_apply]
  have hiff : {u, v} ⊆ Finset.univ.image (Equiv.swap u v ∘ t) ↔
      {u, v} ⊆ Finset.univ.image t := by
    simp [Finset.insert_subset_iff, Equiv.swap_apply_eq_iff, and_comm]
  simp only [hiff]
  split_ifs with h
  · by_cases hinj : Injective t
    · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_image,
        Finset.mem_univ, true_and] at h
      obtain ⟨⟨i, hi⟩, j, hj⟩ := h
      have hij : i ≠ j := fun e => huv (hi.symm.trans (e ▸ hj))
      have he : Equiv.swap u v ∘ t = t ∘ Equiv.swap i j := by
        rw [← hi, ← hj]
        refine funext fun l => ?_
        rcases eq_or_ne l i with rfl | hl
        · simp
        rcases eq_or_ne l j with rfl | hl'
        · simp
        simp [Equiv.swap_apply_of_ne_of_ne hl hl',
          Equiv.swap_apply_of_ne_of_ne (hinj.ne hl) (hinj.ne hl')]
      rw [he, hc.apply_swap hij]
    · rw [hc.eq_zero_of_not_injective hinj,
        hc.eq_zero_of_not_injective fun h' => hinj h'.of_comp, neg_zero]
  · exact neg_zero.symm

/-- Starring takes cycles to cycles. -/
theorem starChain (hc : IsCycle A c) (huv : u ≠ v) (hwu : w ≠ u) (hwv : w ≠ v)
    (hw : w ∉ verts A) : IsCycle (starEdge u v w A) (Stellar.starChain u v w c) where
  mapDomain_swap i j hij := by
    have hp : ∀ s : Fin (m + 1) → U, ({u, v} ⊆ Finset.univ.image (s ∘ Equiv.swap i j)) ↔
        {u, v} ⊆ Finset.univ.image s := fun s => by
      rw [← Finset.image_image, Finset.image_univ_equiv]
    have he := (Equiv.swap i j).bijective
    have hb : Bijective fun s : Fin (m + 1) → U => s ∘ Equiv.swap i j :=
      ⟨(he.2.injective_comp_right), fun s => ⟨s ∘ Equiv.swap i j, funext fun x => by simp⟩⟩
    simp only [Stellar.starChain, Finsupp.mapDomain_add, mapDomain_swap_push]
    rw [mapDomain_filter _ hb (fun s => not_congr (hp s)), mapDomain_filter _ hb hp,
      hc.mapDomain_swap i j hij]
    simp only [Finsupp.filter_neg, push_neg]
    abel
  mapDomain_tail := by
    classical
    set c₂ := c.filter fun s => {u, v} ⊆ Finset.univ.image s
    set c₀ := c.filter fun s => ¬ {u, v} ⊆ Finset.univ.image s
    set T := c₂.mapDomain Fin.tail with hT
    have hsum : c₀.mapDomain Fin.tail + T = 0 := by
      rw [hT, ← Finsupp.mapDomain_add, add_comm c₀, Finsupp.filter_add_filter_not,
        hc.mapDomain_tail]
    have hone : ∀ r ∈ T.support, u ∈ Finset.univ.image r ∧ v ∉ Finset.univ.image r ∨
        v ∈ Finset.univ.image r ∧ u ∉ Finset.univ.image r := by
      intro r hr
      have hboth : ¬ (u ∈ Finset.univ.image r ∧ v ∈ Finset.univ.image r) := by
        intro hb
        refine Finsupp.mem_support_iff.1 hr ?_
        have h := DFunLike.congr_fun hsum r
        rw [Finsupp.add_apply, Finsupp.zero_apply] at h
        by_contra hne
        have h0 : r ∈ (c₀.mapDomain Fin.tail).support :=
          Finsupp.mem_support_iff.2 fun h0 => hne (by omega)
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support h0)
        rw [Finsupp.support_filter, Finset.mem_filter] at hs
        refine hs.2 (Finset.insert_subset ?_ (Finset.singleton_subset_iff.2 ?_))
        all_goals
          first
            | (obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hb.1
               exact Finset.mem_image.2 ⟨i.succ, Finset.mem_univ _, hi⟩)
            | (obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hb.2
               exact Finset.mem_image.2 ⟨i.succ, Finset.mem_univ _, hi⟩)
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hr)
      rw [Finsupp.support_filter, Finset.mem_filter, Finset.insert_subset_iff,
        Finset.singleton_subset_iff] at hs
      have key : ∀ x, x ∈ Finset.univ.image s → x = s 0 ∨ x ∈ Finset.univ.image (Fin.tail s) := by
        intro x hx
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
        exact Fin.cases (Or.inl rfl)
          (fun i => Or.inr (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩)) i
      rcases key u hs.2.1 with hu | hu
      · rcases key v hs.2.2 with hv | hv
        · exact absurd (hu.trans hv.symm) huv
        · exact Or.inr ⟨hv, fun h => hboth ⟨h, hv⟩⟩
      · exact Or.inl ⟨hu, fun h => hboth ⟨hu, h⟩⟩
    set Tu := T.filter fun r => u ∈ Finset.univ.image r
    set Tv := T.filter fun r => ¬ u ∈ Finset.univ.image r
    have hTuv : Tu + Tv = T := Finsupp.filter_add_filter_not _ _
    have hUv : Stellar.push (update id u w) Tv = Tv := by
      conv_rhs => rw [← push_id Tv]
      refine push_congr fun r hr => funext fun i => update_of_ne (fun e => ?_) _ _
      rw [Finsupp.support_filter, Finset.mem_filter] at hr
      exact hr.2 (e ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))
    have hVu : Stellar.push (update id v w) Tu = Tu := by
      conv_rhs => rw [← push_id Tu]
      refine push_congr fun r hr => funext fun i => update_of_ne (fun e => ?_) _ _
      rw [Finsupp.support_filter, Finset.mem_filter] at hr
      rcases hone r hr.1 with h | h
      · exact h.2 (e ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))
      · exact h.2 hr.2
    have hσ : Stellar.push (Equiv.swap u v) Tu = -Tv := by
      have hTσ : Stellar.push (Equiv.swap u v) T = -T := by
        rw [hT, ← mapDomain_tail_push, hc.push_swap_filter huv]
        exact map_neg (Finsupp.mapDomain.addMonoidHom _) _
      refine Finsupp.ext fun r => ?_
      obtain ⟨r, rfl⟩ : ∃ r', Equiv.swap u v ∘ r' = r :=
        ⟨Equiv.swap u v ∘ r, funext fun i => by simp⟩
      have hiff : u ∈ Finset.univ.image (Equiv.swap u v ∘ r) ↔ v ∈ Finset.univ.image r := by
        simp [Equiv.swap_apply_eq_iff]
      have h := DFunLike.congr_fun hTσ (Equiv.swap u v ∘ r)
      rw [Stellar.push, Finsupp.mapDomain_apply (Equiv.injective _).comp_left,
        Finsupp.neg_apply] at h ⊢
      rw [Finsupp.filter_apply, Finsupp.filter_apply]
      simp only [hiff]
      by_cases hr : r ∈ T.support
      · rcases hone r hr with h' | h'
        · rw [if_pos h'.1, if_pos h'.2, h]
        · rw [if_neg h'.2, if_neg (not_not.2 h'.1), neg_zero]
      · have h0 := Finsupp.notMem_support_iff.1 hr
        split_ifs <;> omega
    have hVv : Stellar.push (update id v w) Tv = -Stellar.push (update id u w) Tu := by
      have : Tv = -Stellar.push (Equiv.swap u v) Tu := by rw [hσ, neg_neg]
      rw [this, push_neg, push_push]
      refine congrArg Neg.neg (push_congr fun r hr => funext fun i => ?_)
      rw [Finsupp.support_filter, Finset.mem_filter] at hr
      have hiv : r i ≠ v := fun e => by
        rcases hone r hr.1 with h | h
        · exact h.2 (e ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))
        · exact h.2 hr.2
      rcases eq_or_ne (r i) u with e | e
      · simp [e]
      · simp [Equiv.swap_apply_of_ne_of_ne e hiv, update_of_ne e, update_of_ne hiv]
    show (c₀ + (Stellar.push (update id u w) c₂ + Stellar.push (update id v w) c₂)).mapDomain
      Fin.tail = 0
    rw [Finsupp.mapDomain_add, Finsupp.mapDomain_add, mapDomain_tail_push, mapDomain_tail_push,
      ← hT, eq_neg_of_add_eq_zero_left hsum, ← hTuv, push_add, push_add, hUv, hVu, hVv]
    abel
  image_mem s hs := by
    have hmem : ∀ s : Fin (m + 1) → U, ∀ x ∈ Finset.univ.image s, s ∈ c.support → x ≠ w :=
      fun s x hx hs e => hw ⟨_, hc.image_mem s hs, e ▸ hx⟩
    rcases Finset.mem_union.1 (Finsupp.support_add hs) with hs | hs
    · rw [Finsupp.support_filter, Finset.mem_filter] at hs
      refine ⟨hs.2, ?_⟩
      rw [if_neg fun h => hmem s w h hs.1 rfl]
      exact hc.image_mem s hs.1
    · rcases Finset.mem_union.1 (Finsupp.support_add hs) with hs | hs <;>
      · obtain ⟨s, hs', rfl⟩ := exists_of_mem_support_push hs
        rw [Finsupp.support_filter, Finset.mem_filter, Finset.insert_subset_iff,
          Finset.singleton_subset_iff] at hs'
        obtain ⟨hs, hu, hv⟩ := hs'
        have hA := hc.image_mem s hs
        have hw' := hmem s w
        refine ⟨?_, ?_⟩
        · intro h
          simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_image,
            comp_apply, update_apply, id] at h
          grind
        · rw [if_pos (by
            simp only [Finset.mem_image, comp_apply, update_apply, id] at hu hv ⊢
            grind)]
          convert hA using 1
          ext x
          simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton,
            Finset.mem_image, Finset.mem_univ, true_and, comp_apply, update_apply, id] at hu hv ⊢
          grind

/-- A choice of vertices that agrees on the new vertex and one end gives the same push-forward
after starring. -/
theorem push_starChain [DecidableEq V] (hc : IsCycle A c) (huv : u ≠ v) {φ : U → V}
    (hφ : φ w = φ u) : Stellar.push φ (Stellar.starChain u v w c) = Stellar.push φ c := by
  have h1 : φ ∘ update id u w = φ := funext fun x => by
    rcases eq_or_ne x u with rfl | hx
    · simp [hφ]
    · simp [update_of_ne hx]
  have h2 : (φ ∘ update id v w) ∘ Equiv.swap u v = φ ∘ update id v w := funext fun x => by
    rcases eq_or_ne x u with rfl | hx
    · simp [hφ, update_of_ne huv]
    rcases eq_or_ne x v with rfl | hx'
    · simp [hφ, update_of_ne huv]
    · simp [Equiv.swap_apply_of_ne_of_ne hx hx']
  rw [Stellar.starChain, push_add, push_add, push_push, push_push, h1]
  have hzero : Stellar.push (φ ∘ update id v w)
      (c.filter fun s => {u, v} ⊆ Finset.univ.image s) = 0 := by
    have h := congrArg (Stellar.push (φ ∘ update id v w)) (hc.push_swap_filter huv)
    rw [push_push, h2, push_neg] at h
    refine Finsupp.ext fun t => ?_
    have h' := DFunLike.congr_fun h t
    rw [Finsupp.neg_apply] at h'
    rw [Finsupp.zero_apply]
    omega
  rw [hzero, add_zero, ← push_add]
  exact congrArg _ ((add_comm (c.filter _) _).trans (Finsupp.filter_add_filter_not _ _))

/-- A cycle of the starred complex that vanishes when the new vertex goes to an end is zero. -/
theorem eq_zero_of_push_eq_zero (hd : IsCycle (starEdge u v w A) d)
    (hdim : ∀ M ∈ A, M.card ≤ m + 1) (huv : u ≠ v) (hwu : w ≠ u) (hwv : w ≠ v)
    (h : Stellar.push (update id w u) d = 0) : d = 0 := by
  -- a simplex at the new vertex without one end has the other end
  have hend : ∀ s ∈ d.support, w ∈ Finset.univ.image s → u ∈ Finset.univ.image s ∨
      v ∈ Finset.univ.image s := by
    intro s hs hsw
    by_contra hc
    rw [not_or] at hc
    have hA := (hd.image_mem s hs).2
    rw [if_pos hsw] at hA
    have := hdim _ hA
    rw [Finset.card_union_of_disjoint, Finset.card_erase_of_mem hsw,
      Finset.card_image_of_injective _ (hd.injective_of_mem_support hs), Finset.card_pair huv,
      Finset.card_univ, Fintype.card_fin] at this
    · omega
    · rw [Finset.disjoint_right]
      intro x hx hx'
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hc.1 (Finset.mem_of_mem_erase hx')
      · exact hc.2 (Finset.mem_singleton.1 hx ▸ Finset.mem_of_mem_erase hx')
  -- the simplices without both
  have hno : ∀ s, ¬ (w ∈ Finset.univ.image s ∧ u ∈ Finset.univ.image s) → d s = 0 := by
    intro s hn
    by_contra hs
    have hs' := Finsupp.mem_support_iff.2 hs
    have huvs := (hd.image_mem s hs').1
    have hval := DFunLike.congr_fun h (update id w u ∘ s)
    rw [Stellar.push, Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum, Finsupp.zero_apply,
      Finset.sum_eq_single s ?_ (fun h' => absurd hs' h'), Finsupp.single_eq_same] at hval
    · exact hs hval
    intro s' hs'' hne
    refine Finsupp.single_eq_of_ne fun e => hne (funext fun i => ?_)
    have hv' := fun hw' => (hend s' hs'' hw')
    have hv := fun hw => (hend s hs' hw)
    have hs'uv := (hd.image_mem s' hs'').1
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_image,
      Finset.mem_univ, true_and] at huvs hs'uv hn hv hv'
    have hi := congrFun e i
    have hat := congrFun e
    have hinj := hd.injective_of_mem_support hs'
    have hinj' := hd.injective_of_mem_support hs''
    simp only [comp_apply, update_apply, id] at hi hat
    grind
  refine Finsupp.ext fun s => ?_
  rw [Finsupp.zero_apply]
  by_cases hn : w ∈ Finset.univ.image s ∧ u ∈ Finset.univ.image s
  · by_contra hs
    have hs' := Finsupp.mem_support_iff.2 hs
    have hinj := hd.injective_of_mem_support hs'
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hn.1
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hn.2
    have hij : i ≠ j := fun e => hwu (hi.symm.trans (e ▸ hj))
    have hsum := hd.finsum_update s j
    rw [finsum_eq_sum_of_support_subset _ (s := {u, v}) ?_, Finset.sum_pair huv,
      show update s j u = s by rw [← hj, update_eq_self], hno (update s j v) ?_, add_zero] at hsum
    · exact hs hsum
    · rintro ⟨-, hu⟩
      obtain ⟨l, -, hl⟩ := Finset.mem_image.1 hu
      rcases eq_or_ne l j with rfl | hlj
      · simp [huv.symm] at hl
      · rw [update_of_ne hlj, ← hj] at hl
        exact hlj (hinj hl)
    · intro x hx
      by_contra hxuv
      simp only [Finset.coe_pair, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hxuv
      have hd' := Finsupp.mem_support_iff.2 hx
      rcases hend (update s j x) hd' (Finset.mem_image.2
        ⟨i, Finset.mem_univ _, by rw [update_of_ne hij, hi]⟩) with hu | hv
      · obtain ⟨l, -, hl⟩ := Finset.mem_image.1 hu
        rcases eq_or_ne l j with rfl | hlj
        · exact hxuv.1 (by simpa using hl)
        · rw [update_of_ne hlj, ← hj] at hl
          exact hlj (hinj hl)
      · obtain ⟨l, -, hl⟩ := Finset.mem_image.1 hv
        rcases eq_or_ne l j with rfl | hlj
        · exact hxuv.2 (by simpa using hl)
        · rw [update_of_ne hlj] at hl
          refine (hd.image_mem s hs').1 (Finset.insert_subset hn.2 ?_)
          exact Finset.singleton_subset_iff.2 (Finset.mem_image.2 ⟨l, Finset.mem_univ _, hl⟩)
  · exact hno s hn

/-- The push-forward of a cycle of the starred complex that sends the new vertex to an end. -/
theorem push_update (hd : IsCycle (starEdge u v w A) d) (hA : IsComplex A) :
    IsCycle A (Stellar.push (update id w u) d) := by
  refine hd.push _ fun s hs => hA.mono hs.2 fun x hx => ?_
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
  rcases eq_or_ne y w with rfl | hyw
  · simp [if_pos hy]
  · rw [update_of_ne hyw]
    split_ifs
    · exact Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hyw, hy⟩)
    · exact hy

/-- Sending the new vertex to an end takes the cycles of the starred complex bijectively to the
cycles of the complex. -/
theorem bijOn_push_update (hA : IsComplex A) (hdim : ∀ M ∈ A, M.card ≤ m + 1) (huv : u ≠ v)
    (hwu : w ≠ u) (hwv : w ≠ v) (hw : w ∉ verts A) :
    Set.BijOn (Stellar.push (update id w u))
      {d : (Fin (m + 1) → U) →₀ ℤ | IsCycle (starEdge u v w A) d} {c | IsCycle A c} := by
  refine ⟨fun d hd => push_update hd hA, fun d hd d' hd' e => sub_eq_zero.1
    ((hd.sub hd').eq_zero_of_push_eq_zero hdim huv hwu hwv (by rw [push_sub, e, sub_self])),
    fun c hc => ⟨_, hc.starChain huv hwu hwv hw, ?_⟩⟩
  rw [push_starChain hc huv (by simp [update_of_ne hwu.symm])]
  conv_rhs => rw [← push_id c]
  exact push_congr fun s hs => funext fun i => update_of_ne
    (fun e => hw ⟨_, hc.image_mem s hs,
      Finset.mem_image.2 ⟨i, Finset.mem_univ i, e⟩⟩) _ _

end IsCycle

section Choice

variable [DecidableEq V] {car : U → Finset V} {K : Set (Finset V)} {φ : U → V}

/-- Starring an edge keeps bijective push-forwards to the cycles of the base. -/
theorem bijOn_push_starEdge (hA : IsComplex A) (hdim : ∀ M ∈ A, M.card ≤ m + 1) (huv : u ≠ v)
    (hwu : w ≠ u) (hwv : w ≠ v) (hw : w ∉ verts A) (hcw : car u ⊆ car w)
    (hK : ∀ M ∈ K, M.card ≤ m + 1) (hc' : Carried car K (starEdge u v w A))
    (hφ : ∀ x, φ x ∈ car x) :
    Set.BijOn (push φ) {d : (Fin (m + 1) → U) →₀ ℤ | IsCycle (starEdge u v w A) d}
        {z | IsCycle K z} ↔
      Set.BijOn (push φ) {c : (Fin (m + 1) → U) →₀ ℤ | IsCycle A c} {z | IsCycle K z} := by
  have hπ := IsCycle.bijOn_push_update (m := m) hA hdim huv hwu hwv hw
  have heq : Set.EqOn (push φ) (push φ ∘ push (update id w u))
      {d : (Fin (m + 1) → U) →₀ ℤ | IsCycle (starEdge u v w A) d} := fun d hd => by
    rw [comp_apply, push_push]
    refine hd.push_eq_push hK hc' (fun x _ => hφ x) fun x _ => ?_
    rcases eq_or_ne x w with rfl | hx
    · simpa using hcw (hφ u)
    · simpa [update_of_ne hx] using hφ x
  refine ⟨fun h => ?_, fun h => (h.comp hπ).congr heq.symm⟩
  refine ⟨fun c hc => ?_, fun c hc c' hc' e => ?_, fun z hz => ?_⟩
  · obtain ⟨d, hd, rfl⟩ := hπ.surjOn hc
    have hm := h.mapsTo hd
    rwa [heq hd] at hm
  · obtain ⟨d, hd, rfl⟩ := hπ.surjOn hc
    obtain ⟨d', hd', rfl⟩ := hπ.surjOn hc'
    rw [h.injOn hd hd' (by rw [heq hd, heq hd']; exact e)]
  · obtain ⟨d, hd, rfl⟩ := h.surjOn hz
    exact ⟨_, hπ.mapsTo hd, (heq hd).symm⟩

/-- Relabelling the vertices takes the cycles of a complex bijectively to those of its image. -/
theorem bijOn_push_image {U' : Type*} [DecidableEq U'] {e : U → U'} (he : Set.InjOn e (verts A)) :
    Set.BijOn (push e) {c : (Fin (m + 1) → U) →₀ ℤ | IsCycle A c}
      {d | IsCycle (Finset.image e '' A) d} := by
  classical
  have hvert : ∀ {c : (Fin (m + 1) → U) →₀ ℤ}, IsCycle A c → ∀ s ∈ c.support, ∀ i, s i ∈ verts A :=
    fun hc s hs i => ⟨_, hc.image_mem s hs, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  rcases isEmpty_or_nonempty U with hU | hU
  · refine ⟨fun c hc => hc.push e fun s hs => ⟨s, hs, rfl⟩,
      fun c _ c' _ _ => Finsupp.ext fun s => isEmptyElim (s 0), fun d hd => ?_⟩
    refine ⟨0, ⟨fun _ _ _ => by simp, by simp, by simp⟩, ?_⟩
    rw [push_zero]
    refine (Finsupp.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun t ht => ?_)).symm
    obtain ⟨s, hs, hst⟩ := hd.image_mem t ht
    obtain ⟨x, -, -⟩ := Finset.mem_image.1
      (hst.symm ▸ Finset.mem_image_of_mem t (Finset.mem_univ 0))
    exact isEmptyElim x
  have hinv : ∀ {c : (Fin (m + 1) → U) →₀ ℤ}, IsCycle A c →
      push (invFunOn e (verts A)) (push e c) = c := fun hc => by
    rw [push_push]
    exact (push_congr (φ := invFunOn e (verts A) ∘ e) (φ' := id) fun s hs => funext fun i =>
        he.leftInvOn_invFunOn (hvert hc s hs i)).trans
      (push_id _)
  refine ⟨fun c hc => hc.push e fun s hs => ⟨s, hs, rfl⟩,
    fun c hc c' hc' h => by rw [← hinv hc, ← hinv hc', h], fun d hd => ⟨_, hd.push
      (invFunOn e (verts A)) (K := A) ?_, ?_⟩⟩
  · rintro _ ⟨s, hs, rfl⟩
    rw [Finset.image_image]
    convert hs using 1
    conv_rhs => rw [← Finset.image_id (s := s)]
    exact Finset.image_congr fun x hx => he.leftInvOn_invFunOn ⟨s, hs, hx⟩
  · rw [push_push]
    conv_rhs => rw [← push_id d]
    refine push_congr fun t ht => funext fun i => ?_
    obtain ⟨s, hs, hst⟩ := hd.image_mem t ht
    obtain ⟨x, hx, hxi⟩ := Finset.mem_image.1
      (hst.symm ▸ Finset.mem_image_of_mem t (Finset.mem_univ i))
    exact invFunOn_eq ⟨x, ⟨s, hs, hx⟩, hxi⟩

/-- Relabelling with growing carriers keeps bijective push-forwards. -/
theorem bijOn_push_image_iff {e : U → U} (he : Set.InjOn e (verts A))
    (hcar : ∀ x ∈ verts A, car x ⊆ car (e x)) (hK : ∀ M ∈ K, M.card ≤ m + 1)
    (hc' : Carried car K (Finset.image e '' A)) (hφ : ∀ x, φ x ∈ car x) :
    Set.BijOn (push φ) {d : (Fin (m + 1) → U) →₀ ℤ | IsCycle (Finset.image e '' A) d}
        {z | IsCycle K z} ↔
      Set.BijOn (push φ) {c : (Fin (m + 1) → U) →₀ ℤ | IsCycle A c} {z | IsCycle K z} := by
  classical
  have hb := bijOn_push_image (m := m) he
  have heq : ∀ c ∈ {c : (Fin (m + 1) → U) →₀ ℤ | IsCycle A c},
      push φ (push e c) = push φ c := by
    intro c hcc
    have hd := hb.mapsTo hcc
    let φ' : U → V := fun y => if h : ∃ x ∈ verts A, e x = y then φ h.choose else φ y
    have hφ' : ∀ y, φ' y ∈ car y := fun y => by
      simp only [φ']
      split_ifs with h
      · exact congrArg car h.choose_spec.2 ▸ hcar _ h.choose_spec.1 (hφ _)
      · exact hφ y
    rw [hd.push_eq_push hK hc' (fun x _ => hφ x) (fun x _ => hφ' x), push_push]
    refine push_congr fun s hs => funext fun i => ?_
    have hx : s i ∈ verts A :=
      ⟨_, hcc.image_mem s hs, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
    have hex : ∃ x ∈ verts A, e x = e (s i) := ⟨_, hx, rfl⟩
    simp only [φ', comp_apply, dif_pos hex]
    rw [he hex.choose_spec.1 hx hex.choose_spec.2]
  refine ⟨fun h => (h.comp hb).congr heq, fun h => ?_⟩
  refine ⟨fun d hd => ?_, fun d hd d' hd' he' => ?_, fun z hz => ?_⟩
  · obtain ⟨c, hc, rfl⟩ := hb.surjOn hd
    exact (heq c hc).symm ▸ h.mapsTo hc
  · obtain ⟨c, hc, rfl⟩ := hb.surjOn hd
    obtain ⟨c', hc', rfl⟩ := hb.surjOn hd'
    rw [h.injOn hc hc' (by rw [← heq c hc, ← heq c' hc']; exact he')]
  · obtain ⟨c, hc, rfl⟩ := h.surjOn hz
    exact ⟨_, hb.mapsTo hc, heq c hc⟩

end Choice

end Canon.Stellar
