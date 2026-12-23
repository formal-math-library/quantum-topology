import Canon.Lemmas.Blob.Oriented
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Span.Defs

/-! # Assembling configurations of blobs and cut points

Chains on pairs (finite set of blobs, finite set of cut points), whose coefficient at a pair lies
in a submodule `C S Q` that grows when an element is deleted. If every finite family of cut sets
over a fixed blob set can be coned off by one more cut point, these augmented chains are acyclic
(`exists_totalBoundary_eq`). If in addition every column over a nonempty cut set is exact relative
to a submodule `R Q` of its degree-zero part, the homology of the chains without cut points is
isomorphic to the homology of any complex `G` onto which the cut chains without blobs surject with
kernel given by `R` (`exists_homologyEquiv`).
-/

namespace BlobComplex

open Finsupp

variable {k β O F : Type*} [CommRing k] [LinearOrder β] [LinearOrder O] [AddCommGroup F]
  [Module k F]

variable (k β O F) in
/-- The differential deleting one blob or, with the sign of the number of blobs, one cut point. -/
noncomputable def totalBoundary :
    (Finset β →₀ Finset O →₀ F) →ₗ[k] (Finset β →₀ Finset O →₀ F) :=
  boundary k β (Finset O →₀ F) + Finsupp.lsum k fun S : Finset β ↦
    ((-1 : k) ^ S.card) • (Finsupp.lsingle S).comp (boundary k O F)

/-- The component of the total differential at a set of blobs. -/
theorem totalBoundary_apply (z : Finset β →₀ Finset O →₀ F) (S : Finset β) :
    totalBoundary k β O F z S = boundary k β (Finset O →₀ F) z S +
      ((-1 : k) ^ S.card) • boundary k O F (z S) := by
  classical
  rw [totalBoundary, LinearMap.add_apply, Finsupp.add_apply]
  congr 1
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, Finsupp.add_apply, hf, hg, smul_add]
  | single T c => by_cases h : T = S <;> simp [h]

/-- The total differential squares to zero. -/
theorem totalBoundary_totalBoundary (z : Finset β →₀ Finset O →₀ F) :
    totalBoundary k β O F (totalBoundary k β O F z) = 0 := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg, add_zero]
  | single S c =>
    have hQ : ∀ (T : Finset β) (e : Finset O →₀ F), totalBoundary k β O F (single T e) =
        boundary k β _ (single T e) + single T (((-1 : k) ^ T.card) • boundary k O F e) := by
      intro T e
      simp [totalBoundary]
    rw [hQ, map_add, hQ S (((-1 : k) ^ S.card) • boundary k O F c), map_smul,
      boundary_boundary, smul_zero, smul_zero, Finsupp.single_zero, add_zero, boundary_single,
      map_sum]
    have : ∑ v ∈ S, totalBoundary k β O F (single (S.erase v) (placeSign k S v • c)) =
        boundary k β _ (boundary k β _ (single S c)) +
          boundary k β _ (single S (-(((-1 : k) ^ S.card) • boundary k O F c))) := by
      rw [boundary_single, boundary_single, map_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      rw [hQ]
      congr 2
      have hc : S.card = (S.erase v).card + 1 := (Finset.card_erase_add_one hv).symm
      rw [hc, pow_succ, map_smul, smul_neg, smul_smul, smul_smul, ← neg_smul]
      congr 1
      ring
    rw [this, boundary_boundary, zero_add, ← map_add, ← Finsupp.single_add, neg_add_cancel,
      Finsupp.single_zero, map_zero]

variable (C : Finset β → Finset O → Submodule k F)

/-- The chains of total degree `n` with coefficient at each pair in the prescribed submodule. -/
def cutChains (n : ℕ) : Submodule k (Finset β →₀ Finset O →₀ F) where
  carrier := {z | ∀ S Q, z S Q ∈ C S Q ∧ (S.card + Q.card ≠ n → z S Q = 0)}
  zero_mem' := fun S Q ↦ ⟨by simp, fun _ ↦ by simp⟩
  add_mem' := fun {a b} ha hb S Q ↦ ⟨add_mem (ha S Q).1 (hb S Q).1, fun h ↦ by
    simp [(ha S Q).2 h, (hb S Q).2 h]⟩
  smul_mem' := fun r a ha S Q ↦ ⟨Submodule.smul_mem _ r (ha S Q).1, fun h ↦ by
    simp [(ha S Q).2 h]⟩

/-- The blob chains of degree `n`, with coefficient over `S` in the part without cut points. -/
def blobChains (n : ℕ) : Submodule k (Finset β →₀ F) where
  carrier := {c | ∀ S, c S ∈ C S ∅ ∧ (S.card ≠ n → c S = 0)}
  zero_mem' := fun S ↦ ⟨by simp, fun _ ↦ by simp⟩
  add_mem' := fun {a b} ha hb S ↦ ⟨add_mem (ha S).1 (hb S).1, fun h ↦ by
    simp [(ha S).2 h, (hb S).2 h]⟩
  smul_mem' := fun r a ha S ↦ ⟨Submodule.smul_mem _ r (ha S).1, fun h ↦ by simp [(ha S).2 h]⟩

variable (k β O F) in
/-- The chains all of whose cut sets are empty. -/
def uncutChains : Submodule k (Finset β →₀ Finset O →₀ F) where
  carrier := {z | ∀ S Q, Q.Nonempty → z S Q = 0}
  zero_mem' := fun S Q _ ↦ by simp
  add_mem' := fun {a b} ha hb S Q h ↦ by simp [ha S Q h, hb S Q h]
  smul_mem' := fun r a ha S Q h ↦ by simp [ha S Q h]

variable {C}

/-- A simplex with coefficient in the prescribed submodule is a chain. -/
theorem single_mem_cutChains {n : ℕ} {S : Finset β} {Q : Finset O} {x : F} (hx : x ∈ C S Q)
    (h : S.card + Q.card = n) : single S (single Q x) ∈ cutChains C n := by
  classical
  intro S' Q'
  rw [Finsupp.single_apply]
  split_ifs with hS
  · subst hS
    rw [Finsupp.single_apply]
    split_ifs with hQ
    · subst hQ
      exact ⟨hx, fun h' ↦ absurd h h'⟩
    · exact ⟨zero_mem _, fun _ ↦ rfl⟩
  · exact ⟨by simp, fun _ ↦ by simp⟩

section Monotone

variable (hS : ∀ S Q, ∀ b ∈ S, C S Q ≤ C (S.erase b) Q)
  (hQ : ∀ S Q, ∀ q ∈ Q, C S Q ≤ C S (Q.erase q))

include hS hQ in
/-- The total differential lowers the degree of chains by one. -/
theorem totalBoundary_mem {n : ℕ} {z : Finset β →₀ Finset O →₀ F} (hz : z ∈ cutChains C (n + 1)) :
    totalBoundary k β O F z ∈ cutChains C n := by
  classical
  have hsum : z = ∑ S ∈ z.support, ∑ Q ∈ (z S).support, single S (single Q (z S Q)) := by
    conv_lhs => rw [← Finsupp.sum_single z]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [← Finsupp.single_finsetSum]
    congr 1
    exact (Finsupp.sum_single (z S)).symm
  rw [hsum, map_sum]
  refine sum_mem fun S _ ↦ ?_
  rw [map_sum]
  refine sum_mem fun Q hQs ↦ ?_
  have hx := (hz S Q).1
  have hn : S.card + Q.card = n + 1 := by
    by_contra h
    exact Finsupp.mem_support_iff.1 hQs ((hz S Q).2 h)
  rw [totalBoundary, LinearMap.add_apply, boundary_single]
  refine add_mem (sum_mem fun b hb ↦ ?_) ?_
  · rw [Finsupp.smul_single]
    refine single_mem_cutChains (Submodule.smul_mem _ _ (hS S Q b hb hx)) ?_
    have := Finset.card_erase_add_one hb
    omega
  · rw [Finsupp.lsum_single, LinearMap.smul_apply, LinearMap.comp_apply, boundary_single,
      map_sum]
    refine Submodule.smul_mem _ _ (sum_mem fun q hq ↦ ?_)
    refine single_mem_cutChains (Submodule.smul_mem _ _ (hQ S Q q hq hx)) ?_
    have := Finset.card_erase_add_one hq
    omega

/-- A boundary has no component over `S` if nothing lies over sets one larger. -/
theorem boundary_apply_eq_zero {α M : Type*} [LinearOrder α] [AddCommGroup M] [Module k M]
    {z : Finset α →₀ M} {S : Finset α} (h : ∀ T : Finset α, T.card = S.card + 1 → z T = 0) :
    boundary k α M z S = 0 := by
  classical
  rw [boundary_apply]
  refine Finset.sum_eq_zero fun T _ ↦ Finset.sum_eq_zero fun v hv ↦ ?_
  split_ifs with he
  · rw [h T (by rw [← he, Finset.card_erase_add_one hv]), smul_zero]
  · rfl

include hS hQ in
/-- With a cone point over each set of blobs, the augmented chains are acyclic. -/
theorem exists_totalBoundary_eq
    (cone : ∀ (S : Finset β) (c : Finset O →₀ F), (∀ Q, c Q ∈ C S Q) →
      ∃ v, ∀ Q, v ∈ Q ∨ c Q ∈ C S (insert v Q))
    {n : ℕ} {z : Finset β →₀ Finset O →₀ F} (hz : z ∈ cutChains C n)
    (hd : totalBoundary k β O F z = 0) :
    ∃ y ∈ cutChains C (n + 1), totalBoundary k β O F y = z := by
  classical
  suffices key : ∀ (N : ℕ) (z : Finset β →₀ Finset O →₀ F), z ∈ cutChains C n →
      totalBoundary k β O F z = 0 → (∀ S : Finset β, N ≤ S.card → z S = 0) →
      ∃ y ∈ cutChains C (n + 1), totalBoundary k β O F y = z by
    refine key (n + 1) z hz hd fun S hN ↦ Finsupp.ext fun Q ↦ (hz S Q).2 ?_
    omega
  intro N
  induction N with
  | zero =>
    intro z _ _ h
    exact ⟨0, zero_mem _, by rw [map_zero]; ext1 S; exact (h S (Nat.zero_le _)).symm⟩
  | succ N ih =>
    intro z hz hd h
    choose v hv using fun S : Finset β ↦ cone S (z S) fun Q ↦ (hz S Q).1
    let top := z.support.filter fun S ↦ S.card = N
    let y : Finset β →₀ Finset O →₀ F :=
      ∑ S ∈ top, single S (((-1 : k) ^ N) • insertVertex k F (v S) (z S))
    have hy : y ∈ cutChains C (n + 1) := by
      refine sum_mem fun S _ ↦ ?_
      rw [← Finsupp.smul_single, ← Finsupp.sum_single (z S), Finsupp.sum, map_sum,
        Finsupp.single_finsetSum]
      refine Submodule.smul_mem _ _ (sum_mem fun Q hQs ↦ ?_)
      by_cases hvQ : v S ∈ Q
      · rw [insertVertex_single_of_mem hvQ, Finsupp.single_zero]
        exact zero_mem _
      rw [insertVertex_single_of_notMem hvQ]
      refine single_mem_cutChains (Submodule.smul_mem _ _ ((hv S Q).resolve_left hvQ)) ?_
      have hn : S.card + Q.card = n := by
        by_contra h'
        exact Finsupp.mem_support_iff.1 hQs ((hz S Q).2 h')
      rw [Finset.card_insert_of_notMem hvQ]
      omega
    have hyS : ∀ S : Finset β, y S =
        if S.card = N then ((-1 : k) ^ N) • insertVertex k F (v S) (z S) else 0 := by
      intro S
      simp only [y, top, Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_ite_eq',
        Finset.mem_filter, Finsupp.mem_support_iff]
      by_cases hzS : z S = 0 <;> simp [hzS]
    obtain ⟨y', hy', hdy'⟩ := ih (z - totalBoundary k β O F y)
      (sub_mem hz (totalBoundary_mem hS hQ hy))
      (by rw [map_sub, hd, totalBoundary_totalBoundary, sub_zero]) (fun S hN ↦ by
        rw [Finsupp.sub_apply, totalBoundary_apply, hyS,
          boundary_apply_eq_zero fun T hT ↦ by rw [hyS T, if_neg (by omega)], zero_add]
        rcases hN.eq_or_lt with hN | hN
        · have hzS : boundary k O F (z S) = 0 := by
            have h0 : totalBoundary k β O F z S = 0 := by rw [hd]; rfl
            rw [totalBoundary_apply, boundary_apply_eq_zero fun T hT ↦ h T (by omega),
              zero_add] at h0
            simpa [smul_smul, ← mul_pow] using congrArg (fun t ↦ ((-1 : k) ^ S.card) • t) h0
          have hc := boundary_insertVertex (v S) (z S) (k := k)
          rw [hzS, map_zero, add_zero] at hc
          rw [if_pos hN.symm, map_smul, hc, smul_smul, hN, ← mul_pow]
          simp
        · rw [if_neg (by omega), h S (by omega)]
          simp)
    refine ⟨y + y', add_mem hy hy', ?_⟩
    rw [map_add, hdy', add_sub_cancel]

omit [LinearOrder O] in
/-- The boundary in the blobs acts on each cut component separately. -/
theorem boundary_apply_column (y : Finset β →₀ Finset O →₀ F) (S : Finset β) (Q : Finset O) :
    boundary k β (Finset O →₀ F) y S Q =
      boundary k β F (mapRange.linearMap (Finsupp.lapply (R := k) Q) y) S := by
  rw [boundary_mapRange]
  rfl

variable (R : Finset O → Submodule k F)

include hS hQ in
/-- With exact columns, a relative cycle whose part without blobs lies in `R` is a relative
boundary of a chain without a part over the empty set of blobs. -/
theorem exists_sub_totalBoundary_mem_uncutChains
    (column : ∀ (Q : Finset O) (c : Finset β →₀ F), Q.Nonempty → (∀ S, c S ∈ C S Q) →
      boundary k β F c = 0 → c ∅ ∈ R Q → ∃ y : Finset β →₀ F, (∀ S, y S ∈ C S Q) ∧
      boundary k β F y = c)
    {n : ℕ} {z : Finset β →₀ Finset O →₀ F} (hz : z ∈ cutChains C n)
    (hd : totalBoundary k β O F z ∈ uncutChains k β O F) (hR : ∀ Q, Q.Nonempty → z ∅ Q ∈ R Q) :
    ∃ y ∈ cutChains C (n + 1), y ∅ = 0 ∧ z - totalBoundary k β O F y ∈ uncutChains k β O F := by
  classical
  suffices key : ∀ (N : ℕ) (z : Finset β →₀ Finset O →₀ F), z ∈ cutChains C n →
      totalBoundary k β O F z ∈ uncutChains k β O F → (∀ Q, Q.Nonempty → z ∅ Q ∈ R Q) →
      (∀ (S : Finset β) (Q : Finset O), N < Q.card → z S Q = 0) →
      ∃ y ∈ cutChains C (n + 1), y ∅ = 0 ∧ z - totalBoundary k β O F y ∈ uncutChains k β O F by
    refine key n z hz hd hR fun S Q hN ↦ (hz S Q).2 ?_
    omega
  intro N
  induction N with
  | zero =>
    intro z _ _ _ h
    exact ⟨0, zero_mem _, rfl, fun S Q hQne ↦ by simpa using h S Q hQne.card_pos⟩
  | succ N ih =>
    intro z hz hd hR h
    let col : Finset O → Finset β →₀ F := fun Q ↦
      mapRange.linearMap (Finsupp.lapply (R := k) Q) z
    have hcol : ∀ Q : Finset O, Q.card = N + 1 → ∃ y : Finset β →₀ F,
        (∀ S, y S ∈ C S Q) ∧ (∀ S, y S ≠ 0 → S.Nonempty ∧ S.card + Q.card = n + 1) ∧
          boundary k β F y = col Q := by
      intro Q hQN
      have hQne : Q.Nonempty := Finset.card_pos.1 (by omega)
      have hcyc : boundary k β F (col Q) = 0 := by
        ext1 S
        have h0 := hd S Q hQne
        rw [totalBoundary_apply, Finsupp.add_apply, Finsupp.smul_apply,
          boundary_apply_eq_zero (z := z S) (fun T hT ↦ h S T (by omega)), smul_zero,
          add_zero] at h0
        rw [boundary_apply_column] at h0
        exact h0
      obtain ⟨y, hyC, hy⟩ := column Q (col Q) hQne (fun S ↦ by simpa [col] using (hz S Q).1)
        hcyc (by simpa [col] using hR Q hQne)
      refine ⟨y.filter fun S ↦ S.Nonempty ∧ S.card + Q.card = n + 1, fun S ↦ ?_,
        fun S hS' ↦ ?_, ?_⟩
      · rw [Finsupp.filter_apply]
        split_ifs
        exacts [hyC S, zero_mem _]
      · rw [Finsupp.filter_apply] at hS'
        split_ifs at hS' with h'
        · exact h'
        · exact absurd rfl hS'
      · ext1 S
        by_cases hn : S.card + Q.card = n
        · rw [← hy, boundary_apply, boundary_apply]
          refine (Finset.sum_subset (by simp [Finsupp.support_filter]) ?_).trans
            (Finset.sum_congr rfl fun T _ ↦ Finset.sum_congr rfl fun v hv ↦ ?_)
          · intro T _ hT
            refine Finset.sum_eq_zero fun v _ ↦ ?_
            simp [Finsupp.notMem_support_iff.1 hT]
          · split_ifs with he
            · have := Finset.card_erase_add_one hv
              rw [he] at this
              rw [Finsupp.filter_apply, if_pos ⟨⟨v, hv⟩, by omega⟩]
            · rfl
        · rw [boundary_apply_eq_zero]
          · simp [col, (hz S Q).2 hn]
          · intro T hT
            rw [Finsupp.filter_apply, if_neg fun h' ↦ by omega]
    choose! yQ hyC hyn hyd using hcol
    let top := (z.support.biUnion fun S ↦ (z S).support).filter fun Q ↦ Q.card = N + 1
    let y : Finset β →₀ Finset O →₀ F :=
      ∑ Q ∈ top, mapRange.linearMap (Finsupp.lsingle (R := k) Q) (yQ Q)
    have hyS : ∀ S Q, y S Q = if Q ∈ top then yQ Q S else 0 := by
      intro S Q
      simp [y, Finsupp.finsetSum_apply, Finsupp.single_apply]
    have hy : y ∈ cutChains C (n + 1) := by
      intro S Q
      rw [hyS]
      split_ifs with hm
      · have hN := (Finset.mem_filter.1 hm).2
        refine ⟨hyC Q hN S, fun hne ↦ ?_⟩
        by_contra h'
        exact hne (hyn Q hN S h').2
      · exact ⟨zero_mem _, fun _ ↦ rfl⟩
    have hy0 : y ∅ = 0 := by
      ext1 Q
      rw [hyS, Finsupp.zero_apply]
      split_ifs with hm
      · by_contra h'
        exact Finset.not_nonempty_empty (hyn Q (Finset.mem_filter.1 hm).2 ∅ h').1
      · rfl
    have hdy : ∀ S Q, N < Q.card → totalBoundary k β O F y S Q = z S Q := by
      intro S Q hN
      rw [totalBoundary_apply, Finsupp.add_apply, Finsupp.smul_apply,
        boundary_apply_eq_zero (z := y S) fun T hT ↦ by
          rw [hyS, if_neg fun hm ↦ by have := (Finset.mem_filter.1 hm).2; omega],
        smul_zero, add_zero]
      rw [boundary_apply_column]
      by_cases hm : Q ∈ top
      · have hyc : mapRange.linearMap (Finsupp.lapply (R := k) Q) y = yQ Q := by
          ext1 T
          simp [hyS, hm]
        rw [hyc, hyd Q (Finset.mem_filter.1 hm).2]
        simp [col]
      · have hyc : mapRange.linearMap (Finsupp.lapply (R := k) Q) y = 0 := by
          ext1 T
          simp [hyS, hm]
        rw [hyc, map_zero, Finsupp.zero_apply]
        by_contra hne
        rcases (Nat.succ_le_of_lt hN).eq_or_lt with hN' | hN'
        · refine hm (Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨S, ?_, ?_⟩, hN'.symm⟩)
          · exact Finsupp.mem_support_iff.2 fun h0 ↦ hne (by simp [h0])
          · exact Finsupp.mem_support_iff.2 (Ne.symm hne)
        · exact hne (h S Q hN').symm
    obtain ⟨y', hy', hy'0, hdy'⟩ := ih (z - totalBoundary k β O F y)
      (sub_mem hz (totalBoundary_mem hS hQ hy))
      (by rw [map_sub, totalBoundary_totalBoundary, sub_zero]; exact hd)
      (fun Q hQne ↦ by
        have hy0Q : totalBoundary k β O F y ∅ Q = boundary k β _ y ∅ Q := by
          rw [totalBoundary_apply, hy0]
          simp
        by_cases hN : N < Q.card
        · simp [hdy ∅ Q hN]
        · have hm : Q ∉ top := fun hm ↦ hN (by have := (Finset.mem_filter.1 hm).2; omega)
          have hyc : mapRange.linearMap (Finsupp.lapply (R := k) Q) y = 0 := by
            ext1 T
            simp [hyS, hm]
          rw [Finsupp.sub_apply, Finsupp.sub_apply, hy0Q, boundary_apply_column, hyc, map_zero,
            Finsupp.zero_apply, sub_zero]
          exact hR Q hQne)
      (fun S Q hN ↦ by simp [hdy S Q hN])
    refine ⟨y + y', add_mem hy hy', by simp [hy0, hy'0], ?_⟩
    rw [map_add, ← sub_sub]
    exact hdy'

end Monotone

/-- The cycles in degree `n` of a complex in non-negative degrees. -/
def degreeCycles {G : ℕ → Type*} [∀ i, AddCommGroup (G i)] [∀ i, Module k (G i)]
    (dG : ∀ i, G (i + 1) →ₗ[k] G i) : ∀ n, Submodule k (G n)
  | 0 => ⊤
  | n + 1 => LinearMap.ker (dG n)

variable (C) in
/-- The cycles among the blob chains of degree `n`. -/
noncomputable def blobCycles (n : ℕ) : Submodule k (Finset β →₀ F) :=
  blobChains C n ⊓ LinearMap.ker (boundary k β F)

variable (C) in
/-- The homology in degree `n` of the blob chains. -/
abbrev BlobHomology (n : ℕ) : Type _ :=
  blobCycles C n ⧸ ((blobChains C (n + 1)).map (boundary k β F)).comap (blobCycles C n).subtype

omit [LinearOrder β] in
/-- Blob chains as chains without cut points. -/
theorem mapRange_lsingle_mem_cutChains {n : ℕ} {c : Finset β →₀ F} (hc : c ∈ blobChains C n) :
    mapRange.linearMap (Finsupp.lsingle (R := k) (∅ : Finset O)) c ∈ cutChains C n := by
  classical
  intro S Q
  simp only [mapRange.linearMap_apply, Finsupp.mapRange_apply, Finsupp.lsingle_apply,
    Finsupp.single_apply]
  split_ifs with h
  · subst h
    exact ⟨(hc S).1, fun hn ↦ (hc S).2 (by simpa using hn)⟩
  · exact ⟨zero_mem _, fun _ ↦ rfl⟩

/-- The total differential of a chain without cut points deletes blobs. -/
theorem totalBoundary_mapRange_lsingle (c : Finset β →₀ F) :
    totalBoundary k β O F (mapRange.linearMap (Finsupp.lsingle (R := k) (∅ : Finset O)) c) =
      mapRange.linearMap (Finsupp.lsingle (R := k) (∅ : Finset O)) (boundary k β F c) := by
  ext1 S
  rw [totalBoundary_apply, boundary_mapRange]
  simp [boundary_single]

omit [LinearOrder β] [LinearOrder O] in
/-- A chain without cut points comes from its part over the empty cut set. -/
theorem mapRange_lsingle_lapply_of_uncut {z : Finset β →₀ Finset O →₀ F}
    (hz : z ∈ uncutChains k β O F) :
    mapRange.linearMap (Finsupp.lsingle (R := k) (∅ : Finset O))
      (mapRange.linearMap (Finsupp.lapply (R := k) (∅ : Finset O)) z) = z := by
  classical
  ext S Q
  rcases Q.eq_empty_or_nonempty with rfl | hQ
  · simp
  · simp [hz S Q hQ, hQ.ne_empty.symm]

omit [LinearOrder β] [LinearOrder O] in
/-- The part over the empty cut set of a chain of degree `n` is a blob chain of degree `n`. -/
theorem lapply_mem_blobChains {n : ℕ} {z : Finset β →₀ Finset O →₀ F} (hz : z ∈ cutChains C n) :
    mapRange.linearMap (Finsupp.lapply (R := k) (∅ : Finset O)) z ∈ blobChains C n := by
  intro S
  refine ⟨by simpa using (hz S ∅).1, fun hn ↦ ?_⟩
  simpa using (hz S ∅).2 (by simpa using hn)

/-- Exact rows and exact columns identify the homology of the blob chains with that of the
complex `G` of cut points. -/
theorem exists_homologyEquiv (hS : ∀ S Q, ∀ b ∈ S, C S Q ≤ C (S.erase b) Q)
    (hQ : ∀ S Q, ∀ q ∈ Q, C S Q ≤ C S (Q.erase q))
    (cone : ∀ (S : Finset β) (c : Finset O →₀ F), (∀ Q, c Q ∈ C S Q) →
      ∃ v, ∀ Q, v ∈ Q ∨ c Q ∈ C S (insert v Q))
    (R : Finset O → Submodule k F)
    (column : ∀ (Q : Finset O) (c : Finset β →₀ F), Q.Nonempty → (∀ S, c S ∈ C S Q) →
      boundary k β F c = 0 → c ∅ ∈ R Q → ∃ y : Finset β →₀ F, (∀ S, y S ∈ C S Q) ∧
      boundary k β F y = c)
    {G : ℕ → Type*} [∀ i, AddCommGroup (G i)] [∀ i, Module k (G i)]
    (dG : ∀ i, G (i + 1) →ₗ[k] G i)
    (ev : ∀ i, (Finset β →₀ Finset O →₀ F) →ₗ[k] G i)
    (comm : ∀ i, ∀ e ∈ cutChains C (i + 1 + 1),
      ev i (totalBoundary k β O F e) = dG i (ev (i + 1) e))
    (surj : ∀ i (g : G i), ∃ e ∈ cutChains C (i + 1), ev i e = g)
    (ker : ∀ i, ∀ e ∈ cutChains C (i + 1), ev i e = 0 ↔ ∀ Q, Q.Nonempty → e ∅ Q ∈ R Q)
    (n : ℕ) :
    Nonempty (BlobHomology C n ≃ₗ[k]
      degreeCycles dG n ⧸ (LinearMap.range (dG n)).comap (degreeCycles dG n).subtype) := by
  classical
  let Z : Submodule k (Finset β →₀ Finset O →₀ F) :=
    cutChains C (n + 1) ⊓ (uncutChains k β O F).comap (totalBoundary k β O F)
  let p : (Finset β →₀ Finset O →₀ F) →ₗ[k] (Finset β →₀ F) :=
    mapRange.linearMap (Finsupp.lapply (R := k) ∅)
  let ι : (Finset β →₀ F) →ₗ[k] (Finset β →₀ Finset O →₀ F) :=
    mapRange.linearMap (Finsupp.lsingle (R := k) ∅)
  have hinj : Function.Injective ι :=
    Finsupp.mapRange_injective _ (by simp) (Finsupp.single_injective _)
  have hpι : ∀ z ∈ uncutChains k β O F, ι (p z) = z := fun z hz ↦
    mapRange_lsingle_lapply_of_uncut hz
  have hB : ∀ z ∈ Z, p (totalBoundary k β O F z) ∈ blobCycles C n := by
    rintro z ⟨hz, hu⟩
    refine ⟨lapply_mem_blobChains (totalBoundary_mem hS hQ hz), hinj ?_⟩
    rw [map_zero, ← totalBoundary_mapRange_lsingle]
    change totalBoundary k β O F (ι (p _)) = 0
    rw [hpι _ hu, totalBoundary_totalBoundary]
  have hev0 : ∀ i, ∀ z ∈ cutChains C (i + 1), z ∈ uncutChains k β O F → ev i z = 0 :=
    fun i z hz hu ↦ (ker i z hz).2 fun Q hQne ↦ by simp [hu ∅ Q hQne]
  have hG : ∀ z ∈ Z, ev n z ∈ degreeCycles dG n := by
    rintro z ⟨hz, hu⟩
    cases n with
    | zero => exact Submodule.mem_top
    | succ m =>
      rw [degreeCycles, LinearMap.mem_ker, ← comm m z hz]
      exact hev0 m _ (totalBoundary_mem hS hQ hz) hu
  let f : Z →ₗ[k] BlobHomology C n := (Submodule.mkQ _).comp
    (LinearMap.codRestrict _ ((p.comp (totalBoundary k β O F)).comp Z.subtype) fun z ↦ hB z z.2)
  let g : Z →ₗ[k]
      degreeCycles dG n ⧸ (LinearMap.range (dG n)).comap (degreeCycles dG n).subtype :=
    (Submodule.mkQ _).comp (LinearMap.codRestrict _ ((ev n).comp Z.subtype) fun z ↦ hG z z.2)
  have hfs : Function.Surjective f := by
    intro q
    obtain ⟨⟨b, hb, hbd⟩, rfl⟩ := Submodule.mkQ_surjective _ q
    obtain ⟨e, he, hde⟩ := exists_totalBoundary_eq hS hQ cone
      (mapRange_lsingle_mem_cutChains hb)
      (by rw [totalBoundary_mapRange_lsingle, LinearMap.mem_ker.1 hbd, map_zero])
    have hu : ι b ∈ uncutChains k β O F := fun S Q hQne ↦ by
      simp [ι, hQne.ne_empty.symm]
    refine ⟨⟨e, he, ?_⟩, ?_⟩
    · rw [SetLike.mem_coe, Submodule.mem_comap, hde]
      exact hu
    · refine congrArg (Submodule.mkQ _) (Subtype.ext (hinj ?_))
      change ι (p (totalBoundary k β O F e)) = ι b
      rw [hde]
      exact hpι _ hu
  have hgs : Function.Surjective g := by
    intro q
    obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.mkQ_surjective _ q
    obtain ⟨e, he, hev⟩ := surj n x
    have hde := totalBoundary_mem hS hQ he
    have hdd : totalBoundary k β O F (totalBoundary k β O F e) ∈ uncutChains k β O F := by
      rw [totalBoundary_totalBoundary]
      exact zero_mem _
    have hR : ∀ Q, Q.Nonempty → totalBoundary k β O F e ∅ Q ∈ R Q := by
      intro Q hQne
      cases n with
      | zero =>
        rw [(hde ∅ Q).2 (by have := hQne.card_pos; simp only [Finset.card_empty]; omega)]
        exact zero_mem _
      | succ m =>
        refine (ker m _ hde).1 ?_ Q hQne
        rw [comm m e he, hev]
        exact hx
    obtain ⟨y, hy, hy0, hyu⟩ :=
      exists_sub_totalBoundary_mem_uncutChains hS hQ R column hde hdd hR
    refine ⟨⟨e - y, sub_mem he hy, ?_⟩, ?_⟩
    · rw [SetLike.mem_coe, Submodule.mem_comap, map_sub]
      exact hyu
    · refine congrArg (Submodule.mkQ _) (Subtype.ext ?_)
      change ev n (e - y) = x
      rw [map_sub, hev, (ker n y hy).2 fun Q _ ↦ by simp [hy0], sub_zero]
  have hker : LinearMap.ker f = LinearMap.ker g := by
    ext ⟨e, he, hu⟩
    simp only [f, g, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.subtype_apply,
      Submodule.mem_map, LinearMap.mem_range]
    constructor
    · rintro ⟨c, hc, hcd⟩
      have hz : totalBoundary k β O F (e - ι c) = 0 := by
        rw [map_sub, totalBoundary_mapRange_lsingle]
        change totalBoundary k β O F e - ι (boundary k β F c) = 0
        rw [hcd]
        change totalBoundary k β O F e - ι (p (totalBoundary k β O F e)) = 0
        rw [hpι _ hu, sub_self]
      obtain ⟨w, hw, hdw⟩ := exists_totalBoundary_eq hS hQ cone
        (sub_mem he (mapRange_lsingle_mem_cutChains hc)) hz
      refine ⟨ev (n + 1) w, ?_⟩
      rw [← comm n w hw, hdw, map_sub, hev0 n (ι c) (mapRange_lsingle_mem_cutChains hc)
        (fun S Q hQne ↦ by simp [ι, hQne.ne_empty.symm]), sub_zero]
      rfl
    · rintro ⟨γ, hγ⟩
      obtain ⟨e', he', hev'⟩ := surj (n + 1) γ
      have hde' := totalBoundary_mem hS hQ he'
      have h0 : ev n (e - totalBoundary k β O F e') = 0 := by
        rw [map_sub, comm n e' he', hev', hγ]
        exact sub_self _
      obtain ⟨y, hy, -, hyu⟩ := exists_sub_totalBoundary_mem_uncutChains hS hQ R column
        (sub_mem he hde') (by rw [map_sub, totalBoundary_totalBoundary, sub_zero]; exact hu)
        ((ker n _ (sub_mem he hde')).1 h0)
      set r := e - totalBoundary k β O F e' - totalBoundary k β O F y with hr
      refine ⟨p r, lapply_mem_blobChains (sub_mem (sub_mem he hde')
        (totalBoundary_mem hS hQ hy)), hinj ?_⟩
      change ι (boundary k β F (p r)) = ι (p (totalBoundary k β O F e))
      rw [hpι _ hu, ← totalBoundary_mapRange_lsingle]
      change totalBoundary k β O F (ι (p r)) = _
      rw [hpι _ hyu, hr, map_sub, map_sub, totalBoundary_totalBoundary,
        totalBoundary_totalBoundary, sub_zero, sub_zero]
  let : AddCommGroup Z :=
    @Submodule.addCommGroup k (Finset β →₀ Finset O →₀ F) _ Finsupp.instAddCommGroup _ Z
  let ef : (Z ⧸ LinearMap.ker f) ≃ₗ[k] BlobHomology C n :=
    f.quotKerEquivOfSurjective (by exact hfs)
  let eg := LinearMap.quotKerEquivOfSurjective g hgs
  exact ⟨(ef.symm.trans (Submodule.quotEquivOfEq _ _ hker)).trans eg⟩

end BlobComplex
