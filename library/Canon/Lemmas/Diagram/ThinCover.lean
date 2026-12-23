/-
Largest parts with six ends reach discs with at most eight ends.
-/
import Canon.Lemmas.Diagram.FourEndTiling
import Canon.Lemmas.Diagram.ThinCover.Fifteen
import Canon.Lemmas.Diagram.ThinCover.Fourteen
import Canon.Lemmas.Diagram.ThinCover.Seventeen
import Canon.Lemmas.Diagram.ThinCover.SeventeenMany
import Canon.Lemmas.Diagram.ThinCover.SeventeenRest
import Canon.Lemmas.Diagram.ThinCover.SeventeenSingle
import Canon.Lemmas.Diagram.ThinCover.Sixteen
import Canon.Lemmas.Diagram.ThinCover.SixteenMany
import Canon.Lemmas.Diagram.TilingLeaves

/-!
# The thin cover

Let `S` be a largest part with six ends of a diagram of a prime knot with at most 22 crossings, and
let it have at least five crossings.  What lies outside falls into largest parts with four ends.
Searches through all the ways in which these parts can be joined show that a disc with at most eight
ends arises from `S` by growth, or by a shape, so that at most eleven crossings are left, and that
it grows further by small parts.

## Main result

* `RefinedNotions.exists_cover`: the disc.
-/

open Diagram Relation

namespace RefinedNotions

open TilingSearch

variable {D : PD} {S B : Set D.Crossing} {t : D.Crossing → ℕ} {N M i : ℕ}

theorem bound_eq (b n : ℕ) : bound b n = if n ≤ b then if n ≤ 1 then 2 else 4 else 6 := by
  unfold bound
  split_ifs with h1 h2
  · rw [Nat.ble_eq_true_of_le h1, Nat.ble_eq_true_of_le h2]
  · rw [Nat.ble_eq_true_of_le h1, Bool.eq_false_iff.2 fun h => h2 (Nat.le_of_ble_eq_true h)]
  · rw [Bool.eq_false_iff.2 fun h => h1 (Nat.le_of_ble_eq_true h)]

/-- Parts outside a largest part have many ends together. -/
theorem isBound_of_isLargestPair (hP : D.IsPrime) (h : D.IsLargestPair (t ⁻¹' {0}) B)
    (ht : IsTiling D t M)
    (hmax : ∀ T, Disjoint (t ⁻¹' {0}) T → D.numOut T ≤ 4 → ∃ i, T ⊆ t ⁻¹' {i})
    (h6 : ∀ i, 0 < i → i ≤ M → 6 < D.numOut (t ⁻¹' {0} ∪ t ⁻¹' {i})) {b : ℕ}
    (hb : B.ncard ≤ b) : IsBound D t M (bound (min b (M - 2))) := by
  intro I hI hIM n hn
  set X := t ⁻¹' (I : Set ℕ)
  have hI1 : ∀ i ∈ I, 0 < i ∧ i ≤ M := fun i hi => Finset.mem_Icc.1 (hIM.subset hi)
  have hne : ∀ i ∈ I, ∃ c, t c = i := fun i hi => ht.nonempty (hI1 i hi).1 (hI1 i hi).2
  have hSX : Disjoint (t ⁻¹' {0}) X :=
    Disjoint.preimage t (Set.disjoint_singleton_left.2 fun h1 => (hI1 0 h1).1.false)
  obtain ⟨j, hj, hjI⟩ := Finset.exists_of_ssubset hIM
  obtain ⟨c, hc⟩ := ht.nonempty (Finset.mem_Icc.1 hj).1 (Finset.mem_Icc.1 hj).2
  have hX : X ≠ (t ⁻¹' {0})ᶜ := fun h1 => by
    have h2 : c ∈ (t ⁻¹' {0})ᶜ := fun h2 =>
      Nat.ne_of_lt (Finset.mem_Icc.1 hj).1 (Eq.trans (Eq.symm h2) hc)
    rw [← h1] at h2
    exact hjI (hc ▸ h2)
  have h1 : 4 ≤ D.numOut X := hP.four_le_numOut
    (by
      obtain ⟨i, hi⟩ := hI
      obtain ⟨c, rfl⟩ := hne i hi
      exact ⟨c, hi⟩)
    (h.left.nonempty.mono (Set.subset_compl_iff_disjoint_right.2 hSX))
  rw [bound_eq]
  split_ifs with h2 h3
  · omega
  · by_contra! h4
    obtain ⟨i, hi⟩ := hmax X hSX h4
    obtain ⟨j, hj, k, hk, hjk⟩ := Finset.one_lt_card.1 (show 1 < I.card by omega)
    obtain ⟨c, rfl⟩ := hne j hj
    obtain ⟨d, rfl⟩ := hne k hk
    exact hjk ((hi hj).trans (hi hk).symm)
  · by_contra! h4
    have h5 := h.ncard_le_right X hSX hX h4
    have h6' : I.card ≤ X.ncard := by
      have h7 : (I : Set ℕ) ⊆ t '' X := fun i hi => by
        obtain ⟨c, rfl⟩ := hne i hi
        exact ⟨c, hi, rfl⟩
      have h8 := (Set.ncard_le_ncard h7).trans (Set.ncard_image_le (Set.toFinite X))
      rwa [Set.ncard_coe_finset] at h8
    have h7 : Finset.Icc 1 M = insert j I := by
      refine (Finset.eq_of_subset_of_card_le (Finset.insert_subset hj hIM.subset) ?_).symm
      rw [Finset.card_insert_of_notMem hjI, Nat.card_Icc]
      omega
    have h8 : t ⁻¹' {0} ∪ t ⁻¹' {j} = Xᶜ := by
      ext c
      simp only [Set.mem_union, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, X,
        Finset.mem_coe]
      constructor
      · rintro (h9 | h9)
        · exact fun h10 => (hI1 _ h10).1.ne h9.symm
        · exact h9 ▸ hjI
      · intro h9
        by_contra! h10
        have h11 : t c ∈ Finset.Icc 1 M := Finset.mem_Icc.2 ⟨Nat.pos_of_ne_zero h10.1, ht.le c⟩
        rw [h7, Finset.mem_insert] at h11
        exact h11.elim h10.2 h9
    have h9 := h6 j (Finset.mem_Icc.1 hj).1 (Finset.mem_Icc.1 hj).2
    rw [h8, D.numOut_compl] at h9
    omega

/-- The searches for all numbers of crossings and parts come to their ends. -/
theorem exists_search {b : ℕ} (hb : N ≤ 16 ∧ b = 6 ∨ N = 17 ∧ b = 5) (h12 : 12 ≤ N) (h3 : 3 ≤ M)
    (hM : M ≤ N) : ∃ X, (∀ x ∈ X, ∃ p, searchFrom N M b x p = true) ∧
      ∃ p, search N M b X p = true := by
  have key : ∀ {p}, search N M b [] p = true → ∃ X, (∀ x ∈ X, ∃ p, searchFrom N M b x p = true) ∧
      ∃ p, search N M b X p = true := fun h => ⟨[], fun _ h => absurd h List.not_mem_nil, _, h⟩
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' h3
  rcases hb with ⟨hN, rfl⟩ | ⟨rfl, rfl⟩
  · interval_cases N
    · exact key (search_twelve i (by omega))
    · rcases (show i < 10 ∨ i = 10 by omega) with hi | rfl
      exacts [key (search_thirteen i hi), key search_13_13]
    · rcases (show i < 10 ∨ i = 10 ∨ i = 11 by omega) with hi | rfl | rfl
      exacts [key (search_fourteen i hi), key search_14_13, key search_14_14]
    · rcases (show i < 10 ∨ i = 10 ∨ i = 11 ∨ i = 12 by omega) with hi | rfl | rfl | rfl
      exacts [key (search_fifteen i hi), key search_15_13, key search_15_14, key search_15_15]
    · rcases (show i < 10 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 by omega) with
        hi | rfl | rfl | rfl | rfl
      exacts [key (search_sixteen i hi), key search_16_13, key search_16_14, key search_16_15,
        ⟨_, fun x hx => by
          obtain rfl := List.mem_singleton.1 hx
          exact ⟨_, searchFrom_16_16A⟩, _, search_16_16⟩]
  · rcases (show i < 10 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 by omega) with
      hi | rfl | rfl | rfl | rfl | rfl
    exacts [key (search_seventeen i hi), key search_17_13, key search_17_14, key search_17_15,
      ⟨_, fun x hx => by
        obtain rfl := List.mem_singleton.1 hx
        exact ⟨_, searchFrom_17_16A⟩, _, search_17_16⟩,
      ⟨_, fun x hx => by
        simp only [states17_17, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        exacts [⟨_, searchFrom_17_17A⟩, ⟨_, searchFrom_17_17B⟩, ⟨_, searchFrom_17_17C⟩],
        _, search_17_17⟩]

/-- **The thin cover.**  A largest part with six ends and at least five crossings in a diagram of a
prime knot with at most 22 crossings: a disc `X` with at most eight ends and nine, ten or eleven
crossings outside of it arises from it by growth or by a shape, and a disc `Z` with at most nine
crossings outside of it arises from `X` by small parts. -/
theorem exists_cover (hP : D.IsPrime) (hn : D.numComponentsB = 1) (h : D.IsLargestPair S B)
    (hB : B.ncard ≤ 6) (h5 : 5 ≤ S.ncard) (h12 : 12 ≤ Sᶜ.ncard) (h22 : D.numCrossings ≤ 22) :
    ∃ X Z, (ReflTransGen (Extends D) S X ∧ Xᶜ.ncard = 11 ∨
        ∃ E ∈ shapes, ∃ T, IsShape D E T ∧ T 0 = S ∧ X = ⋃ i ≤ E.length, T i) ∧
      D.IsDiscPart X ∧ D.numOut X ≤ 8 ∧ 9 ≤ Xᶜ.ncard ∧ Xᶜ.ncard ≤ 11 ∧
        ReflTransGen (ExtendsBySmall D) X Z ∧ Zᶜ.ncard ≤ 9 := by
  obtain ⟨t, M, ht, rfl, hmax⟩ := hP.exists_isTiling h.left.nonempty
  have hcard := Set.ncard_add_ncard_compl (t ⁻¹' {0})
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hcard
  obtain ⟨b, hb⟩ : ∃ b, (t ⁻¹' {0})ᶜ.ncard ≤ 16 ∧ b = 6 ∨ (t ⁻¹' {0})ᶜ.ncard = 17 ∧ b = 5 := by
    rcases le_or_gt (t ⁻¹' {0})ᶜ.ncard 16 with h1 | h1
    exacts [⟨6, Or.inl ⟨h1, rfl⟩⟩, ⟨5, Or.inr ⟨by omega, rfl⟩⟩]
  have hB' : B.ncard ≤ b := by
    have := h.ncard_right_le
    omega
  have ho : IsOutside D B t M b := ⟨hP, hn, ht, h, hmax, hB', by omega, h12⟩
  have hparts : ∀ i ∈ Finset.Icc 1 M, 0 < (t ⁻¹' {i}).ncard ∧ (t ⁻¹' {i}).ncard ≤ 5 := by
    intro i hi
    have := ho.ncard_lt (Finset.mem_Icc.1 hi).1 (Finset.mem_Icc.1 hi).2
    omega
  have hsum : (t ⁻¹' {0})ᶜ.ncard = ∑ i ∈ Finset.Icc 1 M, (t ⁻¹' {i}).ncard := by
    rw [← ncard_preimage]
    congr 1
    ext c
    have := ht.le c
    simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_singleton_iff, Finset.coe_Icc,
      Set.mem_Icc]
    omega
  have h1 := Finset.card_nsmul_le_sum _ _ 1 fun i hi => (hparts i hi).1
  have h2 := Finset.sum_le_card_nsmul _ _ 5 fun i hi => (hparts i hi).2
  rw [← hsum, Nat.card_Icc, smul_eq_mul] at h1 h2
  obtain ⟨u, hu⟩ := hP.exists_isRim h.left (Set.nonempty_of_ncard_ne_zero (by omega))
  obtain ⟨u, hu, -, hr⟩ := exists_rim_max (t := t) hu
  have hu6 : u.length = 6 := hu.length_eq.trans h.numOut_left
  have hlim : IsBound D t M (bound (min b (M - 2))) := by
    refine isBound_of_isLargestPair hP h ht hmax (fun i hi hiM => ?_) hB'
    by_contra! h3
    have h4 := hparts i (Finset.mem_Icc.2 ⟨hi, hiM⟩)
    have h5 := h.ncard_le_right (t ⁻¹' {0} ∪ t ⁻¹' {i})ᶜ (Set.disjoint_compl_right_iff_subset.2
      Set.subset_union_left) (fun h5 => ?_) (by rwa [D.numOut_compl])
    · have h6 := Set.ncard_add_ncard_compl (t ⁻¹' {0} ∪ t ⁻¹' {i})
      have h7 := Set.ncard_union_le (t ⁻¹' {0}) (t ⁻¹' {i})
      rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h6
      omega
    · obtain ⟨c, hc⟩ := ht.nonempty hi hiM
      have h6 : c ∈ t ⁻¹' {0} := compl_injective h5 ▸ Or.inr hc
      exact hi.ne (Eq.trans (Eq.symm h6) hc)
  obtain ⟨X, hX, p, hp⟩ := exists_search hb h12 (show 3 ≤ M by omega) (by omega)
  refine ht.of_run (by omega) (by omega) hP.1 h.left.inside hu (fun h => by simp [h] at hu6) hlim
    (leaf := leaf (t ⁻¹' {0})ᶜ.ncard M b) (fun w V q hk hq => ho.of_leaf hk hu hu6 (by omega) hr
      (fun X Z h1 h2 h3 => ⟨X, Z, h1.chain_or_shape, h1.isDiscPart, h1.numOut_le, h1.le_ncard,
        h1.ncard_le, h2, h3⟩) hq) (X := X) (by rwa [hu6]) (p := p) (by rwa [hu6])

end RefinedNotions
