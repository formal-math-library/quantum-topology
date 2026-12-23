/-
The tests for the cases of a search through tilings are right.
-/
import Canon.Lemmas.Diagram.TilingCurves
import Canon.Lemmas.Diagram.TilingGrowth
import Canon.Lemmas.Diagram.TilingRings

/-!
# Largest parts that reach discs with at most eight ends

Let `S` be a largest part with six ends in a diagram of a prime knot, and let what lies outside fall
into largest parts with four ends.  In each case of a search through such tilings alternatives are
tested (`TilingTests.lean`).  If a test succeeds, then a disc with at most eight ends and nine, ten
or eleven crossings outside of it arises from `S`, by growth or by a shape, and it grows further by
small parts until at most nine crossings are left.

## Main definitions

* `RefinedNotions.IsReached`: a disc that arises from `S`.
* `RefinedNotions.IsOutside`: largest parts with six ends and the parts outside of them.

## Main result

* `RefinedNotions.IsOutside.of_leaf`: the test is right.
-/

open Diagram Relation

namespace RefinedNotions

open TilingSearch

variable {D : PD} {B : Set D.Crossing} {t : D.Crossing → ℕ} {M b i r R n m q E x : ℕ}
  {u : List D.Dart} {w : D.Dart → ℕ} {V : List (ℕ × List D.Dart)} {I : Finset ℕ}
  {g : ℕ → ℕ → Bool} {h : ℕ → ℕ → ℕ → Bool} {C : Prop}

/-- A disc with at most eight ends, outside of which there are nine, ten or eleven crossings, arises
from a part by growth or by a shape. -/
structure IsReached (D : PD) (S X : Set D.Crossing) : Prop where
  /-- There is a chain or a shape. -/
  chain_or_shape : ReflTransGen (Extends D) S X ∧ Xᶜ.ncard = 11 ∨
    ∃ E ∈ shapes, ∃ T, IsShape D E T ∧ T 0 = S ∧ X = ⋃ i ≤ E.length, T i
  /-- It is a disc. -/
  isDiscPart : D.IsDiscPart X
  /-- It has at most eight ends. -/
  numOut_le : D.numOut X ≤ 8
  /-- At least nine crossings are left. -/
  le_ncard : 9 ≤ Xᶜ.ncard
  /-- At most eleven crossings are left. -/
  ncard_le : Xᶜ.ncard ≤ 11

/-- A largest part with six ends in the diagram of a knot and the largest parts with four ends
outside of it. -/
structure IsOutside (D : PD) (B : Set D.Crossing) (t : D.Crossing → ℕ) (M b : ℕ) : Prop where
  isPrime : D.IsPrime
  numComponents_eq : D.numComponentsB = 1
  isTiling : IsTiling D t M
  isLargestPair : D.IsLargestPair (t ⁻¹' {0}) B
  exists_subset (T : Set D.Crossing) : Disjoint (t ⁻¹' {0}) T → D.numOut T ≤ 4 →
    ∃ i, T ⊆ t ⁻¹' {i}
  ncard_le : B.ncard ≤ b
  le_six : b ≤ 6
  le_ncard : 12 ≤ (t ⁻¹' {0})ᶜ.ncard

/-- The parts are small. -/
theorem IsOutside.ncard_lt (h : IsOutside D B t M b) (hi : 0 < i) (hiM : i ≤ M) :
    0 < (t ⁻¹' {i}).ncard ∧ (t ⁻¹' {i}).ncard < b := by
  have h1 := h.isTiling.nonempty hi hiM
  refine ⟨h1.ncard_pos, lt_of_lt_of_le ?_ h.ncard_le⟩
  have h2 := h.ncard_le
  have h3 := h.le_six
  have h4 := h.le_ncard
  obtain ⟨l, hl, hl4⟩ := h.isTiling.exists_isRim hi hiM
  exact h.isLargestPair.ncard_lt h.isPrime (by omega) h1 (Disjoint.preimage t
    (Set.disjoint_singleton.2 hi.ne)) (hl.length_eq ▸ hl4.le)

/-- The parts with the numbers in `I` make up a disc, and `r + 9` crossings are left.  If there are
more than eleven, then it has arisen by growth, and otherwise by growth with small parts from a disc
that is reached. -/
def IsStage (D : PD) (t : D.Crossing → ℕ) (r : ℕ) (I : Finset ℕ) : Prop :=
  0 ∈ I ∧ D.IsDiscPart (t ⁻¹' I) ∧ (t ⁻¹' (I : Set ℕ))ᶜ.ncard = r + 9 ∧
    (2 < r → ReflTransGen (Extends D) (t ⁻¹' {0}) (t ⁻¹' I)) ∧
      (r ≤ 2 → ∃ X, IsReached D (t ⁻¹' {0}) X ∧ ReflTransGen (ExtendsBySmall D) X (t ⁻¹' I))

/-- One more part is added. -/
theorem IsStage.grow (hI : IsStage D t r I) (h : IsOutside D B t M b) (hIM : I.card + 2 < M)
    (hi : i ∉ I) (hiM : i ≤ M) (h8 : D.numOut (t ⁻¹' (insert i I : Finset ℕ)) ≤ 8)
    (hr : mayAdd r (t ⁻¹' {i}).ncard = true) :
    (r ≤ (t ⁻¹' {i}).ncard → ∃ X Z, IsReached D (t ⁻¹' {0}) X ∧
      ReflTransGen (ExtendsBySmall D) X Z ∧ Zᶜ.ncard ≤ 9) ∧
        ((t ⁻¹' {i}).ncard < r → IsStage D t (r - (t ⁻¹' {i}).ncard) (insert i I)) := by
  obtain ⟨h0, hD, hc, hbig, hsmall⟩ := hI
  have hi0 : 0 < i := Nat.pos_of_ne_zero fun h1 => hi (h1 ▸ h0)
  have hD' := h.isTiling.isDiscPart_insert h.isPrime h.exists_subset h0 hIM hD hi hiM h8
  obtain ⟨hs, hsb⟩ := h.ncard_lt hi0 hiM
  have hb6 := h.le_six
  have h4 : D.numOut (t ⁻¹' {i}) = 4 := by
    obtain ⟨l, hl, hl4⟩ := h.isTiling.exists_isRim hi0 hiM
    rw [← hl.length_eq, hl4]
  have hdis : Disjoint (t ⁻¹' (I : Set ℕ)) (t ⁻¹' {i}) :=
    Disjoint.preimage t (Set.disjoint_singleton_right.2 hi)
  have hU : t ⁻¹' ((insert i I : Finset ℕ) : Set ℕ) = t ⁻¹' I ∪ t ⁻¹' {i} := by
    rw [Finset.coe_insert, ← Set.union_singleton, Set.preimage_union]
  have hc' : (t ⁻¹' ((insert i I : Finset ℕ) : Set ℕ))ᶜ.ncard + (t ⁻¹' {i}).ncard = r + 9 := by
    have h1 := Set.ncard_add_ncard_compl (t ⁻¹' (I : Set ℕ))
    have h2 := Set.ncard_add_ncard_compl (t ⁻¹' ((insert i I : Finset ℕ) : Set ℕ))
    have h3 := Set.ncard_union_eq hdis
    rw [← hU] at h3
    omega
  have hok : (t ⁻¹' {i}).ncard + 2 ≤ r ∨ r ≤ 2 ∧ (t ⁻¹' {i}).ncard ≤ 2 := by
    unfold mayAdd at hr
    cases h1 : Nat.ble (Nat.add (t ⁻¹' {i}).ncard 2) r <;> rw [h1] at hr
    · refine Or.inr ?_
      cases h2 : Nat.ble r 2 <;> rw [h2] at hr
      · exact absurd hr Bool.false_ne_true
      · exact ⟨Nat.le_of_ble_eq_true h2, Nat.le_of_ble_eq_true hr⟩
    · exact Or.inl (Nat.le_of_ble_eq_true h1)
  rcases hok with hok | ⟨hr2, hs2⟩
  · refine ⟨fun h1 => by omega, fun _ => ?_⟩
    have h1 : ReflTransGen (Extends D) (t ⁻¹' {0}) (t ⁻¹' ((insert i I : Finset ℕ) : Set ℕ)) :=
      (hbig (by omega)).tail ⟨by omega, _, h4, by omega, hdis, hU, hD', h8⟩
    refine ⟨Finset.mem_insert_of_mem h0, hD', by omega, fun _ => h1, fun h2 => ⟨_, ⟨Or.inl ⟨h1, ?_⟩,
      hD', h8, ?_, ?_⟩, .refl⟩⟩ <;> omega
  · obtain ⟨X, hX, hXI⟩ := hsmall hr2
    have h1 := hXI.tail (c := t ⁻¹' ((insert i I : Finset ℕ) : Set ℕ))
      ⟨_, h4, hs2, hdis, hU, hD', h8⟩
    exact ⟨fun h2 => ⟨X, _, hX, h1, by omega⟩, fun h2 => ⟨Finset.mem_insert_of_mem h0, hD',
      by omega, fun h3 => by omega, fun _ => ⟨X, hX, h1⟩⟩⟩

/-- The first stage. -/
theorem IsOutside.isStage (h : IsOutside D B t M b) :
    IsStage D t ((t ⁻¹' {0})ᶜ.ncard - 9) {0} := by
  have h1 := h.le_ncard
  rw [IsStage, Finset.coe_singleton]
  exact ⟨Finset.mem_singleton_self 0, h.isLargestPair.left, by omega, fun _ => .refl,
    fun h2 => by omega⟩

theorem TilingSearch.count_map {α : Type*} (f : α → ℕ × List ℕ) (L : List α) :
    count (L.map f) = L.length := by
  induction L with
  | nil => rfl
  | cons a L ih => exact congrArg Nat.succ ih

/-- The code of the part `0`. -/
theorem IsKnown.start_eq (hk : IsKnown D t u w V) (hu : D.IsRim (t ⁻¹' {0}) u)
    (hu6 : u.length = 6) : start = code D w (t ⁻¹' {0}) := by
  rw [hk.isNumbering.code_eq_sum (outer_subset_seen (Set.singleton_subset_iff.2
    List.mem_cons_self)) hu.nodup hu.mem_iff, weights,
    show (fun d => 128 ^ w d) = (128 ^ ·) ∘ w from rfl, ← List.map_map, hk.map_eq, hu6]
  rfl

/-- The sizes of known parts. -/
theorem IsOutside.sizeAt_le (ho : IsOutside D B t M b) (hk : IsKnown D t u w V) {v : ℕ}
    (hv : v < V.length) : 0 < sizeAt t V v ∧ sizeAt t V v ≤ b - 2 + 1 := by
  have h1 := Finset.mem_Icc.1 (hk.mem_Icc ho.isTiling (List.mem_map_of_mem (List.getElem_mem hv)))
  have h2 := ho.ncard_lt h1.1 h1.2
  rw [show sizeAt t V v = (t ⁻¹' {V[v].1}).ncard by simp [sizeAt, hv]]
  omega

/-- A chain that begins at some stage. -/
theorem IsOutside.of_chain (ho : IsOutside D B t M b) (hk : IsKnown D t u w V)
    (hV : u.length + 3 * V.length ≤ 126)
    (hC : ∀ X Z, IsReached D (t ⁻¹' {0}) X → ReflTransGen (ExtendsBySmall D) X Z →
      Zᶜ.ncard ≤ 9 → C)
    (hg : ∀ E x, IsSizes V.length R (sizeAt t V) E x → g E x = true → C)
    (hI : (I : Set ℕ) ⊆ numbers V) (hIM : I.card + n + 2 ≤ M)
    (hm : ∀ v (hv : v < V.length), V[v].1 ∈ I ↔ m.testBit v = true) (hr : IsStage D t r I)
    (hE : IsSizes V.length R (sizeAt t V) E x)
    (h : chain mayAdd (b - 2) (V.map fun v => image w v.2) g n (code D w (t ⁻¹' I)) m r q E x =
      true) : C := by
  have hb := ho.le_six
  refine hk.of_chain hV (G := IsStage D t) (K := I.card + n) (by omega)
    (fun v hv => ho.sizeAt_le hk hv) (fun r I hI hr i hi hiI h8 hok => ?_) hg hI le_rfl hm hr hE h
  obtain ⟨h1, h2⟩ := hr.grow ho (by omega) hiI
    (Finset.mem_Icc.1 (hk.mem_Icc ho.isTiling hi)).2 h8 hok
  refine ⟨fun h3 => ?_, h2⟩
  obtain ⟨X, Z, hX, hXZ, hZ⟩ := h1 h3
  exact hC X Z hX hXZ hZ

theorem IsOutside.of_chainLeaf (ho : IsOutside D B t M b) (hk : IsKnown D t u w V)
    (hu : D.IsRim (t ⁻¹' {0}) u) (hu6 : u.length = 6) (hV : V.length ≤ 40)
    (hC : ∀ X Z, IsReached D (t ⁻¹' {0}) X → ReflTransGen (ExtendsBySmall D) X Z →
      Zᶜ.ncard ≤ 9 → C)
    (hh : ∀ q E x, IsSizes V.length R (sizeAt t V) E x → h q E x = true → C)
    (hE : IsSizes V.length R (sizeAt t V) E x)
    (h' : chainLeaf (t ⁻¹' {0})ᶜ.ncard M (b - 2) (V.map fun v => image w v.2) h q E x = true) :
    C := by
  unfold chainLeaf at h'
  cases h1 : Nat.ble (Nat.add (Nat.land q 15) 3) M <;> rw [h1] at h'
  · exact absurd h' Bool.false_ne_true
  have h2 := Nat.le_of_ble_eq_true h1
  have h3 : ((({0} : Finset ℕ) : Set ℕ)) = {0} := Finset.coe_singleton 0
  refine ho.of_chain hk (by omega) hC (hh _) (I := {0}) (m := 0) (n := Nat.land q 15)
    (by rw [h3]; exact Set.singleton_subset_iff.2 List.mem_cons_self) ?_ (fun v hv => ?_)
    ho.isStage hE (by rw [h3, ← hk.start_eq hu hu6]; exact h')
  · rw [Finset.card_singleton]
    change Nat.land q 15 + 3 ≤ M at h2
    omega
  · rw [Finset.mem_singleton, Nat.zero_testBit]
    refine ⟨fun h4 => absurd (List.mem_map.2 ⟨_, List.getElem_mem hv, h4⟩)
      (List.nodup_cons.1 hk.nodup).1, fun h4 => absurd h4 Bool.false_ne_true⟩

theorem TilingSearch.lt_of_mem_halves {a : ℕ × ℕ} (h : a ∈ halves n i q) : a.1 < i + n := by
  induction n generalizing i q with
  | zero => exact absurd h List.not_mem_nil
  | succ n ih =>
    have h0 : halves (n + 1) i q = (Nat.beq (Nat.land (Nat.succ (Nat.land q 3)) 2) 0).rec
      ((i, 1) :: halves n (i + 1) (q / 4)) (halves n (i + 1) (q / 4)) := rfl
    rw [h0] at h
    cases h1 : Nat.beq (Nat.land (Nat.succ (Nat.land q 3)) 2) 0 <;> rw [h1] at h
    · rcases List.mem_cons.1 h with rfl | h
      · exact Nat.lt_add_of_pos_right (Nat.succ_pos n)
      · have := ih h
        omega
    · have := ih h
      omega

theorem IsOutside.of_circleLeaf (ho : IsOutside D B t M b) (hk : IsKnown D t u w V)
    (hh : ∀ q E x, IsSizes V.length R (sizeAt t V) E x → h q E x = true → C)
    (hE : IsSizes V.length R (sizeAt t V) E x)
    (h' : circleLeaf (b - 2) (V.map fun v => image w v.2) h q E x = true) : C := by
  have hb := ho.le_six
  have h0 : (V.map fun v => image w v.2).map Prod.snd = V.map fun v => weights w v.2 := by
    rw [List.map_map]
    rfl
  have h1 : (passes (V.map fun v => weights w v.2) q).rec false (fun a l _ =>
    (Nat.beq ((a :: l).foldr Nat.xor 0) 0).rec false
      (exactly (b - 2) (h (Nat.shiftRight q (Nat.mul 2 V.length))) (fun _ _ => true)
        (halves V.length 0 q) E x)) = true := by
    rw [← h0, ← count_map (fun v => image w v.2)]
    exact h'
  cases h2 : passes (V.map fun v => weights w v.2) q with
  | nil =>
    rw [h2] at h1
    exact absurd h1 Bool.false_ne_true
  | cons a l =>
    rw [h2] at h1
    change (Nat.beq ((a :: l).foldr Nat.xor 0) 0).rec false _ = true at h1
    cases h3 : Nat.beq ((a :: l).foldr Nat.xor 0) 0 <;> rw [h3] at h1
    · exact absurd h1 Bool.false_ne_true
    refine hE.of_exactly (by omega) (fun v hv => ho.sizeAt_le hk hv) (hh _)
      (fun a ha => (lt_of_mem_halves ha).trans_eq (Nat.zero_add _)) (fun h4 _ _ _ _ => ?_) h1
    have h5 := hk.passes_eq_nil ho.isPrime ho.numComponents_eq ho.isLargestPair.left.nonempty
      (q := q) (fun i hi hq => ?_) (by rw [h2]; exact Nat.eq_of_beq_eq_true h3)
    · have h6 : passes (V.map fun v => weights w v.2) q = [] := by
        rw [show (V.map fun v => weights w v.2) = (V.map fun v => v.2).map
          (List.map fun d => 128 ^ w d) by rw [List.map_map]; rfl, passes_map, h5]
        rfl
      rw [h2] at h6
      cases h6
    · have h6 := h4 _ (mem_halves (i := 0) hi hq)
      rw [Nat.zero_add, show sizeAt t V i = (t ⁻¹' {V[i].1}).ncard by simp [sizeAt, hi]] at h6
      exact Set.ncard_eq_one.1 h6

theorem IsOutside.of_boundLeaf (ho : IsOutside D B t M b) (hk : IsKnown D t u w V)
    (hV : u.length + 3 * V.length ≤ 126)
    (hh : ∀ q E x, IsSizes V.length R (sizeAt t V) E x → h q E x = true → C)
    (hE : IsSizes V.length R (sizeAt t V) E x)
    (h' : boundLeaf M b (b - 2) (V.map fun v => image w v.2) h q E x = true) : C := by
  have hb := ho.le_six
  have h0 : code D w (t ⁻¹' ((∅ : Finset ℕ) : Set ℕ)) = 0 := by simp [code, outer, spread]
  refine hk.of_gather (V₁ := []) (V₂ := V) (I := ∅) (l := []) (q := q)
    (f := fun A l => (Nat.ble (Nat.mod A 127) 6).rec false ((Nat.ble M l.length).rec
      (exceeds (b - 2) (h (Nat.shiftRight q (count (V.map fun v => image w v.2)))) l b E x) false))
    (fun I l hI hl hc hs h1 => ?_) rfl (by simp) (by simp) rfl (by simp) (by rw [h0]; exact h')
  cases h2 : Nat.ble (Nat.mod (code D w (t ⁻¹' I)) 127) 6 <;> rw [h2] at h1
  · exact absurd h1 Bool.false_ne_true
  cases h3 : Nat.ble M l.length <;> rw [h3] at h1
  swap
  · exact absurd h1 Bool.false_ne_true
  refine hE.of_exceeds (by omega) (fun v hv => ho.sizeAt_le hk hv) (hh _) hl (fun h4 => ?_) h1
  have h5 : D.numOut (t ⁻¹' I) ≤ 6 := by
    rw [← hk.code_mod_eq hV (outer_subset_seen fun i hi => List.mem_cons_of_mem _ (hI i hi))]
    exact Nat.le_of_ble_eq_true h2
  have h6 : ∀ i ∈ I, i ∈ Finset.Icc 1 M := fun i hi => hk.mem_Icc ho.isTiling (hI i hi)
  obtain ⟨j, hj, hjI⟩ : ∃ j ∈ Finset.Icc 1 M, j ∉ I := by
    refine Finset.exists_mem_notMem_of_card_lt_card ?_
    rw [hc, Nat.card_Icc]
    by_contra! h7
    rw [Nat.ble_eq_true_of_le (by omega)] at h3
    cases h3
  have h7 := ho.isLargestPair.ncard_le_right (t ⁻¹' I) (Disjoint.preimage t
    (Set.disjoint_singleton_left.2 fun h7 => by simpa using h6 0 h7)) (fun h7 => by
      obtain ⟨c, hc⟩ := ho.isTiling.nonempty (Finset.mem_Icc.1 hj).1 (Finset.mem_Icc.1 hj).2
      have h8 : c ∈ t ⁻¹' (I : Set ℕ) := h7.ge fun h8 => by
        have h9 : j = 0 := hc.symm.trans h8
        exact absurd (h9 ▸ hj) (by simp)
      exact hjI ((show t c = j from hc) ▸ h8)) h5
  have h8 := ho.ncard_le
  omega

theorem TilingSearch.testBit_foldr {l : List ℕ} {v : ℕ} :
    (l.foldr (fun v m => Nat.lor m (Nat.shiftLeft 1 v)) 0).testBit v = true ↔ v ∈ l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    change ((l.foldr (fun v m => Nat.lor m (Nat.shiftLeft 1 v)) 0) ||| (1 <<< a)).testBit v =
      true ↔ _
    rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_eq_true, ih,
      decide_eq_true_iff, List.mem_cons, or_comm, eq_comm]

/-- The number of crossings in several parts. -/
theorem ncard_preimage (I : Finset ℕ) :
    (t ⁻¹' (I : Set ℕ)).ncard = ∑ i ∈ I, (t ⁻¹' {i}).ncard := by
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I hi ih =>
    rw [Finset.sum_insert hi, ← ih, Finset.coe_insert, ← Set.singleton_union, Set.preimage_union,
      Set.ncard_union_eq (Disjoint.preimage t (Set.disjoint_singleton_left.2 hi))]

theorem exists_mem_of_mem_shapes : ∀ F ∈ shapes, ∀ i (hi : i < F.length), ∃ j ≤ i, j ∈ F[i].1 := by
  decide

theorem IsOutside.of_shapeLeaf (ho : IsOutside D B t M b) (hk : IsKnown D t u w V)
    (hu : D.IsRim (t ⁻¹' {0}) u) (hu6 : u.length = 6) (hV : V.length ≤ 40)
    (hC : ∀ X Z, IsReached D (t ⁻¹' {0}) X → ReflTransGen (ExtendsBySmall D) X Z →
      Zᶜ.ncard ≤ 9 → C)
    (hg : ∀ E x, IsSizes V.length R (sizeAt t V) E x → g E x = true → C) {F : List (List ℕ × ℕ)}
    (hF : F ∈ shapes ∨ F = []) {l : List ℕ} (hl : l.length = F.length)
    (hE : IsSizes V.length R (sizeAt t V) E x)
    (h' : shapeLeaf (t ⁻¹' {0})ᶜ.ncard M b (b - 2) (V.map fun v => image w v.2) g F l n q E x =
      true) : C := by
  have hb := ho.le_six
  have h12 := ho.le_ncard
  have hV' : u.length + 3 * V.length ≤ 126 := by omega
  unfold shapeLeaf at h'
  simp only [Bool.and_eq_true, List.all_eq_true, count_map] at h'
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h'
  have h1 : F.length + (n + 3) ≤ M := Nat.le_of_ble_eq_true h1
  have h3 : (F.map Prod.snd).sum + 9 ≤ (t ⁻¹' {0})ᶜ.ncard := Nat.le_of_ble_eq_true h3
  have h4 : (t ⁻¹' {0})ᶜ.ncard ≤ (F.map Prod.snd).sum + 11 := Nat.le_of_ble_eq_true h4
  have hF' : F ∈ shapes := hF.resolve_right fun hF => by
    rw [hF] at h4
    change _ ≤ 0 + 11 at h4
    omega
  have hlV : ∀ v ∈ l, v < V.length := fun v hv => Nat.le_of_ble_eq_true (h2 v hv)
  set L := l.map fun v => V.getD v (0, []) with hL
  have hLV : ∀ v ∈ L, v ∈ V := fun v hv => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hv
    simp [hlV a ha]
  have hcodes : codes (V.map fun v => image w v.2) l =
      code D w (t ⁻¹' {0}) :: L.map fun v => (weights w v.2).sum := by
    rw [codes, hk.start_eq hu hu6, hL, List.map_map]
    refine congrArg _ (List.map_congr_left fun v hv => ?_)
    simp [hlV v hv, image]
  rw [hcodes] at h5 h6 h7
  refine hE.of_exactly (by omega) (fun v hv => ho.sizeAt_le hk hv) hg
    (fun a ha => hlV _ (List.of_mem_zip ha).1) (fun h8 E' x' hE' h9 => ?_) h7
  have hlL : L.length = F.length := by rw [hL, List.length_map, hl]
  have hs : ∀ i (hi : i < F.length), (t ⁻¹' {(L.getD i (0, [])).1}).ncard = F[i].2 := by
    intro i hi
    have h10 := h8 (l[i], F[i].2) (List.mem_iff_getElem.2 ⟨i, by simp [hl, hi], by simp⟩)
    rw [← h10, sizeAt, hL]
    simp [show i < l.length from hl ▸ hi]
  obtain ⟨h10, h11, h12', h13⟩ := hk.isShape hV' ho.isPrime ho.isTiling ho.isLargestPair
    ho.exists_subset hLV hlL.symm (exists_mem_of_mem_shapes F hF') hs (by
      cases Nat.ble (Nat.succ (Nat.add F.length b)) M <;> norm_num) (by omega) (by
      have := ho.ncard_le
      cases h10 : Nat.ble (Nat.succ (Nat.add F.length b)) M
      · exact Or.inl le_rfl
      · have h11 : F.length + b + 1 ≤ M := Nat.le_of_ble_eq_true h10
        exact Or.inr (by omega)) (Nat.le_of_ble_eq_true h5) h6
  set I := (0 :: L.map Prod.fst).toFinset
  have hX : D.IsDiscPart (t ⁻¹' I) := h12' ▸ h10.isDiscPart _ le_rfl
  have hI : ∀ i ∈ I, i ∈ numbers V := fun i hi => by
    rcases List.mem_cons.1 (List.mem_toFinset.1 hi) with rfl | hi
    · exact List.mem_cons_self
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hi
      exact List.mem_cons_of_mem _ (List.mem_map_of_mem (hLV v hv))
  have hX8 : D.numOut (t ⁻¹' I) ≤ 8 := by
    rw [← hk.code_mod_eq hV' (outer_subset_seen hI), h13]
    exact Nat.le_of_ble_eq_true h5
  have hcard : (t ⁻¹' (I : Set ℕ))ᶜ.ncard + (F.map Prod.snd).sum = (t ⁻¹' {0})ᶜ.ncard := by
    have e1 : (t ⁻¹' (I : Set ℕ)).ncard = _ := 
      (ncard_preimage I).trans (List.sum_toFinset _ h11)
    have e2 : (L.map Prod.fst).map (fun i => (t ⁻¹' {i}).ncard) = F.map Prod.snd := by
      refine List.ext_getElem (by simp [hlL]) fun i hi hi' => ?_
      have h14 : i < F.length := by simpa using hi'
      have h15 := hs i h14
      simp only [List.getElem_map]
      rw [← h15]
      simp [show i < L.length from hlL.symm ▸ h14]
    rw [List.map_cons, List.sum_cons, e2] at e1
    have e3 := Set.ncard_add_ncard_compl (t ⁻¹' (I : Set ℕ))
    have e4 := Set.ncard_add_ncard_compl (t ⁻¹' {0})
    omega
  have hR : IsReached D (t ⁻¹' {0}) (t ⁻¹' I) :=
    ⟨Or.inr ⟨F, hF', _, h10, rfl, h12'.symm⟩, hX, hX8, by omega, by omega⟩
  cases h14 : Nat.sub (t ⁻¹' {0})ᶜ.ncard (Nat.add (F.map Prod.snd).sum 9) with
  | zero =>
    have h15 : (t ⁻¹' {0})ᶜ.ncard - ((F.map Prod.snd).sum + 9) = 0 := h14
    exact hC _ _ hR .refl (by omega)
  | succ r =>
    have h15 : (t ⁻¹' {0})ᶜ.ncard - ((F.map Prod.snd).sum + 9) = r + 1 := h14
    rw [h14, ← h13] at h9
    refine ho.of_chain hk hV' hC hg hI ?_ (fun v hv => ?_) ⟨by simp [I], hX, by omega,
      fun h16 => by omega, fun _ => ⟨_, hR, .refl⟩⟩ hE' h9
    · rw [List.toFinset_card_of_nodup h11, List.length_cons, List.length_map]
      omega
    · rw [testBit_foldr, List.mem_toFinset, List.mem_cons]
      have hnd := List.nodup_cons.1 hk.nodup
      constructor
      · rintro (h16 | h16)
        · exact absurd (List.mem_map.2 ⟨_, List.getElem_mem hv, h16⟩) hnd.1
        · obtain ⟨_, h17, h18⟩ := List.mem_map.1 h16
          obtain ⟨a, ha, rfl⟩ := List.mem_map.1 h17
          have h19 := (hnd.2.getElem_inj_iff (i := a) (j := v) (hi := by simpa using hlV a ha)
            (hj := by simpa)).1 (by simpa [hlV a ha] using h18)
          exact h19 ▸ ha
      · exact fun h16 => Or.inr (List.mem_map.2 ⟨_, List.mem_map_of_mem h16, by simp [hv]⟩)

theorem TilingSearch.length_places (n q : ℕ) : (places n q).length = n := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ (ih _)

/-- Some alternatives, of which one is there. -/
theorem IsOutside.of_alternatives (ho : IsOutside D B t M b) (hk : IsKnown D t u w V)
    (hu : D.IsRim (t ⁻¹' {0}) u) (hu6 : u.length = 6) (hV : V.length ≤ 40) (hVM : V.length ≤ M)
    (hR : R ≤ (b - 2) * (M - V.length))
    (hC : ∀ X Z, IsReached D (t ⁻¹' {0}) X → ReflTransGen (ExtendsBySmall D) X Z →
      Zᶜ.ncard ≤ 9 → C)
    (hE : IsSizes V.length R (sizeAt t V) E x)
    (h' : alternatives (t ⁻¹' {0})ᶜ.ncard M b (V.map fun v => image w v.2) n q E x = true) : C := by
  induction n generalizing q E x with
  | zero =>
    have h1 : tooMany M (b - 2) (count (V.map fun v => image w v.2)) E x = true := h'
    rw [count_map, hE.tooMany_eq_false (fun v hv => (ho.sizeAt_le hk hv).2) hVM hR] at h1
    exact absurd h1 Bool.false_ne_true
  | succ n ih =>
    set h := alternatives (t ⁻¹' {0})ᶜ.ncard M b (V.map fun v => image w v.2) n
    have h1 : ((Nat.land q 3).rec (chainLeaf (t ⁻¹' {0})ᶜ.ncard M (b - 2)
      (V.map fun v => image w v.2) h (q / 4)) fun k _ => k.rec
        (circleLeaf (b - 2) (V.map fun v => image w v.2) h (q / 4)) fun k _ => k.rec
          (shapeLeaves (t ⁻¹' {0})ᶜ.ncard M b (b - 2) (V.map fun v => image w v.2) h
            (shapes.getD (Nat.land (q / 4) 31) []) (q / 128)) fun _ _ =>
              boundLeaf M b (b - 2) (V.map fun v => image w v.2) h (q / 4) :
                ℕ → ℕ → Bool) E x = true := h'
    have hh : ∀ q E x, IsSizes V.length R (sizeAt t V) E x → h q E x = true → C :=
      fun q E x => ih
    generalize Nat.land q 3 = k at h1
    match k, h1 with
    | 0, h1 => exact ho.of_chainLeaf hk hu hu6 hV hC hh hE h1
    | 1, h1 => exact ho.of_circleLeaf hk hh hE h1
    | 2, h1 =>
      refine ho.of_shapeLeaf hk hu hu6 hV hC (hh _) ?_ (length_places _ _) hE h1
      rcases lt_or_ge (Nat.land (q / 4) 31) shapes.length with h2 | h2
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
        exact Or.inl (List.getElem_mem h2)
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h2]
        exact Or.inr rfl
    | k + 3, h1 => exact ho.of_boundLeaf hk (by omega) hh hE h1

/-- At first no size is known. -/
theorem IsOutside.exists_isSizes (ho : IsOutside D B t M b) (hk : IsKnown D t u w V) :
    V.length ≤ M ∧ ∃ R ≤ (b - 2) * (M - V.length),
      IsSizes V.length R (sizeAt t V) 0 ((t ⁻¹' {0})ᶜ.ncard - M) := by
  have h0 := (List.nodup_cons.1 hk.nodup).2
  have h1 : (V.map Prod.fst).toFinset ⊆ Finset.Icc 1 M := fun i hi =>
    hk.mem_Icc ho.isTiling (List.mem_toFinset.1 hi)
  have h2 : (V.map Prod.fst).toFinset.card = V.length := by
    rw [List.toFinset_card_of_nodup h0, List.length_map]
  have h3 := Finset.card_le_card h1
  rw [h2, Nat.card_Icc, Nat.add_sub_cancel] at h3
  have h4 : ∀ i ∈ Finset.Icc 1 M, 0 < (t ⁻¹' {i}).ncard ∧ (t ⁻¹' {i}).ncard < b := fun i hi =>
    ho.ncard_lt (Finset.mem_Icc.1 hi).1 (Finset.mem_Icc.1 hi).2
  refine ⟨h3, ∑ i ∈ Finset.Icc 1 M \ (V.map Prod.fst).toFinset, ((t ⁻¹' {i}).ncard - 1), ?_,
    fun v _ => Or.inl (by simp [digit]), ?_⟩
  · refine (Finset.sum_le_card_nsmul _ _ (b - 2) fun i hi => ?_).trans ?_
    · have := h4 i (Finset.mem_sdiff.1 hi).1
      omega
    · rw [Finset.card_sdiff_of_subset h1, h2, Nat.card_Icc, smul_eq_mul, Nat.mul_comm,
        Nat.add_sub_cancel]
  · have h5 : ∑ v ∈ Finset.range V.length with digit 0 v = 0, (sizeAt t V v - 1) =
        ∑ i ∈ (V.map Prod.fst).toFinset, ((t ⁻¹' {i}).ncard - 1) := by
      rw [Finset.filter_true_of_mem fun v _ => by simp [digit], List.sum_toFinset _ h0,
        Finset.sum_range, List.map_map, ← Fin.sum_univ_fun_getElem]
      simp [sizeAt]
    rw [h5, Nat.add_comm, Finset.sum_sdiff h1]
    have h6 : (t ⁻¹' {0})ᶜ = t ⁻¹' (Finset.Icc 1 M : Finset ℕ) := by
      ext c
      have := ho.isTiling.le c
      simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_singleton_iff, Finset.coe_Icc,
        Set.mem_Icc]
      omega
    rw [h6, ncard_preimage, Finset.sum_tsub_distrib _ fun i hi => (h4 i hi).1]
    simp

theorem IsOutside.of_leaf (ho : IsOutside D B t M b) (hk : IsKnown D t u w V)
    (hu : D.IsRim (t ⁻¹' {0}) u) (hu6 : u.length = 6) (hM : M ≤ 40)
    (hr : ∀ r, weigh ((ring t u).rotate r) ≤ weigh (ring t u))
    (hC : ∀ X Z, IsReached D (t ⁻¹' {0}) X → ReflTransGen (ExtendsBySmall D) X Z →
      Zᶜ.ncard ≤ 9 → C)
    (h : leaf (t ⁻¹' {0})ᶜ.ncard M b (V.map fun v => image w v.2) q = true) : C := by
  obtain ⟨hVM, R, hR, hE⟩ := ho.exists_isSizes hk
  unfold leaf at h
  cases h1 : Nat.land q 1 <;> rw [h1] at h
  · exact ho.of_alternatives hk hu hu6 (hVM.trans hM) hVM hR hC hE h
  · exact absurd ((hk.turnLeaf_eq_false (by omega) hu hu6 hr _).symm.trans h) Bool.false_ne_true

end RefinedNotions
