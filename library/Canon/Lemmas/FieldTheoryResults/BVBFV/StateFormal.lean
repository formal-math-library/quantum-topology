/-
The state is a formal functional.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.LetterSwap
import Canon.Lemmas.FieldTheoryResults.BVBFV.StateLinear
import Canon.Lemmas.FieldTheoryResults.BVBFV.VariablePermutation

/-!
# The state is graded symmetric

Exchanging two neighbouring variables gives the Koszul sign of their parameters.  If both are
composite fields two boundary vertices change places: each vertex with its fields has total degree
`n`, which gives `(-1) ^ (n n)` in the action and cancels the sign `(-1) ^ n` of renumbering the
two boundary points.  With linearity, the state is a formal functional.

## Main definitions

* `FieldTheoryResults.BVBFV.swapPositions`: the positions of two neighbours exchanged.
* `FieldTheoryResults.BVBFV.boundaryBlock`: a boundary vertex with its insertions.

## Main results

* `FieldTheoryResults.BVBFV.feynmanState_swap`
* `FieldTheoryResults.BVBFV.feynmanState_mem_formalFunctionals`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

section Positions

variable {α : Type*} (pre post : List α) (x y : α)

/-- The position of the first of two neighbours. -/
def firstPlace : Fin (pre ++ x :: y :: post).length :=
  ⟨pre.length, by simp⟩

/-- The position of the second of two neighbours. -/
def secondPlace : Fin (pre ++ x :: y :: post).length :=
  ⟨pre.length + 1, by simp⟩

/-- The positions of two neighbours exchanged. -/
def swapPositions : Fin (pre ++ x :: y :: post).length ≃ Fin (pre ++ y :: x :: post).length :=
  (Equiv.swap (firstPlace pre post x y) (secondPlace pre post x y)).trans (finCongr (by simp))

/-- The entries stay at the exchanged positions. -/
theorem get_swapPositions (a : Fin (pre ++ x :: y :: post).length) :
    (pre ++ y :: x :: post).get (swapPositions pre post x y a) = (pre ++ x :: y :: post).get a := by
  refine getElem_swap_append pre post x y a _ _ ?_
  simp only [Equiv.swap_apply_def, firstPlace, secondPlace, Fin.ext_iff]
  split_ifs <;> rfl

/-- The positions split at the two neighbours. -/
theorem finRange_split :
    List.finRange (pre ++ x :: y :: post).length =
      (List.finRange (pre ++ x :: y :: post).length).take pre.length ++
        firstPlace pre post x y :: secondPlace pre post x y ::
          (List.finRange (pre ++ x :: y :: post).length).drop (pre.length + 2) :=
  finRange_eq_append_pair pre.length (by simp)

/-- The exchange fixes the other positions. -/
theorem swap_eq_self_of_mem {a : Fin (pre ++ x :: y :: post).length}
    (ha : a ∈ (List.finRange (pre ++ x :: y :: post).length).take pre.length ++
      (List.finRange (pre ++ x :: y :: post).length).drop (pre.length + 2)) :
    Equiv.swap (firstPlace pre post x y) (secondPlace pre post x y) a = a := by
  have hn := List.nodup_finRange (pre ++ x :: y :: post).length
  rw [finRange_split pre post x y] at hn
  refine Equiv.swap_apply_of_ne_of_ne ?_ ?_ <;> rintro rfl <;>
    simp [List.nodup_append, List.nodup_cons] at ha hn <;> grind

/-- The positions of the exchanged list, read in the list. -/
theorem map_symm_swapPositions :
    (List.finRange (pre ++ y :: x :: post).length).map (swapPositions pre post x y).symm =
      (List.finRange (pre ++ x :: y :: post).length).take pre.length ++
        secondPlace pre post x y :: firstPlace pre post x y ::
          (List.finRange (pre ++ x :: y :: post).length).drop (pre.length + 2) := by
  have h : (pre ++ x :: y :: post).length = (pre ++ y :: x :: post).length := by simp
  rw [show List.finRange (pre ++ y :: x :: post).length =
    (List.finRange (pre ++ x :: y :: post).length).map (Fin.cast h) by
      apply List.ext_getElem <;> simp, List.map_map]
  rw [List.map_congr_left (f := (swapPositions pre post x y).symm ∘ Fin.cast h)
    (g := Equiv.swap (firstPlace pre post x y) (secondPlace pre post x y))
    fun a _ => (swapPositions pre post x y).symm_apply_eq.2 (by simp [swapPositions])]
  conv_lhs => rw [finRange_split pre post x y]
  rw [List.map_append, List.map_cons, List.map_cons, Equiv.swap_apply_left,
    Equiv.swap_apply_right,
    List.map_congr_left (l := (List.finRange _).take pre.length)
      (f := ⇑(Equiv.swap (firstPlace pre post x y) (secondPlace pre post x y))) (g := id)
      fun a ha => swap_eq_self_of_mem pre post x y (List.mem_append_left _ ha),
    List.map_congr_left (l := (List.finRange _).drop (pre.length + 2))
      (f := ⇑(Equiv.swap (firstPlace pre post x y) (secondPlace pre post x y))) (g := id)
      fun a ha => swap_eq_self_of_mem pre post x y (List.mem_append_right _ ha),
    List.map_id, List.map_id]

end Positions

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {V : Interaction n M ι} {G : GaugeData n M N}
  {k : ℕ} {τ : Fin k → V.Monomial}

variable (V τ) in
/-- A boundary vertex with its insertions. -/
def boundaryBlock {l : List (G.variables ι).Point} (b : Fin (boundaryCount G l)) :
    List (GraphSlot V G τ l) :=
  Sum.inl (Sum.inr b) :: (boundaryInsertions V G τ l b).map Sum.inr

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- A boundary vertex with its fields has total degree `n`. -/
theorem degreeTotal_boundaryBlock {l : List (G.variables ι).Point} {α : Type*}
    (f : GraphSlot V G τ l → α) (b : Fin (boundaryCount G l)) :
    degreeTotal (keyed slotItemDegree f (boundaryBlock V τ b)) = (n : ℤ) := by
  have hfield : ∀ p, slotItemDegree (Sum.inr (Sum.inr ⟨b, p⟩) : GraphSlot V G τ l) =
      if (blockAt G l b).1 then (n : ℤ) - 1 else 1 := fun p => by
    simp only [slotItemDegree, HalfEdge.field]
    cases (blockAt G l b).1 <;> rfl
  simp only [degreeTotal, keyed, boundaryBlock, boundaryInsertions, List.map_cons, List.map_map,
    List.sum_cons]
  rw [List.map_congr_left
      (f := Prod.fst ∘ (fun a => (slotItemDegree a, f a)) ∘ Sum.inr ∘ fun p => Sum.inr ⟨b, p⟩)
      (g := fun _ => if (blockAt G l b).1 then (n : ℤ) - 1 else 1)
      fun p _ => hfield p, List.map_const', List.sum_replicate, List.length_finRange,
    show slotItemDegree (Sum.inl (Sum.inr b) : GraphSlot V G τ l) =
      compositeDegree n (blockAt G l b).1 (blockAt G l b).2.length from rfl]
  simp only [compositeDegree, nsmul_eq_mul]
  cases (blockAt G l b).1 <;> simp <;> ring

variable {l l' : List (G.variables ι).Point}
  (e : Fin l.length ≃ Fin l'.length) (hget : ∀ a, l'.get (e a) = l.get a)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The positions of the vertices in the order of the second list. -/
theorem map_get_vertexEquiv_symm :
    ((List.finRange (boundaryCount G l')).map (vertexEquiv e hget).symm).map
        (boundaryPositions G l).get =
      ((List.finRange l'.length).map e.symm).filter
        fun a => (CompositeIndex.block? (l.get a).1).isSome := by
  rw [List.filter_map]
  refine Eq.trans ?_ (congrArg (List.map e.symm)
    (show boundaryPositions G l' = _ from List.filter_congr fun a _ => by
      rw [Function.comp_apply, ← hget, Equiv.apply_symm_apply]))
  refine Eq.trans ?_ (congrArg (List.map e.symm) (List.map_get_finRange (boundaryPositions G l')))
  refine ((List.map_map ..).trans (Eq.trans ?_ (List.map_map ..).symm))
  refine List.map_congr_left fun b _ => ?_
  have h := boundaryPositions_get_vertexEquiv e hget ((vertexEquiv e hget).symm b)
  rw [Equiv.apply_symm_apply] at h
  exact (e.symm_apply_eq.2 h).symm

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The action of the second list, read in the first. -/
theorem map_symm_actionSlots :
    (actionSlots V G τ l').map (slotEquiv V τ e hget).symm =
      ((List.finRange k).flatMap fun v => Sum.inl (Sum.inl v) ::
          (bulkInsertions V G τ l v).map Sum.inr) ++
        ((List.finRange (boundaryCount G l')).map (vertexEquiv e hget).symm).flatMap
          (boundaryBlock V τ) := by
  set S := slotEquiv V τ e hget
  unfold actionSlots
  rw [List.map_append, List.map_flatMap, List.map_flatMap, List.flatMap_map]
  congr 1
  · refine List.flatMap_congr fun v _ => ?_
    simp only [List.map_cons, bulkInsertions, List.map_map]
    exact congrArg₂ List.cons (S.symm_apply_eq.2 rfl)
      (List.map_congr_left fun p _ => S.symm_apply_eq.2 rfl)
  · refine List.flatMap_congr fun b' _ => ?_
    obtain ⟨b, rfl⟩ := (vertexEquiv e hget).surjective b'
    rw [Equiv.symm_apply_apply]
    have hlen : (blockAt G l' (vertexEquiv e hget b)).2.length = (blockAt G l b).2.length :=
      congrArg (fun z => z.2.length) (blockAt_vertexEquiv e hget b)
    simp only [boundaryBlock, boundaryInsertions, List.map_cons, List.map_map]
    rw [show List.finRange (blockAt G l' (vertexEquiv e hget b)).2.length =
      (List.finRange (blockAt G l b).2.length).map (Fin.cast hlen.symm) by
        apply List.ext_getElem <;> simp [hlen], List.map_map]
    exact congrArg₂ List.cons (S.symm_apply_eq.2 rfl)
      (List.map_congr_left fun p _ => S.symm_apply_eq.2 rfl)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The vertices in the order of the second list, as a permutation. -/
theorem map_vertexPerm_symm :
    (List.finRange (boundaryCount G l)).map (vertexPerm e hget).symm =
      (List.finRange (boundaryCount G l')).map (vertexEquiv e hget).symm := by
  have h := boundaryCount_variableMap (G := G) e hget
  rw [show List.finRange (boundaryCount G l) =
    (List.finRange (boundaryCount G l')).map (Fin.cast h) by
      apply List.ext_getElem <;> simp [h], List.map_map]
  rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Vertices in one order give no sign. -/
theorem signs_of_same_order
    (h : (List.finRange (boundaryCount G l')).map (vertexEquiv e hget).symm =
      List.finRange (boundaryCount G l))
    (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) :
    orderSign e hget P * Equiv.Perm.sign (vertexPerm e hget) ^ n = 1 := by
  have hperm : (vertexPerm e hget).symm = Equiv.refl _ := Equiv.ext fun b =>
    (List.map_inj_left (g := id)).1
      (by rw [map_vertexPerm_symm e hget, h, List.map_id]) b (List.mem_finRange b)
  rw [show vertexPerm e hget = Equiv.refl _ by
      rw [← (vertexPerm e hget).symm_symm, hperm]; rfl,
    orderSign, map_symm_actionSlots e hget, h,
    show ((List.finRange k).flatMap fun v => (Sum.inl (Sum.inl v) : GraphSlot V G τ l) ::
        (bulkInsertions V G τ l v).map Sum.inr) ++
      (List.finRange (boundaryCount G l)).flatMap (boundaryBlock V τ) = actionSlots V G τ l from rfl,
    Int.units_mul_self]
  simp

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Two exchanged vertices give no sign: the action gives `(-1) ^ (n n)`, the points `(-1) ^ n`. -/
theorem signs_of_exchanged_vertices {P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length}
    (hP : IsGraph V G τ l P) {C D : List (Fin (boundaryCount G l))}
    {b₀ b₁ : Fin (boundaryCount G l)}
    (hfin : List.finRange (boundaryCount G l) = C ++ b₀ :: b₁ :: D)
    (h : (List.finRange (boundaryCount G l')).map (vertexEquiv e hget).symm =
      C ++ b₁ :: b₀ :: D) :
    orderSign e hget P * Equiv.Perm.sign (vertexPerm e hget) ^ n = 1 := by
  classical
  have hnd : (C ++ b₀ :: b₁ :: D).Nodup := hfin ▸ List.nodup_finRange _
  have hne : b₀ ≠ b₁ := by
    simp [List.nodup_append, List.nodup_cons] at hnd
    exact hnd.2.1.1.1
  have hperm : (vertexPerm e hget).symm = Equiv.swap b₀ b₁ := Equiv.ext fun b => by
    refine (List.map_inj_left (g := Equiv.swap b₀ b₁)).1 ?_ b (List.mem_finRange b)
    rw [map_vertexPerm_symm e hget, h, hfin, List.map_append, List.map_cons, List.map_cons,
      Equiv.swap_apply_left, Equiv.swap_apply_right]
    have hfix : ∀ c ∈ C ++ D, Equiv.swap b₀ b₁ c = c := fun c hc => by
      refine Equiv.swap_apply_of_ne_of_ne ?_ ?_ <;> rintro rfl <;>
        simp [List.nodup_append, List.nodup_cons] at hc hnd <;> grind
    rw [List.map_congr_left (l := C) (f := ⇑(Equiv.swap b₀ b₁)) (g := id)
        fun c hc => hfix c (List.mem_append_left _ hc),
      List.map_congr_left (l := D) (f := ⇑(Equiv.swap b₀ b₁)) (g := id)
        fun c hc => hfix c (List.mem_append_right _ hc),
      List.map_id, List.map_id]
  set f := slotKey (HalfEdge.rank P)
  have hkeys : ((actionSlots V G τ l).map f).Nodup :=
    ((flatMap_slotBlock_perm hP).map _).nodup_iff.1
      (List.pairwise_map.2 ((pairwise_slotKey_rank hP).imp ne_of_lt))
  have hdis : ∀ u ∈ keyed slotItemDegree f (boundaryBlock V τ b₀),
      ∀ v ∈ keyed slotItemDegree f (boundaryBlock V τ b₁), u.2 ≠ v.2 := by
    intro u hu v hv he
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hu
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hv
    rw [show actionSlots V G τ l = ((List.finRange k).flatMap fun v =>
        Sum.inl (Sum.inl v) :: (bulkInsertions V G τ l v).map Sum.inr) ++
      (List.finRange (boundaryCount G l)).flatMap (boundaryBlock V τ) from rfl,
      hfin, List.map_append, List.nodup_append] at hkeys
    have := hkeys.2.1
    simp only [List.flatMap_append, List.flatMap_cons, List.map_append, List.nodup_append,
      List.mem_append, List.mem_map] at this
    exact this.2.1.2.2 (f a) ⟨a, ha, rfl⟩ (f c) (Or.inl ⟨c, hc, rfl⟩) he
  have hsplit : ∀ a b : Fin (boundaryCount G l),
      keyed slotItemDegree f (((List.finRange k).flatMap fun v =>
        Sum.inl (Sum.inl v) :: (bulkInsertions V G τ l v).map Sum.inr) ++
        (C ++ a :: b :: D).flatMap (boundaryBlock V τ)) =
      (keyed slotItemDegree f ((List.finRange k).flatMap fun v =>
        Sum.inl (Sum.inl v) :: (bulkInsertions V G τ l v).map Sum.inr) ++
        keyed slotItemDegree f (C.flatMap (boundaryBlock V τ))) ++
        keyed slotItemDegree f (boundaryBlock V τ a) ++
        keyed slotItemDegree f (boundaryBlock V τ b) ++
        keyed slotItemDegree f (D.flatMap (boundaryBlock V τ)) := fun a b => by
    simp [keyed, List.flatMap_append, List.flatMap_cons, List.append_assoc]
  have hsign : Equiv.Perm.sign (vertexPerm e hget) = -1 := by
    rw [← Equiv.Perm.sign_symm, hperm, Equiv.Perm.sign_swap hne]
  rw [orderSign, map_symm_actionSlots e hget, h, hsign, hsplit,
    show actionSlots V G τ l = ((List.finRange k).flatMap fun v =>
        Sum.inl (Sum.inl v) :: (bulkInsertions V G τ l v).map Sum.inr) ++
      (List.finRange (boundaryCount G l)).flatMap (boundaryBlock V τ) from rfl, hfin, hsplit,
    sortingSign_swap_blocks _ _ _ _ hdis, degreeTotal_boundaryBlock, degreeTotal_boundaryBlock,
    mul_comm ((n : ℤ) * n).negOnePow, ← mul_assoc, Int.units_mul_self, one_mul]
  rcases Nat.even_or_odd n with hn | hn
  · rw [Int.negOnePow_even _ ((Int.even_coe_nat n).2 hn |>.mul_right _), hn.neg_one_pow, one_mul]
  · rw [Int.negOnePow_odd _ ((Int.odd_coe_nat n).2 hn |>.mul ((Int.odd_coe_nat n).2 hn)),
      hn.neg_one_pow]
    decide

omit e hget l l' [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The signs of two neighbours exchanged are the Koszul sign alone. -/
theorem signs_swapPositions (pre post : List (G.variables ι).Point) (x y : (G.variables ι).Point)
    {P : HalfEdge V G τ (pre ++ x :: y :: post) →
      HalfEdge V G τ (pre ++ x :: y :: post) ⊕ Fin (pre ++ x :: y :: post).length}
    (hP : IsGraph V G τ (pre ++ x :: y :: post) P) :
    orderSign (swapPositions pre post x y) (get_swapPositions pre post x y) P *
        positionSign (swapPositions pre post x y) *
        Equiv.Perm.sign (vertexPerm (swapPositions pre post x y)
          (get_swapPositions pre post x y)) ^ n =
      ((G.variables ι).degree y.1 * (G.variables ι).degree x.1).negOnePow := by
  let l := pre ++ x :: y :: post
  let p : Fin l.length := firstPlace pre post x y
  let q : Fin l.length := secondPlace pre post x y
  let e := swapPositions pre post x y
  have hget := get_swapPositions pre post x y
  set A := (List.finRange l.length).take pre.length
  set B := (List.finRange l.length).drop (pre.length + 2)
  have hAB : List.finRange l.length = A ++ p :: q :: B := finRange_split pre post x y
  have hp : l.get p = x := by simp [l, p, firstPlace]
  have hq : l.get q = y := by simp [l, q, secondPlace]
  have hpos : positionSign e =
      ((G.variables ι).degree y.1 * (G.variables ι).degree x.1).negOnePow := by
    have hep : (e p).1 = pre.length + 1 := by
      simp [e, p, swapPositions, firstPlace, secondPlace]
    have heq : (e q).1 = pre.length := by
      simp [e, q, swapPositions, firstPlace, secondPlace]
    have hfix : ∀ a ∈ A ++ B, (e a).1 = a.1 := fun a ha => by
      simp only [e, swapPositions, Equiv.trans_apply, finCongr_apply, Fin.val_cast]
      rw [swap_eq_self_of_mem pre post x y ha]
    set deg : Fin l.length → ℤ := fun a => (G.variables ι).degree (l.get a).1
    show sortingSign (keyed deg (fun a => (e a).1) (List.finRange l.length)) = _
    rw [hAB, keyed, List.map_append, List.map_cons, List.map_cons,
      sortingSign_swap_adjacent _ _ (by
        show (e p).1 ≠ (e q).1
        rw [hep, heq]; simp)]
    rw [show sortingSign _ = 1 from sortingSign_eq_one ?_, mul_one]
    · show (deg p * deg q).negOnePow = _
      simp only [deg, hp, hq, mul_comm]
    · have h2 : A.map (fun a => (deg a, (e a).1)) ++ (deg q, (e q).1) :: (deg p, (e p).1) ::
          B.map (fun a => (deg a, (e a).1)) =
          (List.finRange l.length).map fun a =>
            (deg (Equiv.swap p q a), a.1) := by
        rw [hAB, List.map_append, List.map_cons, List.map_cons, Equiv.swap_apply_left,
          Equiv.swap_apply_right, hep, heq]
        refine congrArg₂ (· ++ ·) (List.map_congr_left fun a ha => ?_)
          (congrArg (fun t => _ :: _ :: t) (List.map_congr_left fun a ha => ?_))
        · rw [hfix a (List.mem_append_left _ ha),
            show Equiv.swap p q a = a from swap_eq_self_of_mem pre post x y (List.mem_append_left _ ha)]
        · rw [hfix a (List.mem_append_right _ ha),
            show Equiv.swap p q a = a from
              swap_eq_self_of_mem pre post x y (List.mem_append_right _ ha)]
      rw [h2]
      exact List.pairwise_map.2 ((List.pairwise_lt_finRange _).imp fun hlt => le_of_lt hlt)
  suffices key : orderSign e hget P * Equiv.Perm.sign (vertexPerm e hget) ^ n = 1 by
    exact (mul_right_comm _ _ _).trans ((congrArg (· * positionSign e) key).trans
      ((one_mul _).trans hpos))
  set pr : Fin l.length → Bool := fun a => (CompositeIndex.block? (l.get a).1).isSome
  have hL : ((List.finRange (boundaryCount G (pre ++ y :: x :: post))).map
      (vertexEquiv e hget).symm).map (boundaryPositions G l).get =
        (A ++ q :: p :: B).filter pr :=
    (map_get_vertexEquiv_symm e hget).trans (congrArg _ (map_symm_swapPositions pre post x y))
  have hbp : boundaryPositions G l = (A ++ p :: q :: B).filter pr := congrArg (List.filter pr) hAB
  have hinj : Function.Injective (boundaryPositions G l).get :=
    List.nodup_iff_injective_get.1 ((List.nodup_finRange _).filter _)
  by_cases hboth : pr p = true ∧ pr q = true
  · rw [List.filter_append, List.filter_cons_of_pos hboth.1, List.filter_cons_of_pos hboth.2]
      at hbp
    rw [List.filter_append, List.filter_cons_of_pos hboth.2, List.filter_cons_of_pos hboth.1]
      at hL
    obtain ⟨C, R, hCR, hC, hR⟩ := List.map_eq_append_iff.1
      ((List.map_get_finRange (boundaryPositions G l)).trans hbp)
    obtain ⟨b₀, R₁, rfl, hb₀, hR₁⟩ := List.map_eq_cons_iff.1 hR
    obtain ⟨b₁, D, rfl, hb₁, hD⟩ := List.map_eq_cons_iff.1 hR₁
    refine signs_of_exchanged_vertices e hget hP (C := C) (D := D) (b₀ := b₀) (b₁ := b₁) hCR ?_
    refine List.map_injective_iff.2 hinj (hL.trans ?_)
    refine Eq.symm (List.map_append.trans (congrArg₂ (· ++ ·) hC ?_))
    exact congrArg₂ List.cons hb₁ (congrArg₂ List.cons hb₀ hD)
  · refine signs_of_same_order e hget ?_ P
    refine List.map_injective_iff.2 hinj (hL.trans ?_)
    refine Eq.trans ?_ ((List.map_get_finRange (boundaryPositions G l)).trans hbp).symm |>.trans rfl
    rcases Bool.eq_false_or_eq_true (pr p) with hp' | hp' <;>
      rcases Bool.eq_false_or_eq_true (pr q) with hq' | hq' <;>
        simp [List.filter_append, hp', hq'] at hboth ⊢

variable [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N]
  {oM : Manifold.Orientation (𝓡∂ (n + 1)) M} {oN : Manifold.Orientation (𝓡 n) N}

omit τ e hget l l' k in
/-- **Exchanging two neighbouring variables** of the state gives their Koszul sign. -/
theorem feynmanState_swap (hdeg : ∀ r, G.deg r ≤ n + 1) (pre post : List (G.variables ι).Point)
    (x y : (G.variables ι).Point) :
    feynmanState V G oM oN (pre ++ x :: y :: post) =
      koszulSign StateRing ((G.variables ι).degree x.1) ((G.variables ι).degree y.1) *
        feynmanState V G oM oN (pre ++ y :: x :: post) := by
  classical
  ext1 K
  rw [coeff_koszulSign_mul, coeff_feynmanState, coeff_feynmanState, mul_smul_comm, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Finset.mul_sum]
  refine ((Finset.sum_equiv (variableMap V τ (swapPositions pre post y x)
    (get_swapPositions pre post y x))
    (fun P => by simp [isGraph_variableMap]) fun P hP => ?_)).symm
  have hP := (Finset.mem_filter.1 hP).2
  rw [graphWeight_variableMap _ _ hP hdeg, signs_swapPositions pre post y x hP, hbarMonomial,
    LaurentPolynomial.T_zero, mul_one]
  simp [signValue]

omit τ e hget l l' k in
/-- **The state is a formal functional.** -/
theorem feynmanState_mem_formalFunctionals (hdeg : ∀ r, G.deg r ≤ n + 1)
    (hconv : FeynmanStateConverges V G oM oN) :
    feynmanState V G oM oN ∈ formalFunctionals (G.variables ι) StateRing :=
  ⟨fun pre post i v v' => feynmanState_add_entry hconv pre post i v v',
    fun pre post i c v => feynmanState_smul_entry pre post i c v,
    fun pre post x y => feynmanState_swap hdeg pre post x y⟩

omit τ e hget l l' k in
/-- The state of a gauge fixing is a formal functional. -/
theorem feynmanState_gaugeData_mem_formalFunctionals {P : PolarisedManifold n}
    {gf : GaugeFixing P} (c : ResidualBases gf) (V : Interaction n P.M ι)
    (hconv : FeynmanStateConverges V c.gaugeData P.orientation P.boundaryOrientation) :
    feynmanState V c.gaugeData P.orientation P.boundaryOrientation ∈
      formalFunctionals (c.gaugeData.variables ι) StateRing :=
  feynmanState_mem_formalFunctionals
    (fun (r : Σ p : Fin (n + 2), Fin (c.rank p)) => Nat.le_of_lt_succ r.1.2) hconv

end FieldTheoryResults.BVBFV
