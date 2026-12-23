/-
Twists slide along cups and caps.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Decomp.UnitBands
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Rule.BraidCabling
import Canon.FiniteTypeFoundations.FiniteType.Proofs.LinkedRings.BandCable
import Canon.FiniteTypeFoundations.FiniteType.Proofs.LinkedRings.ClaspedPair
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.ClaspBraid
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.DoubledTwists

/-!
# Twists slide along cups and caps

A band which goes into or out of a block of two passes a pure braid with that strand doubled.
So after a cup the twist of a strand with both legs does nothing, below a cap alike, and the
twists of the other strands pass a new cup unchanged.

## Main results

* `FiniteTypeFoundations.LinkedRings.braidMap_intoPair`, `braidMap_outOfPair`: the doubled
  strand.
* `FiniteTypeFoundations.LinkedRings.intoPair_doubleAt_pureA`,
  `doubleAt_pureA_outOfPair`: a twist with both legs of a cup or a cap.
* `FiniteTypeFoundations.LinkedRings.braidMap_pureA_insertPair`: the other strands.
-/

open CategoryTheory MonoidalCategory Braid Braid.BraidGroup

universe v u

noncomputable section

namespace FiniteTypeFoundations.LinkedRings

open PureBraid CylinderLie

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable {n : ℕ} {A B : List C} {a u v : C}

/-- **A band going into a pair passes a pure braid, which doubles the strand.** -/
theorem braidMap_intoPair (φ : a ⟶ prodList [u, v]) (hn : (A ++ a :: B).length = n)
    (hn' : (A ++ ([u, v] ++ B)).length = n + 1) {M : Fin n} (hM : (M : ℕ) = A.length)
    (w : ↥(PureBraidGroup n)) :
    braidMap (A ++ a :: B) hn w ≫ intoBlock A [u, v] B φ =
      intoBlock A [u, v] B φ ≫ braidMap (A ++ ([u, v] ++ B)) hn' (doubleAt M w) := by
  obtain ⟨w, hw⟩ := w
  obtain ⟨ws, rfl⟩ : ∃ ws, BraidGroup.mk n (FreeGroup.mk ws) = w := by
    obtain ⟨q, rfl⟩ := BraidGroup.mk_surjective n w
    exact ⟨q.toWord, by rw [FreeGroup.mk_toWord]⟩
  obtain ⟨ws', hpos, hmk⟩ := exists_word_doubleAt (c := ⟨_, hw⟩) (v := ws) rfl M
  have hw' : BraidGroup.mk (n + 1) (FreeGroup.mk ws') ∈ PureBraidGroup (n + 1) :=
    hmk ▸ (doubleAt M _).2
  rw [show doubleAt M ⟨_, hw⟩ = ⟨_, hw'⟩ from Subtype.ext hmk.symm]
  have hB : n - ((M : ℕ) + 1) = B.length := by simp at hn; omega
  simp only [braidMap, bandsHom_mk, hpos, hM]
  rw [show n - (A.length + 1) = B.length by omega]
  exact wordMap_intoBlock A [u, v] B φ
    (permuteBy_positions_of_mem hw (by simp at hn ⊢; omega))

/-- **A pair going out to a band passes the doubled braid, which becomes the braid.** -/
theorem braidMap_outOfPair (ψ : prodList [u, v] ⟶ a) (hn : (A ++ a :: B).length = n)
    (hn' : (A ++ ([u, v] ++ B)).length = n + 1) {M : Fin n} (hM : (M : ℕ) = A.length)
    (w : ↥(PureBraidGroup n)) :
    outOfBlock A [u, v] B ψ ≫ braidMap (A ++ a :: B) hn w =
      braidMap (A ++ ([u, v] ++ B)) hn' (doubleAt M w) ≫ outOfBlock A [u, v] B ψ := by
  obtain ⟨w, hw⟩ := w
  obtain ⟨ws, rfl⟩ : ∃ ws, BraidGroup.mk n (FreeGroup.mk ws) = w := by
    obtain ⟨q, rfl⟩ := BraidGroup.mk_surjective n w
    exact ⟨q.toWord, by rw [FreeGroup.mk_toWord]⟩
  obtain ⟨ws', hpos, hmk⟩ := exists_word_doubleAt (c := ⟨_, hw⟩) (v := ws) rfl M
  have hw' : BraidGroup.mk (n + 1) (FreeGroup.mk ws') ∈ PureBraidGroup (n + 1) :=
    hmk ▸ (doubleAt M _).2
  rw [show doubleAt M ⟨_, hw⟩ = ⟨_, hw'⟩ from Subtype.ext hmk.symm]
  simp only [braidMap, bandsHom_mk, hpos, hM]
  rw [show n - (A.length + 1) = B.length by simp at hn; omega]
  exact wordMap_outOfBlock A [u, v] B ψ
    (permuteBy_positions_of_mem hw (by simp at hn ⊢; omega))

omit [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] in
/-- The sum of the first `k` of the sizes of singles with one empty band among them. -/
private theorem sum_take_sizes (l r k : ℕ) (hk : k ≤ l + (r + 1)) :
    ((List.replicate l 1 ++ 0 :: List.replicate r 1).take k).sum = if k ≤ l then k else k - 1 := by
  rw [List.take_append, List.sum_append]
  simp only [List.length_replicate]
  split_ifs with h
  · simp [List.take_replicate, Nat.sub_eq_zero_of_le h, Nat.min_eq_left h]
  · obtain ⟨e, he⟩ : ∃ e, k - l = e + 1 := ⟨k - l - 1, by omega⟩
    rw [he, List.take_succ_cons]
    simp [List.take_replicate]
    omega

omit [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] in
/-- A list with two places marked. -/
private theorem exists_split_two (ks : List ℕ) {p q : ℕ} (hpq : p < q) (hq : q < ks.length) :
    ∃ (X Y Z : List ℕ), ks = X ++ (ks[p] :: (Y ++ [ks[q]]) ++ Z) ∧ p = X.length ∧
      q = X.length + Y.length + 1 ∧ X.sum = (ks.take p).sum ∧
      X.sum + ks[p] + Y.sum = (ks.take q).sum := by
  refine ⟨ks.take p, (ks.drop (p + 1)).take (q - p - 1), ks.drop (q + 1), ?_, by simp; omega,
    by simp; omega, rfl, ?_⟩
  · have e : (ks.drop (p + 1)).drop (q - p - 1) = ks.drop q := by
      rw [List.drop_drop]
      congr 1
      omega
    conv_lhs => rw [← List.take_append_drop p ks, List.drop_eq_getElem_cons (by omega),
      ← List.take_append_drop (q - p - 1) (ks.drop (p + 1)), e,
      List.drop_eq_getElem_cons hq]
    simp
  · have e : ks.take q = ks.take p ++ ks[p] :: (ks.drop (p + 1)).take (q - p - 1) := by
      obtain ⟨d, rfl⟩ : ∃ d, q = p + (d + 1) := ⟨q - p - 1, by omega⟩
      rw [List.take_add, List.drop_eq_getElem_cons (by omega), List.take_succ_cons,
        show p + (d + 1) - p - 1 = d by omega]
    rw [e]
    simp
    omega

/-- The number of a strand among the others than the one at `M`. -/
private def below (M x : ℕ) : ℕ := if x ≤ M then x else x - 1

/-- **A twist on bands one of which is empty**: nothing if it meets the empty one, and the twist
of the others else. -/
theorem wordMap_claspAt_unit {p q : ℕ} (hpq : p < q) (hq : q < (A ++ 𝟙_ C :: B).length) :
    wordMap (claspAt p q) (A ++ 𝟙_ C :: B) ≫ intoBlock A [] B (𝟙 (𝟙_ C)) =
      intoBlock A [] B (𝟙 (𝟙_ C)) ≫
        (if p = A.length ∨ q = A.length then 𝟙 _ else
          wordMap (claspAt (below A.length p) (below A.length q)) (A ++ ([] ++ B))) := by
  have hlen : A.length + (B.length + 1) = (A ++ 𝟙_ C :: B).length := by simp
  have hpure : permuteBy (claspAt p q) (List.range (A.length + (B.length + 1))) =
      List.range (A.length + (B.length + 1)) := by
    obtain ⟨ws, h1, h2⟩ := mk_claspAt (N := A.length + (B.length + 1)) ⟨p, by omega⟩ ⟨q, by omega⟩
      hpq
    rw [← h1]
    exact permuteBy_positions_of_mem (h2 ▸ inv_mem (PureBraidGroup.A_mem _ _)) List.length_range
  rw [wordMap_intoBlock A [] B (𝟙 (𝟙_ C)) hpure]
  congr 1
  refine wordMap_eq ?_
  set ks := List.replicate A.length 1 ++ 0 :: List.replicate B.length 1 with hks
  have hk : ∀ k ∈ ks, k ≤ 1 := fun k h => by
    simp [hks] at h
    omega
  have hkl : ks.length = A.length + (B.length + 1) := by simp [hks]
  have hget : ∀ x (hx : x < ks.length), ks[x] = if x = A.length then 0 else 1 := fun x hx => by
    simp only [hks, List.getElem_append, List.length_replicate, List.getElem_cons,
      List.getElem_replicate]
    split_ifs <;> omega
  obtain ⟨X, Y, Z, e, hp', hq', hX, hY⟩ := exists_split_two ks hpq (by omega)
  have h := crossTo_liftWord_claspAt (p := p) (q := q) hp' hq'
    ⟨hk _ (List.getElem_mem _), hk _ (List.getElem_mem _)⟩
    (by rw [← e]; exact hk) (A ++ ([] ++ B))
  rw [← e, hget p (by omega), hget q (by omega)] at h
  show crossTo (liftWord (claspAt p q) ks) (A ++ ([] ++ B)) = _
  rw [h]
  by_cases hpqM : p = A.length ∨ q = A.length
  · rw [if_pos hpqM, if_neg (by rcases hpqM with e | e <;> simp [e])]
  · obtain ⟨h1, h2⟩ := not_or.1 hpqM
    rw [if_neg hpqM, if_pos ⟨if_neg h1, if_neg h2⟩]
    rw [hget p (by omega), if_neg h1] at hY
    rw [sum_take_sizes A.length B.length p (by omega)] at hX
    rw [sum_take_sizes A.length B.length q (by omega)] at hY
    rw [show X.sum + Y.sum + 1 = below A.length q by simp only [below]; omega,
      show X.sum = below A.length p from hX, crossTo_eq_wordMap]
    obtain ⟨ws, h3, h4⟩ := mk_claspAt (N := (A ++ ([] ++ B)).length)
      ⟨below A.length p, by simp [below]; split_ifs <;> omega⟩
      ⟨below A.length q, by simp [below]; split_ifs <;> omega⟩
      (by simp [below, Fin.lt_def]; split_ifs <;> omega)
    rw [← h3]
    exact permuteBy_positions_of_mem (h4 ▸ inv_mem (PureBraidGroup.A_mem _ _)) rfl

/-- An empty band goes into no band by an isomorphism. -/
instance isIso_intoBlock_nil (A B : List C) : IsIso (intoBlock A [] B (𝟙 (𝟙_ C))) := by
  unfold intoBlock
  erw [MonoidalCategory.id_whiskerRight, Category.id_comp]
  exact ((appendIso A (𝟙_ C :: B)).symm ≪≫ whiskerLeftIso _ (appendIso [] B) ≪≫
    appendIso A ([] ++ B)).isIso_hom

omit [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] in
/-- A braid generator as a product of the two orders. -/
private theorem pureA_comm {k : ℕ} (x y : Fin k) : pureA x y = pureA y x :=
  Subtype.ext (PureBraidGroup.A_symm x y)

/-- The inverse twist of two strands is the word of their clasp. -/
theorem braidMap_inv_pureA {k : ℕ} (L : List C) (hL : L.length = k) {x y : Fin k} (h : x < y) :
    braidMap L hL (pureA x y)⁻¹ = wordMap (claspAt x y) L := by
  obtain ⟨ws, h1, h2⟩ := mk_claspAt x y h
  rw [← h1, show (pureA x y)⁻¹ = ⟨BraidGroup.mk k (FreeGroup.mk ws),
    h2 ▸ inv_mem (PureBraidGroup.A_mem x y)⟩ from Subtype.ext h2.symm]
  exact bandsHom_mk L hL ws _

/-- An equation of pure braids on bands passed along a morphism holds for the inverses. -/
theorem braidMap_comm_inv {k l : ℕ} {L L' : List C} (hL : L.length = k)
    (hL' : L'.length = l) {f : prodList L ⟶ prodList L'} {x : ↥(PureBraidGroup k)}
    {y : ↥(PureBraidGroup l)} (h : braidMap L hL x ≫ f = f ≫ braidMap L' hL' y) :
    braidMap L hL x⁻¹ ≫ f = f ≫ braidMap L' hL' y⁻¹ := by
  calc braidMap L hL x⁻¹ ≫ f
      = braidMap L hL x⁻¹ ≫ f ≫ braidMap L' hL' (y⁻¹ * y) := by simp [braidMap_one]
    _ = braidMap L hL x⁻¹ ≫ (f ≫ braidMap L' hL' y) ≫ braidMap L' hL' y⁻¹ := by
      rw [braidMap_mul, Category.assoc]
    _ = (braidMap L hL x⁻¹ ≫ braidMap L hL x) ≫ f ≫ braidMap L' hL' y⁻¹ := by
      rw [← h]; simp only [Category.assoc]
    _ = _ := by rw [← braidMap_mul, mul_inv_cancel, braidMap_one, Category.id_comp]

/-- **The twist of an empty band with another does nothing.** -/
theorem braidMap_pureA_unit (hn : (A ++ 𝟙_ C :: B).length = n) {M : Fin n}
    (hM : (M : ℕ) = A.length) (x : Fin n) :
    braidMap (A ++ 𝟙_ C :: B) hn (pureA x M) = 𝟙 _ := by
  rcases lt_trichotomy x M with h | rfl | h
  on_goal 2 => rw [show pureA x x = 1 from Subtype.ext (PureBraidGroup.A_self x), braidMap_one]
  all_goals
    have key : ∀ p q : Fin n, p < q → (p = M ∨ q = M) →
        braidMap (A ++ 𝟙_ C :: B) hn (pureA p q) = 𝟙 _ := fun p q hpq hor => by
      have h1 : braidMap (A ++ 𝟙_ C :: B) hn (pureA p q)⁻¹ = 𝟙 _ := by
        rw [← cancel_mono (intoBlock A [] B (𝟙 (𝟙_ C))), braidMap_inv_pureA _ hn hpq,
          wordMap_claspAt_unit hpq (by omega), if_pos
            (by rcases hor with rfl | rfl <;> simp [hM]), Category.id_comp, Category.comp_id]
      calc braidMap (A ++ 𝟙_ C :: B) hn (pureA p q)
          = braidMap (A ++ 𝟙_ C :: B) hn (pureA p q) ≫
              braidMap (A ++ 𝟙_ C :: B) hn (pureA p q)⁻¹ := by rw [h1, Category.comp_id]
        _ = 𝟙 _ := by rw [← braidMap_mul, inv_mul_cancel, braidMap_one]
  · exact key x M h (Or.inr rfl)
  · rw [pureA_comm]; exact key M x h (Or.inl rfl)

/-- **The twist of two others on bands one of which is empty** is their twist without it. -/
theorem braidMap_pureA_succAbove (hn : (A ++ 𝟙_ C :: B).length = n + 1)
    (hn' : (A ++ ([] ++ B)).length = n) {M : Fin (n + 1)} (hM : (M : ℕ) = A.length)
    (x y : Fin n) :
    braidMap (A ++ 𝟙_ C :: B) hn (pureA (M.succAbove x) (M.succAbove y)) ≫
        intoBlock A [] B (𝟙 (𝟙_ C)) =
      intoBlock A [] B (𝟙 (𝟙_ C)) ≫ braidMap (A ++ ([] ++ B)) hn' (pureA x y) := by
  wlog h : x < y generalizing x y
  · rcases (not_lt.1 h).eq_or_lt with rfl | h'
    · simp [show pureA y y = 1 from Subtype.ext (PureBraidGroup.A_self y),
        show pureA (M.succAbove y) (M.succAbove y) = 1 from
          Subtype.ext (PureBraidGroup.A_self _), braidMap_one]
    · rw [pureA_comm, this y x h', pureA_comm]
  have hv : ∀ z : Fin n, below A.length (M.succAbove z) = z ∧
      (M.succAbove z : ℕ) ≠ A.length := fun z => by
    have h : (M.succAbove z : ℕ) = if (z : ℕ) < M then (z : ℕ) else (z : ℕ) + 1 := by
      simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
      split_ifs <;> simp
    rw [h, below]
    split_ifs <;> constructor <;> omega
  have h' : M.succAbove x < M.succAbove y := Fin.strictMono_succAbove M h
  have k := braidMap_comm_inv (x := (pureA (M.succAbove x) (M.succAbove y))⁻¹)
    (y := (pureA x y)⁻¹) hn hn' (f := intoBlock A [] B (𝟙 (𝟙_ C))) (by
      rw [braidMap_inv_pureA _ hn h', wordMap_claspAt_unit h' (by omega),
        if_neg (by simp [(hv x).2, (hv y).2]), (hv x).1, (hv y).1, braidMap_inv_pureA _ hn' h])
  simpa only [inv_inv] using k

/-- **The twists of the other strands pass a new pair.** -/
theorem braidMap_pureA_insertPair (φ : 𝟙_ C ⟶ prodList [u, v])
    (hn : (A ++ ([] ++ B)).length = n) (hn₁ : (A ++ 𝟙_ C :: B).length = n + 1)
    (hn₂ : (A ++ ([u, v] ++ B)).length = n + 1 + 1) {M : Fin (n + 1)} (hM : (M : ℕ) = A.length)
    (x y : Fin n) :
    braidMap (A ++ ([] ++ B)) hn (pureA x y) ≫
        inv (intoBlock A [] B (𝟙 (𝟙_ C))) ≫ intoBlock A [u, v] B φ =
      (inv (intoBlock A [] B (𝟙 (𝟙_ C))) ≫ intoBlock A [u, v] B φ) ≫
        braidMap (A ++ ([u, v] ++ B)) hn₂
          (pureA (M.castSucc.succAbove (M.succAbove x)) (M.castSucc.succAbove (M.succAbove y))) := by
  have e : doubleAt M (pureA (M.succAbove x) (M.succAbove y)) =
      pureA (M.castSucc.succAbove (M.succAbove x)) (M.castSucc.succAbove (M.succAbove y)) :=
    Subtype.ext (doubled_A_of_ne M (M.succAbove_ne x) (M.succAbove_ne y))
  rw [← e, Category.assoc, ← braidMap_intoPair φ hn₁ hn₂ hM, ← Category.assoc,
    ← Category.assoc (inv _)]
  congr 1
  rw [IsIso.eq_inv_comp, ← Category.assoc, ← braidMap_pureA_succAbove hn₁ hn hM,
    Category.assoc, IsIso.hom_inv_id, Category.comp_id]

/-- **After a cup the twist of a strand with both legs does nothing.** -/
theorem intoPair_doubleAt_pureA (φ : 𝟙_ C ⟶ prodList [u, v]) (hn : (A ++ 𝟙_ C :: B).length = n)
    (hn' : (A ++ ([u, v] ++ B)).length = n + 1) {M : Fin n} (hM : (M : ℕ) = A.length) (x : Fin n) :
    intoBlock A [u, v] B φ ≫ braidMap (A ++ ([u, v] ++ B)) hn' (doubleAt M (pureA x M)) =
      intoBlock A [u, v] B φ := by
  rw [← braidMap_intoPair φ hn hn' hM, braidMap_pureA_unit hn hM, Category.id_comp]

/-- **Below a cap the twist of a strand with both legs does nothing.** -/
theorem doubleAt_pureA_outOfPair (ψ : prodList [u, v] ⟶ 𝟙_ C)
    (hn : (A ++ 𝟙_ C :: B).length = n) (hn' : (A ++ ([u, v] ++ B)).length = n + 1) {M : Fin n}
    (hM : (M : ℕ) = A.length) (x : Fin n) :
    braidMap (A ++ ([u, v] ++ B)) hn' (doubleAt M (pureA x M)) ≫ outOfBlock A [u, v] B ψ =
      outOfBlock A [u, v] B ψ := by
  rw [← braidMap_outOfPair ψ hn hn' hM, braidMap_pureA_unit hn hM, Category.comp_id]

end FiniteTypeFoundations.LinkedRings

end
