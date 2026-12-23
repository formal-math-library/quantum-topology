/-
The braid of a frame on empty legs.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Decomp.UnitBands
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Frames.ClaspPass
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.SlotCapTensor
import Canon.FiniteTypeFoundations.FiniteType.Proofs.DeltaClasses.DeltaCaps
import Canon.FiniteTypeFoundations.FiniteType.Proofs.LinkedRings.ClaspedPair
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.ForgetFrames

/-!
# A frame on empty legs

When the legs of the leaves are empty bands the clasps of a frame with leaves do nothing, so its
braid, with the legs carried last, is the braid of the frame without leaves beside them.

## Main results

* `FiniteTypeFoundations.CylinderLie.braidMap_units`.
-/

open CategoryTheory MonoidalCategory Braid
open Braid.BraidGroup (σNat)
open FiniteTypeFoundations.LinkedRings

universe v u

noncomputable section

namespace FiniteTypeFoundations.CylinderLie

variable {g m : ℕ}

/-- The strand before the position `p` among those of size one. -/
private theorem sum_take_ones (g m p : ℕ) :
    ((List.replicate (2 * g) 1 ++ (List.replicate (2 * m) 0 ++ List.replicate (2 * g) 1)).take p
      ).sum = min p (2 * g) + min (p - 2 * g - 2 * m) (2 * g) := by
  simp [List.take_append, List.take_replicate, List.sum_append]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- A clasp on bands some of which are empty is lifted. -/
private theorem crossTo_liftWord_clasps {ks : List ℕ} (hk : ∀ k ∈ ks, k ≤ 1) :
    ∀ (l : List (ℕ × ℕ)), (∀ pq ∈ l, pq.1 < pq.2 ∧ pq.2 < ks.length) → ∀ M : List C,
      crossTo (liftWord (l.flatMap fun pq => claspAt pq.1 pq.2) ks) M =
        crossTo (((l.filter fun pq => decide (ks.getD pq.1 0 = 1 ∧ ks.getD pq.2 0 = 1)).map
          fun pq => ((ks.take pq.1).sum, (ks.take pq.2).sum)).flatMap
            fun pq => claspAt pq.1 pq.2) M
  | [], _, _ => rfl
  | (p, q) :: l, h, M => by
    have ih := crossTo_liftWord_clasps hk l fun x hx => h x (List.mem_cons_of_mem _ hx)
    obtain ⟨hpq, hq⟩ := h (p, q) List.mem_cons_self
    obtain ⟨A, a, B, b, D, rfl, rfl, rfl⟩ : ∃ (A : List ℕ) (a : ℕ) (B : List ℕ) (b : ℕ)
        (D : List ℕ), ks = A ++ (a :: (B ++ [b]) ++ D) ∧ p = A.length ∧
          q = A.length + B.length + 1 := by
      refine ⟨ks.take p, ks[p], (ks.drop (p + 1)).take (q - p - 1), ks[q], ks.drop (q + 1), ?_,
        by simp; omega, by simp; omega⟩
      refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
      simp only [List.getElem_append, List.getElem_cons, List.length_take, List.length_drop,
        List.getElem_take, List.getElem_drop, List.length_cons, List.length_append,
        List.cons_append]
      split_ifs <;> grind
    have ha : (A ++ (a :: (B ++ [b]) ++ D)).getD A.length 0 = a := by simp
    have hb : (A ++ (a :: (B ++ [b]) ++ D)).getD (A.length + B.length + 1) 0 = b := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_append,
        show ¬ A.length + B.length + 1 < A.length by omega, show
        A.length + B.length + 1 - A.length = B.length + 1 by omega]
    have hsA : ((A ++ (a :: (B ++ [b]) ++ D)).take A.length).sum = A.sum := by simp
    have hsB : ((A ++ (a :: (B ++ [b]) ++ D)).take (A.length + B.length + 1)).sum =
        A.sum + a + B.sum := by
      simp [List.take_append, List.sum_append, add_assoc,
        List.take_of_length_le (show A.length ≤ A.length + (B.length + 1) by omega)]
    have hP : permuteBy (claspAt A.length (A.length + B.length + 1))
        (A ++ (a :: (B ++ [b]) ++ D)) = A ++ (a :: (B ++ [b]) ++ D) :=
      permuteBy_claspAt A D B a b rfl rfl
    have hab : a ≤ 1 ∧ b ≤ 1 := ⟨hk a (by simp), hk b (by simp)⟩
    have e := crossTo_liftWord_claspAt (C := C) (A := A) (B := B) (D := D) rfl rfl hab hk M
    rw [List.flatMap_cons, liftWord_append, hP, crossTo_append, List.filter_cons]
    have k := congrArg (fun y : Σ N : List C, prodList M ⟶ prodList N => afterTo y.2
      (crossTo (liftWord (l.flatMap fun pq => claspAt pq.1 pq.2) (A ++ (a :: (B ++ [b]) ++ D)))
        y.1)) e
    refine k.trans ?_
    simp only [ha, hb]
    by_cases hc : a = 1 ∧ b = 1
    · obtain ⟨rfl, rfl⟩ := hc
      simp only [and_self, decide_true, if_true, List.map_cons, List.flatMap_cons]
      rw [crossTo_append]
      show afterTo _ (crossTo _ (permuteBy _ M)) = _
      rw [ih]
      rw [hsA, hsB, show A.sum + 1 + B.sum = A.sum + B.sum + 1 by omega]
      rfl
    · rw [if_neg hc]
      simp only [hc, decide_false, Bool.false_eq_true, if_false]
      exact (afterTo_id _).trans (ih M)

/-- The sizes of bands which none is empty. -/
private theorem liftWord_ones (n : ℕ) (R : List ℕ) : ∀ w : List (ℕ × Bool),
    (∀ c ∈ w, c.1 + 1 < n) → liftWord w (List.replicate n 1 ++ R) = w
  | [], _ => rfl
  | c :: w, h => by
    have hs : ∀ i n, i + 1 < n →
        crossLift c.2 i (List.replicate n 1 ++ R) = [(i, c.2)] ∧
          swapAt i (List.replicate n 1 ++ R) = List.replicate n 1 ++ R := by
      intro i
      induction i with
      | zero =>
        intro n hn
        obtain ⟨n, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
        simp [List.replicate_succ, crossLift, swapAt, blockWord, moveWord, shiftBy]
      | succ i ih =>
        intro n hn
        obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
        simp [List.replicate_succ, crossLift, swapAt, ih n (by omega), shiftBy]
    obtain ⟨h1, h2⟩ := hs c.1 n (h c List.mem_cons_self)
    rw [liftWord, h1, h2, liftWord_ones n R w fun d hd => h d (List.mem_cons_of_mem _ hd)]
    rfl

/-- Bands carried past empty ones. -/
private theorem liftWord_blockWord_zeros (p : Bool) : ∀ (a b : ℕ) (R : List ℕ),
    liftWord (blockWord p a b) (List.replicate a 1 ++ (List.replicate b 0 ++ R)) = []
  | 0, _, _ => rfl
  | a + 1, b, R => by
    have h := permuteBy_blockWord p (List.replicate a 1) (List.replicate b 0) R
    simp only [List.length_replicate] at h
    rw [blockWord, List.replicate_succ, List.cons_append, liftWord_append]
    show liftWord (shiftBy [1].length (blockWord p a b))
        ([1] ++ (List.replicate a 1 ++ (List.replicate b 0 ++ R))) ++ liftWord (moveWord p b)
          (permuteBy (shiftBy [1].length (blockWord p a b))
            ([1] ++ (List.replicate a 1 ++ (List.replicate b 0 ++ R)))) = []
    rw [liftWord_shiftBy, liftWord_blockWord_zeros p a b R, permuteBy_shiftBy, h]
    have := liftWord_moveWord p (List.replicate b 0) (List.replicate a 1 ++ R)
    simp only [List.length_replicate] at this
    show shiftBy _ [] ++ liftWord (moveWord p b) (1 :: (List.replicate b 0 ++ _)) = []
    rw [this]
    simp [moveWord, shiftBy]

/-- The crossings of blocks are on their strands. -/
private theorem lt_of_mem_blockWord {p : Bool} : ∀ {a b : ℕ} {d : ℕ × Bool},
    d ∈ blockWord p a b → d.1 + 1 < a + b
  | 0, _, _, h => by simp [blockWord] at h
  | a + 1, b, d, h => by
    simp only [blockWord, moveWord, shiftBy, List.mem_append, List.mem_map, List.mem_range] at h
    rcases h with ⟨e, he, rfl⟩ | ⟨t, ht, rfl⟩
    · have := lt_of_mem_blockWord he; simp only; omega
    · simp only; omega

/-- **The braid of a frame on empty legs** is the braid of the frame without leaves beside
them. -/
theorem braidMap_units (col : Fin m → LeafSite g m) (x : ↥(PureBraidGroup (2 * (g + m + g))))
    (hx : wordProd (σNat _) (shiftBy (2 * g) (blockWord true (2 * g) (2 * m))) * x.1 =
      (frameBraid col).1 * wordProd (σNat _) (shiftBy (2 * g) (blockWord true (2 * g) (2 * m))))
    (R U : List C)
    (hR : R.length = 4 * g) (hU : U = List.replicate (2 * m) (𝟙_ C))
    (hL : (R ++ U).length = 2 * (g + m + g)) :
    braidMap (R ++ U) hL x =
      (appendIso R U).inv ≫ wordMap (frameCrossings (Fin.elim0 : Fin 0 → LeafSite g 0)) R ▷
        prodList U ≫ (appendIso R U).hom := by
  subst hU
  obtain ⟨P, Q, rfl, hP, hQ⟩ : ∃ P Q : List C, R = P ++ Q ∧ P.length = 2 * g ∧
      Q.length = 2 * g :=
    ⟨R.take (2 * g), R.drop (2 * g), (List.take_append_drop _ _).symm, by simp; omega,
      by simp; omega⟩
  obtain ⟨Be, hBe⟩ : ∃ Be : List (Option C),
      Be = P.map some ++ (Q.map some ++ List.replicate (2 * m) none) := ⟨_, rfl⟩
  obtain ⟨Bf, hBf⟩ : ∃ Bf : List (Option C),
      Bf = P.map some ++ (List.replicate (2 * m) none ++ Q.map some) := ⟨_, rfl⟩
  have sze : bandSizes Be =
      List.replicate (2 * g) 1 ++ (List.replicate (2 * g) 1 ++ List.replicate (2 * m) 0) := by
    simp [hBe, bandSizes, List.map_map, Function.comp_def, List.map_const', hP, hQ]
  have szf : bandSizes Bf =
      List.replicate (2 * g) 1 ++ (List.replicate (2 * m) 0 ++ List.replicate (2 * g) 1) := by
    simp [hBf, bandSizes, List.map_map, Function.comp_def, List.map_const', hP, hQ]
  have gBe : Be.map (·.getD (𝟙_ C)) = P ++ Q ++ List.replicate (2 * m) (𝟙_ C) := by
    simp [hBe, List.map_map, Function.comp_def]
  have rBe : Be.reduceOption = P ++ Q := by
    simp [hBe, List.reduceOption, List.filterMap_map]
  have rBf : Bf.reduceOption = P ++ Q := by
    simp [hBf, List.reduceOption, List.filterMap_map]
  -- the crossings of the frame
  have h0 : ∀ c ∈ frameCrossings (Fin.elim0 : Fin 0 → LeafSite g 0), c.1 + 1 < 4 * g := by
    obtain ⟨v, hv, -⟩ := exists_word_frameBraid (Fin.elim0 : Fin 0 → LeafSite g 0)
    intro c hc
    rw [← hv] at hc
    have := lt_of_mem_positions hc
    omega
  have hfp : ∀ pq ∈ framePairs col, pq.1 < pq.2 ∧ pq.2 < (bandSizes Bf).length := by
    intro pq h
    have := lt_of_mem_framePairs h
    simp [szf]
    omega
  have hfr : ∀ M : List C, crossTo (liftWord (frameCrossings col) (bandSizes Bf)) M =
      crossTo (frameCrossings (Fin.elim0 : Fin 0 → LeafSite g 0)) M := by
    intro M
    rw [frameCrossings_eq, frameCrossings_eq, crossTo_liftWord_clasps (by
      rw [szf]; simp only [List.mem_append, List.mem_replicate]
      rintro k (⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩) <;> omega) _ hfp]
    have hkeep : (framePairs col).filter (fun pq => decide
        ((bandSizes Bf).getD pq.1 0 = 1 ∧ (bandSizes Bf).getD pq.2 0 = 1)) =
        (framePairs col).filter (avoids g 0 m) := by
      refine List.filter_congr fun pq h => ?_
      have := hfp pq h
      have hget : ∀ j < (bandSizes Bf).length, ((bandSizes Bf).getD j 0 = 1 ↔
          (j < 2 * g ∨ 2 * (g + m) ≤ j)) := by
        intro j hj
        simp [szf] at hj
        simp only [szf, List.getD_eq_getElem?_getD, List.getElem?_append, List.length_replicate,
          List.getElem?_replicate]
        split_ifs <;> simp <;> omega
      simp only [avoids, Nat.add_zero, hget pq.1 (by omega), hget pq.2 (by omega)]
    rw [hkeep, filter_framePairs col (Fin.elim0 : Fin 0 → LeafSite g 0) Fin.elim0
      (fun p => if p < 2 * g then p else p + 2 * m) (fun a => a.elim0) (fun a => a.elim0)
      (fun a => a.elim0) le_rfl (fun p hp => if_pos hp) (fun a => a.elim0)
      (fun i => by split_ifs <;> omega)
      (fun F hF => by
        simp only [List.finRange_zero, List.flatMap_nil, List.flatMap_eq_nil_iff]
        exact fun a _ => hF a (Nat.zero_le _) a.isLt), List.map_map]
    refine congrArg (fun l => crossTo (List.flatMap _ l) M) ?_
    refine (List.map_congr_left fun pq h => ?_).trans (List.map_id _)
    have := lt_of_mem_framePairs h
    simp only [Function.comp_apply, szf, sum_take_ones, Prod.map_fst, Prod.map_snd, id]
    refine Prod.ext ?_ ?_ <;> simp only <;> split_ifs <;> omega
  -- the crossings which carry the cups
  obtain ⟨bw, hbw⟩ : ∃ bw, bw = shiftBy (2 * g) (blockWord true (2 * g) (2 * m)) := ⟨_, rfl⟩
  have hbe : permuteBy bw Be = Bf := by
    have h := permuteBy_blockWord true (Q.map some)
      (List.replicate (2 * m) (none : Option C)) []
    simp only [List.length_map, List.length_replicate, hQ, List.append_nil] at h
    rw [hbw, hBe, show 2 * g = (P.map some).length by simp [hP], permuteBy_shiftBy,
      List.length_map, hP, h, ← hBf]
  have hlift : liftWord bw (bandSizes Be) = [] := by
    have h := liftWord_blockWord_zeros true (2 * g) (2 * m) []
    rw [List.append_nil] at h
    have h' := liftWord_shiftBy (blockWord true (2 * g) (2 * m)) (List.replicate (2 * g) 1)
      (List.replicate (2 * g) 1 ++ List.replicate (2 * m) 0)
    rw [List.length_replicate, h] at h'
    rw [hbw, sze, h']
    rfl
  obtain ⟨κ, hκ, hκ'⟩ := exists_stripWord bw Be
  rw [hlift] at hκ'
  obtain ⟨κ, hκ, hκ'⟩ : ∃ κ : prodList (Be.map (·.getD (𝟙_ C))) ⟶
      prodList (Bf.map (·.getD (𝟙_ C))),
      crossTo bw (Be.map (·.getD (𝟙_ C))) = ⟨Bf.map (·.getD (𝟙_ C)), κ⟩ ∧
      κ ≫ (stripIso Bf).hom = (stripIso Be).hom ≫
        eqToHom (congrArg prodList (rBe.trans rBf.symm)) := by
    subst hbe
    refine ⟨κ, hκ, ?_⟩
    have gen : ∀ {A B : List C} (h : A = B) (f : prodList A ⟶ prodList B),
        (⟨A, 𝟙 _⟩ : Σ M : List C, prodList A ⟶ prodList M) = ⟨B, f⟩ →
          f = eqToHom (congrArg prodList h) := by
      rintro A B rfl f hf
      simpa [eq_comm] using hf
    rw [← gen (rBe.trans rBf.symm) _ hκ']
    simp
  have hW : ∀ {β : Type u} (M : List β), M.length = 2 * (g + m + g) →
      permuteBy (frameCrossings col) M = M := by
    intro β M hM
    obtain ⟨v, hv, hmk⟩ := exists_word_frameBraid col
    rw [← hv]
    exact permuteBy_positions_of_mem (hmk ▸ (frameBraid col).2) hM
  -- both sides through the bands which are not empty
  suffices key : ∀ (L : List C) (hL' : L.length = 2 * (g + m + g)), L = Be.map (·.getD (𝟙_ C)) →
      braidMap L hL' x =
        wordMap (frameCrossings (Fin.elim0 : Fin 0 → LeafSite g 0)) L by
    rw [key _ _ gBe.symm]
    refine wordMap_eq ?_
    rw [crossTo_appendTo _ _ _ (by simpa [hR] using h0), crossTo_eq_wordMap]
    · rfl
    · obtain ⟨v, hv, hmk⟩ := exists_word_frameBraid (Fin.elim0 : Fin 0 → LeafSite g 0)
      rw [← hv]
      exact permuteBy_positions_of_mem (hmk ▸ (frameBraid _).2) (by omega)
  rintro L hLe rfl
  have hlenF : (Bf.map (·.getD (𝟙_ C))).length = 2 * (g + m + g) := by
    rw [List.length_map, ← hbe, length_permuteBy, ← hLe, List.length_map]
  have hpos : positions (braidWordOf (2 * (g + m + g)) bw) = bw := positions_braidWordOf fun c hc =>
    by
      rw [hbw, shiftBy, List.mem_map] at hc
      obtain ⟨d, hd, rfl⟩ := hc
      have := lt_of_mem_blockWord hd
      show d.1 + 2 * g + 1 < _
      omega
  have hc := bandsHom_conj hLe hlenF (vg := braidWordOf (2 * (g + m + g)) bw)
    (by rw [hpos]; exact hκ) (w := x) (z := frameBraid col) (by
      rw [mk_braidWordOf, hbw]
      exact hx)
  obtain ⟨v, hv, hmk⟩ := exists_word_frameBraid col
  have hF : braidMap (Bf.map (·.getD (𝟙_ C))) hlenF (frameBraid col) =
      (stripIso Bf).hom ≫ wordMap (frameCrossings (Fin.elim0 : Fin 0 → LeafSite g 0))
        Bf.reduceOption ≫ (stripIso Bf).inv := by
    rw [show frameBraid col = ⟨_, hmk ▸ (frameBraid col).2⟩ from Subtype.ext hmk.symm, braidMap,
      bandsHom_mk, hv, wordMap_strip (hW Bf (by simpa using hlenF))]
    congr 2
    exact wordMap_eq ((hfr _).trans (crossTo_eq_wordMap (by
      obtain ⟨u, hu, humk⟩ := exists_word_frameBraid (Fin.elim0 : Fin 0 → LeafSite g 0)
      rw [← hu]
      exact permuteBy_positions_of_mem (humk ▸ (frameBraid _).2) (by simp [rBf, hP, hQ]; omega))))
  have hp0 : permuteBy (frameCrossings (Fin.elim0 : Fin 0 → LeafSite g 0)) Be = Be := by
    obtain ⟨u, hu, humk⟩ := exists_word_frameBraid (Fin.elim0 : Fin 0 → LeafSite g 0)
    have hu' : ∀ c ∈ positions u, c.1 + 1 < (P ++ Q).length := fun c hc => by
      have := lt_of_mem_positions hc; simp; omega
    rw [← hu, hBe, ← List.append_assoc, ← List.map_append,
      (permuteBy_append_of_lt (G := fun _ _ => 0) _ (by simpa using hu')).1,
      permuteBy_positions_of_mem (humk ▸ (frameBraid _).2) (by simp; omega)]
  rw [wordMap_strip hp0, sze, ← List.append_assoc, ← List.replicate_add,
    liftWord_ones _ _ _ (fun c hc => by have := h0 c hc; omega)]
  have hc' := hc
  rw [show ((bandsHom _ hlenF (frameBraid col) : (End _)ˣ) : End _) =
    braidMap (Bf.map (·.getD (𝟙_ C))) hlenF (frameBraid col) from rfl, hF,
    ← Category.assoc, hκ'] at hc'
  have he : ∀ {L M : List C} (h : L = M) (w : List (ℕ × Bool)),
      eqToHom (congrArg prodList h) ≫ wordMap w M =
        wordMap w L ≫ eqToHom (congrArg prodList h) := by
    rintro L M rfl w; simp
  simp only [Category.assoc, reassoc_of% (he (rBe.trans rBf.symm) _)] at hc'
  have : IsIso κ := by
    have : IsIso (crossWord bw (Be.map (·.getD (𝟙_ C)))) := inferInstance
    exact (congrArg (fun y : Σ M : List C, prodList (Be.map (·.getD (𝟙_ C))) ⟶ prodList M =>
      IsIso y.2) hκ).mp this
  rw [← cancel_mono κ, ← hc']
  have hinv : eqToHom (congrArg prodList (rBe.trans rBf.symm)) ≫ (stripIso Bf).inv =
      (stripIso Be).inv ≫ κ := by
    rw [← cancel_epi (stripIso Be).hom, ← Category.assoc, ← hκ', Category.assoc,
      Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]
  simp only [Category.assoc, hinv]

end FiniteTypeFoundations.CylinderLie

end
