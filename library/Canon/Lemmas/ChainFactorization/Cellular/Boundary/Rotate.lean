/-
The boundary of a turned disc.
-/
import Canon.Lemmas.ChainFactorization.Cellular.Boundary.ChainRules
import Canon.Lemmas.ChainFactorization.Cellular.Boundary.Terms
import Canon.Lemmas.ChainFactorization.Cellular.BoundarySquare

/-!
# The boundary of a turned disc

The cuts of a disc whose first slot is moved to the end are those of the disc, a block containing
the old first slot being read as its complement; the chains agree up to the sign of the rotation.

## Main results

* `ChainFactorization.signedSum_splitTerms_rotate`
-/

universe w u

namespace ChainFactorization

open CellList CellItem

variable {K : Type w} [CommRing K] {L : Type u} {d : ℤ} {α β : OpenClosedBoundary L}

/-- Scalars pass through sums of chains over the splittings of a word. -/
theorem chains_smul_wordSum {E : Type*} (k : K)
    (F : List E → List E → SurfaceChains K d α β) (w : List E) :
    k • wordSum F w = wordSum (fun a b => k • F a b) w :=
  map_wordSum (LinearMap.lsmul K (SurfaceChains K d α β) k).toAddMonoidHom F w

/-- Scalars act on chains additively. -/
theorem chains_smul_add (k : K) (x y : SurfaceChains K d α β) : k • (x + y) = k • x + k • y :=
  (LinearMap.lsmul K (SurfaceChains K d α β) k).map_add x y

/-- A renaming that fixes the slots from `2` on fixes a list moved up by two. -/
theorem map_mapSlots_shift {f : ℕ → ℕ} (hf : ∀ n, f (n + 2) = n + 2) (A : CellList α β) :
    (A.map (mapSlots (· + 2))).map (mapSlots f) = A.map (mapSlots (· + 2)) := by
  rw [List.map_map]
  refine List.map_congr_left fun x _ => ?_
  cases x <;> simp [mapSlots, hf, Function.comp_def, Prod.map_map]

/-- The two new slots exchanged. -/
theorem swap_new_slots : Equiv.swap 0 1 0 = 1 ∧ Equiv.swap 0 1 1 = 0 ∧
    ∀ n : ℕ, 2 ≤ n → Equiv.swap 0 1 n = n :=
  ⟨Equiv.swap_apply_left _ _, Equiv.swap_apply_right _ _,
    fun n hn => Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)⟩

/-- The complement of a block that is a single slot and a new one: the two discs change places. -/
theorem chainClass_complement {A C : CellList α β}
    (hA : A.map (mapSlots (Equiv.swap 0 1)) = A) (hC : C.map (mapSlots (Equiv.swap 0 1)) = C)
    {q : ℕ × Option L} {b c : List (ℕ × Option L)} (hq : 2 ≤ q.1) (hb : ∀ z ∈ b, 2 ≤ z.1)
    (hc : ∀ z ∈ c, 2 ≤ z.1) (hb2 : 2 ≤ b.length) (hc1 : 1 ≤ c.length) :
    sign K (cutExponent d [q] b c) •
        chainClass K d (A ++ cutItems disc 0 1 [q] b c ++ C) =
      (rotationSign (q :: (b ++ c)) : K) • sign K (cutExponent d b (c ++ [q]) []) •
        chainClass K d (A ++ cutItems disc 0 1 b (c ++ [q]) [] ++ C) := by
  obtain ⟨s0, s1, s2⟩ := swap_new_slots
  have hfix : ∀ {u : List (ℕ × Option L)}, (∀ z ∈ u, 2 ≤ z.1) →
      u.map (Prod.map (Equiv.swap 0 1) id) = u := fun hu =>
    (List.map_congr_left fun z hz => show Prod.map _ id z = id z from
      Prod.ext (s2 z.1 (hu z hz)) rfl).trans (List.map_id _)
  have hq' : Prod.map (Equiv.swap 0 1) id q = q := Prod.ext (s2 q.1 hq) rfl
  rw [← chainClass_map_mapSlots (Equiv.swap 0 1) (A ++ cutItems disc 0 1 [q] b c ++ C)]
  simp only [cutItems, List.map_append, List.map_cons, List.map_nil, mapSlots_disc, mapSlots_edge,
    hA, hC, hfix hb, hfix hc, hq', Prod.map_apply, id_eq, s0, s1, List.nil_append,
    List.cons_append, lastBrane_append_singleton, List.append_assoc]
  have e₁ := chainClass_reverse (K := K) (d := d) (A ++ [disc (q :: (1, lastBrane b) :: c),
    disc (b ++ [(0, lastBrane [q])])]) C 1 0
  have e₂ := chainClass_exchange (K := K) (d := d) A (edge 0 1 :: C)
    (disc (q :: (1, lastBrane b) :: c)) (disc (b ++ [(0, lastBrane [q])]))
  have e₃ := chainClass_rotate (K := K) (d := d) (A ++ [disc (b ++ [(0, lastBrane [q])])])
    (edge 0 1 :: C) q ((1, lastBrane b) :: c)
  have e₄ := chainClass_rotate (K := K) (d := d) (A ++ [disc (b ++ [(0, lastBrane [q])])])
    (edge 0 1 :: C) (1, lastBrane b) (c ++ [q])
  simp only [List.append_assoc, List.cons_append, List.nil_append] at e₁ e₂ e₃ e₄
  rw [e₁, e₂, e₃, e₄]
  have hl : lastBrane [q] = q.2 := by simpa using lastBrane_append_singleton [] q
  simp only [hl, chains_smul_smul]
  congr 1
  simp only [rotationSign, ← sign_add]
  refine sign_congr ?_
  simp only [cutExponent, CellItem.degree, cellDim, detCount, List.length_append, List.length_cons,
    List.length_nil, Nat.cast_sub (show 3 ≤ b.length + c.length + 1 by omega),
    Nat.cast_sub (show 3 ≤ c.length + 1 + 1 by omega),
    Nat.cast_sub (show 3 ≤ b.length + (0 + 1) by omega)]
  push_cast
  generalize (b.length : ZMod 2) = k, (c.length : ZMod 2) = m, (d : ZMod 2) = δ
  revert k m δ
  decide

open Classical in
/-- **The boundary of a turned disc** is that of the disc, up to the sign of the rotation. -/
theorem signedSum_splitTerms_rotate {A C : CellList α β}
    (hA : A.map (mapSlots (Equiv.swap 0 1)) = A) (hC : C.map (mapSlots (Equiv.swap 0 1)) = C)
    (q : ℕ × Option L) (t : List (ℕ × Option L)) (hw : ∀ z ∈ q :: t, 2 ≤ z.1) :
    signedSum K (fun u => chainClass K d (A ++ u ++ C)) ((disc (q :: t)).splitTerms d) =
      (rotationSign (q :: t) : K) •
        signedSum K (fun u => chainClass K d (A ++ u ++ C))
          ((disc (t ++ [q])).splitTerms d) := by
  rw [signedSum_splitTerms_disc, signedSum_splitTerms_disc]
  set G := fun u : CellList α β => chainClass K d (A ++ u ++ C) with hG
  set F := fun P B R : List (ℕ × Option L) => if CutCond (2 ≤ ·) P B R then
    sign K (cutExponent d P B R) • G (cutItems disc 0 1 P B R) else 0 with hF
  have hL : cutSum F (q :: t) =
      cutSum (fun a b c => if a = [] then 0 else F (q :: a) b c) t + wordSum (F [q]) t := by
    have h₀ : wordSum (F [q]) t =
        cutSum (fun a b c => if a = [] then F (q :: a) b c else 0) t := by
      rw [cutSum, ← wordSum_ite_nil (fun x => wordSum (F [q]) x) t]
      refine wordSum_congr fun a x _ => ?_
      split_ifs with ha
      · subst ha; rfl
      · exact (wordSum_zero x).symm
    rw [h₀, ← cutSum_add, ← List.nil_append (q :: t), cutSum_cons_middle]
    simp only [List.nil_append]
    rw [show cutSum (fun a b c => F a b (c ++ q :: t)) [] = 0 from by
        simp [cutSum, wordSum, hF, CutCond],
      show wordSum (fun a b => wordSum (fun e f => F a (b ++ q :: e) f) t) [] = 0 from by
        simp [wordSum, hF, CutCond, wordSum_zero], zero_add, zero_add]
    exact cutSum_congr fun a b c _ => by split_ifs <;> simp
  have hR : cutSum F (t ++ [q]) =
      cutSum (fun a b c => F a b (c ++ [q])) t + wordSum (fun a b => F a (b ++ [q]) []) t := by
    rw [cutSum_cons_middle,
      show cutSum (fun a b c => F (t ++ q :: a) b c) [] = 0 from by
        simp [cutSum, wordSum, hF, CutCond], add_zero]
    simp only [wordSum]
  rw [hL, hR, chains_smul_add, cutSum, cutSum, chains_smul_wordSum, chains_smul_wordSum]
  refine congrArg₂ (· + ·) (wordSum_congr fun a x hax => ?_) (wordSum_congr fun b c hbc => ?_)
  · rw [chains_smul_wordSum]
    refine wordSum_congr fun b c hbc => ?_
    simp only [hF]
    by_cases ha : a = []
    · simp [ha, CutCond, chains_smul_zero]
    rw [if_neg ha]
    by_cases h : 2 ≤ b.length ∧ 2 ≤ a.length + (c.length + 1)
    · rw [if_pos (show CutCond (2 ≤ ·) (q :: a) b c from ⟨by simp, h.1, by simp; omega⟩),
        if_pos (show CutCond (2 ≤ ·) a b (c ++ [q]) from ⟨ha, h.1, by simp; omega⟩)]
      have hlast : lastBrane (q :: a) = lastBrane a := lastBrane_append (u := [q]) ha
      have e := chainClass_rotate (K := K) (d := d) A
        (disc (b ++ [(1, lastBrane a)]) :: edge 0 1 :: C) q (a ++ (0, lastBrane b) :: c)
      simp only [hG, cutItems, List.cons_append, List.nil_append, List.append_assoc, hlast] at e ⊢
      rw [e, chains_smul_smul, chains_smul_smul]
      congr 1
      simp only [rotationSign, ← sign_add]
      refine sign_congr ?_
      have hlen : t.length = a.length + (b.length + c.length) := by
        rw [← hax, List.length_append, ← hbc, List.length_append]
      simp only [cutExponent, List.length_append, List.length_cons, List.length_nil, hlen,
        Nat.cast_sub (show 3 ≤ a.length + (b.length + c.length) + 1 by omega),
        Nat.cast_sub (show 3 ≤ a.length + (c.length + 1) + 1 by omega)]
      push_cast
      generalize (a.length : ZMod 2) = p, (b.length : ZMod 2) = k, (c.length : ZMod 2) = m,
        (d : ZMod 2) = δ
      revert p k m δ
      decide
    · rw [if_neg, if_neg, chains_smul_zero]
      · exact fun h' => h ⟨h'.2.1, by simpa [Nat.add_comm] using h'.2.2⟩
      · exact fun h' => h ⟨h'.2.1, by have := h'.2.2; simp at this; omega⟩
  · simp only [hF]
    by_cases h : 2 ≤ b.length ∧ 1 ≤ c.length
    · rw [if_pos (show CutCond (2 ≤ ·) [q] b c from ⟨by simp, h.1, by simp; omega⟩),
        if_pos (show CutCond (2 ≤ ·) b (c ++ [q]) [] from
          ⟨List.ne_nil_of_length_pos (by omega), by simp; omega, by simp; omega⟩)]
      subst hbc
      simp only [List.mem_cons, List.mem_append, forall_eq_or_imp] at hw
      exact chainClass_complement hA hC hw.1 (fun z hz => hw.2 z (.inl hz))
        (fun z hz => hw.2 z (.inr hz)) h.1 h.2
    · rw [if_neg, if_neg, chains_smul_zero]
      · exact fun h' => h ⟨by have := h'.2.2; simp at this; omega,
          by have := h'.2.1; simp at this; omega⟩
      · exact fun h' => h ⟨h'.2.1, by have := h'.2.2; simp at this; omega⟩

end ChainFactorization
