/-
Slot caps side by side.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.SlotCap
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.WordTensor
import Canon.Lemmas.Braid.BlockCrossing

/-!
# Slot caps side by side

Gathering the left legs of `m + n` cups is gathering those of the first `m` and of the last `n`,
followed by the crossing of the cable of the last `n` left legs over the `m` right legs before
them.  So the slot caps of two braids side by side make the slot cap of the braids side by side.

## Main definitions

* `FiniteTypeFoundations.wordProd`, `FiniteTypeFoundations.gatherProd`.

## Main results

* `FiniteTypeFoundations.gatherProd_add`, `FiniteTypeFoundations.IsSlotCap.tensor`.
-/

open TangleB Braid ArtinFamily
open Autonomous.WordCat (Slab IsPath)
open Braid.BraidGroup (σNat σNat_of_lt σNat_of_le σNat_rel)

noncomputable section

namespace FiniteTypeFoundations

section Algebra

variable {G : Type*} [Group G] {s : ℕ → G}

/-- The product of a word of crossings in a family, the last crossing first. -/
def wordProd (s : ℕ → G) (l : List (ℕ × Bool)) : G :=
  (l.reverse.map fun c => cond c.2 (s c.1) (s c.1)⁻¹).prod

/-- The product of one word after another. -/
theorem wordProd_append (a b : List (ℕ × Bool)) :
    wordProd s (a ++ b) = wordProd s b * wordProd s a := by
  simp [wordProd]

/-- The product of crossings undone. -/
theorem wordProd_undoCrossings (l : List (ℕ × Bool)) :
    wordProd s (undoCrossings l) = (wordProd s l)⁻¹ := by
  induction l with
  | nil => simp [wordProd, undoCrossings]
  | cons c l ih =>
    rw [show undoCrossings (c :: l) = undoCrossings l ++ [(c.1, !c.2)] by simp [undoCrossings],
      ← List.singleton_append (l := l), wordProd_append, wordProd_append, ih, mul_inv_rev]
    obtain ⟨i, p⟩ := c
    cases p <;> simp [wordProd]

/-- The product of a shifted word. -/
theorem wordProd_shiftBy (o : ℕ) (l : List (ℕ × Bool)) :
    wordProd s (shiftBy o l) = wordProd (shift o s) l := by
  simp [wordProd, shiftBy, ← List.map_reverse, Function.comp_def, add_comm]

/-- What commutes with the crossings commutes with the word. -/
theorem commute_wordProd {x : G} {l : List (ℕ × Bool)} (h : ∀ c ∈ l, Commute x (s c.1)) :
    Commute x (wordProd s l) := by
  refine Commute.list_prod_right _ _ fun y hy => ?_
  simp only [List.mem_map, List.mem_reverse] at hy
  obtain ⟨c, hc, rfl⟩ := hy
  cases c.2
  · exact (h c hc).inv_right
  · exact h c hc

/-- An element commuting with the first `k` members commutes with their ascending product. -/
theorem commute_ascProd {x : G} {k : ℕ} (h : ∀ i, i < k → Commute x (s i)) :
    Commute x (Garside.ascProd s k) := by
  induction k with
  | zero => exact Commute.one_right x
  | succ k ih =>
    rw [Garside.ascProd_succ]
    exact (ih fun i hi => h i (by omega)).mul_right (h k (by omega))

/-- Splitting an ascending product. -/
theorem ascProd_split (a b : ℕ) :
    Garside.ascProd s (a + b) = Garside.ascProd s a * Garside.ascProd (shift a s) b := by
  induction b with
  | zero => simp [Garside.ascProd_zero]
  | succ b ih =>
    rw [← add_assoc, Garside.ascProd_succ, ih, Garside.ascProd_succ, shift_apply, mul_assoc]

/-- An element commuting with the members `o, …, o + m + n - 2` commutes with the crossing of two
cables at `o`. -/
theorem commute_blockProd_shift {x : G} {o m n : ℕ}
    (h : ∀ i, o ≤ i → i + 1 < o + m + n → Commute x (s i)) :
    Commute x (blockProd (shift o s) m n) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [blockProd_succ_left]
    refine (ih fun i hi hi' => h i hi (by omega)).mul_right (descProd_commute fun i hi => ?_)
    rw [shift_apply, shift_apply]
    exact h _ (by omega) (by omega)

/-- The gathering of the left legs of `n` cups in a family. -/
def gatherProd (s : ℕ → G) : ℕ → G
  | 0 => 1
  | a + 1 => Garside.ascProd (shift a s) a * gatherProd s a

/-- An element commuting with the members below `2 n - 1` commutes with the gathering. -/
theorem commute_gatherProd {x : G} : ∀ {n : ℕ}, (∀ i, i + 1 < 2 * n → Commute x (s i)) →
    Commute x (gatherProd s n)
  | 0, _ => Commute.one_right x
  | a + 1, h => (commute_ascProd fun i hi => h (a + i) (by omega)).mul_right
      (commute_gatherProd fun i hi => h i (by omega))

/-- A descending list of crossings is an ascending product. -/
theorem wordProd_desc (a k : ℕ) :
    wordProd s ((List.range k).map fun i => (a + k - 1 - i, true)) =
      Garside.ascProd (shift a s) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, Garside.ascProd_succ,
      ← List.singleton_append, wordProd_append, ← ih]
    refine congrArg₂ (fun l (x : G) => wordProd s l * x) (List.map_congr_left fun i _ => ?_) ?_
    · simp only [Function.comp_apply, Prod.mk.injEq, and_true]
      omega
    · simp [wordProd]

/-- The gathering word is the gathering product. -/
theorem wordProd_gatherLegs : ∀ n : ℕ, wordProd s (gatherLegs n) = gatherProd s n
  | 0 => rfl
  | a + 1 => by
    rw [show gatherLegs (a + 1) =
        gatherLegs a ++ (List.range a).map fun i => (a + a - 1 - i, true) by
      simp [gatherLegs, List.range_succ, two_mul], wordProd_append, wordProd_gatherLegs a,
      wordProd_desc]
    rfl

variable {M : ℕ}

/-- **The gathering of `m + n` cups**: those of the two parts, then the crossing of the cable of
left legs. -/
theorem gatherProd_add (h : Rel s M) (m : ℕ) : ∀ n : ℕ, 2 * (m + n) ≤ M + 1 →
    gatherProd s (m + n) =
      blockProd (shift m s) m n * gatherProd s m * gatherProd (shift (2 * m) s) n
  | 0, _ => by simp [gatherProd]
  | n + 1, hM => by
    have hT := (h.shifted m).blockProd_succ_right (m := m) (n := n) (by omega)
    rw [shift_shift] at hT
    have hc : Commute (Garside.ascProd (shift (2 * m + n) s) n)
        (blockProd (shift m s) m n * gatherProd s m) := by
      refine Commute.mul_right ?_ ?_
      · exact commute_blockProd_shift fun i hi hi' => (commute_ascProd fun j hj =>
          h.commute (by omega) (by omega) (Or.inl (by omega))).symm
      · exact commute_gatherProd fun i hi => (commute_ascProd fun j hj =>
          h.commute (by omega) (by omega) (Or.inl (by omega))).symm
    show Garside.ascProd (shift (m + n) s) (m + n) * gatherProd s (m + n) =
      blockProd (shift m s) m (n + 1) * gatherProd s m *
        (Garside.ascProd (shift n (shift (2 * m) s)) n * gatherProd (shift (2 * m) s) n)
    rw [gatherProd_add h m n (by omega), hT, ascProd_split, shift_shift, shift_shift,
      show m + n + m = 2 * m + n by omega]
    simp only [mul_assoc]
    refine congrArg (Garside.ascProd (shift (m + n) s) m * ·) ?_
    simpa only [mul_assoc] using
      congrArg (· * gatherProd (shift (2 * m) s) n) hc.eq

/-- **Braids on the gathered legs of two rows.** -/
theorem gatherProd_conj (h : Rel s M) {m n : ℕ} (hM : 2 * (m + n) ≤ M + 1)
    {a b : List (ℕ × Bool)} (ha : ∀ c ∈ a, c.1 + 1 < m) (hb : ∀ c ∈ b, c.1 + 1 < n) :
    (gatherProd s (m + n))⁻¹ * (wordProd s a * wordProd (shift m s) b) * gatherProd s (m + n) =
      ((gatherProd s m)⁻¹ * wordProd s a * gatherProd s m) *
        ((gatherProd (shift (2 * m) s) n)⁻¹ * wordProd (shift (2 * m) s) b *
          gatherProd (shift (2 * m) s) n) := by
  set T := blockProd (shift m s) m n
  set A := wordProd s a
  set B := wordProd (shift m s) b
  set B' := wordProd (shift (2 * m) s) b
  set P := gatherProd s m
  set Q := gatherProd (shift (2 * m) s) n
  have hA : Commute A T := (commute_wordProd fun c hc =>
    (commute_blockProd_shift fun i hi hi' =>
      h.commute (by have := ha c hc; omega) (by omega)
        (Or.inl (by have := ha c hc; omega))).symm).symm
  have hB : T * B' = B * T := by
    have key : ∀ l : List (ℕ × Bool), (∀ c ∈ l, c.1 + 1 < n) →
        SemiconjBy T (wordProd (shift (2 * m) s) l) (wordProd (shift m s) l) := by
      intro l hl
      induction l with
      | nil => exact SemiconjBy.one_right T
      | cons c l ih =>
        have hs : SemiconjBy T (s (2 * m + c.1)) (s (m + c.1)) := by
          have h' := (h.shifted m).mul_blockProd' (m := m) (n := n) (i := c.1)
            (hl c List.mem_cons_self) (by omega)
          rw [shift_apply, shift_apply, ← add_assoc, ← two_mul] at h'
          exact h'.symm
        rw [← List.singleton_append, wordProd_append, wordProd_append]
        refine (ih fun c hc => hl c (List.mem_cons_of_mem _ hc)).mul_right ?_
        obtain ⟨i, p⟩ := c
        cases p
        · simpa [wordProd] using hs.inv_right
        · simpa [wordProd] using hs
    exact key b hb
  have hB'P : Commute B' P := commute_gatherProd fun i hi => (commute_wordProd fun c hc => by
    have := hb c hc
    exact h.commute (i := i) (j := 2 * m + c.1) (by omega) (by omega) (Or.inl (by omega))).symm
  have hQ : Commute Q (P⁻¹ * A * P) := by
    have hP : Commute Q P := (commute_gatherProd fun i hi => (commute_gatherProd fun j hj =>
      h.commute (by omega) (by omega) (Or.inr (by omega))).symm).symm
    have hA' : Commute Q A := (commute_gatherProd fun i hi => (commute_wordProd fun c hc =>
      h.commute (by omega) (by have := ha c hc; omega)
        (Or.inr (by have := ha c hc; omega))).symm).symm
    exact (hP.inv_right.mul_right hA').mul_right hP
  rw [gatherProd_add h m n hM]
  calc (T * P * Q)⁻¹ * (A * B) * (T * P * Q)
      = Q⁻¹ * P⁻¹ * T⁻¹ * (A * (B * T)) * P * Q := by group
    _ = Q⁻¹ * P⁻¹ * T⁻¹ * (A * (T * B')) * P * Q := by rw [hB]
    _ = Q⁻¹ * P⁻¹ * A * (B' * P) * Q := by
        rw [← mul_assoc A, hA.eq]; group
    _ = Q⁻¹ * (P⁻¹ * A * P) * (B' * Q) := by rw [hB'P.eq]; group
    _ = (P⁻¹ * A * P) * (Q⁻¹ * B' * Q) := by
        rw [hQ.inv_left.eq]; group

end Algebra

variable {m n N : ℕ}

/-- The braid of a word of crossings is its product in the generators. -/
theorem mk_braidWordOf (l : List (ℕ × Bool)) :
    BraidGroup.mk N (FreeGroup.mk (braidWordOf N l)) = wordProd (σNat N) l := by
  induction l with
  | nil =>
    show BraidGroup.mk N (FreeGroup.mk []) = 1
    rw [← FreeGroup.one_eq_mk, map_one]
  | cons c l ih =>
    rw [← List.singleton_append, wordProd_append, ← ih]
    by_cases h : c.1 < N - 1
    · rw [show braidWordOf N ([c] ++ l) = braidWordOf N l ++ [(⟨c.1, h⟩, c.2)] by
        simp [braidWordOf, List.filterMap_append, h], ← FreeGroup.mul_mk, map_mul]
      refine congrArg (BraidGroup.mk N (FreeGroup.mk (braidWordOf N l)) * ·) ?_
      obtain ⟨i, p⟩ := c
      cases p
      · simp only [wordProd, List.reverse_cons, List.reverse_nil, List.nil_append, List.map_cons,
          List.map_nil, List.prod_singleton, cond_false, σNat_of_lt h]
        rw [show FreeGroup.mk [((⟨i, h⟩ : Fin (N - 1)), false)] = (FreeGroup.of ⟨i, h⟩)⁻¹ from rfl,
          map_inv]
        rfl
      · simp only [wordProd, List.reverse_cons, List.reverse_nil, List.nil_append, List.map_cons,
          List.map_nil, List.prod_singleton, cond_true, σNat_of_lt h]
        rfl
    · rw [show braidWordOf N ([c] ++ l) = braidWordOf N l by
        simp [braidWordOf, List.filterMap_append, h]]
      simp [wordProd, σNat_of_le (show N - 1 ≤ c.1 by omega)]

/-- A word of crossings within range is that of its braid word. -/
theorem positions_braidWordOf {l : List (ℕ × Bool)} (h : ∀ c ∈ l, c.1 + 1 < N) :
    positions (braidWordOf N l) = l := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    have hc : c.1 < N - 1 := by have := h c List.mem_cons_self; omega
    rw [show braidWordOf N (c :: l) = braidWordOf N l ++ [(⟨c.1, hc⟩, c.2)] by
      simp [braidWordOf, List.filterMap_append, hc]]
    simpa [positions] using ih fun c hc => h c (List.mem_cons_of_mem _ hc)

/-- **Crossings with one product give one morphism.** -/
theorem ofWord_crossingSlabs_of_wordProd {l l' : List (ℕ × Bool)} {M M' : List Bool}
    (hN : M.length = N) (hl : ∀ c ∈ l, c.1 + 1 < N) (hl' : ∀ c ∈ l', c.1 + 1 < N)
    (e : wordProd (σNat N) l = wordProd (σNat N) l') (h : IsPath M (crossingSlabs l M) M')
    (h' : IsPath M (crossingSlabs l' M) M') : RibbonCat.ofWord _ h = RibbonCat.ofWord _ h' := by
  have e' : Canon.BraidGroup.ofWord (braidWordOf N l) =
      Canon.BraidGroup.ofWord (braidWordOf N l') := by
    rw [← groupEquiv_mk, ← groupEquiv_mk, mk_braidWordOf, mk_braidWordOf, e]
  have key := ofWord_crossingSlabs_congr e' hN (N := M')
  simp only [positions_braidWordOf hl, positions_braidWordOf hl'] at key
  exact key h h'

/-- Crossings below passive strands on the right. -/
theorem crossingSlabs_append_right (R : List Bool) : ∀ (w : List (ℕ × Bool)) (L : List Bool),
    (∀ c ∈ w, c.1 + 1 < L.length) →
    crossingSlabs w (L ++ R) = (crossingSlabs w L).map (Slab.addRight R) ∧
      permuteBy w (L ++ R) = permuteBy w L ++ R
  | [], L, _ => ⟨rfl, rfl⟩
  | c :: w, L, h => by
    obtain ⟨l, s, t, r, rfl, hl⟩ := exists_eq_append_two (h c List.mem_cons_self)
    have hswap : swapAt c.1 (l ++ s :: t :: r ++ R) = swapAt c.1 (l ++ s :: t :: r) ++ R := by
      rw [← hl, swapAt_append, List.append_assoc, List.cons_append, List.cons_append,
        swapAt_append]
      simp
    obtain ⟨h₁, h₂⟩ := crossingSlabs_append_right R w (swapAt c.1 (l ++ s :: t :: r))
      fun c' hc' => by rw [length_swapAt]; exact h c' (List.mem_cons_of_mem _ hc')
    refine ⟨?_, ?_⟩
    · rw [crossingSlabs, hswap, h₁, crossingSlabs, List.map_cons, List.append_assoc,
        List.cons_append, List.cons_append, crossingSlab_eq _ hl, crossingSlab_eq _ hl]
      rfl
    · show permuteBy w (swapAt c.1 _) = permuteBy w (swapAt c.1 _) ++ R
      rw [hswap, h₂]

/-- Crossings after passive strands on the left. -/
theorem crossingSlabs_append_left (L : List Bool) : ∀ (w : List (ℕ × Bool)) (M : List Bool),
    (∀ c ∈ w, c.1 + 1 < M.length) →
    crossingSlabs (shiftBy L.length w) (L ++ M) = (crossingSlabs w M).map (Slab.addLeft L)
  | [], _, _ => rfl
  | c :: w, M, h => by
    obtain ⟨l, s, t, r, rfl, hl⟩ := exists_eq_append_two (h c List.mem_cons_self)
    have hlen : (L ++ l).length = c.1 + L.length := by simp [hl, add_comm]
    have ih := crossingSlabs_append_left L w (swapAt c.1 (l ++ s :: t :: r))
      fun c' hc' => by rw [length_swapAt]; exact h c' (List.mem_cons_of_mem _ hc')
    rw [show shiftBy L.length (c :: w) = (c.1 + L.length, c.2) :: shiftBy L.length w from rfl,
      crossingSlabs, crossingSlabs, List.map_cons, ← ih, ← List.append_assoc,
      crossingSlab_eq _ hlen, crossingSlab_eq _ hl]
    simp only [← hlen, swapAt_append]
    rw [← hl, swapAt_append]
    simp [Slab.addLeft]

/-- The cups of two rows. -/
theorem cupSlabs_add (m n : ℕ) :
    cupSlabs (m + n) = cupSlabs m ++ (cupSlabs n).map (Slab.addLeft (pairSigns m)) := by
  simp [cupSlabs, List.range_add, List.map_map, Function.comp_def, pairSigns_add, Slab.addLeft]

/-- Two rows with crossings, the right one lower: the cups come first. -/
theorem ofWord_rows {P Q R : List Bool} {cX A cY B : List (Slab RibbonCat.sig)}
    (hcX : IsPath [] cX P) (hA : IsPath P A P) (hcY : IsPath [] cY Q) (hB : IsPath Q B Q)
    (hR : R = P ++ Q)
    (h : IsPath [] ((cY ++ B).map (Slab.addLeft []) ++ (cX ++ A).map (Slab.addRight Q)) R)
    (h' : IsPath [] (cX ++ cY.map (Slab.addLeft P) ++
      (A.map (Slab.addRight Q) ++ B.map (Slab.addLeft P))) R) :
    RibbonCat.ofWord _ h = RibbonCat.ofWord _ h' := by
  subst hR
  have hX := hcX.append hA
  have hY := hcY.append hB
  have pc : IsPath P (cY.map (Slab.addLeft P)) (P ++ Q) := by simpa using hcY.addLeft P
  have pA' := hA.addRight Q
  have pB' := hB.addLeft P
  have q : IsPath P (A ++ cY.map (Slab.addLeft P)) (P ++ Q) := hA.append pc
  have q' : IsPath P (cY.map (Slab.addLeft P) ++ A.map (Slab.addRight Q)) (P ++ Q) := pc.append pA'
  have hnil : ∀ l : List (Slab RibbonCat.sig), l.map (Slab.addRight []) = l := fun l =>
    (List.map_congr_left fun s _ => by cases s; simp [Slab.addRight]).trans (List.map_id l)
  have eq : RibbonCat.ofWord _ q = RibbonCat.ofWord _ q' := by
    have e := ofWord_interchange hA hcY ((hA.addRight []).append (hcY.addLeft P))
      ((hcY.addLeft P).append (hA.addRight Q))
    have key : ∀ (P' : List Bool), P' = P ++ [] →
        ∀ (r : IsPath P' (A ++ cY.map (Slab.addLeft P)) (P ++ Q))
          (r' : IsPath P' (cY.map (Slab.addLeft P) ++ A.map (Slab.addRight Q)) (P ++ Q)),
          RibbonCat.ofWord _ r = RibbonCat.ofWord _ r' := by
      rintro _ rfl r r'
      exact ((RibbonCat.ofWord_congr (by rw [hnil]) r _).trans e)
    exact key P (List.append_nil P).symm q q'
  have e0 : RibbonCat.ofWord _ h =
      RibbonCat.ofWord _ ((hcX.append q).append pB' : IsPath [] _ (P ++ Q)) := by
    refine (ofWord_interchange hX hY ?_ h).symm.trans (RibbonCat.ofWord_congr (by simp [hnil]) _ _)
    exact (hX.addRight []).append (by simpa using hY.addLeft P)
  rw [e0]
  refine Eq.trans ?_ (RibbonCat.ofWord_congr (by simp) ((hcX.append q').append pB') h')
  rw [RibbonCat.ofWord_append (hcX.append q) pB', RibbonCat.ofWord_append hcX q,
    RibbonCat.ofWord_append (hcX.append q') pB', RibbonCat.ofWord_append hcX q', eq]

/-- **Slot caps juxtapose** to the slot cap of the braids side by side. -/
theorem IsSlotCap.tensor {c : ↥(PureBraidGroup m)} {d : ↥(PureBraidGroup n)}
    {X : LagrangianClass m 0} {Y : LagrangianClass n 0}
    (hX : IsSlotCap ↑c X) (hY : IsSlotCap ↑d Y) :
    IsSlotCap ↑(besideBraid c d) (LagrangianClass.tensor X Y : LagrangianClass (m + n) 0) := by
  obtain ⟨v, hv, hX⟩ := hX
  obtain ⟨w, hw, hY⟩ := hY
  have hvp : BraidGroup.mk m (FreeGroup.mk v) ∈ PureBraidGroup m := hv ▸ c.2
  have hwp : BraidGroup.mk n (FreeGroup.mk w) ∈ PureBraidGroup n := hw ▸ d.2
  let u := v.map (shiftLetter 0 (by omega : 0 + m ≤ m + n)) ++
    w.map (shiftLetter m (le_refl (m + n)))
  have hu : BraidGroup.mk (m + n) (FreeGroup.mk u) = (besideBraid c d).1 := by
    show _ = _ * _
    rw [← FreeGroup.mul_mk, map_mul, mk_map_shiftLetter, mk_map_shiftLetter, hv, hw]
  have hpos : positions u = shiftBy m (positions w) ++ positions v := by
    simp [u, positions, shiftBy, ← List.map_reverse, shiftLetter, Function.comp_def, add_comm]
  have hup : BraidGroup.mk (m + n) (FreeGroup.mk u) ∈ PureBraidGroup (m + n) :=
    hu ▸ (besideBraid c d).2
  refine ⟨u, hu, ?_⟩
  rw [IsPlatClass, ← capWord, platSlabs_zero] at hX hY ⊢
  have hboth : ∀ c' ∈ capWord v ++ shiftBy (2 * m) (capWord w), c'.1 + 1 < 2 * (m + n) := by
    intro c' hc'
    rcases List.mem_append.1 hc' with h | h
    · have := lt_of_mem_capWord h; omega
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 h
      have := lt_of_mem_capWord hb
      show b.1 + 2 * m + 1 < _
      omega
  have hcap : ∀ c' ∈ capWord u, c'.1 + 1 < 2 * (m + n) := fun c' hc' => lt_of_mem_capWord hc'
  have hXr := crossingSlabs_append_right (pairSigns n) (capWord v) (pairSigns m)
    fun c' hc' => by rw [length_pairSigns]; exact lt_of_mem_capWord hc'
  have hYl : crossingSlabs (shiftBy (2 * m) (capWord w)) (pairSigns m ++ pairSigns n) =
      (crossingSlabs (capWord w) (pairSigns n)).map (Slab.addLeft (pairSigns m)) := by
    rw [← length_pairSigns m]
    exact crossingSlabs_append_left _ _ _
      fun c' hc' => by rw [length_pairSigns]; exact lt_of_mem_capWord hc'
  have pU := isPath_capWord hup
  have pcX : IsPath (pairSigns m) (crossingSlabs (capWord v) (pairSigns m)) (pairSigns m) := by
    have h := isPath_crossingSlabs (capWord v) (M := pairSigns m) fun c' hc' => by
      rw [length_pairSigns]; exact lt_of_mem_capWord hc'
    rwa [permuteBy_capWord hvp (length_pairSigns m)] at h
  have pcY : IsPath (pairSigns n) (crossingSlabs (capWord w) (pairSigns n)) (pairSigns n) := by
    have h := isPath_crossingSlabs (capWord w) (M := pairSigns n) fun c' hc' => by
      rw [length_pairSigns]; exact lt_of_mem_capWord hc'
    rwa [permuteBy_capWord hwp (length_pairSigns n)] at h
  have pcU : IsPath (pairSigns (m + n)) (crossingSlabs (capWord u) (pairSigns (m + n)))
      (pairSigns (m + n)) := by
    have h := isPath_crossingSlabs (capWord u) (M := pairSigns (m + n)) fun c' hc' => by
      rw [length_pairSigns]; exact hcap _ hc'
    rwa [permuteBy_capWord hup (length_pairSigns _)] at h
  have hT := hX.tensor hY
  refine hT.congr pU fun hW => ?_
  -- the crossings of both caps on all the cups
  have pboth : IsPath (pairSigns (m + n))
      (crossingSlabs (capWord v ++ shiftBy (2 * m) (capWord w)) (pairSigns (m + n)))
      (pairSigns (m + n)) := by
    rw [crossingSlabs_append, pairSigns_add, hXr.1, hXr.2,
      permuteBy_capWord hvp (length_pairSigns m), hYl]
    exact (pcX.addRight _).append (pcY.addLeft _)
  -- the presented word with the cups first
  have cm := isPath_cupSlabs (m + n)
  have hgoal : cupSlabs m ++ (cupSlabs n).map (Slab.addLeft (pairSigns m)) ++
      ((crossingSlabs (capWord v) (pairSigns m)).map (Slab.addRight (pairSigns n)) ++
        (crossingSlabs (capWord w) (pairSigns n)).map (Slab.addLeft (pairSigns m))) =
      cupSlabs (m + n) ++
        crossingSlabs (capWord v ++ shiftBy (2 * m) (capWord w)) (pairSigns (m + n)) := by
    rw [crossingSlabs_append, cupSlabs_add, pairSigns_add, hXr.1, hXr.2,
      permuteBy_capWord hvp (length_pairSigns m), hYl]
  have hsum : pairSigns (m + n) = pairSigns m ++ pairSigns n := pairSigns_add m n
  have p : IsPath [] (cupSlabs m ++ (cupSlabs n).map (Slab.addLeft (pairSigns m)) ++
      ((crossingSlabs (capWord v) (pairSigns m)).map (Slab.addRight (pairSigns n)) ++
        (crossingSlabs (capWord w) (pairSigns n)).map (Slab.addLeft (pairSigns m))))
      (pairSigns (m + n)) := hgoal ▸ cm.append pboth
  refine (ofWord_rows (isPath_cupSlabs m) pcX (isPath_cupSlabs n) pcY hsum hW p).trans
    ((RibbonCat.ofWord_congr hgoal p (cm.append pboth)).trans ?_)
  show RibbonCat.ofWord _ (cm.append pboth) = RibbonCat.ofWord _ (cm.append pcU)
  rw [RibbonCat.ofWord_append cm pboth, RibbonCat.ofWord_append cm pcU]
  congr 1
  refine ofWord_crossingSlabs_of_wordProd (length_pairSigns _) hboth hcap ?_
    pboth pcU
  -- the braids
  have hrel := σNat_rel (2 * (m + n))
  have hb : ∀ {k : ℕ} (l : List (Fin (k - 1) × Bool)), ∀ c' ∈ positions l, c'.1 + 1 < k :=
    fun {k} l c' hc' => lt_of_mem_positions hc'
  have conj := gatherProd_conj hrel (m := m) (n := n) (by omega) (hb v) (hb w)
  rw [wordProd_append, wordProd_shiftBy]
  simp only [capWord, wordProd_append, wordProd_undoCrossings, wordProd_gatherLegs, hpos,
    wordProd_shiftBy, ← mul_assoc] at conj ⊢
  rw [conj]
  simp only [mul_assoc]
  have hQ : Commute ((gatherProd (σNat (2 * (m + n))) m)⁻¹ *
      (wordProd (σNat (2 * (m + n))) (positions v) * gatherProd (σNat (2 * (m + n))) m))
      ((gatherProd (shift (2 * m) (σNat (2 * (m + n)))) n)⁻¹ *
        (wordProd (shift (2 * m) (σNat (2 * (m + n)))) (positions w) *
          gatherProd (shift (2 * m) (σNat (2 * (m + n)))) n)) := by
    have key : ∀ {x : BraidGroup (2 * (m + n))},
        (∀ j, j + 1 < 2 * n → Commute x (σNat (2 * (m + n)) (2 * m + j))) →
        Commute x ((gatherProd (shift (2 * m) (σNat (2 * (m + n)))) n)⁻¹ *
          (wordProd (shift (2 * m) (σNat (2 * (m + n)))) (positions w) *
            gatherProd (shift (2 * m) (σNat (2 * (m + n)))) n)) := fun {x} hx => by
      have hg : Commute x (gatherProd (shift (2 * m) (σNat (2 * (m + n)))) n) :=
        commute_gatherProd hx
      exact hg.inv_right.mul_right ((commute_wordProd fun c' hc' =>
        hx c'.1 (by have := hb w c' hc'; omega)).mul_right hg)
    refine key fun j hj => ?_
    have hfar : ∀ i, i + 1 < 2 * m →
        Commute (σNat (2 * (m + n)) (2 * m + j)) (σNat (2 * (m + n)) i) := fun i hi =>
      hrel.commute (by omega) (by omega) (Or.inr (by omega))
    have hg : Commute (σNat (2 * (m + n)) (2 * m + j)) (gatherProd (σNat (2 * (m + n))) m) :=
      commute_gatherProd hfar
    exact (hg.inv_right.mul_right ((commute_wordProd fun c' hc' =>
      hfar c'.1 (by have := hb v c' hc'; omega)).mul_right hg)).symm
  simpa only [mul_assoc] using hQ.eq.symm

end FiniteTypeFoundations

end
