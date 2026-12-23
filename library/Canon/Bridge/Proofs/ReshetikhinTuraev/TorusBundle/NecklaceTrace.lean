import Canon.Bridge.Proofs.ReshetikhinTuraev.TorusBundle.KirbyLoop
import Canon.Bridge.Proofs.ReshetikhinTuraev.TorusBundle.NecklaceLetters

/-!
# The trace of a coloured necklace

A chain of clasps has as closed trace the dimension of its first colour times the values of its
clasps, each over the dimension of its first colour.  Summed over the colours of the strand at `0`
with the dimensions, the trace of the word of a necklace is the dimension of the category times
the product of the values of all its clasps, the closing one included, each over the dimension of
its first colour.

## Main results

* `Canon.BraidLine.lineTrace_claspLetters_range`: a chain.
* `Canon.sum_qdim_mul_lineTrace_necklaceLetters`: a necklace.
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon

open StateSum

universe w v u

namespace BraidLine

variable {α : Type*}

theorem top_claspLetters (L : List α) (s : ℕ → Bool) :
    ∀ l : List ℕ, top L (claspLetters s l) = L
  | [] => rfl
  | i :: l => by
    rw [claspLetters_cons, top_append,
      show top L [(i, s i), (i, s i)] = L from SlicedTangle.swapAt_swapAt L i,
      top_claspLetters L s l]

/-- Carrying a strand up and back again keeps the line. -/
theorem top_upLetters_backLetters : ∀ (o : ℕ) (L : List α),
    top L (upLetters o ++ backLetters o) = L
  | 0, _ => rfl
  | o + 1, L => by
    rw [upLetters, List.range_succ, List.map_append, List.append_assoc, top_append]
    show top (SlicedTangle.swapAt (SlicedTangle.swapAt (top L (upLetters o)) o) o)
      (backLetters o) = L
    rw [SlicedTangle.swapAt_swapAt, ← top_append, top_upLetters_backLetters o L]

theorem top_upLetters_append_append {o : ℕ} {L : List α} {X : List (ℕ × Bool)}
    (h : top (top L (upLetters o)) X = top L (upLetters o)) :
    top L (upLetters o ++ X ++ backLetters o) = L := by
  rw [top_append, top_append, h, ← top_append, top_upLetters_backLetters]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [RibbonCategory C] {k : Type w} [Field k] [Preadditive C]
  [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] [IsFiniteSemisimpleSpherical k C]

/-- A letter round a closed word and its inverse come off. -/
theorem lineTrace_conj_letter (f : α → C) {L : List α} {X : List (ℕ × Bool)} (i : ℕ) (c : Bool)
    (h : top (SlicedTangle.swapAt L i) X = SlicedTangle.swapAt L i) :
    lineTrace k f L ((i, c) :: (X ++ [(i, !c)])) =
      lineTrace k f (SlicedTangle.swapAt L i) X := by
  have h₁ : top L ([(i, c)] ++ (X ++ [(i, !c)])) = L := by
    rw [top_append, top_append]
    show SlicedTangle.swapAt (top (SlicedTangle.swapAt L i) X) i = L
    rw [h, SlicedTangle.swapAt_swapAt]
  have h₂ : top (SlicedTangle.swapAt L i) (X ++ [(i, !c), (i, c)]) = SlicedTangle.swapAt L i := by
    rw [top_append, h]
    exact SlicedTangle.swapAt_swapAt _ _
  refine (lineTrace_rotate f h₁).trans ?_
  show lineTrace k f (SlicedTangle.swapAt L i) (X ++ [(i, !c)] ++ [(i, c)]) = _
  rw [List.append_assoc, List.cons_append, List.nil_append, lineTrace_rotate f h₂, h,
    List.cons_append, List.cons_append, List.nil_append]
  cases c <;> exact lineTrace_cancel f _ i _ X

/-- Carrying a strand up before a closed word and back after it comes off. -/
theorem lineTrace_conj_upLetters (f : α → C) : ∀ (o : ℕ) (L : List α) (X : List (ℕ × Bool)),
    top (top L (upLetters o)) X = top L (upLetters o) →
      lineTrace k f L (upLetters o ++ X ++ backLetters o) =
        lineTrace k f (top L (upLetters o)) X
  | 0, _, _, _ => by simp [upLetters, backLetters, top]
  | o + 1, L, X, h => by
    have e : top L (upLetters (o + 1)) = SlicedTangle.swapAt (top L (upLetters o)) o := by
      rw [upLetters, List.range_succ, List.map_append, top_append]
      rfl
    rw [e] at h ⊢
    have h' : top (top L (upLetters o)) ((o, true) :: (X ++ [(o, !true)])) =
        top L (upLetters o) := by
      show top (SlicedTangle.swapAt (top L (upLetters o)) o) (X ++ [(o, !true)]) = _
      rw [top_append, h]
      exact SlicedTangle.swapAt_swapAt _ _
    calc lineTrace k f L (upLetters (o + 1) ++ X ++ backLetters (o + 1))
        = lineTrace k f L (upLetters o ++ ((o, true) :: (X ++ [(o, !true)])) ++ backLetters o) := by
          simp [upLetters, backLetters, List.range_succ]
      _ = _ := by rw [lineTrace_conj_upLetters f o L _ h', lineTrace_conj_letter f o true h]

/-- **A chain of clasps,** in any order. -/
theorem lineTrace_claspLetters_range (f : α → C) [∀ a, HasScalarEnd_o k (f a)]
    (hd : ∀ a, qdim k (f a) ≠ 0) (s : ℕ → Bool) (c : ℕ → α) :
    ∀ (p : ℕ) (l : List ℕ), l.Perm (List.range p) →
      lineTrace k f ((List.range (p + 1)).map c) (claspLetters s l) =
        qdim k (f (c 0)) *
          ∏ i ∈ Finset.range p, claspValue k f (s i) (c i) (c (i + 1)) / qdim k (f (c i))
  | 0, l, hl => by
    rw [List.perm_nil.1 hl]
    simp [List.range_succ, lineTrace_singleton]
  | p + 1, l, hl => by
    obtain ⟨A, B, rfl⟩ := List.append_of_mem (hl.mem_iff.2 (List.mem_range.2 (Nat.lt_succ_self p)))
    have hBA : (B ++ A).Perm (List.range p) :=
      List.perm_append_comm.trans ((List.perm_cons p).1 ((List.perm_middle.symm.trans hl).trans
        (by rw [List.range_succ]; exact List.perm_append_singleton p _)))
    set M := (List.range p).map c
    have hM : M.length = p := by simp [M]
    have hL : (List.range (p + 1 + 1)).map c = M ++ [c p] ++ [c (p + 1)] := by
      simp [M, List.range_succ]
    have hL' : (List.range (p + 1)).map c = M ++ [c p] := by simp [M, List.range_succ]
    have hv : ∀ y ∈ claspLetters s (B ++ A), y.1 < M.length := fun y hy =>
      hM ▸ List.mem_range.1 (hBA.mem_iff.1 (mem_claspLetters hy))
    have hall : ∀ (L : List α) (u : List ℕ), top L (claspLetters s u) = L := fun L =>
      top_claspLetters L s
    have ih := lineTrace_claspLetters_range f hd s c p _ hBA
    rw [hL'] at ih
    have hpair : top [c p, c (p + 1)] [(0, s p), (0, s p)] = [c p, c (p + 1)] := rfl
    have htot : top (M ++ c p :: [c (p + 1)])
        (claspLetters s (B ++ A) ++ shift M.length [(0, s p), (0, s p)]) =
        M ++ c p :: [c (p + 1)] := by
      rw [top_append, hall, top_shift, hpair]
    have key := closedTrace_append_mul_qdim (k := k) f M [c (p + 1)] (c p) hv (hall _ _) hpair htot
    rw [← lineTrace_eq htot, ← lineTrace_eq (hall _ _), ← lineTrace_eq hpair, ih] at key
    have hrot : lineTrace k f (M ++ [c p] ++ [c (p + 1)]) (claspLetters s (A ++ p :: B)) =
        lineTrace k f (M ++ c p :: [c (p + 1)])
          (claspLetters s (B ++ A) ++ shift M.length [(0, s p), (0, s p)]) := by
      rw [claspLetters_append, lineTrace_rotate f (by rw [top_append, hall, hall]), hall,
        claspLetters_cons, List.append_assoc [(p, s p), (p, s p)],
        lineTrace_rotate f (by rw [← List.append_assoc, top_append, top_append,
          show top (M ++ [c p] ++ [c (p + 1)]) [(p, s p), (p, s p)] = _ from
            SlicedTangle.swapAt_swapAt _ _, hall, hall]),
        show top (M ++ [c p] ++ [c (p + 1)]) [(p, s p), (p, s p)] = _ from
          SlicedTangle.swapAt_swapAt _ _, ← claspLetters_append]
      simp [shift, hM]
    rw [hL, hrot, Finset.prod_range_succ, ← mul_assoc, ← mul_div_assoc, eq_div_iff (hd (c p)), key]
    rfl

end BraidLine

open BraidLine

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsModularCategory k C]
  [∀ s : SimpleClass C, HasScalarEnd_o k s.rep] [IsFiniteSemisimpleSpherical k C]

/-- The line of a necklace is closed by its word. -/
theorem BraidLine.top_necklaceLetters {α : Type*} (m : ℕ) (b d : Bool) (L : List α) :
    top L (necklaceLetters m b d) = L := by
  refine top_upLetters_append_append ?_
  rw [top_append, top_claspLetters]
  refine top_upLetters_append_append ?_
  have hsq : ∀ (L : List α) (i : ℕ) (c : Bool), top L [(i, c), (i, c)] = L := fun L i _ =>
    SlicedTangle.swapAt_swapAt L i
  rw [top_append, top_append, hsq, hsq, hsq]

/-- **The trace of a necklace, the strand at `0` in the Kirby colour,** is the dimension of the
category times the values of the clasps round the necklace, each over the dimension of its first
colour. -/
theorem sum_qdim_mul_lineTrace_necklaceLetters [Fintype (SimpleClass C)]
    (hd : ∀ s : SimpleClass C, qdim k s.rep ≠ 0) (m : ℕ) (b d : Bool)
    (c : ℕ → SimpleClass C) :
    ∑ t : SimpleClass C, qdim k t.rep * lineTrace k SimpleClass.rep
        (t :: (List.range (2 * m + 2)).map c) (necklaceLetters m b d) =
      sphericalDim k C * ∏ i ∈ Finset.range (2 * m + 2),
        claspValue k SimpleClass.rep (necklaceClaspSign b i) (c i) (c ((i + 1) % (2 * m + 2))) /
          qdim k (c i).rep := by
  classical
  set f : SimpleClass C → C := SimpleClass.rep
  set M := (List.range (2 * m + 2)).map c with hMdef
  set l := (List.range (2 * m)).map fun i => c (i + 1) with hldef
  set a := c (2 * m + 1)
  set P := claspLetters (necklaceClaspSign b) (necklacePlaces m)
  set q := backLetters (2 * m + 1) ++ P ++ upLetters (2 * m + 1)
  have hM : M = c 0 :: (l ++ [a]) := by
    rw [hMdef, List.range_succ_eq_map, List.map_cons, List.map_map, List.range_succ,
      List.map_append, List.map_singleton, hldef]
    rfl
  have hl : l.length = 2 * m := by simp [l]
  have hlM : M.length = 2 * m + 2 := by simp [M]
  have hla : (l ++ [a]).length = 2 * m + 1 := by simp [hl]
  have hsq : ∀ (L : List (SimpleClass C)) (i : ℕ) (z : Bool), top L [(i, z), (i, z)] = L :=
    fun L i _ => SlicedTangle.swapAt_swapAt L i
  have hPtop : ∀ L : List (SimpleClass C), top L P = L := fun L => top_claspLetters L _ _
  have hdown : top (l ++ [a] ++ [c 0]) (backLetters (2 * m + 1)) = M := by
    have := top_backLetters (l ++ [a]) [] (c 0)
    rw [hla, List.append_nil] at this
    rw [this, hM]
  have hup : top M (upLetters (2 * m + 1)) = l ++ [a] ++ [c 0] := by
    have := top_upLetters (l ++ [a]) [] (c 0)
    rw [hla, List.append_nil] at this
    rw [hM, this]
  have hq : ∀ y ∈ q, y.1 < l.length + 1 := by
    intro y hy
    rw [hl]
    simp only [q, List.mem_append] at hy
    rcases hy with (hy | hy) | hy
    · exact mem_backLetters hy
    · exact List.mem_range.1 ((necklacePlaces_perm m).mem_iff.1 (mem_claspLetters hy))
    · exact mem_upLetters hy
  have hq' : top (l ++ [a] ++ [c 0]) q = l ++ [a] ++ [c 0] := by
    rw [top_append, top_append, hdown, hPtop, hup]
  have hterm : ∀ t : SimpleClass C, lineTrace k f (t :: M) (necklaceLetters m b d) =
      lineTrace k f (l ++ [a] ++ [c 0] ++ [t])
        ([(l.length + 1, !d), (l.length + 1, !d)] ++ [(l.length, !b), (l.length, !b)] ++
          [(l.length + 1, d), (l.length + 1, d)] ++ q) := by
    intro t
    rw [hl]
    set core := [(2 * m + 1, !d), (2 * m + 1, !d)] ++ [(2 * m, !b), (2 * m, !b)] ++
      [(2 * m + 1, d), (2 * m + 1, d)]
    have e₁ : top (t :: M) (upLetters (2 * m + 2)) = M ++ [t] := by
      have := top_upLetters M [] t
      rwa [hlM, List.append_nil] at this
    have e₂ : top (M ++ [t]) (upLetters (2 * m + 1)) = l ++ [a] ++ [c 0] ++ [t] := by
      have := top_upLetters (l ++ [a]) [t] (c 0)
      rw [hla] at this
      rw [hM, List.cons_append, this]
      simp
    have hin : top (M ++ [t])
        (upLetters (2 * m + 1) ++ core ++ backLetters (2 * m + 1) ++ P) = M ++ [t] := by
      rw [top_append, hPtop]
      refine top_upLetters_append_append ?_
      simp only [core, top_append, hsq]
    rw [show necklaceLetters m b d = upLetters (2 * m + 2) ++
        (upLetters (2 * m + 1) ++ core ++ backLetters (2 * m + 1) ++ P) ++
        backLetters (2 * m + 2) from rfl,
      lineTrace_conj_upLetters f _ _ _ (by rw [e₁]; exact hin), e₁,
      List.append_assoc, List.append_assoc,
      lineTrace_rotate f (by simpa only [List.append_assoc] using hin), e₂]
    simp only [q, core, List.append_assoc]
  have hlast : lineTrace k f (l ++ [a] ++ [c 0]) q = lineTrace k f M P := by
    have h₁ : top M (P ++ upLetters (2 * m + 1) ++ backLetters (2 * m + 1)) = M := by
      rw [top_append, top_append, hPtop, hup, hdown]
    rw [show q = backLetters (2 * m + 1) ++ (P ++ upLetters (2 * m + 1)) by simp [q],
      lineTrace_rotate f (by rw [top_append, hdown, top_append, hPtop, hup]), hdown,
      List.append_assoc, lineTrace_rotate f (by rw [← List.append_assoc]; exact h₁), hPtop,
      lineTrace_cancel_up _ f _ _ (hPtop M)]
  simp only [hterm]
  rw [sum_qdim_mul_lineTrace_loop_clasp l a (c 0) (!b) d (hd a) hq hq', hlast, hMdef,
    lineTrace_claspLetters_range f hd (necklaceClaspSign b) c (2 * m + 1) _ (necklacePlaces_perm m),
    Finset.prod_range_succ _ (2 * m + 1), Nat.mod_self, necklaceClaspSign_two_mul_add_one]
  rw [Finset.prod_congr (s₁ := Finset.range (2 * m + 1))
    (f := fun i => claspValue k f (necklaceClaspSign b i) (c i) (c ((i + 1) % (2 * m + 2))) /
      qdim k (f (c i)))
    (g := fun i => claspValue k f (necklaceClaspSign b i) (c i) (c (i + 1)) / qdim k (f (c i))) rfl
    fun i hi => by
      rw [Nat.mod_eq_of_lt (by have := Finset.mem_range.1 hi; omega : i + 1 < 2 * m + 2)]]
  simp only [f, a]
  have : qdim k (c 0).rep ≠ 0 := hd (c 0)
  field_simp

end Canon

end
