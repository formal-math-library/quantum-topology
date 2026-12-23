/-
What lies between two clasped strands passes their clasp.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.SlotCapTensor
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.Forms
import Canon.Lemmas.Kontsevich.Combinatorial.WordEq

/-!
# Passing a clasp

The first of two clasped strands runs over those between, so a word on the strands between may be
moved through the clasp.

## Main results

* `FiniteTypeFoundations.permuteBy_move`, `FiniteTypeFoundations.crossingSlabs_move`.
* `FiniteTypeFoundations.permuteBy_claspAt`: a clasp permutes nothing.
* `FiniteTypeFoundations.wordEq_claspAt_pass`: a word passes a clasp.
-/

open CategoryTheory MonoidalCategory TangleB TangleB.RibbonCat
open Autonomous.WordCat (Slab IsPath)
open Kontsevich.Plat (WordEq)
open Braid.BraidGroup (σNat)

noncomputable section

namespace FiniteTypeFoundations

/-- A strand carried over those to its right. -/
theorem permuteBy_move {α : Type*} (a : α) (r : List α) : ∀ l L : List α,
    permuteBy ((List.range L.length).map fun i => (l.length + i, true)) (l ++ a :: (L ++ r)) =
      l ++ (L ++ a :: r)
  | _, [] => rfl
  | l, t :: L => by
    have e : ((List.range (t :: L).length).map fun i => (l.length + i, true)) =
        (l.length, true) ::
          ((List.range L.length).map fun i => ((l ++ [t]).length + i, true)) := by
      simp [List.range_succ_eq_map, List.map_map, Function.comp_def, add_comm, add_left_comm]
    have hs : swapAt l.length (l ++ a :: (t :: L ++ r)) = (l ++ [t]) ++ a :: (L ++ r) := by
      simp [swapAt_append]
    rw [e]
    show permuteBy _ (swapAt l.length _) = _
    rw [hs, permuteBy_move a r (l ++ [t]) L]
    simp

/-- The crossings of a strand carried over the strands to its right are the slabs of that
strand. -/
theorem crossingSlabs_move (b : Bool) (R : List Bool) : ∀ L w : List Bool,
    crossingSlabs ((List.range w.length).map fun i => (L.length + i, true))
      (L ++ b :: (w ++ R)) = strandOver b L w R
  | _, [] => rfl
  | L, t :: w => by
    have e : ((List.range (t :: w).length).map fun i => (L.length + i, true)) =
        (L.length, true) ::
          ((List.range w.length).map fun i => ((L ++ [t]).length + i, true)) := by
      simp [List.range_succ_eq_map, List.map_map, Function.comp_def, add_comm, add_left_comm]
    have hs : swapAt L.length (L ++ b :: (t :: w ++ R)) = (L ++ [t]) ++ b :: (w ++ R) := by
      simp [swapAt_append]
    rw [e, crossingSlabs, hs, crossingSlabs_move b R (L ++ [t]) w, List.cons_append,
      crossingSlab_eq _ rfl]
    rfl

/-- A clasp further to the right is the shifted clasp. -/
theorem claspAt_add (k n : ℕ) : claspAt k (k + n + 1) = shiftBy k (claspAt 0 (n + 1)) := by
  simp [claspAt, shiftBy, undoCrossings, List.map_append, List.map_map, List.map_reverse,
    Function.comp_def, add_comm]

variable (b c : Bool)

/-- A strand passes a word. -/
private theorem wordEq_strandOver {w w' : List Bool} {W : List (Slab RibbonCat.sig)}
    (hW : IsPath w W w') :
    WordEq (b :: w) (w' ++ [b]) (W.map (Slab.addLeft [b]) ++ strandOver b [] w' [])
      (strandOver b [] w [] ++ W.map (Slab.addRight [b])) := by
  have p : ∀ u : List Bool, IsPath (b :: u) (strandOver b [] u []) (u ++ [b]) := fun u => by
    simpa using isPath_strandOver b [] u []
  have e : ∀ u : List Bool, RibbonCat.ofWord _ (p u) = RibbonCat.braid (pt b) (ofList u) :=
    fun u => congrArg proj.map
      (Autonomous.WordCat.homMk_congr (braidSlabs_singleton [] b u []).symm)
  have q : IsPath (b :: w) (W.map (Slab.addLeft [b])) (b :: w') :=
    hW.addLeft (S := RibbonCat.sig) [b]
  have q' : IsPath (w ++ [b]) (W.map (Slab.addRight [b])) (w' ++ [b]) :=
    hW.addRight (S := RibbonCat.sig) [b]
  refine ⟨q.append (p w'), (p w).append q', ?_⟩
  refine (RibbonCat.ofWord_append q (p w')).trans ?_
  refine Eq.trans ?_ (RibbonCat.ofWord_append (p w) q').symm
  rw [e, e]
  exact RibbonCat.braid_pt_naturality_right b (RibbonCat.ofWord W hW)

/-- The slabs of the clasp of two strands with `w` between them. -/
private abbrev claspOver (w : List Bool) : List (Slab RibbonCat.sig) :=
  crossingSlabs (claspAt 0 (w.length + 1)) (b :: (w ++ [c]))

private theorem permuteBy_claspOver {α : Type*} (a d : α) (L : List α) :
    permuteBy (claspAt 0 (L.length + 1)) (a :: (L ++ [d])) = a :: (L ++ [d]) := by
  have hm := permuteBy_move a [d] [] L
  simp only [List.nil_append, List.length_nil, Nat.zero_add] at hm
  simp only [claspAt, Nat.add_sub_cancel, Nat.sub_zero, permuteBy_append, Nat.zero_add]
  rw [hm]
  have h2 : permuteBy [(L.length, false), (L.length, false)] (L ++ [a, d]) = L ++ [a, d] := by
    simp [permuteBy, swapAt_append]
  rw [h2, ← hm, permuteBy_undoCrossings]

/-- **A word between two strands passes their clasp.** -/
private theorem wordEq_claspOver {w w' : List Bool} {W : List (Slab RibbonCat.sig)}
    (hW : IsPath w W w') :
    WordEq (b :: (w ++ [c])) (b :: (w' ++ [c]))
      (claspOver b c w ++ (W.map (Slab.addRight [c])).map (Slab.addLeft [b]))
      ((W.map (Slab.addRight [c])).map (Slab.addLeft [b]) ++ claspOver b c w') := by
  -- the three parts of a clasp
  let S : List Bool → List (Slab RibbonCat.sig) := fun u => strandOver b [] u [c]
  let m : List Bool → List (ℕ × Bool) := fun u => (List.range u.length).map fun i => (i, true)
  let U : List Bool → List (Slab RibbonCat.sig) := fun u =>
    crossingSlabs (undoCrossings (m u)) (u ++ [b, c])
  let X2 : List (Slab RibbonCat.sig) := doubleCrossing false [] b c []
  have hm : ∀ u, crossingSlabs (m u) (b :: (u ++ [c])) = S u ∧
      permuteBy (m u) (b :: (u ++ [c])) = u ++ [b, c] := fun u => by
    exact ⟨by simpa [m, S] using crossingSlabs_move b [c] [] u,
      by simpa [m] using permuteBy_move b [c] [] u⟩
  have hb : ∀ u, ∀ x ∈ m u, x.1 + 1 < (b :: (u ++ [c])).length := fun u x hx => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    simp only [List.mem_range] at hi
    simp
    omega
  have hb' : ∀ u, ∀ x ∈ undoCrossings (m u), x.1 + 1 < (u ++ [b, c]).length := fun u x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    have := hb u y (List.mem_reverse.1 hy)
    simpa using this
  have pS : ∀ u, IsPath (b :: (u ++ [c])) (S u) (u ++ [b, c]) := fun u => by
    have h := isPath_crossingSlabs (m u) (hb u)
    rwa [(hm u).1, (hm u).2] at h
  have pU : ∀ u, IsPath (u ++ [b, c]) (U u) (b :: (u ++ [c])) := fun u => by
    have h := isPath_crossingSlabs (undoCrossings (m u)) (hb' u)
    rwa [← (hm u).2, permuteBy_undoCrossings, (hm u).2] at h
  have hSU : ∀ u, WordEq (b :: (u ++ [c])) (b :: (u ++ [c])) (S u ++ U u) [] := fun u => by
    have e : crossingSlabs (m u ++ undoCrossings (m u)) (b :: (u ++ [c])) = S u ++ U u := by
      rw [crossingSlabs_append, (hm u).1, (hm u).2]
    refine ⟨(pS u).append (pU u), rfl, ?_⟩
    refine (RibbonCat.ofWord_congr e.symm _ (e.symm ▸ (pS u).append (pU u))).trans ?_
    exact ofWord_crossingSlabs_of_wordProd (l' := []) rfl
      (fun x hx => (List.mem_append.1 hx).elim (hb u x) fun h => by simpa using hb' u x h)
      (fun _ h => absurd h List.not_mem_nil)
      (by rw [wordProd_append, wordProd_undoCrossings]; simp [wordProd]) _ rfl
  have hUS : ∀ u, WordEq (u ++ [b, c]) (u ++ [b, c]) (U u ++ S u) [] := fun u => by
    have hp : permuteBy (undoCrossings (m u)) (u ++ [b, c]) = b :: (u ++ [c]) := by
      rw [← (hm u).2, permuteBy_undoCrossings]
    have e : crossingSlabs (undoCrossings (m u) ++ m u) (u ++ [b, c]) = U u ++ S u := by
      rw [crossingSlabs_append, hp, (hm u).1]
    refine ⟨(pU u).append (pS u), rfl, ?_⟩
    refine (RibbonCat.ofWord_congr e.symm _ (e.symm ▸ (pU u).append (pS u))).trans ?_
    exact ofWord_crossingSlabs_of_wordProd (l' := []) rfl
      (fun x hx => (List.mem_append.1 hx).elim (hb' u x) fun h => by simpa using hb u x h)
      (fun _ h => absurd h List.not_mem_nil)
      (by rw [wordProd_append, wordProd_undoCrossings]; simp [wordProd]) _ rfl
  have pX : IsPath [b, c] X2 [b, c] := ⟨rfl, rfl, rfl⟩
  have hK : ∀ u, claspOver b c u = S u ++ X2.map (Slab.addLeft u) ++ U u := fun u => by
    have e : claspAt 0 (u.length + 1) = m u ++ [(u.length, false), (u.length, false)] ++
        undoCrossings (m u) := by simp [claspAt, m]
    have e2 : crossingSlabs [(u.length, false), (u.length, false)] (u ++ [b, c]) =
        X2.map (Slab.addLeft u) ∧
        permuteBy [(u.length, false), (u.length, false)] (u ++ [b, c]) = u ++ [b, c] := by
      simp [crossingSlabs, permuteBy, swapAt_append, crossingSlab_eq, X2, doubleCrossing,
        Slab.addLeft]
    simp only [claspOver, e, crossingSlabs_append, permuteBy_append, (hm u).1, (hm u).2, e2.1,
      e2.2, U]
  let W' := (W.map (Slab.addRight [c])).map (Slab.addLeft [b])
  let W'' := W.map (Slab.addRight [b, c])
  have pW' : IsPath (b :: (w ++ [c])) W' (b :: (w' ++ [c])) :=
    (hW.addRight (S := RibbonCat.sig) [c]).addLeft (S := RibbonCat.sig) [b]
  have pW'' : IsPath (w ++ [b, c]) W'' (w' ++ [b, c]) := hW.addRight (S := RibbonCat.sig) [b, c]
  -- the three passes
  have e1 : WordEq (b :: (w ++ [c])) (w' ++ [b, c]) (W' ++ S w') (S w ++ W'') := by
    have h := (wordEq_strandOver b hW).addRight [c]
    simp [List.map_append, List.map_map, Slab.addLeft, Function.comp_def, Slab.addRight,
      strandOver_map_addRight, S, W', W''] at h ⊢
    exact h
  have e2 : WordEq (w ++ [b, c]) (w' ++ [b, c]) (W'' ++ X2.map (Slab.addLeft w'))
      (X2.map (Slab.addLeft w) ++ W'') := WordEq.exchange hW pX
  have e3 : WordEq (w ++ [b, c]) (b :: (w' ++ [c])) (U w ++ W') (W'' ++ U w') := by
    have h₁ := ((WordEq.append_left ((pU w).append pW') (hSU w')).symm).trans (show
        WordEq (w ++ [b, c]) (b :: (w' ++ [c])) ((U w ++ W') ++ (S w' ++ U w'))
          (U w ++ (S w ++ W'') ++ U w') from by
        simpa [List.append_assoc] using (WordEq.append_left (pU w) e1).append_right (pU w'))
    have h₂ := h₁.trans (by
      simpa [List.append_assoc] using (hUS w).append_right (pW''.append (pU w')))
    simpa using h₂
  rw [hK, hK]
  have p2 : ∀ u, IsPath (u ++ [b, c]) (X2.map (Slab.addLeft u)) (u ++ [b, c]) := fun u =>
    pX.addLeft u
  have s1 := WordEq.append_left ((pS w).append (p2 w)) e3
  have s2 := WordEq.append_left (pS w) (e2.symm.append_right (pU w'))
  have s3 := e1.symm.append_right ((p2 w').append (pU w'))
  simp only [List.append_assoc] at s1 s2 s3 ⊢
  exact s1.trans (s2.trans s3)

/-- The crossings of a clasp lie between its strands. -/
theorem lt_of_mem_claspAt (n : ℕ) : ∀ x ∈ claspAt 0 (n + 1), x.1 + 1 < n + 2 := by
  intro x hx
  simp [claspAt, undoCrossings] at hx
  rcases hx with ⟨i, hi, rfl⟩ | rfl | ⟨i, hi, rfl⟩ <;> simp <;> omega

/-- A clasp permutes nothing. -/
theorem permuteBy_claspAt {α : Type*} (l r L : List α) (a d : α) {p q : ℕ} (hp : p = l.length)
    (hq : q = l.length + L.length + 1) :
    permuteBy (claspAt p q) (l ++ (a :: (L ++ [d]) ++ r)) = l ++ (a :: (L ++ [d]) ++ r) := by
  subst hp hq
  rw [claspAt_add, permuteBy_shiftBy]
  have h : permuteBy (claspAt 0 (L.length + 1)) (a :: (L ++ [d]) ++ r) =
      a :: (L ++ [d]) ++ r := by
    have hr : ∀ (w : List (ℕ × Bool)) (M : List α), (∀ x ∈ w, x.1 + 1 < M.length) →
        permuteBy w (M ++ r) = permuteBy w M ++ r := by
      intro w
      induction w with
      | nil => exact fun _ _ => rfl
      | cons x w ih =>
        intro M hM
        have hlt := hM x List.mem_cons_self
        obtain ⟨l', s, t, r', rfl, hl⟩ : ∃ l' s t r', M = l' ++ s :: t :: r' ∧ l'.length = x.1 :=
          ⟨M.take x.1, M[x.1], M[x.1 + 1], M.drop (x.1 + 2),
            by rw [List.getElem_cons_drop, List.getElem_cons_drop, List.take_append_drop],
            by simp; omega⟩
        show permuteBy w (swapAt x.1 _) = permuteBy w (swapAt x.1 _) ++ r
        rw [← hl, List.append_assoc, List.cons_append, List.cons_append, swapAt_append,
          swapAt_append, ← ih _ fun y hy => by
            have := hM y (List.mem_cons_of_mem _ hy)
            simp at this ⊢; omega]
        simp
    rw [hr _ _ (fun x hx => by simpa using lt_of_mem_claspAt L.length x hx), permuteBy_claspOver]
  rw [h]

/-- **A word between two clasped strands passes the clasp.** -/
theorem wordEq_claspAt_pass {w w' : List Bool} {W : List (Slab RibbonCat.sig)}
    (hW : IsPath w W w') (L R : List Bool) {p q q' : ℕ} (hp : p = L.length)
    (hq : q = L.length + w.length + 1) (hq' : q' = L.length + w'.length + 1) :
    WordEq (L ++ (b :: (w ++ [c]) ++ R)) (L ++ (b :: (w' ++ [c]) ++ R))
      (crossingSlabs (claspAt p q) (L ++ (b :: (w ++ [c]) ++ R)) ++
        ((W.map (Slab.addRight ([c] ++ R))).map (Slab.addLeft (L ++ [b]))))
      ((W.map (Slab.addRight ([c] ++ R))).map (Slab.addLeft (L ++ [b])) ++
        crossingSlabs (claspAt p q') (L ++ (b :: (w' ++ [c]) ++ R))) := by
  subst hp hq hq'
  have hK : ∀ u : List Bool, crossingSlabs (claspAt L.length (L.length + u.length + 1))
      (L ++ (b :: (u ++ [c]) ++ R)) =
        ((claspOver b c u).map (Slab.addRight R)).map (Slab.addLeft L) := fun u => by
    have hlt : ∀ x ∈ claspAt 0 (u.length + 1), x.1 + 1 < (b :: (u ++ [c])).length := fun x hx => by
      simpa using lt_of_mem_claspAt u.length x hx
    rw [claspAt_add, crossingSlabs_append_left _ _ _ fun x hx => by
      have := hlt x hx; simp at this ⊢; omega, (crossingSlabs_append_right R _ _ hlt).1]
  rw [hK, hK]
  have h := ((wordEq_claspOver b c hW).addRight R).addLeft L
  simpa [List.map_append, List.map_map, Function.comp_def, Slab.addLeft, Slab.addRight,
    List.append_assoc] using h

end FiniteTypeFoundations

end
