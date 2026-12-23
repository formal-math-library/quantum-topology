/-
The grid diagrams of torus knots present torus knots.
-/
import Canon.Knot.Torus.Witnesses.Mirror
import Canon.KnotFloer.Tau.Proofs.TorusGrid
import Canon.Lemmas.Braid.ClosedBraid.WellDefined
import Canon.Lemmas.Braid.Dehornoy.SigmaWord
import Canon.Lemmas.Grid.BraidWordExponent
import Canon.Lemmas.Grid.ClosedBraid
import Canon.Lemmas.Grid.GridCurve
import Canon.Lemmas.Knot.StandardSymmetries

/-!
# The diagrams `shiftGrid p q` and `shiftGridMirror p q` present torus knots

The braid of `shiftGrid p q` has `p` strands and makes `q` times the negative crossings
`0, 1, …, p - 2`, that of its reflection `q` times the positive crossings `p - 2, …, 1, 0`.  So
they present `T(p, -q)` and `T(p, q)`.

## Main results

* `Grid.Diagram.presents_shiftGrid`, `Grid.Diagram.presents_shiftGridMirror`
* `Grid.exists_hasHatCycle_torusKnot_neg`: some diagram of `T(p, -q)` has a class of level `-g`.
* `Grid.exists_le_hasHatCycle_torusKnot`: some diagram of `T(p, q)` has no class below level `g`,
  for `2 g = (p - 1) (q - 1)`.
-/

open Finset
open scoped Manifold

namespace Grid

namespace Diagram

variable {n p q : ℕ} {hp : 0 < p} {hq : 0 < q}

/-! ### The words -/

private theorem map_val_braidWord (G : Diagram n) :
    G.braidWord.map (fun l => ((l.1 : ℕ), l.2)) = G.braidLetters := by
  rw [braidWord, List.map_filterMap]
  refine (List.filterMap_congr fun l hl => ?_).trans (List.filterMap_some)
  rw [dif_pos (G.lt_of_mem_braidLetters hl)]
  rfl

private theorem braidLetters_eq_flatten (G : Diagram (p + q)) (row : List (ℕ × Bool))
    (h₀ : ∀ i : Fin (p + q), (i : ℕ) < p → G.columnLetters i = [])
    (h₁ : ∀ i : Fin (p + q), p ≤ (i : ℕ) → G.columnLetters i = row) :
    G.braidLetters = (List.replicate q row).flatten := by
  have e : G.columnLetters = Fin.append (fun _ : Fin p => []) (fun _ : Fin q => row) := by
    funext i
    induction i using Fin.addCases with
    | left i => rw [Fin.append_left, h₀ _ i.isLt]
    | right i => rw [Fin.append_right, h₁ _ (Nat.le_add_right _ _)]
  rw [braidLetters, List.flatMap_def, ← List.ofFn_eq_map, e, List.ofFn_fin_append,
    List.ofFn_const, List.ofFn_const, List.flatten_append, List.flatten_replicate_nil,
    List.nil_append]

/-- A closed braid of the word with the given letters is isotopic to the link of the diagram. -/
private theorem exists_isClosedBraid_of_letters (G : Diagram n) {s : ℕ} (hs : G.braidStrands = s)
    {w : List (Fin (s - 1) × Bool)} (hw : w.map (fun l => ((l.1 : ℕ), l.2)) = G.braidLetters)
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {start : Fin 1 → Fin n}
    (hL : G.IsGridLink L start) :
    ∃ C : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      Braid.IsClosedBraid w C ∧ L.IsotopicB C := by
  subst hs
  have hinj : Function.Injective fun l : Fin (G.braidStrands - 1) × Bool => ((l.1 : ℕ), l.2) :=
    fun a b h => by
      simp only [Prod.mk.injEq, Fin.val_inj] at h
      exact Prod.ext h.1 h.2
  rw [← G.map_val_braidWord] at hw
  rw [List.map_injective_iff.2 hinj hw]
  exact G.exists_isClosedBraid_isotopic L start hL

private theorem val_symm_shiftGrid_X (j : Fin (p + q)) :
    (j : ℕ) = if (((shiftGrid p q hp hq).X.symm j : Fin (p + q)) : ℕ) < p
      then ((shiftGrid p q hp hq).X.symm j : ℕ) + q
      else ((shiftGrid p q hp hq).X.symm j : ℕ) - p := by
  rw [← val_shiftGrid_X (hp := hp) (hq := hq), Equiv.apply_symm_apply]

private theorem val_symm_shiftGridMirror_X (j : Fin (p + q)) :
    (j : ℕ) = p + q - 1 - if (((shiftGridMirror p q hp hq).X.symm j : Fin (p + q)) : ℕ) < p
      then ((shiftGridMirror p q hp hq).X.symm j : ℕ) + q
      else ((shiftGridMirror p q hp hq).X.symm j : ℕ) - p := by
  rw [← val_shiftGridMirror_X (hp := hp) (hq := hq), Equiv.apply_symm_apply]

private theorem mem_rowsBefore_shiftGrid (c : ℕ) (hc : c ≤ p + q) (j : Fin (p + q)) :
    j ∈ (shiftGrid p q hp hq).rowsBefore c ↔
      (j : ℕ) < c ∧ c ≤ (j : ℕ) + p ∨ q ≤ (j : ℕ) ∧ c + q ≤ (j : ℕ) := by
  have h := val_symm_shiftGrid_X (hp := hp) (hq := hq) j
  rw [rowsBefore, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  rw [show (shiftGrid p q hp hq).O.symm j = j from rfl]
  split_ifs at h <;> omega

private theorem mem_rowsBefore_shiftGridMirror (c : ℕ) (hc : c ≤ p + q) (j : Fin (p + q)) :
    j ∈ (shiftGridMirror p q hp hq).rowsBefore c ↔
      p + q - 1 - (j : ℕ) < c ∧ c ≤ p + q - 1 - (j : ℕ) + p ∨
        q ≤ p + q - 1 - (j : ℕ) ∧ c + q ≤ p + q - 1 - (j : ℕ) := by
  have h := val_symm_shiftGridMirror_X (hp := hp) (hq := hq) j
  have hO : (((shiftGridMirror p q hp hq).O.symm j : Fin (p + q)) : ℕ) = p + q - 1 - j := by
    show (Fin.rev j : ℕ) = _
    rw [Fin.val_rev]
    omega
  rw [rowsBefore, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  split_ifs at h <;> omega

private theorem braidStrands_shiftGrid :
    (shiftGrid p q hp hq).braidStrands = p ∧ (shiftGridMirror p q hp hq).braidStrands = p := by
  refine ⟨?_, ?_⟩ <;> rw [braidStrands]
  · have e : (shiftGrid p q hp hq).rowsBefore 0 =
        Finset.univ.filter (fun j : Fin (p + q) => q ≤ (j : ℕ) ∧ (j : ℕ) < p + q) := by
      ext j
      rw [mem_rowsBefore_shiftGrid 0 (Nat.zero_le _), Finset.mem_filter]
      simp
    rw [e, card_filter_le_val_lt q (p + q) le_rfl, Nat.add_sub_cancel_right]
  · have e : (shiftGridMirror p q hp hq).rowsBefore 0 =
        Finset.univ.filter (fun j : Fin (p + q) => 0 ≤ (j : ℕ) ∧ (j : ℕ) < p) := by
      ext j
      rw [mem_rowsBefore_shiftGridMirror 0 (Nat.zero_le _), Finset.mem_filter]
      simp
      omega
    rw [e, card_filter_le_val_lt 0 p (by omega), Nat.sub_zero]

private theorem columnLetters_shiftGrid (i : Fin (p + q)) :
    (shiftGrid p q hp hq).columnLetters i =
      if (i : ℕ) < p then [] else (List.range (p - 1)).map fun a => (a, false) := by
  have hx := val_shiftGrid_X (hp := hp) (hq := hq) i
  have hm := mem_rowsBefore_shiftGrid (hp := hp) (hq := hq) i i.isLt.le
  have ho : (shiftGrid p q hp hq).O i = i := rfl
  rw [columnLetters, ho]
  by_cases hi : (i : ℕ) < p
  · rw [if_pos hi] at hx ⊢
    rw [if_neg (by rw [Fin.lt_def]; omega)]
    have e : ((shiftGrid p q hp hq).rowsBefore i).filter
        (fun j => i < j ∧ j < (shiftGrid p q hp hq).X i) = ∅ := by
      refine Finset.filter_eq_empty_iff.2 fun j hj => ?_
      rw [hm] at hj
      rw [Fin.lt_def, Fin.lt_def]
      omega
    rw [e]
    rfl
  · rw [if_neg hi] at hx ⊢
    rw [if_pos (by rw [Fin.lt_def]; omega)]
    have e : ((shiftGrid p q hp hq).rowsBefore i).filter
        (fun j => (shiftGrid p q hp hq).X i < j ∧ j < i) =
        Finset.univ.filter (fun j : Fin (p + q) => (i : ℕ) - p + 1 ≤ (j : ℕ) ∧ (j : ℕ) < i) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hm, Fin.lt_def]
      omega
    have e' : ((shiftGrid p q hp hq).rowsBefore i).filter
        (fun j => j < (shiftGrid p q hp hq).X i) = ∅ := by
      refine Finset.filter_eq_empty_iff.2 fun j hj => ?_
      rw [hm] at hj
      rw [Fin.lt_def]
      omega
    rw [e, e', card_filter_le_val_lt _ _ i.isLt.le,
      show (i : ℕ) - ((i : ℕ) - p + 1) = p - 1 by omega]
    simp

private theorem columnLetters_shiftGridMirror (i : Fin (p + q)) :
    (shiftGridMirror p q hp hq).columnLetters i =
      if (i : ℕ) < p then [] else (List.range (p - 1)).map fun a => (p - 1 - 1 - a, true) := by
  have hx := val_shiftGridMirror_X (hp := hp) (hq := hq) i
  have hm := mem_rowsBefore_shiftGridMirror (hp := hp) (hq := hq) i i.isLt.le
  have ho : ((shiftGridMirror p q hp hq).O i : ℕ) = p + q - 1 - i := by
    show (Fin.rev i : ℕ) = _
    rw [Fin.val_rev]
    omega
  rw [columnLetters]
  by_cases hi : (i : ℕ) < p
  · rw [if_pos hi] at hx ⊢
    rw [if_pos (by rw [Fin.lt_def]; omega)]
    have e : ((shiftGridMirror p q hp hq).rowsBefore i).filter (fun j =>
        (shiftGridMirror p q hp hq).X i < j ∧ j < (shiftGridMirror p q hp hq).O i) = ∅ := by
      refine Finset.filter_eq_empty_iff.2 fun j hj => ?_
      rw [hm] at hj
      rw [Fin.lt_def, Fin.lt_def]
      omega
    rw [e]
    rfl
  · rw [if_neg hi] at hx ⊢
    rw [if_neg (by rw [Fin.lt_def]; omega)]
    have e : ((shiftGridMirror p q hp hq).rowsBefore i).filter (fun j =>
        (shiftGridMirror p q hp hq).O i < j ∧ j < (shiftGridMirror p q hp hq).X i) =
        Finset.univ.filter (fun j : Fin (p + q) =>
          p + q - (i : ℕ) ≤ (j : ℕ) ∧ (j : ℕ) < p + q - i + (p - 1)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hm, Fin.lt_def]
      omega
    have e' : ((shiftGridMirror p q hp hq).rowsBefore i).filter
        (fun j => j < (shiftGridMirror p q hp hq).X i) =
        Finset.univ.filter (fun j : Fin (p + q) =>
          p + q - (i : ℕ) ≤ (j : ℕ) ∧ (j : ℕ) < p + q - i + (p - 1)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hm, Fin.lt_def]
      omega
    rw [e, e', card_filter_le_val_lt _ _ (by omega), Nat.add_sub_cancel_left]

/-! ### The knots -/

private theorem exists_isGridLink (G : Diagram n) (hn : 0 < n)
    (hG : ∀ i j, G.comp i = G.comp j) :
    ∃ (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (start : Fin 1 → Fin n),
      G.IsGridLink L start := by
  have hstart : Function.Bijective (G.comp ∘ fun _ : Fin 1 => (⟨0, hn⟩ : Fin n)) :=
    ⟨fun a b _ => Subsingleton.elim a b, fun c => ⟨0, by
      obtain ⟨j, rfl⟩ := G.comp_surjective c
      exact hG _ _⟩⟩
  exact ⟨_, _, hstart, isGridCurve_gridLink G _ hstart.1⟩

private theorem exists_closure_torusKnot (p q : ℕ) (hp : 2 ≤ p) (hq : 1 ≤ q)
    (h : Int.gcd (p : ℤ) q = 1) :
    ∃ K₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      Braid.IsClosure (Braid.torusBraid p q) K₀ ∧
        K₀.toSphere.IsotopicB (Knot.torusKnot p q h) := by
  have h' : Int.gcd (q : ℤ) p = 1 := by rwa [Int.gcd_comm]
  obtain ⟨K₀, hK₀, e⟩ := Braid.exists_isClosure_torusBraid p q hp hq h'
  exact ⟨K₀, hK₀, e ▸ Knot.torusKnot_isotopic_swap q p h' h⟩

/-- **`shiftGridMirror p q` presents `T(p, q)`.** -/
theorem presents_shiftGridMirror (hp2 : 2 ≤ p) (h : Int.gcd (p : ℤ) q = 1) :
    (shiftGridMirror p q hp hq).Presents (Knot.torusKnot p q h) := by
  have hcop : Nat.Coprime p q := by simpa [Int.gcd_natCast_natCast] using h
  set G := shiftGridMirror p q hp hq with hGdef
  obtain ⟨L, start, hL⟩ :=
    G.exists_isGridLink (by omega) fun i j => (comp_eq_shiftGrid hcop i j).2
  set W : List (Fin (p - 1) × Bool) := (List.finRange (p - 1)).map fun a => (Fin.rev a, true)
  have hW : W.map (fun l => ((l.1 : ℕ), l.2)) =
      (List.range (p - 1)).map (fun a => (p - 1 - 1 - a, true)) := by
    rw [List.map_map, ← List.map_coe_finRange_eq_range, List.map_map]
    refine List.map_congr_left fun a _ => ?_
    simp only [Function.comp_apply, Fin.val_rev]
    congr 1
    omega
  obtain ⟨C, hC, hLC⟩ := G.exists_isClosedBraid_of_letters
    (braidStrands_shiftGrid (hp := hp) (hq := hq)).2
    (w := (List.replicate q W).flatten) (by
      rw [List.map_flatten, List.map_replicate, hW]
      exact (braidLetters_eq_flatten G _
        (fun i hi => by rw [hGdef, columnLetters_shiftGridMirror, if_pos hi])
        (fun i hi => by rw [hGdef, columnLetters_shiftGridMirror, if_neg (not_lt.2 hi)])).symm) hL
  have hcl : Braid.IsClosure (Braid.dualGarside p ^ q) L := by
    refine ⟨_, C, ?_, hC, hLC.symm⟩
    rw [Braid.ClosedBraid.mk_flatten_replicate, Braid.ClosedBraid.mk_torus_step_word hW]
  obtain ⟨γ, hγ⟩ := isConj_iff.1 (Braid.isConj_torusBraid_dualGarside_zpow p (q : ℤ))
  rw [zpow_natCast] at hγ
  rw [← hγ, Braid.isClosure_conj_iff] at hcl
  obtain ⟨K₀, hK₀, hiso⟩ := exists_closure_torusKnot p q hp2 hq h
  exact ⟨start, L, hL,
    (Knot.Link.equivalent_iff_isotopic.1 (hcl.equivalent hK₀)).toSphere.trans hiso⟩

/-- **`shiftGrid p q` presents `T(p, -q)`.** -/
theorem presents_shiftGrid (hp2 : 2 ≤ p) (h : Int.gcd (p : ℤ) (-q) = 1) :
    (shiftGrid p q hp hq).Presents (Knot.torusKnot p (-q) h) := by
  have h₀ : Int.gcd (p : ℤ) q = 1 := by simpa using h
  have hcop : Nat.Coprime p q := by simpa [Int.gcd_natCast_natCast] using h₀
  set G := shiftGrid p q hp hq with hGdef
  obtain ⟨L, start, hL⟩ :=
    G.exists_isGridLink (by omega) fun i j => (comp_eq_shiftGrid hcop i j).1
  set W : List (Fin (p - 1) × Bool) := (List.finRange (p - 1)).map fun a => (a, true)
  set w := (List.replicate q W).flatten with hw
  have hw' : Braid.BraidGroup.mk p (FreeGroup.mk w) = Braid.torusBraid p q := by
    rw [hw, Braid.ClosedBraid.mk_flatten_replicate, Braid.torusBraid_natCast,
      Braid.BraidGroup.mk_mk_eq_prod, List.map_map]
    rfl
  obtain ⟨C, hC, hLC⟩ := G.exists_isClosedBraid_of_letters
    (braidStrands_shiftGrid (hp := hp) (hq := hq)).1
    (w := w.map fun a => (a.1, !a.2)) (by
      rw [hw, List.map_flatten, List.map_flatten, List.map_replicate, List.map_replicate,
        braidLetters_eq_flatten G ((List.range (p - 1)).map fun a => (a, false))
          (fun i hi => by rw [hGdef, columnLetters_shiftGrid, if_pos hi])
          (fun i hi => by rw [hGdef, columnLetters_shiftGrid, if_neg (not_lt.2 hi)]),
        List.map_map, List.map_map, ← List.map_coe_finRange_eq_range, List.map_map]
      rfl) hL
  obtain ⟨K₀, ⟨w', C', hw'', hC', hiso'⟩, hiso⟩ := exists_closure_torusKnot p q hp2 hq h₀
  obtain ⟨C'', hC'', hiso''⟩ := hC'.exists_isotopic_of_mk_eq (hw''.trans hw'.symm)
  have h1 : L.IsotopicB K₀.mirror :=
    (hLC.trans (Knot.Link.equivalent_iff_isotopic.1 (hC.equivalent hC''.mirror))).trans
      (hiso''.symm.trans hiso').mirror
  exact ⟨start, L, hL,
    h1.toSphere.trans (Knot.mirror_toSphere_isotopic_torusKnot_neg _ _ h₀ h K₀ hiso)⟩

end Diagram

/-- **A class of `T(p, -q)` of level `-(p - 1) (q - 1) / 2`.** -/
theorem exists_hasHatCycle_torusKnot_neg {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (h : Int.gcd (p : ℤ) (-q) = 1) {g : ℤ} (hg : 2 * g = ((p : ℤ) - 1) * ((q : ℤ) - 1)) :
    ∃ (n : ℕ) (G : Diagram n), G.Presents (Knot.torusKnot p (-q) h) ∧
      ∀ i, G.HasHatCycle i (-g) := by
  have hcop : Nat.Coprime p q := by simpa [Int.gcd_natCast_natCast] using h
  exact ⟨_, Diagram.shiftGrid p q (by omega) (by omega), Diagram.presents_shiftGrid hp h,
    Diagram.hasHatCycle_shiftGrid hcop hg⟩

/-- **No class of `T(p, q)` below the level `(p - 1) (q - 1) / 2`.** -/
theorem exists_le_hasHatCycle_torusKnot {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (h : Int.gcd (p : ℤ) q = 1) {g : ℤ} (hg : 2 * g = ((p : ℤ) - 1) * ((q : ℤ) - 1)) :
    ∃ (n : ℕ) (G : Diagram n), G.Presents (Knot.torusKnot p q h) ∧
      ∀ i k, G.HasHatCycle i k → g ≤ k := by
  have hcop : Nat.Coprime p q := by simpa [Int.gcd_natCast_natCast] using h
  exact ⟨_, Diagram.shiftGridMirror p q (by omega) (by omega),
    Diagram.presents_shiftGridMirror hp h,
    fun _ _ hk => Diagram.le_of_hasHatCycle_shiftGridMirror hcop hg hk⟩

end Grid
