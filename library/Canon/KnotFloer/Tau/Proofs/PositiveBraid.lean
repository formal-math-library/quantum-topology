/-
The grid invariant τ of the closures of positive braid words.
-/
import Canon.KnotFloer.GridTau
import Canon.KnotFloer.Tau.Proofs.TauTorus
import Canon.Lemmas.GridConcordance.Braid.CoxeterConjugate
import Canon.Lemmas.GridConcordance.Braid.Genus
import Canon.Lemmas.GridConcordance.Hat.UnknotTwoPresents

/-!
# The invariant `τ` of closures of positive braid words

Let the closure of a positive word `w` of `c` letters on `s` strands be a knot and let
`2 g = c - s + 1`.  Every generator occurs in `w`, so deleting repetitions leaves a word with
closure the unknot, and `τ ≤ g`.  For a large `p` prime to `s` the `p`-th power of the product of
all generators contains `w` as a sublist; its closure is `T(p, s)`, and the same bound gives
`g ≤ τ`.

## Main results

* `GridConcordance.isGridTau_of_isClosedBraid_positive`: `τ = g`.
-/

open scoped Manifold
open Grid Grid.Diagram

namespace GridConcordance

variable {s : ℕ}

/-- A word whose closure is a knot contains every generator or its inverse. -/
theorem exists_mem_of_isClosedBraid {w : List (Fin (s - 1) × Bool)}
    {C : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (hC : Braid.IsClosedBraid w C)
    (i : Fin (s - 1)) : ∃ b, (i, b) ∈ w := by
  by_contra! h
  obtain ⟨f, hf, -⟩ := hC
  have key : ∀ x, ((Braid.strandPerm w x : ℕ) ≤ i ↔ (x : ℕ) ≤ i) := by
    clear hf
    induction w with
    | nil => simp
    | cons a u ih =>
      intro x
      have ha : (a.1 : ℕ) ≠ i := fun e => h a.2 (by
        rw [← Fin.ext e]
        exact List.mem_cons_self ..)
      rw [Braid.strandPerm_cons, Equiv.Perm.mul_apply,
        ih fun b hb => h b (List.mem_cons_of_mem _ hb)]
      simp only [Braid.BraidGroup.adjSwap, Equiv.swap_apply_def]
      split_ifs with h1 h2 <;> simp_all only [Fin.ext_iff] <;> omega
  have hinv : ∀ x y, (Braid.strandPerm w).SameCycle x y → ((x : ℕ) ≤ i ↔ (y : ℕ) ≤ i) := by
    intro x y hxy
    obtain ⟨k, -, rfl⟩ := hxy.exists_pow_eq'
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, key]
      exact ih ⟨k, by simp⟩
  obtain ⟨a, ha, -⟩ := hf ⟨i, by omega⟩
  obtain ⟨b, hb, -⟩ := hf ⟨i + 1, by omega⟩
  rw [Subsingleton.elim b a] at hb
  have := hinv _ _ (ha.symm.trans hb)
  simp at this

/-- The product of all generators, each once in any order, closes to the unknot. -/
theorem exists_isClosedBraid_unknot_of_perm (hs : 0 < s) {u : List (Fin (s - 1))}
    (hu : u.Perm (List.finRange (s - 1))) :
    ∃ C : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      Braid.IsClosedBraid (u.map fun i => (i, true)) C ∧
        C.toSphere.IsotopicB Knot.unknot.toSphere := by
  obtain rfl | hs2 : s = 1 ∨ 2 ≤ s := by omega
  · obtain rfl : u = [] := List.perm_nil.1 (hu.trans (.of_eq List.finRange_zero))
    exact ⟨Knot.unknot, Braid.ClosedBraid.isClosedBraid_nil_unknot, Knot.Link.IsotopicB.refl _⟩
  obtain ⟨C, hC, hCT⟩ := exists_isClosedBraid_torusKnot le_rfl hs2
    (show Int.gcd ((1 : ℕ) : ℤ) s = 1 by simp)
  simp only [List.replicate_one, List.flatten_singleton] at hC
  set g : ℕ → Braid.BraidGroup s :=
    fun j => if h : j < s - 1 then Braid.BraidGroup.σ ⟨j, h⟩ else 1 with hg
  have hmap : ∀ l : List (Fin (s - 1)),
      Braid.BraidGroup.mk s (FreeGroup.mk (l.map fun i => (i, true))) =
        ((l.map Fin.val).map g).prod := fun l => by
    rw [Braid.mk_map_true_eq_prod, List.map_map]
    exact congrArg List.prod (List.map_congr_left fun i _ => by
      simp only [Function.comp_apply, hg, dif_pos i.isLt])
  have hcomm : ∀ i j, i + 2 ≤ j → j < s - 1 → Commute (g i) (g j) := fun i j hij hj => by
    simp only [hg]
    rw [dif_pos hj, dif_pos (show i < s - 1 by omega)]
    exact Braid.BraidGroup.σ_comm hij
  have hc := isConj_prod_of_perm_range hcomm
    ((hu.map Fin.val).trans (.of_eq (by simp)))
  rw [← hmap u, ← List.map_coe_finRange_eq_range, ← hmap (List.finRange (s - 1))] at hc
  obtain ⟨γ, hγ⟩ := isConj_iff.1 hc
  have hcl := (Braid.isClosure_conj_iff γ).1
    (hγ.symm ▸ Braid.ClosedBraid.isClosure_of_isClosedBraid hC)
  obtain ⟨C', hC', hiso⟩ := exists_isClosedBraid_of_isClosure hcl
  exact ⟨C', hC', (hiso.toSphere.trans hCT).trans
    (Knot.torusKnot_isotopic_unknot_of_dvd _ _ _ (Or.inl (one_dvd _)))⟩

/-- The generators, each at the place of an occurrence in a positive word with closure a knot. -/
theorem dedup_perm_finRange {w : List (Fin (s - 1))}
    {C : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hC : Braid.IsClosedBraid (w.map fun i => (i, true)) C) :
    w.dedup.Perm (List.finRange (s - 1)) :=
  (List.perm_ext_iff_of_nodup w.nodup_dedup (List.nodup_finRange _)).2 fun i => by
    obtain ⟨b, hb⟩ := exists_mem_of_isClosedBraid hC i
    obtain ⟨j, hj, hij⟩ := List.mem_map.1 hb
    simp only [Prod.mk.injEq] at hij
    simp [← hij.1, hj]

/-- A list of at most `k` members of `L` is a sublist of `k` copies of `L` in a row. -/
theorem sublist_flatten_replicate {α : Type*} {L l : List α} (hl : ∀ x ∈ l, x ∈ L) :
    ∀ {k : ℕ}, l.length ≤ k → l.Sublist (List.replicate k L).flatten := by
  induction l with
  | nil => exact fun _ => List.nil_sublist _
  | cons x l ih =>
    rintro (_ | k) hk
    · simp at hk
    · rw [List.replicate_succ, List.flatten_cons, ← List.singleton_append]
      exact (List.singleton_sublist.2 (hl x (List.mem_cons_self ..))).append
        (ih (fun y hy => hl y (List.mem_cons_of_mem _ hy)) (by simpa using hk))

/-- The diagrams of the closure of a positive word have a class at the level `g` and none below,
for `2 g = c - s + 1`. -/
theorem hasHatCycle_positiveWord {w : List (Fin (s - 1))}
    {C : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hC : Braid.IsClosedBraid (w.map fun i => (i, true)) C)
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hCK : C.toSphere.IsotopicB K) {g : ℤ} (hg : 2 * g = (w.length : ℤ) - s + 1)
    {m : ℕ} {G : Grid.Diagram (m + 2)} (hG : G.Presents K) (i : Fin (m + 2)) :
    G.HasHatCycle i g ∧ ∀ a, G.HasHatCycle i a → g ≤ a := by
  have hs : 0 < s := by
    obtain ⟨f, -⟩ := hC
    exact Fin.pos (f 0)
  obtain ⟨hv, hGv⟩ := hG.drawsWord hC hCK
  have hp := dedup_perm_finRange hC
  have hlen : w.dedup.length = s - 1 := hp.length_eq.trans List.length_finRange
  -- the upper bound, from the unknot
  obtain ⟨U, hU, hUK⟩ := exists_isClosedBraid_unknot_of_perm hs hp
  obtain ⟨hu, hU₂u⟩ := presents_unknotTwo.drawsWord hU hUK
  have hup := hasHatCycle_of_sublist presents_unknotTwo.comp_eq hG.comp_eq
    ((w.dedup_sublist).map fun i => (i, true)) (k := g)
    (by simp only [List.length_map, hlen]; omega) hu hv hU₂u hGv 0 i
  refine ⟨by simpa using (hup 0).1 (unknotTwo_hasHatCycle_zero 0), fun a ha => ?_⟩
  obtain rfl | hs2 : s = 1 ∨ 2 ≤ s := by omega
  · have h0 : w.length = 0 := by
      match w with
      | [] => rfl
      | x :: _ => exact x.elim0
    have := (hasHatCycle_unknotTwo_iff 0 (a + g)).1 ((hup a).2 ha)
    omega
  -- the lower bound, from a torus knot
  have hc : 1 ≤ w.length := by
    have := w.dedup_sublist.length_le
    omega
  obtain ⟨p, hp2, hpc, hgcd, hp'⟩ : ∃ p : ℕ,
      2 ≤ p ∧ w.length ≤ p ∧ Int.gcd (p : ℤ) s = 1 ∧
        ∃ t : ℕ, p = 1 + s * t := by
    refine ⟨1 + s * w.length, ?_, ?_, ?_, _, rfl⟩
    · have : 1 * 1 ≤ s * w.length := Nat.mul_le_mul hs hc
      omega
    · have : 1 * w.length ≤ s * w.length := Nat.mul_le_mul_right _ hs
      omega
    · rw [Int.gcd_natCast_natCast]
      simp
  obtain ⟨D, hD, hDT⟩ := exists_isClosedBraid_torusKnot (p := p) (by omega) hs2 hgcd
  have hsub := sublist_flatten_replicate (L := (List.finRange (s - 1)).map fun i => (i, true))
    (l := w.map fun i => (i, true))
    (fun x hx => by obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx; simp) (k := p) (by simpa using hpc)
  have hlenT : ((List.replicate p
      ((List.finRange (s - 1)).map fun i => (i, true))).flatten.length : ℤ) =
      (p : ℤ) * ((s : ℤ) - 1) := by
    simp [Nat.cast_sub (show 1 ≤ s by omega)]
  have htop : Even (((p : ℤ) - 1) * ((s : ℤ) - 1)) := by
    obtain ⟨t, rfl⟩ := hp'
    rw [show (((1 + s * t : ℕ) : ℤ) - 1) * ((s : ℤ) - 1) = t * ((s : ℤ) * (s - 1)) by
      push_cast; ring]
    exact (Int.even_mul_pred_self _).mul_left _
  obtain ⟨gT, hgT⟩ := htop
  obtain ⟨n, GT, hGT, hlow⟩ := exists_le_hasHatCycle_torusKnot hp2 hs2 hgcd (g := gT) (by omega)
  obtain ⟨m', rfl⟩ := hGT.exists_add_two
  obtain ⟨ht, hGTt⟩ := hGT.drawsWord hD hDT
  have hdown := hasHatCycle_of_sublist hG.comp_eq hGT.comp_eq hsub (k := gT - g)
    (by rw [hlenT, List.length_map]; linarith) hv ht hGv hGTt i 0 a
  have := hlow 0 _ (hdown.1 ha)
  omega

/-- **`τ` of the closure of a positive braid word.**  If the knot `K` is the closure of a word of
`c` generators on `s` strands and `2 g = c - s + 1`, then `τ(K) = g`. -/
theorem isGridTau_of_isClosedBraid_positive {w : List (Fin (s - 1))}
    {C : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hC : Braid.IsClosedBraid (w.map fun i => (i, true)) C)
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hCK : C.toSphere.IsotopicB K) {g : ℤ} (hg : 2 * g = (w.length : ℤ) - s + 1) :
    KnotFloer.IsGridTau K g := by
  obtain ⟨n, G, -, hG⟩ := Grid.Diagram.exists_presents_of_smooth le_rfl K
  refine ⟨⟨n, G, hG⟩, fun n' G' hG' => ?_⟩
  obtain ⟨m, rfl⟩ := hG'.exists_add_two
  obtain ⟨h1, h2⟩ := hasHatCycle_positiveWord hC hCK hg hG' 0
  exact (G'.isHatTau_iff_hasHatCycle g).2 ⟨h1, fun h => by have := h2 _ h; omega⟩

end GridConcordance
