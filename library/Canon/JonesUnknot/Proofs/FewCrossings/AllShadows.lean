/-
Checking, shadow by shadow, that the Jones polynomial detects the unknot.
-/
import Canon.JonesUnknot.Proofs.FewCrossings.WordColouring
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Tabulation.Balance
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Tabulation.NormalForm
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Tabulation.ShadowCover
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Tabulation.Transfer

/-!
# Shadows that carry no nontrivial knot with Jones polynomial one

A least word of a knot lies over a balanced planar shadow with a least pairing, prime or not.  A
table settles such a shadow by giving, for each choice of upper strands, moves to fewer crossings
or a colouring in two colours.

* `ConjectureProofs.JonesUnknot.rowTest`: the test of a row of a table.
* `ConjectureProofs.JonesUnknot.crossingNumber_ne_of_jones_eq_one`: what a table says.
-/

open scoped Manifold

noncomputable section

namespace ConjectureProofs.JonesUnknot

open Knot Diagram
open VolumeConjecture.Expansion VolumeConjecture.Expansion.SignedWord
open VolumeConjecture.Expansion.SignedWord.KernelChecker

/-- The least pairings of the positions of `n` crossings with the senses that give balanced and
planar shadows. -/
def allShadows (n : ℕ) : List (List ℕ × List Bool) :=
  ((pairingPrefixes (2 * n) (2 * n)).filter fun p => decide (IsLeastPairing p)).flatMap fun p =>
    ((boolLists n).filter fun t => decide (IsBalanced p t) && decide (IsPlanarShadow p t)).map
      fun t => (p, t)

/-- The list of shadows is complete. -/
theorem mem_allShadows {n : ℕ} {p : List ℕ} {t : List Bool} (hp : IsShadowPairing n p)
    (hl : IsLeastPairing p) (ht : t.length = n) (hb : IsBalanced p t)
    (hplanar : IsPlanarShadow p t) : (p, t) ∈ allShadows n := by
  have hmem := hp.take_mem_pairingPrefixes (k := 2 * n) le_rfl
  rw [List.take_of_length_le hp.1.le] at hmem
  simp only [allShadows, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true,
    decide_eq_true_eq]
  exact ⟨p, ⟨hmem, hl⟩, t, ⟨ht ▸ mem_boolLists t, hb, hplanar⟩, rfl⟩

/-- The test of a complete pairing: its balanced planar shadows are among the keys. -/
def allPairingTest (n : ℕ) (keys : List (List ℕ × List Bool)) (p : List ℕ) : Bool :=
  evalNats p fun p => forceNat (count p) fun m =>
  cond (cond (Nat.ble m 32) (every (fun a => Nat.blt a m) p) false)
    (cond (notLeast p) true
      (every (fun t => cond (balanced p t)
        (cond (planarShadow p t)
          (KernelChecker.any (fun q => cond (sameNats q.1 p) (sameBools q.2 t) false) keys)
          true) true) (boolLists n)))
    false

/-- Whether every shadow whose pairing begins with `acc`, with `k` positions to come, has a key
among `keys`. -/
def allCovers (n : ℕ) (keys : List (List ℕ × List Bool)) (k : ℕ) (acc : List ℕ) : Bool :=
  Nat.rec (motive := fun _ => List ℕ → Bool) (allPairingTest n keys)
    (fun _ r acc => every (fun j => evalNats (snoc acc j) r) (partners (Nat.mul 2 n) acc)) k acc

/-- A tested pairing has all its shadows among the keys. -/
theorem mem_of_allPairingTest {n : ℕ} {keys : List (List ℕ × List Bool)} {p : List ℕ}
    {t : List Bool} (h : allPairingTest n keys p = true) (hl : IsLeastPairing p)
    (ht : t ∈ boolLists n) (hb : IsBalanced p t) (hplanar : IsPlanarShadow p t) :
    (p, t) ∈ keys := by
  simp only [allPairingTest, evalNats_eq, forceNat_eq, count_eq, Bool.cond_false_right,
    Bool.cond_true_left, Bool.and_eq_true, Bool.or_eq_true, every_eq, List.all_eq_true] at h
  obtain ⟨⟨hm, hlt⟩, h | h⟩ := h
  · exact absurd hl (not_isLeastPairing_of_notLeast h)
  rw [Nat.ble_eq] at hm
  have hlt' : ∀ k < p.length, p.getD k 0 < p.length := fun k hk => by
    have := hlt (p.getD k 0) (by simp [List.getD_eq_getElem?_getD, hk])
    rwa [blt_eq_decide, decide_eq_true_eq] at this
  have := h t ht
  rw [balanced_of_isBalanced hb, cond_true, planarShadow_of_isPlanarShadow hm hlt' hplanar,
    cond_true, any_eq, List.any_eq_true] at this
  obtain ⟨⟨p', t'⟩, hq, he⟩ := this
  rw [Bool.and_eq_true, sameNats_iff, sameBools_iff] at he
  obtain ⟨rfl, rfl⟩ := he
  exact hq

/-- **Covered beginnings give all shadows covered.** -/
theorem subset_of_allCovers {n : ℕ} {keys : List (List ℕ × List Bool)} :
    ∀ (k a : ℕ), a + k = 2 * n →
      (∀ acc ∈ pairingPrefixes (2 * n) a, allCovers n keys k acc = true) →
      ∀ s ∈ allShadows n, s ∈ keys
  | 0, a, ha, h, (p, t), hs => by
    simp only [allShadows, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true,
      decide_eq_true_eq, Prod.mk.injEq] at hs
    obtain ⟨p, ⟨hp, hl⟩, t, ⟨ht, hb, hplanar⟩, rfl, rfl⟩ := hs
    exact mem_of_allPairingTest (h p (ha ▸ hp)) hl ht hb hplanar
  | k + 1, a, ha, h, s, hs => by
    refine subset_of_allCovers k (a + 1) (by omega) (fun acc hacc => ?_) s hs
    simp only [pairingPrefixes, List.mem_flatMap, List.mem_map] at hacc
    obtain ⟨acc₀, h₀, j, hj, rfl⟩ := hacc
    have h' : every (fun j => evalNats (snoc acc₀ j) (allCovers n keys k))
        (partners (2 * n) acc₀) = true := h acc₀ h₀
    rw [every_eq, List.all_eq_true, partners_eq] at h'
    simpa [evalNats_eq, snoc_eq] using h' j hj

/-- One row of a table: a shadow, colourings modulo a number for some choices of upper strands
and chains of moves for others, each choice given by its binary number. -/
abbrev Row :=
  (List ℕ × List Bool) × List (ℕ × ℕ × List ℕ) × List (ℕ × List Move)

/-- The binary number of a list of truth values, the first of them the last digit. -/
def binaryNumber (o : List Bool) : ℕ :=
  List.rec 0 (fun b _ r => Nat.add (bit b) (Nat.mul 2 r)) o

/-- What a row gives for a number, or `none` of it, by the recursor. -/
def entryOf {α : Type} (none : α) (l : List (ℕ × α)) (j : ℕ) : α :=
  List.rec none (fun e _ r => cond (Nat.beq j e.1) e.2 r) l

/-- Whether a word has fewer than `n` crossings, in the form for the kernel. -/
def smaller (n : ℕ) (V : SignedWord) : Bool := Nat.blt (count V.signs) n

/-- **The test of a row.** -/
def rowTest (n : ℕ) (row : Row) : Bool :=
  every (fun o => evalWord (shadowWord row.1.1 row.1.2 o) fun W =>
    cond (bigonTest W (smaller n)) true
      (forceNat (binaryNumber o) fun j =>
        cond (colourTest (entryOf (0, []) row.2.1 j).1 (entryOf (0, []) row.2.1 j).2 W) true
          (chainTest (entryOf [] row.2.2 j) W (smaller n)))) (boolLists n)

/-- An accepted row leaves a chain to fewer crossings or a colouring. -/
theorem chain_or_colourTest_of_rowTest {n : ℕ} {row : Row} (h : rowTest n row = true)
    {o : List Bool} (ho : o.length = n) :
    (∃ ms V, chainEnd? (ofShadow row.1.1 row.1.2 o) ms = some V ∧ V.size < n) ∨
      ∃ q c, colourTest q c (ofShadow row.1.1 row.1.2 o) = true := by
  rw [rowTest, every_eq, List.all_eq_true] at h
  have h := h o (ho ▸ mem_boolLists o)
  simp only [evalWord_eq, shadowWord_eq, forceNat_eq, Bool.cond_true_left, Bool.or_eq_true] at h
  have key : ∀ {V : SignedWord}, smaller n V = true → V.size < n := fun {V} hk => by
    rwa [smaller, blt_eq_decide, decide_eq_true_eq, count_eq] at hk
  rcases h with h | h | h
  · obtain ⟨ms, V, hV, hk⟩ := exists_chainEnd?_of_bigonTest h
    exact .inl ⟨ms, V, hV, key hk⟩
  · exact .inr ⟨_, _, h⟩
  · obtain ⟨V, hV, hk⟩ := exists_chainEnd?_of_chainTest _ _ _ h
    exact .inl ⟨_, V, hV, key hk⟩

/-- **A table rules a crossing number out.** If a table settles all shadows with `n` crossings,
no knot with crossing number `n` has a diagram with Jones polynomial `1`. -/
theorem crossingNumber_ne_of_jones_eq_one {n : ℕ} {table : List Row} (hn0 : 0 < n)
    (hall : ∀ s ∈ allShadows n, s ∈ table.map Prod.fst)
    (hrows : ∀ row ∈ table, rowTest n row = true)
    {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {K₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (h₀ : K₀.toSphere.IsotopicB K)
    {P : PD} {o : P.Orientation} (hP : P.IsDiagramOf o K₀) (hV : LinkPoly.jones P o = 1) :
    crossingNumber K₀ ≠ n := by
  intro hn
  obtain ⟨p, t, u, hp, hl, ht, hu, hcode⟩ := exists_ofShadow_isCodeOf h₀ hn
  have hpair := hp.isPairing.pairing_ofShadow ht hu
  have hsenses := hp.isPairing.senses_ofShadow ht hu
  have hsize : (ofShadow p t u).size = n := by simp [size, ofShadow, ht, hu]
  obtain ⟨hv, M, hM, hor⟩ := hcode
  have hplanar : IsPlanarShadow p t := by
    have := (isPlanar_diagram_iff hv (hsize ▸ hn0)).1 hM.isPlanar
    rwa [hpair, hsenses] at this
  have hcode : (ofShadow p t u).IsCodeOf K := ⟨hv, M, hM, hor⟩
  have hbal : IsBalanced p t := by
    have := hcode.isBalanced
    rwa [hpair, hsenses] at this
  obtain ⟨row, hrow, hfst⟩ := List.mem_map.1 (hall _ (mem_allShadows hp hl ht hbal hplanar))
  have hrow := chain_or_colourTest_of_rowTest (hrows row hrow) hu
  rw [hfst] at hrow
  rcases hrow with ⟨ms, V, hW, hlt⟩ | ⟨q, c, hc⟩
  · have hVK : V.IsCodeOf K :=
      hcode.of_chainEnd? ⟨hv, Or.inr (by rwa [hpair, hsenses])⟩ hW
    have := hVK.crossingNumber_le h₀
    omega
  · exact jones_ne_one_of_colourTest hcode h₀ hc hP hV

end ConjectureProofs.JonesUnknot
