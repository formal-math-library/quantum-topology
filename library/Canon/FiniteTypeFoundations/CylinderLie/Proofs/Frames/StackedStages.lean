/-
The arcs shared by two stacked plats.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Frames.IdentityWord
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Frames.PassWord
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Frames.Stages

/-!
# Stacked stages

Between the clasps of a lower plat and those of an upper one lie the arcs which the two share, the
last lowest.  They are taken away one by one, the last first.

## Main definitions

* `FiniteTypeFoundations.Stage`: the clasps about one shared arc.
* `FiniteTypeFoundations.stagesLower`, `stagesUpper`, `stagesStacked`: their lists.

## Main results

* `FiniteTypeFoundations.sameClasses_stages`.
-/

open TangleB TangleB.RibbonCat
open Autonomous.WordCat (Slab IsPath)
open Kontsevich.Plat (WordEq)

noncomputable section

namespace FiniteTypeFoundations

/-- The clasps about a shared arc: some among the strands on its left, those of its lower leg, the
strands on its right selected by its upper leg, and some among those on its right. -/
structure Stage where
  /-- The clasps among the strands on the left. -/
  below : List (ℕ × ℕ)
  /-- The strands on the left clasped with the arc. -/
  into : List ℕ
  /-- The strands on the right, those clasped with the arc marked. -/
  through : List (Bool × Bool)
  /-- The clasps among the strands on the right. -/
  above : List (ℕ × ℕ)

/-- The clasps of the stage lie on the strands `A` on the left and `M` on the right. -/
def Stage.IsOn (s : Stage) (A M : List Bool) : Prop :=
  (∀ pq ∈ s.below, pq.1 < pq.2 ∧ pq.2 < A.length) ∧ (∀ p ∈ s.into, p < A.length) ∧
    s.through.map Prod.snd = M ∧ ∀ pq ∈ s.above, pq.1 < pq.2 ∧ pq.2 < M.length

/-- The lower clasps of `k` stages with `n` strands on the left. -/
def stagesLower (n k : ℕ) (s : ℕ → Stage) : List (ℕ × ℕ) :=
  (List.range k).reverse.flatMap fun i =>
    (s i).below ++ (s i).into.map fun p => (p, n + 2 * i)

/-- The upper clasps of `k` stages with `n` strands on the left. -/
def stagesUpper (n k : ℕ) (s : ℕ → Stage) : List (ℕ × ℕ) :=
  (List.range k).reverse.flatMap fun i =>
    ((selPos (s i).through).map fun j => (n + 2 * i + 1, n + 2 * k + j)) ++
      (s i).above.map fun pq => (pq.1 + (n + 2 * k), pq.2 + (n + 2 * k))

/-- The clasps which the stages come to. -/
def stagesStacked (n k : ℕ) (s : ℕ → Stage) : List (ℕ × ℕ) :=
  (List.range k).reverse.flatMap fun i =>
    (s i).below ++
      ((s i).into.flatMap fun p => (selPos (s i).through).map fun j => (p, n + j)) ++
        (s i).above.map fun pq => (pq.1 + n, pq.2 + n)

variable {A M : List Bool} {s : ℕ → Stage}

/-- The lower clasps lie on the left strands and the arcs. -/
theorem lt_of_mem_stagesLower {k : ℕ} (hs : ∀ i < k, (s i).IsOn A M) :
    ∀ pq ∈ stagesLower A.length k s, pq.1 < pq.2 ∧ pq.2 < A.length + 2 * k := by
  intro pq h
  simp only [stagesLower, List.mem_flatMap, List.mem_reverse, List.mem_range, List.mem_append,
    List.mem_map] at h
  obtain ⟨i, hi, h | ⟨p, hp, rfl⟩⟩ := h
  · have := (hs i hi).1 pq h; omega
  · have := (hs i hi).2.1 p hp
    simp
    omega

/-- The upper clasps lie on the arcs and the right strands. -/
theorem lt_of_mem_stagesUpper {k : ℕ} (hs : ∀ i < k, (s i).IsOn A M) :
    ∀ pq ∈ stagesUpper A.length k s, pq.1 < pq.2 ∧ pq.2 < A.length + 2 * k + M.length := by
  intro pq h
  simp only [stagesUpper, List.mem_flatMap, List.mem_reverse, List.mem_range, List.mem_append,
    List.mem_map] at h
  obtain ⟨i, hi, ⟨j, hj, rfl⟩ | ⟨x, hx, rfl⟩⟩ := h
  · have h₁ := lt_of_mem_selPos _ j hj
    have h₂ : (s i).through.length = M.length := by rw [← (hs i hi).2.2.1, List.length_map]
    simp
    omega
  · have := (hs i hi).2.2.2 x hx
    simp
    omega

/-- The stacked clasps lie on the strands. -/
theorem lt_of_mem_stagesStacked {k : ℕ} (hs : ∀ i < k, (s i).IsOn A M) :
    ∀ pq ∈ stagesStacked A.length k s, pq.1 < pq.2 ∧ pq.2 < A.length + M.length := by
  intro pq h
  simp only [stagesStacked, List.mem_flatMap, List.mem_reverse, List.mem_range, List.mem_append,
    List.mem_map] at h
  obtain ⟨i, hi, (h | ⟨p, hp, j, hj, rfl⟩) | ⟨x, hx, rfl⟩⟩ := h
  · have := (hs i hi).1 pq h; omega
  · have := (hs i hi).2.1 p hp
    have h₁ := lt_of_mem_selPos _ j hj
    have h₂ : (s i).through.length = M.length := by rw [← (hs i hi).2.2.1, List.length_map]
    simp
    omega
  · have := (hs i hi).2.2.2 x hx
    simp
    omega

/-- The upper clasps of one more stage. -/
theorem stagesUpper_succ (n k : ℕ) :
    stagesUpper n (k + 1) s =
      ((selPos (s k).through).map fun j => (n + 2 * k + 1, n + 2 * k + 2 + j)) ++
        ((((s k).above.map fun pq => (pq.1 + (n + 2 * k), pq.2 + (n + 2 * k))) ++
          stagesUpper n k s).map (raisePair (n + 2 * k) 2)) := by
  simp only [stagesUpper, List.range_succ, List.reverse_append, List.reverse_singleton,
    List.singleton_append, List.flatMap_cons, List.map_append, List.map_flatMap, List.map_map,
    List.append_assoc]
  refine congrArg₂ _ (List.map_congr_left fun j _ => by
    simp [Nat.mul_add, Nat.add_assoc]) (congrArg₂ _ (List.map_congr_left fun x _ => ?_)
      (List.flatMap_congr fun i hi => ?_))
  · simp [raisePair, Nat.mul_add, Nat.add_assoc]
  · rw [List.mem_reverse, List.mem_range] at hi
    refine congrArg₂ _ (List.map_congr_left fun j _ => ?_) (List.map_congr_left fun x _ => ?_)
    · simp [raisePair, show n + 2 * i + 1 < n + 2 * k by omega]
      omega
    · simp [raisePair, Nat.mul_add, Nat.add_assoc]

/-- No strand in between moves no pair. -/
theorem map_raisePair_zero (N : ℕ) (ps : List (ℕ × ℕ)) : ps.map (raisePair N 0) = ps :=
  List.map_id'' (fun pq => by simp [raisePair]) ps

/-- Clasps below a position are not moved. -/
theorem map_raisePair_of_lt {N d : ℕ} {ps : List (ℕ × ℕ)}
    (h : ∀ pq ∈ ps, pq.1 < pq.2 ∧ pq.2 < N) : ps.map (raisePair N d) = ps := by
  conv_rhs => rw [← List.map_id' ps]
  refine List.map_congr_left fun pq hpq => ?_
  have := h pq hpq
  simp [raisePair, show pq.1 < N by omega, this.2]

/-- The slabs on the arcs between the strands. -/
private abbrev between (A M : List Bool) (W : List (Slab RibbonCat.sig)) :
    List (Slab RibbonCat.sig) :=
  (W.map (Slab.addRight M)).map (Slab.addLeft A)

private theorem isPath_between (A M : List Bool) {X Y : List Bool}
    {W : List (Slab RibbonCat.sig)} (h : IsPath X W Y) :
    IsPath (A ++ X ++ M) (between A M W) (A ++ Y ++ M) := by
  simpa using (h.addRight (S := RibbonCat.sig) M).addLeft (S := RibbonCat.sig) A

/-- **Shared arcs, taken away.** -/
theorem sameClasses_stages : ∀ k, (∀ i < k, (s i).IsOn A M) →
    SameClasses (A ++ M) (A ++ M)
      (((cupSlabs k).map (Slab.addRight M)).map (Slab.addLeft A) ++
        crossingSlabs (claspsWord (stagesLower A.length k s)) (A ++ pairSigns k ++ M) ++
        ((claspSlabs k).map (Slab.addRight M)).map (Slab.addLeft A) ++
        crossingSlabs (claspsWord (stagesUpper A.length k s)) (A ++ pairSigns k ++ M) ++
        ((leftCapSlabs k).map (Slab.addRight M)).map (Slab.addLeft A))
      (crossingSlabs (claspsWord (stagesStacked A.length k s)) (A ++ M))
  | 0, _ => .refl (rfl : IsPath (S := RibbonCat.sig) (A ++ M) [] (A ++ M))
  | k + 1, hs => by
    have hk : ∀ i < k, (s i).IsOn A M := fun i hi => hs i (by omega)
    obtain ⟨hU, hF, hL, hV⟩ := hs k (by omega)
    have ih := sameClasses_stages k hk
    set A' := A ++ pairSigns k with hA'
    have lA' : A'.length = A.length + 2 * k := by simp [A', length_pairSigns]
    set sel := selPos (s k).through with hsel
    have hsel' : ∀ j ∈ sel, j < M.length := fun j hj => by
      have := lt_of_mem_selPos _ j hj
      rwa [← hL, List.length_map]
    set S := A ++ M
    set S' := A' ++ M
    set B := A' ++ [true, false] ++ M
    set mid := (s k).below ++ ((s k).into.flatMap fun p => sel.map fun j => (p, A.length + j)) ++
      (s k).above.map fun pq => (pq.1 + A.length, pq.2 + A.length) with hmid
    set Fk := (s k).into.map fun p => (p, A'.length) with hFk
    set selk := sel.map fun j => (A'.length + 1, A'.length + 2 + j) with hselk
    set expd := (s k).into.flatMap fun p => sel.map fun j => (p, A'.length + j) with hexpd
    set up := (s k).above.map fun pq => (pq.1 + A'.length, pq.2 + A'.length) with hup
    set lo := stagesLower A.length k s
    set hi := stagesUpper A.length k s
    -- the lists lie on their strands
    have bU : ∀ {n}, A.length ≤ n → ∀ pq ∈ (s k).below, pq.1 < pq.2 ∧ pq.2 < n :=
      fun hn pq h => ⟨(hU pq h).1, (hU pq h).2.trans_le hn⟩
    have bmid : ∀ pq ∈ mid, pq.1 < pq.2 ∧ pq.2 < A.length + M.length := by
      intro pq h
      simp only [mid, List.mem_append, List.mem_flatMap, List.mem_map] at h
      rcases h with (h | ⟨p, hp, j, hj, rfl⟩) | ⟨x, hx, rfl⟩
      · have := hU pq h; omega
      · have := hF p hp; have := hsel' j hj; simp; omega
      · have := hV x hx; simp; omega
    have bFk : ∀ pq ∈ Fk, pq.1 < pq.2 ∧ pq.2 < A'.length + 1 := by
      intro pq h
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
      have := hF p hp
      simp
      omega
    have bFk' : ∀ pq ∈ Fk, pq.1 < pq.2 ∧ pq.2 < B.length := fun pq h => by
      have := bFk pq h; simp [B]; omega
    have bselk : ∀ pq ∈ selk, pq.1 < pq.2 ∧ pq.2 < B.length := by
      intro pq h
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 h
      have := hsel' j hj
      simp [B]
      omega
    have bexpd : ∀ pq ∈ expd, pq.1 < pq.2 ∧ pq.2 < S'.length := by
      intro pq h
      simp only [expd, List.mem_flatMap, List.mem_map] at h
      obtain ⟨p, hp, j, hj, rfl⟩ := h
      have := hF p hp; have := hsel' j hj
      simp [S']
      omega
    have bup : ∀ pq ∈ up, pq.1 < pq.2 ∧ pq.2 < S'.length := by
      intro pq h
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
      have := hV x hx
      simp [S']
      omega
    have blo : ∀ pq ∈ lo, pq.1 < pq.2 ∧ pq.2 < A'.length := fun pq h => by
      have := lt_of_mem_stagesLower hk pq h; omega
    have bhi : ∀ pq ∈ hi, pq.1 < pq.2 ∧ pq.2 < A'.length + M.length := fun pq h => by
      have := lt_of_mem_stagesUpper hk pq h; omega
    have buphi : ∀ pq ∈ up ++ hi, pq.1 < pq.2 ∧ pq.2 < A'.length + M.length := fun pq h =>
      (List.mem_append.1 h).elim (fun h => by simpa [S'] using bup pq h) (bhi pq)
    -- the pieces
    let X : List (ℕ × ℕ) → List Bool → List (Slab RibbonCat.sig) :=
      fun ps N => crossingSlabs (claspsWord ps) N
    let cupsK := between A M (cupSlabs k)
    let cup : List (Slab RibbonCat.sig) := [⟨A', .cup true, M⟩]
    let cap : List (Slab RibbonCat.sig) := [⟨A', .cap false, M⟩]
    let T₁ := between A' M (claspSlabs 1)
    let clK := between A ([true, false] ++ M) (claspSlabs k)
    let clK' := between A M (claspSlabs k)
    let capsK := between A M (leftCapSlabs k)
    -- their types
    have hP : pairSigns 1 = [true, false] := rfl
    have pcup1 : IsPath (S := RibbonCat.sig) [] [⟨[], .cup true, []⟩] [true, false] := ⟨rfl, rfl⟩
    have pcap1 : IsPath (S := RibbonCat.sig) [true, false] [⟨[], .cap false, []⟩] [] := ⟨rfl, rfl⟩
    have pcups : IsPath S cupsK S' := by
      simpa [S, S', A', cupsK] using isPath_between A M (isPath_cupSlabs k)
    have pcaps : IsPath S' capsK S := by
      simpa [S, S', A', capsK] using isPath_between A M (isPath_leftCapSlabs k)
    have ecup : between A' M [⟨[], .cup true, []⟩] = cup := by
      simp [between, cup, Slab.addLeft, Slab.addRight]
    have ecap : between A' M [⟨[], .cap false, []⟩] = cap := by
      simp [between, cap, Slab.addLeft, Slab.addRight]
    have pcup : IsPath S' cup B := by
      simpa [S', B, ← ecup] using isPath_between A' M pcup1
    have pcap : IsPath B cap S' := by
      simpa [S', B, ← ecap] using isPath_between A' M pcap1
    have pT₁ : IsPath B T₁ B := isPath_between A' M isPath_claspSlabs_one
    have pclK : IsPath B clK B := by
      simpa [B, A', clK] using isPath_between A ([true, false] ++ M) (isPath_claspSlabs k)
    have pclK' : IsPath S' clK' S' := by
      simpa [S', A', clK'] using isPath_between A M (isPath_claspSlabs k)
    have bB : ∀ {ps : List (ℕ × ℕ)}, (∀ pq ∈ ps, pq.1 < pq.2 ∧ pq.2 < A'.length + M.length + 2) →
        IsPath B (X ps B) B := fun h => isPath_claspsWord fun pq hp => by
      have := h pq hp; simp [B]; omega
    have bS' : ∀ {ps : List (ℕ × ℕ)}, (∀ pq ∈ ps, pq.1 < pq.2 ∧ pq.2 < A'.length + M.length) →
        IsPath S' (X ps S') S' := fun h => isPath_claspsWord fun pq hp => by
      have := h pq hp; simp [S']; omega
    have pU : IsPath S' (X (s k).below S') S' := bS' fun pq h => bU (by omega) pq h
    have pFk : IsPath B (X Fk B) B := isPath_claspsWord bFk'
    have pselk : IsPath B (X selk B) B := isPath_claspsWord bselk
    have ploB : IsPath B (X lo B) B := bB fun pq h => by have := blo pq h; omega
    have plo : IsPath S' (X lo S') S' := bS' fun pq h => by have := blo pq h; omega
    have pexpd : IsPath S' (X expd S') S' := isPath_claspsWord bexpd
    have pup : IsPath S' (X up S') S' := isPath_claspsWord bup
    have phi : IsPath S' (X hi S') S' := bS' bhi
    -- the clasps of the last arc and the rest, in the order of the words
    have hlo : stagesLower A.length (k + 1) s = (s k).below ++ Fk ++ lo := by
      simp [stagesLower, lo, Fk, lA', List.range_succ]
    have hhi : stagesUpper A.length (k + 1) s =
        selk ++ (up ++ hi).map (raisePair A'.length 2) := by
      rw [stagesUpper_succ A.length k]
      simp [selk, up, hi, lA', sel]
    have hst : stagesStacked A.length (k + 1) s = mid ++ stagesStacked A.length k s := by
      simp [stagesStacked, mid, sel, List.range_succ]
    have eB : A ++ pairSigns (k + 1) ++ M = B := by
      simp [B, A', pairSigns_add, hP]
    have ecl : between A M (claspSlabs (k + 1)) = T₁ ++ clK := by
      simp [between, claspSlabs_add, T₁, clK, A', List.map_map, Function.comp_def, Slab.addLeft,
        Slab.addRight, hP, List.append_assoc]
    have ecups : between A M (cupSlabs (k + 1)) = cupsK ++ cup := by
      rw [cupSlabs_add]
      simp [between, cupsK, cup, A', cupSlabs, List.map_map, Function.comp_def, Slab.addLeft,
        Slab.addRight, show pairSigns 0 = [] from rfl]
    have e₀ : WordEq B S (between A M (leftCapSlabs (k + 1))) (cap ++ capsK) := by
      rw [leftCapSlabs_succ]
      have h := ((WordEq.exchange (isPath_leftCapSlabs k) (isPath_leftCapSlabs 1)).addRight
        M).addLeft A
      simpa [between, cap, capsK, B, S, A', hP, leftCapSlabs, List.map_map, Function.comp_def,
        Slab.addLeft, Slab.addRight, List.append_assoc, show pairSigns 0 = [] from rfl] using h
    -- the cap of the arc goes down, its cup up
    have e₁ : WordEq B S' (X ((up ++ hi).map (raisePair A'.length 2)) B ++ cap)
        (cap ++ X up S' ++ X hi S') := by
      have h := wordEq_claspsWord_pass pcap1 A' M (up ++ hi) buphi
      simp only [X, List.append_assoc]
      rw [← crossingSlabs_claspsWord_append bup]
      simpa [cap, X, B, S', map_raisePair_zero, Slab.addLeft, Slab.addRight] using h
    have e₂ : WordEq S' B (cup ++ X (s k).below B) (X (s k).below S' ++ cup) := by
      have h := wordEq_claspsWord_pass pcup1 A' M (s k).below fun pq hp => bU (by omega) pq hp
      have e : (s k).below.map (raisePair A'.length 2) = (s k).below :=
        map_raisePair_of_lt fun pq hp => bU (by omega) pq hp
      simpa [cup, X, B, S', map_raisePair_zero, Slab.addLeft, Slab.addRight, e] using h.symm
    -- what lies on the left passes the stage
    have elo : ∀ N, X lo (A' ++ N) = (X lo A').map (Slab.addRight N) := fun N =>
      (crossingSlabs_append_right N _ _ (claspsWord_pure _ _ blo).2).1
    have plA : IsPath A' (X lo A') A' := isPath_claspsWord blo
    have pclA : IsPath A' ((claspSlabs k).map (Slab.addLeft A)) A' :=
      (isPath_claspSlabs k).addLeft A
    have ecl1 : clK = ((claspSlabs k).map (Slab.addLeft A)).map
        (Slab.addRight ([true, false] ++ M)) := by
      simp [clK, List.map_map, Function.comp_def, Slab.addLeft, Slab.addRight]
    have ecl2 : clK' = ((claspSlabs k).map (Slab.addLeft A)).map (Slab.addRight M) := by
      simp [clK', List.map_map, Function.comp_def, Slab.addLeft, Slab.addRight]
    have e₃ : WordEq B B (X lo B ++ T₁) (T₁ ++ X lo B) := by
      have h := WordEq.exchange plA
        (isPath_claspSlabs_one.addRight (S := RibbonCat.sig) M : IsPath ([true, false] ++ M) _ _)
      rw [← elo] at h
      simpa [B, T₁, between] using h
    have bsel₀ : ∀ pq ∈ sel.map (fun j => (0, j + 1)),
        pq.1 < pq.2 ∧ pq.2 < (false :: M).length := by
      intro pq h
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 h
      have := hsel' j hj
      simp
      omega
    let V := (X (sel.map fun j => (0, j + 1)) (false :: M)).map (Slab.addLeft [true]) ++
      [(⟨[], .cap false, M⟩ : Slab RibbonCat.sig)]
    have pV : IsPath ([true, false] ++ M) V M := by
      refine ((isPath_claspsWord bsel₀).addLeft (S := RibbonCat.sig) [true]).append ?_
      exact ⟨rfl, rfl⟩
    have eV : V.map (Slab.addLeft A') = X selk B ++ cap := by
      have e : ((X (sel.map fun j => (0, j + 1)) (false :: M)).map (Slab.addLeft (A' ++ [true]))) =
          X selk B := by
        simp only [X]
        rw [← crossingSlabs_append_left _ _ _ (claspsWord_pure _ _ bsel₀).2,
          shiftBy_claspsWord _ _ fun x hx => (bsel₀ x hx).1, List.map_map]
        simp [selk, B, Function.comp_def, add_comm, add_left_comm]
      simp only [V, List.map_append, List.map_map, ← e]
      simp [cap, Function.comp_def, Slab.addLeft, List.append_assoc]
    have e₄ : WordEq B S' (X lo B ++ clK ++ X selk B ++ cap)
        (X selk B ++ cap ++ X lo S' ++ clK') := by
      have h := WordEq.exchange (plA.append pclA) pV
      simp only [List.map_append, ← elo, ← ecl1, ← ecl2, eV] at h
      simpa [B, S', List.append_assoc] using h
    have e₅ : WordEq S' S' (X lo S' ++ clK' ++ X up S') (X up S' ++ X lo S' ++ clK') := by
      have ev : ∀ ps : List (ℕ × ℕ), (∀ pq ∈ ps, pq.1 < pq.2 ∧ pq.2 < M.length) →
          X (ps.map fun pq => (pq.1 + A'.length, pq.2 + A'.length)) S' =
            (X ps M).map (Slab.addLeft A') := fun ps hp => by
        simp only [X]
        rw [← shiftBy_claspsWord _ _ fun x hx => (hp x hx).1,
          crossingSlabs_append_left A' _ _ (claspsWord_pure _ _ hp).2]
      have h := WordEq.exchange (plA.append pclA) (isPath_claspsWord hV)
      simp only [List.map_append, ← elo, ← ecl2] at h
      rw [hup, ev _ hV]
      simpa [X, S', List.append_assoc] using h
    -- the stage
    have hstage : SameClasses S' S' (cup ++ X Fk B ++ T₁ ++ X selk B ++ cap) (X expd S') := by
      have h := sameClasses_stage A' (s k).through (s k).into fun p hp => by
        have := hF p hp; omega
      rw [hL] at h
      exact h
    -- the arcs before pass what the last has left
    have e₆ : WordEq S S' (cupsK ++ (X (s k).below S' ++ X expd S' ++ X up S'))
        (X mid S ++ cupsK) := by
      have h := wordEq_claspsWord_pass (isPath_cupSlabs k) A M mid bmid
      have e : mid.map (raisePair A.length (2 * k)) = (s k).below ++ expd ++ up := by
        simp only [mid, List.map_append, List.map_flatMap, List.map_map]
        refine congrArg₂ _ (congrArg₂ _ (map_raisePair_of_lt hU)
          (List.flatMap_congr fun p hp => List.map_congr_left fun j _ => ?_))
          (List.map_congr_left fun x _ => ?_)
        · have := hF p hp
          simp [raisePair, this, lA']
          omega
        · simp [raisePair, lA']
          omega
      have bUS' : ∀ pq ∈ (s k).below, pq.1 < pq.2 ∧ pq.2 < S'.length :=
        fun pq hp => bU (by simp [S']; omega) pq hp
      have hsum : ∀ pq ∈ (s k).below ++ expd, pq.1 < pq.2 ∧ pq.2 < S'.length := fun pq hp =>
        (List.mem_append.1 hp).elim (bUS' pq) (bexpd pq)
      simp only [length_pairSigns, e, map_raisePair_zero, List.length_nil] at h
      simp only [X]
      rw [← crossingSlabs_claspsWord_append bUS', ← crossingSlabs_claspsWord_append hsum]
      simpa [cupsK, S, S', A', between] using h.symm
    -- all together
    have bB2 : ∀ pq ∈ (s k).below, pq.1 < pq.2 ∧ pq.2 < B.length := fun pq hp =>
      bU (by simp [B]; omega) pq hp
    have bB3 : ∀ pq ∈ (s k).below ++ Fk, pq.1 < pq.2 ∧ pq.2 < B.length := fun pq hp =>
      (List.mem_append.1 hp).elim (bB2 pq) (bFk' pq)
    rw [hst, crossingSlabs_claspsWord_append (fun pq hp => by simpa [S] using bmid pq hp), hlo,
      hhi, eB, crossingSlabs_claspsWord_append bB3, crossingSlabs_claspsWord_append bB2,
      crossingSlabs_claspsWord_append bselk]
    show SameClasses S S (between A M (cupSlabs (k + 1)) ++ (X _ B ++ X _ B ++ X _ B) ++
      between A M (claspSlabs (k + 1)) ++ (X _ B ++ X _ B) ++ between A M (leftCapSlabs (k + 1))) _
    rw [ecl, ecups]
    have praise : IsPath B (X ((up ++ hi).map (raisePair A'.length 2)) B) B := by
      obtain ⟨h, -, -⟩ := e₁
      obtain ⟨a, h₁, h₂⟩ := Autonomous.WordCat.isPath_append_iff.1 h
      obtain rfl := RibbonCat.isPath_src_unique pcap h₂
      exact h₁
    have start : IsPath S (cupsK ++ cup ++ X (s k).below B ++ X Fk B ++ X lo B ++ T₁ ++ clK ++
        X selk B ++ X ((up ++ hi).map (raisePair A'.length 2)) B) B :=
      (((((((pcups.append pcup).append (bB fun pq hp => bU (by omega) pq hp)).append pFk).append
        ploB).append pT₁).append pclK).append pselk).append praise
    -- caps in the order of the stages, and the last cap goes down
    have f₁ := SameClasses.of_wordEq (WordEq.append_left start e₀)
    have f₂ := SameClasses.of_wordEq (((WordEq.append_left
      ((((((((pcups.append pcup).append (bB fun pq hp => bU (by omega) pq hp)).append pFk).append
        ploB).append pT₁).append pclK).append pselk)) e₁).append_right pcaps))
    -- what lies on the left goes up past the stage
    have f₃ := SameClasses.of_wordEq ((WordEq.append_left
      (((pcups.append pcup).append (bB fun pq hp => bU (by omega) pq hp)).append pFk)
        e₃).append_right ((((pclK.append pselk).append pcap).append pup).append
          (phi.append pcaps)))
    have f₄ := SameClasses.of_wordEq ((WordEq.append_left
      ((((pcups.append pcup).append (bB fun pq hp => bU (by omega) pq hp)).append pFk).append
        pT₁) e₄).append_right (pup.append (phi.append pcaps)))
    have f₅ := SameClasses.of_wordEq ((WordEq.append_left
      ((((((pcups.append pcup).append (bB fun pq hp => bU (by omega) pq hp)).append pFk).append
        pT₁).append pselk).append pcap) e₅).append_right (phi.append pcaps))
    have f₆ := SameClasses.of_wordEq ((WordEq.append_left pcups e₂).append_right
      (((((pFk.append pT₁).append pselk).append pcap).append pup).append
        ((plo.append pclK').append (phi.append pcaps))))
    have f₇ := ((SameClasses.append_left (pcups.append pU) hstage).append_right
      (pup.append ((plo.append pclK').append (phi.append pcaps))))
    have f₈ := SameClasses.of_wordEq (e₆.append_right
      ((plo.append pclK').append (phi.append pcaps)))
    have pmid : IsPath S (X mid S) S := isPath_claspsWord fun pq hp => by
      simpa [S] using bmid pq hp
    have f₉ : SameClasses S S (X mid S ++ (cupsK ++ X lo S' ++ clK' ++ X hi S' ++ capsK))
        (X mid S ++ X (stagesStacked A.length k s) S) := SameClasses.append_left pmid ih
    simp only [List.append_assoc] at f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ f₉ ⊢
    exact f₁.trans (f₂.trans (f₃.trans (f₄.trans (f₅.trans (f₆.trans (f₇.trans (f₈.trans f₉)))))))

end FiniteTypeFoundations

end
