/-
Tests for strands that are too long, for discs and for diagrams made up of two discs.
-/
import Canon.JonesUnknot.Proofs.Halves.LongStrands
import Canon.JonesUnknot.Proofs.Halves.WordArcs

/-!
# Discs with strands that are too long

A strand of a disc, or of a diagram that is made up of two discs, may be longer than another way.
The discs are given by the numbers of their words, the strand and the way by the numbers of their
darts.

* `RefinedNotions.JonesUnknot.Spells.shrinks`: such a disc shrinks.
* `RefinedNotions.JonesUnknot.Spells.not_draws`: such a diagram does not have the least number of
  crossings.
-/

open Diagram
open scoped Manifold

namespace RefinedNotions.JonesUnknot

variable {P : PD} {φ ψ : ℕ → P.Dart} {A B : Disc} {arc arc' : ℕ → ℕ → Bool}
  {upper upper' : ℕ → Bool} {rim rim' : ℕ → ℕ}

/-- The functions tell arcs of a disc, its upper strands and its rim. -/
structure IsToldBy (A : Disc) (arc : ℕ → ℕ → Bool) (upper : ℕ → Bool) (rim : ℕ → ℕ) : Prop where
  /-- Arcs of the disc. -/
  edge : ∀ {x y}, arc x y = true → (x, y) ∈ A.edges ∨ (y, x) ∈ A.edges
  /-- The upper strands. -/
  label : ∀ c < A.size, A.over[c]? = some (upper (4 * c + 1))
  /-- The strands of a crossing. -/
  upper_turnDart : ∀ x, upper (turnDart 1 x) = !upper x
  /-- The darts on the rim. -/
  rim : ∀ k < A.rim.length, A.rim[k]? = some (rim k)

/-- What is told of a disc holds in the diagram. -/
theorem IsToldBy.tells (h : IsToldBy A arc upper rim) (hA : A.IsPlaced P φ) :
    TellsArcs P φ {x | x < 4 * A.size} arc upper where
  mem_of_div_eq := fun {x y} hx hy => by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    omega
  edge := fun {x y} hxy => by
    rcases h.edge hxy with h1 | h1
    · exact ⟨(hA.edge_lt _ h1).1, (hA.edge_lt _ h1).2, hA.edge _ h1⟩
    · exact ⟨(hA.edge_lt _ h1).2, (hA.edge_lt _ h1).1, by rw [← hA.edge _ h1, P.edge_edge]⟩
  rot := fun {x} hx => by
    have hx' : x / 4 < A.size := by
      simp only [Set.mem_ofPred_eq] at hx
      omega
    have key : ∀ i < 4, ∀ a : ZMod 4, a + ((i + 1) % 4 : ℕ) = a + (i : ℕ) + 1 := by decide
    have h1 := hA.turn _ hx' _ (Nat.mod_lt x four_pos)
    have h2 := hA.turn _ hx' _ (Nat.mod_lt (x + 1) four_pos)
    rw [Nat.div_add_mod] at h1
    rw [turnDart_eq, h2, h1, ← Nat.mod_add_mod, key _ (Nat.mod_lt x four_pos)]
    rfl
  isOver := fun {x} hx => by
    have hx' : x / 4 < A.size := by
      simp only [Set.mem_ofPred_eq] at hx
      omega
    have h1 := hA.isOver _ _ (h.label _ hx')
    rw [hA.turn _ hx' 1 (by norm_num), P.isOver_add_natCast] at h1
    have h2 : ∀ i < 4, upper (4 * (x / 4) + i) =
        (upper (4 * (x / 4) + 1) ^^ decide (1 % 2 = 1) ^^ decide (i % 2 = 1)) := by
      have h3 : ∀ i < 4, upper (4 * (x / 4) + (i + 1) % 4) = !upper (4 * (x / 4) + i) := by
        intro i hi
        rw [← h.upper_turnDart, turnDart_eq]
        congr 1
        omega
      have h4 := h3 0 (by norm_num)
      have h5 := h3 1 (by norm_num)
      have h6 := h3 2 (by norm_num)
      simp only [zero_add, Nat.one_mod, Nat.reduceAdd, Nat.reduceMod] at h4 h5 h6
      intro i hi
      interval_cases i <;> simp [h4, h5, h6]
    have h3 := h2 _ (Nat.mod_lt x four_pos)
    rw [Nat.div_add_mod] at h3
    conv_lhs => rw [← Nat.div_add_mod x 4]
    rw [hA.turn _ hx' _ (Nat.mod_lt x four_pos), P.isOver_add_natCast, h3, ← h1]
    simp

/-- All crossings are changed. -/
theorem IsToldBy.mirror (h : IsToldBy A arc upper rim) :
    IsToldBy A.mirror arc (fun x => !upper x) rim where
  edge := h.edge
  label := fun c hc => by
    change (A.over.map not)[c]? = _
    rw [List.getElem?_map, h.label c hc]
    rfl
  upper_turnDart := fun x => by rw [h.upper_turnDart]
  rim := h.rim

/-- The disc is seen from the other side. -/
theorem IsToldBy.turnOver (h : IsToldBy A arc upper rim) : IsToldBy A.turnOver
    (fun x y => arc (Disc.turnedDart x) (Disc.turnedDart y)) (fun x => !upper x)
      (fun k => Disc.turnedDart (rim (A.rim.length - 1 - k))) where
  edge := fun {x y} hxy => by
    have key : ∀ {x y}, (Disc.turnedDart x, Disc.turnedDart y) ∈ A.edges →
        (x, y) ∈ A.turnOver.edges := fun {x y} h1 => by
      refine List.mem_map.2 ⟨_, h1, ?_⟩
      rw [Prod.map, Disc.turnedDart_turnedDart, Disc.turnedDart_turnedDart]
    exact (h.edge hxy).imp key key
  label := fun c hc => by
    change (A.over.map not)[c]? = _
    rw [List.getElem?_map, h.label c hc]
    rfl
  upper_turnDart := fun x => by rw [h.upper_turnDart]
  rim := fun k hk => by
    rw [A.length_rim_turnOver] at hk
    change ((A.rim.map Disc.turnedDart).reverse)[k]? = _
    rw [List.getElem?_reverse (by rwa [List.length_map]), List.getElem?_map, List.length_map,
      h.rim _ (by omega)]
    rfl

/-- The rim is read from another place. -/
theorem IsToldBy.rotate (h : IsToldBy A arc upper rim) (p : ℕ) :
    IsToldBy (A.rotate p) arc upper (fun k => rim ((k + p) % A.rim.length)) where
  edge := h.edge
  label := h.label
  upper_turnDart := h.upper_turnDart
  rim := fun k hk => by
    rw [A.length_rim_rotate] at hk
    change (A.rim.rotate p)[k]? = _
    rw [List.getElem?_rotate hk, h.rim _ (Nat.mod_lt _ (by omega))]

/-- The dart of a disc that has the number `x` on the picture `s`. -/
def seenDart (s x : ℕ) : ℕ :=
  cond (Nat.beq (Nat.mod (Nat.div s 2) 2) 1) (turnDart (Nat.mul 2 (Nat.mod x 2)) x) x

/-- The place on the rim of a disc with `m` ends that has the number `k` on the picture `s`. -/
def seenPlace (m s k : ℕ) : ℕ :=
  cond (Nat.beq (Nat.mod (Nat.div s 2) 2) 1)
    (Nat.sub (Nat.sub m 1) (Nat.mod (Nat.add k (Nat.div s 4)) m))
    (Nat.mod (Nat.add k (Nat.div s 4)) m)

/-- What is told of a disc can be told of its pictures. -/
theorem IsToldBy.turn (h : IsToldBy A arc upper rim) (s : ℕ) : IsToldBy (A.turn s)
    (fun x y => arc (seenDart s x) (seenDart s y))
      (fun x => upper x == Nat.beq (Nat.mod s 2) (Nat.mod (Nat.div s 2) 2))
      (fun k => seenDart s (rim (seenPlace A.rim.length s k))) := by
  have e1 : ∀ x, turnDart (Nat.mul 2 (Nat.mod x 2)) x = Disc.turnedDart x := fun x => by
    change 4 * (x / 4) + (x + 2 * (x % 2)) % 4 = x / 4 * 4 + (4 - x % 4) % 4
    omega
  have e2 : ∀ a b : ℕ, Nat.beq a b = decide (a = b) := fun a b =>
    Bool.eq_iff_iff.2 (by rw [Nat.beq_eq, decide_eq_true_iff])
  have e3 : Nat.mod (Nat.div s 2) 2 = s / 2 % 2 := rfl
  have e4 : Nat.mod s 2 = s % 2 := rfl
  have e5 : ∀ k m : ℕ, Nat.mod (Nat.add k (Nat.div s 4)) m = (k + s / 4) % m := fun k m => rfl
  unfold Disc.turn Disc.picture seenDart seenPlace
  simp only [e1, e2, e3, e4, e5]
  have h1 : s % 2 < 2 := Nat.mod_lt _ two_pos
  have h2 : s / 2 % 2 < 2 := Nat.mod_lt _ two_pos
  generalize s % 2 = a at h1
  generalize s / 2 % 2 = b at h2
  interval_cases a <;> interval_cases b
  · simpa using h.rotate (s / 4)
  · simpa [Disc.length_rim_turnOver] using h.turnOver.rotate (s / 4)
  · simpa [Disc.length_rim_mirror] using h.mirror.rotate (s / 4)
  · simpa [Disc.length_rim_turnOver, Disc.length_rim_mirror] using
      h.mirror.turnOver.rotate (s / 4)

/-- An arc leaves the first disc at the dart `x` and enters the second one at the dart `y`; the
discs have `m` ends, and their rims are given. -/
def crossesRim (rim rim' : ℕ → ℕ) (m x y : ℕ) : Bool :=
  m.rec false fun k b =>
    or (and (Nat.beq (rim k) x) (Nat.beq (rim' (Nat.sub (Nat.sub m 1) k)) y)) b

/-- The arcs of a diagram that is made up of two discs with `m` ends.  The darts of the second disc
begin with the number `128`. -/
def joinedArc (arc arc' : ℕ → ℕ → Bool) (rim rim' : ℕ → ℕ) (m x y : ℕ) : Bool :=
  cond (Nat.blt x 128)
    (cond (Nat.blt y 128) (arc x y) (crossesRim rim rim' m x (Nat.sub y 128)))
    (cond (Nat.blt y 128) (crossesRim rim rim' m y (Nat.sub x 128))
      (arc' (Nat.sub x 128) (Nat.sub y 128)))

/-- The upper strands of a diagram that is made up of two discs. -/
def joinedUpper (upper upper' : ℕ → Bool) (x : ℕ) : Bool :=
  cond (Nat.blt x 128) (upper x) (upper' (Nat.sub x 128))

/-- These arcs join the two halves of a diagram. -/
theorem Disc.AreHalves.edge_of_crossesRim (h : A.AreHalves B P φ ψ) (hA : IsToldBy A arc upper rim)
    (hB : IsToldBy B arc' upper' rim') {x y : ℕ}
    (hxy : crossesRim rim rim' A.rim.length x y = true) :
    x < 4 * A.size ∧ y < 4 * B.size ∧ P.edge (φ x) = ψ y := by
  have hl : A.rim.length = B.rim.length := by simpa using (congrArg List.length h.rim).symm
  have key : ∀ n ≤ A.rim.length, n.rec (motive := fun _ => Bool) false (fun k b =>
      or (and (Nat.beq (rim k) x) (Nat.beq (rim' (Nat.sub (Nat.sub A.rim.length 1) k)) y)) b) =
        true → ∃ k < A.rim.length, rim k = x ∧ rim' (A.rim.length - 1 - k) = y := by
    intro n hn
    induction n with
    | zero => exact fun h => absurd h Bool.false_ne_true
    | succ n ih =>
      intro h1
      change (and (Nat.beq (rim n) x) (Nat.beq (rim' (A.rim.length - 1 - n)) y) || _) = true at h1
      rw [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at h1
      exact h1.elim (fun h1 => ⟨n, hn, h1⟩) (ih (by omega))
  obtain ⟨k, hk, rfl, rfl⟩ := key _ le_rfl hxy
  have h1 := hA.rim k hk
  have h2 := hB.rim (A.rim.length - 1 - k) (by omega)
  refine ⟨h.left.rim_lt _ (List.mem_of_getElem? h1), h.right.rim_lt _ (List.mem_of_getElem? h2), ?_⟩
  have h3 := congrArg (·[A.rim.length - 1 - k]?) h.rim
  simp only [List.map_map] at h3
  rw [List.getElem?_map, h2, List.getElem?_reverse (by rw [List.length_map]; omega),
    List.length_map, List.getElem?_map, show A.rim.length - 1 - (A.rim.length - 1 - k) = k by omega,
    h1] at h3
  exact (Option.some.inj h3).symm

/-- What is told of two discs holds in the diagram that is made up of them. -/
theorem Disc.AreHalves.tells (h : A.AreHalves B P φ ψ) (hA : IsToldBy A arc upper rim)
    (hB : IsToldBy B arc' upper' rim') (hs : A.size ≤ 32) :
    TellsArcs P (fun x => if x < 128 then φ x else ψ (x - 128))
      {x | x < 4 * A.size ∨ 128 ≤ x ∧ x - 128 < 4 * B.size}
      (joinedArc arc arc' rim rim' A.rim.length) (joinedUpper upper upper') := by
  have h1 := hA.tells h.left
  have h2 := hB.tells h.right
  have h3 : ∀ x, Nat.blt x 128 = decide (x < 128) := fun x =>
    Bool.eq_iff_iff.2 (by rw [Nat.blt_eq, decide_eq_true_iff])
  have h4 : ∀ x y : ℕ, Nat.sub x y = x - y := fun _ _ => rfl
  refine ⟨fun {x y} hx hy => ?_, fun {x y} hxy => ?_, fun {x} hx => ?_, fun {x} hx => ?_⟩
  · simp only [Set.mem_ofPred_eq] at hx ⊢
    omega
  · simp only [joinedArc, h3, h4] at hxy
    simp only [Set.mem_ofPred_eq]
    by_cases hx : x < 128 <;> by_cases hy : y < 128
    · simp only [hx, hy, decide_true, cond_true] at hxy
      obtain ⟨h5, h6, h7⟩ := h1.edge hxy
      rw [if_pos hx, if_pos hy]
      exact ⟨Or.inl h5, Or.inl h6, h7⟩
    · simp only [hx, hy, decide_true, decide_false, cond_true, cond_false] at hxy
      obtain ⟨h5, h6, h7⟩ := h.edge_of_crossesRim hA hB hxy
      rw [if_pos hx, if_neg hy]
      exact ⟨Or.inl h5, Or.inr ⟨not_lt.1 hy, h6⟩, h7⟩
    · simp only [hx, hy, decide_true, decide_false, cond_true, cond_false] at hxy
      obtain ⟨h5, h6, h7⟩ := h.edge_of_crossesRim hA hB hxy
      rw [if_neg hx, if_pos hy, ← h7, P.edge_edge]
      exact ⟨Or.inr ⟨not_lt.1 hx, h6⟩, Or.inl h5, rfl⟩
    · simp only [hx, hy, decide_false, cond_false] at hxy
      obtain ⟨h5, h6, h7⟩ := h2.edge hxy
      rw [if_neg hx, if_neg hy]
      exact ⟨Or.inr ⟨not_lt.1 hx, h5⟩, Or.inr ⟨not_lt.1 hy, h6⟩, h7⟩
  · simp only [Set.mem_ofPred_eq] at hx
    have h5 := turnDart_div 1 x
    rcases hx with hx | ⟨hx, hx'⟩
    · rw [if_pos (by omega), if_pos (by omega), h1.rot hx]
    · have h6 : turnDart 1 x - 128 = turnDart 1 (x - 128) := by
        simp only [turnDart_eq]
        omega
      rw [if_neg (by omega), if_neg (by omega), ← h2.rot hx', h6]
  · simp only [Set.mem_ofPred_eq] at hx
    rw [joinedUpper, h3, h4]
    rcases hx with hx | ⟨hx, hx'⟩
    · rw [if_pos (by omega), h1.isOver hx, decide_eq_true (by omega), cond_true]
    · rw [if_neg (by omega), h2.isOver hx', decide_eq_false (by omega), cond_false]

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {n k q c c' N N' s : ℕ}

/-- **A disc with a strand that is too long shrinks.** -/
theorem IsToldBy.shrinks (h : IsToldBy A arc upper rim) (hp : isTooLong arc upper n k q = true) :
    A.Shrinks := fun _ _ ⟨_, _, _, _, hP, hAB, hmin⟩ =>
  (h.tells hAB.left).false_of_isTooLong hP (fun Q q hQ => (hmin Q q hQ).1) hp

/-- **Two discs with a strand that is too long** do not make up a diagram with the least number of
crossings. -/
theorem IsToldBy.not_draws (hA : IsToldBy A arc upper rim) (hB : IsToldBy B arc' upper' rim')
    (hs : A.size ≤ 32) (hp : isTooLong (joinedArc arc arc' rim rim' A.rim.length)
      (joinedUpper upper upper') n k q = true) : ¬ Draws K A B := fun ⟨_, _, _, _, hP, hAB, hmin⟩ =>
  (hAB.tells hA hB hs).false_of_isTooLong hP (fun Q q hQ => (hmin Q q hQ).1) hp

/-- The arcs of a disc, read from the number `E`. -/
def arcOf (E x y : ℕ) : Bool := cond (Nat.blt x y) (leadsBack E y x) (leadsBack E x y)

/-- The upper strands of a disc, read from the number `E`. -/
def upperOf (E x : ℕ) : Bool := Nat.beq (Nat.mod (entry 88 E (Nat.div x 4)) 2) (Nat.mod x 2)

/-- The numbers of a disc tell its arcs, its upper strands and its rim. -/
theorem IsRead.isToldBy {R E : ℕ} (h : IsRead A R E) :
    IsToldBy A (arcOf E) (upperOf E) (entry 8 R) where
  edge := fun {x y} hxy => by
    unfold arcOf at hxy
    cases h1 : Nat.blt x y <;> rw [h1] at hxy
    exacts [Or.inr (h.edge hxy), Or.inl (h.edge hxy)]
  label := fun c hc => by
    rw [h.over c hc]
    change _ = some (Nat.beq (Nat.mod (entry 88 E ((4 * c + 1) / 4)) 2) ((4 * c + 1) % 2))
    rw [show (4 * c + 1) / 4 = c by omega, show (4 * c + 1) % 2 = 1 by omega, Option.some_inj,
      Bool.eq_iff_iff, beq_iff_eq, Nat.beq_eq]
  upper_turnDart := fun x => by
    have key : ∀ a < 2, ∀ b < 2, Nat.beq a ((b + 1) % 2) = !Nat.beq a b := by decide
    change Nat.beq (entry 88 E (turnDart 1 x / 4) % 2) (turnDart 1 x % 2) =
      !Nat.beq (entry 88 E (x / 4) % 2) (x % 2)
    rw [turnDart_div, ← key _ (Nat.mod_lt _ two_pos) _ (Nat.mod_lt _ two_pos), turnDart_eq]
    congr 1
    omega
  rim := fun k hk => by rw [h.rim k hk, List.getElem?_eq_getElem]

/-- A strand of the disc with the number `c`, a word of `N` letters, is too long. -/
def hasLongStrand (c N n k q : ℕ) : Bool :=
  isTooLong (arcOf (Nat.shiftRight (wordRead c N) 96)) (upperOf (Nat.shiftRight (wordRead c N) 96))
    n k q

/-- A strand of the diagram that is made up of the disc with the number `c` and the picture `s` of
the disc with the number `c'` is too long.  The discs have `m` ends, and their numbers `N` and `N'`
letters. -/
def haveLongStrand (c N c' N' m s n k q : ℕ) : Bool :=
  isTooLong
    (joinedArc (arcOf (Nat.shiftRight (wordRead c N) 96))
      (fun x y => arcOf (Nat.shiftRight (wordRead c' N') 96) (seenDart s x) (seenDart s y))
      (entry 8 (Nat.mod (wordRead c N) (Nat.shiftLeft 1 80)))
      (fun i => seenDart s (entry 8 (Nat.mod (wordRead c' N') (Nat.shiftLeft 1 80))
        (seenPlace m s i))) m)
    (joinedUpper (upperOf (Nat.shiftRight (wordRead c N) 96)) fun x =>
      upperOf (Nat.shiftRight (wordRead c' N') 96) x ==
        Nat.beq (Nat.mod s 2) (Nat.mod (Nat.div s 2) 2)) n k q

/-- **A disc with a strand that is too long shrinks.** -/
theorem Spells.shrinks (h : Spells c A) (hc : c / 256 ^ N = 1) (hA : A.size ≤ 64)
    (hp : hasLongStrand c N n k q = true) : A.Shrinks := by
  have h1 := (h.isReadFrom hc hA).toIsRead.isToldBy
  rw [← Nat.shiftRight_eq_div_pow] at h1
  exact h1.shrinks hp

/-- **Two discs with a strand that is too long** do not make up a diagram with the least number of
crossings. -/
theorem Spells.not_draws (h : Spells c A) (hc : c / 256 ^ N = 1) (hA : A.size ≤ 32)
    (h' : Spells c' B) (hc' : c' / 256 ^ N' = 1) (hB : B.size ≤ 64)
    (hp : haveLongStrand c N c' N' A.rim.length s n k q = true) : ¬ Draws K A (B.turn s) := by
  intro hd
  have hl := (B.length_rim_turn s).symm.trans hd.length_rim
  have h1 := (h.isReadFrom hc (by omega)).toIsRead.isToldBy
  have h2 := (h'.isReadFrom hc' hB).toIsRead.isToldBy.turn s
  rw [← Nat.shiftRight_eq_div_pow] at h1 h2
  rw [hl] at h2
  exact h1.not_draws h2 hA hp hd

end RefinedNotions.JonesUnknot
