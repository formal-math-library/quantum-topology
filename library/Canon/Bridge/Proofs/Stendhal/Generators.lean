/-
The dots and crossings at positions in the Stendhal algebras of this library.
-/
import Canon.Bridge.Proofs.Stendhal.Word
import Canon.Lemmas.KLR.StendhalBlock

/-!
# Dots and crossings at positions in the Stendhal algebras

In the algebra of Stendhal diagrams of this library a dot and a crossing are named by their
strands. Here they are named by their position among all strands: `xPos` is the sum of the dots
in a position and `tauPos` the sum of the crossings of the strands in two neighbouring positions.

## Main definitions

* `KLR.StendhalAlgebra.xAt`, `KLR.StendhalAlgebra.tauAt`: the dot and the crossing at a position
  of a triple.
* `KLR.StendhalAlgebra.xPos`, `KLR.StendhalAlgebra.tauPos`: their sums over the triples.
-/

noncomputable section

universe u v

namespace KLR

open KLRAlgebra (Seq lo hi)
open StendhalTriple

variable {I : Type u} {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k) {l : ℕ}
  {lam : Fin l → I → ℕ} {ν : Multiset I}

namespace StendhalTriple

/-- Two black strands in neighbouring positions are neighbours. -/
theorem exists_adjacent_of_pos (s : StendhalTriple lam ν) {b c : Fin (Multiset.card ν)}
    (h : blackPos s.kappa c = blackPos s.kappa b + 1) :
    ∃ a, lo a = b ∧ hi a = c ∧ s.Adjacent a := by
  have hbc : b < c := (blackPos_strictMono s.kappa).lt_iff_lt.1 (by omega)
  have h1 : (c : ℕ) = b + 1 := by
    by_contra hne
    have hlt : (b : ℕ) + 1 < c := by have := Fin.lt_def.1 hbc; omega
    have := blackPos_strictMono s.kappa
      (show b < (⟨b + 1, hlt.trans c.isLt⟩ : Fin _) from Fin.lt_def.2 (by simp))
    have := blackPos_strictMono s.kappa
      (show (⟨b + 1, hlt.trans c.isLt⟩ : Fin _) < c from Fin.lt_def.2 hlt)
    omega
  have hb : lo (⟨b, by have := c.isLt; omega⟩ : Fin (Multiset.card ν - 1)) = b := Fin.ext rfl
  have hc : hi (⟨b, by have := c.isLt; omega⟩ : Fin (Multiset.card ν - 1)) = c :=
    Fin.ext (by simp [h1])
  exact ⟨_, hb, hc, (adjacent_iff _ _).2 (by rw [hb, hc, h])⟩

/-- The four kinds of neighbouring positions: two black strands, a red strand before a black one,
a black strand before a red one, and two red strands. -/
theorem pair_cases (s : StendhalTriple lam ν) {p : ℕ} (hp : p + 1 < Multiset.card ν + l) :
    (∃ a, s.Adjacent a ∧ blackPos s.kappa (lo a) = p) ∨
      (∃ m t, s.Step m t ∧ redPos s.kappa m = p) ∨
      (∃ m, ∃ r : StendhalTriple lam ν, r.Step m s ∧ redPos r.kappa m = p) ∨
      (s.word[p]? = some none ∧ s.word[p + 1]? = some none) := by
  rcases exists_pos s.kappa (p := p) (by omega) with ⟨a, rfl⟩ | ⟨m, rfl⟩ <;>
    rcases exists_pos s.kappa hp with ⟨b, hb⟩ | ⟨m', hm'⟩
  · obtain ⟨c, rfl, -, hc⟩ := exists_adjacent_of_pos s hb
    exact .inl ⟨c, hc, rfl⟩
  · obtain ⟨r, hr, rfl⟩ := exists_step_to_of_pos s hm'
    exact .inr (.inr (.inl ⟨m', r, hr, hr.blackPos_strand_target.symm⟩))
  · obtain ⟨t, ht, -⟩ := exists_step_of_pos s hb
    exact .inr (.inl ⟨m, t, ht, rfl⟩)
  · exact .inr (.inr (.inr ⟨getElem?_redPos s m, hm' ▸ getElem?_redPos s m'⟩))

/-- The triple with the strands in two neighbouring positions exchanged. -/
def swapPos (s : StendhalTriple lam ν) (p : ℕ) : StendhalTriple lam ν :=
  (exists_word_eq (lam := lam) (w := Canon.KLR.swapAt s.word p)
    ((Multiset.coe_eq_coe.2 (Canon.KLR.swapAt_perm _ _)).trans s.coe_word)).choose

/-- The word of `swapPos`. -/
theorem word_swapPos (s : StendhalTriple lam ν) (p : ℕ) :
    (s.swapPos p).word = Canon.KLR.swapAt s.word p :=
  (exists_word_eq (lam := lam) (w := Canon.KLR.swapAt s.word p)
    ((Multiset.coe_eq_coe.2 (Canon.KLR.swapAt_perm _ _)).trans s.coe_word)).choose_spec

/-- Exchanging twice gives the triple back. -/
@[simp]
theorem swapPos_swapPos (s : StendhalTriple lam ν) (p : ℕ) : (s.swapPos p).swapPos p = s :=
  word_injective (by rw [word_swapPos, word_swapPos, Canon.KLR.swapAt_swapAt])

/-- The exchange at two neighbouring black strands. -/
theorem Adjacent.swapPos_eq {s : StendhalTriple lam ν} {a : Fin (Multiset.card ν - 1)}
    (h : s.Adjacent a) : s.swapPos (blackPos s.kappa (lo a)) = s.swap a :=
  word_injective (by rw [word_swapPos, word_swap h])

/-- The exchange at a red strand followed by a black one. -/
theorem Step.swapPos_eq {s t : StendhalTriple lam ν} {m : Fin l} (h : s.Step m t) :
    s.swapPos (redPos s.kappa m) = t :=
  word_injective (by rw [word_swapPos, h.word_eq])

/-- The exchange at a black strand followed by a red one. -/
theorem Step.swapPos_eq' {s t : StendhalTriple lam ν} {m : Fin l} (h : s.Step m t) :
    t.swapPos (redPos s.kappa m) = s :=
  word_injective (by rw [word_swapPos, h.word_eq, Canon.KLR.swapAt_swapAt])

end StendhalTriple

namespace StendhalAlgebra

open scoped Classical in
/-- The dot in position `p` of a triple, and zero if no black strand stands there. -/
def xAt (s : StendhalTriple lam ν) (p : ℕ) : StendhalAlgebra Q lam ν :=
  if h : ∃ a, blackPos s.kappa a = p then dot Q lam h.choose s else 0

open scoped Classical in
/-- The crossing of the strands in positions `p` and `p + 1` of a triple, and zero if these are
not two strands that may cross. -/
def tauAt (s : StendhalTriple lam ν) (p : ℕ) : StendhalAlgebra Q lam ν :=
  if h : ∃ a, s.Adjacent a ∧ blackPos s.kappa (lo a) = p then
    cross Q lam h.choose s h.choose_spec.1
  else if h : ∃ x : Fin l × StendhalTriple lam ν, s.Step x.1 x.2 ∧ redPos s.kappa x.1 = p then
    up Q lam h.choose_spec.1
  else if h : ∃ x : Fin l × StendhalTriple lam ν, x.2.Step x.1 s ∧ redPos x.2.kappa x.1 = p then
    down Q lam h.choose_spec.1
  else 0

variable (lam ν) in
/-- The sum of the dots in position `p`. -/
def xPos (p : ℕ) : StendhalAlgebra Q lam ν :=
  ∑ s : StendhalTriple lam ν, xAt Q s p

variable (lam ν) in
/-- The sum of the crossings of the strands in positions `p` and `p + 1`. -/
def tauPos (p : ℕ) : StendhalAlgebra Q lam ν :=
  ∑ s : StendhalTriple lam ν, tauAt Q s p

/-- The dot in the position of a black strand. -/
theorem xAt_blackPos (s : StendhalTriple lam ν) {a : Fin (Multiset.card ν)} {p : ℕ}
    (hp : blackPos s.kappa a = p) : xAt Q s p = dot Q lam a s := by
  have h : ∃ a, blackPos s.kappa a = p := ⟨a, hp⟩
  rw [xAt, dif_pos h, (blackPos_strictMono s.kappa).injective (h.choose_spec.trans hp.symm)]

/-- There is no dot where no black strand stands. -/
theorem xAt_eq_zero (s : StendhalTriple lam ν) {p : ℕ}
    (hp : ∀ a, blackPos s.kappa a ≠ p) : xAt Q s p = 0 :=
  dif_neg fun ⟨a, ha⟩ => hp a ha

/-- The crossing at two neighbouring black strands. -/
theorem tauAt_cross {s : StendhalTriple lam ν} {a : Fin (Multiset.card ν - 1)} {p : ℕ}
    (h : s.Adjacent a) (hp : blackPos s.kappa (lo a) = p) : tauAt Q s p = cross Q lam a s h := by
  have he : ∃ a, s.Adjacent a ∧ blackPos s.kappa (lo a) = p := ⟨a, h, hp⟩
  rw [tauAt, dif_pos he]
  have key : ∀ a' (h' : s.Adjacent a'), a' = a → cross Q lam a' s h' = cross Q lam a s h := by
    rintro a' h' rfl
    rfl
  exact key _ _ <| Fin.ext <| by
    simpa using congrArg Fin.val
      ((blackPos_strictMono s.kappa).injective (he.choose_spec.2.trans hp.symm))

/-- The crossing at a red strand followed by a black one. -/
theorem tauAt_up {s t : StendhalTriple lam ν} {m : Fin l} {p : ℕ} (h : s.Step m t)
    (hp : redPos s.kappa m = p) : tauAt Q s p = up Q lam h := by
  have he : ∃ x : Fin l × StendhalTriple lam ν, s.Step x.1 x.2 ∧ redPos s.kappa x.1 = p :=
    ⟨(m, t), h, hp⟩
  rw [tauAt, dif_neg fun ⟨a, _, ha⟩ => blackPos_ne_redPos s.kappa (lo a) m (ha.trans hp.symm),
    dif_pos he]
  have key : ∀ x : Fin l × StendhalTriple lam ν, ∀ h' : s.Step x.1 x.2,
      redPos s.kappa x.1 = p → up Q lam h' = up Q lam h := by
    rintro ⟨m', t'⟩ h' hp'
    obtain rfl : m' = m := (redPos_strictMono s.kappa).injective (hp'.trans hp.symm)
    obtain rfl : t' = t := h'.unique h
    rfl
  exact key _ _ he.choose_spec.2

/-- The crossing at a black strand followed by a red one. -/
theorem tauAt_down {r s : StendhalTriple lam ν} {m : Fin l} {p : ℕ} (h : r.Step m s)
    (hp : redPos r.kappa m = p) : tauAt Q s p = down Q lam h := by
  have he : ∃ x : Fin l × StendhalTriple lam ν, x.2.Step x.1 s ∧ redPos x.2.kappa x.1 = p :=
    ⟨(m, r), h, hp⟩
  rw [tauAt, dif_neg, dif_neg, dif_pos he]
  · have key : ∀ x : Fin l × StendhalTriple lam ν, ∀ h' : x.2.Step x.1 s,
        redPos x.2.kappa x.1 = p → down Q lam h' = down Q lam h := by
      rintro ⟨m', r'⟩ h' hp'
      obtain rfl : m' = m := (redPos_strictMono s.kappa).injective
        (by rw [h'.redPos_target, h.redPos_target, hp, hp'])
      obtain rfl : r' = r := h'.unique_left h
      rfl
    exact key _ _ he.choose_spec.2
  · rintro ⟨⟨m', t⟩, -, hm'⟩
    exact blackPos_ne_redPos s.kappa h.strand m'
      (by rw [h.blackPos_strand_target, hp]; exact hm'.symm)
  · rintro ⟨a, ha, ha'⟩
    exact blackPos_ne_redPos s.kappa (hi a) m (by rw [ha.blackPos_hi, ha', h.redPos_target, hp])

/-- Strands that do not exist do not cross. -/
theorem tauAt_eq_zero_of_le (s : StendhalTriple lam ν) {p : ℕ}
    (hp : Multiset.card ν + l ≤ p + 1) : tauAt Q s p = 0 := by
  rw [tauAt, dif_neg, dif_neg, dif_neg]
  · rintro ⟨⟨m, r⟩, h, rfl⟩
    have := redPos_lt s.kappa m
    rw [h.redPos_target] at this
    omega
  · rintro ⟨⟨m, t⟩, h, rfl⟩
    have := blackPos_lt s.kappa h.strand
    rw [h.blackPos_strand] at this
    omega
  · rintro ⟨a, h, rfl⟩
    have := blackPos_lt s.kappa (hi a)
    rw [h.blackPos_hi] at this
    omega

/-- Two red strands do not cross. -/
theorem tauAt_eq_zero_of_red (s : StendhalTriple lam ν) {p : ℕ}
    (h1 : s.word[p]? = some none) (h2 : s.word[p + 1]? = some none) : tauAt Q s p = 0 := by
  rw [tauAt, dif_neg, dif_neg, dif_neg]
  · rintro ⟨⟨m, r⟩, h, rfl⟩
    rw [← h.blackPos_strand_target, getElem?_blackPos] at h1
    simp at h1
  · rintro ⟨⟨m, t⟩, h, rfl⟩
    rw [← h.blackPos_strand, getElem?_blackPos] at h2
    simp at h2
  · rintro ⟨a, h, rfl⟩
    rw [getElem?_blackPos] at h1
    simp at h1

/-- A property of the crossing in a position holds if it holds in the three cases with a crossing
and for zero. -/
theorem tauAt_induction (s : StendhalTriple lam ν) (p : ℕ)
    {P : StendhalAlgebra Q lam ν → Prop}
    (hc : ∀ a (h : s.Adjacent a), blackPos s.kappa (lo a) = p → P (cross Q lam a s h))
    (hu : ∀ m t (h : s.Step m t), redPos s.kappa m = p → P (up Q lam h))
    (hd : ∀ m (r : StendhalTriple lam ν) (h : r.Step m s), redPos r.kappa m = p → P (down Q lam h))
    (h0 : (Multiset.card ν + l ≤ p + 1 ∨ s.word[p]? = some none ∧ s.word[p + 1]? = some none) →
      P 0) : P (tauAt Q s p) := by
  by_cases hp : p + 1 < Multiset.card ν + l
  · rcases pair_cases s hp with ⟨a, h, ha⟩ | ⟨m, t, h, hm⟩ | ⟨m, r, h, hm⟩ | h
    · rw [tauAt_cross Q h ha]; exact hc a h ha
    · rw [tauAt_up Q h hm]; exact hu m t h hm
    · rw [tauAt_down Q h hm]; exact hd m r h hm
    · rw [tauAt_eq_zero_of_red Q s h.1 h.2]; exact h0 (.inr h)
  · rw [tauAt_eq_zero_of_le Q s (not_lt.1 hp)]; exact h0 (.inl (not_lt.1 hp))

/-- The dot in a position starts at its triple. -/
theorem xAt_mul_idem (s : StendhalTriple lam ν) (p : ℕ) :
    xAt Q s p * idem Q lam s = xAt Q s p := by
  rw [xAt]
  split_ifs with h
  · exact dot_mul_idem Q lam _ s
  · exact zero_mul _

/-- The dot in a position ends at its triple. -/
theorem idem_mul_xAt (s : StendhalTriple lam ν) (p : ℕ) :
    idem Q lam s * xAt Q s p = xAt Q s p := by
  rw [xAt]
  split_ifs with h
  · exact idem_mul_dot Q lam _ s
  · exact mul_zero _

/-- The crossing in a position starts at its triple. -/
theorem tauAt_mul_idem (s : StendhalTriple lam ν) (p : ℕ) :
    tauAt Q s p * idem Q lam s = tauAt Q s p :=
  tauAt_induction Q s p (P := fun x => x * idem Q lam s = x)
    (fun a h _ => cross_mul_idem Q lam a s h) (fun _ _ h _ => up_mul_idem Q lam h)
    (fun _ _ h _ => down_mul_idem Q lam h) (fun _ => zero_mul _)

/-- The crossing in a position ends at the triple with the two strands exchanged. -/
theorem idem_mul_tauAt (s : StendhalTriple lam ν) (p : ℕ) :
    idem Q lam (s.swapPos p) * tauAt Q s p = tauAt Q s p :=
  tauAt_induction Q s p (P := fun x => idem Q lam (s.swapPos p) * x = x)
    (fun a h hp => by rw [← hp, h.swapPos_eq]; exact idem_mul_cross Q lam a s h)
    (fun m t h hp => by rw [← hp, h.swapPos_eq]; exact idem_mul_up Q lam h)
    (fun m r h hp => by rw [← hp, h.swapPos_eq']; exact idem_mul_down Q lam h)
    (fun _ => mul_zero _)

/-- The sum of the dots in a position, at one triple. -/
theorem xPos_mul_idem (s : StendhalTriple lam ν) (p : ℕ) :
    xPos Q lam ν p * idem Q lam s = xAt Q s p := by
  rw [xPos, finsetSum_mul, Finset.sum_eq_single s]
  · exact xAt_mul_idem Q s p
  · intro t _ ht
    rw [← xAt_mul_idem Q t p, mul_assoc, idem_mul_idem_of_ne Q lam ht, mul_zero]
  · simp

/-- The sum of the crossings in a position, at one triple. -/
theorem tauPos_mul_idem (s : StendhalTriple lam ν) (p : ℕ) :
    tauPos Q lam ν p * idem Q lam s = tauAt Q s p := by
  rw [tauPos, finsetSum_mul, Finset.sum_eq_single s]
  · exact tauAt_mul_idem Q s p
  · intro t _ ht
    rw [← tauAt_mul_idem Q t p, mul_assoc, idem_mul_idem_of_ne Q lam ht, mul_zero]
  · simp

/-- The dot after an element ending at a triple. -/
theorem xPos_mul_of_idem_mul {s : StendhalTriple lam ν} {y : StendhalAlgebra Q lam ν}
    (hy : idem Q lam s * y = y) (p : ℕ) : xPos Q lam ν p * y = xAt Q s p * y := by
  rw [← hy, ← mul_assoc, xPos_mul_idem, hy]

/-- The crossing after an element ending at a triple. -/
theorem tauPos_mul_of_idem_mul {s : StendhalTriple lam ν} {y : StendhalAlgebra Q lam ν}
    (hy : idem Q lam s * y = y) (p : ℕ) : tauPos Q lam ν p * y = tauAt Q s p * y := by
  rw [← hy, ← mul_assoc, tauPos_mul_idem, hy]

/-- The dot after a crossing. -/
theorem xPos_mul_tauAt (s : StendhalTriple lam ν) (p q : ℕ) :
    xPos Q lam ν p * tauAt Q s q = xAt Q (s.swapPos q) p * tauAt Q s q :=
  xPos_mul_of_idem_mul Q (idem_mul_tauAt Q s q) p

/-- A crossing after a crossing. -/
theorem tauPos_mul_tauAt (s : StendhalTriple lam ν) (p q : ℕ) :
    tauPos Q lam ν p * tauAt Q s q = tauAt Q (s.swapPos q) p * tauAt Q s q :=
  tauPos_mul_of_idem_mul Q (idem_mul_tauAt Q s q) p

/-- A crossing after a dot. -/
theorem tauPos_mul_xAt (s : StendhalTriple lam ν) (p q : ℕ) :
    tauPos Q lam ν p * xAt Q s q = tauAt Q s p * xAt Q s q :=
  tauPos_mul_of_idem_mul Q (idem_mul_xAt Q s q) p

/-- A dot after a dot. -/
theorem xPos_mul_xAt (s : StendhalTriple lam ν) (p q : ℕ) :
    xPos Q lam ν p * xAt Q s q = xAt Q s p * xAt Q s q :=
  xPos_mul_of_idem_mul Q (idem_mul_xAt Q s q) p

end StendhalAlgebra

end KLR

end
