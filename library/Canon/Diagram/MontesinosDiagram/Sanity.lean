/-
Tests for reduced and admissible Montesinos diagrams.
-/
import Canon.Diagram.Adequate
import Canon.Diagram.Alternating
import Canon.Diagram.Montesinos
import Canon.Diagram.MontesinosDiagram
import Canon.Diagram.TwistReduced
import Canon.Diagram.UpperPolyhedron.Sanity
import Canon.Lemmas.Diagram.Iso
import Canon.Lemmas.Diagram.Montesinos.Alternation
import Canon.Lemmas.Diagram.Montesinos.Rotation
import Canon.Lemmas.Diagram.RationalFraction
import Canon.Lemmas.Diagram.RationalShift
import Canon.Lemmas.FurtherTheory.Montesinos.TwistReduced
import Mathlib.RingTheory.Int.Basic

/-!
# Tests for `Canon.Diagram.MontesinosDiagram`

* Values: with all crossings at the right or on top a tangle is drawn as by
  `Diagram.rationalTangle`, so for slopes between `0` and `1` the admissible diagrams are the closed
  rows of such diagrams.
* Existence: every list of slopes that the definition admits has a reduced admissible diagram, by
  the Euclidean algorithm; pretzel link diagrams are examples.
* Sides: for `3/5` the vertical crossing is on top in an admissible diagram and the horizontal one
  at the right, for `-3/5` the horizontal one is at the left, and with one of them on the other side
  the diagram is only reduced.  In a tangle of slope `7/5` the sides are free.
* Failure: bad lists of slopes have no reduced diagram.  The crossings of one band may not be
  divided between its two sides, also in a tangle of slope `7/5`, where the theorem on guts would
  fail.
* Properties: a reduced diagram is alternating exactly if its slopes have one sign, and `A`-adequate
  if two are positive; the slopes may be rotated; with slopes of absolute value below one it is
  twist reduced; with positive slopes its two-edge loops lie in twist regions.  An admissible
  diagram with two slopes above `1` need not be twist reduced, although the source says so.
-/

namespace FurtherTheory.MontesinosDiagramSanity

open Diagram

/-- The cyclic sum of the tangles with the bands `bs`. -/
def row (bs : List (List (ℤ × Bool))) : PD :=
  numerator ((bs.map (bandTangle true)).foldr tangleSum zeroTangle)

/-- With all crossings at the right or on top a drawing is the diagram `Diagram.rationalTangle` of
the continued fraction, whichever band comes first. -/
theorem bandTangle_right_top (h : Bool) (a : List ℤ) :
    bandTangle h (a.map fun x => (x, true)) = rationalAux h a := by
  induction a generalizing h with
  | nil => cases h <;> rfl
  | cons x a ih => cases h <;> simp [bandTangle, rationalAux, ih]

/-- The arcs at the crossings and at the ends, and the strands in front, as lists. -/
def arcList (T : TangleB.PD 2 2) :
    List ((ℕ × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2)) × List Bool :=
  (((((List.finRange T.numCrossings).product [(0 : ZMod 4), 1, 2, 3]).map Sum.inl) ++
      [Sum.inr endSW, Sum.inr endSE, Sum.inr endNW, Sum.inr endNE]).map
      fun d => Sum.map (fun x : Fin T.numCrossings × ZMod 4 => (x.1.val, x.2)) id (T.edge d),
    (List.finRange T.numCrossings).map T.oddOver)

/-- A single crossing has no sides: added to the left or to the right of two horizontal arcs it
gives the same arcs, and likewise at the bottom or on top of two vertical arcs. -/
theorem singleCrossing : ∀ pos : Bool,
    arcList (leftTwist pos zeroTangle) = arcList (hTwist pos zeroTangle) ∧
      arcList (bottomTwist pos inftyTangle) = arcList (vTwist pos inftyTangle) := by
  intro pos
  cases pos <;> exact ⟨by decide +kernel, by decide +kernel⟩

/-- In the drawing of `3/5 = [0, 1, 1, 2]` with its horizontal crossing at the right this crossing
is met from the end SE, and from the end SW if it is at the left. -/
theorem bandTangle_sides :
    (bandTangle true [(0, true), (1, true), (1, true), (2, true)]).edge (Sum.inr endSE) =
        Sum.inl (⟨2, by decide +kernel⟩, 2) ∧
      (bandTangle true [(0, true), (1, true), (1, false), (2, true)]).edge (Sum.inr endSW) =
        Sum.inl (⟨2, by decide +kernel⟩, 1) := by
  decide +kernel

/-- The Euclidean algorithm: every rational number in `[0, 1)` is the value of a continued fraction
`[0, a₁, …]` with positive entries `aᵢ`. -/
theorem exists_positive_entries (n : ℕ) : ∀ s : ℚ, s.num.toNat = n → 0 ≤ s → s < 1 →
    ∃ a : List ℤ, (∀ x ∈ a, 0 < x) ∧ ((fraction a).2 : ℚ) = s * (fraction a).1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rintro s rfl hs hs1
    rcases hs.eq_or_lt with rfl | hs
    · exact ⟨[], by simp, by simp [fraction]⟩
    have hlt := Rat.fract_inv_num_lt_num_of_pos hs
    have hnum := Rat.num_pos.2 hs
    obtain ⟨a, ha, hv⟩ := ih _ (by omega) (Int.fract s⁻¹) rfl (Int.fract_nonneg _)
      (Int.fract_lt_one _)
    have hfl : 0 < ⌊s⁻¹⌋ := Int.floor_pos.2 ((one_le_inv₀ hs).2 hs1.le)
    refine ⟨⌊s⁻¹⌋ :: a, List.forall_mem_cons.2 ⟨hfl, ha⟩, ?_⟩
    have h := Int.floor_add_fract s⁻¹
    simp only [fraction, Int.cast_add, Int.cast_mul, hv, ← add_mul, h]
    field_simp

/-- The bands of a continued fraction with their crossings on the sides that admissibility asks
for. -/
def sided (right : Bool) : Bool → List ℤ → List (ℤ × Bool)
  | _, [] => []
  | true, x :: a => (x, right) :: sided right false a
  | false, x :: a => (x, true) :: sided right true a

/-- The sides are those that admissibility asks for. -/
theorem hasAdmissibleSides_sided (right : Bool) : ∀ (h : Bool) (a : List ℤ),
    HasAdmissibleSides right h (sided right h a)
  | _, [] => by simp [sided, HasAdmissibleSides]
  | true, _ :: a => ⟨rfl, hasAdmissibleSides_sided right false a⟩
  | false, _ :: a => ⟨rfl, hasAdmissibleSides_sided right true a⟩

/-- The entries of the bands. -/
theorem map_fst_sided (right : Bool) : ∀ (h : Bool) (a : List ℤ),
    (sided right h a).map Prod.fst = a
  | _, [] => by simp [sided]
  | true, x :: a => by simp [sided, map_fst_sided right false a]
  | false, x :: a => by simp [sided, map_fst_sided right true a]

/-- Every rational number has a constant-sign continued fraction. -/
theorem exists_entries (q : ℚ) : ∃ a : List ℤ, (∀ x ∈ a.tail, x ≠ 0) ∧
    (∀ x ∈ a, x ≠ 0 → (0 < x ↔ 0 < q)) ∧ ((fraction a).1 : ℚ) = q * (fraction a).2 := by
  have key : ∀ q : ℚ, 0 ≤ q → ∃ a : List ℤ, (∀ x ∈ a.tail, 0 < x) ∧ (∀ x ∈ a, 0 ≤ x) ∧
      ((fraction a).1 : ℚ) = q * (fraction a).2 := fun q hq => by
    obtain ⟨a, ha, hv⟩ := exists_positive_entries _ (Int.fract q) rfl (Int.fract_nonneg _)
      (Int.fract_lt_one _)
    refine ⟨⌊q⌋ :: a, ha,
      List.forall_mem_cons.2 ⟨Int.floor_nonneg.2 hq, fun x hx => (ha x hx).le⟩, ?_⟩
    have h := Int.floor_add_fract q
    simp only [fraction, Int.cast_add, Int.cast_mul, hv, ← add_mul, h]
  rcases lt_or_ge 0 q with hq | hq
  · obtain ⟨a, h₁, h₂, h₃⟩ := key q hq.le
    exact ⟨a, fun x hx => (h₁ x hx).ne', fun x hx hx0 =>
      iff_of_true (lt_of_le_of_ne (h₂ x hx) hx0.symm) hq, h₃⟩
  · obtain ⟨a, h₁, h₂, h₃⟩ := key (-q) (neg_nonneg.2 hq)
    obtain ⟨ε, -, h⟩ := fraction_map_neg a
    refine ⟨a.map Neg.neg, fun x hx => ?_, fun x hx hx0 => ?_, ?_⟩
    · rw [← List.map_tail, List.mem_map] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      exact neg_ne_zero.2 (h₁ y hy).ne'
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact iff_of_false (by have := h₂ y hy; omega) hq.not_gt
    · rw [h]
      push_cast
      rw [h₃]
      ring

/-- The bands of a constant-sign continued fraction, with any sides. -/
theorem isConstantSign_of_map_fst {q : ℚ} {l : List (ℤ × Bool)} {a : List ℤ}
    (hl : l.map Prod.fst = a) (h₁ : ∀ x ∈ a.tail, x ≠ 0)
    (h₂ : ∀ x ∈ a, x ≠ 0 → (0 < x ↔ 0 < q)) (h₃ : ((fraction a).1 : ℚ) = q * (fraction a).2) :
    IsConstantSign q l := by
  subst hl
  rw [← List.map_tail, List.forall_mem_map] at h₁
  exact ⟨h₁, List.forall_mem_map.1 h₂, h₃⟩

/-- **Every list of slopes that the definition admits has a reduced admissible diagram.** -/
theorem exists_isAdmissibleMontesinos {r : List ℚ} (h₁ : 3 ≤ r.length) (h₂ : ∀ q ∈ r, q.den ≠ 1)
    (h₃ : (∀ q ∈ r, 0 < q) ∨ (∀ q ∈ r, q < 0) ∨ ∀ q ∈ r, |q| < 1) :
    ∃ P, IsAdmissibleMontesinos P r := by
  choose a ha₁ ha₂ ha₃ using exists_entries
  let f : ℚ → List (ℤ × Bool) := fun q => sided (decide (0 < q)) true (a q)
  have hf : ∀ q, IsConstantSign q (f q) := fun q =>
    isConstantSign_of_map_fst (map_fst_sided _ _ _) (ha₁ q) (ha₂ q) (ha₃ q)
  have key : ∀ R : ℚ → List (ℤ × Bool) → Prop, (∀ q, R q (f q)) →
      IsCyclicSum R (row (r.map f)) r := fun R hR => ⟨r.map f, by
    rw [List.forall₂_map_right_iff]
    exact List.forall₂_same.2 fun q _ => hR q, PD.Iso.refl _⟩
  exact ⟨_, ⟨h₁, h₂, h₃, key _ hf⟩, key _ fun q => ⟨hf q, fun _ => hasAdmissibleSides_sided _ _ _⟩⟩

/-- **Pretzel link diagrams** with at least three bands of at least two crossings each are reduced
admissible Montesinos diagrams. -/
theorem isAdmissibleMontesinos_pretzel {k : List ℤ} (h₁ : 3 ≤ k.length)
    (h₂ : ∀ n ∈ k, 2 ≤ |n|) :
    IsAdmissibleMontesinos (pretzel k) (k.map fun n : ℤ => (1 / n : ℚ)) := by
  have hone : ∀ n ∈ k, |(1 / n : ℚ)| < 1 := fun n hn => by
    have : (2 : ℚ) ≤ |(n : ℚ)| := by exact_mod_cast h₂ n hn
    rw [abs_div, abs_one, div_lt_one (by linarith)]
    linarith
  have hne : ∀ n ∈ k, n ≠ 0 := fun n hn h => by simpa [h] using h₂ n hn
  let f : ℤ → List (ℤ × Bool) := fun n => [(0, decide ((0 : ℚ) < 1 / n)), (n, true)]
  have hf : ∀ n ∈ k, IsConstantSign (1 / n : ℚ) (f n) := fun n hn =>
    ⟨by simpa [f] using hne n hn, by simp [f, hne n hn], by
      simp [f, fraction, hne n hn]⟩
  have hdraw : row (k.map f) = pretzel k := by
    rw [row, pretzel, closedRow, List.map_map, List.map_map]
    rfl
  have key : ∀ R : ℚ → List (ℤ × Bool) → Prop, (∀ n ∈ k, R (1 / n) (f n)) →
      IsCyclicSum R (pretzel k) (k.map fun n : ℤ => (1 / n : ℚ)) := fun R hR =>
    ⟨k.map f, by
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      exact List.forall₂_same.2 hR, by rw [← hdraw]; exact PD.Iso.refl _⟩
  refine ⟨⟨by simpa using h₁, ?_, .inr (.inr (by simpa using hone)), key _ hf⟩,
    key _ fun n hn => ⟨hf n hn, fun _ => ⟨rfl, rfl, trivial⟩⟩⟩
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  intro n hn hd
  obtain ⟨z, hz⟩ : ∃ z : ℤ, (1 / n : ℚ) = z := ⟨_, (Rat.den_eq_one_iff _).1 hd |>.symm⟩
  have h := hone n hn
  rw [hz] at h
  have hz0 : z = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h)
  simp [hz0, hne n hn] at hz

/-- Lists with two slopes, with an integer slope, or with mixed signs and a slope of absolute
value above `1` are those of no reduced diagram. -/
theorem not_isReducedMontesinos_slopes (P : PD) :
    ¬ IsReducedMontesinos P [1 / 2, 1 / 3] ∧ ¬ IsReducedMontesinos P [1, 1 / 2, 1 / 3] ∧
      ¬ IsReducedMontesinos P [4 / 3, 1 / 2, 4 / 7, -1 / 3] :=
  ⟨fun h => absurd h.1 (by simp), fun h => absurd (h.2 1 (by simp)) (by simp),
    fun h => absurd h.3 (by decide +kernel)⟩

/-- The constant-sign continued fractions `[0, 1, 1, 2]` of `3/5` and `[1, 2, 2]` of `7/5`; an inner
entry may not be zero, the entries must have the sign of the slope, and the value must be right. -/
theorem isConstantSign_values : (∀ s, IsConstantSign (3 / 5) [(0, s), (1, s), (1, s), (2, s)]) ∧
    (∀ s t, IsConstantSign (7 / 5) [(1, s), (2, t), (2, true)]) ∧
      ¬ IsConstantSign (1 / 2) [(0, true), (1, true), (0, true), (1, true)] ∧
        ¬ IsConstantSign (1 / 2) [(1, true), (-2, true)] ∧
          ¬ IsConstantSign (1 / 2) [(0, true), (3, true)] := by
  refine ⟨fun s => ⟨by simp, by norm_num, by norm_num [fraction]⟩,
    fun s t => ⟨by simp, by norm_num, by norm_num [fraction]⟩, fun h => ?_, fun h => ?_,
    fun h => ?_⟩
  · simpa using h.1 (0, true) (by simp)
  · simpa using (h.2.1 (-2, true) (by simp) (by simp)).2 (by norm_num)
  · have := h.2.2
    norm_num [fraction] at this

/-! ### Closed walks, which a relabelling keeps -/

/-- One step of a walk: along the arc, then `k` darts on at the crossing reached. -/
def walkStep (D : PD) (d : D.Dart) (k : ZMod 4) : D.Dart :=
  ((D.edge d).1, (D.edge d).2 + k)

/-- The number of darts from which the walk with the turns `w` closes; `[1, 1]` counts the
corners of bigons. -/
def closedWalks (w : List (ZMod 4)) (D : PD) : ℕ :=
  Fintype.card {d : D.Dart // w.foldl (walkStep D) d = d}

/-- Codes that differ by a relabelling have as many closed walks with given turns. -/
theorem closedWalks_eq_of_iso (w : List (ZMod 4)) {D D' : PD} (h : D.Iso D') :
    closedWalks w D = closedWalks w D' := by
  obtain ⟨e, r, hv⟩ := (PD.iso_iff D D').1 h
  have hs : ∀ d k, walkStep D' (hv.dartEquiv d) k = hv.dartEquiv (walkStep D d k) := fun d k => by
    rw [walkStep, hv.edge_dartEquiv]
    exact Prod.ext rfl (add_right_comm _ _ _)
  have hw : ∀ (w : List (ZMod 4)) d,
      w.foldl (walkStep D') (hv.dartEquiv d) = hv.dartEquiv (w.foldl (walkStep D) d) := fun w => by
    induction w with
    | nil => exact fun d => rfl
    | cons k w ih => exact fun d => by rw [List.foldl_cons, List.foldl_cons, hs, ih]
  exact Fintype.card_congr (Equiv.subtypeEquiv hv.dartEquiv fun d => by
    rw [hw]; exact hv.dartEquiv.injective.eq_iff.symm)

/-- The value of a list of bands without empty bands is a pair with positive numerator. -/
theorem fraction_pos : ∀ {l : List (ℕ × ℕ)}, (∀ b ∈ l, 0 < b.1 + b.2) →
    0 < (fraction (bandEntries true l)).1 ∧ 0 ≤ (fraction (bandEntries true l)).2 ∧
      (fraction (bandEntries true l)).2 ≤ (fraction (bandEntries true l)).1
  | [], _ => by simp [bandEntries, fraction]
  | b :: l, h => by
    obtain ⟨h1, h2, -⟩ := fraction_pos fun x hx => h x (List.mem_cons_of_mem _ hx)
    have hb : (1 : ℤ) ≤ ((b.1 + b.2 : ℕ) : ℤ) := by exact_mod_cast h b (by simp)
    simp only [bandEntries, List.map_cons, fraction, if_true] at h1 h2 ⊢
    exact ⟨by nlinarith, h1.le, by nlinarith⟩

/-- The bands of a positive slope `p/q` in lowest terms have the value `(p, q)`. -/
theorem fraction_bands {l : List (ℕ × ℕ)} {s : ℚ} (hs : 0 < s)
    (h : IsConstantSignBands s l) :
    fraction (bandEntries true l) = (s.num, (s.den : ℤ)) := by
  obtain ⟨ht, hd, hv⟩ := h
  simp only [decide_eq_true hs] at hd hv
  match l, ht with
  | [], _ => simp [bandEntries, fraction] at hd
  | b :: l, ht =>
    have hpos : 0 < (fraction (bandEntries true (b :: l))).2 := (fraction_pos ht).1
    have h2 := isCoprime_fraction (bandEntries true (b :: l))
    have hn := Rat.num_div_eq_of_coprime hpos (Int.isCoprime_iff_nat_coprime.1 h2)
    have hd' := Rat.den_div_eq_of_coprime hpos (Int.isCoprime_iff_nat_coprime.1 h2)
    rw [hv] at hn hd'
    exact Prod.ext hn.symm hd'.symm

/-- Peeling off one band of a value `(p, q)`. -/
theorem band_step {b : ℕ × ℕ} {l : List (ℕ × ℕ)} {p q : ℤ}
    (h : fraction (bandEntries true (b :: l)) = (p, q)) :
    (fraction (bandEntries true l)).1 = q ∧
      ((b.1 + b.2 : ℕ) : ℤ) * q + (fraction (bandEntries true l)).2 = p := by
  simp only [bandEntries, List.map_cons, fraction, if_true, Prod.mk.injEq] at h ⊢
  exact ⟨h.2, h.2 ▸ h.1⟩

/-- A list of non-empty bands of value `(1, 1)` is one band of one crossing. -/
theorem bands_one {l : List (ℕ × ℕ)} (hl : ∀ b ∈ l, 0 < b.1 + b.2)
    (h : fraction (bandEntries true l) = (1, 1)) : ∃ b, l = [b] ∧ b.1 + b.2 = 1 := by
  match l, hl with
  | [], _ => simp [bandEntries, fraction] at h
  | b :: l, hl =>
    have hb := hl b (by simp)
    obtain ⟨h1, h2⟩ := band_step h
    match l, hl with
    | [], _ => exact ⟨b, rfl, by simp [bandEntries, fraction] at h2; omega⟩
    | c :: l', hl =>
      have := fraction_pos (l := l') fun x hx => hl x (by simp [hx])
      have : 0 < (fraction (bandEntries true (c :: l'))).2 := this.1
      have hb' : (1 : ℤ) ≤ ((b.1 + b.2 : ℕ) : ℤ) := by exact_mod_cast hb
      omega

/-- A list of non-empty bands of value `(2, 1)` is a band of two crossings or two bands of one. -/
theorem bands_two {l : List (ℕ × ℕ)} (hl : ∀ b ∈ l, 0 < b.1 + b.2)
    (h : fraction (bandEntries true l) = (2, 1)) :
    (∃ b, l = [b] ∧ b.1 + b.2 = 2) ∨ ∃ b c, l = [b, c] ∧ b.1 + b.2 = 1 ∧ c.1 + c.2 = 1 := by
  match l, hl with
  | [], _ => simp [bandEntries, fraction] at h
  | b :: l, hl =>
    have hb : (1 : ℤ) ≤ ((b.1 + b.2 : ℕ) : ℤ) := by exact_mod_cast hl b (by simp)
    obtain ⟨h1, h2⟩ := band_step h
    match l, hl with
    | [], _ => exact .inl ⟨b, rfl, by simp [bandEntries, fraction] at h2; omega⟩
    | c :: l', hl =>
      have hl' : ∀ x ∈ c :: l', 0 < x.1 + x.2 := fun x hx => hl x (List.mem_cons_of_mem _ hx)
      have hq : 0 < (fraction (bandEntries true (c :: l'))).2 :=
        (fraction_pos (l := l') fun x hx => hl' x (by simp [hx])).1
      have hq' : (fraction (bandEntries true (c :: l'))).2 = 1 := by omega
      obtain ⟨d, hd, hd'⟩ := bands_one hl' (Prod.ext h1 hq')
      exact .inr ⟨b, d, by rw [hd], by omega, hd'⟩

/-- The placed bands of `1/2`. -/
theorem placed_half {l : List (ℕ × ℕ)} (h : IsConstantSignBands (1 / 2) l)
    (hp : IsPlaced true true l) :
    l ∈ [[(0, 0), (0, 2)], [(0, 0), (0, 1), (0, 1)]] := by
  have hv : fraction (bandEntries true l) = (1, 2) :=
    (fraction_bands (by norm_num) h).trans (by norm_num)
  match l, h with
  | [], h => simp [bandEntries, fraction] at hv
  | b :: l, h =>
    obtain ⟨h1, h2⟩ := band_step hv
    obtain ⟨-, h0, -⟩ := fraction_pos (l := l) h.1
    have hb : b.1 + b.2 = 0 := by omega
    rcases bands_two (l := l) h.1 (Prod.ext h1 (show _ = (1 : ℤ) by omega)) with
        ⟨c, rfl, hc⟩ | ⟨c, d, rfl, hc, hd⟩ <;>
      simp [IsPlaced, Prod.ext_iff] at hp ⊢ <;> omega

/-- Reversing all entries reverses the sign of the value. -/
theorem fraction_bandEntries_false (l : List (ℕ × ℕ)) :
    ∃ s : ℤ, s * s = 1 ∧ fraction (bandEntries false l) =
      (s * (fraction (bandEntries true l)).1, -(s * (fraction (bandEntries true l)).2)) := by
  induction l with
  | nil => exact ⟨1, rfl, by simp [bandEntries, fraction]⟩
  | cons b l ih =>
    obtain ⟨s, hs, h⟩ := ih
    refine ⟨-s, by rw [neg_mul_neg, hs], ?_⟩
    simp only [bandEntries, List.map_cons, fraction, if_true, Bool.false_eq_true, if_false] at h ⊢
    rw [h]
    exact Prod.ext (by ring) (by ring)

/-- The bands of a negative slope are those of its negative. -/
theorem isConstantSignBands_neg {q : ℚ} {l : List (ℕ × ℕ)} (hq : q < 0)
    (h : IsConstantSignBands q l) : IsConstantSignBands (-q) l := by
  obtain ⟨ht, hd, hv⟩ := h
  rw [decide_eq_false hq.not_gt] at hd hv
  obtain ⟨s, hs, he⟩ := fraction_bandEntries_false l
  have hs0 : (s : ℚ) ≠ 0 := Int.cast_ne_zero.2 fun h => by simp [h] at hs
  rw [he] at hd hv
  unfold IsConstantSignBands
  rw [decide_eq_true (neg_pos.2 hq)]
  refine ⟨ht, fun h0 => hd (by simp [h0]), ?_⟩
  rw [← hv]
  push_cast
  rw [div_neg, neg_neg, mul_div_mul_left _ _ hs0]

/-- The placed bands of `3/5`, with the horizontal crossings at the right or at the left. -/
theorem placed_three_fifths {l : List (ℕ × ℕ)} {right : Bool}
    (h : IsConstantSignBands (3 / 5) l) (hp : IsPlaced right true l) :
    l ∈ if right then [[(0, 0), (0, 1), (0, 1), (0, 2)], [(0, 0), (0, 1), (0, 1), (0, 1), (0, 1)]]
      else [[(0, 0), (0, 1), (1, 0), (0, 2)], [(0, 0), (0, 1), (1, 0), (0, 1), (1, 0)]] := by
  have hv : fraction (bandEntries true l) = (3, 5) :=
    (fraction_bands (by norm_num) h).trans (by norm_num)
  match l, h with
  | [], h => simp [bandEntries, fraction] at hv
  | [b], h => simp [bandEntries, fraction] at hv
  | [b, c], h =>
    obtain ⟨h1, h2⟩ := band_step hv
    simp [bandEntries, fraction] at h1 h2
    omega
  | b :: c :: d :: l, h =>
    obtain ⟨h1, h2⟩ := band_step hv
    obtain ⟨-, h0, -⟩ := fraction_pos (l := c :: d :: l) h.1
    have hb : (fraction (bandEntries true (c :: d :: l))).2 = 3 := by omega
    obtain ⟨h3, h4⟩ := band_step (Prod.ext h1 hb : _ = ((5 : ℤ), (3 : ℤ)))
    have hc0 := h.1 c (by simp)
    obtain ⟨-, h5, h5'⟩ := fraction_pos (l := d :: l) fun x hx => h.1 x (List.mem_cons_of_mem c hx)
    have hc : (fraction (bandEntries true (d :: l))).2 = 2 := by omega
    obtain ⟨h6, h7⟩ := band_step (Prod.ext h3 hc : _ = ((3 : ℤ), (2 : ℤ)))
    have hd0 := h.1 d (by simp)
    have hl : ∀ x ∈ l, 0 < x.1 + x.2 := fun x hx => h.1 x (by simp [hx])
    obtain ⟨-, h8, h8'⟩ := fraction_pos hl
    have hd : (fraction (bandEntries true l)).2 = 1 := by omega
    rcases bands_two hl (Prod.ext h6 hd) with ⟨x, rfl, hx⟩ | ⟨x, y, rfl, hx, hy⟩ <;>
      cases right <;> simp [IsPlaced, Prod.ext_iff] at hp ⊢ <;> omega

/-- The drawings of slopes `q`, `1/2`, `1/2` in which the tangle of `q` is placed have this many
closed walks with the turns `1, 2, 2, 3`. -/
theorem closedWalks_placed {q : ℚ} {n : ℕ} {P : PD} {A : List (List (ℕ × ℕ))}
    (hA : ∀ l, IsConstantSignBands q l → IsPlaced (decide (0 < q)) true l → l ∈ A)
    (hn : ∀ a ∈ A, ∀ b ∈ [[(0, 0), (0, 2)], [(0, 0), (0, 1), (0, 1)]],
      ∀ c ∈ [[(0, 0), (0, 2)], [(0, 0), (0, 1), (0, 1)]],
        closedWalks [1, 2, 2, 3] (montesinosDrawing [q, 1 / 2, 1 / 2] [a, b, c]) = n)
    (hq : |q| < 1) (h : IsAdmissibleMontesinos P [q, 1 / 2, 1 / 2]) :
    closedWalks [1, 2, 2, 3] P = n := by
  obtain ⟨bs, hbs, hiso⟩ := h.exists_bands
  obtain ⟨a, t, ha, ht, rfl⟩ := List.forall₂_cons_left_iff.1 hbs
  obtain ⟨b, t', hb, ht', rfl⟩ := List.forall₂_cons_left_iff.1 ht
  obtain ⟨c, t'', hc, ht'', rfl⟩ := List.forall₂_cons_left_iff.1 ht'
  rw [List.forall₂_nil_left_iff.1 ht''] at hiso
  rw [← closedWalks_eq_of_iso _ hiso]
  refine hn a (hA a ha.1 (ha.2 hq)) b (placed_half hb.1 ?_) c (placed_half hc.1 ?_)
  · simpa using hb.2 (by norm_num [abs_of_pos])
  · simpa using hc.2 (by norm_num [abs_of_pos])

/-- The bands `[0, 2]` of the slope `1/2`. -/
theorem half (s : Bool) : IsConstantSign (1 / 2) [(0, s), (2, true)] :=
  ⟨by simp, by norm_num, by norm_num [fraction]⟩

/-- The drawing of slopes `3/5 = [0, 1, 1, 2]`, `1/2`, `1/2` in which the outer vertical crossing of
the first tangle is on top if `s` is true and at the bottom if not, and its horizontal crossing is
at the right if `t` is true and at the left if not. -/
def threeFifths (s t : Bool) : PD :=
  row [[(0, true), (1, s), (1, t), (2, true)], [(0, true), (2, true)], [(0, true), (2, true)]]

/-- In an admissible diagram with a tangle of slope `3/5` the vertical crossing is on top and the
horizontal one at the right.  With one of them on the other side the diagram is reduced and not
admissible. -/
theorem isAdmissibleMontesinos_three_fifths :
    IsAdmissibleMontesinos (threeFifths true true) [3 / 5, 1 / 2, 1 / 2] ∧
      ∀ s t, IsReducedMontesinos (threeFifths s t) [3 / 5, 1 / 2, 1 / 2] ∧
        (s ≠ t → ¬ IsAdmissibleMontesinos (threeFifths s t) [3 / 5, 1 / 2, 1 / 2]) := by
  have h35 : ∀ s t, IsConstantSign (3 / 5) [(0, true), (1, s), (1, t), (2, true)] :=
    fun s t => ⟨by simp, by norm_num, by norm_num [fraction]⟩
  have hred : ∀ s t, IsReducedMontesinos (threeFifths s t) [3 / 5, 1 / 2, 1 / 2] := fun s t =>
    ⟨by simp, by decide +kernel, by decide +kernel, _,
      .cons (h35 s t) (.cons (half _) (.cons (half _) .nil)), PD.Iso.refl _⟩
  have hp : decide ((0 : ℚ) < 3 / 5) = true := by decide +kernel
  refine ⟨⟨hred _ _, _, .cons ⟨h35 true true, fun _ => ?_⟩ (.cons ⟨half true, fun _ => ?_⟩
    (.cons ⟨half true, fun _ => ?_⟩ .nil)), PD.Iso.refl _⟩, fun s t => ⟨hred s t, fun hst h => ?_⟩⟩
  · simp [HasAdmissibleSides]
  · simp [HasAdmissibleSides]
  · simp [HasAdmissibleSides]
  · have := closedWalks_placed (n := 2) (fun l hl hp' => placed_three_fifths (right := true) hl
      (by rwa [hp] at hp')) (by decide +kernel) (by norm_num [abs_of_pos]) h
    clear h
    revert s t
    decide +kernel

/-- For the slope `-3/5 = [0, -1, -1, -2]` the horizontal crossing is at the left in an admissible
diagram.  With it at the right the diagram is reduced and not admissible. -/
theorem isAdmissibleMontesinos_neg_three_fifths :
    IsAdmissibleMontesinos (row [[(0, false), (-1, true), (-1, false), (-2, true)],
        [(0, true), (2, true)], [(0, true), (2, true)]]) [-3 / 5, 1 / 2, 1 / 2] ∧
      IsReducedMontesinos (row [[(0, false), (-1, true), (-1, true), (-2, true)],
        [(0, true), (2, true)], [(0, true), (2, true)]]) [-3 / 5, 1 / 2, 1 / 2] ∧
      ¬ IsAdmissibleMontesinos (row [[(0, false), (-1, true), (-1, true), (-2, true)],
        [(0, true), (2, true)], [(0, true), (2, true)]]) [-3 / 5, 1 / 2, 1 / 2] := by
  have h35 : ∀ s, IsConstantSign (-3 / 5) [(0, false), (-1, true), (-1, s), (-2, true)] :=
    fun s => ⟨by simp, by norm_num, by norm_num [fraction]⟩
  have hred : ∀ s, IsReducedMontesinos (row [[(0, false), (-1, true), (-1, s), (-2, true)],
      [(0, true), (2, true)], [(0, true), (2, true)]]) [-3 / 5, 1 / 2, 1 / 2] := fun s =>
    ⟨by simp, by decide +kernel, by decide +kernel, _,
      .cons (h35 s) (.cons (half _) (.cons (half _) .nil)), PD.Iso.refl _⟩
  have hp : decide ((0 : ℚ) < -3 / 5) = false := by decide +kernel
  refine ⟨⟨hred false, _, .cons ⟨h35 false, fun _ => ?_⟩ (.cons ⟨half true, fun _ => ?_⟩
    (.cons ⟨half true, fun _ => ?_⟩ .nil)), PD.Iso.refl _⟩, hred true, fun h => ?_⟩
  · simp [HasAdmissibleSides]
  · simp [HasAdmissibleSides]
  · simp [HasAdmissibleSides]
  · have := closedWalks_placed (n := 0) (fun l hl hp' => placed_three_fifths (right := false)
      (by simpa [neg_div] using isConstantSignBands_neg (by norm_num) hl) (by rwa [hp] at hp'))
      (by decide +kernel) (by norm_num [abs_of_neg]) h
    revert this
    decide +kernel

/-- In a tangle of slope above `1` the sides are free: in the tangle of `7/5 = [1, 2, 2]` the
horizontal crossing may be at the left or at the right, and the two vertical crossings may be on top
or at the bottom. -/
theorem isAdmissibleMontesinos_free (s t : Bool) :
    IsAdmissibleMontesinos (row [[(1, s), (2, t), (2, true)], [(0, true), (2, true)],
      [(0, true), (2, true)]]) [7 / 5, 1 / 2, 1 / 2] := by
  have h75 : IsConstantSign (7 / 5) [(1, s), (2, t), (2, true)] := isConstantSign_values.2.1 s t
  have h12 : |(1 / 2 : ℚ)| < 1 →
      HasAdmissibleSides (decide ((0 : ℚ) < 1 / 2)) true [(0, true), (2, true)] := fun _ => by
    simp [HasAdmissibleSides]
  exact ⟨⟨by simp, by decide +kernel, by decide +kernel, _,
      .cons h75 (.cons (half _) (.cons (half _) .nil)), PD.Iso.refl _⟩, _,
    .cons ⟨h75, fun h => absurd h (by norm_num [abs_of_pos])⟩
      (.cons ⟨half _, h12⟩ (.cons ⟨half _, h12⟩ .nil)), PD.Iso.refl _⟩

/-- Likewise the horizontal crossings in two tangles of slope `3/2 = [1, 2]` may be at the left or
at the right.  If they are at the right of the first tangle and at the left of the second one, they
bound a bigon. -/
theorem isAdmissibleMontesinos_free_horizontal (s t : Bool) :
    IsAdmissibleMontesinos (row [[(1, s), (2, true)], [(1, t), (2, true)], [(0, true), (2, true)]])
      [3 / 2, 3 / 2, 1 / 2] := by
  have h32 : ∀ s, IsConstantSign (3 / 2) [(1, s), (2, true)] := fun s =>
    ⟨by simp, by norm_num, by norm_num [fraction]⟩
  have h' : ∀ s, |(3 / 2 : ℚ)| < 1 → HasAdmissibleSides (decide ((0 : ℚ) < 3 / 2)) true
      [(1, s), (2, true)] := fun s h => absurd h (by norm_num [abs_of_pos])
  exact ⟨⟨by simp, by decide +kernel, by decide +kernel, _,
      .cons (h32 s) (.cons (h32 t) (.cons (half _) .nil)), PD.Iso.refl _⟩, _,
    .cons ⟨h32 s, h' s⟩ (.cons ⟨h32 t, h' t⟩
      (.cons ⟨half _, fun _ => by simp [HasAdmissibleSides]⟩ .nil)), PD.Iso.refl _⟩

/-- **Twist regions.**  A reduced diagram whose slopes have absolute value below `1` is twist
reduced.  If all slopes are positive, every two-edge loop of the all-`A` state graph lies in one
twist region. -/
theorem twistRegions {P : PD} {r : List ℚ} (h : IsReducedMontesinos P r) :
    ((∀ q ∈ r, |q| < 1) → IsTwistReduced P) ∧
      ((∀ q ∈ r, 0 < q) → P.TwoEdgeLoopsInTwistRegions) :=
  ⟨h.isTwistReduced, h.twoEdgeLoopsInTwistRegions⟩

/-- A property that the two crossings of each bigon share is constant on twist regions. -/
theorem iff_of_sameTwistRegion {D : PD} (p : D.Crossing → Prop)
    (h : ∀ c c', D.BoundBigon c c' → (p c ↔ p c')) {c c' : D.Crossing}
    (hc : D.SameTwistRegion c c') : p c ↔ p c' :=
  (Equivalence.eqvGen_iff (r := fun c c' => p c ↔ p c') ⟨fun _ => Iff.rfl, Iff.symm, Iff.trans⟩).1
    (hc.mono h)

/-- The source remarks that every reduced admissible diagram is twist reduced.  With two slopes
above `1` this can fail: the two horizontal crossings at the right of the first tangle of slope
`5/2` are twist equivalent to those of the second one, and other crossings lie between them. -/
theorem isAdmissibleMontesinos_not_isTwistReduced :
    IsAdmissibleMontesinos (row [[(2, true), (2, true)], [(2, true), (2, true)],
        [(0, true), (2, true)]]) [5 / 2, 5 / 2, 1 / 2] ∧
      ¬ IsTwistReduced (row [[(2, true), (2, true)], [(2, true), (2, true)],
        [(0, true), (2, true)]]) := by
  have h52 : IsConstantSign (5 / 2) [(2, true), (2, true)] :=
    ⟨by simp, by norm_num, by norm_num [fraction]⟩
  have h' : |(5 / 2 : ℚ)| < 1 → HasAdmissibleSides (decide ((0 : ℚ) < 5 / 2)) true
      [(2, true), (2, true)] := fun h => absurd h (by norm_num [abs_of_pos])
  refine ⟨⟨⟨by simp, by decide +kernel, by decide +kernel, _,
      .cons h52 (.cons h52 (.cons (half _) .nil)), PD.Iso.refl _⟩, _,
    .cons ⟨h52, h'⟩ (.cons ⟨h52, h'⟩ (.cons ⟨half _, fun _ => by simp [HasAdmissibleSides]⟩ .nil)),
      PD.Iso.refl _⟩, fun h => ?_⟩
  have h₁ := (h ⟨2, by decide +kernel⟩ ⟨6, by decide +kernel⟩).1 (by decide +kernel)
  simpa using iff_of_sameTwistRegion (fun c => c.val < 4) (by decide +kernel) h₁

/-- The drawing of slopes `7/5`, `1/2`, `1/2` in which the band of two vertical crossings of
`7/5 = [1, 2, 2]` has one crossing on top and one at the bottom. -/
def dividedDrawing : PD :=
  numerator (tangleSum
    (leftTwist true (bottomTwist true (vTwist true (bandTangle true [(2, true)]))))
    (tangleSum (bandTangle true [(0, true), (2, true)])
      (tangleSum (bandTangle true [(0, true), (2, true)]) zeroTangle)))

/-- **A band may not be divided.**  The two crossings of the divided band join the same two circles
of the all-`A` state, but they are not in one twist region.  So the drawing is not a reduced diagram
with these slopes. -/
theorem not_isReducedMontesinos_dividedDrawing :
    ¬ IsReducedMontesinos dividedDrawing [7 / 5, 1 / 2, 1 / 2] := fun h => by
  have h₁ := (twistRegions h).2 (by norm_num) ⟨2, by decide +kernel⟩ ⟨3, by decide +kernel⟩ _ _ rfl
    (by
      show s(_, _) = s(_, _)
      decide +kernel)
  simpa using iff_of_sameTwistRegion (fun c => c.val = 2) (by decide +kernel) h₁

/-- **The theorem on guts, as we formalise it, fails for a divided band.**  As we read it, no complex disc is needed, but
here one is: the crossings of the divided band are two ideal vertices at which the same shaded faces
meet, and no chain of white bigons joins them. -/
theorem complexDiscNumber_dividedDrawing : complexDiscNumber dividedDrawing = 1 :=
  UpperPolyhedronTest.complexDiscNumber_eq_of_card (isWhiteFaceWalk_regionWalk (by decide +kernel))
    8 (by decide +kernel) (by decide +kernel) 3 (by decide +kernel) 2 (by decide +kernel)
    (by decide +kernel)

/-- A reduced Montesinos diagram is alternating exactly if its slopes have one sign. -/
theorem isAlternating_iff {P : PD} {r : List ℚ} (h : IsReducedMontesinos P r) :
    P.IsAlternating ↔ (∀ q ∈ r, 0 < q) ∨ ∀ q ∈ r, q < 0 :=
  h.isAlternating_iff

/-- Two tangles of positive slope make the diagram `A`-adequate; one does not, as the pretzel
diagram `P(-2, -2, 2)` shows. -/
theorem isAAdequate :
    (∀ {P : PD} {r : List ℚ}, IsReducedMontesinos P r → 2 ≤ r.countP (fun q => 0 < q) →
      P.IsAAdequate) ∧
    IsReducedMontesinos (pretzel [-2, -2, 2]) [1 / (-2 : ℤ), 1 / (-2 : ℤ), 1 / (2 : ℤ)] ∧
      ¬ (pretzel [-2, -2, 2]).IsAAdequate :=
  ⟨fun h => h.isAAdequate, (isAdmissibleMontesinos_pretzel (by simp) (by simp)).1,
    by decide +kernel⟩

/-- The slopes may be listed from any place of their cycle. -/
theorem rotate {P : PD} {r : List ℚ} (n : ℕ) :
    (IsReducedMontesinos P r → IsReducedMontesinos P (r.rotate n)) ∧
      (IsAdmissibleMontesinos P r → IsAdmissibleMontesinos P (r.rotate n)) :=
  ⟨fun h => h.rotate n, fun h => h.rotate n⟩

/-- For a positive slope below one admissibility asks for all crossings at the right or on top. -/
theorem hasAdmissibleSides_true_iff {h : Bool} {l : List (ℤ × Bool)} :
    HasAdmissibleSides true h l ↔ l = (l.map Prod.fst).map fun x => (x, true) := by
  induction l generalizing h with
  | nil => simp [HasAdmissibleSides]
  | cons b l ih => cases h <;> simp [HasAdmissibleSides, ih, Prod.ext_iff]

/-- For slopes between `0` and `1` the admissible diagrams are the closed rows of the diagrams
`Diagram.rationalTangle` of continued fractions of the slopes with positive entries. -/
theorem isAdmissibleMontesinos_iff_closedRow {P : PD} {r : List ℚ} (hr : 3 ≤ r.length)
    (h01 : ∀ q ∈ r, 0 < q ∧ q < 1) :
    IsAdmissibleMontesinos P r ↔ ∃ a, List.Forall₂ (fun q a => ∃ t : List ℤ, a = 0 :: t ∧
      (∀ x ∈ t, 0 < x) ∧ ((fraction a).1 : ℚ) = q * (fraction a).2) r a ∧ (closedRow a).Iso P := by
  have habs : ∀ q ∈ r, |q| < 1 := fun q hq => abs_lt.2 ⟨by linarith [(h01 q hq).1], (h01 q hq).2⟩
  have hden : ∀ q ∈ r, q.den ≠ 1 := fun q hq hd => by
    have hz := (Rat.den_eq_one_iff q).1 hd
    have := h01 q hq
    rw [← hz] at this
    have h₁ : 0 < q.num := by exact_mod_cast this.1
    have h₂ : q.num < 1 := by exact_mod_cast this.2
    omega
  constructor
  · rintro ⟨-, bs, hbs, hiso⟩
    have hbs' := (List.forall₂_and_left r bs).2 ⟨fun q hq => hq, hbs⟩
    have hside : ∀ l ∈ bs, l = (l.map Prod.fst).map fun x => (x, true) := fun l hl => by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hl
      obtain ⟨hlen, hget⟩ := List.forall₂_iff_get.1 hbs'
      obtain ⟨hq, -, h⟩ := hget i (by omega) hi
      have h := h (habs _ hq)
      rw [decide_eq_true (h01 _ hq).1] at h
      exact hasAdmissibleSides_true_iff.1 h
    refine ⟨bs.map (List.map Prod.fst), List.forall₂_map_right_iff.2 (hbs'.imp fun q l h => ?_), ?_⟩
    · obtain ⟨hq, hl, -⟩ := h
      obtain ⟨b, l', he, -, ht, -, h0⟩ :=
        Montesinos.shape_of_isConstantSignBands (isConstantSignBands_map_bandPair hl) (hden q hq)
      obtain ⟨h₁, h₂, h₃⟩ := hl
      cases l with
      | nil => simp at he
      | cons c l =>
        obtain ⟨rfl, -⟩ := List.cons.inj he
        have hc : c.1 = 0 := by
          have := h0 (habs q hq)
          rwa [bandPair_add, Int.natAbs_eq_zero] at this
        refine ⟨l.map Prod.fst, by rw [List.map_cons, hc], List.forall_mem_map.2 fun x hx => ?_, h₃⟩
        exact (h₂ x (List.mem_cons_of_mem _ hx) (h₁ x hx)).2 (h01 q hq).1
    · have : (bs.map (List.map Prod.fst)).map rationalTangle = bs.map (bandTangle true) := by
        rw [List.map_map]
        refine List.map_congr_left fun l hl => ?_
        conv_rhs => rw [hside l hl, bandTangle_right_top]
        rfl
      rwa [closedRow, this]
  · rintro ⟨a, ha, hiso⟩
    have ha' := (List.forall₂_and_left r a).2 ⟨fun q hq => hq, ha⟩
    have hP : (row (a.map fun a => a.map fun x => (x, true))).Iso P := by
      have : (a.map fun a => a.map fun x => (x, true)).map (bandTangle true) =
          a.map rationalTangle := by
        rw [List.map_map]
        exact List.map_congr_left fun l _ => bandTangle_right_top true l
      rwa [row, this]
    have hbs : List.Forall₂ (fun q l => IsConstantSign q l ∧
        (|q| < 1 → HasAdmissibleSides (decide (0 < q)) true l)) r
          (a.map fun a => a.map fun x => (x, true)) := by
      rw [List.forall₂_map_right_iff]
      refine ha'.imp fun q l => ?_
      rintro ⟨hq, t, rfl, ht, hv⟩
      have hfst : ((0 :: t).map fun x => (x, true)).map Prod.fst = 0 :: t := by
        rw [List.map_map]
        exact List.map_id _
      refine ⟨isConstantSign_of_map_fst hfst (fun x hx => (ht x hx).ne') ?_ hv, fun _ => ?_⟩
      · exact fun x hx hx0 => iff_of_true ((List.mem_cons.1 hx).elim (absurd · hx0) (ht x))
          (h01 q hq).1
      · rw [decide_eq_true (h01 q hq).1, hasAdmissibleSides_true_iff, hfst]
    exact ⟨⟨hr, hden, .inr (.inr habs), _, hbs.imp fun _ _ h => h.1, hP⟩, _, hbs, hP⟩

end FurtherTheory.MontesinosDiagramSanity
