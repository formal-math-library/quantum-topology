/-
The second and third moves of cables with boxes on their bands.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.BandBoxes
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.CableSlide

/-!
# Moves of cables with boxes on their bands

In the monoid of tangle complexes up to homotopy, a product of boxes on all bands is absorbed by
whatever the caps inside the bands kill, and crossings of cables keep complexes killed.  So boxes
may be put between crossings of cables freely, and the moves of cables become those of cables with
boxes.

## Main results

* `BarNatan.StackClass.IsBox.isBandAbsorbed`: absorption.
* `BarNatan.LetterMoves.banded_cancel`, `BarNatan.LetterMoves.banded_braid`: the two moves.
-/

open CategoryTheory Limits HomologicalComplex

noncomputable section

namespace BarNatan

variable {R : Type} [CommRing R] {N m : ℕ}

namespace StackClass

/-- The class of a box on the band that starts at `o`. -/
def IsBox (m o : ℕ) (b : StackClass R N) : Prop :=
  ∃ A, IsBandBox m o A ∧ StackClass.mk A = b

/-- A box is absorbed by what the caps in its band kill. -/
theorem IsBox.mul_eq {o : ℕ} {b x : StackClass R N} (hb : IsBox m o b)
    (hx : ∀ i, o ≤ i → i + 1 < o + m → x.KilledAt i) : b * x = x := by
  obtain ⟨A, hA, rfl⟩ := hb
  induction x using Quotient.ind with | _ X =>
  refine StackClass.mk_eq_mk.2 (A.nonempty_stack_of_arcs X hA.isZero_of_pos ?_)
  obtain ⟨z, hs, hz, hy⟩ := hA.exists_identity
  refine ⟨z, hs, hz, fun y hne => ?_⟩
  obtain ⟨i, hi, h₀, h₁, harc⟩ := hy y hne
  exact ⟨i, hi, StackClass.killedAt_mk.1 (hx i h₀ h₁), harc⟩

/-- Caps in its band kill a box and what is below it. -/
theorem IsBox.killedAt_mul {o i : ℕ} {b : StackClass R N} (hb : IsBox m o b) (h₀ : o ≤ i)
    (h₁ : i + 1 < o + m) (x : StackClass R N) : (b * x).KilledAt i := by
  obtain ⟨A, hA, rfl⟩ := hb
  induction x using Quotient.ind with | _ X =>
  exact ⟨A.stack X, rfl, (hA.killed i h₀ h₁).stack_left X⟩

/-- Caps outside its band that kill what is below a box kill the product. -/
theorem IsBox.killedAt_mul_of_killedAt {o i : ℕ} {b x : StackClass R N} (hb : IsBox m o b)
    (hi : i + 1 < o ∨ o + m ≤ i) (hx : x.KilledAt i) : (b * x).KilledAt i := by
  obtain ⟨A, hA, rfl⟩ := hb
  induction x using Quotient.ind with | _ X =>
  exact ⟨A.stack X, rfl, (StackClass.killedAt_mk.1 hx).stack_right A fun y u hu =>
    hA.straight y u (by omega)⟩

/-- A class that is absorbed by whatever the caps inside the bands kill. -/
def IsBandAbsorbed (m : ℕ) (B : StackClass R N) : Prop :=
  ∀ x : StackClass R N, x.KilledBands m → B * x = x

/-- Products of absorbed classes are absorbed. -/
theorem IsBandAbsorbed.mul {B B' : StackClass R N} (h : IsBandAbsorbed m B)
    (h' : IsBandAbsorbed m B') : IsBandAbsorbed m (B * B') := fun x hx => by
  rw [mul_assoc, h' x hx, h x hx]

/-- A product of boxes, one on each band. -/
def IsBandFull (m r : ℕ) (B : StackClass R N) : Prop :=
  ∃ b : Fin r → StackClass R N, (∀ k : Fin r, IsBox m (m * k) (b k)) ∧
    (List.ofFn b).prod = B

/-- A cap inside a band is inside one of the `r` bands. -/
theorem exists_band {r i : ℕ} (hN : N = m * r) (hi : i + 1 < N) (hb : InBand m i) :
    ∃ k : Fin r, m * k ≤ i ∧ i + 1 < m * k + m := by
  have hm : 0 < m := Nat.pos_of_ne_zero fun h => by simp [h] at hN; omega
  have h1 := Nat.div_add_mod i m
  have h2 := Nat.mod_lt i hm
  have h3 : i % m + 1 ≠ m := fun h => hb (by
    rw [show i + 1 = m * (i / m) + (i % m + 1) by omega, h]; simp)
  refine ⟨⟨i / m, (Nat.div_lt_iff_lt_mul hm).2 (by rw [Nat.mul_comm]; omega)⟩, ?_, ?_⟩ <;>
    simp only <;> omega

/-- The caps of other bands are outside a band. -/
theorem band_disjoint {a b i : ℕ} (hab : a ≠ b) (h₀ : m * b ≤ i) (h₁ : i + 1 < m * b + m) :
    i + 1 < m * a ∨ m * a + m ≤ i := by
  rcases Nat.lt_or_gt_of_ne hab with h | h
  · have := Nat.mul_le_mul_left m (show a + 1 ≤ b from h)
    rw [Nat.mul_succ] at this
    omega
  · have := Nat.mul_le_mul_left m (show b + 1 ≤ a from h)
    rw [Nat.mul_succ] at this
    omega

variable {r : ℕ} (hN : N = m * r)
include hN

/-- A product of boxes on all bands is killed by every cap inside a band. -/
theorem IsBandFull.killedBands {B : StackClass R N} (hB : IsBandFull m r B) (x : StackClass R N) :
    (B * x).KilledBands m := by
  obtain ⟨b, hb, rfl⟩ := hB
  intro i hi hin
  obtain ⟨k, h₀, h₁⟩ := exists_band hN hi hin
  have key : ∀ l : List (Fin r), k ∈ l → ((l.map b).prod * x).KilledAt i := by
    intro l
    induction l with
    | nil => exact fun h => absurd h (by simp)
    | cons a l ih =>
      intro hmem
      rw [List.map_cons, List.prod_cons, mul_assoc]
      by_cases hak : a = k
      · subst hak
        exact (hb a).killedAt_mul h₀ h₁ _
      · exact (hb a).killedAt_mul_of_killedAt
          (band_disjoint (fun h => hak (Fin.ext h)) h₀ h₁)
          (ih ((List.mem_cons.1 hmem).resolve_left (Ne.symm hak)))
  rw [List.ofFn_eq_map]
  exact key _ (List.mem_finRange k)

/-- A product of boxes on all bands is killed. -/
theorem IsBandFull.killedBands_self {B : StackClass R N} (hB : IsBandFull m r B) :
    B.KilledBands m := mul_one B ▸ hB.killedBands hN 1

omit hN in
/-- A box on one of the bands is absorbed. -/
theorem IsBox.isBandAbsorbed {k : ℕ} {b : StackClass R N} (hb : IsBox m (m * k) b) :
    IsBandAbsorbed m b := fun x hx => hb.mul_eq fun i h₀ h₁ => by
  refine hx i ?_ ?_
  · obtain ⟨A, hA, -⟩ := hb
    obtain ⟨hi, -⟩ := hA.killed i h₀ h₁
    exact hi
  · intro h
    obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero h
    rcases Nat.lt_or_ge q (k + 1) with hlt | hge
    · have := Nat.mul_le_mul_left m (show q ≤ k by omega)
      omega
    · have := Nat.mul_le_mul_left m hge
      rw [Nat.mul_succ] at this
      omega

end StackClass

/-- A complex is homotopy equivalent to a categorified projector. -/
def BddTangleComplex.IsProjectorLike (C : BddTangleComplex R m) : Prop :=
  ∃ Q, IsCategorifiedProjector (Or.inl rfl) Q ∧ Nonempty (HomotopyEquiv C.1 Q)

namespace StackClass

/-- The complex `C` on the band that starts at `p`, with straight strands beside it. -/
def boxAt {p l : ℕ} (h : p + m + l = N) (C : BddTangleComplex R m) : StackClass R N :=
  h ▸ StackClass.mk ((C.padLeft p).padRight l)

/-- Equivalent complexes give the same box. -/
theorem boxAt_congr {p l : ℕ} (h : p + m + l = N) {C C' : BddTangleComplex R m}
    (e : Nonempty (HomotopyEquiv C.1 C'.1)) : boxAt h C = boxAt h C' := by
  subst h
  exact StackClass.mk_eq_mk.2 (e.map fun E =>
    (BarNatan.padRight R (p + m) (p + m) l).mapMat_.mapHomotopyEquiv
      ((BarNatan.padLeft R p m m).mapMat_.mapHomotopyEquiv E))

/-- A projector on a band is a box. -/
theorem isBox_boxAt {p l : ℕ} (h : p + m + l = N) {C : BddTangleComplex R m}
    (hC : C.IsProjectorLike) : IsBox m p (boxAt h C) := by
  obtain ⟨Q, hQ, e⟩ := hC
  rw [boxAt_congr h (C' := ⟨Q, hQ.boundedAbove⟩) e]
  subst h
  exact ⟨_, ((IsBandBox.ofProjector hQ).padLeft p (by omega)).padRight l (by omega), rfl⟩

end StackClass

namespace LetterMoves

open StackClass

variable (hL : LetterMoves R N) (hL' : LetterMoves R (N - 2)) {r : ℕ}
include hL hL'

/-- Boxes above a crossing of cables with boxes below it are absorbed. -/
theorem banded_cableUnit {k : ℕ} (hk : m * (k + 2) ≤ N) (o : Bool)
    {B x : StackClass R N} (hB : IsBandAbsorbed m B) (hx : x.KilledBands m) :
    B * ((hL.cableUnit m k o : StackClass R N) * x) = hL.cableUnit m k o * x :=
  hB _ (hL.killedBands_cableUnit_mul hL' hk o hx)

/-- **The second move for cables with boxes on their bands.** -/
theorem banded_cancel {k : ℕ} (hN : N = m * r) (hk : m * (k + 2) ≤ N) (o : Bool)
    {B₀ B₁ B₂ : StackClass R N} (h₀ : IsBandAbsorbed m B₀) (h₁ : IsBandAbsorbed m B₁)
    (h₂ : IsBandFull m r B₂) :
    B₀ * hL.cableUnit m k o * B₁ * hL.cableUnit m k (!o) * B₂ = B₂ := by
  have k₂ := h₂.killedBands_self hN
  rw [mul_assoc, mul_assoc, mul_assoc, hL.banded_cableUnit hL' hk _ h₁ k₂,
    hL.banded_cableUnit hL' hk _ h₀ (hL.killedBands_cableUnit_mul hL' hk _ k₂), ← mul_assoc,
    ← Units.val_mul, hL.cableUnit_mul_not, Units.val_one, one_mul]

/-- Boxes between three crossings of cables are absorbed. -/
theorem banded_three {k₁ k₂ k₃ : ℕ} (hN : N = m * r) (h₁ : m * (k₁ + 2) ≤ N)
    (h₂ : m * (k₂ + 2) ≤ N) (h₃ : m * (k₃ + 2) ≤ N) (a b c : Bool) {B₀ B₁ B₂ B₃ : StackClass R N}
    (g₀ : IsBandAbsorbed m B₀) (g₁ : IsBandAbsorbed m B₁) (g₂ : IsBandAbsorbed m B₂)
    (g₃ : IsBandFull m r B₃) :
    B₀ * hL.cableUnit m k₁ a * B₁ * hL.cableUnit m k₂ b * B₂ * hL.cableUnit m k₃ c * B₃ =
      ((hL.cableUnit m k₁ a * hL.cableUnit m k₂ b * hL.cableUnit m k₃ c :
        (StackClass R N)ˣ) : StackClass R N) * B₃ := by
  have e₃ := g₃.killedBands_self hN
  have e₂ := hL.killedBands_cableUnit_mul hL' h₃ c e₃
  have e₁ := hL.killedBands_cableUnit_mul hL' h₂ b e₂
  rw [mul_assoc, mul_assoc, mul_assoc, mul_assoc, mul_assoc,
    hL.banded_cableUnit hL' h₃ c g₂ e₃, hL.banded_cableUnit hL' h₂ b g₁ e₂,
    hL.banded_cableUnit hL' h₁ a g₀ e₁, Units.val_mul, Units.val_mul, mul_assoc, mul_assoc]

/-- **The third move for cables with boxes on their bands.** -/
theorem banded_braid {k : ℕ} (hN : N = m * r) (hk : m * (k + 3) ≤ N) {a b c : Bool}
    (h : a = c → b = a) {B₀ B₁ B₂ B₃ B₀' B₁' B₂' : StackClass R N} (g₀ : IsBandAbsorbed m B₀)
    (g₁ : IsBandAbsorbed m B₁) (g₂ : IsBandAbsorbed m B₂) (g₃ : IsBandFull m r B₃)
    (g₀' : IsBandAbsorbed m B₀') (g₁' : IsBandAbsorbed m B₁') (g₂' : IsBandAbsorbed m B₂') :
    B₀ * hL.cableUnit m k a * B₁ * hL.cableUnit m (k + 1) b * B₂ * hL.cableUnit m k c * B₃ =
      B₀' * hL.cableUnit m (k + 1) c * B₁' * hL.cableUnit m k b * B₂' *
        hL.cableUnit m (k + 1) a * B₃ := by
  have h1 : m * (k + 2) ≤ m * (k + 3) := Nat.mul_le_mul_left m (by omega)
  have h2 : m * (k + 2) ≤ N := by omega
  have h3 : m * (k + 1 + 2) ≤ N := hk
  rw [hL.banded_three hL' hN h2 h3 h2 a b c g₀ g₁ g₂ g₃,
    hL.banded_three hL' hN h3 h2 h3 c b a g₀' g₁' g₂' g₃, hL.cableUnit_braid hk h]

end LetterMoves

end BarNatan
