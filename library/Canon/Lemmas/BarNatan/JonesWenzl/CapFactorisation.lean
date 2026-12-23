import Canon.Khovanov.JonesWenzlProjector.UniversalProjector
import Canon.Lemmas.Links3.TemperleyLieb.TensorMatrix

/-!
# Crossingless tangles are cups on top of caps

Every crossingless tangle without circles is a product of caps, one after the other, followed by a
product of cups; this is the first proposition in the proof of Rozansky's theorem on the twisted
braids.  No circle is closed, and the numbers of caps and of cups are determined by the tangle:
twice them are the numbers of bottom points joined to bottom points and of top points joined to top
points.

## Main definitions

* `Supplements.IsCapProduct`: the products of caps.
* `Supplements.IsCupProduct`: the products of cups.

## Main results

* `Supplements.exists_isCapProduct_isCupProduct`: every diagram is such a product.
* `Supplements.exists_isCapProduct_isCupProduct_self`: for equally many points below and above
  there are as many caps as cups.
-/

open TemperleyLiebB BarNatan

namespace Supplements

variable {k m n d : ℕ}

/-- The diagram is a product of `d` caps: it is the vertical strands with `d` caps put on top, one
after the other, each at two neighbouring points of the top edge that the caps before it leave. -/
inductive IsCapProduct (m : ℕ) : ∀ {k : ℕ}, ℕ → Diagram m k → Prop
  /-- The vertical strands are the product of no caps. -/
  | id : IsCapProduct m 0 (Diagram.id m)
  /-- A cap on top of a product of caps. -/
  | comp_cap {k d : ℕ} {A : Diagram m k} (hA : IsCapProduct m d A) (i : ℕ) (h : i + 1 < k) :
    IsCapProduct m (d + 1) (A.comp (capDiagram k i h))

/-- The diagram is a product of `d` cups: it is the vertical strands with `d` cups put below, one
after the other, each at two neighbouring points of the bottom edge that the cups before it
leave. -/
inductive IsCupProduct (n : ℕ) : ∀ {k : ℕ}, ℕ → Diagram k n → Prop
  /-- The vertical strands are the product of no cups. -/
  | id : IsCupProduct n 0 (Diagram.id n)
  /-- A cup below a product of cups. -/
  | cup_comp {k d : ℕ} {B : Diagram k n} (hB : IsCupProduct n d B) (i : ℕ) (h : i + 1 < k) :
    IsCupProduct n (d + 1) ((cupDiagram k i h).comp B)

/-- The reflection of a product of caps is a product of cups. -/
theorem IsCapProduct.flip {A : Diagram m k} (hA : IsCapProduct m d A) :
    IsCupProduct m d A.flip := by
  induction hA with
  | id => exact (Diagram.flip_id m).symm ▸ .id
  | comp_cap hA i h ih =>
    rw [Diagram.flip_comp]
    exact ih.cup_comp i h

/-- The reflection of a product of cups is a product of caps. -/
theorem IsCupProduct.flip {B : Diagram k n} (hB : IsCupProduct n d B) :
    IsCapProduct n d B.flip := by
  induction hB with
  | id => exact (Diagram.flip_id n).symm ▸ .id
  | cup_comp hB i h ih =>
    rw [Diagram.flip_comp, cupDiagram, Diagram.flip_flip]
    exact ih.comp_cap i h

/-- Each cap takes two points away. -/
theorem IsCapProduct.add_two_mul {A : Diagram m k} (hA : IsCapProduct m d A) : k + 2 * d = m := by
  induction hA with
  | id => rfl
  | comp_cap hA i h ih => omega

/-- Each cup takes two points away. -/
theorem IsCupProduct.add_two_mul {B : Diagram k n} (hB : IsCupProduct n d B) : k + 2 * d = n :=
  hB.flip.add_two_mul

/-- A cap below a product of caps gives one again. -/
theorem IsCapProduct.cap_comp {A : Diagram m k} (hA : IsCapProduct m d A) (i : ℕ)
    (h : i + 1 < m + 2) : IsCapProduct (m + 2) (d + 1) ((capDiagram (m + 2) i h).comp A) := by
  induction hA with
  | id =>
    have e : (Diagram.id (m + 2)).comp (capDiagram (m + 2) i h) =
        (capDiagram (m + 2) i h).comp (Diagram.id m) := by
      rw [Diagram.id_comp]
      exact (Diagram.comp_id _).symm
    exact e ▸ IsCapProduct.id.comp_cap i h
  | comp_cap hA j hj ih =>
    rw [← Diagram.comp_assoc]
    exact ih.comp_cap j hj

/-- A cup on top of a product of cups gives one again. -/
theorem IsCupProduct.comp_cup {B : Diagram k n} (hB : IsCupProduct n d B) (i : ℕ)
    (h : i + 1 < n + 2) : IsCupProduct (n + 2) (d + 1) (B.comp (cupDiagram (n + 2) i h)) := by
  have e := (hB.flip.cap_comp i h).flip
  rwa [Diagram.flip_comp, Diagram.flip_flip] at e

/-- A diagram on top of a product of caps closes no circle with it. -/
theorem IsCapProduct.loops {A : Diagram m k} (hA : IsCapProduct m d A) :
    ∀ {p : ℕ} (B : Diagram k p), A.loops B = 0 := by
  induction hA with
  | id => exact Diagram.loops_id_left
  | @comp_cap k _ A hA i h ih =>
    intro p B
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
    have e := Diagram.loops_assoc A (capDiagram (k + 2) i h) B
    have e' : (capDiagram (k + 2) i h).loops B = 0 :=
      Published3.TemperleyLieb.loops_capAt (Nat.le_of_lt_succ (by omega)) B
    rw [ih, ih, e'] at e
    omega

/-- The number of bottom points of a diagram that are joined to bottom points. -/
def turningPoints (D : Diagram m n) : ℕ :=
  Fintype.card {x : Fin m // (D.1 (Sum.inl x)).isLeft}

/-- A cap below a diagram adds its two ends to the bottom points that are joined to bottom points
and leaves the top points as they are. -/
theorem turningPoints_cap_comp {j : ℕ} (hj : j ≤ m) (D : Diagram m n) :
    turningPoints ((Diagram.capAt j hj).comp D) = turningPoints D + 2 ∧
      turningPoints ((Diagram.capAt j hj).comp D).flip = turningPoints D.flip := by
  obtain ⟨h1, h2, -⟩ := capAtPartner_stack_spec hj D.isPairing
  have h1 : ((Diagram.capAt j hj).comp D).1 (Sum.inl ⟨j, by omega⟩) = Sum.inl ⟨j + 1, by omega⟩ :=
    h1
  have h2 : ∀ x, ((Diagram.capAt j hj).comp D).1 (Sum.map (skipTwo j) id x) =
      Sum.map (skipTwo j) id (D.1 x) := h2
  have h3 : ((Diagram.capAt j hj).comp D).1 (Sum.inl ⟨j + 1, by omega⟩) =
      Sum.inl ⟨j, by omega⟩ := by
    rw [← h1]
    exact ((Diagram.capAt j hj).comp D).isPairing.1 _
  constructor
  · have e := Published3.TemperleyLieb.prod_skipTwo (M := Multiplicative ℕ) hj fun x =>
      Multiplicative.ofAdd
        (if (((Diagram.capAt j hj).comp D).1 (Sum.inl x)).isLeft then 1 else 0)
    have e' : ∀ i, (((Diagram.capAt j hj).comp D).1 (Sum.inl (skipTwo j i))).isLeft =
        (D.1 (Sum.inl i)).isLeft := fun i => by
      have := h2 (Sum.inl i)
      rw [Sum.map_inl] at this
      rw [this, Sum.isLeft_map]
    simp only [h1, h3, e'] at e
    simp only [turningPoints, Fintype.card_subtype, Finset.card_filter]
    rw [← ofAdd_sum, ← ofAdd_sum, ← ofAdd_add, ← ofAdd_add] at e
    have e := Multiplicative.ofAdd.injective e
    simp only [Sum.isLeft_inl, if_true] at e
    omega
  · refine Fintype.card_congr (Equiv.subtypeEquivRight fun x => ?_)
    have e := h2 (Sum.inr x)
    rw [Sum.map_inr, id] at e
    show (Sum.swap (((Diagram.capAt j hj).comp D).1 (Sum.inr x))).isLeft ↔
      (Sum.swap (D.1 (Sum.inr x))).isLeft
    rw [e]
    rcases D.1 (Sum.inr x) with y | y <;> simp

/-- **Every crossingless tangle is a product of caps followed by a product of cups.**  A diagram
with `m` bottom points and `n` top points without circles is a product `A` of `d` caps with a
product `B` of `e` cups on top, and `A` and `B` close no circle.  Here `2 d` is the number of bottom
points that are joined to bottom points, and `2 e` that of top points that are joined to top
points. -/
theorem exists_isCapProduct_isCupProduct (D : Diagram m n) :
    ∃ (k d e : ℕ) (A : Diagram m k) (B : Diagram k n), IsCapProduct m d A ∧ IsCupProduct n e B ∧
      D = A.comp B ∧ A.loops B = 0 ∧ turningPoints D = 2 * d ∧ turningPoints D.flip = 2 * e := by
  induction D using Published3.TemperleyLieb.diagram_induction with
  | id n =>
    have e : turningPoints (Diagram.id n) = 0 :=
      Fintype.card_eq_zero_iff.2 ⟨fun x => by simpa [Diagram.id, idPartner] using x.2⟩
    exact ⟨n, 0, 0, _, _, .id, .id, (Diagram.id_comp _).symm, Diagram.loops_id_left _, e,
      by rw [Diagram.flip_id, e]⟩
  | cap j m n hj D ih =>
    obtain ⟨k, d, e, A, B, hA, hB, rfl, -, h1, h2⟩ := ih
    obtain ⟨h3, h4⟩ := turningPoints_cap_comp hj (A.comp B)
    have hA' := hA.cap_comp j (by omega)
    exact ⟨k, d + 1, e, _, B, hA', hB, (Diagram.comp_assoc _ _ _).symm, hA'.loops _,
      by rw [h3, h1]; omega, by rw [h4, h2]⟩
  | cup j m n hj D ih =>
    obtain ⟨k, d, e, A, B, hA, hB, rfl, -, h1, h2⟩ := ih
    obtain ⟨h3, h4⟩ := turningPoints_cap_comp hj (A.comp B).flip
    have hB' := hB.comp_cup j (by omega)
    refine ⟨k, d, e + 1, A, _, hA, hB', Diagram.comp_assoc _ _ _, hA.loops _, ?_, ?_⟩
    · rw [Diagram.flip_flip] at h4
      rw [← h1, ← h4, Diagram.flip_comp, Diagram.flip_flip]
      rfl
    · rw [Diagram.flip_comp, Diagram.cupAt, Diagram.flip_flip, h3, h2]
      omega

/-- A diagram with equally many bottom and top points has as many caps as cups. -/
theorem exists_isCapProduct_isCupProduct_self (D : Diagram n n) :
    ∃ (k d : ℕ) (A : Diagram n k) (B : Diagram k n), IsCapProduct n d A ∧ IsCupProduct n d B ∧
      D = A.comp B ∧ A.loops B = 0 ∧ turningPoints D = 2 * d := by
  obtain ⟨k, d, e, A, B, hA, hB, h, h0, h1, -⟩ := exists_isCapProduct_isCupProduct D
  obtain rfl : d = e := by
    have := hA.add_two_mul
    have := hB.add_two_mul
    omega
  exact ⟨k, d, A, B, hA, hB, h, h0, h1⟩

end Supplements
