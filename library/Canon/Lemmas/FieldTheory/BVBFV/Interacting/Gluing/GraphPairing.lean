/-
Pairings of the ends of two pieces through seam ends.
-/
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Pairings through seam ends

A graph pairs ends: insertions of fields, and residual coordinates, which count as the field to
which they can be attached.  A pairing of the ends of two pieces whose crossing pairs all have
their `B` on the first side, with `k` crossing pairs in a given order, is the same as a pairing of
each piece with `k` further ends on the seam, `A` in the first and `B` in the second piece.

## Main definitions

* `BVBFV.IsEndPairing`: a pairing of ends.
* `BVBFV.CrossingEnd`: the ends of the first piece paired with the second.
* `BVBFV.SeamPairings`: the pairings of both pieces with `k` seam ends.
* `BVBFV.seamPairingEquiv`: the correspondence.

## Main results

* `BVBFV.sum_seamPairings`: sums over the pairings of the pieces.

This file contains lemmas and auxiliary definitions only.
-/

noncomputable section

namespace BVBFV

variable {ι E E₁ E₂ : Type*}

/-- A pairing of ends: opposite fields of one component, allowed by `ok`. -/
def IsEndPairing (f : E → ι ⊕ ι) (ok : E → E → Prop) (p : E → E) : Prop :=
  ∀ x, p (p x) = x ∧ f (p x) = (f x).swap ∧ ok x (p x)

/-- The condition on a piece with seam ends: nothing new. -/
def seamOk (ok : E → E → Prop) {S : Type*} : E ⊕ S → E ⊕ S → Prop
  | Sum.inl x, Sum.inl y => ok x y
  | _, _ => True

/-- The condition on both pieces: a crossing pair has its `B` on the first side. -/
def crossingOk (f₁ : E₁ → ι ⊕ ι) (ok₁ : E₁ → E₁ → Prop) (ok₂ : E₂ → E₂ → Prop) :
    E₁ ⊕ E₂ → E₁ ⊕ E₂ → Prop
  | Sum.inl x, Sum.inl y => ok₁ x y
  | Sum.inr x, Sum.inr y => ok₂ x y
  | Sum.inl x, Sum.inr _ => ∃ i, f₁ x = Sum.inr i
  | Sum.inr _, Sum.inl x => ∃ i, f₁ x = Sum.inr i

variable {f₁ : E₁ → ι ⊕ ι} {f₂ : E₂ → ι ⊕ ι} {ok₁ : E₁ → E₁ → Prop} {ok₂ : E₂ → E₂ → Prop}

/-- The ends of the first piece paired with ends of the second. -/
abbrev CrossingEnd (p : E₁ ⊕ E₂ → E₁ ⊕ E₂) : Type _ :=
  {x : E₁ // (p (Sum.inl x)).isRight}

variable (f₁ f₂ ok₁ ok₂) in
/-- Components of `k` seam ends and pairings of both pieces with them. -/
abbrev SeamPairings (k : ℕ) : Type _ :=
  {D : (Fin k → ι) × (E₁ ⊕ Fin k → E₁ ⊕ Fin k) × (E₂ ⊕ Fin k → E₂ ⊕ Fin k) //
    IsEndPairing (Sum.elim f₁ fun r => Sum.inl (D.1 r)) (seamOk ok₁) D.2.1 ∧
      IsEndPairing (Sum.elim f₂ fun r => Sum.inr (D.1 r)) (seamOk ok₂) D.2.2}

variable {k : ℕ}

/-- A seam end is paired with an end of its piece. -/
theorem IsEndPairing.isLeft_seam {f : E → ι ⊕ ι} {ok : E → E → Prop} {g : ι → ι ⊕ ι}
    (hg : ∀ a b, g a ≠ (g b).swap) {i : Fin k → ι} {p : E ⊕ Fin k → E ⊕ Fin k}
    (hp : IsEndPairing (Sum.elim f fun r => g (i r)) (seamOk ok) p) (r : Fin k) :
    (p (Sum.inr r)).isLeft := by
  have h := (hp (Sum.inr r)).2.1
  rcases e : p (Sum.inr r) with x | s
  · rfl
  · rw [e] at h
    exact absurd h (hg _ _)

/-- The end of the first piece at a seam end. -/
def SeamPairings.end₁ (D : SeamPairings f₁ f₂ ok₁ ok₂ k) (r : Fin k) : E₁ :=
  (D.1.2.1 (Sum.inr r)).getLeft (D.2.1.isLeft_seam (g := Sum.inl) (by simp) r)

/-- The end of the second piece at a seam end. -/
def SeamPairings.end₂ (D : SeamPairings f₁ f₂ ok₁ ok₂ k) (r : Fin k) : E₂ :=
  (D.1.2.2 (Sum.inr r)).getLeft (D.2.2.isLeft_seam (g := Sum.inr) (by simp) r)

/-- The pairing at a seam end of the first piece. -/
theorem SeamPairings.apply_inr₁ (D : SeamPairings f₁ f₂ ok₁ ok₂ k) (r : Fin k) :
    D.1.2.1 (Sum.inr r) = Sum.inl (D.end₁ r) :=
  (Sum.inl_getLeft _ _).symm

/-- The pairing at a seam end of the second piece. -/
theorem SeamPairings.apply_inr₂ (D : SeamPairings f₁ f₂ ok₁ ok₂ k) (r : Fin k) :
    D.1.2.2 (Sum.inr r) = Sum.inl (D.end₂ r) :=
  (Sum.inl_getLeft _ _).symm

/-- The field of the end of the first piece at a seam end. -/
theorem SeamPairings.field_end₁ (D : SeamPairings f₁ f₂ ok₁ ok₂ k) (r : Fin k) :
    f₁ (D.end₁ r) = Sum.inr (D.1.1 r) := by
  have h := (D.2.1 (Sum.inr r)).2.1
  rw [D.apply_inr₁] at h
  exact h

/-- The field of the end of the second piece at a seam end. -/
theorem SeamPairings.field_end₂ (D : SeamPairings f₁ f₂ ok₁ ok₂ k) (r : Fin k) :
    f₂ (D.end₂ r) = Sum.inl (D.1.1 r) := by
  have h := (D.2.2 (Sum.inr r)).2.1
  rw [D.apply_inr₂] at h
  exact h

/-- The pairing of both pieces, the seam ends left out. -/
def SeamPairings.joined (D : SeamPairings f₁ f₂ ok₁ ok₂ k) : E₁ ⊕ E₂ → E₁ ⊕ E₂ :=
  Sum.elim (fun x => (D.1.2.1 (Sum.inl x)).elim Sum.inl fun r => Sum.inr (D.end₂ r))
    fun y => (D.1.2.2 (Sum.inl y)).elim Sum.inr fun r => Sum.inl (D.end₁ r)

/-- The joined pairing is a pairing of both pieces. -/
theorem SeamPairings.isEndPairing_joined (D : SeamPairings f₁ f₂ ok₁ ok₂ k) :
    IsEndPairing (Sum.elim f₁ f₂) (crossingOk f₁ ok₁ ok₂) D.joined := by
  have a₁ : ∀ r, D.1.2.1 (Sum.inl (D.end₁ r)) = Sum.inr r := fun r => by
    rw [← D.apply_inr₁]; exact (D.2.1 _).1
  have a₂ : ∀ r, D.1.2.2 (Sum.inl (D.end₂ r)) = Sum.inr r := fun r => by
    rw [← D.apply_inr₂]; exact (D.2.2 _).1
  rintro (x | y)
  · rcases e : D.1.2.1 (Sum.inl x) with x' | r
    · obtain ⟨h1, h2, h3⟩ := D.2.1 (Sum.inl x)
      rw [e] at h1 h2 h3
      exact ⟨by simp [joined, e, h1], by simpa [joined, e] using h2,
        by simpa [joined, e, seamOk, crossingOk] using h3⟩
    · obtain ⟨h1, h2, -⟩ := D.2.1 (Sum.inl x)
      rw [e, D.apply_inr₁, Sum.inl.injEq] at h1
      subst h1
      exact ⟨by simp [joined, e, a₂], by simp [joined, e, D.field_end₁, D.field_end₂],
        by simpa [joined, e, crossingOk] using ⟨_, D.field_end₁ r⟩⟩
  · rcases e : D.1.2.2 (Sum.inl y) with y' | r
    · obtain ⟨h1, h2, h3⟩ := D.2.2 (Sum.inl y)
      rw [e] at h1 h2 h3
      exact ⟨by simp [joined, e, h1], by simpa [joined, e] using h2,
        by simpa [joined, e, seamOk, crossingOk] using h3⟩
    · obtain ⟨h1, h2, -⟩ := D.2.2 (Sum.inl y)
      rw [e, D.apply_inr₂, Sum.inl.injEq] at h1
      subst h1
      exact ⟨by simp [joined, e, a₁], by simp [joined, e, D.field_end₁, D.field_end₂],
        by simpa [joined, e, crossingOk] using ⟨_, D.field_end₁ r⟩⟩

/-- The seam ends are the crossing pairs. -/
def SeamPairings.crossingEquiv (D : SeamPairings f₁ f₂ ok₁ ok₂ k) :
    Fin k ≃ CrossingEnd D.joined := by
  have a₁ : ∀ r, D.1.2.1 (Sum.inl (D.end₁ r)) = Sum.inr r := fun r => by
    rw [← D.apply_inr₁]; exact (D.2.1 _).1
  refine Equiv.ofBijective (fun r => ⟨D.end₁ r, by simp [joined, a₁]⟩) ⟨fun r s h => ?_, ?_⟩
  · have h := congrArg (fun z : CrossingEnd D.joined => D.1.2.1 (Sum.inl z.1)) h
    simpa [a₁] using h
  · rintro ⟨x, hx⟩
    rcases e : D.1.2.1 (Sum.inl x) with x' | r
    · simp [joined, e] at hx
    · refine ⟨r, Subtype.ext ?_⟩
      have h := (D.2.1 (Sum.inl x)).1
      rw [e, D.apply_inr₁] at h
      exact Sum.inl.inj h

/-- The crossing pair of a seam end. -/
theorem SeamPairings.crossingEquiv_apply (D : SeamPairings f₁ f₂ ok₁ ok₂ k) (r : Fin k) :
    (D.crossingEquiv r).1 = D.end₁ r := rfl

variable (f₁ f₂ ok₁ ok₂) in
/-- Pairings of both pieces with their crossing pairs in an order. -/
abbrev OrderedCrossings (k : ℕ) : Type _ :=
  Σ p : {p : E₁ ⊕ E₂ → E₁ ⊕ E₂ //
    IsEndPairing (Sum.elim f₁ f₂) (crossingOk f₁ ok₁ ok₂) p}, Fin k ≃ CrossingEnd p.1

/-- Seam ends inserted on the crossing pairs. -/
theorem exists_seamPairings (O : OrderedCrossings f₁ f₂ ok₁ ok₂ k) :
    ∃ D : SeamPairings f₁ f₂ ok₁ ok₂ k, D.joined = O.1.1 ∧ ∀ r, D.end₁ r = (O.2 r).1 := by
  classical
  obtain ⟨⟨p, hp⟩, σ⟩ := O
  change Fin k ≃ CrossingEnd p at σ
  have hi : ∀ r, ∃ i y, p (Sum.inl (σ r).1) = Sum.inr y ∧ f₁ (σ r).1 = Sum.inr i ∧
      f₂ y = Sum.inl i ∧ p (Sum.inr y) = Sum.inl (σ r).1 := fun r => by
    obtain ⟨y, hy⟩ := Sum.isRight_iff.1 (σ r).2
    obtain ⟨h1, h2, h3⟩ := hp (Sum.inl (σ r).1)
    rw [hy] at h1 h2 h3
    obtain ⟨i, hi⟩ := h3
    exact ⟨i, y, hy, hi, by simpa [hi] using h2, h1⟩
  choose i y hy hfi hfy hyx using hi
  let p₁ : E₁ ⊕ Fin k → E₁ ⊕ Fin k := Sum.elim (fun x => if h : (p (Sum.inl x)).isRight then
      Sum.inr (σ.symm ⟨x, h⟩) else Sum.inl ((p (Sum.inl x)).getLeft (Sum.not_isRight.1 h)))
    fun r => Sum.inl (σ r).1
  let idx : ∀ z : E₂, (p (Sum.inr z)).isLeft → Fin k := fun z h =>
    σ.symm ⟨(p (Sum.inr z)).getLeft h, by rw [Sum.inl_getLeft, (hp _).1]; rfl⟩
  let p₂ : E₂ ⊕ Fin k → E₂ ⊕ Fin k := Sum.elim (fun z => if h : (p (Sum.inr z)).isLeft then
      Sum.inr (idx z h) else Sum.inl ((p (Sum.inr z)).getRight (Sum.not_isLeft.1 h)))
    fun r => Sum.inl (y r)
  have h₁ : IsEndPairing (Sum.elim f₁ fun r => Sum.inl (i r)) (seamOk ok₁) p₁ := by
    rintro (x | r)
    · by_cases h : (p (Sum.inl x)).isRight
      · have hx : (σ (σ.symm ⟨x, h⟩)).1 = x := by simp
        refine ⟨by simp [p₁, h], ?_, by simp [p₁, h, seamOk]⟩
        have hf := hfi (σ.symm ⟨x, h⟩)
        rw [hx] at hf
        simp [p₁, h, hf]
      · obtain ⟨x', e⟩ := Sum.isLeft_iff.1 (Sum.not_isRight.1 h)
        obtain ⟨g1, g2, g3⟩ := hp (Sum.inl x)
        rw [e] at g1 g2 g3
        refine ⟨by simp [p₁, e, g1], by simpa [p₁, e] using g2, ?_⟩
        simpa [p₁, e, seamOk, crossingOk] using g3
    · refine ⟨?_, by simp [p₁, hfi], by simp [seamOk]⟩
      simp [p₁, (σ r).2]
  have h₂ : IsEndPairing (Sum.elim f₂ fun r => Sum.inr (i r)) (seamOk ok₂) p₂ := by
    rintro (z | r)
    · by_cases h : (p (Sum.inr z)).isLeft
      · have hz : y (idx z h) = z := by
          have e := hy (idx z h)
          simp only [idx, Equiv.apply_symm_apply, Sum.inl_getLeft, (hp _).1, Sum.inr.injEq] at e
          exact e.symm
        have hf := hfy (idx z h)
        rw [hz] at hf
        exact ⟨by simp [p₂, h, hz], by simp [p₂, h, hf], by simp [p₂, h, seamOk]⟩
      · obtain ⟨z', e⟩ := Sum.isRight_iff.1 (Sum.not_isLeft.1 h)
        obtain ⟨g1, g2, g3⟩ := hp (Sum.inr z)
        rw [e] at g1 g2 g3
        refine ⟨by simp [p₂, e, g1], by simpa [p₂, e] using g2, ?_⟩
        simpa [p₂, e, seamOk, crossingOk] using g3
    · refine ⟨?_, by simp [p₂, hfy], by simp [seamOk]⟩
      have e : idx (y r) (by rw [hyx r]; rfl) = r := by
        simp [idx, hyx r]
      simp [p₂, hyx r, e]
  refine ⟨⟨(i, p₁, p₂), h₁, h₂⟩, funext ?_, fun r => rfl⟩
  rintro (x | z)
  · by_cases h : (p (Sum.inl x)).isRight
    · have e := hy (σ.symm ⟨x, h⟩)
      simp only [Equiv.apply_symm_apply] at e
      simp [SeamPairings.joined, SeamPairings.end₂, p₁, p₂, e]
    · obtain ⟨x', e⟩ := Sum.isLeft_iff.1 (Sum.not_isRight.1 h)
      simp [SeamPairings.joined, p₁, e]
  · by_cases h : (p (Sum.inr z)).isLeft
    · simp [SeamPairings.joined, SeamPairings.end₁, p₁, p₂, h, idx]
    · obtain ⟨z', e⟩ := Sum.isRight_iff.1 (Sum.not_isLeft.1 h)
      simp [SeamPairings.joined, p₂, e]

/-- The pairings of the pieces are determined by the joined one and the order. -/
theorem SeamPairings.ext_of_joined {D D' : SeamPairings f₁ f₂ ok₁ ok₂ k}
    (h : D.joined = D'.joined) (he : ∀ r, D.end₁ r = D'.end₁ r) : D = D' := by
  have hi : D.1.1 = D'.1.1 := funext fun r =>
    Sum.inr.inj ((D.field_end₁ r).symm.trans (he r ▸ D'.field_end₁ r))
  have a : ∀ (D : SeamPairings f₁ f₂ ok₁ ok₂ k) r, D.1.2.1 (Sum.inl (D.end₁ r)) = Sum.inr r :=
    fun D r => by rw [← D.apply_inr₁]; exact (D.2.1 _).1
  have b : ∀ (D : SeamPairings f₁ f₂ ok₁ ok₂ k) r, D.1.2.2 (Sum.inl (D.end₂ r)) = Sum.inr r :=
    fun D r => by rw [← D.apply_inr₂]; exact (D.2.2 _).1
  have hj : ∀ r, D.joined (Sum.inl (D.end₁ r)) = Sum.inr (D.end₂ r) := fun r => by
    simp [joined, a D r]
  have s₁ : ∀ (D : SeamPairings f₁ f₂ ok₁ ok₂ k) x r,
      D.1.2.1 (Sum.inl x) = Sum.inr r → x = D.end₁ r := fun D x r e => by
    have g := (D.2.1 (Sum.inl x)).1
    rw [e, D.apply_inr₁, Sum.inl.injEq] at g
    exact g.symm
  have s₂ : ∀ (D : SeamPairings f₁ f₂ ok₁ ok₂ k) y r,
      D.1.2.2 (Sum.inl y) = Sum.inr r → y = D.end₂ r := fun D y r e => by
    have g := (D.2.2 (Sum.inl y)).1
    rw [e, D.apply_inr₂, Sum.inl.injEq] at g
    exact g.symm
  have he₂ : ∀ r, D.end₂ r = D'.end₂ r := fun r => by
    have e := hj r
    rw [h, he r] at e
    simpa [joined, a D' r] using e.symm
  have h₁ : D.1.2.1 = D'.1.2.1 := by
    funext z
    rcases z with x | r
    · have e := congrFun h (Sum.inl x)
      simp only [joined, Sum.elim_inl] at e
      rcases h1 : D.1.2.1 (Sum.inl x) with x' | r <;>
        rcases h2 : D'.1.2.1 (Sum.inl x) with x'' | s <;> simp [h1, h2] at e ⊢
      · exact e
      · have g := (s₁ D x r h1).symm.trans (s₁ D' x s h2)
        rw [← he s] at g
        have g := congrArg (fun z => D.1.2.1 (Sum.inl z)) g
        simpa [a] using g
    · rw [D.apply_inr₁, D'.apply_inr₁, he r]
  have h₂ : D.1.2.2 = D'.1.2.2 := by
    funext z
    rcases z with y | r
    · have e := congrFun h (Sum.inr y)
      simp only [joined, Sum.elim_inr] at e
      rcases h1 : D.1.2.2 (Sum.inl y) with y' | r <;>
        rcases h2 : D'.1.2.2 (Sum.inl y) with y'' | s <;> simp [h1, h2] at e ⊢
      · exact e
      · have g := (s₂ D y r h1).symm.trans (s₂ D' y s h2)
        rw [← he₂ s] at g
        have g := congrArg (fun z => D.1.2.2 (Sum.inl z)) g
        simpa [b] using g
    · rw [D.apply_inr₂, D'.apply_inr₂, he₂ r]
  exact Subtype.ext (Prod.ext hi (Prod.ext h₁ h₂))

variable (f₁ f₂ ok₁ ok₂) in
/-- **Pairings of the pieces with seam ends are pairings of both with ordered crossing pairs.** -/
def seamPairingEquiv (k : ℕ) :
    SeamPairings f₁ f₂ ok₁ ok₂ k ≃ OrderedCrossings f₁ f₂ ok₁ ok₂ k :=
  Equiv.ofBijective (fun D => ⟨⟨D.joined, D.isEndPairing_joined⟩, D.crossingEquiv⟩) ⟨by
    intro D D' h
    obtain ⟨h, he⟩ := Sigma.mk.inj_iff.1 h
    have h := Subtype.mk.inj h
    refine SeamPairings.ext_of_joined h fun r => ?_
    have key : ∀ (p q : E₁ ⊕ E₂ → E₁ ⊕ E₂) (_ : p = q) (σ : Fin k ≃ CrossingEnd p)
        (τ : Fin k ≃ CrossingEnd q), HEq σ τ → (σ r).1 = (τ r).1 := by
      rintro p q rfl σ τ he; rw [eq_of_heq he]
    exact key _ _ h _ _ he, fun O => by
    obtain ⟨D, hD, hr⟩ := exists_seamPairings O
    obtain ⟨⟨p, hp⟩, σ⟩ := O
    dsimp only at hD hr
    subst hD
    exact ⟨D, Sigma.ext rfl (heq_of_eq (Equiv.ext fun r => Subtype.ext (hr r)))⟩⟩

/-- **Sums over pairings of the pieces**: each pairing of both counts once for each order of its
crossing pairs. -/
theorem sum_seamPairings [Fintype (SeamPairings f₁ f₂ ok₁ ok₂ k)]
    [Fintype {p : E₁ ⊕ E₂ → E₁ ⊕ E₂ // IsEndPairing (Sum.elim f₁ f₂) (crossingOk f₁ ok₁ ok₂) p}]
    [Fintype E₁] {R : Type*} [AddCommMonoid R]
    (g : {p : E₁ ⊕ E₂ → E₁ ⊕ E₂ //
      IsEndPairing (Sum.elim f₁ f₂) (crossingOk f₁ ok₁ ok₂) p} → R) :
    ∑ D : SeamPairings f₁ f₂ ok₁ ok₂ k, g ⟨D.joined, D.isEndPairing_joined⟩ =
      ∑ p, if Fintype.card (CrossingEnd p.1) = k then k.factorial • g p else 0 := by
  classical
  refine ((seamPairingEquiv f₁ f₂ ok₁ ok₂ k).sum_comp fun O => g O.1).trans ?_
  rw [← Finset.univ_sigma_univ, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [Finset.sum_const, Finset.card_univ]
  split_ifs with h
  · rw [Fintype.card_equiv (Fintype.equivFinOfCardEq h).symm, Fintype.card_fin]
  · have : IsEmpty (Fin k ≃ CrossingEnd p.1) :=
      ⟨fun e => h ((Fintype.card_congr e).symm.trans (Fintype.card_fin k))⟩
    rw [Fintype.card_eq_zero, zero_nsmul]

end BVBFV
