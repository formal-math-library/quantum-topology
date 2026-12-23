import Canon.ChordDiagram.Horizontal
import Canon.Braid.Vassiliev
import Canon.Lemmas.Braid.Perm

/-!
# The chord diagram of a singular braid

A singular braid on `n` strands with `d` double points has a horizontal chord diagram on `n`
strands with `d` chords: each double point contributes the chord that joins the two strands
meeting there, and the chords are stacked in the order in which the double points occur along
the braid. The strands of the diagram are named by the positions at which the strands of the
braid start.

## Main definitions

* `Braid.SingularBraidMonoid.chordStep`, `Braid.SingularBraidMonoid.permStep`,
  `Braid.SingularBraidMonoid.chordRecord`: the reading of a singular braid, letter by letter,
  that records the chords met and the current places of the strands.
* `Braid.SingularBraidMonoid.chordDiagram k n x`: the chord diagram of the singular braid `x`,
  an element of `ChordDiagram.HorizontalAlgebra k n`.
-/

namespace Braid

namespace SingularBraidMonoid

open ChordDiagram

/-- One step of the reading of a singular braid from its start: the pair `(a, π)` records the
diagram `a` of the chords met so far and, for each current position `p`, the position `π p` at
which the strand that now sits at `p` started. A double point between the positions `i` and
`i + 1` adds below `a` the chord that joins the strands `π i` and `π (i + 1)`, and the two
strands change places. -/
noncomputable def chordStep (k : Type*) [CommRing k] (n : ℕ) (i : Fin (n - 1))
    (p : HorizontalAlgebra k n × Equiv.Perm (Fin n)) :
    HorizontalAlgebra k n × Equiv.Perm (Fin n) :=
  (p.1 * HorizontalAlgebra.chord k (p.2 ⟨i.val, by omega⟩) (p.2 ⟨i.val + 1, by omega⟩)
      (fun h => by simpa [Fin.ext_iff] using p.2.injective h),
    p.2 * BraidGroup.toPerm n (BraidGroup.σ i))

/-- The effect on the record `(a, π)` of a stretch of the braid without double points, with
permutation `ρ`: no chord is added, and the strands are permuted. The maps compose in the order
of reading, whence the opposite monoid. -/
def permStep (k : Type*) [CommRing k] (n : ℕ) :
    Equiv.Perm (Fin n) →* (Function.End (HorizontalAlgebra k n × Equiv.Perm (Fin n)))ᵐᵒᵖ where
  toFun ρ := MulOpposite.op fun p => (p.1, p.2 * ρ)
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The reading of records respects the defining relations of the singular braid monoid. -/
theorem chordStep_rel (k : Type*) [CommRing k] (n : ℕ) :
    ∀ x y, singularRel n x y →
      Monoid.Coprod.lift ((permStep k n).comp (BraidGroup.toPerm n))
          (FreeMonoid.lift fun i => MulOpposite.op (chordStep k n i)) x =
        Monoid.Coprod.lift ((permStep k n).comp (BraidGroup.toPerm n))
          (FreeMonoid.lift fun i => MulOpposite.op (chordStep k n i)) y := by
  have hfix : ∀ (i : Fin (n - 1)) (x : ℕ) (hx : x < n), x ≠ i.val → x ≠ i.val + 1 →
      BraidGroup.toPerm n (BraidGroup.σ i) ⟨x, hx⟩ = ⟨x, hx⟩ := fun i x hx h₁ h₂ =>
    BraidGroup.toPerm_σ_apply_of_ne i _ h₁ h₂
  have hne : ∀ (π : Equiv.Perm (Fin n)) (x y : Fin n), x.val ≠ y.val → π x ≠ π y :=
    fun π x y h e => h (congrArg Fin.val (π.injective e))
  have hswap : ∀ (a b : Fin n) (h : a ≠ b),
      HorizontalAlgebra.chord k a b h = HorizontalAlgebra.chord k b a h.symm := fun a b h =>
    congrArg (HorizontalAlgebra.ι k) (Subtype.ext Sym2.eq_swap)
  have hcomm : ∀ (a b c d : Fin n) (hab : a ≠ b) (hcd : c ≠ d), a ≠ c → a ≠ d → b ≠ c → b ≠ d →
      HorizontalAlgebra.chord k a b hab * HorizontalAlgebra.chord k c d hcd =
        HorizontalAlgebra.chord k c d hcd * HorizontalAlgebra.chord k a b hab :=
    fun a b c d hab hcd hac had hbc hbd =>
      ((map_mul (RingQuot.mkAlgHom k (HorizontalAlgebra.Rel k n)) _ _).symm.trans
        (RingQuot.mkAlgHom_rel k
          (Or.inr ⟨a, b, c, d, hab, hcd, hac, had, hbc, hbd, rfl, rfl⟩))).trans
        (map_mul (RingQuot.mkAlgHom k (HorizontalAlgebra.Rel k n)) _ _)
  apply rel_of_explicit
  · intro i j hij
    apply MulOpposite.unop_injective
    funext p
    change chordStep k n j (chordStep k n i p) = chordStep k n i (chordStep k n j p)
    obtain ⟨a, π⟩ := p
    have hσ : BraidGroup.toPerm n (BraidGroup.σ i) * BraidGroup.toPerm n (BraidGroup.σ j) =
        BraidGroup.toPerm n (BraidGroup.σ j) * BraidGroup.toPerm n (BraidGroup.σ i) := by
      rw [← map_mul, ← map_mul, BraidGroup.σ_comm (by omega)]
    simp only [chordStep, Equiv.Perm.mul_apply, hfix i j.val (by omega) (by omega) (by omega),
      hfix i (j.val + 1) (by omega) (by omega) (by omega),
      hfix j i.val (by omega) (by omega) (by omega),
      hfix j (i.val + 1) (by omega) (by omega) (by omega), mul_assoc, hσ]
    rw [hcomm _ _ _ _ _ _ (hne π _ _ (by simp; omega)) (hne π _ _ (by simp; omega))
      (hne π _ _ (by simp; omega)) (hne π _ _ (by simp; omega))]
  · intro i j hij
    apply MulOpposite.unop_injective
    funext p
    change chordStep k n j (p.1, p.2 * BraidGroup.toPerm n (BraidGroup.σ i)) =
      ((chordStep k n j p).1, (chordStep k n j p).2 * BraidGroup.toPerm n (BraidGroup.σ i))
    obtain ⟨a, π⟩ := p
    have hσ : BraidGroup.toPerm n (BraidGroup.σ i) * BraidGroup.toPerm n (BraidGroup.σ j) =
        BraidGroup.toPerm n (BraidGroup.σ j) * BraidGroup.toPerm n (BraidGroup.σ i) := by
      rw [← map_mul, ← map_mul, (commute_σ hij).eq]
    simp only [chordStep, Equiv.Perm.mul_apply, hfix i j.val (by omega) (by omega) (by omega),
      hfix i (j.val + 1) (by omega) (by omega) (by omega), mul_assoc, hσ]
  · intro i
    apply MulOpposite.unop_injective
    funext p
    change chordStep k n i (p.1, p.2 * BraidGroup.toPerm n (BraidGroup.σ i)) =
      ((chordStep k n i p).1, (chordStep k n i p).2 * BraidGroup.toPerm n (BraidGroup.σ i))
    obtain ⟨a, π⟩ := p
    simp only [chordStep, Equiv.Perm.mul_apply, BraidGroup.toPerm_σ_apply_left,
      BraidGroup.toPerm_σ_apply_right]
    rw [hswap]
  · intro i j hij
    apply MulOpposite.unop_injective
    funext p
    change chordStep k n i (p.1, p.2 * BraidGroup.toPerm n (BraidGroup.σ i * BraidGroup.σ j)) =
      ((chordStep k n j p).1,
        (chordStep k n j p).2 * BraidGroup.toPerm n (BraidGroup.σ i * BraidGroup.σ j))
    obtain ⟨a, π⟩ := p
    have hσ : BraidGroup.toPerm n (BraidGroup.σ i) * (BraidGroup.toPerm n (BraidGroup.σ j) *
        BraidGroup.toPerm n (BraidGroup.σ i)) = BraidGroup.toPerm n (BraidGroup.σ j) *
        (BraidGroup.toPerm n (BraidGroup.σ i) * BraidGroup.toPerm n (BraidGroup.σ j)) := by
      simp only [← map_mul]
      rw [← mul_assoc, (semiconjBy_σ_mul_σ hij).eq]
    have e1 : BraidGroup.toPerm n (BraidGroup.σ i)
        (BraidGroup.toPerm n (BraidGroup.σ j) ⟨i.val, by omega⟩) = ⟨j.val, by omega⟩ := by
      rcases hij with h | h
      · rw [hfix j i.val (by omega) (by omega) (by omega), BraidGroup.toPerm_σ_apply_left]
        exact Fin.ext h
      · have h' : (⟨i.val, by omega⟩ : Fin n) = ⟨j.val + 1, by omega⟩ := Fin.ext h.symm
        rw [h', BraidGroup.toPerm_σ_apply_right, hfix i j.val (by omega) (by omega) (by omega)]
    have e2 : BraidGroup.toPerm n (BraidGroup.σ i)
        (BraidGroup.toPerm n (BraidGroup.σ j) ⟨i.val + 1, by omega⟩) = ⟨j.val + 1, by omega⟩ := by
      rcases hij with h | h
      · have h' : (⟨i.val + 1, by omega⟩ : Fin n) = ⟨j.val, by omega⟩ := Fin.ext h
        rw [h', BraidGroup.toPerm_σ_apply_left,
          hfix i (j.val + 1) (by omega) (by omega) (by omega)]
      · rw [hfix j (i.val + 1) (by omega) (by omega) (by omega),
          BraidGroup.toPerm_σ_apply_right]
        exact Fin.ext h.symm
    simp only [chordStep, map_mul, mul_assoc, Equiv.Perm.mul_apply, e1, e2, hσ]

/-- The record obtained by reading a singular braid from its start, as a homomorphism into the
maps of records composed in the order of reading: a braid acts through its permutation by
`permStep`, and the elementary singular braid `τ i` by `chordStep k n i`. -/
noncomputable def chordRecord (k : Type*) [CommRing k] (n : ℕ) :
    SingularBraidMonoid n →*
      (Function.End (HorizontalAlgebra k n × Equiv.Perm (Fin n)))ᵐᵒᵖ :=
  lift ((permStep k n).comp (BraidGroup.toPerm n)) (fun i => MulOpposite.op (chordStep k n i))
    (chordStep_rel k n)

/-- The chord diagram of a singular braid on `n` strands, as an element of the algebra of
horizontal chord diagrams on `n` strands: it has one chord for each double point of the braid,
joining the two strands that meet there, and the chords are stacked in the order of the double
points along the braid, the first one on top. A braid without double points has the empty
diagram `1`, and `τ i` has the single chord joining the strands `i` and `i + 1`.

See more: cdm-vassiliev-book p.80
See more: cdm-vassiliev-book p.359
Convention: the strands of the diagram are named by the positions, numbered from 0, at which the strands of the braid start (their top ends, the first letter of a word being on top); the chord of a double point `τ i` that follows `x` joins `toPerm n x i` and `toPerm n x (i + 1)`. -/
noncomputable def chordDiagram (k : Type*) [CommRing k] (n : ℕ) (x : SingularBraidMonoid n) :
    HorizontalAlgebra k n :=
  ((chordRecord k n x).unop (1, 1)).1

end SingularBraidMonoid

end Braid
