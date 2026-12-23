/-
The sense of the dihedral symmetry against the sign of the twist.
-/
import Canon.Bridge.Proofs.Montesinos.Classification.Conjugacy
import Canon.Lemmas.Montesinos.Turning.Reindex

/-!
# The twist and the sense of the symmetry

Below an isomorphism of row groups that is, on the polygon groups, a rotation or a reflection of
the sides followed by a conjugation by `w`, the twist goes to its power by the parity of `w`,
respectively by the opposite sign.

## Main results

* `Montesinos.sign_eq_of_rotate`, `Montesinos.sign_eq_of_reflect`
-/

noncomputable section

open Diagram (RowGroup)
open Diagram.RowGroup (top twist)
open FibredBoundary (infinity areaFactor sgn IsReflectionChain turningSum Line)
open MirrorChamber (IsMirrorSystem chamber)
open PolygonPlane (form cycleCoxeter boundaryAction)

namespace Montesinos

variable {e e' : ℤ} {r r' : List ℚ} [NeZero r.length] [NeZero r'.length] {hr : 3 ≤ r.length}
  {hr' : 3 ≤ r'.length} {hden : ∀ i, 2 ≤ denominator r i} {hden' : ∀ i, 2 ≤ denominator r' i}
  {π : RowGroup (rowValues e r) →* (cycleCoxeter hr (denominator r) hden).Group}
  {π' : RowGroup (rowValues e' r') →* (cycleCoxeter hr' (denominator r') hden').Group}

/-- Everything that relates two rows below an isomorphism of their groups. -/
structure IsTurnedChain (f : RowGroup (rowValues e' r') ≃* RowGroup (rowValues e r))
    (g : (cycleCoxeter hr' (denominator r') hden').Group ≃*
      (cycleCoxeter hr (denominator r) hden).Group)
    (π : RowGroup (rowValues e r) →* (cycleCoxeter hr (denominator r) hden).Group)
    (π' : RowGroup (rowValues e' r') →* (cycleCoxeter hr' (denominator r') hden').Group)
    {n : ZMod r.length → Fin 3 → ℝ}
    (hn : IsMirrorSystem form (cycleCoxeter hr (denominator r) hden) n)
    (hne : (chamber form n).Nonempty) (L L' : ℕ → (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ) (P P' : ℕ → Line × Line)
    (q q' : ℕ → ℕ) : Prop where
  projection : IsRowProjection π
  projection' : IsRowProjection π'
  quotient : ∀ x, g (π' x) = π (f x)
  chain : IsReflectionChain (r.length + 1) L P q
  chain' : IsReflectionChain (r'.length + 1) L' P' q'
  base : ∀ (j : Fin (rowValues e r).length) x, boundaryAction hn hne (π (top j)) x = L j • x
  base' : ∀ (j : Fin (rowValues e' r').length) x,
    boundaryAction hn hne (π (f (top j))) x = L' j • x
  values : ∀ i : ZMod r.length, q i.val = denominator r i
  values' : ∀ i : ZMod r'.length, q' i.val = denominator r' i

variable {f : RowGroup (rowValues e' r') ≃* RowGroup (rowValues e r)}
  {g : (cycleCoxeter hr' (denominator r') hden').Group ≃*
    (cycleCoxeter hr (denominator r) hden).Group}
  {n : ZMod r.length → Fin 3 → ℝ}
  {hn : IsMirrorSystem form (cycleCoxeter hr (denominator r) hden) n}
  {hne : (chamber form n).Nonempty} {L L' : ℕ → (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ} {P P' : ℕ → Line × Line}
  {q q' : ℕ → ℕ}

namespace IsTurnedChain

variable (h : IsTurnedChain f g π π' hn hne L L' P P' q q')
include h

/-- The reflection of a side. -/
theorem simple_smul (i : ZMod r.length) (x : Line) :
    boundaryAction hn hne ((cycleCoxeter hr (denominator r) hden).simple i) x = L i.val • x := by
  have e := h.base ⟨i.val, i.val_lt.trans (by simp)⟩ x
  simpa [h.projection.top_eq] using e

/-- The band acts as the first side. -/
theorem band_smul (x : Line) : L r.length • x = L 0 • x := by
  rw [← h.base ⟨r.length, by simp⟩, ← h.base ⟨0, by simp⟩, h.projection.top_eq,
    h.projection.top_eq]
  simp

/-- The band of the second chain acts as its first reflection. -/
theorem band'_smul (x : Line) : L' r'.length • x = L' 0 • x := by
  rw [← h.base' ⟨r'.length, by simp⟩, ← h.base' ⟨0, by simp⟩, ← h.quotient, ← h.quotient,
    h.projection'.top_eq, h.projection'.top_eq]
  simp

/-- A reflection of the second chain seen through a conjugation. -/
theorem conj_smul {w : (cycleCoxeter hr (denominator r) hden).Group} {G : (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ}
    (hG : ∀ x, boundaryAction hn hne w x = G • x) {j : ℕ} (hj : j < r'.length)
    {i : ZMod r.length}
    (he : g ((cycleCoxeter hr' (denominator r') hden').simple j) =
      w * (cycleCoxeter hr (denominator r) hden).simple i * w⁻¹) (x : Line) :
    L' j • x = G • L i.val • G⁻¹ • x := by
  rw [← h.base' ⟨j, hj.trans (by simp)⟩, ← h.quotient, h.projection'.top_eq, he, map_mul, map_mul,
    map_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hG, h.simple_smul]
  congr 2
  rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq, hG, smul_inv_smul]

end IsTurnedChain

/-- The sign of the parity of an element of a row group. -/
def paritySign (c : List (ℤ × ℤ)) (x : RowGroup c) : ℤ :=
  if Diagram.RowGroup.parity c x = 1 then 1 else -1

/-- The linear map below an element has the sign of its parity. -/
theorem IsRowProjection.sgn_areaFactor (hπ : IsRowProjection π) {n : ZMod r.length → Fin 3 → ℝ}
    (hn : IsMirrorSystem form (cycleCoxeter hr (denominator r) hden) n)
    (hne : (chamber form n).Nonempty) (X : RowGroup (rowValues e r)) :
    ∃ G : (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ, (∀ x, boundaryAction hn hne (π X) x = G • x) ∧
      sgn (areaFactor G) = (paritySign _ X : ℝ) := by
  obtain ⟨G, hG, hd⟩ := PolygonPlane.exists_boundaryAction_eq_smul hn hne (π X)
  refine ⟨G, hG, ?_⟩
  have hp := hπ.lengthParity_apply X
  rw [CoxeterSystem.lengthParity_eq_ofAdd_length] at hp
  rcases Nat.even_or_odd
    ((cycleCoxeter hr (denominator r) hden).toCoxeterSystem.length (π X)) with he | he
  · have h1 : Diagram.RowGroup.parity _ X = 1 := by
      rw [← hp, ofAdd_eq_one, ZMod.natCast_eq_zero_iff_even]
      exact he
    rw [hd, he.neg_one_pow, paritySign, if_pos h1, Int.cast_one, sgn, sign_pos one_pos,
      SignType.coe_one]
  · have h1 : ¬Diagram.RowGroup.parity _ X = 1 := by
      rw [← hp, ofAdd_eq_one, ZMod.natCast_eq_zero_iff_even]
      exact Nat.not_even_iff_odd.2 he
    rw [hd, he.neg_one_pow, paritySign, if_neg h1, sgn,
      sign_neg (neg_one_lt_zero : (-1 : ℝ) < 0), SignType.coe_neg_one, Int.cast_neg, Int.cast_one]

/-- **A rotation** sends the twist to its power by the parity of the conjugating element. -/
theorem sign_eq_of_rotate (h : IsTurnedChain f g π π' hn hne L L' P P' q q')
    (hlen : r'.length = r.length) {X : RowGroup (rowValues e r)} {s : ZMod r.length}
    (hs : ∀ j : ℕ, g ((cycleCoxeter hr' (denominator r') hden').simple j) =
        π X * (cycleCoxeter hr (denominator r) hden).simple (s + j) * (π X)⁻¹ ∧
      denominator r (s + j) = denominator r' j)
    {A : ℝ} (hA : A ≠ 0) {a : ℤ} (hT : turningSum (r.length + 1) L P q infinity = -A)
    (hT' : turningSum (r'.length + 1) L' P' q' infinity = -(a * A)) :
    a = paritySign _ X := by
  obtain ⟨G, hG, hsgn⟩ := h.projection.sgn_areaFactor hn hne X
  have hc := h.chain'
  have hb := h.band'_smul
  rw [hlen] at hc hb hT'
  have e := h.chain.turningSum_eq_of_rotate hc h.band_smul hb (G := G) s
    (fun i x => by
      rw [h.conj_smul hG (i.val_lt.trans_eq hlen.symm) (hs i.val).1, ZMod.natCast_zmod_val])
    (fun i => by
      have e₁ := h.values' (i.val : ZMod r'.length)
      rw [ZMod.val_natCast_of_lt (i.val_lt.trans_eq hlen.symm)] at e₁
      rw [e₁, h.values, ← (hs i.val).2, ZMod.natCast_zmod_val]) infinity infinity
  rw [hT', hT, hsgn] at e
  have : (a : ℝ) = paritySign _ X := mul_right_cancel₀ hA (by linarith)
  exact_mod_cast this

/-- **A reflection** sends the twist to the opposite power. -/
theorem sign_eq_of_reflect (h : IsTurnedChain f g π π' hn hne L L' P P' q q')
    (hlen : r'.length = r.length) {X : RowGroup (rowValues e r)} {s : ZMod r.length}
    (hs : ∀ j : ℕ, g ((cycleCoxeter hr' (denominator r') hden').simple j) =
        π X * (cycleCoxeter hr (denominator r) hden).simple (s - j) * (π X)⁻¹ ∧
      denominator r (s - j - 1) = denominator r' j)
    {A : ℝ} (hA : A ≠ 0) {a : ℤ} (hT : turningSum (r.length + 1) L P q infinity = -A)
    (hT' : turningSum (r'.length + 1) L' P' q' infinity = -(a * A)) :
    a = -paritySign _ X := by
  obtain ⟨G, hG, hsgn⟩ := h.projection.sgn_areaFactor hn hne X
  have hc := h.chain'
  have hb := h.band'_smul
  rw [hlen] at hc hb hT'
  have e := h.chain.turningSum_eq_of_reflect hc h.band_smul hb (G := G) s
    (fun i x => by
      rw [h.conj_smul hG (i.val_lt.trans_eq hlen.symm) (hs i.val).1, ZMod.natCast_zmod_val])
    (fun i => by
      have e₁ := h.values' (i.val : ZMod r'.length)
      rw [ZMod.val_natCast_of_lt (i.val_lt.trans_eq hlen.symm)] at e₁
      rw [e₁, h.values, ← (hs i.val).2, ZMod.natCast_zmod_val]) infinity infinity
  rw [hT', hT, hsgn] at e
  have : (a : ℝ) = -(paritySign _ X : ℝ) := mul_right_cancel₀ hA (by linarith)
  exact_mod_cast this

end Montesinos

end
