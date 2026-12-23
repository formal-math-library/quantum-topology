import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.Graded
import Canon.Lemmas.Lie.RootStrings.WeightVectors

/-!
# Brackets with vector fields

The commutator with an operator of order at most one preserves the order. So it operates on symbols,
by derivations, and on the graded module of a filtration that the operator preserves.
-/

noncomputable section

open MvPolynomial

namespace RootStrings

variable {D : Type*} [Ring D]

/-- The commutator with an element. -/
def ad (P : D) : AddMonoid.End D := AddMonoidHom.mulLeft P - AddMonoidHom.mulRight P

theorem ad_apply (P Q : D) : ad P Q = P * Q - Q * P := rfl

theorem isOver_ad (P : D) (M : Type*) [AddCommGroup M] [Module D M] :
    IsOver (ad P) (Module.toAddMonoidEnd D M P) := fun Q m => by
  show P • Q • m = (P * Q - Q * P) • m + Q • P • m
  rw [sub_smul, mul_smul, mul_smul, sub_add_cancel]

end RootStrings

open RootStrings

namespace DifferentialFrame

variable {R D : Type*} [CommRing R] [Ring D] {n : ℕ} (Φ : DifferentialFrame R D n)

attribute [local instance] MvPolynomial.decomposition

theorem ad_mem_orderLT {P : D} (hP : P ∈ Φ.orderLT 2) {a : ℕ} {Q : D} (hQ : Q ∈ Φ.orderLT a) :
    ad P Q ∈ Φ.orderLT a := by
  rcases a with _ | a
  · rw [Φ.orderLT_zero, AddSubgroup.mem_bot] at hQ
    rw [hQ, map_zero]
    exact zero_mem _
  · rw [add_comm a]
    exact Φ.commutator_mem_orderLT (a := 1) hP hQ

/-- The operation of the commutator with `P` on symbols, for an operator `P` of order at most
one. -/
def bracket : D →+ AddMonoid.End (MvPolynomial (Fin n) R) :=
  AddMonoidHom.mk' (fun P => (DirectSum.toAddMonoid fun a => ((Φ.symbol a).comp (ad P)).comp
      (Φ.nf.toAddMonoidHom.comp (homogeneousSubmodule (Fin n) R a).subtype.toAddMonoidHom)).comp
      (DirectSum.decomposeAddEquiv (homogeneousSubmodule (Fin n) R)).toAddMonoidHom)
    fun P P' => by
      refine (congrArg (AddMonoidHom.comp · _) (DirectSum.addHom_ext fun a s => ?_)).trans
        (AddMonoidHom.add_comp _ _ _)
      rw [AddMonoidHom.add_apply, DirectSum.toAddMonoid_of, DirectSum.toAddMonoid_of,
        DirectSum.toAddMonoid_of]
      refine (congrArg (Φ.symbol a) ?_).trans (map_add (Φ.symbol a) _ _)
      show (P + P') * _ - _ * (P + P') = P * _ - _ * P + (P' * _ - _ * P')
      rw [add_mul, mul_add, add_sub_add_comm]

theorem bracket_apply (P : D) {a : ℕ} {s : MvPolynomial (Fin n) R} (hs : s.IsHomogeneous a) :
    Φ.bracket P s = Φ.symbol a (ad P (Φ.nf s)) := by
  show DirectSum.toAddMonoid _ (DirectSum.decompose (homogeneousSubmodule (Fin n) R) s) = _
  rw [DirectSum.decompose_of_mem _ ((mem_homogeneousSubmodule _ _).2 hs),
    DirectSum.toAddMonoid_of]
  rfl

/-- Endomorphisms of the symbols agree when they agree on symbols of operators. -/
theorem end_symbol_ext {δ δ' : AddMonoid.End (MvPolynomial (Fin n) R)}
    (h : ∀ a, ∀ Q ∈ Φ.orderLT (a + 1), δ (Φ.symbol a Q) = δ' (Φ.symbol a Q)) : δ = δ' := by
  refine DFunLike.ext _ _ fun s => ?_
  induction s using DirectSum.Decomposition.inductionOn (homogeneousSubmodule (Fin n) R) with
  | zero => rw [map_zero, map_zero]
  | add s s' hs hs' => rw [map_add, map_add, hs, hs']
  | @homogeneous a s =>
    have hs := (mem_homogeneousSubmodule _ _).1 s.2
    rw [← Φ.symbol_nf hs]
    exact h a _ (Φ.nf_mem_orderLT (isHomogeneous_mem_polyLT hs))

variable {P P' : D} (hP : P ∈ Φ.orderLT 2) (hP' : P' ∈ Φ.orderLT 2)

include hP

theorem bracket_symbol {a : ℕ} {Q : D} (hQ : Q ∈ Φ.orderLT (a + 1)) :
    Φ.bracket P (Φ.symbol a Q) = Φ.symbol a (ad P Q) := by
  have h := Φ.symbol_eq_zero (Φ.ad_mem_orderLT hP (Φ.sub_nf_symbol_mem hQ))
  rw [map_sub, map_sub, sub_eq_zero] at h
  rw [Φ.bracket_apply P (Φ.symbol_isHomogeneous a Q), h]

theorem isOver_bracket : IsOver (Φ.bracket P) (Φ.bracket P) := fun s t => by
  induction s using DirectSum.Decomposition.inductionOn (homogeneousSubmodule (Fin n) R) with
  | zero => simp
  | add s s' hs hs' => rw [add_smul, map_add, hs, hs', map_add, add_smul, add_smul]; abel
  | @homogeneous a s =>
    induction t using DirectSum.Decomposition.inductionOn (homogeneousSubmodule (Fin n) R) with
    | zero => simp
    | add t t' ht ht' => rw [smul_add, map_add, ht, ht', map_add, smul_add, smul_add]; abel
    | @homogeneous b t =>
      obtain ⟨s, hs⟩ := s
      obtain ⟨t, ht⟩ := t
      rw [mem_homogeneousSubmodule] at hs ht
      have h1 := Φ.nf_mem_orderLT (isHomogeneous_mem_polyLT hs)
      have h2 := Φ.nf_mem_orderLT (isHomogeneous_mem_polyLT ht)
      have h3 := Φ.bracket_symbol hP (a := a + b) (Φ.mul_mem_orderLT (b := b + 1) h1 h2)
      have h4 : ad P (Φ.nf s * Φ.nf t) = ad P (Φ.nf s) * Φ.nf t + Φ.nf s * ad P (Φ.nf t) := by
        simp only [ad_apply]
        noncomm_ring
      rw [Φ.symbol_mul h1 h2, Φ.symbol_nf hs, Φ.symbol_nf ht, h4, map_add,
        Φ.symbol_mul (Φ.ad_mem_orderLT hP h1) h2, Φ.symbol_mul h1 (Φ.ad_mem_orderLT hP h2),
        Φ.symbol_nf hs, Φ.symbol_nf ht] at h3
      rw [Φ.bracket_apply P hs, Φ.bracket_apply P ht]
      exact h3

include hP' in
theorem bracket_commutator :
    Φ.bracket P * Φ.bracket P' - Φ.bracket P' * Φ.bracket P = Φ.bracket (P * P' - P' * P) := by
  have hPP : P * P' - P' * P ∈ Φ.orderLT 2 := Φ.ad_mem_orderLT hP hP'
  refine Φ.end_symbol_ext fun a Q hQ => ?_
  rw [commutator_apply, Φ.bracket_symbol hP hQ, Φ.bracket_symbol hP' hQ, Φ.bracket_symbol hPP hQ,
    Φ.bracket_symbol hP (Φ.ad_mem_orderLT hP' hQ), Φ.bracket_symbol hP' (Φ.ad_mem_orderLT hP hQ),
    ← map_sub]
  congr 1
  simp only [ad_apply]
  noncomm_ring

theorem pow_bracket_symbol {a : ℕ} {Q : D} (hQ : Q ∈ Φ.orderLT (a + 1)) (k : ℕ) :
    (Φ.bracket P ^ k) (Φ.symbol a Q) = Φ.symbol a ((ad P ^ k) Q) := by
  induction k generalizing Q with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ_apply, pow_succ_apply, Φ.bracket_symbol hP hQ, ih (Φ.ad_mem_orderLT hP hQ)]

end DifferentialFrame
