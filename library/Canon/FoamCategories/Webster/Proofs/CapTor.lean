/-
The vanishing of Tor against the module of the box.
-/
import Canon.FoamCategories.Webster.Proofs.RankTor
import Canon.Lemmas.FloerLinks.Webster.Proofs.BoxSeries
import Canon.Lemmas.FloerLinks.Webster.Proofs.BoxStratum
import Canon.Lemmas.FloerLinks.Webster.TensorCorner
import Canon.Lemmas.FoamCategories.Webster.LongestWords

/-!
# Tor against the module of the box

In the algebra of the labels `(λ, λ*)` of a cap the module of the box lives on the triples with
no black strand on the right of both red strands, and the quotient by the triples with some black
strand on their left is semisimple. So the right module of the box has `Tor` only in the degree
`2ρ^∨(λ)` with the modules killed by those triples (Webster, Corollary 7.10).

## Main results

* `FloerLinks.Webster.torVanishes_box`
-/

noncomputable section

universe u v

open MulOpposite QuantumGroup KLR KLR.CupCap FoamCat.Webster

namespace FloerLinks.Webster

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [hQ : Fact (IsParameterPolynomials C Q)]
  {w : List I} (hC : C.IsFiniteType) (hw : C.IsLongestWord w) (lam : I → ℕ)

variable (C D Q w) in
/-- The module of the box as a right module. -/
abbrev boxRight : RightGradedModuleCat
    (grading C Q D ![lam, dualWeight C w lam] (content C w lam)) ℤ :=
  rightModule (TensorProductAlgebra.flipHom Q ![lam, dualWeight C w lam]) (unop_flipHom_mem C Q D)
    (boxObj C D Q w lam).obj

omit [Fintype I] [DecidableEq I] hQ in
/-- A module killed by the triples with a black strand on the left of the right red strand is
killed by the ideal that they generate. -/
theorem lastRedIdeal_smul_eq_zero {N : Type (max u v)} [AddCommGroup N]
    [Module (TensorProductAlgebra Q ![lam, dualWeight C w lam] (content C w lam)) N]
    (hN : ∀ s : StendhalTriple ![lam, dualWeight C w lam] (content C w lam),
      (s.kappa 1 : ℕ) ≠ 0 → ∀ x : N, TensorProductAlgebra.idem Q _ s • x = 0)
    {a : TensorProductAlgebra Q ![lam, dualWeight C w lam] (content C w lam)}
    (ha : a ∈ lastRedIdeal Q ![lam, dualWeight C w lam] (content C w lam)
      (Multiset.card (content C w lam))) (x : N) : a • x = 0 := by
  have h : a ∈ (⨅ y : N, (AddMonoidHom.ker
      ((smulAddHom (TensorProductAlgebra Q ![lam, dualWeight C w lam] (content C w lam))
        N).flip y)) : AddSubgroup _) :=
    mem_of_mem_lastRedIdeal Q _ (fun u hu p q => AddSubgroup.mem_iInf.2 fun y => by
      show (p * TensorProductAlgebra.idem Q _ u * q) • y = 0
      rw [← smul_smul, ← smul_smul]
      rw [hN u (fun h0 => ?_), smul_zero]
      have h1 : Multiset.card (content C w lam) - (u.kappa 1 : ℕ) <
          Multiset.card (content C w lam) := hu
      omega) ha
  exact AddSubgroup.mem_iInf.1 h x

include hC hw in
/-- **Tor of the box lives in one degree** against the modules killed by the triples with a black
strand on the left of the right red strand. -/
theorem torVanishes_box (N : Type (max u v)) [AddCommGroup N]
    [Module (TensorProductAlgebra Q ![lam, dualWeight C w lam] (content C w lam)) N]
    (hN : ∀ s : StendhalTriple ![lam, dualWeight C w lam] (content C w lam),
      (s.kappa 1 : ℕ) ≠ 0 → ∀ x : N, TensorProductAlgebra.idem Q _ s • x = 0) :
    (∀ n, n + 1 ≠ twoRhoCheck C w lam →
      TorVanishes (TensorProductAlgebra Q ![lam, dualWeight C w lam] (content C w lam))
        (boxRight C Q D w lam).carrier n N) ∧
      (0 < twoRhoCheck C w lam → Subsingleton (BalancedTensorProduct
        (TensorProductAlgebra Q ![lam, dualWeight C w lam] (content C w lam))
          (boxRight C Q D w lam).carrier N)) := by
  rw [twoRhoCheck_eq_card_content]
  refine concentrated_of_rankIdeal_top (C := C) Q (lam := ![lam, dualWeight C w lam])
    (fun s hs m => ?_) (isSemisimpleRing_quotient_rankIdeal hQ.out hC hw lam) N fun a ha x => ?_
  · let m' : (boxObj C D Q w lam).obj.carrier := m
    show TensorProductAlgebra.flip Q ![lam, dualWeight C w lam]
      (TensorProductAlgebra.idem Q _ s) • m' = 0
    rw [TensorProductAlgebra.flip_idem]
    exact idem_smul_boxObj_eq_zero C D Q w lam hC hw
      (show (s.kappa 1 : ℕ) < _ from Nat.lt_of_sub_pos hs) m'
  · exact lastRedIdeal_smul_eq_zero lam hN ha x

end FloerLinks.Webster

end
