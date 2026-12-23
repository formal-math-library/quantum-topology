import Canon.Braid.FramedAlexander.Proofs
import Canon.CGP.Kashaev.Statements
import Canon.CGP.RenormalizedInvariant.Proofs
import Canon.Lemmas.Braid.ClosedBraid.Closure
import Canon.Lemmas.Braid.ClosureDiagram.Components
import Canon.Lemmas.Braid.Geometric
import Canon.Lemmas.CGP.BraidClosure
import Canon.Lemmas.CGP.BraidClosureColours
import Canon.Lemmas.CGP.ZeroFramedClosure
import Canon.Lemmas.ColoredJones.FramedNormalized
import Canon.Lemmas.Diagram.Component

/-!
# Proof that the invariant of links coloured by the Kashaev module is the coloured Jones polynomial

A framed link is the closure of a braid with the blackboard framing, by Alexander's theorem for
framed links.  The closure of a braid word with all strands coloured by the module `V_0` is cut
open on its first strand.  The Reshetikhin–Turaev functor sends the braid to the matrix of the
word built from the matrices of the braiding of `V_0 ⊗ V_0` and of its inverse, and closing a
strand is a partial trace weighted by the eigenvalues of `K ^ (1 - r)`.  In a rescaled basis of
weight vectors these are the matrices of the state sum of the coloured Jones polynomial at
`T = exp (-π i / (2 r))` and `(-1) ^ (r - 1)` times its operator `K⁻¹`, so that the value of
`F'` is the value of the polynomial of the word cut open on its first strand up to the sign
`(-1) ^ ((r - 1) (m + 1))`, and the number of strands `m + 1` has the parity of the number of
components when all the framings vanish.  The quantum trace of the word with all strands closed
is the quantum integer `[r]`, its value on the unknot, times that polynomial, which is therefore
the quotient of the statement.
-/

namespace CGP

open CategoryTheory QuantumGroup UnrolledSl2 LaurentPolynomial

/-- Evaluating a Laurent polynomial with the variable inverted at a unit is evaluating the
polynomial at the inverse unit. -/
theorem eval₂_invert {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S) (x : Sˣ)
    (p : LaurentPolynomial R) : eval₂ f x (invert p) = eval₂ f x⁻¹ p := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | C_mul_T n a =>
    rw [map_mul, invert_C, invert_T, eval₂_C_mul_T, eval₂_C_mul_T, inv_zpow, zpow_neg]

/-- The invariant `N_r(S³, L, ω) = F'(L)` of a link with framing `0` on every component, all
coloured by the module `V_0`, is `(-1) ^ ((r - 1) n)` times the coloured Jones invariant of the
framed link for the colour `r`, divided by its value on the unknot, at
`q ^ (1 / 2) = exp (π i / (2 r))`: the framed link is the closure of a braid word with the
blackboard framing, and for every such word the quantum trace of the word is divisible by the
quantum trace of the unknot, and the value of the quotient gives the invariant.

Route: the source gives no proof: it states that `F'` of a link coloured by the module of Kashaev is
the invariant of Kashaev, which Murakami and Murakami identified with the coloured Jones polynomial
at the root of unity by comparing R-matrices. Here the comparison is made on a closed braid. A
framed link is the closure of a braid word with the blackboard framing by Alexander's theorem for
framed links (`Braid.exists_isBlackboardClosure_proved`), and the closure diagram of such a word has
as many components as the link (`Braid.IsClosedBraid.card_eq`,
`Braid.numComponents_closureDiagram`). The value of `F'` on the braid cut open on its first strand
is a state sum of the matrices of the braiding of `V_0` weighted by `K ^ (1 - r)`
(`QuantumGroup.UnrolledSl2.WeightModuleB.eval_braidTangle_typicalModule`); after rescaling the
weight vectors these matrices are those of the state sum of Garoufalidis and Lê at
`T = exp (-π i / (2 r))`
(`QuantumGroup.UnrolledSl2.WeightModuleB.braiding_typicalModule_zero_hom_apply_single`), and
`K ^ (1 - r)` is `(-1) ^ (r - 1)` times their `K⁻¹`; with `d(0) = (-1) ^ (r - 1)` the sign is
`(-1) ^ ((r - 1) (m + 1))`, and `m + 1` has the parity of the number of components because the
framings vanish (`Braid.even_add_card_component_closureDiagram`), the self-linking number of a
component being the writhe of its curve in the closure diagram
(`Braid.linkingMatrix_closureDiagram_self_eq_zero`). The state sum so obtained is the one of the
word cut open on its first strand; the quantum trace of the word with all strands of colour `r` is
the quantum integer `[r]` times it (`ColoredJones.quantumTrace_const_succ`, by Schur's lemma for the
action of quantum `sl(2)`), the unknot has the quantum trace `[r]`
(`ColoredJones.quantumTrace_const_one_nil`), and `[r]` is not zero in the domain of Laurent
polynomials, so the quotient is exact (`ColoredJones.unknot_mul_framedNormalized`,
`ColoredJones.framedNormalized_eq_T_mul_normalized`; the trace is the framed polynomial by
`ColoredJones.quantumTrace_const_eq_framed`, and the statement writes it in the variable `T⁻¹`).
Uniqueness of the value is the theorem `CGP.renormalized_wellDefined_proved`; the closure of the
word draws a link all of whose colours are `V_0`
(`RibbonDiagramB.strandColours_braidClosure_subset`), so that this value is that of
`CGP.IsSphereLinkValue`. -/
theorem renormalized_eq_coloredJones_proved (r : ℕ) [NeZero r] (hr : 2 ≤ r) (_h4 : ¬ 4 ∣ r) {n : ℕ}
    (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) (n + 1))
    (hK : ∀ i : Fin (n + 1), ∃ k : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1,
      (∀ t : ℝ, k.toFun 0 t = K.toFun i t ∧ k.framing 0 t = K.framing i t) ∧
        k.IsSelfLinkingNumber 0) :
    (∃ (m : ℕ) (w : List (Fin (m + 1 - 1) × Bool)),
        Braid.IsBlackboardClosure (Braid.BraidGroup.mk (m + 1) (FreeGroup.mk w)) K) ∧
      ∀ (m : ℕ) (w : List (Fin (m + 1 - 1) × Bool)),
        Braid.IsBlackboardClosure (Braid.BraidGroup.mk (m + 1) (FreeGroup.mk w)) K →
        ColoredJones.framed r 1 [] * ColoredJones.framedNormalized r (m + 1) w =
            ColoredJones.framed r (m + 1) w ∧
        ∀ x : ℂ,
          IsSphereLinkValue r (RibbonDiagramB.braidClosure (typicalModule r 0) w) x ↔
            x = (-1) ^ ((r - 1) * (n + 1)) *
              eval₂ (Int.castRingHom ℂ)
                (Units.mk0 (Complex.exp (Real.pi * Complex.I / (2 * r)))
                  (Complex.exp_ne_zero _))
                (invert (ColoredJones.framedNormalized r (m + 1) w)) := by
  constructor
  · obtain ⟨N, β, w, K', rfl, hcb, hbb, hiso⟩ := Braid.exists_isBlackboardClosure_proved K
    obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := by
      obtain ⟨f, -, -⟩ := hcb
      exact Nat.exists_eq_succ_of_ne_zero (f 0).pos.ne'
    exact ⟨m, w, w, K', rfl, hcb, hbb, hiso⟩
  · intro m w hclos
    have hK' : ∀ i, (K.component i).IsSelfLinkingNumber 0 := fun i => by
      obtain ⟨k, hk, h⟩ := hK i
      have hk' : k = K.component i := Knot.FramedLink.ext'
        (fun j t => by rw [Fin.fin_one_eq_zero j]; exact (hk t).1)
        (fun j t => by rw [Fin.fin_one_eq_zero j]; exact (hk t).2)
      exact hk' ▸ h
    have h0 := Braid.linkingMatrix_closureDiagram_self_eq_zero hclos hK'
    obtain ⟨w', K', hw', hcb, -, -⟩ := hclos
    have hr1 : 1 ≤ r := by omega
    refine ⟨?_, ?_⟩
    · rw [← ColoredJones.quantumTrace_const_eq_framed, ← ColoredJones.quantumTrace_const_eq_framed]
      exact ColoredJones.unknot_mul_framedNormalized r m.succ_ne_zero w
    intro x
    have hu : (Units.mk0 (Complex.exp (Real.pi * Complex.I / (2 * r)))
        (Complex.exp_ne_zero _))⁻¹ =
        Units.mk0 (Complex.exp (-(Real.pi * Complex.I) / (2 * r))) (Complex.exp_ne_zero _) :=
      Units.ext (by simp [neg_div, Complex.exp_neg])
    rw [eval₂_invert, hu, ColoredJones.framedNormalized_eq_T_mul_normalized]
    have hcard : Fintype.card (Braid.closureDiagram w).Component = n + 1 := by
      have hs : Equiv.Perm.SameCycle.setoid
            (Braid.BraidGroup.toPerm (m + 1) (Braid.BraidGroup.mk (m + 1) (FreeGroup.mk w'))) =
          Equiv.Perm.SameCycle.setoid (Braid.strandPerm w') := by
        rw [Braid.strandPerm_eq_toPerm_inv]
        exact Setoid.ext fun a b => Equiv.Perm.sameCycle_inv.symm
      rw [Diagram.PD.card_component, Braid.numComponents_closureDiagram, ← hw',
        Diagram.numCycles_eq_natCard, hs]
      exact hcb.card_eq
    have hval := WeightModuleB.isRenormalizedValueAt_braidClosure_typicalModule_zero
      (Units.mk0 (Complex.exp (-(Real.pi * Complex.I) / (2 * r))) (Complex.exp_ne_zero _)) rfl
      hr w h0 _ (RibbonDiagramB.IsotopicB.refl _)
    rw [hcard, Braid.writhe_closureOrientation, ← ColoredJones.wordExponent_eq_exponentSum]
      at hval
    have h00 : (∀ n : ℤ, (0 : ℂ) ≠ n) ∨ ∃ n : ℤ, (0 : ℂ) = n * r := Or.inr ⟨0, by simp⟩
    constructor
    · rintro ⟨-, -, -, α, hα, T, c, hT, hc, rfl⟩
      exact (renormalized_wellDefined_proved r hr).2 _ _ (RibbonDiagramB.IsotopicB.refl _) α 0 hα
        h00 _ _ ⟨hval.1, WeightModuleB.isSimple_typicalModule α, T, c, hT, hc, rfl⟩ hval
    · rintro rfl
      obtain ⟨-, -, T, c, hT, hc, hx⟩ := hval
      exact ⟨RibbonDiagramB.linkCode_braidClosure_isSome _ w,
        fun V hV => ⟨0, h00, RibbonDiagramB.strandColours_braidClosure_subset _ w hV⟩,
        hr, 0, h00, T, c, hT, hc, hx⟩

end CGP
