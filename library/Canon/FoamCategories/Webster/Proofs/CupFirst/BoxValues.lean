/-
The box of a cup at the first place below, on coloured diagrams of the box.
-/
import Canon.FoamCategories.Webster.Proofs.CupFirst.RestFlip
import Canon.FoamCategories.Webster.Proofs.CupFirst.RightPart

/-!
# The box below, on coloured diagrams

Every element of the algebra of the box is the class of a coloured diagram between units, one that
the box kills when the element is killed. Below, it is that diagram juxtaposed with the units of
the other strands, and the diagrams beside the box absorb the unit of the box.

## Main statements

* `FloerLinks.Webster.CupFirst.boxBelow_boxBlockClass`: the box below, juxtaposed.
* `FloerLinks.Webster.CupFirst.exists_boxBlockClass_killed`: what is killed, on diagrams.
* `FloerLinks.Webster.CupFirst.restBelow_mul_boxBelow_one`: the unit of the box is absorbed.
-/

noncomputable section

universe u v

namespace FloerLinks.Webster.CupFirst

open FoamCat.Webster KLR KLR.CupCap QuantumGroup MulOpposite
open KLR.StendhalTriple
open Canon.Stendhal (RedAlgebra redUnit)
open FloerLinks.Webster.Stendhal (boxLabels frame)
open FloerLinks.Webster.RedKLR
open scoped TensorProduct Classical

attribute [local instance high] instBEqOfDecidableEq

variable {I : Type u} [Fintype I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} {w : List I}
  {l : ℕ} {L : Fin (l + 2) → I → ℕ} {ν : Multiset I} {μ g : I →₀ ℕ}
  (hν : Finsupp.toMultiset μ = ν)
  (hg : Finsupp.toMultiset g = capContent C w L (0 : Fin (l + 1)))
  (hQ : IsParameterPolynomials C Q)

omit [Fintype I] in
/-- A class is that of the diagram between the units. -/
theorem boxBlockClass_redUnit_mul_mul
    (d : RedAlgebra hQ.toOther (boxLabels L (0 : Fin (l + 1))) g) :
    boxBlockClass C Q w L hg hQ (redUnit hQ.toOther _ g * d * redUnit hQ.toOther _ g) =
      boxBlockClass C Q w L hg hQ d :=
  congrArg (fun v => (TensorProductAlgebra.otherEquiv hQ _ hg).symm
    (Canon.TensorProductAlgebra.ofStendhal _ _ _ v)) (cornerValue_redUnit_mul_mul d)

omit [Fintype I] in
/-- Every element of the box is the class of a diagram between the units. -/
theorem exists_boxBlockClass_eq
    (b : Block C Q w (L (0 : Fin (l + 1)).castSucc) (L (0 : Fin (l + 1)).succ)) :
    ∃ d, redUnit hQ.toOther _ g * d * redUnit hQ.toOther _ g = d ∧
      boxBlockClass C Q w L hg hQ d = b := by
  obtain ⟨y, hy⟩ := (TensorProductAlgebra.otherEquiv hQ
    (capPair L (0 : Fin (l + 1))) hg).symm.surjective b
  obtain ⟨y, rfl⟩ := Canon.TensorProductAlgebra.ofStendhal_surjective _ _ y
  obtain ⟨d, rfl⟩ := cornerValue_surjective y
  have hU := (Canon.Stendhal.isIdempotentElem_redUnit hQ.toOther
    (boxLabels L (0 : Fin (l + 1))) g).eq
  refine ⟨redUnit hQ.toOther _ g * d * redUnit hQ.toOther _ g, ?_,
    (boxBlockClass_redUnit_mul_mul hg hQ d).trans hy⟩
  simp only [← mul_assoc, hU]
  rw [mul_assoc _ (redUnit hQ.toOther _ g) (redUnit hQ.toOther _ g), hU]

variable [Fact (IsParameterPolynomials C Q)]

omit [Fintype I] in
/-- What is killed in the box is the class of a diagram that the box kills. -/
theorem exists_boxBlockClass_killed
    {b : Block C Q w (L (0 : Fin (l + 1)).castSucc) (L (0 : Fin (l + 1)).succ)}
    (hb : op b ∈ boxRightKilled C Q D w _ _) :
    ∃ d, redUnit hQ.toOther _ g * d * redUnit hQ.toOther _ g = d ∧
      boxBlockClass C Q w L hg hQ d = b ∧
      d ∈ boxKilledColours hQ.toOther L 0 g (boxSubmodule C Q D w L hg hQ) := by
  obtain ⟨d, hd, rfl⟩ := exists_boxBlockClass_eq hg hQ b
  refine ⟨d, hd, rfl, mem_boxKilledColours.2 fun y => ?_⟩
  have hU := (Canon.Stendhal.isIdempotentElem_redUnit hQ.toOther
    (boxLabels L (0 : Fin (l + 1))) g).eq
  have hdU : d * redUnit hQ.toOther _ g = d := by
    rw [← hd, mul_assoc, hU]
  have hmul : boxBlockClass C Q w L hg hQ (d * y) =
      boxBlockClass C Q w L hg hQ d * boxBlockClass C Q w L hg hQ y := by
    conv_lhs => rw [← hdU]
    show (TensorProductAlgebra.otherEquiv hQ _ hg).symm
      (Canon.TensorProductAlgebra.ofStendhal _ _ _ (cornerValue _ _ _ _)) = _
    rw [cornerValue_mul, map_mul, map_mul]
    rfl
  show cornerValue _ _ _ (d * y) ∈ boxRelations C Q D w L 0 hg hQ
  exact (congrArg (fun c : Block C Q w (L (0 : Fin (l + 1)).castSucc) (L (0 : Fin (l + 1)).succ) =>
      op c ∈ boxRightKilled C Q D w _ _) hmul).mpr
    (Ideal.mul_mem_left _ (op (boxBlockClass C Q w L hg hQ y)) hb)

omit [Fintype I] in
/-- **The box below is the diagram of the box juxtaposed.** -/
theorem boxBelow_boxBlockClass (d : RedAlgebra hQ.toOther (boxLabels L (0 : Fin (l + 1))) g) :
    boxBelow C Q w L ν (boxBlockClass C Q w L hg hQ d) =
      belowValue C Q w L hν hg hQ (boxJoin 0 L hQ.toOther μ g
        ((redUnit hQ.toOther _ g * d * redUnit hQ.toOther _ g) ⊗ₜ redUnit hQ.toOther _ μ)) := by
  rw [boxBelow_apply, show redUnit hQ.toOther (L ∘ gapSkip (0 : Fin (l + 1))) μ =
      ∑ z : Canon.Stendhal.Triple μ l, Canon.KLR.e _ z.toSeq from rfl,
    TensorProduct.tmul_sum, map_sum, map_sum]
  refine Fintype.sum_equiv (tripleEquiv (lam := L ∘ gapSkip (0 : Fin (l + 1))) hν) _ _ fun t => ?_
  rw [placedBox_boxBlockClass hν hg hQ, tripleEquiv_apply, belowValue_eq,
    cornerValue_boxJoin (j := (0 : Fin (l + 1))) rfl]
  rfl

omit [Fintype I] in
/-- The diagrams beside the box are fixed by the unit of the box on either side. -/
theorem restBelow_mul_boxBelow_one
    (b : RedAlgebra hQ.toOther (L ∘ gapSkip (0 : Fin (l + 1))) μ) :
    restBelow C Q w L hν hg hQ b * boxBelow C Q w L ν 1 = restBelow C Q w L hν hg hQ b ∧
      boxBelow C Q w L ν 1 * restBelow C Q w L hν hg hQ b = restBelow C Q w L hν hg hQ b := by
  have h1 : boxBelow C Q w L ν 1 = restReadHom C Q w L hν hg hQ 1 := by
    rw [restReadHom_one, boxBelow_apply]
    exact Finset.sum_congr rfl fun t _ => placedBox_one_eq hν hg hQ t
  have hb : cornerValue hQ.toOther (L ∘ gapSkip (0 : Fin (l + 1))) μ b = StendhalAlgebra.toOther hQ
      (L ∘ gapSkip (0 : Fin (l + 1))) hν
      (StendhalAlgebra.ofOther hQ _ hν (cornerValue hQ.toOther _ μ b)) :=
    ((StendhalAlgebra.otherEquiv hQ _ hν).apply_symm_apply _).symm
  have h2 : restBelow C Q w L hν hg hQ b = restReadHom C Q w L hν hg hQ
      (StendhalAlgebra.ofOther hQ _ hν (cornerValue hQ.toOther _ μ b)) :=
    (restRead_eq hν hg hQ hb).symm
  rw [h1, h2, ← map_mul, ← map_mul, mul_one, one_mul]
  exact ⟨rfl, rfl⟩

end FloerLinks.Webster.CupFirst

end
