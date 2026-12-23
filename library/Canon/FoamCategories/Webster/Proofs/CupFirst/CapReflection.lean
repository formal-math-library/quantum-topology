import Canon.FoamCategories.Webster.Proofs.CupCapClasses.BaseValue
import Canon.Lemmas.FloerLinks.Webster.Moves.ExchangeReflection
import Canon.Lemmas.FloerLinks.Webster.Moves.PairSlides
import Canon.FoamCategories.Webster.Proofs.CupFirst.RestFlip

/-!
# A cap as the reflection of a bimodule isomorphic to its cup

A bimodule isomorphic to a cup becomes, reflected, the cap, with both actions turned through the
reflection. In a product with a cup at the first place on the left, a diagram above acts on the
tensors with the class in front as its juxtaposition with the box acts on the right factor.

## Main statements

* `FloerLinks.Webster.CupFirst.exists_capReflection`: the reflection.
* `FloerLinks.Webster.CupFirst.flip_topValue_smul_prodTmul_frontClass`: the action above.
-/

noncomputable section

universe u v

namespace FloerLinks.Webster.CupFirst

open FoamCat.Webster KLR KLR.CupCap QuantumGroup MulOpposite CategoryTheory
open RightGradedModuleCat RightGradedModuleCat.GradedBimodule
open Canon.Stendhal (RedAlgebra)
open FloerLinks.Webster.RedKLR
open scoped TensorProduct Classical

variable {I : Type u} [Fintype I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsParameterPolynomials C Q)] {D : ℕ} {w : List I}
  {l : ℕ}

omit [Fintype I] in
/-- **The cap from a bimodule isomorphic to its cup**, with both actions and the degrees. -/
theorem exists_capReflection [NeZero D] {R : Fin (l + 2) → I → ℕ} {j : Fin (l + 1)}
    {ls : Fin l → I → ℕ} {ν μ μ' : Multiset I} (e : R ∘ gapSkip j = ls)
    (h : ν + capContent C w R j = μ) (h' : ν + capContent C w R j = μ') (hN : μ = μ')
    {P : GradedBimodule (grading C Q D ls ν) (grading C Q D R μ') ℤ}
    (i : P ≅ castBimodule e rfl rfl h' (cupBimodule C Q D w R j ν)) :
    ∃ r : P.carrier ≃+ (castBimodule rfl h rfl rfl (capBimodule C Q D w R j ν)).carrier,
      (∀ (z : TensorProductAlgebra Q R μ) y,
        r (op (hN ▸ z : TensorProductAlgebra Q R μ') • y) =
          TensorProductAlgebra.flip Q R z • r y) ∧
      (∀ (t : TensorProductAlgebra Q ls ν) y, r (t • y) =
        op (TensorProductAlgebra.flip Q _ (relabelEquiv Q e.symm rfl t)) • r y) ∧
      ∀ n y, y ∈ P.deg n ↔
        r y ∈ (castBimodule rfl h rfl rfl (capBimodule C Q D w R j ν)).deg n := by
  subst e h
  obtain rfl : ν + capContent C w R j = μ' := h'
  obtain ⟨r, hl, hr, hd⟩ := isReflection_cup_cap (C := C) (Q := Q) (D := D) w R j ν
  let i' : P ≅ cupBimodule C Q D w R j ν := i
  refine ⟨(rightLinearEquivOfIso i').toAddEquiv.trans r, fun z y => ?_, fun t y => ?_,
    fun n y => ?_⟩
  · show r (i'.hom.1 (op z • y)) = TensorProductAlgebra.flip Q R z • r (i'.hom.1 y)
    rw [i'.hom.2.2.1]
    exact hr z _
  · show r (i'.hom.1 (t • y)) = op (TensorProductAlgebra.flip Q _ t) • r (i'.hom.1 y)
    rw [i'.hom.2.1]
    exact hl t _
  · refine Iff.trans ⟨fun hy => i'.hom.2.2.2 n y hy, fun hy => ?_⟩ (hd n (i'.hom.1 y))
    have hy' := i'.inv.2.2.2 n _ hy
    rwa [show i'.inv.1 (i'.hom.1 y) = y from
      congrArg (fun g : P ⟶ P => g.1 y) i'.hom_inv_id] at hy'

variable {R : Fin (l + 2) → I → ℕ} {ν : Multiset I} {μ g : I →₀ ℕ} {lr : ℕ}
  {ls : Fin lr → I → ℕ} {νs : Multiset I}
  (H : GradedBimodule (grading C Q D R (ν + capContent C w R 0)) (grading C Q D ls νs) ℤ)
  (hν : Finsupp.toMultiset μ = ν)
  (hg : Finsupp.toMultiset g = capContent C w R (0 : Fin (l + 1)))
  (hQ : IsParameterPolynomials C Q)

omit [Fintype I] in
/-- **A reflected diagram above the class in front is its juxtaposition, reflected, in the right
factor.** -/
theorem flip_topValue_smul_prodTmul_frontClass
    (c : RedAlgebra hQ.toOther (R ∘ gapSkip (0 : Fin (l + 1))) μ) (y : H.carrier) :
    TensorProductAlgebra.flip Q _ (topValue Q R hν hQ c) •
        prodTmul (cupBimodule C Q D w R (0 : Fin (l + 1)) ν) H (frontClass C Q D w R ν 1) y =
      prodTmul (cupBimodule C Q D w R (0 : Fin (l + 1)) ν) H (frontClass C Q D w R ν 1)
        (TensorProductAlgebra.flip Q R (restBelow C Q w R hν hg hQ c) • y) := by
  obtain ⟨c', hc', hc''⟩ := exists_flip_restBelow hν hg hQ c
  rw [← hc', ← hc'']
  refine Eq.trans ?_ (tmulHom_smul _ (restBelow C Q w R hν hg hQ c') y)
  show prodTmul (cupBimodule C Q D w R (0 : Fin (l + 1)) ν) H
      (topValue Q R hν hQ c' •
        (show (cupBimodule C Q D w R (0 : Fin (l + 1)) ν).carrier from
          frontClass C Q D w R ν 1)) y = _
  refine congrArg (fun x => prodTmul (cupBimodule C Q D w R (0 : Fin (l + 1)) ν) H x y) ?_
  exact ((tmul_one_smul_frontClass hν hg hQ c' 1).trans (congrArg _ (mul_one _))).trans
    ((op_smul_frontClass _ _).trans (congrArg _ (one_mul _))).symm

end FloerLinks.Webster.CupFirst

end
