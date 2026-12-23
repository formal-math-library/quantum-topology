import Canon.FoamCategories.Webster.Proofs.CupFirst.BoxFlip
import Canon.FoamCategories.Webster.Proofs.CupFirst.BoxProjective
import Canon.FoamCategories.Webster.Proofs.CupFirst.CupInduced
import Canon.Lemmas.FloerLinks.Webster.RestrictedPartProjective
import Canon.Lemmas.FloerLinks.Webster.StandardStrata

/-!
# Products with a cup at the first place

A diagram below that ends at the box in front forms a projective right module over the algebra of
the box, by reflection. If the part of a left module below that begins with the box is projective
over the algebra of the box, the product with the cup at the first place has no higher `Tor`, and
it is the product of the module of the box with that part.

## Main statements

* `FloerLinks.Webster.CupFirst.projective_restrictedPart_op_placedBox`: the mirror of
  projectivity of the box in front.
* `FloerLinks.Webster.CupFirst.isTorAcyclic_cupBimodule_zero`: no higher `Tor`.
* `FloerLinks.Webster.CupFirst.cupTensorEquiv`: the product.
-/

noncomputable section

universe u v

namespace FloerLinks.Webster.CupFirst

open FoamCat.Webster KLR KLR.CupCap QuantumGroup MulOpposite BalancedTensorProduct
open scoped Classical

variable {I : Type u} [Fintype I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsParameterPolynomials C Q)] {D : ℕ} {w : List I}
  {l : ℕ} {lamPlus : Fin (l + 2) → I → ℕ} {ν : Multiset I}

variable (C Q w) in
/-- The diagrams that end at the box in front of one arrangement, read in the opposite algebra: a
right module over the algebra of the box. -/
abbrev BoxRightPart (t : StendhalTriple (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν) : Type max u v :=
  restrictedPart (NonUnitalRingHom.op (↑(placedBox C Q w lamPlus t) :
    Block C Q w (lamPlus (0 : Fin (l + 1)).castSucc) (lamPlus (0 : Fin (l + 1)).succ) →ₙ+*
      TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus 0)))
    (TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus 0))ᵐᵒᵖ

omit [Fintype I] in
/-- **The diagrams that end at the box in front of one arrangement are projective over it.** -/
theorem projective_restrictedPart_op_placedBox
    (t : StendhalTriple (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν) :
    Module.Projective
      (Block C Q w (lamPlus (0 : Fin (l + 1)).castSucc) (lamPlus (0 : Fin (l + 1)).succ))ᵐᵒᵖ
      (BoxRightPart C Q w t) := by
  have := projective_placedBox (C := C) (Q := Q) (w := w) lamPlus t
  exact projective_restrictedPart_op (flipRingEquiv Q lamPlus)
    (flipRingEquiv Q (capPair lamPlus (0 : Fin (l + 1))))
    fun b => unop_injective (flip_placedBox t b)

attribute [local instance] tensorLeftModule tensorRightModule

variable {N : Type max u v} [AddCommGroup N]
  [Module (TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus 0)) N]

omit [Fintype I] in
/-- **The cup at the first place has no higher `Tor` with a module whose part at the box is
projective.** -/
theorem isTorAcyclic_cupBimodule_zero (hmod : HasCapModules C Q D w lamPlus 0 ν)
    (hN : Module.Projective
      (Block C Q w (lamPlus (0 : Fin (l + 1)).castSucc) (lamPlus (0 : Fin (l + 1)).succ))
      (restrictedPart (↑(boxBelow C Q w lamPlus ν) :
        Block C Q w (lamPlus (0 : Fin (l + 1)).castSucc) (lamPlus (0 : Fin (l + 1)).succ) →ₙ+*
          TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus 0)) N)) :
    IsTorAcyclic (TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus 0))
      (cupBimodule C Q D w lamPlus (0 : Fin (l + 1)) ν).carrier N := by
  have := projective_boxBelow C Q w lamPlus ν
  exact fun n => (isTorAcyclic_restriction _ N (isTorAcyclic_of_projective_right
    (M := BoxModule C Q D w (lamPlus (0 : Fin (l + 1)).castSucc)
      (lamPlus (0 : Fin (l + 1)).succ))) n).congr_left (cupInducedEquiv hmod)

variable (N) in
/-- The product with the cup at the first place is the product of the module of the box with the
part at the box. -/
def cupTensorEquiv (hmod : HasCapModules C Q D w lamPlus 0 ν) :
    BalancedTensorProduct (TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus 0))
        (cupBimodule C Q D w lamPlus (0 : Fin (l + 1)) ν).carrier N ≃+
      BalancedTensorProduct
        (Block C Q w (lamPlus (0 : Fin (l + 1)).castSucc) (lamPlus (0 : Fin (l + 1)).succ))
        (BoxModule C Q D w (lamPlus (0 : Fin (l + 1)).castSucc) (lamPlus (0 : Fin (l + 1)).succ))
        (restrictedPart (↑(boxBelow C Q w lamPlus ν) :
          Block C Q w (lamPlus (0 : Fin (l + 1)).castSucc) (lamPlus (0 : Fin (l + 1)).succ) →ₙ+*
            TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus 0)) N) :=
  (AddMonoidHom.toAddEquiv (map (cupInducedEquiv hmod).symm.toLinearMap LinearMap.id)
    (map (cupInducedEquiv hmod).toLinearMap LinearMap.id)
    (addHom_ext fun m n =>
      congrArg (fun z => tmulHom _ _ N z n) ((cupInducedEquiv hmod).apply_symm_apply m))
    (addHom_ext fun m n =>
      congrArg (fun z => tmulHom _ _ N z n) ((cupInducedEquiv hmod).symm_apply_apply m))).trans
  ((tensorAssoc _ _ _ _ N).trans
    (AddMonoidHom.toAddEquiv (map LinearMap.id (restrictionTensorEquiv _ N).toLinearMap)
      (map LinearMap.id (restrictionTensorEquiv _ N).symm.toLinearMap)
      (addHom_ext fun m n =>
        congrArg (tmulHom _ _ _ m) ((restrictionTensorEquiv _ N).symm_apply_apply n))
      (addHom_ext fun m n =>
        congrArg (tmulHom _ _ _ m) ((restrictionTensorEquiv _ N).apply_symm_apply n))))

omit [Fintype I] in
/-- The product on a class of the box above a diagram that begins with it. -/
theorem cupTensorEquiv_tmul (hmod : HasCapModules C Q D w lamPlus 0 ν)
    (b : Block C Q w (lamPlus (0 : Fin (l + 1)).castSucc) (lamPlus (0 : Fin (l + 1)).succ))
    (y : BoxRestriction C Q w lamPlus ν) (n : N) :
    cupTensorEquiv N hmod
        (tmulHom _ (cupBimodule C Q D w lamPlus (0 : Fin (l + 1)) ν).carrier N
          (frontClass C Q D w lamPlus ν (boxBelow C Q w lamPlus ν b * y.1)) n) =
      tmulHom _ _ _ (Submodule.Quotient.mk (op b))
        (restrictionTensorEquiv _ N (tmulHom _ _ N y n)) := by
  have e : (cupInducedEquiv hmod).symm
      (frontClass C Q D w lamPlus ν (boxBelow C Q w lamPlus ν b * y.1)) =
      tmulHom _ _ _ (Submodule.Quotient.mk (op b)) y :=
    (cupInducedEquiv hmod).symm_apply_eq.2 (cupInducedHom_tmul (D := D) b y).symm
  exact congrArg (fun z => map LinearMap.id (restrictionTensorEquiv _ N).toLinearMap
    (tensorAssoc _ _ _ _ N (tmulHom _ _ N z n))) e

end FloerLinks.Webster.CupFirst

end
