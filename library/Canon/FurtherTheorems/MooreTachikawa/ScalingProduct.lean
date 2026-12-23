/-
Products of scalings.
-/
import Canon.FurtherTheorems.MooreTachikawa.Basic

/-!
# Products of scalings

## Main definitions

* `FurtherTheorems.MooreTachikawa.Scaling.prod`: the diagonal scaling of a product.
-/

noncomputable section

open TensorProduct HopfAlgebra ComplexAlgebraicGroup
open LaurentPolynomial (T)

namespace FurtherTheorems.MooreTachikawa

namespace Scaling

variable {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
  {P : PoissonAlgebra ℂ A} {Q : PoissonAlgebra ℂ B}

/-- The coaction of the diagonal scaling of a product. -/
def prodCoaction (s : Scaling P) (t : Scaling Q) :
    RightComodule ℂ (LaurentPolynomial ℂ) (A ⊗[ℂ] B) where
  coact := (RightComodule.tensorAlgHom s.coactAlgHom t.coactAlgHom).toLinearMap
  coassoc := (s.isAlgebraCoaction.tensor t.isAlgebraCoaction).coassoc
  coact_counit := (s.isAlgebraCoaction.tensor t.isAlgebraCoaction).coact_counit

theorem formAction_prodCoaction (s : Scaling P) (t : Scaling Q) (z : LaurentPolynomial ℂ →ₐ[ℂ] ℂ)
    (x : A ⊗[ℂ] B) : (s.prodCoaction t).formAction z.toLinearMap x =
      Algebra.TensorProduct.map (s.act z) (t.act z) x :=
  ((s.isAlgebraCoaction.isAlgebraCoaction_tensor t.isAlgebraCoaction).point_apply z x).symm.trans
    (DFunLike.congr_fun (RightComodule.IsAlgebraCoaction.point_tensor _ _ z) x)

/-- The diagonal scaling of a product. -/
def prod (s : Scaling P) (t : Scaling Q) : Scaling (P.tensorProduct Q) where
  coaction := s.prodCoaction t
  coact_one := map_one (RightComodule.tensorAlgHom s.coactAlgHom t.coactAlgHom)
  coact_mul := map_mul (RightComodule.tensorAlgHom s.coactAlgHom t.coactAlgHom)
  scale_bracket z u v := by
    simp only [formAction_prodCoaction]
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add u u' hu hu' => simp only [map_add, LinearMap.add_apply, smul_add, hu, hu']
    | tmul a b =>
      induction v using TensorProduct.induction_on with
      | zero => simp
      | add v v' hv hv' => simp only [map_add, smul_add, hv, hv']
      | tmul c d =>
        simp only [PoissonAlgebra.tensorProduct, PoissonAlgebra.tensorProductBracket_tmul, map_add,
          Algebra.TensorProduct.map_tmul, map_mul, ← s.act_bracket, ← t.act_bracket, smul_add,
          smul_tmul', tmul_smul]

theorem prod_act (s : Scaling P) (t : Scaling Q) (z : LaurentPolynomial ℂ →ₐ[ℂ] ℂ) :
    (s.prod t).act z = Algebra.TensorProduct.map (s.act z) (t.act z) :=
  AlgHom.ext fun x ↦ ((s.prod t).act_apply z x).trans (s.formAction_prodCoaction t z x)

end Scaling

end FurtherTheorems.MooreTachikawa
