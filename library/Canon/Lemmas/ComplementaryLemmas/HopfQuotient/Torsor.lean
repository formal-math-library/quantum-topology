/-
The fibres of a homomorphism of affine groups are translates of its kernel.
-/
import Canon.Lemmas.ComplementaryLemmas.HopfQuotient.Points
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# The fibres of a homomorphism of affine groups

Let `q : A → H` be a map of commutative Hopf algebras, so a homomorphism from the group `P = Spec H`
to the group `M = Spec A`, with kernel `N`.  The fibre of `P → M` through a point `t` of `P`, with
values in an algebra `T`, is the translate `t N`.  So the functions on the fibre, `T ⊗[A] H`, are
the functions on the kernel with values in `T`.

## Main definitions

* `ComplementaryLemmas.kernelIdeal`: the ideal of the kernel.
* `ComplementaryLemmas.fibreEquivKernel`: the isomorphism of the fibre with the kernel.
-/

noncomputable section

namespace ComplementaryLemmas

open HopfAlgebra WithConv TensorProduct

variable {k A H T : Type*} [CommRing k] [CommRing A] [HopfAlgebra k A] [CommRing H]
  [HopfAlgebra k H] [CommRing T] [Algebra k T]

/-- The ideal of the kernel of a homomorphism of affine groups. -/
def kernelIdeal (q : A →ₐc[k] H) : Ideal H :=
  (RingHom.ker (Bialgebra.counitAlgHom k A)).map q

/-- The functions on the target are constant on the kernel. -/
theorem mk_apply_kernelIdeal (q : A →ₐc[k] H) (a : A) :
    Ideal.Quotient.mk (kernelIdeal q) (q a) =
      algebraMap k (H ⧸ kernelIdeal q) (Coalgebra.counit a) := by
  have h : a - algebraMap k A (Coalgebra.counit a) ∈ RingHom.ker (Bialgebra.counitAlgHom k A) := by
    simp
  have h1 := Ideal.mem_map_of_mem q h
  rw [map_sub, ← Ideal.Quotient.eq] at h1
  exact h1.trans (congrArg _ (AlgHomClass.commutes q _))

variable [Algebra A H] [IsScalarTower k A H] [Algebra A T] [IsScalarTower k A T]

section Points

variable (A) (t : H →ₐ[k] T)

/-- The given point of the source, with values in the functions on the fibre product. -/
def leftPoint : H →ₐ[k] T ⊗[A] H :=
  (Algebra.TensorProduct.includeLeft : T →ₐ[k] T ⊗[A] H).comp t

variable (H T) in
/-- The general point of the fibre. -/
def rightPoint : H →ₐ[k] T ⊗[A] H :=
  (Algebra.TensorProduct.includeRight : H →ₐ[A] T ⊗[A] H).restrictScalars k

/-- The general point of the fibre, divided by the given point. -/
def quotientPoint : H →ₐ[k] T ⊗[A] H :=
  (toConv ((leftPoint A t).comp (antipodeAlgHom k H)) * toConv (rightPoint A H T)).ofConv

end Points

variable (q : A →ₐc[k] H) (hq : ∀ a, q a = algebraMap A H a) (t : H →ₐ[k] T)
  (ht : ∀ a, t (algebraMap A H a) = algebraMap A T a)

include hq ht in
/-- The general point of the fibre, divided by the given point, lies in the kernel. -/
theorem quotientPoint_apply_eq_zero (x : H) (hx : x ∈ kernelIdeal q) :
    quotientPoint A t x = 0 := by
  have h : (quotientPoint A t).comp (q : A →ₐ[k] H) =
      (1 : WithConv (A →ₐ[k] T ⊗[A] H)).ofConv := by
    refine antipode_convMul_comp q ?_
    rw [toConv_ofConv, mul_one, ofConv_toConv]
    refine AlgHom.ext fun a => ?_
    change (1 : T) ⊗ₜ[A] q a = t (q a) ⊗ₜ[A] (1 : H)
    rw [hq, ht, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      TensorProduct.smul_tmul]
  have h1 : kernelIdeal q ≤ RingHom.ker (quotientPoint A t) :=
    Ideal.map_le_iff_le_comap.mpr fun a ha => by
      have h2 : quotientPoint A t (q a) = algebraMap k _ (Coalgebra.counit a) := congr($h a)
      rw [Ideal.mem_comap, RingHom.mem_ker, h2]
      have h3 : Coalgebra.counit (R := k) a = 0 := ha
      rw [h3, map_zero]
  exact h1 hx

/-- The general point of the kernel. -/
def kernelPoint (T : Type*) [CommRing T] [Algebra k T] : H →ₐ[k] T ⊗[k] (H ⧸ kernelIdeal q) :=
  (Algebra.TensorProduct.includeRight).comp (Ideal.Quotient.mkₐ k (kernelIdeal q))

/-- The given point of the source, with values in the functions on the kernel. -/
def constPoint : H →ₐ[k] T ⊗[k] (H ⧸ kernelIdeal q) :=
  (Algebra.TensorProduct.includeLeft : T →ₐ[k] T ⊗[k] (H ⧸ kernelIdeal q)).comp t

/-- The product of the given point with the general point of the kernel. -/
def productPoint : H →ₐ[k] T ⊗[k] (H ⧸ kernelIdeal q) :=
  (toConv (constPoint q t) * toConv (kernelPoint q T)).ofConv

omit [IsScalarTower k A H] [IsScalarTower k A T] in
include hq ht in
/-- The product of the given point with a point of the kernel has the same image as the given
point. -/
theorem productPoint_algebraMap (a : A) :
    productPoint q t (algebraMap A H a) = algebraMap A T a ⊗ₜ 1 := by
  have h : (kernelPoint q T).comp (q : A →ₐ[k] H) =
      (1 : WithConv (A →ₐ[k] T ⊗[k] (H ⧸ kernelIdeal q))).ofConv := AlgHom.ext fun a =>
    (congrArg (Algebra.TensorProduct.includeRight : _ →ₐ[k] T ⊗[k] (H ⧸ kernelIdeal q))
      (mk_apply_kernelIdeal q a)).trans (AlgHom.commutes _ _)
  rw [← hq, ← ht, ← hq]
  exact congr($(convMul_comp_of_eq_one q (f := constPoint q t) h) a)

/-- The map from the functions on the fibre to the functions on the kernel. -/
def fibreToKernel : T ⊗[A] H →ₐ[T] T ⊗[k] (H ⧸ kernelIdeal q) :=
  Algebra.TensorProduct.lift (Algebra.TensorProduct.includeLeft : T →ₐ[T] _)
    { productPoint q t with
      commutes' := fun a => productPoint_algebraMap q hq t ht a } fun _ _ => .all _ _

/-- The map from the functions on the kernel to the functions on the fibre. -/
def kernelToFibre : T ⊗[k] (H ⧸ kernelIdeal q) →ₐ[T] T ⊗[A] H :=
  Algebra.TensorProduct.lift (Algebra.TensorProduct.includeLeft : T →ₐ[T] _)
    (Ideal.Quotient.liftₐ (kernelIdeal q) (quotientPoint A t)
      (quotientPoint_apply_eq_zero q hq t ht)) fun _ _ => .all _ _

omit [IsScalarTower k A H] in
/-- The map to the functions on the kernel on the given point. -/
theorem fibreToKernel_comp_leftPoint :
    ((fibreToKernel q hq t ht).restrictScalars k).comp (leftPoint A t) = constPoint q t :=
  AlgHom.ext fun x => by simp [fibreToKernel, leftPoint, constPoint]

/-- The map to the functions on the kernel on the general point of the fibre. -/
theorem fibreToKernel_comp_rightPoint :
    ((fibreToKernel q hq t ht).restrictScalars k).comp (rightPoint A H T) = productPoint q t :=
  AlgHom.ext fun x => by
    simp [fibreToKernel, rightPoint, ← Algebra.TensorProduct.one_def]

/-- The map from the functions on the kernel on the given point. -/
theorem kernelToFibre_comp_constPoint :
    ((kernelToFibre q hq t ht).restrictScalars k).comp (constPoint q t) = leftPoint A t :=
  AlgHom.ext fun x => by simp [kernelToFibre, leftPoint, constPoint]

/-- The map from the functions on the kernel on the general point of the kernel. -/
theorem kernelToFibre_comp_kernelPoint :
    ((kernelToFibre q hq t ht).restrictScalars k).comp (kernelPoint q T) = quotientPoint A t :=
  AlgHom.ext fun x => by
    change kernelToFibre q hq t ht (1 ⊗ₜ Ideal.Quotient.mk (kernelIdeal q) x) = _
    rw [kernelToFibre, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    rfl

/-- The fibre of a homomorphism of affine groups through a point is isomorphic to the kernel. -/
def fibreEquivKernel : T ⊗[A] H ≃ₐ[T] T ⊗[k] (H ⧸ kernelIdeal q) :=
  AlgEquiv.ofAlgHom (fibreToKernel q hq t ht) (kernelToFibre q hq t ht)
    (Algebra.TensorProduct.ext (AlgHom.ext fun x => by simp [fibreToKernel, kernelToFibre])
      (Ideal.Quotient.algHom_ext k <| AlgHom.ext fun x =>
        (congrArg (fibreToKernel q hq t ht)
          congr($(kernelToFibre_comp_kernelPoint q hq t ht) x)).trans
            congr($(comp_antipode_convMul ((fibreToKernel q hq t ht).restrictScalars k)
              (fibreToKernel_comp_leftPoint q hq t ht)
                (fibreToKernel_comp_rightPoint q hq t ht)) x)))
    (Algebra.TensorProduct.ext (AlgHom.ext fun x => by simp [fibreToKernel, kernelToFibre])
      (AlgHom.ext fun x =>
        (congrArg (kernelToFibre q hq t ht)
          congr($(fibreToKernel_comp_rightPoint q hq t ht) x)).trans
            congr($(comp_convMul ((kernelToFibre q hq t ht).restrictScalars k)
              (kernelToFibre_comp_constPoint q hq t ht)
                (kernelToFibre_comp_kernelPoint q hq t ht)) x)))

end ComplementaryLemmas
