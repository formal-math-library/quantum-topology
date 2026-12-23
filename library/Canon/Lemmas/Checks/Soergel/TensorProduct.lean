import Mathlib.LinearAlgebra.DirectSum.TensorProduct
import Canon.Lemmas.Checks.Soergel.ComplexEquivalence

/-!
# The tensor product of two complexes of graded bimodules

The tensor product of two complexes of graded bimodules is the sum of the tensor products of their
terms over the polynomial ring (`Checks.SoergelComplexes.tensorEquiv`), with the differential given
by the Leibniz rule (`Checks.SoergelComplexes.d_pure`).
-/

open CategoryTheory MulOpposite Soergel TensorProduct

noncomputable section

namespace Checks.SoergelComplexes

variable {k : Type} [CommRing k] {n : ℕ}

namespace GradedBimodule

/-- The underlying module of a graded bimodule with the action of the polynomials from the right. -/
def RightModule (M : GradedBimodule k n) : Type :=
  M.carrier

variable (M N : GradedBimodule k n)

instance : AddCommGroup (RightModule M) :=
  M.addCommGroup

instance : Module k (RightModule M) :=
  M.module

instance : Module (MvPolynomial (Fin n) k) (RightModule M) :=
  Module.compHom M.carrier (RingEquiv.toOpposite (MvPolynomial (Fin n) k)).toRingHom

instance : IsScalarTower k (MvPolynomial (Fin n) k) (RightModule M) where
  smul_assoc c f m := smul_assoc c (op f) (show M.carrier from m)

/-- The pure tensors over the polynomial ring, as a bilinear map over the ground ring. -/
def tensorMk : M.carrier →ₗ[k] N.carrier →ₗ[k]
    RightModule M ⊗[MvPolynomial (Fin n) k] N.carrier :=
  LinearMap.mk₂ k (fun m m' => (show RightModule M from m) ⊗ₜ m')
    (fun m m' v => add_tmul (show RightModule M from m) (show RightModule M from m') v)
    (fun c m v => smul_tmul' c (show RightModule M from m) v)
    (fun m v v' => tmul_add (show RightModule M from m) v v')
    fun c m v => tmul_smul c (show RightModule M from m) v

end GradedBimodule

open GradedBimodule

variable (C D : CochainComplex (GradedBimodule k n) ℤ)

/-- The tensor products over the polynomial ring of the terms of two complexes. -/
abbrev TensorTerm (p : ℤ × ℤ) : Type :=
  RightModule (C.X p.1) ⊗[MvPolynomial (Fin n) k] (D.X p.2).carrier

/-- The pairing of the direct sums of the terms of two complexes. -/
def pairing : (DirectSum ℤ fun p => (C.X p).carrier) →ₗ[k] (DirectSum ℤ fun q => (D.X q).carrier)
    →ₗ[k] DirectSum (ℤ × ℤ) (TensorTerm C D) :=
  DirectSum.toModule k ℤ _ fun p => LinearMap.flip <| DirectSum.toModule k ℤ _ fun q =>
    LinearMap.flip <| (tensorMk (C.X p) (D.X q)).compr₂
      (DirectSum.lof k (ℤ × ℤ) (TensorTerm C D) (p, q))

/-- The pairing of elements of two terms is their tensor product. -/
theorem pairing_lof_lof (p q : ℤ) (x : (C.X p).carrier) (y : (D.X q).carrier) :
    pairing C D (DirectSum.lof k ℤ (fun p => (C.X p).carrier) p x)
      (DirectSum.lof k ℤ (fun q => (D.X q).carrier) q y) =
      DirectSum.lof k (ℤ × ℤ) (TensorTerm C D) (p, q) (tensorMk (C.X p) (D.X q) x y) := by
  rw [pairing, DirectSum.toModule_lof, LinearMap.flip_apply, DirectSum.toModule_lof,
    LinearMap.flip_apply, LinearMap.compr₂_apply]

/-- The pairing is balanced for the variables. -/
theorem pairing_balanced (i : Fin n) (x : DirectSum ℤ fun p => (C.X p).carrier)
    (y : DirectSum ℤ fun q => (D.X q).carrier) :
    pairing C D (DirectSum.lmap (fun p => (C.X p).mulRight i) x) y =
      pairing C D x (DirectSum.lmap (fun q => (D.X q).mulLeft i) y) := by
  have h : (pairing C D) ∘ₗ DirectSum.lmap (fun p => (C.X p).mulRight i) =
      (pairing C D).compl₂ (DirectSum.lmap fun q => (D.X q).mulLeft i) := by
    refine DirectSum.linearMap_ext _ fun p => LinearMap.ext fun x =>
      DirectSum.linearMap_ext _ fun q => LinearMap.ext fun y => ?_
    simp only [LinearMap.comp_apply, LinearMap.compl₂_apply]
    rw [DirectSum.lmap_lof, pairing_lof_lof, DirectSum.lmap_lof, pairing_lof_lof]
    exact congrArg _ (smul_tmul (MvPolynomial.X i : MvPolynomial (Fin n) k)
      (show RightModule (C.X p) from x) y)
  exact LinearMap.congr_fun (LinearMap.congr_fun h x) y

/-- The map from the tensor product of the library to the sum of the tensor products of the
terms. -/
def toTerms : ((total C).tensor (total D)).carrier →ₗ[k] DirectSum (ℤ × ℤ) (TensorTerm C D) :=
  BimoduleComplex.tensorLift (total C) (total D) (pairing C D) (pairing_balanced C D)

/-- The pure tensors of homogeneous elements in the tensor product of the library. -/
def pure (p q : ℤ) : (C.X p).carrier →ₗ[k] (D.X q).carrier →ₗ[k]
    ((total C).tensor (total D)).carrier :=
  (BimoduleComplex.tmulₗ (total C) (total D)).compl₁₂ (summand C p) (summand D q)

/-- The map to the sum of the tensor products on a pure tensor of elements of two terms. -/
theorem toTerms_pure (p q : ℤ) (x : (C.X p).carrier) (y : (D.X q).carrier) :
    toTerms C D (pure C D p q x y) =
      DirectSum.lof k (ℤ × ℤ) (TensorTerm C D) (p, q) (tensorMk (C.X p) (D.X q) x y) :=
  pairing_lof_lof C D p q x y

/-- The pure tensors are balanced for the variables. -/
theorem pure_mulRight (p q : ℤ) (i : Fin n) (x : (C.X p).carrier) (y : (D.X q).carrier) :
    pure C D p q ((C.X p).mulRight i x) y = pure C D p q x ((D.X q).mulLeft i y) := by
  have h := BimoduleComplex.xr_tmul (total C) (total D) i (summand C p x) (summand D q y)
  refine Eq.trans ?_ (h.trans ?_)
  · exact congrArg (fun z => BimoduleComplex.tmul (total C) (total D) z _)
      (DirectSum.lmap_lof (fun p => (C.X p).mulRight i) p x).symm
  · exact congrArg (fun z => BimoduleComplex.tmul (total C) (total D) _ z)
      (DirectSum.lmap_lof (fun q => (D.X q).mulLeft i) q y)

/-- The pure tensors are balanced for the polynomials. -/
theorem pure_op_smul (p q : ℤ) (r : MvPolynomial (Fin n) k) (x : (C.X p).carrier)
    (y : (D.X q).carrier) : pure C D p q (op r • x) y = pure C D p q x (r • y) := by
  induction r using MvPolynomial.induction_on generalizing x y with
  | C c =>
    rw [← MvPolynomial.algebraMap_eq, ← MulOpposite.algebraMap_apply, algebraMap_smul,
      algebraMap_smul, map_smul, map_smul, LinearMap.smul_apply]
  | add r s hr hs => rw [op_add, add_smul, add_smul, map_add, map_add, LinearMap.add_apply, hr, hs]
  | mul_X r i hr =>
    rw [mul_comm, op_mul, mul_smul, hr, mul_smul]
    exact pure_mulRight C D p q i x (r • y)

/-- The map from the sum of the tensor products of the terms to the tensor product of the
library. -/
def ofTerms : DirectSum (ℤ × ℤ) (TensorTerm C D) →+ ((total C).tensor (total D)).carrier :=
  DirectSum.toAddMonoid fun p => TensorProduct.liftAddHom
    (M := RightModule (C.X p.1)) (N := (D.X p.2).carrier)
    (LinearMap.toAddMonoidHom'.comp (pure C D p.1 p.2).toAddMonoidHom)
    fun r x y => pure_op_smul C D p.1 p.2 r x y

/-- The map from the sum of the tensor products on a pure tensor. -/
theorem ofTerms_lof (p q : ℤ) (x : (C.X p).carrier) (y : (D.X q).carrier) :
    ofTerms C D (DirectSum.lof k (ℤ × ℤ) (TensorTerm C D) (p, q)
      (tensorMk (C.X p) (D.X q) x y)) = pure C D p q x y := by
  rw [ofTerms, DirectSum.lof_eq_of, DirectSum.toAddMonoid_of]
  rfl

/-- The two maps between the tensor products are inverse to each other. -/
theorem ofTerms_toTerms (t : ((total C).tensor (total D)).carrier) :
    ofTerms C D (toTerms C D t) = t := by
  induction t using BimoduleComplex.tensor_induction with
  | tmul m m' =>
    induction m using total_induction with
    | summand p x =>
      induction m' using total_induction with
      | summand q y =>
        exact (congrArg (ofTerms C D) (toTerms_pure C D p q x y)).trans (ofTerms_lof C D p q x y)
      | add m v hm hv => rw [BimoduleComplex.tmul_add, map_add, map_add, hm, hv]
    | add m v hm hv => rw [BimoduleComplex.add_tmul, map_add, map_add, hm, hv]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- The two maps between the tensor products are inverse to each other, on the other side. -/
theorem toTerms_ofTerms (z : DirectSum (ℤ × ℤ) (TensorTerm C D)) :
    toTerms C D (ofTerms C D z) = z := by
  induction z using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero]
  | of p t =>
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero, map_zero]
    | tmul x y =>
      exact (congrArg (toTerms C D) (ofTerms_lof C D p.1 p.2 x y)).trans
        (toTerms_pure C D p.1 p.2 x y)
    | add t v ht hv => rw [map_add, map_add, map_add, ht, hv]
  | add z w hz hw => rw [map_add, map_add, hz, hw]

/-- The tensor product of two complexes of graded bimodules is the sum of the tensor products
over the polynomial ring of their terms. -/
def tensorEquiv :
    ((total C).tensor (total D)).carrier ≃ₗ[k] DirectSum (ℤ × ℤ) (TensorTerm C D) where
  __ := toTerms C D
  invFun := ofTerms C D
  left_inv := ofTerms_toTerms C D
  right_inv := toTerms_ofTerms C D

/-- The pure tensor `x ⊗ y` of elements of the terms of degrees `p` and `q` is the pure tensor over
the polynomial ring. -/
theorem tensorEquiv_pure (p q : ℤ) (x : (C.X p).carrier) (y : (D.X q).carrier) :
    tensorEquiv C D (pure C D p q x y) =
      DirectSum.lof k (ℤ × ℤ) (TensorTerm C D) (p, q) (tensorMk (C.X p) (D.X q) x y) :=
  toTerms_pure C D p q x y

/-- The polynomials act from the left on the first factor and from the right on the second. -/
theorem xl_xr_pure (p q : ℤ) (x : (C.X p).carrier) (y : (D.X q).carrier) (i : Fin n) :
    ((total C).tensor (total D)).xl i (pure C D p q x y) =
        pure C D p q ((MvPolynomial.X i : MvPolynomial (Fin n) k) • x) y ∧
      ((total C).tensor (total D)).xr i (pure C D p q x y) =
        pure C D p q x (op (MvPolynomial.X i : MvPolynomial (Fin n) k) • y) :=
  ⟨congrArg (fun z => BimoduleComplex.tmul (total C) (total D) z (summand D q y))
    (DirectSum.lmap_lof (fun p => (C.X p).mulLeft i) p x),
    congrArg (BimoduleComplex.tmul (total C) (total D) (summand C p x))
      (DirectSum.lmap_lof (fun q => (D.X q).mulRight i) q y)⟩

/-- The sign operator on a term of a complex. -/
theorem sign_summand (p : ℤ) (x : (C.X p).carrier) :
    (total C).sign (summand C p x) = ((p.negOnePow : ℤ) : k) • summand C p x := by
  have h : (total C).sign ∘ₗ summand C p = ((p.negOnePow : ℤ) : k) • summand C p :=
    Internal.ext_of_isInternal _ (C.X p).isInternal fun a v hv =>
      (total C).sign_of_mem (a := a) (b := p) ⟨v, hv, rfl⟩
  exact LinearMap.congr_fun h x

/-- The Leibniz rule: `d (x ⊗ y) = d x ⊗ y + (-1)^p x ⊗ d y` for `x` in the term of degree `p`. -/
theorem d_pure (p q : ℤ) (x : (C.X p).carrier) (y : (D.X q).carrier) :
    ((total C).tensor (total D)).d (pure C D p q x y) =
      pure C D (p + 1) q (linear (C.d p (p + 1)) x) y +
        ((p.negOnePow : ℤ) : k) • pure C D p (q + 1) x (linear (D.d q (q + 1)) y) := by
  have h := BimoduleComplex.tensor_d_tmul (total C) (total D) (summand C p x) (summand D q y)
  rw [sign_summand, BimoduleComplex.smul_tmul] at h
  refine h.trans (congrArg₂ (· + ·) ?_ (congrArg _ ?_))
  · exact congrArg (fun z => BimoduleComplex.tmul (total C) (total D) z _) (totalD_lof C p x)
  · exact congrArg (fun z => BimoduleComplex.tmul (total C) (total D) _ z) (totalD_lof D q y)

/-- The part of bidegree `(a, b)` is spanned by the pure tensors of homogeneous elements of the
terms of degrees `p` and `b - p` whose internal degrees add up to `a`. -/
theorem tensor_piece_eq_span (a b : ℤ) :
    ((total C).tensor (total D)).piece a b = Submodule.span k {t | ∃ (p i : ℤ)
      (x : (C.X p).carrier) (y : (D.X (b - p)).carrier), x ∈ (C.X p).piece i ∧
        y ∈ (D.X (b - p)).piece (a - i) ∧ pure C D p (b - p) x y = t} := by
  refine congrArg (Submodule.span k) (Set.ext fun t => ?_)
  constructor
  · rintro ⟨i, p, _, _, ⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨p, i, x, y, hx, hy, rfl⟩
  · rintro ⟨p, i, x, y, hx, hy, rfl⟩
    exact ⟨i, p, _, _, ⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩, rfl⟩

end Checks.SoergelComplexes
