/-
Tests of the semiring of representations of a Hopf algebra and of its duality.
-/
import Canon.Hopf.RepSemiring
import Canon.Hopf.FDRep.Braided
import Canon.Hopf.FDRep.Pivotal
import Canon.Lemmas.Hopf.CharRep
import Canon.Lemmas.Hopf.Ribbon

/-!
# Tests of the semiring of representations

* The classes and the operations on them: `mk_surjective_and_eq_iff`, `operations_mk`,
  `dual_mk`; for a bialgebra `mk_add_mk`, `mk_mul_mk`, `zero_eq`, `one_eq`.
* The dimension `dim` is a homomorphism of semirings to `ℕ` which vanishes only at zero and which
  the duality preserves (`dim_dual`); hence no class other than zero has a negative.
* The source's setting: with a universal R-matrix the multiplication is commutative, and for a
  ribbon Hopf algebra the duality is an involutive automorphism of the semiring (`dualEquiv`).
* One-dimensional representations: the classes of the characters multiply by the convolution
  product, different characters have different classes, the dual of the class of `χ` is the
  class of `χ ∘ S` (`dual_mk_ofChar`), and the product of the class of `χ` with the dual of the
  class of `ψ` is the class of the convolution product of `χ` and `ψ ∘ S`
  (`mk_ofChar_mul_dual`); in particular the dual is an inverse (`mk_ofChar_mul_dual_self`).
* Values: the semiring of the ground field is `ℕ`, with the identity as duality (`dimEquiv`,
  `dimEquiv_dual`); the sign representation of the group of order two, a ribbon Hopf algebra, is
  its own dual and its own inverse and is not one; a character of a group algebra which is not
  its own dual (`dual_mk_ofChar_unitsCoe_ne`); and the algebra of functions on the symmetric
  group on three letters, where the classes of the evaluations multiply and dualise as the
  points do (`mk_ofChar_eval_mul_dual`) and the duality does not preserve products
  (`exists_dual_mul_ne`).
* The classes are isomorphism classes and not classes in a Grothendieck group: the class of a
  non-split extension `jordan` of the trivial representation of `ℚ[ℤ]` by itself is not `1 + 1`,
  and neither is its dual (`mk_jordan_ne`, `dual_mk_jordan_ne`).
-/

namespace Hopf.RepSemiring

universe u v

open CategoryTheory MonoidalCategory TensorProduct

section Bialgebra

variable {k : Type u} {A : Type v} [Field k] [Ring A] [Bialgebra k A]

/-- Every element is the class of a representation. -/
theorem mk_surjective : Function.Surjective (mk : FDRep k A → Carrier k A) := fun x =>
  induction_on (p := fun x => ∃ M, mk M = x) x fun M => ⟨M, rfl⟩

/-- The sum of two classes is the class of the direct sum. -/
theorem mk_add_mk (M N : FDRep k A) : mk M + mk N = mk (FDRep.prod M N) :=
  rfl

/-- The product of two classes is the class of the tensor product. -/
theorem mk_mul_mk (M N : FDRep k A) : mk M * mk N = mk (M ⊗ N) :=
  rfl

/-- The zero is the class of the zero representation. -/
theorem zero_eq : (0 : Carrier k A) = mk (FDRep.zeroRep k A) :=
  rfl

/-- The one is the class of the trivial representation. -/
theorem one_eq : (1 : Carrier k A) = mk (FDRep.trivial k A) :=
  rfl

/-- The dimension of a class of representations, as a homomorphism of semirings to the natural
numbers. -/
noncomputable def dim : Carrier k A →+* ℕ where
  toFun := Quotient.lift (fun M : FDRep k A => Module.finrank k M.V) fun _ _ ⟨e⟩ =>
    FDRep.finrank_eq_of_iso e
  map_one' := Module.finrank_self k
  map_mul' x y := by
    induction x using induction_on with | h M => ?_
    induction y using induction_on with | h N => ?_
    exact Module.finrank_tensorProduct
  map_zero' := Module.finrank_zero_of_subsingleton (R := k) (M := PUnit)
  map_add' x y := by
    induction x using induction_on with | h M => ?_
    induction y using induction_on with | h N => ?_
    exact Module.finrank_prod

/-- The dimension of the class of a representation is the dimension of its space. -/
theorem dim_mk (M : FDRep k A) : dim (mk M) = Module.finrank k M.V :=
  rfl

/-- Only the zero class has dimension zero. -/
theorem dim_eq_zero_iff (x : Carrier k A) : dim x = 0 ↔ x = 0 := by
  refine ⟨fun h => ?_, fun h => h ▸ map_zero dim⟩
  induction x using induction_on with | h M => ?_
  have : Subsingleton M.V := Module.finrank_zero_iff.1 h
  exact mk_eq_mk_iff.2 ⟨(FDRep.isZero_of_subsingleton M).iso FDRep.isZero_zeroRep⟩

/-- A sum of two classes is zero only when both are zero: the semiring of representations has no
negatives. -/
theorem add_eq_zero_iff (x y : Carrier k A) : x + y = 0 ↔ x = 0 ∧ y = 0 := by
  rw [← dim_eq_zero_iff, map_add, Nat.add_eq_zero_iff, dim_eq_zero_iff, dim_eq_zero_iff]

/-- No non-zero class is equal to its double: the class of `M ⊕ M` is not the class of `M` unless
`M` is zero. -/
theorem add_self_ne {x : Carrier k A} (hx : x ≠ 0) : x + x ≠ x := fun h =>
  hx ((dim_eq_zero_iff x).1 (by have := congrArg dim h; rw [map_add] at this; omega))

/-- The natural numbers embed in the semiring of representations: the class of the sum of `m`
copies of the trivial representation determines `m`. -/
theorem natCast_injective : Function.Injective (Nat.cast : ℕ → Carrier k A) := fun m n h => by
  simpa using congrArg dim h

/-- Different characters have different classes of one-dimensional representations. -/
theorem mk_ofChar_injective :
    Function.Injective fun χ : A →ₐ[k] k => mk (FDRep.ofChar χ) := fun _ _ h =>
  FDRep.nonempty_iso_ofChar_iff.1 (mk_eq_mk_iff.1 h)

/-- The product of the classes of the one-dimensional representations of two characters is the
class of the representation of their convolution product. -/
theorem mk_ofChar_mul (χ ψ : WithConv (A →ₐ[k] k)) :
    mk (FDRep.ofChar χ.ofConv) * mk (FDRep.ofChar ψ.ofConv) = mk (FDRep.ofChar (χ * ψ).ofConv) :=
  mk_eq_mk_iff.2 ⟨FDRep.ofCharTensorIso χ ψ⟩

/-- The class of the representation of the counit is the one. -/
theorem mk_ofChar_one : mk (FDRep.ofChar (1 : WithConv (A →ₐ[k] k)).ofConv) = 1 :=
  rfl

end Bialgebra

section Hopf

variable {k : Type u} {A : Type v} [Field k] [Ring A] [HopfAlgebra k A]

/-- The elements of `R(A)` are the isomorphism classes: every element is the class of a
representation, and two representations have the same class exactly when they are isomorphic. -/
theorem mk_surjective_and_eq_iff :
    Function.Surjective (mk : FDRep k A → (RepSemiring k A).1) ∧
      ∀ M N : FDRep k A, (mk M : (RepSemiring k A).1) = mk N ↔ Nonempty (M ≅ N) :=
  ⟨mk_surjective, fun _ _ => mk_eq_mk_iff⟩

/-- The operations of the semiring `R(A)` on classes: the sum is the class of the direct sum,
the product is the class of the tensor product, the zero is the class of the zero representation
and the one is the class of the trivial representation. -/
theorem operations_mk (M N : FDRep k A) :
    (mk M + mk N : (RepSemiring k A).1) = mk (FDRep.prod M N) ∧
      (mk M * mk N : (RepSemiring k A).1) = mk (M ⊗ N) ∧
      (0 : (RepSemiring k A).1) = mk (FDRep.zeroRep k A) ∧
      (1 : (RepSemiring k A).1) = mk (FDRep.trivial k A) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The dual of the class of a representation is the class of the dual representation. -/
theorem dual_mk (M : FDRep k A) :
    (RepSemiring k A).2 (mk M) = MulOpposite.op (mk (FDRep.dual M)) :=
  rfl

/-- The dual of the class of the trivial representation is the one, and the dual of the class of
the zero representation is the zero. -/
theorem dual_mk_trivial_and_zeroRep :
    (RepSemiring k A).2 (mk (FDRep.trivial k A)) = 1 ∧
      (RepSemiring k A).2 (mk (FDRep.zeroRep k A)) = 0 :=
  ⟨map_one _, map_zero _⟩

/-- The duality preserves the dimension. -/
theorem dim_dual (x : (RepSemiring k A).1) : dim ((RepSemiring k A).2 x).unop = dim x := by
  induction x using induction_on with | h M => ?_
  exact Subspace.dual_finrank_eq

/-- In the source's setting the multiplication is commutative: with a universal R-matrix, the
tensor products of two representations in the two orders are isomorphic. -/
theorem mul_comm_of_isUniversalRMatrix {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R)
    (x y : (RepSemiring k A).1) : x * y = y * x := by
  induction x using induction_on with | h M => ?_
  induction y using induction_on with | h N => ?_
  exact mk_eq_mk_iff.2 ⟨FDRep.braiding hR M N⟩

/-- With a pivotal element the duality is an involution: every representation is isomorphic to
its double dual. -/
theorem dual_dual_of_isPivotalElem {g : A} (hg : IsPivotalElem k g) (x : (RepSemiring k A).1) :
    ((RepSemiring k A).2 ((RepSemiring k A).2 x).unop).unop = x := by
  induction x using induction_on with | h M => ?_
  exact mk_eq_mk_iff.2 ⟨(FDRep.pivotalIso hg M).symm⟩

/-- In the source's setting the duality is an involution: for a ribbon Hopf algebra with
universal R-matrix `R` and ribbon element `v`, the dual of the dual of a class is that class. -/
theorem dual_dual_of_isRibbonElement {R : A ⊗[k] A} {v : A} (hv : IsRibbonElement k R v)
    (x : (RepSemiring k A).1) : ((RepSemiring k A).2 ((RepSemiring k A).2 x).unop).unop = x :=
  dual_dual_of_isPivotalElem hv.isPivotalElem_balancingElement x

/-- The dual of the class of the one-dimensional representation of a character `χ` is the class
of the representation of `χ ∘ S`. -/
theorem dual_mk_ofChar (χ : A →ₐ[k] k) :
    (RepSemiring k A).2 (mk (FDRep.ofChar χ)) =
      MulOpposite.op (mk (FDRep.ofChar (FDRep.charAntipode χ))) :=
  congrArg MulOpposite.op (mk_eq_mk_iff.2 ⟨FDRep.ofCharDualIso χ⟩)

/-- The product of the class of the representation of a character `χ` with the dual of the class
of the representation of a character `ψ` is the class of the representation of the convolution
product of `χ` and `ψ ∘ S`. -/
theorem mk_ofChar_mul_dual (χ ψ : A →ₐ[k] k) :
    mk (FDRep.ofChar χ) * ((RepSemiring k A).2 (mk (FDRep.ofChar ψ))).unop =
      mk (FDRep.ofChar
        (WithConv.toConv χ * WithConv.toConv (FDRep.charAntipode ψ)).ofConv) := by
  rw [dual_mk_ofChar]
  exact mk_ofChar_mul (WithConv.toConv χ) (WithConv.toConv (FDRep.charAntipode ψ))

/-- The dual of the class of a one-dimensional representation given by a character is its
inverse. -/
theorem mk_ofChar_mul_dual_self (χ : A →ₐ[k] k) :
    mk (FDRep.ofChar χ) * ((RepSemiring k A).2 (mk (FDRep.ofChar χ))).unop = 1 := by
  rw [mk_ofChar_mul_dual, FDRep.convMul_charAntipode]
  rfl

/-- In the source's setting the duality is an involutive automorphism of the semiring of
representations: for a ribbon Hopf algebra the multiplication is commutative, so that the
duality preserves products, and the dual of the dual of a class is that class. -/
noncomputable def dualEquiv {R : A ⊗[k] A} {v : A} (hv : IsRibbonElement k R v) :
    (RepSemiring k A).1 ≃+* (RepSemiring k A).1 where
  toFun x := ((RepSemiring k A).2 x).unop
  invFun x := ((RepSemiring k A).2 x).unop
  left_inv := dual_dual_of_isRibbonElement hv
  right_inv := dual_dual_of_isRibbonElement hv
  map_mul' x y := by
    rw [map_mul, MulOpposite.unop_mul, mul_comm_of_isUniversalRMatrix hv.toIsUniversalRMatrix]
  map_add' x y := by rw [map_add, MulOpposite.unop_add]

/-- The duality automorphism of a ribbon Hopf algebra sends the class of a representation to
the class of the dual representation, and it is its own inverse. -/
theorem dualEquiv_mk {R : A ⊗[k] A} {v : A} (hv : IsRibbonElement k R v) (M : FDRep k A) :
    dualEquiv hv (mk M) = mk (FDRep.dual M) ∧ (dualEquiv hv).symm = dualEquiv hv :=
  ⟨rfl, rfl⟩

end Hopf

section GroundField

variable (k : Type u) [Field k]

/-- Two representations of the ground field of the same dimension are isomorphic: a scalar acts
on each as itself. -/
theorem dim_injective_self : Function.Injective (dim : (RepSemiring k k).1 → ℕ) := fun x y h => by
  induction x using induction_on with | h M => ?_
  induction y using induction_on with | h N => ?_
  obtain ⟨e⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (R := k) (M := M.V)
    (M' := N.V) h
  refine mk_eq_mk_iff.2 ⟨FDRep.isoOfLinearEquiv e fun a => LinearMap.ext fun x => ?_⟩
  have hM : M.ρ a = a • (1 : Module.End k M.V) := M.ρ.commutes a
  have hN : N.ρ a = a • (1 : Module.End k N.V) := N.ρ.commutes a
  simp [hM, hN]

/-- The semiring of representations of the ground field is the semiring of natural numbers, by
the dimension. -/
noncomputable def dimEquiv : (RepSemiring k k).1 ≃+* ℕ :=
  RingEquiv.ofBijective dim ⟨dim_injective_self k, fun n => ⟨n, map_natCast dim n⟩⟩

/-- On the semiring of representations of the ground field, which is `ℕ`, the duality is the
identity. -/
theorem dimEquiv_dual (x : (RepSemiring k k).1) :
    dimEquiv k ((RepSemiring k k).2 x).unop = dimEquiv k x :=
  dim_dual x

end GroundField

section GroupOfOrderTwo

open WithConv

/-- The class of the sign representation of the group algebra over `ℚ` of the group `{1, -1}` of
units of the integers: the one-dimensional representation on which `-1` acts as `-1`. -/
noncomputable def sign : (RepSemiring ℚ (MonoidAlgebra ℚ ℤˣ)).1 :=
  mk (FDRep.ofChar
    (MonoidAlgebra.lift ℚ ℚ ℤˣ ((Int.castRingHom ℚ).toMonoidHom.comp (Units.coeHom ℤ))))

/-- The group algebra of the group of order two is a ribbon Hopf algebra, with the universal
R-matrix `1 ⊗ 1` and the ribbon element `1`. -/
theorem isRibbonElement_one_groupOfOrderTwo :
    IsRibbonElement ℚ (1 : MonoidAlgebra ℚ ℤˣ ⊗[ℚ] MonoidAlgebra ℚ ℤˣ) 1 :=
  isRibbonElement_one_iff.2
    ⟨isUniversalRMatrix_one_iff.2 fun x => Coalgebra.comm_comul ℚ x, by simp [comm_one]⟩

/-- The square of the sign representation is the trivial representation. -/
theorem sign_mul_sign : sign * sign = 1 := by
  refine (mk_ofChar_mul (toConv _) (toConv _)).trans ?_
  rw [FDRep.monoidAlgebraLift_convMul]
  have h : ((Int.castRingHom ℚ).toMonoidHom.comp (Units.coeHom ℤ)) *
      ((Int.castRingHom ℚ).toMonoidHom.comp (Units.coeHom ℤ)) = 1 := by
    refine MonoidHom.ext fun u => ?_
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp
  rw [h, FDRep.monoidAlgebraLift_one]
  rfl

/-- The sign representation is not the trivial representation. -/
theorem sign_ne_one : sign ≠ 1 := fun h => by
  have h1 := congrArg (fun χ : MonoidAlgebra ℚ ℤˣ →ₐ[ℚ] ℚ => χ (MonoidAlgebra.single (-1) 1))
    (mk_ofChar_injective h)
  simp at h1
  norm_num at h1

/-- The sign representation is its own dual. -/
theorem dual_sign : (RepSemiring _ _).2 sign = MulOpposite.op sign := by
  refine (dual_mk_ofChar _).trans (congrArg (fun χ => MulOpposite.op (mk (FDRep.ofChar χ))) ?_)
  apply (MonoidAlgebra.lift ℚ ℚ ℤˣ).symm.injective
  refine MonoidHom.ext fun u => ?_
  rw [MonoidAlgebra.lift_symm_apply, FDRep.charAntipode_monoidAlgebraLift_single,
    Int.units_inv_eq_self]
  simp

/-- The dual of the sign representation is not the trivial representation. -/
theorem dual_sign_ne_one : (RepSemiring _ _).2 sign ≠ 1 := fun h =>
  sign_ne_one (MulOpposite.op_injective (dual_sign.symm.trans h))

/-- The sign representation times its dual is the trivial representation. -/
theorem sign_mul_dual_sign : sign * ((RepSemiring _ _).2 sign).unop = 1 :=
  mk_ofChar_mul_dual_self _

/-- The duality automorphism of the ribbon Hopf algebra of the group of order two fixes the
sign representation. -/
theorem dualEquiv_sign : dualEquiv isRibbonElement_one_groupOfOrderTwo sign = sign :=
  congrArg MulOpposite.unop dual_sign

end GroupOfOrderTwo

section NotSelfDual

/-- The duality is not the identity: over the group algebra of the group of units of `ℚ`, the
dual of the one-dimensional representation on which a unit acts as itself is the representation
on which it acts as its inverse, and the two are not isomorphic. -/
theorem dual_mk_ofChar_unitsCoe_ne :
    (RepSemiring _ _).2 (mk (FDRep.ofChar (MonoidAlgebra.lift ℚ ℚ ℚˣ (Units.coeHom ℚ)))) ≠
      MulOpposite.op (mk (FDRep.ofChar (MonoidAlgebra.lift ℚ ℚ ℚˣ (Units.coeHom ℚ)))) :=
  fun h => by
  rw [dual_mk_ofChar] at h
  have h1 := congrArg
    (fun χ : MonoidAlgebra ℚ ℚˣ →ₐ[ℚ] ℚ => χ (MonoidAlgebra.single (Units.mk0 2 two_ne_zero) 1))
    (mk_ofChar_injective (MulOpposite.op_injective h))
  simp only [FDRep.charAntipode_monoidAlgebraLift_single] at h1
  norm_num at h1

end NotSelfDual

section NonSplitExtension

/-- The nilpotent endomorphism `(x, y) ↦ (y, 0)` of `ℚ × ℚ`. -/
def shear : Module.End ℚ (ℚ × ℚ) :=
  (LinearMap.inl ℚ ℚ ℚ).comp (LinearMap.snd ℚ ℚ ℚ)

theorem shear_apply (v : ℚ × ℚ) : shear v = (v.2, 0) :=
  rfl

/-- The representation of the infinite cyclic group on `ℚ × ℚ` in which `n` acts as
`(x, y) ↦ (x + n y, y)`. -/
def jordanRep : Representation ℚ (Multiplicative ℤ) (ℚ × ℚ) where
  toFun n := LinearMap.id + (Multiplicative.toAdd n : ℤ) • shear
  map_one' := by
    rw [toAdd_one, zero_smul, add_zero]
    rfl
  map_mul' m n := by
    refine LinearMap.ext fun v => Prod.ext ?_ ?_
    · simp [shear_apply, add_smul]
      ring
    · simp [shear_apply]

/-- The two-dimensional representation of the group algebra `ℚ[ℤ]` in which the generator acts
as `(x, y) ↦ (x + y, y)`: an extension of the trivial representation by itself. -/
noncomputable abbrev jordan : FDRep ℚ (MonoidAlgebra ℚ (Multiplicative ℤ)) where
  V := ℚ × ℚ
  ρ := jordanRep.asAlgebraHom

/-- The dimension of `jordan` is two. -/
theorem dim_mk_jordan : dim (mk jordan) = 2 :=
  (Module.finrank_prod (R := ℚ) (M := ℚ) (M' := ℚ)).trans (by rw [Module.finrank_self])

/-- The representation `jordan` is an extension of the trivial representation by the trivial
representation: `x ↦ (x, 0)` and `(x, y) ↦ y` are homomorphisms of representations, the first
injective, the second surjective, and the image of the first is the kernel of the second. -/
theorem exists_extension_jordan :
    ∃ (i : FDRep.trivial ℚ (MonoidAlgebra ℚ (Multiplicative ℤ)) ⟶ jordan)
      (p : jordan ⟶ FDRep.trivial ℚ (MonoidAlgebra ℚ (Multiplicative ℤ))),
      Function.Injective i ∧ Function.Surjective p ∧ LinearMap.range i.1 = LinearMap.ker p.1 := by
  refine ⟨⟨LinearMap.inl ℚ ℚ ℚ, FDRep.mem_intertwiners ?_⟩,
    ⟨LinearMap.snd ℚ ℚ ℚ, FDRep.mem_intertwiners ?_⟩, LinearMap.inl_injective,
    LinearMap.snd_surjective, LinearMap.range_inl ℚ ℚ ℚ⟩
  · change IsRepHom (trivialRep ℚ _) jordanRep.asAlgebraHom _
    rw [trivialRep_monoidAlgebra]
    refine (isRepHom_asAlgebraHom_iff _ _ _).2 fun g => LinearMap.ext fun x => ?_
    simp [jordanRep, shear_apply]
  · change IsRepHom jordanRep.asAlgebraHom (trivialRep ℚ _) _
    rw [trivialRep_monoidAlgebra]
    refine (isRepHom_asAlgebraHom_iff _ _ _).2 fun g => LinearMap.ext fun x => ?_
    simp [jordanRep, shear_apply]

/-- The class of an extension is not the sum of the classes of the sub- and the quotient
representation: the class of `jordan` is not `1 + 1`, because the generator of the group acts on
`jordan` by a map other than the identity. The classes are isomorphism classes, not classes in
a Grothendieck group. -/
theorem mk_jordan_ne : mk jordan ≠ 1 + 1 := fun h => by
  obtain ⟨e⟩ := mk_eq_mk_iff.1
    (show mk jordan = mk (FDRep.prod (FDRep.trivial ℚ _) (FDRep.trivial ℚ _)) from h)
  have h1 := (FDRep.isRepHom_linearEquivOfIso e).apply
    (MonoidAlgebra.of ℚ _ (Multiplicative.ofAdd (1 : ℤ))) ((0, 1) : ℚ × ℚ)
  have h2 : prodRep (trivialRep ℚ (MonoidAlgebra ℚ (Multiplicative ℤ))) (trivialRep ℚ _)
      (MonoidAlgebra.of ℚ _ (Multiplicative.ofAdd (1 : ℤ))) = 1 := by
    rw [prodRep_apply]
    refine LinearMap.ext fun w => Prod.ext ?_ ?_ <;> simp
  have h3 : jordan.ρ (MonoidAlgebra.of ℚ _ (Multiplicative.ofAdd (1 : ℤ))) ((0, 1) : ℚ × ℚ) =
      ((1, 1) : ℚ × ℚ) := by
    change jordanRep.asAlgebraHom _ _ = _
    rw [Representation.asAlgebraHom_of]
    simp [jordanRep, shear_apply]
  have h4 : FDRep.linearEquivOfIso e ((1, 1) : ℚ × ℚ) =
      FDRep.linearEquivOfIso e ((0, 1) : ℚ × ℚ) := by
    rw [← h3]
    exact h1.trans (LinearMap.congr_fun h2 _)
  have h5 := congrArg Prod.fst ((FDRep.linearEquivOfIso e).injective h4)
  norm_num at h5

/-- Nor is the dual of the class of `jordan` the sum `1 + 1`: on the dual of `jordan` the
generator acts by `φ ↦ φ ∘ (x, y) ↦ (x - y, y)`, which is not the identity. -/
theorem dual_mk_jordan_ne : (RepSemiring _ _).2 (mk jordan) ≠ 1 + 1 := fun h => by
  obtain ⟨e⟩ := mk_eq_mk_iff.1 (MulOpposite.op_injective
    (show MulOpposite.op (mk (FDRep.dual jordan)) =
      MulOpposite.op (mk (FDRep.prod (FDRep.trivial ℚ _) (FDRep.trivial ℚ _))) from h))
  have h1 := (FDRep.isRepHom_linearEquivOfIso e).apply
    (MonoidAlgebra.of ℚ _ (Multiplicative.ofAdd (1 : ℤ))) (LinearMap.fst ℚ ℚ ℚ)
  have h2 : prodRep (trivialRep ℚ (MonoidAlgebra ℚ (Multiplicative ℤ))) (trivialRep ℚ _)
      (MonoidAlgebra.of ℚ _ (Multiplicative.ofAdd (1 : ℤ))) = 1 := by
    rw [prodRep_apply]
    refine LinearMap.ext fun w => Prod.ext ?_ ?_ <;> simp
  have h3 : dualRep jordanRep.asAlgebraHom (MonoidAlgebra.of ℚ _ (Multiplicative.ofAdd (1 : ℤ)))
      (LinearMap.fst ℚ ℚ ℚ) = LinearMap.fst ℚ ℚ ℚ - LinearMap.snd ℚ ℚ ℚ := by
    refine LinearMap.ext fun v => ?_
    rw [dualRep_apply_apply, MonoidAlgebra.of_apply, MonoidAlgebra.antipode_single,
      HopfAlgebra.antipode_one, Representation.asAlgebraHom_single, one_smul]
    simp [jordanRep, shear_apply]
    ring
  have h4 : FDRep.linearEquivOfIso e (LinearMap.fst ℚ ℚ ℚ - LinearMap.snd ℚ ℚ ℚ) =
      FDRep.linearEquivOfIso e (LinearMap.fst ℚ ℚ ℚ) := by
    rw [← h3]
    exact h1.trans (LinearMap.congr_fun h2 _)
  have h5 := LinearMap.congr_fun ((FDRep.linearEquivOfIso e).injective h4) ((0, 1) : ℚ × ℚ)
  simp at h5

end NonSplitExtension

section FunctionAlgebra

attribute [local instance] Hadic.FunctionMonoid.hopfAlgebra

/-- In the semiring of representations of the Hopf algebra of functions on a finite group, the
classes of the evaluations at the points of the group multiply as the points do. -/
theorem mk_ofChar_eval_mul (k : Type u) [Field k] (G : Type v) [Group G] [Fintype G]
    [DecidableEq G] (g h : G) :
    mk (FDRep.ofChar (Pi.evalAlgHom k (fun _ : G => k) g)) *
        mk (FDRep.ofChar (Pi.evalAlgHom k (fun _ : G => k) h)) =
      mk (FDRep.ofChar (Pi.evalAlgHom k (fun _ : G => k) (g * h))) :=
  (mk_ofChar_mul (WithConv.toConv _) (WithConv.toConv _)).trans
    (congrArg (fun χ : WithConv ((G → k) →ₐ[k] k) => mk (FDRep.ofChar χ.ofConv))
      (FDRep.evalAlgHom_convMul k G g h))

/-- Outside the source's setting the multiplication need not be commutative: it is not for the
Hopf algebra of functions on the symmetric group on three letters. -/
theorem exists_mul_ne_mul : ∃ x y : (RepSemiring ℚ (Equiv.Perm (Fin 3) → ℚ)).1, x * y ≠ y * x := by
  refine ⟨mk (FDRep.ofChar (Pi.evalAlgHom ℚ _ (Equiv.swap 0 1))),
    mk (FDRep.ofChar (Pi.evalAlgHom ℚ _ (Equiv.swap 1 2))), fun h => ?_⟩
  rw [mk_ofChar_eval_mul, mk_ofChar_eval_mul] at h
  exact absurd (FDRep.evalAlgHom_injective ℚ _ (mk_ofChar_injective h)) (by decide)

/-- In the semiring of representations of the Hopf algebra of functions on a finite group, the
product of the class of the evaluation at `g` with the dual of the class of the evaluation at `h`
is the class of the evaluation at `g * h⁻¹`. -/
theorem mk_ofChar_eval_mul_dual (k : Type u) [Field k] (G : Type v) [Group G] [Fintype G]
    [DecidableEq G] (g h : G) :
    mk (FDRep.ofChar (Pi.evalAlgHom k (fun _ : G => k) g)) *
        ((RepSemiring _ _).2 (mk (FDRep.ofChar (Pi.evalAlgHom k (fun _ : G => k) h)))).unop =
      mk (FDRep.ofChar (Pi.evalAlgHom k (fun _ : G => k) (g * h⁻¹))) := by
  rw [dual_mk_ofChar, FDRep.charAntipode_evalAlgHom]
  exact mk_ofChar_eval_mul k G g h⁻¹

/-- The duality reverses products and does not preserve them in general: for the Hopf algebra of
functions on the symmetric group on three letters there are classes `x` and `y` for which the
dual of `x * y` is not the product of the duals of `x` and of `y` in this order. -/
theorem exists_dual_mul_ne :
    ∃ x y : (RepSemiring ℚ (Equiv.Perm (Fin 3) → ℚ)).1,
      ((RepSemiring _ _).2 (x * y)).unop ≠
        ((RepSemiring _ _).2 x).unop * ((RepSemiring _ _).2 y).unop := by
  refine ⟨mk (FDRep.ofChar (Pi.evalAlgHom ℚ _ (Equiv.swap 0 1))),
    mk (FDRep.ofChar (Pi.evalAlgHom ℚ _ (Equiv.swap 1 2))), fun h => ?_⟩
  rw [mk_ofChar_eval_mul, dual_mk_ofChar, dual_mk_ofChar, dual_mk_ofChar,
    FDRep.charAntipode_evalAlgHom, FDRep.charAntipode_evalAlgHom, FDRep.charAntipode_evalAlgHom,
    MulOpposite.unop_op, MulOpposite.unop_op, MulOpposite.unop_op, mk_ofChar_eval_mul] at h
  exact absurd (FDRep.evalAlgHom_injective ℚ _ (mk_ofChar_injective h)) (by decide)

/-- Hence the Hopf algebra of functions on the symmetric group on three letters has no universal
R-matrix: it is not a ribbon Hopf algebra. -/
theorem not_exists_isUniversalRMatrix :
    ¬ ∃ R : (Equiv.Perm (Fin 3) → ℚ) ⊗[ℚ] (Equiv.Perm (Fin 3) → ℚ), IsUniversalRMatrix ℚ R :=
  fun ⟨_, hR⟩ =>
    let ⟨x, y, h⟩ := exists_mul_ne_mul
    h (mul_comm_of_isUniversalRMatrix hR x y)

end FunctionAlgebra

end Hopf.RepSemiring
