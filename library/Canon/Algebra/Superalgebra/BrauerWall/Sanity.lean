/-
Tests for the Brauer–Wall group.
-/
import Canon.Algebra.Superalgebra.BrauerWall
import Canon.Lemmas.Superalgebra.CliffordOne
import Canon.Lemmas.Superalgebra.CliffordTwo
import Canon.Lemmas.Superalgebra.CliffordTwoMatrix
import Canon.Lemmas.Superalgebra.EquivalentTrans
import Canon.Lemmas.Superalgebra.GradedEnd
import Canon.Lemmas.Superalgebra.GradedSimpleDichotomy
import Canon.Lemmas.Superalgebra.MatrixEquivalent
import Canon.Lemmas.Superalgebra.OddCentral
import Canon.Lemmas.Superalgebra.SimpleEnd
import Mathlib.Algebra.Field.ULift
import Mathlib.Analysis.Complex.Polynomial.Basic
import Canon.LinearAlgebra.SuperVectorSpace.Decomposition
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Tests for the Brauer–Wall group

* The helpers: the grading of `End V` on a superalgebra is the parity grading of the older files,
  the super vector spaces of the equivalence are those of `SuperVectorSpace`, the graded tensor
  product multiplies by the sign rule and the super-opposite by
  `a * b = (-1) ^ (|a| |b|) • (b * a)`.
* Super vector spaces: `k^{p|q}`, with the exchange of the two entries of `k^{1|1}` an odd
  endomorphism, and the odd line, all of whose endomorphisms are even; `End V` is central simple.
* The choices: the decompositions chosen for `End V` and for the super-opposite give the
  expected homogeneous components.
* The group: two algebras have the same class exactly when they are equivalent, the class of
  `End V` is the identity, the super-opposite gives the inverse, the inverse of the class of
  `k[e] / (e ^ 2 - a)` is the class of `k[e] / (e ^ 2 + a)`, and the parity of the exponent of
  `2` in the dimension is a homomorphism onto the group with two elements that separates
  `Cliff(1)` from the field.
* Values: the square of the class of `Cliff(1)` is the identity exactly when `-1` is a square,
  so not over the rational numbers. Over an algebraically closed field in which `2 ≠ 0`, such
  as the complex numbers, every central simple superalgebra is isomorphic to the endomorphisms
  of some `k^{p|q}` or to the matrices of some size over `Cliff(1)`, and the Brauer–Wall group
  is the group with two elements.
* Matrices: two central simple superalgebras are equivalent exactly when two of their matrix
  superalgebras `Mat_ε(A)` and `Mat_δ(B)` are isomorphic as graded algebras; `Mat_ε(A)` has
  the class of `A`, so that every `Mat_{p|q}(k)` lies in the identity class and every
  `Mat_n(Cliff(1)) = Mat_n(k) ⊗ Cliff(1)` in the class of `Cliff(1)`, which is not the
  identity.
* Fermionic topological orders: the matrix form of the equivalence is the relation
  `IsSuperBrauerEquivalent`, on the orders that are central simple; the unit order and
  `Cliff(1)` of those files are central simple and have the classes of `k` and of `Cliff(1)`.

The tests of central simple superalgebras themselves are in
`Canon/Algebra/Superalgebra/CentralSimple/Sanity.lean`.
-/

namespace BrauerWall

universe u

open scoped TensorProduct

variable {k : Type u} [Field k]

/-! ### The helpers -/

section Helpers

/-- On the vector space under a superalgebra, the grading of the endomorphisms is the parity
grading `Module.End.parityGrading` of the older files. -/
theorem endGrading_eq_parityGrading (A : CentralSimpleSuperalgebra k) :
    endGrading A.grading = Module.End.parityGrading A.grading :=
  rfl

section SuperVectorSpace

variable {V : Type u} [AddCommGroup V] [Module k V] (𝒱 : ZMod 2 → Submodule k V)

/-- A decomposition of a vector space into an even and an odd part, as the equivalence of
central simple superalgebras uses it, is a super vector space structure in the sense of
`SuperVectorSpace`, with the same parts. -/
theorem exists_superVectorSpace [DirectSum.Decomposition 𝒱] :
    ∃ S : SuperVectorSpace k V, S.part = 𝒱 :=
  ⟨⟨𝒱, (DirectSum.isInternal_submodule_iff_isCompl 𝒱 (by decide) univ_zmod_two).1
    (DirectSum.Decomposition.isInternal 𝒱)⟩, rfl⟩

/-- Every super vector space structure in the sense of `SuperVectorSpace` comes with a
decomposition into its even and its odd part. -/
theorem nonempty_decomposition_part (S : SuperVectorSpace k V) :
    Nonempty (DirectSum.Decomposition S.part) :=
  ⟨((DirectSum.isInternal_submodule_iff_isCompl S.part (by decide) univ_zmod_two).2
    S.isCompl).chooseDecomposition⟩

/-- The identity of a graded vector space has degree `0`. -/
theorem one_mem_endGrading : (1 : Module.End k V) ∈ endGrading 𝒱 0 :=
  SetLike.GradedOne.one_mem

/-- An endomorphism of degree `1` exchanges the even and the odd part. -/
theorem apply_mem_of_mem_endGrading_one {f : Module.End k V} (hf : f ∈ endGrading 𝒱 1) {v : V}
    (hv : v ∈ 𝒱 0) : f v ∈ 𝒱 1 :=
  hf 0 v hv

end SuperVectorSpace

/-- The pure tensor `a ⊗ b` in the graded tensor product of two central simple superalgebras. -/
noncomputable def tmul (A B : CentralSimpleSuperalgebra k) (a : A.carrier) (b : B.carrier) :
    (A.tensor B).carrier :=
  (a ᵍ⊗ₜ[k] b : A.grading ᵍ⊗[k] B.grading)

/-- The sign rule of the graded tensor product: for `b` of degree `i` and `a'` of degree `j`,
`(a ⊗ b) (a' ⊗ b') = (-1) ^ (i j) (a a') ⊗ (b b')`. -/
theorem tmul_mul_tmul (A B : CentralSimpleSuperalgebra k) {i j : ZMod 2}
    (a a' : A.carrier) (b b' : B.carrier) (hb : b ∈ B.grading i) (ha' : a' ∈ A.grading j) :
    tmul A B a b * tmul A B a' b' = (-1 : k) ^ (i.val * j.val) • tmul A B (a * a') (b * b') := by
  have h := GradedTensorProduct.tmul_coe_mul_coe_tmul (R := k) (𝒜 := A.grading)
    (ℬ := B.grading) a ⟨b, hb⟩ ⟨a', ha'⟩ b'
  refine h.trans ?_
  obtain rfl | rfl := (show ∀ l : ZMod 2, l = 0 ∨ l = 1 by decide) i <;>
    obtain rfl | rfl := (show ∀ l : ZMod 2, l = 0 ∨ l = 1 by decide) j <;>
    simp only [tmul, mul_zero, mul_one, uzpow_zero, uzpow_one, one_smul, Units.neg_smul,
      ZMod.val_zero, show (1 : ZMod 2).val = 1 from rfl, pow_zero, pow_one] <;>
    first | exact (one_smul k _).symm | exact (neg_one_smul k _).symm

/-- The degrees of the graded tensor product: `a ⊗ b` has the sum of the degrees. -/
theorem tmul_mem_grading (A B : CentralSimpleSuperalgebra k) {i j : ZMod 2}
    {a : A.carrier} {b : B.carrier} (ha : a ∈ A.grading i) (hb : b ∈ B.grading j) :
    tmul A B a b ∈ (A.tensor B).grading (i + j) :=
  GradedTensorProduct.tmul_mem_tensorGrading A.grading B.grading ha hb

/-- The product of the super-opposite: for `a` of degree `i` and `b` of degree `j` it is
`(-1) ^ (i j) • (b * a)`. -/
theorem superOpposite_mul (A : CentralSimpleSuperalgebra k) {i j : ZMod 2} {a b : A.carrier}
    (ha : a ∈ A.grading i) (hb : b ∈ A.grading j) :
    (Algebra.SuperOpposite.toSuperOpposite A.grading a *
        Algebra.SuperOpposite.toSuperOpposite A.grading b : A.superOpposite.carrier) =
      Algebra.SuperOpposite.toSuperOpposite A.grading ((-1 : k) ^ (i.val * j.val) • (b * a)) := by
  rw [Algebra.SuperOpposite.toSuperOpposite_mul, Algebra.SuperOpposite.superMul_of_mem _ ha hb]

/-- The super-opposite has the same even and odd part. -/
theorem mem_superOpposite_grading (A : CentralSimpleSuperalgebra k) (i : ZMod 2) (a : A.carrier) :
    Algebra.SuperOpposite.toSuperOpposite A.grading a ∈ A.superOpposite.grading i ↔
      a ∈ A.grading i :=
  Iff.rfl

end Helpers

/-! ### The endomorphisms of a super vector space -/

section EndAlgebra

variable {V : Type u} [AddCommGroup V] [Module k V] (𝒱 : ZMod 2 → Submodule k V)
  [DirectSum.Decomposition 𝒱]

/-- The endomorphism algebra of a super vector space that is finite-dimensional and not zero is
equivalent to the field. -/
theorem isEquivalent_endAlgebra [Module.Finite k V] [Nontrivial V] :
    IsEquivalent (endAlgebra 𝒱) (CentralSimpleSuperalgebra.unit k) :=
  .intro (TenfoldWay.pureEvenGrading k k) 𝒱
    (((GradedAlgebra.Isomorphic.refl (endGrading 𝒱)).tensor
      isomorphic_pureEven_endGrading.symm).trans
      ((GradedAlgebra.isomorphic_tensor_pureEven (endGrading 𝒱)).trans
        (GradedAlgebra.isomorphic_pureEven_tensor (endGrading 𝒱)).symm))

/-- The class of the endomorphism algebra of a super vector space is the identity of the
Brauer–Wall group. -/
theorem mk_endAlgebra [Module.Finite k V] [Nontrivial V] :
    BrauerWallGroup.mk (endAlgebra 𝒱) = 1 :=
  BrauerWallGroup.mk_eq_mk (isEquivalent_endAlgebra 𝒱)

/-- The algebra whose class `mk_endAlgebra` computes: `endAlgebra 𝒱` is the algebra `End V` of
all `k`-linear endomorphisms of `V`, those of degree `i` carrying each `𝒱 j` into `𝒱 (i + j)`;
its class is the identity. -/
theorem mk_endAlgebra_eq_one_and_grading [Module.Finite k V] [Nontrivial V] :
    (endAlgebra 𝒱).carrier = Module.End k V ∧
      (∀ (i : ZMod 2) (f : Module.End k V),
        f ∈ (endAlgebra 𝒱).grading i ↔ ∀ j, ∀ v ∈ 𝒱 j, f v ∈ 𝒱 (i + j)) ∧
      BrauerWallGroup.mk (endAlgebra 𝒱) = 1 :=
  ⟨rfl, fun _ _ => Iff.rfl, mk_endAlgebra 𝒱⟩

/-- The endomorphisms of a super vector space that is finite-dimensional and not zero are a
central simple superalgebra. -/
theorem isCentralSimple_end [Module.Finite k V] [Nontrivial V] :
    IsCentralSimple (endGrading 𝒱) :=
  isCentralSimple_endGrading 𝒱

/-- The endomorphisms of the zero space are not a central simple superalgebra. -/
theorem not_isCentralSimple_end_of_subsingleton [Subsingleton V] :
    ¬ IsCentralSimple (endGrading 𝒱) := fun h =>
  haveI := h.nontrivial
  zero_ne_one (α := Module.End k V) (LinearMap.ext fun _ => Subsingleton.elim _ _)

end EndAlgebra

section Choices

/-- The decomposition of `End V` into degrees is the expected one: the component of degree `i`
of an endomorphism `f` is its part `endPart i f`. -/
theorem decompose_endGrading {V : Type u} [AddCommGroup V] [Module k V]
    (𝒱 : ZMod 2 → Submodule k V) [DirectSum.Decomposition 𝒱] (f : Module.End k V)
    (i : ZMod 2) :
    (DirectSum.decompose (endGrading 𝒱) f i : Module.End k V) = endPart 𝒱 i f := by
  have h0 := endPart_mem 𝒱 0 f
  have h1 := endPart_mem 𝒱 1 f
  conv_lhs => rw [← endPart_zero_add_one 𝒱 f]
  rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add]
  obtain rfl | rfl := (show ∀ l : ZMod 2, l = 0 ∨ l = 1 by decide) i
  · rw [DirectSum.decompose_of_mem_same _ h0, DirectSum.decompose_of_mem_ne _ h1 (by decide),
      add_zero]
  · rw [DirectSum.decompose_of_mem_ne _ h0 (by decide), DirectSum.decompose_of_mem_same _ h1,
      zero_add]

/-- The homogeneous components of an element of the super-opposite are its components in the
algebra itself. -/
theorem CentralSimpleSuperalgebra.decompose_superOpposite (A : CentralSimpleSuperalgebra k)
    (i : ZMod 2) (a : A.carrier) :
    (DirectSum.decompose A.superOpposite.grading
        (Algebra.SuperOpposite.toSuperOpposite A.grading a) i : A.superOpposite.carrier) =
      Algebra.SuperOpposite.toSuperOpposite A.grading
        (DirectSum.decompose A.grading a i : A.carrier) :=
  Algebra.SuperOpposite.proj_grading A.grading i a

end Choices

section Standard

/-- The grading of the super vector space `k^{p|q}`: the pairs of a column of length `p`, which
is even, and a column of length `q`, which is odd. -/
def standardGrading (k : Type u) [Field k] (p q : ℕ) :
    ZMod 2 → Submodule k ((Fin p → k) × (Fin q → k)) :=
  twoParts (LinearMap.range (LinearMap.inl k (Fin p → k) (Fin q → k)))
    (LinearMap.range (LinearMap.inr k (Fin p → k) (Fin q → k)))

/-- The space `k^{p|q}` is the direct sum of its even and its odd part. -/
noncomputable instance standardGrading.decomposition (p q : ℕ) :
    DirectSum.Decomposition (standardGrading k p q) :=
  (isInternal_twoParts LinearMap.isCompl_range_inl_inr).chooseDecomposition

/-- The space `k^{p|q}` is not zero when `p + q` is not. -/
theorem nontrivial_standard (p q : ℕ) (h : 0 < p + q) :
    Nontrivial ((Fin p → k) × (Fin q → k)) :=
  Module.nontrivial_of_finrank_pos (R := k) (by
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun]
    exact h)

/-- The even vectors of `k^{p|q}` are the pairs `(a, 0)` and the odd ones the pairs `(0, b)`. -/
theorem mem_standardGrading (p q : ℕ) (v : (Fin p → k) × (Fin q → k)) :
    (v ∈ standardGrading k p q 0 ↔ v.2 = 0) ∧ (v ∈ standardGrading k p q 1 ↔ v.1 = 0) := by
  refine ⟨?_, ?_⟩
  · rw [standardGrading, twoParts_zero]
    exact ⟨fun ⟨a, ha⟩ => ha ▸ rfl, fun h => ⟨v.1, Prod.ext rfl h.symm⟩⟩
  · rw [standardGrading, twoParts_one]
    exact ⟨fun ⟨a, ha⟩ => ha ▸ rfl, fun h => ⟨v.2, Prod.ext h.symm rfl⟩⟩

/-- The even part of `k^{p|q}` has dimension `p` and the odd part has dimension `q`. -/
theorem finrank_standardGrading (p q : ℕ) :
    Module.finrank k (standardGrading k p q 0) = p ∧
      Module.finrank k (standardGrading k p q 1) = q :=
  ⟨(LinearMap.finrank_range_of_inj LinearMap.inl_injective).trans (Module.finrank_fin_fun k),
    (LinearMap.finrank_range_of_inj LinearMap.inr_injective).trans (Module.finrank_fin_fun k)⟩

/-- The endomorphisms of a finite-dimensional super vector space `V` are isomorphic, as a graded
algebra, to the endomorphisms of `k^{p|q}`, where `p` and `q` are the dimensions of the even and
of the odd part of `V`, so that `p + q` is the dimension of `V`. -/
theorem exists_isomorphic_endGrading_standardGrading {V : Type u} [AddCommGroup V] [Module k V]
    (𝒱 : ZMod 2 → Submodule k V) [DirectSum.Decomposition 𝒱] [Module.Finite k V] :
    ∃ p q : ℕ, p + q = Module.finrank k V ∧
      GradedAlgebra.Isomorphic (endGrading 𝒱) (endGrading (standardGrading k p q)) := by
  have hc : IsCompl (𝒱 0) (𝒱 1) :=
    (DirectSum.isInternal_submodule_iff_isCompl 𝒱 (i := 0) (j := 1) (by decide)
      (Set.ext fun x => ⟨fun _ => (show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide) x,
        fun _ => trivial⟩)).1 (DirectSum.Decomposition.isInternal 𝒱)
  let e : V ≃ₗ[k] (Fin (Module.finrank k (𝒱 0)) → k) × (Fin (Module.finrank k (𝒱 1)) → k) :=
    (Submodule.prodEquivOfIsCompl _ _ hc).symm ≪≫ₗ
      (Module.finBasis k (𝒱 0)).equivFun.prodCongr (Module.finBasis k (𝒱 1)).equivFun
  refine ⟨_, _, ?_, isomorphic_endGrading_of_linearEquiv 𝒱 _ e fun i v hv => ?_⟩
  · rw [e.finrank_eq, Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun]
  obtain rfl | rfl := (show ∀ l : ZMod 2, l = 0 ∨ l = 1 by decide) i
  · refine (mem_standardGrading _ _ _).1.2 ?_
    change (Module.finBasis k (𝒱 1)).equivFun
      ((Submodule.prodEquivOfIsCompl _ _ hc).symm v).2 = 0
    rw [show v = ((⟨v, hv⟩ : 𝒱 0) : V) from rfl, Submodule.prodEquivOfIsCompl_symm_apply_left,
      map_zero]
  · refine (mem_standardGrading _ _ _).2.2 ?_
    change (Module.finBasis k (𝒱 0)).equivFun
      ((Submodule.prodEquivOfIsCompl _ _ hc).symm v).1 = 0
    rw [show v = ((⟨v, hv⟩ : 𝒱 1) : V) from rfl, Submodule.prodEquivOfIsCompl_symm_apply_right,
      map_zero]

/-- Exchanging the two entries is an odd endomorphism of `k^{p|p}`. -/
theorem swap_mem_endGrading_standardGrading (p : ℕ) :
    ((LinearEquiv.prodComm k (Fin p → k) (Fin p → k)).toLinearMap :
        Module.End k ((Fin p → k) × (Fin p → k))) ∈ endGrading (standardGrading k p p) 1 := by
  intro j v hv
  obtain rfl | rfl := (show ∀ l : ZMod 2, l = 0 ∨ l = 1 by decide) j
  · exact (mem_standardGrading p p _).2.2 ((mem_standardGrading p p v).1.1 hv)
  · exact (mem_standardGrading p p _).1.2 ((mem_standardGrading p p v).2.1 hv)

/-- Exchanging the two entries is not an even endomorphism of `k^{1|1}`. -/
theorem swap_notMem_endGrading_standardGrading :
    ((LinearEquiv.prodComm k (Fin 1 → k) (Fin 1 → k)).toLinearMap :
        Module.End k ((Fin 1 → k) × (Fin 1 → k))) ∉ endGrading (standardGrading k 1 1) 0 :=
  fun h => one_ne_zero (α := k) (congrFun ((mem_standardGrading 1 1 _).1.1
    (h 0 (1, 0) ((mem_standardGrading 1 1 _).1.2 rfl))) 0)

/-- The endomorphisms of `k^{p|q}`, the matrices of size `p + q` with their grading by blocks,
have dimension `(p + q) ^ 2` and the identity as their class. -/
theorem mk_endAlgebra_standardGrading (p q : ℕ) (h : 0 < p + q) :
    haveI := nontrivial_standard (k := k) p q h
    Module.finrank k (endAlgebra (standardGrading k p q)).carrier = (p + q) ^ 2 ∧
      BrauerWallGroup.mk (endAlgebra (standardGrading k p q)) = 1 := by
  have := nontrivial_standard (k := k) p q h
  refine ⟨?_, mk_endAlgebra _⟩
  change Module.finrank k (Module.End k ((Fin p → k) × (Fin q → k))) = _
  rw [Module.finrank_linearMap, Module.finrank_prod, Module.finrank_fin_fun,
    Module.finrank_fin_fun, sq]

/-- The super vector space `k^{p|q}`: its even vectors are the pairs `(a, 0)` and its odd ones
the pairs `(0, b)`; the class of its endomorphisms is the identity. -/
theorem mk_endAlgebra_standardGrading_eq_one_and_mem (p q : ℕ) (h : 0 < p + q) :
    haveI := nontrivial_standard (k := k) p q h
    (∀ v : (Fin p → k) × (Fin q → k), (v ∈ standardGrading k p q 0 ↔ v.2 = 0) ∧
        (v ∈ standardGrading k p q 1 ↔ v.1 = 0)) ∧
      BrauerWallGroup.mk (endAlgebra (standardGrading k p q)) = 1 :=
  ⟨mem_standardGrading p q, (mk_endAlgebra_standardGrading p q h).2⟩

/-- Every endomorphism of the odd line `k^{0|1}` is even: its endomorphism superalgebra is the
field in degree `0`. -/
theorem endGrading_standardGrading_zero_one :
    endGrading (standardGrading k 0 1) 0 = ⊤ ∧ endGrading (standardGrading k 0 1) 1 = ⊥ := by
  have h0 : ∀ v : (Fin 0 → k) × (Fin 1 → k), v ∈ standardGrading k 0 1 1 := fun v =>
    (mem_standardGrading 0 1 v).2.2 (Subsingleton.elim _ _)
  have h1 : ∀ v : (Fin 0 → k) × (Fin 1 → k), v ∈ standardGrading k 0 1 0 → v = 0 := fun v hv =>
    Prod.ext (Subsingleton.elim _ _) ((mem_standardGrading 0 1 v).1.1 hv)
  refine ⟨eq_top_iff.2 fun f _ j v hv => ?_, eq_bot_iff.2 fun f hf => ?_⟩
  · obtain rfl | rfl := (show ∀ l : ZMod 2, l = 0 ∨ l = 1 by decide) j
    · rw [h1 v hv, map_zero]
      exact Submodule.zero_mem _
    · exact h0 _
  · exact (Submodule.mem_bot k).2 (LinearMap.ext fun v => h1 _ (hf 1 v (h0 v)))

end Standard

/-! ### The group -/

section Dimension

/-- The dimension of `A ⊗ End V` is the dimension of `A` times the square of that of `V`. -/
theorem finrank_tensor_endGrading (A : CentralSimpleSuperalgebra k) {V : Type u}
    [AddCommGroup V] [Module k V] (𝒱 : ZMod 2 → Submodule k V) [DirectSum.Decomposition 𝒱]
    [Module.Finite k V] :
    Module.finrank k (A.grading ᵍ⊗[k] endGrading 𝒱) =
      Module.finrank k A.carrier * Module.finrank k V ^ 2 := by
  have := A.isCentralSimple.finite
  rw [← (GradedTensorProduct.of k A.grading (endGrading 𝒱)).finrank_eq,
    Module.finrank_tensorProduct, Module.finrank_linearMap, sq]

/-- The dimension of a central simple superalgebra is not zero. -/
theorem finrank_ne_zero (A : CentralSimpleSuperalgebra k) : Module.finrank k A.carrier ≠ 0 :=
  haveI := A.isCentralSimple.finite
  haveI := A.isCentralSimple.nontrivial
  Module.finrank_pos.ne'

/-- The dimensions of equivalent central simple superalgebras agree up to squares. -/
theorem IsEquivalent.exists_finrank_mul_sq {A B : CentralSimpleSuperalgebra k}
    (h : IsEquivalent A B) : ∃ n m : ℕ, n ≠ 0 ∧ m ≠ 0 ∧
      Module.finrank k A.carrier * n ^ 2 = Module.finrank k B.carrier * m ^ 2 := by
  obtain ⟨V, W, _, _, _, _, 𝒱, 𝒲, _, _, _, _, _, _, e, -⟩ := h
  exact ⟨Module.finrank k V, Module.finrank k W, Module.finrank_pos.ne', Module.finrank_pos.ne',
    by rw [← finrank_tensor_endGrading A 𝒱, ← finrank_tensor_endGrading B 𝒲,
      e.toLinearEquiv.finrank_eq]⟩

/-- The parity of the exponent of `2` in the dimension is the same for equivalent central simple
superalgebras. -/
theorem IsEquivalent.padicValNat_finrank {A B : CentralSimpleSuperalgebra k}
    (h : IsEquivalent A B) :
    (padicValNat 2 (Module.finrank k A.carrier) : ZMod 2) =
      padicValNat 2 (Module.finrank k B.carrier) := by
  obtain ⟨n, m, hn, hm, e⟩ := h.exists_finrank_mul_sq
  have h2 := congrArg (fun d : ℕ => (padicValNat 2 d : ZMod 2)) e
  simp only [padicValNat.mul (finrank_ne_zero A) (pow_ne_zero 2 hn),
    padicValNat.mul (finrank_ne_zero B) (pow_ne_zero 2 hm), padicValNat.pow,
    Nat.cast_add, Nat.cast_mul] at h2
  rw [show ((2 : ℕ) : ZMod 2) = 0 from rfl, zero_mul, zero_mul, add_zero, add_zero] at h2
  exact h2

/-- The parity of the exponent of `2` in the dimension is a homomorphism from the Brauer–Wall
group to the group with two elements. -/
theorem exists_monoidHom_padicValNat_finrank :
    ∃ φ : BrauerWallGroup k →* Multiplicative (ZMod 2), ∀ A : CentralSimpleSuperalgebra k,
      φ (BrauerWallGroup.mk A) =
        Multiplicative.ofAdd (padicValNat 2 (Module.finrank k A.carrier) : ZMod 2) := by
  refine ⟨{
    toFun := Quot.lift (fun A : CentralSimpleSuperalgebra k =>
      Multiplicative.ofAdd (padicValNat 2 (Module.finrank k A.carrier) : ZMod 2))
      fun A B h => congrArg _ h.padicValNat_finrank
    map_one' := ?_
    map_mul' := ?_ }, fun A => rfl⟩
  · change Multiplicative.ofAdd ((padicValNat 2 (Module.finrank k k) : ℕ) : ZMod 2) = 1
    rw [Module.finrank_self, padicValNat_one_right, Nat.cast_zero, ofAdd_zero]
  · intro x y
    obtain ⟨A, rfl⟩ := BrauerWallGroup.mk_surjective x
    obtain ⟨B, rfl⟩ := BrauerWallGroup.mk_surjective y
    have := A.isCentralSimple.finite
    have := B.isCentralSimple.finite
    change Multiplicative.ofAdd ((padicValNat 2
      (Module.finrank k (A.grading ᵍ⊗[k] B.grading)) : ℕ) : ZMod 2) = _
    rw [← (GradedTensorProduct.of k A.grading B.grading).finrank_eq,
      Module.finrank_tensorProduct, padicValNat.mul (finrank_ne_zero A) (finrank_ne_zero B),
      Nat.cast_add, ofAdd_add]
    rfl

/-- The class of `k[e] / (e ^ 2 - a)` is not the identity of the Brauer–Wall group: its
dimension is `2`. In particular the class of `Cliff(1)` is not trivial. -/
theorem mk_clifford_ne_one {a : k} (ha : a ≠ 0) (h2 : (2 : k) ≠ 0) :
    BrauerWallGroup.mk (clifford a ha h2) ≠ 1 := by
  obtain ⟨φ, hφ⟩ := exists_monoidHom_padicValNat_finrank (k := k)
  intro h
  have h' := congrArg φ h
  rw [hφ, map_one] at h'
  change Multiplicative.ofAdd
    ((padicValNat 2 (Module.finrank k (QuadraticAlgebra k a 0)) : ℕ) : ZMod 2) = 1 at h'
  rw [QuadraticAlgebra.finrank_eq_two, padicValNat_self, Nat.cast_one] at h'
  exact absurd (Multiplicative.ofAdd.injective (h'.trans ofAdd_zero.symm)) (by decide)

/-- The algebra whose class `mk_clifford_ne_one` computes: `clifford a ha h2` is
`k[e] / (e ^ 2 - a) = k ⊕ k e`, the elements `x + y e` with `y = 0` being even and those with
`x = 0` odd, so that the generator `e`, of square `a`, is odd; its class is not the identity. -/
theorem mk_clifford_ne_one_and_grading (a : k) (ha : a ≠ 0) (h2 : (2 : k) ≠ 0) :
    (clifford a ha h2).carrier = QuadraticAlgebra k a 0 ∧
      (∀ x : QuadraticAlgebra k a 0, (x ∈ (clifford a ha h2).grading 0 ↔ x.im = 0) ∧
        (x ∈ (clifford a ha h2).grading 1 ↔ x.re = 0)) ∧
      (QuadraticAlgebra.omega : QuadraticAlgebra k a 0) * QuadraticAlgebra.omega =
        algebraMap k _ a ∧
      BrauerWallGroup.mk (clifford a ha h2) ≠ 1 :=
  ⟨rfl, fun _ => ⟨mem_cliffordGrading_zero, mem_cliffordGrading_one⟩, by ext <;> simp,
    mk_clifford_ne_one ha h2⟩

/-- The Brauer–Wall group of a field in which `2 ≠ 0` is not trivial. -/
theorem exists_ne_one (h2 : (2 : k) ≠ 0) : ∃ x : BrauerWallGroup k, x ≠ 1 :=
  ⟨_, mk_clifford_ne_one one_ne_zero h2⟩

/-- The Brauer–Wall group of the rational numbers is not trivial. -/
theorem exists_ne_one_rat : ∃ x : BrauerWallGroup ℚ, x ≠ 1 :=
  exists_ne_one two_ne_zero

/-- When `2 ≠ 0`, the Brauer–Wall group maps onto the group with two elements. -/
theorem exists_surjective_monoidHom (h2 : (2 : k) ≠ 0) :
    ∃ φ : BrauerWallGroup k →* Multiplicative (ZMod 2), Function.Surjective φ := by
  obtain ⟨φ, hφ⟩ := exists_monoidHom_padicValNat_finrank (k := k)
  refine ⟨φ, fun y => ?_⟩
  obtain rfl | rfl := (show ∀ y : Multiplicative (ZMod 2), y = 1 ∨ y = Multiplicative.ofAdd 1 by
    decide) y
  · exact ⟨1, map_one φ⟩
  · refine ⟨BrauerWallGroup.mk (clifford 1 one_ne_zero h2), ?_⟩
    rw [hφ]
    change Multiplicative.ofAdd
      ((padicValNat 2 (Module.finrank k (QuadraticAlgebra k 1 0)) : ℕ) : ZMod 2) = _
    rw [QuadraticAlgebra.finrank_eq_two, padicValNat_self, Nat.cast_one]

end Dimension

section CliffordOpposite

variable {a : k}

/-- The inverse of the class of `k[e] / (e ^ 2 - a)` is the class of `k[e] / (e ^ 2 + a)`. -/
theorem inv_mk_clifford (ha : a ≠ 0) (h2 : (2 : k) ≠ 0) :
    (BrauerWallGroup.mk (clifford a ha h2))⁻¹ =
      BrauerWallGroup.mk (clifford (-a) (neg_ne_zero.2 ha) h2) :=
  BrauerWallGroup.mk_eq_mk (.of_isomorphic (isomorphic_superOpposite_cliffordGrading a))

end CliffordOpposite

section Group

/-- The class of the graded tensor product is the product of the classes. -/
theorem mk_tensor (A B : CentralSimpleSuperalgebra k) :
    BrauerWallGroup.mk (A.tensor B) = BrauerWallGroup.mk A * BrauerWallGroup.mk B :=
  rfl

/-- The class of the super-opposite is the inverse of the class. -/
theorem mk_mul_mk_superOpposite (A : CentralSimpleSuperalgebra k) :
    BrauerWallGroup.mk A * BrauerWallGroup.mk A.superOpposite = 1 := by
  rw [← BrauerWallGroup.inv_mk, mul_inv_cancel]

/-- The graded tensor products in the two orders have the same class. -/
theorem mk_tensor_comm (A B : CentralSimpleSuperalgebra k) :
    BrauerWallGroup.mk (A.tensor B) = BrauerWallGroup.mk (B.tensor A) :=
  mul_comm (BrauerWallGroup.mk A) (BrauerWallGroup.mk B)

/-- The graded tensor product with the endomorphisms of a super vector space does not change
the class. -/
theorem mk_tensor_endAlgebra (A : CentralSimpleSuperalgebra k) {V : Type u} [AddCommGroup V]
    [Module k V] (𝒱 : ZMod 2 → Submodule k V) [DirectSum.Decomposition 𝒱] [Module.Finite k V]
    [Nontrivial V] :
    BrauerWallGroup.mk (A.tensor (endAlgebra 𝒱)) = BrauerWallGroup.mk A := by
  rw [mk_tensor, mk_endAlgebra, mul_one]

/-- The product of two classes is the class of the graded tensor product in the other order. -/
theorem mk_mul_mk_eq_mk_tensor_swap (A B : CentralSimpleSuperalgebra k) :
    BrauerWallGroup.mk A * BrauerWallGroup.mk B = BrauerWallGroup.mk (B.tensor A) :=
  mul_comm (BrauerWallGroup.mk A) (BrauerWallGroup.mk B)

/-- Two central simple superalgebras have the same class exactly when they are equivalent: the
relation is reflexive, symmetric and transitive. -/
theorem mk_eq_mk_iff (A B : CentralSimpleSuperalgebra k) :
    BrauerWallGroup.mk A = BrauerWallGroup.mk B ↔ IsEquivalent A B := by
  refine ⟨fun h => ?_, BrauerWallGroup.mk_eq_mk⟩
  have h' : Relation.EqvGen IsEquivalent A B := Quot.eqvGen_exact h
  clear h
  induction h' with
  | rel _ _ h => exact h
  | refl A => exact .refl A
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- The quotient of two classes is the identity exactly when the two algebras are equivalent. -/
theorem mk_div_mk_eq_one_iff (A B : CentralSimpleSuperalgebra k) :
    BrauerWallGroup.mk A / BrauerWallGroup.mk B = 1 ↔ IsEquivalent A B :=
  div_eq_one.trans (mk_eq_mk_iff A B)

/-- The class of `B` is the inverse of the class of `A` exactly when `B` is equivalent to the
super-opposite of `A`. -/
theorem mk_mul_mk_eq_one_iff (A B : CentralSimpleSuperalgebra k) :
    BrauerWallGroup.mk A * BrauerWallGroup.mk B = 1 ↔ IsEquivalent B A.superOpposite := by
  rw [mul_comm, mul_eq_one_iff_eq_inv, BrauerWallGroup.inv_mk, mk_eq_mk_iff]

/-- The class of `A` is the identity exactly when `A ⊗ End V` is isomorphic, as a graded
algebra, to `End W` for some super vector spaces `V` and `W` that are finite-dimensional and
not zero. -/
theorem mk_eq_one_iff (A : CentralSimpleSuperalgebra k) :
    BrauerWallGroup.mk A = 1 ↔ ∃ (V W : Type u) (_ : AddCommGroup V) (_ : Module k V)
      (_ : AddCommGroup W) (_ : Module k W) (𝒱 : ZMod 2 → Submodule k V)
      (𝒲 : ZMod 2 → Submodule k W) (_ : DirectSum.Decomposition 𝒱)
      (_ : DirectSum.Decomposition 𝒲), Module.Finite k V ∧ Nontrivial V ∧ Module.Finite k W ∧
        Nontrivial W ∧ GradedAlgebra.Isomorphic
          (TenfoldWay.tensorGrading A.grading (endGrading 𝒱)) (endGrading 𝒲) := by
  rw [BrauerWallGroup.one_def, mk_eq_mk_iff]
  constructor
  · rintro ⟨V, W, _, _, _, _, 𝒱, 𝒲, d, d', hV, hV', hW, hW', h⟩
    exact ⟨V, W, _, _, _, _, 𝒱, 𝒲, d, d', hV, hV', hW, hW',
      h.trans (GradedAlgebra.isomorphic_pureEven_tensor (endGrading 𝒲))⟩
  · rintro ⟨V, W, _, _, _, _, 𝒱, 𝒲, d, d', hV, hV', hW, hW', h⟩
    exact ⟨V, W, _, _, _, _, 𝒱, 𝒲, d, d', hV, hV', hW, hW',
      h.trans (GradedAlgebra.isomorphic_pureEven_tensor (endGrading 𝒲)).symm⟩

/-- The class of the field in degree `0` is the identity. -/
theorem mk_unit : BrauerWallGroup.mk (CentralSimpleSuperalgebra.unit k) = 1 :=
  rfl

/-- The product of two classes is the class of the graded tensor product, in which
`(a ⊗ b) (a' ⊗ b') = (-1) ^ (i j) (a a') ⊗ (b b')` for `b` of degree `i` and `a'` of degree
`j`. -/
theorem mk_mul_mk_eq_mk_tensor (A B : CentralSimpleSuperalgebra k) :
    BrauerWallGroup.mk A * BrauerWallGroup.mk B = BrauerWallGroup.mk (A.tensor B) ∧
      ∀ (i j : ZMod 2) (a a' : A.carrier) (b b' : B.carrier), b ∈ B.grading i →
        a' ∈ A.grading j → tmul A B a b * tmul A B a' b' =
          (-1 : k) ^ (i.val * j.val) • tmul A B (a * a') (b * b') :=
  ⟨rfl, fun _ _ a a' b b' hb ha' => tmul_mul_tmul A B a a' b b' hb ha'⟩

/-- The inverse of the class of `A` is the class of the super-opposite of `A`, which has the
graded vector space of `A` and the product `a * b = (-1) ^ (i j) • (b * a)` for `a` of degree
`i` and `b` of degree `j`. -/
theorem inv_mk_eq_mk_superOpposite (A : CentralSimpleSuperalgebra k) :
    (BrauerWallGroup.mk A)⁻¹ = BrauerWallGroup.mk A.superOpposite ∧
      ∀ (i j : ZMod 2) (a b : A.carrier), a ∈ A.grading i → b ∈ A.grading j →
        (Algebra.SuperOpposite.toSuperOpposite A.grading a *
            Algebra.SuperOpposite.toSuperOpposite A.grading b : A.superOpposite.carrier) =
          Algebra.SuperOpposite.toSuperOpposite A.grading
            ((-1 : k) ^ (i.val * j.val) • (b * a)) :=
  ⟨rfl, fun _ _ _ _ ha hb => superOpposite_mul A ha hb⟩

end Group

/-! ### The square of the class of `Cliff(1)` -/

section CliffordSquare

/-- The graded tensor square of `Cliff(1)` is a central simple superalgebra whose algebra is
that of the matrices of size `2`. -/
theorem nonempty_algEquiv_clifford_tensor_clifford (h2 : (2 : k) ≠ 0) :
    Nonempty (((clifford 1 one_ne_zero h2).tensor (clifford 1 one_ne_zero h2)).carrier ≃ₐ[k]
      Matrix (Fin 2) (Fin 2) k) :=
  nonempty_algEquiv_cliffordGrading_tensor h2

/-- The square of the class of `Cliff(1)` is the identity exactly when `-1` is a square in
the field. -/
theorem mk_clifford_mul_self_eq_one_iff (h2 : (2 : k) ≠ 0) :
    BrauerWallGroup.mk (clifford 1 one_ne_zero h2) *
        BrauerWallGroup.mk (clifford 1 one_ne_zero h2) = 1 ↔ ∃ c : k, c * c = -1 := by
  rw [BrauerWallGroup.mk_mul_mk, BrauerWallGroup.one_def, mk_eq_mk_iff,
    isEquivalent_clifford_tensor_clifford_iff]

/-- Over the rational numbers the class of `Cliff(1)` is not of order `2`: the Brauer–Wall group
of the rational numbers is not the group with two elements. -/
theorem mk_clifford_mul_self_ne_one_rat :
    BrauerWallGroup.mk (clifford 1 one_ne_zero (two_ne_zero (α := ℚ))) *
      BrauerWallGroup.mk (clifford 1 one_ne_zero (two_ne_zero (α := ℚ))) ≠ 1 := by
  rw [Ne, mk_clifford_mul_self_eq_one_iff]
  rintro ⟨c, hc⟩
  nlinarith [mul_self_nonneg c]

end CliffordSquare

/-! ### Algebraically closed fields -/

section AlgClosed

variable [IsAlgClosed k]

/-- Over an algebraically closed field in which `2 ≠ 0`, the class of a central simple
superalgebra is the identity or the class of `Cliff(1)`. -/
theorem mk_eq_one_or_eq_mk_clifford (h2 : (2 : k) ≠ 0) (A : CentralSimpleSuperalgebra k) :
    BrauerWallGroup.mk A = 1 ∨
      BrauerWallGroup.mk A = BrauerWallGroup.mk (clifford 1 one_ne_zero h2) := by
  have := A.isCentralSimple.nontrivial
  rcases Algebra.isSimpleRing_or_exists_odd_central A.grading h2 A.isCentralSimple.simple with
    hs | ⟨u, hu, huu, hc⟩
  · obtain ⟨n, _, 𝒱, _, hV⟩ := exists_isomorphic_endGrading_of_isSimpleRing h2 A hs
    exact Or.inl ((BrauerWallGroup.mk_eq_mk
      (.of_isomorphic hV : IsEquivalent A (endAlgebra 𝒱))).trans (mk_endAlgebra 𝒱))
  · exact Or.inr (BrauerWallGroup.mk_eq_mk (isEquivalent_clifford_of_odd_central h2 A hu huu hc))

/-- Over an algebraically closed field in which `2 ≠ 0`, such as the complex numbers, every
central simple superalgebra is isomorphic to the endomorphisms of some `k^{p|q}` with
`p + q ≥ 1`, and then its class is the identity, or to the matrices of some size `n ≥ 1` over
`Cliff(1) = k[e] / (e ^ 2 - 1)`, graded by the degree of their entries, and then its class is
the class of `Cliff(1)`, which is not the identity. -/
theorem mk_eq_and_exists_isomorphic_of_isAlgClosed (h2 : (2 : k) ≠ 0)
    (A : CentralSimpleSuperalgebra k) :
    (BrauerWallGroup.mk A = 1 ∧ ∃ p q : ℕ, 0 < p + q ∧
        GradedAlgebra.Isomorphic A.grading (endGrading (standardGrading k p q))) ∨
    (BrauerWallGroup.mk A = BrauerWallGroup.mk (clifford 1 one_ne_zero h2) ∧
      BrauerWallGroup.mk A ≠ 1 ∧ ∃ n : ℕ, n ≠ 0 ∧
        GradedAlgebra.Isomorphic A.grading
          (Matrix.parityGrading (cliffordGrading (1 : k)) (0 : Fin n → ZMod 2))) := by
  have := A.isCentralSimple.nontrivial
  rcases Algebra.isSimpleRing_or_exists_odd_central A.grading h2 A.isCentralSimple.simple with
    hs | ⟨u, hu, huu, hc⟩
  · obtain ⟨n, _, 𝒱, _, hV⟩ := exists_isomorphic_endGrading_of_isSimpleRing h2 A hs
    obtain ⟨p, q, hpq, h⟩ := exists_isomorphic_endGrading_standardGrading 𝒱
    rw [Module.finrank_fin_fun] at hpq
    exact Or.inl ⟨(BrauerWallGroup.mk_eq_mk
      (.of_isomorphic hV : IsEquivalent A (endAlgebra 𝒱))).trans (mk_endAlgebra 𝒱), p, q,
      hpq ▸ NeZero.pos n, hV.trans h⟩
  · obtain ⟨n, _, hW⟩ := exists_isomorphic_cliffordGrading_tensor A hu huu hc
    have hA := BrauerWallGroup.mk_eq_mk (isEquivalent_clifford_of_odd_central h2 A hu huu hc)
    exact Or.inr ⟨hA, hA ▸ mk_clifford_ne_one one_ne_zero h2, n, NeZero.ne n, hW.symm.trans
      (isomorphic_tensor_endGrading_parityGrading (TenfoldWay.pureEvenGrading k (Fin n → k))
        (Pi.basisFun k (Fin n)) (cliffordGrading (1 : k))
        fun i => mem_pureEvenGrading_zero n _)⟩

/-- The Brauer–Wall group of an algebraically closed field in which `2 ≠ 0` is the group with
two elements. -/
theorem nonempty_mulEquiv_of_isAlgClosed (h2 : (2 : k) ≠ 0) :
    Nonempty (BrauerWallGroup k ≃* Multiplicative (ZMod 2)) := by
  obtain ⟨φ, hφ⟩ := exists_monoidHom_padicValNat_finrank (k := k)
  have hc : φ (BrauerWallGroup.mk (clifford 1 one_ne_zero h2)) = Multiplicative.ofAdd 1 := by
    rw [hφ]
    change Multiplicative.ofAdd
      ((padicValNat 2 (Module.finrank k (QuadraticAlgebra k 1 0)) : ℕ) : ZMod 2) = _
    rw [QuadraticAlgebra.finrank_eq_two, padicValNat_self, Nat.cast_one]
  refine ⟨MulEquiv.ofBijective φ ⟨(injective_iff_map_eq_one φ).2 fun x hx => ?_, fun y => ?_⟩⟩
  · obtain ⟨A, rfl⟩ := BrauerWallGroup.mk_surjective x
    rcases mk_eq_one_or_eq_mk_clifford h2 A with h | h
    · exact h
    · rw [h, hc] at hx
      exact absurd hx (by decide)
  · obtain rfl | rfl := (show ∀ y : Multiplicative (ZMod 2), y = 1 ∨ y = Multiplicative.ofAdd 1
      by decide) y
    · exact ⟨1, map_one φ⟩
    · exact ⟨_, hc⟩

/-- The Brauer–Wall group of the complex numbers is the group with two elements. -/
theorem nonempty_mulEquiv_complex :
    Nonempty (BrauerWallGroup ℂ ≃* Multiplicative (ZMod 2)) :=
  nonempty_mulEquiv_of_isAlgClosed two_ne_zero

end AlgClosed

/-! ### Matrix superalgebras and the older files -/

section Matrix

/-- Two central simple superalgebras are equivalent exactly when two of their matrix
superalgebras are isomorphic as graded algebras: `Mat_ε(A) ≅ Mat_δ(B)` for some parities `ε`
and `δ` of sizes that are not zero, the entry `(i, j)` of a matrix of degree `d` having degree
`d + ε i + ε j`. -/
theorem isEquivalent_iff_exists_isomorphic_parityGrading (A B : CentralSimpleSuperalgebra k) :
    IsEquivalent A B ↔ ∃ (n m : ℕ) (ε : Fin n → ZMod 2) (δ : Fin m → ZMod 2), n ≠ 0 ∧ m ≠ 0 ∧
      GradedAlgebra.Isomorphic (Matrix.parityGrading A.grading ε)
        (Matrix.parityGrading B.grading δ) := by
  constructor
  · rintro ⟨V, W, _, _, _, _, 𝒱, 𝒲, _, _, _, _, _, _, h⟩
    obtain ⟨ε, hε⟩ := exists_isomorphic_tensor_endGrading_parityGrading 𝒱 A.grading
    obtain ⟨δ, hδ⟩ := exists_isomorphic_tensor_endGrading_parityGrading 𝒲 B.grading
    exact ⟨_, _, ε, δ, Module.finrank_pos.ne', Module.finrank_pos.ne',
      hε.symm.trans (h.trans hδ)⟩
  · rintro ⟨n, m, ε, δ, hn, hm, h⟩
    obtain ⟨V, _, _, 𝒱, _, _, _, hε⟩ := exists_isomorphic_tensor_endGrading A.grading hn ε
    obtain ⟨W, _, _, 𝒲, _, _, _, hδ⟩ := exists_isomorphic_tensor_endGrading B.grading hm δ
    exact IsEquivalent.intro 𝒱 𝒲 (hε.trans (h.trans hδ.symm))

/-- The matrix superalgebra `Mat_ε(A)` over a central simple superalgebra `A`, of a size that
is not zero, is central simple. -/
theorem isCentralSimple_parityGrading (A : CentralSimpleSuperalgebra k) {n : ℕ} (hn : n ≠ 0)
    (ε : Fin n → ZMod 2) : IsCentralSimple (Matrix.parityGrading A.grading ε) := by
  obtain ⟨V, _, _, 𝒱, _, _, _, h⟩ := exists_isomorphic_tensor_endGrading A.grading hn ε
  exact (A.isCentralSimple.tensor (isCentralSimple_endGrading 𝒱)).of_isomorphic h

/-- The matrix superalgebras `Mat_ε(A)` over a central simple superalgebra `A` have the class
of `A`. -/
theorem mk_matrix (A : CentralSimpleSuperalgebra k) {n : ℕ} (hn : n ≠ 0) (ε : Fin n → ZMod 2) :
    BrauerWallGroup.mk ⟨Matrix (Fin n) (Fin n) A.carrier, Matrix.parityGrading A.grading ε,
      isCentralSimple_parityGrading A hn ε⟩ = BrauerWallGroup.mk A := by
  obtain ⟨V, _, _, 𝒱, _, _, _, h⟩ := exists_isomorphic_tensor_endGrading A.grading hn ε
  rw [← mk_tensor_endAlgebra A 𝒱]
  exact BrauerWallGroup.mk_eq_mk (.of_isomorphic h.symm)

/-- All the matrix superalgebras `Mat_{p|q}(k)`, the matrices over `k` in which the entry
`(i, j)` of a matrix of degree `d` vanishes unless `d = ε i + ε j`, lie in the identity
class. -/
theorem mk_matrix_unit {n : ℕ} (hn : n ≠ 0) (ε : Fin n → ZMod 2) :
    BrauerWallGroup.mk ⟨Matrix (Fin n) (Fin n) k,
      Matrix.parityGrading (TenfoldWay.pureEvenGrading k k) ε,
      isCentralSimple_parityGrading (CentralSimpleSuperalgebra.unit k) hn ε⟩ = 1 :=
  mk_matrix (CentralSimpleSuperalgebra.unit k) hn ε

/-- All the matrix superalgebras `Mat_n(Cliff(1))`, the matrices over `k[e] / (e ^ 2 - a)`
graded by the degree of their entries, lie in the class of `k[e] / (e ^ 2 - a)`. -/
theorem mk_matrix_clifford {a : k} (ha : a ≠ 0) (h2 : (2 : k) ≠ 0) {n : ℕ} (hn : n ≠ 0) :
    BrauerWallGroup.mk ⟨Matrix (Fin n) (Fin n) (QuadraticAlgebra k a 0),
      Matrix.parityGrading (cliffordGrading a) 0,
      isCentralSimple_parityGrading (clifford a ha h2) hn 0⟩ =
        BrauerWallGroup.mk (clifford a ha h2) :=
  mk_matrix (clifford a ha h2) hn 0

/-- The matrix superalgebra `Mat_ε(A)`: a matrix has degree `d` when each entry `(i, j)` has
degree `d + ε i + ε j` in `A`. The product of its class and the class of the super-opposite of
`A` is the identity. -/
theorem mk_matrix_mul_mk_superOpposite (A : CentralSimpleSuperalgebra k) {n : ℕ} (hn : n ≠ 0)
    (ε : Fin n → ZMod 2) :
    (∀ (d : ZMod 2) (M : Matrix (Fin n) (Fin n) A.carrier),
        M ∈ Matrix.parityGrading A.grading ε d ↔ ∀ i j, M i j ∈ A.grading (d + ε i + ε j)) ∧
      BrauerWallGroup.mk ⟨Matrix (Fin n) (Fin n) A.carrier, Matrix.parityGrading A.grading ε,
        isCentralSimple_parityGrading A hn ε⟩ * BrauerWallGroup.mk A.superOpposite = 1 := by
  refine ⟨fun _ _ => Iff.rfl, ?_⟩
  rw [mk_matrix A hn ε]
  exact mk_mul_mk_superOpposite A

/-- `Mat_n(Cliff(1)) = Mat_n(k) ⊗ Cliff(1)` with `Mat_n(k)` even: the graded tensor product of
the matrices over `k`, all even, with `k[e] / (e ^ 2 - a)` is isomorphic, as a graded algebra,
to the matrices over `k[e] / (e ^ 2 - a)` graded by the degree of their entries; the product of
the classes of the two factors is the class of `k[e] / (e ^ 2 - a)`, and the class of these
matrices is not the identity. -/
theorem mk_matrix_mul_mk_clifford {a : k} (ha : a ≠ 0) (h2 : (2 : k) ≠ 0) {n : ℕ} (hn : n ≠ 0) :
    GradedAlgebra.Isomorphic
        (TenfoldWay.tensorGrading
          (Matrix.parityGrading (TenfoldWay.pureEvenGrading k k) (0 : Fin n → ZMod 2))
          (cliffordGrading a))
        (Matrix.parityGrading (cliffordGrading a) (0 : Fin n → ZMod 2)) ∧
      BrauerWallGroup.mk ⟨Matrix (Fin n) (Fin n) k,
          Matrix.parityGrading (TenfoldWay.pureEvenGrading k k) 0,
          isCentralSimple_parityGrading (CentralSimpleSuperalgebra.unit k) hn 0⟩ *
        BrauerWallGroup.mk (clifford a ha h2) = BrauerWallGroup.mk (clifford a ha h2) ∧
      BrauerWallGroup.mk ⟨Matrix (Fin n) (Fin n) (QuadraticAlgebra k a 0),
          Matrix.parityGrading (cliffordGrading a) 0,
          isCentralSimple_parityGrading (clifford a ha h2) hn 0⟩ ≠ 1 :=
  ⟨GradedAlgebra.isomorphic_parityGrading_tensor (cliffordGrading a) 0,
    by rw [mk_matrix_unit hn 0, one_mul],
    by rw [mk_matrix_clifford ha h2 hn]; exact mk_clifford_ne_one ha h2⟩

/-- The quotient of the classes of `A` and `B` is the identity exactly when two of their matrix
superalgebras `Mat_ε(A)` and `Mat_δ(B)`, of sizes that are not zero, are isomorphic as graded
algebras. -/
theorem mk_div_mk_eq_one_iff_exists_isomorphic_parityGrading (A B : CentralSimpleSuperalgebra k) :
    BrauerWallGroup.mk A / BrauerWallGroup.mk B = 1 ↔
      ∃ (n m : ℕ) (ε : Fin n → ZMod 2) (δ : Fin m → ZMod 2), n ≠ 0 ∧ m ≠ 0 ∧
        GradedAlgebra.Isomorphic (Matrix.parityGrading A.grading ε)
          (Matrix.parityGrading B.grading δ) :=
  (mk_div_mk_eq_one_iff A B).trans (isEquivalent_iff_exists_isomorphic_parityGrading A B)

/-- On the fermionic topological orders that are central simple superalgebras,
`FermionicTopologicalOrder.IsSuperBrauerEquivalent` is the equivalence of this file. -/
theorem isEquivalent_iff_isSuperBrauerEquivalent (A B : FermionicTopologicalOrder.{u, u} k)
    (hA : IsCentralSimple A.grading) (hB : IsCentralSimple B.grading) :
    IsEquivalent ⟨A.carrier, A.grading, hA⟩ ⟨B.carrier, B.grading, hB⟩ ↔
      A.IsSuperBrauerEquivalent B :=
  (isEquivalent_iff_exists_isomorphic_parityGrading _ _).trans
    ⟨fun ⟨n, m, ε, δ, hn, hm, e, he⟩ => ⟨n, m, ε, δ, e, hn, hm, he⟩,
      fun ⟨n, m, ε, δ, e, hn, hm, he⟩ => ⟨n, m, ε, δ, hn, hm, e, he⟩⟩

/-- For two fermionic topological orders that are central simple
superalgebras, the quotient of their classes in the Brauer–Wall group is the identity exactly
when they are related by `FermionicTopologicalOrder.IsSuperBrauerEquivalent`. -/
theorem mk_div_mk_eq_one_iff_isSuperBrauerEquivalent (A B : FermionicTopologicalOrder.{u, u} k)
    (hA : IsCentralSimple A.grading) (hB : IsCentralSimple B.grading) :
    BrauerWallGroup.mk ⟨A.carrier, A.grading, hA⟩ / BrauerWallGroup.mk ⟨B.carrier, B.grading, hB⟩ =
      1 ↔ A.IsSuperBrauerEquivalent B :=
  (mk_div_mk_eq_one_iff _ _).trans (isEquivalent_iff_isSuperBrauerEquivalent A B hA hB)

/-- A fermionic topological order of the older files, which is finite-dimensional, not zero and
has the scalars as its supercentre, is a central simple superalgebra exactly when its only
homogeneous two-sided ideals are `⊥` and `⊤`. -/
theorem isCentralSimple_iff_of_fermionicTopologicalOrder
    (A : FermionicTopologicalOrder.{u, u} k) :
    IsCentralSimple A.grading ↔
      ∀ I : Ideal A.carrier, I.IsTwoSided → I.IsHomogeneous A.grading → I = ⊥ ∨ I = ⊤ :=
  ⟨fun h => h.simple, fun h =>
    ⟨A.isFermionicTopologicalOrder.2.1.nontrivial,
      Algebra.IsMultifusion.finiteDimensional A.isFermionicTopologicalOrder.1, h,
      fun i z h1 h2 => A.isFermionicTopologicalOrder.2.2 i z ⟨h1, h2⟩⟩⟩

/-- The unit order, the field in degree `0`, is a central simple
superalgebra. -/
theorem isCentralSimple_unitOrder :
    IsCentralSimple (FermionicTopologicalOrder.unitOrder.{u, u} k).grading :=
  show IsCentralSimple (TenfoldWay.pureEvenGrading k (ULift.{u} k)) from
    ⟨inferInstance, inferInstance, fun I _ _ => Ideal.eq_bot_or_top I,
      fun _ z _ _ => ⟨z.down, rfl⟩⟩

/-- The class of the unit order of the older files is the identity of the Brauer–Wall group. -/
theorem mk_unitOrder :
    BrauerWallGroup.mk ⟨_, (FermionicTopologicalOrder.unitOrder.{u, u} k).grading,
      isCentralSimple_unitOrder⟩ = 1 :=
  BrauerWallGroup.mk_eq_mk (.of_isomorphic GradedAlgebra.isomorphic_pureEven_ulift.symm)

/-- In the Clifford algebra of `-x ^ 2` over the complex numbers, every even or odd element
that is not zero is invertible. -/
theorem isUnit_of_mem_evenOdd_cliffOne {i : ZMod 2} {z : CliffordAlgebra CliffordAlgebra.cliffOneForm}
    (hz : z ∈ CliffordAlgebra.evenOdd (CliffordAlgebra.cliffOneForm) i) (hz0 : z ≠ 0) :
    IsUnit z := by
  obtain ⟨a, b, rfl⟩ := CliffordAlgebra.CliffOne.exists_eq_smul_one_add_smul_ι z
  have hx := CliffordAlgebra.CliffOne.ι_one_mul_self_eq_neg_one
  have hodd : b • CliffordAlgebra.ι (CliffordAlgebra.cliffOneForm) 1 ∈
      CliffordAlgebra.evenOdd (CliffordAlgebra.cliffOneForm) 1 :=
    Submodule.smul_mem _ _ (CliffordAlgebra.ι_mem_evenOdd_one _ 1)
  have heven : a • (1 : CliffordAlgebra CliffordAlgebra.cliffOneForm) ∈
      CliffordAlgebra.evenOdd (CliffordAlgebra.cliffOneForm) 0 :=
    Submodule.smul_mem _ _ SetLike.GradedOne.one_mem
  obtain rfl | rfl := (show ∀ j : ZMod 2, j = 0 ∨ j = 1 by decide) i
  · have h0 : b • CliffordAlgebra.ι (CliffordAlgebra.cliffOneForm) 1 = 0 :=
      eq_zero_of_mem_of_mem_add_one (CliffordAlgebra.evenOdd (CliffordAlgebra.cliffOneForm))
        (j := 0) (by simpa using sub_mem hz heven) hodd
    rw [h0, add_zero] at hz0 ⊢
    have ha : a ≠ 0 := fun h => hz0 (by rw [h, zero_smul])
    rw [← Algebra.algebraMap_eq_smul_one]
    exact (IsUnit.mk0 a ha).map (algebraMap ℂ (CliffordAlgebra CliffordAlgebra.cliffOneForm))
  · have h0 : a • (1 : CliffordAlgebra CliffordAlgebra.cliffOneForm) = 0 :=
      eq_zero_of_mem_of_mem_add_one (CliffordAlgebra.evenOdd (CliffordAlgebra.cliffOneForm))
        (j := 0) heven (by simpa using sub_mem hz hodd)
    rw [h0, zero_add] at hz0 ⊢
    have hb : b ≠ 0 := fun h => hz0 (by rw [h, zero_smul])
    refine isUnit_iff_exists.2
      ⟨(-b⁻¹) • CliffordAlgebra.ι (CliffordAlgebra.cliffOneForm) 1, ?_, ?_⟩
    · rw [smul_mul_smul_comm, hx, mul_neg, mul_inv_cancel₀ hb, neg_smul, one_smul, neg_neg]
    · rw [smul_mul_smul_comm, hx, neg_mul, inv_mul_cancel₀ hb, neg_smul, one_smul, neg_neg]

/-- `Cliff(1)` of the older files, the Clifford algebra of `-x ^ 2` over the complex numbers
with its even and its odd part, is a central simple superalgebra. -/
theorem isCentralSimple_cliffOneOrder :
    IsCentralSimple FermionicTopologicalOrder.cliffOneOrder.grading :=
  (isCentralSimple_iff_of_fermionicTopologicalOrder _).2 fun I _ hI =>
    eq_bot_or_eq_top_of_isUnit (CliffordAlgebra.evenOdd (CliffordAlgebra.cliffOneForm))
      (fun _ _ hz hz0 => isUnit_of_mem_evenOdd_cliffOne hz hz0) I hI

/-- The class of `Cliff(1)` of the older files in the Brauer–Wall group of the complex numbers
is the class of `k[e] / (e ^ 2 - 1)`, the element that is not the identity. -/
theorem mk_cliffOneOrder :
    BrauerWallGroup.mk ⟨_, FermionicTopologicalOrder.cliffOneOrder.grading,
      isCentralSimple_cliffOneOrder⟩ =
        BrauerWallGroup.mk (clifford 1 one_ne_zero (two_ne_zero (α := ℂ))) := by
  obtain ⟨φ, hφ⟩ := exists_monoidHom_padicValNat_finrank (k := ℂ)
  rcases mk_eq_one_or_eq_mk_clifford two_ne_zero
    ⟨_, FermionicTopologicalOrder.cliffOneOrder.grading, isCentralSimple_cliffOneOrder⟩ with
    h | h
  · have h' := congrArg φ h
    rw [hφ, map_one] at h'
    change Multiplicative.ofAdd
      ((padicValNat 2 (Module.finrank ℂ (CliffordAlgebra CliffordAlgebra.cliffOneForm)) : ℕ) : ZMod 2) = 1 at h'
    rw [CliffordAlgebra.CliffOne.finrank_eq_two, padicValNat_self, Nat.cast_one] at h'
    exact absurd h' (by decide)
  · exact h

end Matrix

end BrauerWall
