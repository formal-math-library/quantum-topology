/-
The Brauer–Wall group of a field.
-/
import Canon.Algebra.Superalgebra.CentralSimple
import Canon.Lemmas.Superalgebra.GradedSimpleEnd

/-!
# The Brauer–Wall group of a field

A *superalgebra* over a field `k` is an algebra `A` with a grading `𝒜 : ZMod 2 → Submodule k A`
(`GradedAlgebra 𝒜`): `𝒜 0` is the even part and `𝒜 1` the odd part. The graded tensor product
`𝒜 ᵍ⊗[k] ℬ` of two superalgebras multiplies by the sign rule
`(a ⊗ b) (a' ⊗ b') = (-1) ^ (|b| |a'|) (a a') ⊗ (b b')` and is graded by
`TenfoldWay.tensorGrading 𝒜 ℬ`; the endomorphisms of a graded vector space are graded by
`BrauerWall.endGrading`.

A superalgebra is *central simple* when it is finite-dimensional and not zero, has no
homogeneous two-sided ideals besides `⊥` and `⊤`, and its supercentre is `k`
(`BrauerWall.CentralSimpleSuperalgebra`, in `Canon.Algebra.Superalgebra.CentralSimple`). Two
central simple superalgebras `A` and `B` are *equivalent* when `A ⊗ End V` and `B ⊗ End W` are
isomorphic as graded algebras for some graded vector spaces `V` and `W`, finite-dimensional and
not zero. The classes form the *Brauer–Wall group* of `k`, an abelian group under the graded
tensor product: the class of `k` is the identity and the class of the super-opposite algebra is
the inverse.

## Main definitions

* `GradedAlgebra.Isomorphic 𝒜 ℬ`: some algebra isomorphism carries `𝒜 i` into `ℬ i` for all `i`.
* `BrauerWall.endGrading 𝒱`: the grading of `Module.End k V` for a graded vector space `V`.
* `BrauerWall.CentralSimpleSuperalgebra.tensor`,
  `BrauerWall.CentralSimpleSuperalgebra.superOpposite`: the graded tensor product and the
  super-opposite of central simple superalgebras.
* `BrauerWall.IsEquivalent A B`: the equivalence of central simple superalgebras.
* `BrauerWallGroup k`: the classes, with `BrauerWallGroup.mk` and the group structure
  `BrauerWallGroup.commGroup`.

## Main results

* `GradedAlgebra.Isomorphic.tensor`, `GradedAlgebra.isomorphic_tensor_assoc`,
  `GradedAlgebra.isomorphic_tensor_comm`, `GradedAlgebra.isomorphic_pureEven_tensor`: the
  calculus of graded isomorphisms for the graded tensor product.
* `BrauerWall.IsCentralSimple.tensor`, `BrauerWall.IsCentralSimple.superOpposite`: graded tensor
  products and super-opposites of central simple superalgebras are central simple.
* `BrauerWall.isEquivalent_tensor_superOpposite`: `A ⊗ Aˢᵒᵖ` is equivalent to `k`.
-/

universe u v w x y

open scoped TensorProduct

namespace GradedAlgebra

section CommRing

variable {k : Type u} [CommRing k] {A : Type v} [Ring A] [Algebra k A]
  {B : Type w} [Ring B] [Algebra k B] {C : Type x} [Ring C] [Algebra k C]
  {D : Type y} [Ring D] [Algebra k D]

/-- Two algebras graded by `ZMod 2` are *isomorphic as graded algebras* when some algebra
isomorphism carries each degree of the first into the same degree of the second. -/
def Isomorphic (𝒜 : ZMod 2 → Submodule k A) (ℬ : ZMod 2 → Submodule k B) : Prop :=
  ∃ e : A ≃ₐ[k] B, ∀ i, ∀ a ∈ 𝒜 i, e a ∈ ℬ i

/-- A graded algebra is isomorphic to itself. -/
theorem Isomorphic.refl (𝒜 : ZMod 2 → Submodule k A) : Isomorphic 𝒜 𝒜 :=
  ⟨AlgEquiv.refl, fun _ _ ha => ha⟩

/-- The composite of two isomorphisms of graded algebras is one. -/
theorem Isomorphic.trans {𝒜 : ZMod 2 → Submodule k A} {ℬ : ZMod 2 → Submodule k B}
    {𝒞 : ZMod 2 → Submodule k C} (h : Isomorphic 𝒜 ℬ) (h' : Isomorphic ℬ 𝒞) :
    Isomorphic 𝒜 𝒞 := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  exact ⟨e.trans e', fun i a ha => he' i _ (he i a ha)⟩

variable (𝒜 : ZMod 2 → Submodule k A) (ℬ : ZMod 2 → Submodule k B)
  (𝒞 : ZMod 2 → Submodule k C) (𝒟 : ZMod 2 → Submodule k D)
  [GradedAlgebra 𝒜] [GradedAlgebra ℬ] [GradedAlgebra 𝒞] [GradedAlgebra 𝒟]

variable {𝒜 ℬ} in
/-- The inverse of an isomorphism of graded algebras is one. -/
theorem Isomorphic.symm (h : Isomorphic 𝒜 ℬ) : Isomorphic ℬ 𝒜 := by
  obtain ⟨e, he⟩ := h
  exact ⟨e.symm, GradedTensorProduct.symm_mem 𝒜 ℬ e he⟩

variable {𝒜 ℬ 𝒞 𝒟} in
/-- Graded tensor products of isomorphic graded algebras are isomorphic. -/
theorem Isomorphic.tensor (h : Isomorphic 𝒜 𝒞) (h' : Isomorphic ℬ 𝒟) :
    Isomorphic (TenfoldWay.tensorGrading 𝒜 ℬ) (TenfoldWay.tensorGrading 𝒞 𝒟) := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  exact ⟨GradedTensorProduct.congr 𝒜 ℬ 𝒞 𝒟 e e' he he', fun _ _ hz =>
    GradedTensorProduct.congr_mem 𝒜 ℬ 𝒞 𝒟 e e' he he' hz⟩

end CommRing

section Field

variable {k : Type u} [Field k] {A : Type v} [Ring A] [Algebra k A]
  {B : Type w} [Ring B] [Algebra k B] {C : Type x} [Ring C] [Algebra k C]
  (𝒜 : ZMod 2 → Submodule k A) (ℬ : ZMod 2 → Submodule k B) (𝒞 : ZMod 2 → Submodule k C)
  [GradedAlgebra 𝒜] [GradedAlgebra ℬ] [GradedAlgebra 𝒞]

/-- The associator of the graded tensor product is an isomorphism of graded algebras. -/
theorem isomorphic_tensor_assoc :
    Isomorphic (TenfoldWay.tensorGrading (TenfoldWay.tensorGrading 𝒜 ℬ) 𝒞)
      (TenfoldWay.tensorGrading 𝒜 (TenfoldWay.tensorGrading ℬ 𝒞)) :=
  ⟨GradedTensorProduct.assoc 𝒜 ℬ 𝒞, fun _ _ hz => GradedTensorProduct.assoc_mem 𝒜 ℬ 𝒞 hz⟩

/-- The braiding of the graded tensor product is an isomorphism of graded algebras. -/
theorem isomorphic_tensor_comm :
    Isomorphic (TenfoldWay.tensorGrading 𝒜 ℬ) (TenfoldWay.tensorGrading ℬ 𝒜) :=
  ⟨GradedTensorProduct.comm 𝒜 ℬ, fun _ _ hz => GradedTensorProduct.comm_mem 𝒜 ℬ hz⟩

/-- The graded algebras `(𝒜 ⊗ ℬ) ⊗ 𝒞` and `(𝒜 ⊗ 𝒞) ⊗ ℬ` are isomorphic: the last two factors
of a graded tensor product can be exchanged. -/
theorem isomorphic_tensor_right_comm :
    Isomorphic (TenfoldWay.tensorGrading (TenfoldWay.tensorGrading 𝒜 ℬ) 𝒞)
      (TenfoldWay.tensorGrading (TenfoldWay.tensorGrading 𝒜 𝒞) ℬ) :=
  (isomorphic_tensor_assoc 𝒜 ℬ 𝒞).trans
    (((Isomorphic.refl 𝒜).tensor (isomorphic_tensor_comm ℬ 𝒞)).trans
      (isomorphic_tensor_assoc 𝒜 𝒞 ℬ).symm)

/-- The field `k`, in degree `0`, is isomorphic as a graded algebra to its copy `ULift k`. -/
theorem isomorphic_pureEven_ulift :
    Isomorphic (TenfoldWay.pureEvenGrading k k) (TenfoldWay.pureEvenGrading k (ULift.{w} k)) := by
  refine ⟨ULift.algEquiv.symm, fun i a ha => ?_⟩
  obtain rfl | rfl := (show ∀ l : ZMod 2, l = 0 ∨ l = 1 by decide) i
  · rw [TenfoldWay.pureEvenGrading, if_pos rfl]
    exact Submodule.mem_top
  · rw [TenfoldWay.pureEvenGrading, if_neg (by decide), Submodule.mem_bot] at ha
    rw [ha, map_zero]
    exact Submodule.zero_mem _

/-- The left unitor: the graded tensor product of the field in degree `0` with a graded algebra
is isomorphic to that algebra. -/
theorem isomorphic_pureEven_tensor :
    Isomorphic (TenfoldWay.tensorGrading (TenfoldWay.pureEvenGrading k k) 𝒜) 𝒜 :=
  ((isomorphic_pureEven_ulift.{u, u}).tensor (Isomorphic.refl 𝒜)).trans
    ⟨GradedTensorProduct.lid 𝒜, fun _ _ hz => GradedTensorProduct.lid_mem 𝒜 hz⟩

/-- The right unitor: the graded tensor product of a graded algebra with the field in degree `0`
is isomorphic to that algebra. -/
theorem isomorphic_tensor_pureEven :
    Isomorphic (TenfoldWay.tensorGrading 𝒜 (TenfoldWay.pureEvenGrading k k)) 𝒜 :=
  ((Isomorphic.refl 𝒜).tensor (isomorphic_pureEven_ulift.{u, u})).trans
    ⟨GradedTensorProduct.rid 𝒜, fun _ _ hz => GradedTensorProduct.rid_mem 𝒜 hz⟩

end Field

end GradedAlgebra

namespace BrauerWall

variable {k : Type u} [Field k]

section EndGrading

variable {V : Type u} [AddCommGroup V] [Module k V] (𝒱 : ZMod 2 → Submodule k V)

/-- The grading of the algebra of `k`-linear endomorphisms of a graded vector space `V`: the
endomorphisms of degree `i` carry each `𝒱 j` into `𝒱 (i + j)`. -/
def endGrading (i : ZMod 2) : Submodule k (Module.End k V) where
  carrier := {f | ∀ j, ∀ v ∈ 𝒱 j, f v ∈ 𝒱 (i + j)}
  add_mem' hf hg j v hv := add_mem (hf j v hv) (hg j v hv)
  zero_mem' _ _ _ := Submodule.zero_mem _
  smul_mem' r _ hf j v hv := Submodule.smul_mem _ r (hf j v hv)

/-- The identity has degree `0` and a composite has the sum of the degrees. -/
instance endGrading.gradedMonoid : SetLike.GradedMonoid (endGrading 𝒱) where
  one_mem j v hv := by rw [zero_add]; exact hv
  mul_mem d d' f g hf hg j v hv := by rw [add_assoc]; exact hf _ _ (hg j v hv)

variable [DirectSum.Decomposition 𝒱]

/-- The component of degree `j` of a vector, as an endomorphism of `V`. -/
noncomputable def componentEnd (j : ZMod 2) : Module.End k V :=
  (𝒱 j).subtype ∘ₗ DirectSum.component k (ZMod 2) (fun i => 𝒱 i) j ∘ₗ
    (DirectSum.decomposeLinearEquiv 𝒱).toLinearMap

/-- The component of degree `j` lies in `𝒱 j`. -/
theorem componentEnd_mem (j : ZMod 2) (v : V) : componentEnd 𝒱 j v ∈ 𝒱 j :=
  SetLike.coe_mem _

/-- The components of a vector of degree `i`: itself in degree `i` and `0` in the other. -/
theorem componentEnd_of_mem {i : ZMod 2} {v : V} (hv : v ∈ 𝒱 i) (j : ZMod 2) :
    componentEnd 𝒱 j v = if j = i then v else 0 := by
  change (DirectSum.decompose 𝒱 v j : V) = _
  split_ifs with h
  · subst h; exact DirectSum.decompose_of_mem_same 𝒱 hv
  · exact DirectSum.decompose_of_mem_ne 𝒱 hv (Ne.symm h)

/-- A vector is the sum of its even and its odd component. -/
theorem componentEnd_zero_add_one (v : V) : componentEnd 𝒱 0 v + componentEnd 𝒱 1 v = v := by
  have h : ∑ i : ZMod 2, (DirectSum.decompose 𝒱 v i : V) = v := by
    conv_rhs => rw [← (DirectSum.decompose 𝒱).symm_apply_apply v,
      ← DirectSum.sum_univ_of (DirectSum.decompose 𝒱 v)]
    rw [DirectSum.decompose_symm_sum]
    simp only [DirectSum.decompose_symm_of]
  exact (Fin.sum_univ_two (fun i : ZMod 2 => (DirectSum.decompose 𝒱 v i : V))).symm.trans h

/-- The even and the odd part of a graded vector space meet in `0`. -/
theorem eq_zero_of_mem_of_mem_add_one {j : ZMod 2} {v : V} (h : v ∈ 𝒱 j) (h' : v ∈ 𝒱 (1 + j)) :
    v = 0 := by
  rw [← DirectSum.decompose_of_mem_same 𝒱 h,
    DirectSum.decompose_of_mem_ne 𝒱 h' ((show ∀ j : ZMod 2, 1 + j ≠ j by decide) j)]

/-- The part of degree `i` of an endomorphism `f` of a graded vector space: it sends an even
vector `v` to the component of degree `i` of `f v`, and an odd one to that of degree `i + 1`. -/
noncomputable def endPart (i : ZMod 2) (f : Module.End k V) : Module.End k V :=
  componentEnd 𝒱 i * f * componentEnd 𝒱 0 + componentEnd 𝒱 (i + 1) * f * componentEnd 𝒱 1

/-- The part of degree `i` of an endomorphism has degree `i`. -/
theorem endPart_mem (i : ZMod 2) (f : Module.End k V) : endPart 𝒱 i f ∈ endGrading 𝒱 i := by
  intro j v hv
  simp only [endPart, LinearMap.add_apply, Module.End.mul_apply, componentEnd_of_mem 𝒱 hv]
  obtain rfl | rfl := (show ∀ l : ZMod 2, l = 0 ∨ l = 1 by decide) j
  · simpa using componentEnd_mem 𝒱 i (f v)
  · simpa using componentEnd_mem 𝒱 (i + 1) (f v)

/-- An endomorphism is the sum of its parts of degree `0` and `1`. -/
theorem endPart_zero_add_one (f : Module.End k V) : endPart 𝒱 0 f + endPart 𝒱 1 f = f := by
  ext v
  simp only [endPart, LinearMap.add_apply, Module.End.mul_apply, zero_add,
    show (1 : ZMod 2) + 1 = 0 from rfl]
  have h1 := componentEnd_zero_add_one 𝒱 v
  have h2 := componentEnd_zero_add_one 𝒱 (f (componentEnd 𝒱 0 v))
  have h3 := componentEnd_zero_add_one 𝒱 (f (componentEnd 𝒱 1 v))
  conv_rhs => rw [← h1, map_add, ← h2, ← h3]
  abel

/-- The endomorphisms of degree `0` and those of degree `1` are complementary. -/
theorem isInternal_endGrading : DirectSum.IsInternal (endGrading 𝒱) := by
  rw [DirectSum.isInternal_submodule_iff_isCompl (endGrading 𝒱) (i := 0) (j := 1) (by decide)
    (Set.ext fun x => ⟨fun _ => (show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide) x, fun _ => trivial⟩)]
  refine ⟨Submodule.disjoint_def.2 fun f h0 h1 => ?_,
    Submodule.codisjoint_iff_exists_add_eq.2 fun f =>
      ⟨endPart 𝒱 0 f, endPart 𝒱 1 f, endPart_mem 𝒱 0 f, endPart_mem 𝒱 1 f,
        endPart_zero_add_one 𝒱 f⟩⟩
  ext v
  have e0 : f (componentEnd 𝒱 0 v) = 0 :=
    eq_zero_of_mem_of_mem_add_one 𝒱 (j := 0) (by simpa using h0 0 _ (componentEnd_mem 𝒱 0 v))
      (by simpa using h1 0 _ (componentEnd_mem 𝒱 0 v))
  have e1 : f (componentEnd 𝒱 1 v) = 0 :=
    eq_zero_of_mem_of_mem_add_one 𝒱 (j := 1) (by simpa using h0 1 _ (componentEnd_mem 𝒱 1 v))
      (by simpa using h1 1 _ (componentEnd_mem 𝒱 1 v))
  rw [← componentEnd_zero_add_one 𝒱 v, map_add, e0, e1, add_zero, LinearMap.zero_apply]

/-- The endomorphism algebra of a graded vector space is a graded algebra. -/
noncomputable instance endGrading.gradedAlgebra : GradedAlgebra (endGrading 𝒱) :=
  { (inferInstance : SetLike.GradedMonoid (endGrading 𝒱)),
    (isInternal_endGrading 𝒱).chooseDecomposition with }

end EndGrading

/-- Two central simple superalgebras `A` and `B` are *equivalent* when, for some super vector
spaces `V` and `W` that are finite-dimensional and not zero, the graded tensor products
`A ⊗ End V` and `B ⊗ End W` are isomorphic as graded algebras. A super vector space is a vector
space `V` with an even part `𝒱 0` and an odd part `𝒱 1` of which it is the direct sum. -/
def IsEquivalent (A B : CentralSimpleSuperalgebra k) : Prop :=
  ∃ (V W : Type u) (_ : AddCommGroup V) (_ : Module k V) (_ : AddCommGroup W) (_ : Module k W)
    (𝒱 : ZMod 2 → Submodule k V) (𝒲 : ZMod 2 → Submodule k W)
    (_ : DirectSum.Decomposition 𝒱) (_ : DirectSum.Decomposition 𝒲),
    Module.Finite k V ∧ Nontrivial V ∧ Module.Finite k W ∧ Nontrivial W ∧
      GradedAlgebra.Isomorphic (TenfoldWay.tensorGrading A.grading (endGrading 𝒱))
        (TenfoldWay.tensorGrading B.grading (endGrading 𝒲))

/-- Two central simple superalgebras `A` and `B` are equivalent when `A ⊗ End V` and
`B ⊗ End W` are isomorphic as graded algebras for two super vector spaces `V` and `W` that are
finite-dimensional and not zero. -/
theorem IsEquivalent.intro {A B : CentralSimpleSuperalgebra k} {V W : Type u} [AddCommGroup V]
    [Module k V] [AddCommGroup W] [Module k W] (𝒱 : ZMod 2 → Submodule k V)
    (𝒲 : ZMod 2 → Submodule k W) [DirectSum.Decomposition 𝒱] [DirectSum.Decomposition 𝒲]
    [Module.Finite k V] [Nontrivial V] [Module.Finite k W] [Nontrivial W]
    (h : GradedAlgebra.Isomorphic (TenfoldWay.tensorGrading A.grading (endGrading 𝒱))
      (TenfoldWay.tensorGrading B.grading (endGrading 𝒲))) : IsEquivalent A B :=
  ⟨V, W, _, _, _, _, 𝒱, 𝒲, _, _, ‹_›, ‹_›, ‹_›, ‹_›, h⟩

section CentralSimple

variable {A : Type u} [Ring A] [Algebra k A] {𝒜 : ZMod 2 → Submodule k A} [GradedAlgebra 𝒜]
  {B : Type u} [Ring B] [Algebra k B] {ℬ : ZMod 2 → Submodule k B} [GradedAlgebra ℬ]

/-- The graded tensor product of two central simple superalgebras is central simple. -/
theorem IsCentralSimple.tensor (hA : IsCentralSimple 𝒜) (hB : IsCentralSimple ℬ) :
    IsCentralSimple (TenfoldWay.tensorGrading 𝒜 ℬ) := by
  have hc := GradedTensorProduct.hasTrivialSupercenter 𝒜 ℬ hA.hasTrivialSupercenter
    hB.hasTrivialSupercenter
  have := hA.finite
  have := hB.finite
  exact ⟨hc.1.nontrivial, Module.Finite.equiv (GradedTensorProduct.of k 𝒜 ℬ),
    GradedTensorProduct.eq_bot_or_eq_top_of_isHomogeneous 𝒜 ℬ hA.simple
      hA.hasTrivialSupercenter hB.simple, fun i z h1 h2 => hc.2 i z ⟨h1, h2⟩⟩

/-- The super-opposite of a central simple superalgebra is central simple. -/
theorem IsCentralSimple.superOpposite (hA : IsCentralSimple 𝒜) :
    IsCentralSimple (Algebra.SuperOpposite.grading 𝒜) := by
  have := hA.nontrivial
  have := hA.finite
  exact ⟨(Algebra.SuperOpposite.toSuperOpposite 𝒜).injective.nontrivial,
    Module.Finite.equiv (Algebra.SuperOpposite.toSuperOpposite 𝒜),
    Algebra.SuperOpposite.eq_bot_or_eq_top_of_isHomogeneous 𝒜 hA.simple,
    fun i z h1 h2 =>
      (Algebra.SuperOpposite.hasTrivialSupercenter 𝒜 hA.hasTrivialSupercenter).2 i z ⟨h1, h2⟩⟩

end CentralSimple

namespace CentralSimpleSuperalgebra

/-- The graded tensor product of two central simple superalgebras. -/
noncomputable def tensor (A B : CentralSimpleSuperalgebra k) : CentralSimpleSuperalgebra k where
  carrier := A.grading ᵍ⊗[k] B.grading
  grading := TenfoldWay.tensorGrading A.grading B.grading
  isCentralSimple := A.isCentralSimple.tensor B.isCentralSimple

/-- The super-opposite of a central simple superalgebra: the same graded vector space, with the
product `a * b = (-1) ^ (|a| |b|) • (b * a)` of homogeneous elements. -/
noncomputable def superOpposite (A : CentralSimpleSuperalgebra k) :
    CentralSimpleSuperalgebra k where
  carrier := Algebra.SuperOpposite A.grading
  grading := Algebra.SuperOpposite.grading A.grading
  isCentralSimple := A.isCentralSimple.superOpposite

end CentralSimpleSuperalgebra

/-- The endomorphisms of the field in degree `0` are the field in degree `0`. -/
theorem isomorphic_pureEven_endGrading :
    GradedAlgebra.Isomorphic (TenfoldWay.pureEvenGrading k k)
      (endGrading (TenfoldWay.pureEvenGrading k k)) := by
  refine ⟨AlgEquiv.ofBijective (Algebra.ofId k (Module.End k k))
    ⟨(algebraMap k (Module.End k k)).injective, fun f => ⟨f 1, LinearMap.ext_ring ?_⟩⟩,
    fun i a ha j v hv => ?_⟩
  · rw [Algebra.ofId_apply, Module.algebraMap_end_apply, smul_eq_mul, mul_one]
  · obtain rfl | rfl := (show ∀ l : ZMod 2, l = 0 ∨ l = 1 by decide) i
    · rw [zero_add]
      exact Submodule.smul_mem _ a hv
    · rw [TenfoldWay.pureEvenGrading, if_neg (by decide), Submodule.mem_bot] at ha
      rw [ha, map_zero]
      exact Submodule.zero_mem _

/-- A central simple superalgebra `A` is isomorphic to the endomorphisms of the graded vector
space `A` after the graded tensor product with its super-opposite. -/
theorem isomorphic_tensor_superOpposite_endGrading (A : CentralSimpleSuperalgebra k) :
    GradedAlgebra.Isomorphic
      (TenfoldWay.tensorGrading A.grading (Algebra.SuperOpposite.grading A.grading))
      (endGrading A.grading) :=
  haveI := A.isCentralSimple.nontrivial
  haveI := A.isCentralSimple.finite
  ⟨AlgEquiv.ofBijective (GradedTensorProduct.toEnd A.grading)
    (GradedTensorProduct.toEnd_bijective A.grading A.isCentralSimple.simple
      A.isCentralSimple.hasTrivialSupercenter),
    fun _ _ hz => GradedTensorProduct.toEnd_mem A.grading hz⟩

/-- Isomorphic central simple superalgebras are equivalent. -/
theorem IsEquivalent.of_isomorphic {A B : CentralSimpleSuperalgebra k}
    (h : GradedAlgebra.Isomorphic A.grading B.grading) : IsEquivalent A B :=
  .intro (TenfoldWay.pureEvenGrading k k) (TenfoldWay.pureEvenGrading k k)
    (h.tensor (GradedAlgebra.Isomorphic.refl _))

/-- A central simple superalgebra is equivalent to itself. -/
theorem IsEquivalent.refl (A : CentralSimpleSuperalgebra k) : IsEquivalent A A :=
  .of_isomorphic (GradedAlgebra.Isomorphic.refl _)

/-- The equivalence of central simple superalgebras is symmetric. -/
theorem IsEquivalent.symm {A B : CentralSimpleSuperalgebra k} (h : IsEquivalent A B) :
    IsEquivalent B A := by
  obtain ⟨V, W, _, _, _, _, 𝒱, 𝒲, _, _, _, _, _, _, h⟩ := h
  exact .intro 𝒲 𝒱 h.symm

/-- The graded tensor product with a fixed algebra on the right respects equivalence. -/
theorem IsEquivalent.tensor_right {A B : CentralSimpleSuperalgebra k} (h : IsEquivalent A B)
    (C : CentralSimpleSuperalgebra k) : IsEquivalent (A.tensor C) (B.tensor C) := by
  obtain ⟨V, W, _, _, _, _, 𝒱, 𝒲, _, _, _, _, _, _, h⟩ := h
  exact .intro 𝒱 𝒲 ((GradedAlgebra.isomorphic_tensor_right_comm _ _ _).trans
    ((h.tensor (GradedAlgebra.Isomorphic.refl C.grading)).trans
      (GradedAlgebra.isomorphic_tensor_right_comm _ _ _)))

/-- The graded tensor product with a fixed algebra on the left respects equivalence. -/
theorem IsEquivalent.tensor_left (C : CentralSimpleSuperalgebra k)
    {A B : CentralSimpleSuperalgebra k} (h : IsEquivalent A B) :
    IsEquivalent (C.tensor A) (C.tensor B) := by
  obtain ⟨V, W, _, _, _, _, 𝒱, 𝒲, _, _, _, _, _, _, h⟩ := h
  exact .intro 𝒱 𝒲 ((GradedAlgebra.isomorphic_tensor_assoc _ _ _).trans
    (((GradedAlgebra.Isomorphic.refl C.grading).tensor h).trans
      (GradedAlgebra.isomorphic_tensor_assoc _ _ _).symm))

/-- The graded tensor product of a central simple superalgebra with its super-opposite is
equivalent to the field: it is the algebra of endomorphisms of a graded vector space. -/
theorem isEquivalent_tensor_superOpposite (A : CentralSimpleSuperalgebra k) :
    IsEquivalent (A.tensor A.superOpposite) (CentralSimpleSuperalgebra.unit k) :=
  haveI := A.isCentralSimple.nontrivial
  haveI := A.isCentralSimple.finite
  .intro (TenfoldWay.pureEvenGrading k k) A.grading
    (((isomorphic_tensor_superOpposite_endGrading A).tensor
      isomorphic_pureEven_endGrading.symm).trans
      ((GradedAlgebra.isomorphic_tensor_pureEven (endGrading A.grading)).trans
        (GradedAlgebra.isomorphic_pureEven_tensor (endGrading A.grading)).symm))

end BrauerWall

open BrauerWall in
/-- The classes of central simple superalgebras over `k` for the relation generated by
`BrauerWall.IsEquivalent`. -/
def BrauerWallGroup (k : Type u) [Field k] : Type (u + 1) :=
  Quot (IsEquivalent (k := k))

namespace BrauerWallGroup

open BrauerWall

variable {k : Type u} [Field k]

/-- The class of a central simple superalgebra. -/
def mk (A : CentralSimpleSuperalgebra k) : BrauerWallGroup k :=
  Quot.mk _ A

/-- Equivalent central simple superalgebras have the same class. -/
theorem mk_eq_mk {A B : CentralSimpleSuperalgebra k} (h : IsEquivalent A B) : mk A = mk B :=
  Quot.sound h

/-- Every class is the class of a central simple superalgebra. -/
theorem mk_surjective : Function.Surjective (mk (k := k)) :=
  Quot.mk_surjective

/-- The product of classes: the class of the graded tensor product. -/
noncomputable def mul : BrauerWallGroup k → BrauerWallGroup k → BrauerWallGroup k :=
  Quot.map₂ CentralSimpleSuperalgebra.tensor (fun C _ _ h => h.tensor_left C)
    (fun _ _ C h => h.tensor_right C)

/-- The product of classes is commutative. -/
theorem mul_comm' (x y : BrauerWallGroup k) : mul x y = mul y x := by
  obtain ⟨A, rfl⟩ := mk_surjective x
  obtain ⟨B, rfl⟩ := mk_surjective y
  exact mk_eq_mk (.of_isomorphic (GradedAlgebra.isomorphic_tensor_comm _ _))

/-- The product of classes is associative. -/
theorem mul_assoc' (x y z : BrauerWallGroup k) : mul (mul x y) z = mul x (mul y z) := by
  obtain ⟨A, rfl⟩ := mk_surjective x
  obtain ⟨B, rfl⟩ := mk_surjective y
  obtain ⟨C, rfl⟩ := mk_surjective z
  exact mk_eq_mk (.of_isomorphic (GradedAlgebra.isomorphic_tensor_assoc _ _ _))

/-- The class of the field is a left identity. -/
theorem mk_unit_mul (x : BrauerWallGroup k) :
    mul (mk (CentralSimpleSuperalgebra.unit k)) x = x := by
  obtain ⟨A, rfl⟩ := mk_surjective x
  exact mk_eq_mk (.of_isomorphic (GradedAlgebra.isomorphic_pureEven_tensor _))

/-- The product of the class of the super-opposite of `A` with the class of `A` is the class of
the field. -/
theorem mk_superOpposite_mul_mk (A : CentralSimpleSuperalgebra k) :
    mul (mk A.superOpposite) (mk A) = mk (CentralSimpleSuperalgebra.unit k) :=
  (mul_comm' _ _).trans (mk_eq_mk (isEquivalent_tensor_superOpposite A))

/-- The super-opposites of equivalent central simple superalgebras have the same class. -/
theorem mk_superOpposite_eq {A B : CentralSimpleSuperalgebra k} (h : IsEquivalent A B) :
    mk A.superOpposite = mk B.superOpposite := by
  have hA := mk_superOpposite_mul_mk A
  have hB := mk_superOpposite_mul_mk B
  rw [mk_eq_mk h] at hA
  calc mk A.superOpposite
      = mul (mk (CentralSimpleSuperalgebra.unit k)) (mk A.superOpposite) := (mk_unit_mul _).symm
    _ = mul (mul (mk B.superOpposite) (mk B)) (mk A.superOpposite) := by rw [hB]
    _ = mul (mk B.superOpposite) (mul (mk B) (mk A.superOpposite)) := mul_assoc' _ _ _
    _ = mul (mk B.superOpposite) (mk (CentralSimpleSuperalgebra.unit k)) := by
      rw [mul_comm' (mk B), hA]
    _ = mk B.superOpposite := by rw [mul_comm', mk_unit_mul]

/-- The *Brauer–Wall group* (super Brauer group) of the field `k`: the classes of central simple
superalgebras over `k`, where `A` and `B` have the same class when `A ⊗ End V` and `B ⊗ End W`
are isomorphic graded algebras for some super vector spaces `V`, `W` that are finite-dimensional
and not zero. The product of the classes of `A` and `B` is the class of the graded tensor
product, the identity is the class of `k` in degree `0`, and the inverse of the class of `A` is
the class of its super-opposite.

See more: johnson-freyd-classification-topological-orders p.22
Convention: the source takes `k` of characteristic different from `2`; the same definitions are
used for every field. -/
noncomputable instance commGroup : CommGroup (BrauerWallGroup k) where
  mul := mul
  mul_assoc := mul_assoc'
  one := mk (CentralSimpleSuperalgebra.unit k)
  one_mul := mk_unit_mul
  mul_one x := (mul_comm' x _).trans (mk_unit_mul x)
  inv := Quot.lift (fun A => mk A.superOpposite) fun _ _ h => mk_superOpposite_eq h
  inv_mul_cancel x := by
    obtain ⟨A, rfl⟩ := mk_surjective x
    exact mk_superOpposite_mul_mk A
  mul_comm := mul_comm'

/-- The product of two classes is the class of the graded tensor product. -/
theorem mk_mul_mk (A B : CentralSimpleSuperalgebra k) : mk A * mk B = mk (A.tensor B) :=
  rfl

/-- The identity is the class of the field in degree `0`. -/
theorem one_def : (1 : BrauerWallGroup k) = mk (CentralSimpleSuperalgebra.unit k) :=
  rfl

/-- The inverse of the class of `A` is the class of the super-opposite of `A`. -/
theorem inv_mk (A : CentralSimpleSuperalgebra k) : (mk A)⁻¹ = mk A.superOpposite :=
  rfl

end BrauerWallGroup
