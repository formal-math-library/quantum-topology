import Canon.KLR.BraidingBimodule.Sanity
import Canon.KLR.BraidingFunctor
import Canon.Lemmas.KLR.LineRealization
import Canon.Lemmas.KLR.OneStrandDegrees
import Mathlib.Algebra.Homology.SingleHomology

/-!
# Tests for the braiding functor

The crossing of two red strands labelled `λ` and `λ'` has degree `-⟨λ, λ'⟩` in `B_w`. On a
bounded above complex of projective modules the braiding functor is the tensor product taken
termwise, so it sends a projective module placed in homological degree `n` to a complex whose
cohomology in degree `n` is that module tensored with `B_w`; for a free module with a generator
of degree `z` this is not zero, and it has the element `1 ⊗ (crossing)` in degree
`z - ⟨λ, λ'⟩` alone. The tensor product is over `T^λ`: the free module of rank one
goes to `B_w` itself, with its action and with degrees moved by `z`. For `A₁` and two fundamental weights this degree is `z - 1/2`. In the
graded modules over `T^λ` a dot raises the degree by `⟨α_i, α_i⟩`, from a complex degree.
-/

namespace KLR.BraidingFunctorSanity

open CategoryTheory WStendhalExamples RightGradedModuleCat
open KLRAlgebra (lo hi)

universe u v

attribute [local instance] HasDerivedCategory.standard

variable {I : Type u} {k : Type v} [Field k] {C : QuantumGroup.CartanDatum I} [Fintype I]
  {E : Type*} [AddCommGroup E] [Module ℂ E] {Rz : QuantumGroup.Realization C E}
  (B : Rz.InvariantForm) (Q : I → I → MvPolynomial (Fin 2) k)
  [Fact (KLRAlgebra.IsHomogeneous C.pairing Q)]

/-- The left derived functor of the tensor product with the bimodule of one block. -/
noncomputable abbrev blockFunctor {l : ℕ} (lam : Fin l → I → ℕ) (μ : RedWeights Rz lam)
    (w : Equiv.Perm (Fin l)) (ν : Multiset I) :
    DerivedCategory.Minus (ComplexGradedModules C Q lam ν) ⥤
      DerivedCategory.Minus (ComplexGradedModules C Q (lam ∘ ⇑w⁻¹) ν) :=
  (BraidingBimodule.gradedBimodule B Q lam μ w ν).tensor.leftDerivedMinus

/-! ### The degree of a crossing -/

/-- The crossing of two red strands with a black strand on their right, in `B_w`. -/
noncomputable def crossing (lam : Fin 2 → I → ℕ) (i : I) :
    BraidingBimodule Q lam (Equiv.swap 0 1) ({i} : Multiset I) :=
  BraidingBimodule.mk Q lam (Equiv.swap 0 1) ({i} : Multiset I)
    (BraidingBimoduleSanity.cls Q lam (Equiv.swap 0 1) (last lam i)
      [WStendhalDiagram.redCross (0 : Fin 1) (last lam i)] (last lam i))

/-- The crossing has degree `-⟨λ, λ'⟩`. -/
theorem crossing_mem (lam : Fin 2 → I → ℕ) (μ : RedWeights Rz lam) (i : I) :
    crossing Q lam i ∈ (BraidingBimodule.gradedBimodule B Q lam μ (Equiv.swap 0 1)
      ({i} : Multiset I)).deg (-B.form (μ.1 0) (μ.1 1)) := by
  have h := BraidingBimodule.mk_toSpan_mem_deg (C := C) (pair := weightPairing B μ) (Q := Q)
    (w := Equiv.swap 0 1) (last lam i, [WStendhalDiagram.redCross (0 : Fin 1) (last lam i)],
      last lam i)
  simp only [WStendhalDiagram.stackDegree, add_zero] at h
  exact h

/-- For positive weights the crossing is not zero. -/
theorem crossing_ne_zero (lam : Fin 2 → I → ℕ) (i : I) (hlam : ∀ m, 0 < lam m i) :
    crossing Q lam i ≠ 0 :=
  BraidingBimoduleSanity.mk_redCross_ne Q lam i hlam

/-- It has no other degree. -/
theorem crossing_not_mem (lam : Fin 2 → I → ℕ) (μ : RedWeights Rz lam) (i : I) (hlam : ∀ m, 0 < lam m i) (z : ℂ)
    (hz : z ≠ -B.form (μ.1 0) (μ.1 1)) :
    crossing Q lam i ∉ (BraidingBimodule.gradedBimodule B Q lam μ (Equiv.swap 0 1)
      ({i} : Multiset I)).deg z := fun h =>
  hz (Finsupp.single_left_injective (crossing_ne_zero Q lam i hlam)
    ((BraidingBimodule.components_of_mem h).symm.trans
      (BraidingBimodule.components_of_mem (crossing_mem B Q lam μ i))))

/-! ### The two actions -/

open scoped TensorProduct in
/-- The actions of `T^λ` and `T^{w·λ}` on the graded bimodule are those of `B_w`. -/
theorem actions_eq {l : ℕ} (lam : Fin l → I → ℕ) (μ : RedWeights Rz lam) (w : Equiv.Perm (Fin l)) (ν : Multiset I)
    (a : StendhalAlgebra Q lam ν) (b : StendhalAlgebra Q (lam ∘ ⇑w⁻¹) ν)
    (m : (BraidingBimodule.gradedBimodule B Q lam μ w ν).carrier) :
    TensorProductAlgebra.mk Q lam a • m =
        (show BraidingBimodule Q lam w ν from
          (a ⊗ₜ[k] (1 : (StendhalAlgebra Q (lam ∘ ⇑w⁻¹) ν)ᵐᵒᵖ)) •
            (show BraidingBimodule Q lam w ν from m)) ∧
      MulOpposite.op (TensorProductAlgebra.mk Q (lam ∘ ⇑w⁻¹) b) • m =
        (show BraidingBimodule Q lam w ν from
          ((1 : StendhalAlgebra Q lam ν) ⊗ₜ[k] MulOpposite.op b) •
            (show BraidingBimodule Q lam w ν from m)) :=
  ⟨BraidingBimodule.mk_smul_eq a m, BraidingBimodule.op_mk_smul_eq b m⟩

/-! ### Projective modules -/

section Projective

variable {l : ℕ} (lam : Fin l → I → ℕ) (μ : RedWeights Rz lam) (w : Equiv.Perm (Fin l))
  (ν : Multiset I)

/-- On a bounded above complex of projective modules the functor is the tensor product taken
termwise. -/
theorem obj_iso (X : DerivedCategory.Minus (ComplexGradedModules C Q lam ν))
    (K : CochainComplex (ComplexGradedModules C Q lam ν) ℤ) (n : ℤ) [K.IsStrictlyLE n]
    [∀ i, Projective (K.X i)] (e : DerivedCategory.Q.obj K ≅ X.obj) :
    Nonempty (((blockFunctor B Q lam μ w ν).obj X).obj ≅ DerivedCategory.Q.obj
      (((BraidingBimodule.gradedBimodule B Q lam μ w ν).tensor.mapHomologicalComplex _).obj
        K)) :=
  have := CochainComplex.isKProjective_of_projective K n
  ⟨Functor.leftDerivedMinusIso _ X K e⟩

variable (C) in
/-- A module placed in homological degree `n`. -/
noncomputable def placed (M : ComplexGradedModules C Q lam ν) (n : ℤ) :
    DerivedCategory.Minus (ComplexGradedModules C Q lam ν) :=
  ⟨(DerivedCategory.singleFunctor _ n).obj M, n, inferInstanceAs
    (((DerivedCategory.singleFunctor _ n).obj M).IsLE n)⟩

/-- A projective module placed in degree `n` goes to a complex with cohomology `M ⊗ B_w` in
degree `n`. -/
theorem homology_placed (M : ComplexGradedModules C Q lam ν) [Projective M] (n : ℤ) :
    Nonempty ((DerivedCategory.homologyFunctor _ n).obj
        ((blockFunctor B Q lam μ w ν).obj (placed C Q lam ν M n)).obj ≅
      (BraidingBimodule.gradedBimodule B Q lam μ w ν).tensor.obj M) := by
  let K : CochainComplex (ComplexGradedModules C Q lam ν) ℤ :=
    (CochainComplex.singleFunctor _ n).obj M
  have hK : ∀ i, Projective (K.X i) := fun i => by
    by_cases h : i = n
    · subst h
      exact Projective.of_iso (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) i M).symm
        inferInstance
    · exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) n M i h).projective
  obtain ⟨e⟩ := obj_iso B Q lam μ w ν (placed C Q lam ν M n) K n
    ((DerivedCategory.singleFunctorIsoCompQ _ n).app M).symm
  exact ⟨(DerivedCategory.homologyFunctor _ n).mapIso e ≪≫
    (DerivedCategory.homologyFunctorFactors _ n).app _ ≪≫
    HomologicalComplex.homologyMapIso ((HomologicalComplex.singleMapHomologicalComplex
      (BraidingBimodule.gradedBimodule B Q lam μ w ν).tensor (ComplexShape.up ℤ) n).app M) n ≪≫
    HomologicalComplex.singleObjHomologySelfIso _ n _⟩

variable (C) in
/-- The free module of rank one with its generator in degree `z`. -/
noncomputable def regularModule (z : ℂ) : ComplexGradedModules C Q lam ν :=
  free (X := PUnit) fun _ => z

/-- An element of `B_w` tensored with the generator of the free module of rank one. -/
noncomputable def atGenerator (z : ℂ) :
    BraidingBimodule Q lam w ν →+
      (BraidingBimodule.gradedBimodule B Q lam μ w ν).tensor.obj (regularModule C Q lam ν z) :=
  GradedBimodule.tmulHom
    (Finsupp.single PUnit.unit (1 : TensorProductAlgebra Q lam ν) : regularModule C Q lam ν z)

/-- The tensor product is taken over `T^λ`: the free module of rank one goes to `B_w` itself. -/
theorem atGenerator_bijective (z : ℂ) :
    Function.Bijective (atGenerator B Q lam μ w ν z) := by
  let ev : (PUnit →₀ TensorProductAlgebra Q lam ν) →+
      BraidingBimodule Q lam w ν →+ BraidingBimodule Q lam w ν :=
    AddMonoidHom.mk' (fun v => DistribSMul.toAddMonoidHom _ (v PUnit.unit))
      fun v v' => AddMonoidHom.ext fun p => add_smul (v PUnit.unit) (v' PUnit.unit) p
  let φ : BalancedTensorProduct (TensorProductAlgebra Q lam ν) (regularModule C Q lam ν z)
      (BraidingBimodule Q lam w ν) →+ BraidingBimodule Q lam w ν :=
    BalancedTensorProduct.lift ev
      fun (v : PUnit →₀ TensorProductAlgebra Q lam ν) a p =>
        BraidingBimodule.top_mul_smul (v PUnit.unit) a p
  have inv : ∀ p, φ (atGenerator B Q lam μ w ν z p) = p := fun p => by
    have e : φ (atGenerator B Q lam μ w ν z p) =
        (Finsupp.single PUnit.unit (1 : TensorProductAlgebra Q lam ν)) PUnit.unit • p := rfl
    rw [e, Finsupp.single_eq_same, one_smul]
  refine ⟨Function.LeftInverse.injective inv, fun x => ⟨φ x, ?_⟩⟩
  refine DFunLike.congr_fun (GradedBimodule.balanced_ext
    (f := (atGenerator B Q lam μ w ν z).comp φ) (g := AddMonoidHom.id _) fun v p => ?_) x
  let coeff : TensorProductAlgebra Q lam ν := DFunLike.coe (F := PUnit →₀ _) v PUnit.unit
  show GradedBimodule.tmulHom _ (coeff • p) = GradedBimodule.tmulHom v p
  refine ((GradedBimodule.tmulHom_smul (Finsupp.single PUnit.unit
    (1 : TensorProductAlgebra Q lam ν) : regularModule C Q lam ν z) coeff p).symm).trans ?_
  refine congrArg (fun u => GradedBimodule.tmulHom u p) ?_
  show MulOpposite.op coeff •
    (Finsupp.single PUnit.unit (1 : TensorProductAlgebra Q lam ν)) = v
  rw [Finsupp.smul_single, op_smul_eq_mul, one_mul]
  exact (Finsupp.unique_single (α := PUnit) v).symm

/-- That identification moves the degree by `z`. -/
theorem atGenerator_mem (z : ℂ) {y : ℂ} {p : BraidingBimodule Q lam w ν}
    (hp : p ∈ (BraidingBimodule.gradedBimodule B Q lam μ w ν).deg y) :
    atGenerator B Q lam μ w ν z p ∈ ((BraidingBimodule.gradedBimodule B Q lam μ w
      ν).tensor.obj (regularModule C Q lam ν z)).deg (z + y) :=
  AddSubgroup.subset_closure ⟨z, y, _,
    AddSubgroup.subset_closure ⟨PUnit.unit, 0, 1, SetLike.GradedOne.one_mem, by simp, rfl⟩,
    p, hp, rfl, rfl⟩

/-- It commutes with the actions of `T^{w·λ}`. -/
theorem atGenerator_smul (z : ℂ) (b : (TensorProductAlgebra Q (lam ∘ ⇑w⁻¹) ν)ᵐᵒᵖ)
    (p : (BraidingBimodule.gradedBimodule B Q lam μ w ν).carrier) :
    atGenerator B Q lam μ w ν z (b • p :) = b • atGenerator B Q lam μ w ν z p :=
  rfl

/-- `B_w` sends the algebra placed in degree `n` to `B_w` placed in degree `n`. -/
theorem homology_regular (z : ℂ) (n : ℤ) :
    Nonempty ((DerivedCategory.homologyFunctor _ n).obj ((blockFunctor B Q lam μ w ν).obj
        (placed C Q lam ν (regularModule C Q lam ν z) n)).obj ≅
      (BraidingBimodule.gradedBimodule B Q lam μ w ν).tensor.obj
        (regularModule C Q lam ν z)) :=
  have : Projective (regularModule C Q lam ν z) :=
    inferInstanceAs (Projective (free (X := PUnit) fun _ => z))
  homology_placed B Q lam μ w ν (regularModule C Q lam ν z) n

end Projective

/-! ### The free module with one generator -/

section Free

variable (lam : Fin 2 → I → ℕ) (μ : RedWeights Rz lam) (i : I) (z : ℂ)

variable (C) in
/-- The free module on a generator of degree `z`. -/
noncomputable def freeOne : ComplexGradedModules C Q lam ({i} : Multiset I) :=
  free (X := PUnit) fun _ => z

instance : Projective (freeOne C Q lam i z) :=
  inferInstanceAs (Projective (free (X := PUnit) fun _ => z))

variable (C) in
/-- The generator of the free module. -/
noncomputable def generator : freeOne C Q lam i z :=
  Finsupp.single PUnit.unit (1 : TensorProductAlgebra Q lam ({i} : Multiset I))

variable (C) in
/-- The generator has degree `z`. -/
theorem generator_mem : generator C Q lam i z ∈ (freeOne C Q lam i z).deg z :=
  AddSubgroup.subset_closure ⟨PUnit.unit, 0, 1, SetLike.GradedOne.one_mem, by simp, rfl⟩

/-- The generator tensored with the crossing. -/
noncomputable def element :
    (BraidingBimodule.gradedBimodule B Q lam μ (Equiv.swap 0 1)
      ({i} : Multiset I)).tensor.obj (freeOne C Q lam i z) :=
  GradedBimodule.tmulHom (generator C Q lam i z) (crossing Q lam i)

/-- It has degree `z - ⟨λ, λ'⟩`. -/
theorem element_mem :
    element B Q lam μ i z ∈ ((BraidingBimodule.gradedBimodule B Q lam μ (Equiv.swap 0 1)
      ({i} : Multiset I)).tensor.obj (freeOne C Q lam i z)).deg
        (z - B.form (μ.1 0) (μ.1 1)) :=
  AddSubgroup.subset_closure ⟨z, _, _, generator_mem C Q lam i z, _,
    crossing_mem B Q lam μ i, (sub_eq_add_neg _ _).symm, rfl⟩

/-- It is not zero: the product with the coefficient of the generator sends it to the
crossing. -/
theorem element_ne_zero (hlam : ∀ m, 0 < lam m i) : element B Q lam μ i z ≠ 0 := by
  let ev : (PUnit →₀ TensorProductAlgebra Q lam ({i} : Multiset I)) →+
      BraidingBimodule Q lam (Equiv.swap 0 1) ({i} : Multiset I) →+
        BraidingBimodule Q lam (Equiv.swap 0 1) ({i} : Multiset I) :=
    AddMonoidHom.mk' (fun v => DistribSMul.toAddMonoidHom _ (v PUnit.unit))
      fun v v' => AddMonoidHom.ext fun p => add_smul (v PUnit.unit) (v' PUnit.unit) p
  intro h
  refine crossing_ne_zero Q lam i hlam ?_
  let φ : BalancedTensorProduct (TensorProductAlgebra Q lam ({i} : Multiset I))
      (freeOne C Q lam i z) (BraidingBimodule Q lam (Equiv.swap 0 1) ({i} : Multiset I)) →+ _ :=
    BalancedTensorProduct.lift ev
      fun (v : PUnit →₀ TensorProductAlgebra Q lam ({i} : Multiset I)) a p =>
        BraidingBimodule.top_mul_smul (v PUnit.unit) a p
  have h' : φ (element B Q lam μ i z) = φ 0 := congrArg φ h
  rw [map_zero] at h'
  have e : φ (element B Q lam μ i z) =
      (Finsupp.single PUnit.unit (1 : TensorProductAlgebra Q lam ({i} : Multiset I)))
        PUnit.unit • crossing Q lam i := rfl
  rwa [e, Finsupp.single_eq_same, one_smul] at h'

/-- No other degree contains it. -/
theorem element_not_mem (hlam : ∀ m, 0 < lam m i) {z' : ℂ}
    (hz : z' ≠ z - B.form (μ.1 0) (μ.1 1)) :
    element B Q lam μ i z ∉ ((BraidingBimodule.gradedBimodule B Q lam μ (Equiv.swap 0 1)
      ({i} : Multiset I)).tensor.obj (freeOne C Q lam i z)).deg z' := fun h => by
  let T := (BraidingBimodule.gradedBimodule B Q lam μ (Equiv.swap 0 1)
    ({i} : Multiset I)).tensor.obj (freeOne C Q lam i z)
  refine element_ne_zero B Q lam μ i z hlam ?_
  rw [← T.proj_of_mem h, T.proj_of_mem_ne (element_mem B Q lam μ i z) hz.symm]

/-- The image of the free module placed in degree `n` is not zero in that degree. -/
theorem not_isZero_homology_free (hlam : ∀ m, 0 < lam m i) (n : ℤ) :
    ¬ Limits.IsZero ((DerivedCategory.homologyFunctor _ n).obj
      ((blockFunctor B Q lam μ (Equiv.swap 0 1) ({i} : Multiset I)).obj
        (placed C Q lam ({i} : Multiset I) (freeOne C Q lam i z) n)).obj) := by
  intro h
  obtain ⟨e⟩ := homology_placed B Q lam μ (Equiv.swap 0 1) ({i} : Multiset I)
    (freeOne C Q lam i z) n
  have h0 := (h.of_iso e.symm).eq_of_src (𝟙 _) 0
  exact element_ne_zero B Q lam μ i z hlam
    (congrArg (fun f => f.1 (element B Q lam μ i z)) h0)

end Free

/-! ### All blocks at once -/

section AllBlocks

variable {l : ℕ} (lam : Fin l → I → ℕ) (μ : RedWeights Rz lam) (w : Equiv.Perm (Fin l))

/-- On a bounded above complex of projective modules over all of `T^λ` the braiding functor is
the tensor product taken termwise. -/
theorem braidingFunctor_obj_iso
    (X : DerivedCategory.Minus (AllGradedModules C Q lam))
    (K : CochainComplex (AllGradedModules C Q lam) ℤ) (n : ℤ) [K.IsStrictlyLE n]
    [∀ i, Projective (K.X i)] (e : DerivedCategory.Q.obj K ≅ X.obj) :
    Nonempty (((braidingFunctor B Q lam μ w).obj X).obj ≅ DerivedCategory.Q.obj
      (((BraidingBimodule.tensorAll B Q lam μ w).mapHomologicalComplex _).obj K)) :=
  have := CochainComplex.isKProjective_of_projective K n
  ⟨Functor.leftDerivedMinusIso _ X K e⟩

variable (C) in
/-- A module over all of `T^λ` placed in homological degree `n`. -/
noncomputable def placedFamily (M : AllGradedModules C Q lam) (n : ℤ) :
    DerivedCategory.Minus (AllGradedModules C Q lam) :=
  ⟨(DerivedCategory.singleFunctor _ n).obj M, n, inferInstanceAs
    (((DerivedCategory.singleFunctor _ n).obj M).IsLE n)⟩

/-- On a projective module over all of `T^λ` the functor is block by block the functor of each
block. -/
theorem braidingFunctor_block (M : AllGradedModules C Q lam)
    [∀ ν, Projective (M ν)] (n : ℤ) (ν : Multiset I) :
    Nonempty (((DerivedCategory.homologyFunctor _ n).obj
        ((braidingFunctor B Q lam μ w).obj (placedFamily C Q lam M n)).obj) ν ≅
      (DerivedCategory.homologyFunctor _ n).obj
        ((blockFunctor B Q lam μ w ν).obj (placed C Q lam ν (M ν) n)).obj) := by
  have : Projective M :=
    CategoryTheory.PiAbelian.projective (C := fun ν => ComplexGradedModules C Q lam ν) M
  let K : CochainComplex (AllGradedModules C Q lam) ℤ :=
    (CochainComplex.singleFunctor _ n).obj M
  have hK : ∀ i, Projective (K.X i) := fun i => by
    by_cases h : i = n
    · subst h
      exact Projective.of_iso (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) i M).symm
        inferInstance
    · exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) n M i h).projective
  obtain ⟨e⟩ := braidingFunctor_obj_iso B Q lam μ w (placedFamily C Q lam M n) K n
    ((DerivedCategory.singleFunctorIsoCompQ _ n).app M).symm
  obtain ⟨e'⟩ := homology_placed B Q lam μ w ν (M ν) n
  let e₁ := ((DerivedCategory.homologyFunctor _ n).mapIso e ≪≫
    (DerivedCategory.homologyFunctorFactors _ n).app _ ≪≫
    HomologicalComplex.homologyMapIso ((HomologicalComplex.singleMapHomologicalComplex
      (BraidingBimodule.tensorAll B Q lam μ w)
      (ComplexShape.up ℤ) n).app M) n ≪≫
    HomologicalComplex.singleObjHomologySelfIso _ n _)
  exact ⟨Pi.isoApp (C := fun ν : Multiset I => ComplexGradedModules C Q (lam ∘ ⇑w⁻¹) ν) e₁ ν ≪≫
    e'.symm⟩

variable (C) in
/-- The free module over all of `T^λ` with one generator of degree `z` in each block. -/
noncomputable def freeFamily (z : ℂ) : AllGradedModules C Q lam :=
  fun _ => free (X := PUnit) fun _ => z

instance (z : ℂ) (ν : Multiset I) : Projective (freeFamily C Q lam z ν) :=
  inferInstanceAs (Projective (free (X := PUnit) fun _ => z))

end AllBlocks

/-- The image of the free module over all of `T^λ` placed in degree `n` is not zero in that
degree. -/
theorem not_isZero_homology_family (lam : Fin 2 → I → ℕ) (μ : RedWeights Rz lam) (i : I) (z : ℂ)
    (hlam : ∀ m, 0 < lam m i) (n : ℤ) :
    ¬ Limits.IsZero (((DerivedCategory.homologyFunctor _ n).obj
      ((braidingFunctor B Q lam μ (Equiv.swap 0 1)).obj
        (placedFamily C Q lam (freeFamily C Q lam z) n)).obj) ({i} : Multiset I)) := fun h => by
  obtain ⟨e⟩ := braidingFunctor_block B Q lam μ (Equiv.swap 0 1) (freeFamily C Q lam z) n {i}
  exact not_isZero_homology_free B Q lam μ i z hlam n (h.of_iso e.symm)

/-! ### The category of graded modules -/

omit [Fintype I] in
/-- A dot on a strand labelled `i` takes a generator of any complex degree `z` to a nonzero
element of degree `z + 2 d_i`. -/
theorem dot_mem (lam : Fin 1 → I → ℕ) (i : I) (z : ℂ) (hlam : 1 < lam 0 i) :
    ∃ (M : ComplexGradedModules C Q lam ({i} : Multiset I)) (m : M), m ∈ M.deg z ∧
      MulOpposite.op (TensorProductAlgebra.oneDot Q lam i) • m ∈ M.deg (z + 2 * (C.d i : ℂ)) ∧
      MulOpposite.op (TensorProductAlgebra.oneDot Q lam i) • m ≠ 0 := by
  let M : ComplexGradedModules C Q lam ({i} : Multiset I) := free (X := PUnit) fun _ => z
  let m : M := (Finsupp.single PUnit.unit (1 : TensorProductAlgebra Q lam ({i} : Multiset I)) :
    PUnit →₀ TensorProductAlgebra Q lam ({i} : Multiset I))
  have hm : m ∈ M.deg z :=
    AddSubgroup.subset_closure ⟨PUnit.unit, 0, 1, SetLike.GradedOne.one_mem, by simp, rfl⟩
  have hd : TensorProductAlgebra.oneDot Q lam i ∈ TensorProductAlgebra.grading C.pairing
      (fun j => (C.d j : ℤ)) Q lam ({i} : Multiset I) (2 * (C.d i : ℤ)) := by
    simpa using TensorProductAlgebra.oneDot_pow_mem_grading Q lam i C.pairing
      (fun j => (C.d j : ℤ)) 1
  refine ⟨M, m, hm, by simpa using M.smul_mem hd hm, fun h => ?_⟩
  have h' : MulOpposite.op (TensorProductAlgebra.oneDot Q lam i) •
      (Finsupp.single PUnit.unit (1 : TensorProductAlgebra Q lam ({i} : Multiset I)) :
        PUnit.{max u v + 1} →₀ TensorProductAlgebra Q lam ({i} : Multiset I)) = 0 := h
  rw [Finsupp.smul_single, Finsupp.single_eq_zero, op_smul_eq_mul, one_mul] at h'
  exact TensorProductAlgebra.oneDot_pow_ne_zero Q lam i hlam (by rwa [pow_one])

/-! ### An example -/

open QuantumGroup LineRealization

instance : Fact (KLRAlgebra.IsHomogeneous (CartanDatum.typeA 1).pairing
    (0 : Fin 1 → Fin 1 → MvPolynomial (Fin 2) ℚ)) :=
  ⟨fun i j h => absurd (Subsingleton.elim i j) h⟩

/-- Two red strands with the fundamental weight of `A₁`. -/
noncomputable def fundamental : RedWeights line (fun (_ : Fin 2) _ => 1) :=
  ⟨fun _ => LinearMap.proj 0, fun _ i => proj_coroot i⟩

/-- For `A₁` and two fundamental weights a crossing has degree `-1/2`, not an integer. -/
theorem crossing_mem_sl2 :
    crossing (0 : Fin 1 → Fin 1 → MvPolynomial (Fin 2) ℚ) (fun _ _ => 1) 0 ∈
      (BraidingBimodule.gradedBimodule halfForm (0 : Fin 1 → Fin 1 → MvPolynomial (Fin 2) ℚ)
        (fun (_ : Fin 2) _ => 1) fundamental (Equiv.swap 0 1) {0}).deg (-(1 / 2)) := by
  have h := crossing_mem halfForm (0 : Fin 1 → Fin 1 → MvPolynomial (Fin 2) ℚ)
    (fun (_ : Fin 2) _ => 1) fundamental 0
  exact (show halfForm.form (fundamental.1 0) (fundamental.1 1) = 1 / 2 from halfForm_proj) ▸ h

/-- The braiding functor of the crossing of two fundamental weights of `A₁` is not zero. -/
theorem not_isZero_sl2 :
    ¬ Limits.IsZero ((DerivedCategory.homologyFunctor _ 0).obj
      ((blockFunctor halfForm (0 : Fin 1 → Fin 1 → MvPolynomial (Fin 2) ℚ)
          (fun (_ : Fin 2) _ => 1) fundamental (Equiv.swap 0 1) {0}).obj
        (placed (CartanDatum.typeA 1) _ _ {0} (freeOne (CartanDatum.typeA 1) _ _ 0 0) 0)).obj) :=
  not_isZero_homology_free halfForm _ _ fundamental 0 0 (fun _ => Nat.one_pos) 0

/-- For `A₁` and two fundamental weights the functor on all modules is not zero. -/
theorem not_isZero_family_sl2 :
    ¬ Limits.IsZero (((DerivedCategory.homologyFunctor _ 0).obj
      ((braidingFunctor halfForm (0 : Fin 1 → Fin 1 → MvPolynomial (Fin 2) ℚ)
          (fun (_ : Fin 2) _ => 1) fundamental (Equiv.swap 0 1)).obj
        (placedFamily (CartanDatum.typeA 1) _ _ (freeFamily (CartanDatum.typeA 1) _ _ 0) 0)).obj)
      {0}) :=
  not_isZero_homology_family halfForm _ _ fundamental 0 0 (fun _ => Nat.one_pos) 0

end KLR.BraidingFunctorSanity
