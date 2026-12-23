/-
Morphisms of the Drinfeld centre of a spherical fusion category of non-zero dimension are
von Neumann regular.
-/
import Canon.Lemmas.Center.Averaging
import Canon.Lemmas.DrinfeldCenter.Fusion
import Canon.Lemmas.SemisimpleAbelian.Schur
import Canon.Lemmas.SquaredNorm.Fusion
import Canon.Lemmas.TensorCat.EndScalar
import Canon.Lemmas.TensorCat.PivotalTrace
import Canon.Lemmas.TensorCat.SemisimpleDirectSum
import Canon.Lemmas.TensorCat.SimpleClass
import Canon.Lemmas.TensorCat.SplitSimple
import Canon.TensorCat.SemisimpleSpherical

/-!
# The Drinfeld centre of a spherical fusion category is a fusion category

A morphism `f` is von Neumann regular when `f ≫ g ≫ f = f` for some `g`.

* `TensorCat.exists_comp_comp_eq_of_isSemisimple`: every morphism of a semisimple locally finite
  category with kernels is regular.
* `TensorCat.isSplitSemisimple_out`: the chosen representatives of the classes of simple objects
  of a fusion category over an algebraically closed field form a split semisimple family.
* `TensorCat.DrinfeldCenter.exists_comp_comp_eq_of_isFusion`: let `C` be a spherical fusion
  category over an algebraically closed field whose dimension, the sum of the squares of the
  dimensions of the simple objects, is not zero. Then every morphism of the Drinfeld centre of
  `C` is regular in the centre. This is the averaging argument of Müger (*From subfactors to
  categories and topology II*, Lemma 3.10 and Theorem 3.16), applied through
  `CenterAveraging.exists_comp_comp_eq` to the chosen representatives of the classes of simple
  objects, with the duals and the dimensions given by the pivotal structure.
* `TensorCat.DrinfeldCenter.isFusion_of_isFusion`: under the same hypotheses the Drinfeld centre
  of `C` is a fusion category, and
  `TensorCat.DrinfeldCenter.exists_isSplitSemisimple_of_isFusion`: it has a finite split
  semisimple family of non-zero objects.
* `TensorCat.DrinfeldCenter.exists_comp_comp_eq_of_isFusion_of_charZero`,
  `TensorCat.DrinfeldCenter.isFusion_of_isFusion_of_charZero`,
  `TensorCat.DrinfeldCenter.exists_isSplitSemisimple_of_isFusion_of_charZero`: the same three
  conclusions for a fusion category over an algebraically closed field of characteristic zero
  without any pivotal structure, where the sum of the products of the left and right dimensions
  of the simple objects is not zero.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CategoryTheory.Semisimple

universe w v u

namespace TensorCat

section Semisimple

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- Every morphism of a semisimple locally finite category over a field `k` that has kernels is
von Neumann regular: each object is a direct sum of finitely many simple objects, and a
non-zero morphism between simple objects is an isomorphism. -/
theorem exists_comp_comp_eq_of_isSemisimple [HasKernels C] [IsLocallyFinite k C]
    [IsSemisimple C] {A B : C} (f : A ⟶ B) : ∃ g : B ⟶ A, f ≫ g ≫ f = f := by
  refine SemisimpleAbelian.exists_regular_of_schur (fun S : C => Simple S)
    (fun hS hT t ht => ?_) (fun X => ?_) f
  · have := hS
    have := hT
    exact isIso_of_hom_simple ht
  · obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := exists_bicone_simple k X
    exact SemisimpleAbelian.exists_cover_of_bicone _ b hb e hS

end Semisimple

section Family

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C]

/-- The chosen representatives of the isomorphism classes of simple objects of a fusion category
over an algebraically closed field form a split semisimple family: there are no non-zero
morphisms between different representatives, their endomorphisms are scalars, and every object
is a finite direct sum of representatives. -/
theorem isSplitSemisimple_out (hC : IsFusion k C) :
    CenterInduction.IsSplitSemisimple k (fun a : SimpleClass C => a.out) := by
  have hsplit : ∀ X : C, Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X := fun X _ f =>
    exists_eq_smul_id_of_surjective_algebraMap (IsLocallyFinite.bijective_algebraMap_end k X).2 f
  obtain ⟨ab, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  exact ⟨SimpleClass.homOrthogonal_out, fun i f => hsplit _ inferInstance f,
    fun Z => nonempty_decomposition_out k Z⟩

end Family

namespace DrinfeldCenter

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] [IsSpherical C]

/-- **Regularity of the Drinfeld centre.** Let `C` be a spherical fusion category over an
algebraically closed field such that the sum of the squares of the dimensions of its simple
objects, one from each isomorphism class, is not zero. Then for every morphism `φ` of the
Drinfeld centre of `C` there is a morphism `ψ` of the centre with `φ ≫ ψ ≫ φ = φ`. -/
theorem exists_comp_comp_eq_of_isFusion (hC : IsFusion k C)
    (hdim : PivotalCategoryB.categoryDim k (fun a : SimpleClass C => a.out) ≠ 0)
    {A B : DrinfeldCenter C} (φ : A ⟶ B) : ∃ ψ : B ⟶ A, φ ≫ ψ ≫ φ = φ := by
  classical
  have hunit : Function.Bijective (algebraMap k (End (𝟙_ C))) := hC.unit_end
  have hsimple : Simple (𝟙_ C) := IsFusion.simple_unit k C
  have hsplit : ∀ X : C, Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X := fun X _ f =>
    exists_eq_smul_id_of_surjective_algebraMap (IsLocallyFinite.bijective_algebraMap_end k X).2 f
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  obtain ⟨ab, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  let s : SimpleClass C → C := fun a => a.out
  let s' : SimpleClass C → C := fun a => (a.out)ᘁ
  let _ : ∀ i, ExactPairing (s' i) (s i) := fun i => PivotalCategoryB.leftDualPairing (s i)
  have hd : ∀ i, Pivotal.leftTrace (s i) (s' i) (𝟙 _) =
      PivotalCategoryB.scalarDim k (s i) • 𝟙 _ := by
    intro i
    rw [← PivotalCategoryB.leftTrace_eq]
    exact (endScalar_smul_id_eq hunit _).symm
  have hd' : ∀ i, Pivotal.rightTrace (s i) (s' i) (𝟙 _) =
      PivotalCategoryB.scalarDim k (s i) • 𝟙 _ := by
    intro i
    rw [← PivotalCategoryB.rightTrace_eq, ← IsSpherical.leftTrace_eq_rightTrace]
    exact (endScalar_smul_id_eq hunit _).symm
  have hsum : ∑ i, PivotalCategoryB.scalarDim k (s i) * PivotalCategoryB.scalarDim k (s i) ≠ 0 := by
    intro h0
    apply hdim
    unfold PivotalCategoryB.categoryDim
    rw [finsum_eq_sum_of_fintype, ← h0]
    exact Finset.sum_congr rfl fun i _ => sq _
  exact CenterAveraging.exists_comp_comp_eq s s' _ hd SimpleClass.homOrthogonal_out
    (fun i f => hsplit _ inferInstance f) (fun i => SimpleClass.id_out_ne_zero i)
    ⟨SimpleClass.mk (𝟙_ C), SimpleClass.nonempty_out_mk_iso (𝟙_ C)⟩
    (fun Z => nonempty_decomposition_out k Z) _ hd' hsum
    (fun f => exists_comp_comp_eq_of_isSemisimple k f) φ

end DrinfeldCenter

namespace DrinfeldCenter

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C]

/-- **The Drinfeld centre of a spherical fusion category is a fusion category.** Let `C` be a
spherical fusion category over an algebraically closed field such that the sum of the squares of
the dimensions of its simple objects, one from each isomorphism class, is not zero. Then the
Drinfeld centre of `C` is a fusion category (Müger, *From subfactors to categories and
topology II*, Theorem 3.16 and Theorem 1.2 (i), (ii)). -/
theorem isFusion_of_isFusion (hC : IsFusion k C)
    (hdim : PivotalCategoryB.categoryDim k (fun a : SimpleClass C => a.out) ≠ 0) :
    IsFusion k (DrinfeldCenter C) := by
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have hreg : ∀ {A B : DrinfeldCenter C} (φ : A ⟶ B), ∃ ψ : B ⟶ A, φ ≫ ψ ≫ φ = φ :=
    fun φ => exists_comp_comp_eq_of_isFusion k hC hdim φ
  have h := isSplitSemisimple_out k hC
  have hhom : ∀ A B : C, Module.Finite k (A ⟶ B) := fun A B => IsLocallyFinite.finite_hom A B
  have hunit : Function.Bijective (algebraMap k (End (𝟙_ C))) := hC.unit_end
  obtain ⟨ab, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  have : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  exact isFusion_of_regular h hhom hreg hunit

/-- Under the hypotheses of `isFusion_of_isFusion` the Drinfeld centre has a finite split
semisimple family of non-zero objects: finitely many objects with scalar endomorphisms and no
non-zero morphisms between different ones, such that every object of the centre is a finite
direct sum of them. -/
theorem exists_isSplitSemisimple_of_isFusion (hC : IsFusion k C)
    (hdim : PivotalCategoryB.categoryDim k (fun a : SimpleClass C => a.out) ≠ 0) :
    ∃ (m : ℕ) (Y : Fin m → DrinfeldCenter C),
      CenterInduction.IsSplitSemisimple k Y ∧ ∀ a, 𝟙 (Y a) ≠ 0 := by
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have hreg : ∀ {A B : DrinfeldCenter C} (φ : A ⟶ B), ∃ ψ : B ⟶ A, φ ≫ ψ ≫ φ = φ :=
    fun φ => exists_comp_comp_eq_of_isFusion k hC hdim φ
  have h := isSplitSemisimple_out k hC
  have hhom : ∀ A B : C, Module.Finite k (A ⟶ B) := fun A B => IsLocallyFinite.finite_hom A B
  obtain ⟨ab, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  have : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  exact exists_isSplitSemisimple h hhom hreg

end DrinfeldCenter

namespace DrinfeldCenter

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsFusion k C]

include k in
/-- **Regularity of the Drinfeld centre in characteristic zero.** Let `C` be a fusion category
over an algebraically closed field of characteristic zero; no pivotal structure is assumed.
Then for every morphism `φ` of the Drinfeld centre of `C` there is a morphism `ψ` of the centre
with `φ ≫ ψ ≫ φ = φ`. The averaging argument is applied to the representatives of the classes
of simple objects with the two-sided duals given by isomorphisms with their double duals; the
sum of the products of their left and right dimensions is not zero by
`TensorCat.sum_endScalar_quantumTrace_mul_ne_zero`. -/
theorem exists_comp_comp_eq_of_isFusion_of_charZero {A B : DrinfeldCenter C} (φ : A ⟶ B) :
    ∃ ψ : B ⟶ A, φ ≫ ψ ≫ φ = φ := by
  classical
  obtain ⟨R⟩ := IsMultitensor.rigid (k := k) (C := C)
  have hC : IsFusion k C := inferInstance
  have hsimple : Simple (𝟙_ C) := IsFusion.simple_unit k C
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have hunit : Function.Bijective (algebraMap k (End (𝟙_ C))) := hC.unit_end
  have hne : ∀ a : SimpleClass C, Nonempty (a.out ≅ ((a.outᘁ : C)ᘁ : C)) := fun a =>
    nonempty_iso_rightDual_rightDual k a.out
  let ψ : ∀ a : SimpleClass C, a.out ≅ ((a.outᘁ : C)ᘁ : C) := fun a => (hne a).some
  let s' : SimpleClass C → C := fun a => (a.out)ᘁ
  let _ : ∀ i : SimpleClass C, ExactPairing (s' i) i.out := fun i => exactPairingCongrRight (ψ i)
  have hd : ∀ i : SimpleClass C, Pivotal.leftTrace i.out (s' i) (𝟙 _) =
      endScalar k (quantumTraceB ((ψ i).invᘁ)) • 𝟙 _ := by
    intro i
    rw [quantumTrace_mate_inv_eq_leftTrace]
    exact (endScalar_smul_id_eq hunit _).symm
  have hd' : ∀ i : SimpleClass C, Pivotal.rightTrace i.out (s' i) (𝟙 _) =
      endScalar k (quantumTraceB (ψ i).hom) • 𝟙 _ := by
    intro i
    rw [quantumTrace_hom_eq_rightTrace]
    exact (endScalar_smul_id_eq hunit _).symm
  have hsum : ∑ i : SimpleClass C, endScalar k (quantumTraceB ((ψ i).invᘁ)) *
      endScalar k (quantumTraceB (ψ i).hom) ≠ 0 := by
    have := sum_endScalar_quantumTrace_mul_ne_zero k ψ
    simpa only [mul_comm] using this
  exact exists_comp_comp_eq_of_dim_ne_zero s' (isSplitSemisimple_out k hC)
    (fun i => SimpleClass.id_out_ne_zero i)
    ⟨SimpleClass.mk (𝟙_ C), SimpleClass.nonempty_out_mk_iso (𝟙_ C)⟩ _ _ hd hd' hsum φ

/-- **The Drinfeld centre of a fusion category in characteristic zero is a fusion category.**
Let `C` be a fusion category over an algebraically closed field of characteristic zero; no
pivotal structure is assumed. Then the Drinfeld centre of `C` is a fusion category. -/
theorem isFusion_of_isFusion_of_charZero : IsFusion k (DrinfeldCenter C) := by
  obtain ⟨R⟩ := IsMultitensor.rigid (k := k) (C := C)
  have hC : IsFusion k C := inferInstance
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have h := isSplitSemisimple_out k hC
  have hhom : ∀ A B : C, Module.Finite k (A ⟶ B) := fun A B => IsLocallyFinite.finite_hom A B
  have hunit : Function.Bijective (algebraMap k (End (𝟙_ C))) := hC.unit_end
  obtain ⟨ab, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  have : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  exact isFusion_of_regular h hhom (fun φ => exists_comp_comp_eq_of_isFusion_of_charZero k φ)
    hunit

/-- The Drinfeld centre of a fusion category over an algebraically closed field of
characteristic zero has a finite split semisimple family of non-zero objects: finitely many
objects with scalar endomorphisms and no non-zero morphisms between different ones, such that
every object of the centre is a finite direct sum of them. -/
theorem exists_isSplitSemisimple_of_isFusion_of_charZero :
    ∃ (m : ℕ) (Y : Fin m → DrinfeldCenter C),
      CenterInduction.IsSplitSemisimple k Y ∧ ∀ a, 𝟙 (Y a) ≠ 0 := by
  obtain ⟨R⟩ := IsMultitensor.rigid (k := k) (C := C)
  have hC : IsFusion k C := inferInstance
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have h := isSplitSemisimple_out k hC
  have hhom : ∀ A B : C, Module.Finite k (A ⟶ B) := fun A B => IsLocallyFinite.finite_hom A B
  obtain ⟨ab, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  have : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  exact exists_isSplitSemisimple h hhom
    fun φ => exists_comp_comp_eq_of_isFusion_of_charZero k φ

end DrinfeldCenter

end TensorCat
