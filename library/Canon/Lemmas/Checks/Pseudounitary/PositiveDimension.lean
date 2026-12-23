import Canon.Lemmas.FieldTheory.RealCyclotomic
import Canon.Lemmas.StandardForms.GlobalDimension.SquaredNorm
import Canon.Lemmas.TensorCat.FourthDualMultifusion
import Canon.Lemmas.TensorCat.FPdimComparison

/-!
# Positive dimensions in a fusion category

Let `C` be a fusion category over an algebraically closed field `k` of characteristic zero and `ϕ`
an embedding of the real cyclotomic numbers of `k` into `ℝ`.  The squared norm `|X|²` of a simple
object is the square of a real cyclotomic number, so it has a root `|X|` with `ϕ |X| > 0`, and `X`
has exactly one isomorphism `X ≅ Xᘁᘁ` both of whose traces are `|X|`.  These isomorphisms extend to
a natural isomorphism with the double dual, `Checks.Pseudounitary.positiveIso`, and the norms extend
to an additive function of objects, `Checks.Pseudounitary.positiveDim`.

The isomorphism is in general not compatible with the tensor product, but on `X ⊗ Y` it fails to be
only by an involution.  Hence (Etingof, Nikshych and Ostrik, *On fusion categories*, §8.4):

* `Checks.Pseudounitary.positiveDim_tensor`: the positive dimension is supermultiplicative, and
  where it is multiplicative the positive isomorphisms are compatible with the tensor product.
* `Checks.Pseudounitary.positiveDim_le_FPdim`: the positive dimension of an object is at most its
  Frobenius–Perron dimension.
-/

open CategoryTheory hiding SimpleClass rightAdjointMate_smul
open MonoidalCategory CategoryTheory.Semisimple TensorCat

universe w v u

namespace Checks.Pseudounitary

section Trace

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The quantum trace of a morphism `Ψ : X ⊗ Y ⟶ (X ⊗ Y)ᘁᘁ` that the comparison of double duals
turns into `ψ ⊗ φ`: the loop of `Y` is inserted into the loop of `X`. -/
theorem quantumTrace_tensor {X Y : C} {ψ : X ⟶ ((Xᘁ : C)ᘁ : C)} {φ : Y ⟶ ((Yᘁ : C)ᘁ : C)}
    {Ψ : X ⊗ Y ⟶ (((X ⊗ Y)ᘁ : C)ᘁ : C)} (h : Ψ ≫ doubleDualTensorHom X Y = ψ ⊗ₘ φ) :
    quantumTraceB Ψ =
      quantumTraceB ((ρ_ X).inv ≫ X ◁ quantumTraceB φ ≫ (ρ_ X).hom ≫ ψ) := by
  have hdd : doubleDualTensorHom X Y ▷ ((Yᘁ : C) ⊗ (Xᘁ : C)) ≫
        ε_ ((Yᘁ : C) ⊗ (Xᘁ : C)) (((Xᘁ : C)ᘁ : C) ⊗ ((Yᘁ : C)ᘁ : C)) =
      (((X ⊗ Y)ᘁ : C)ᘁ : C) ◁ (rightDualTensorIso X Y).inv ≫
        ε_ ((X ⊗ Y)ᘁ : C) (((X ⊗ Y)ᘁ : C)ᘁ : C) :=
    Pivotal.RigidDuals.doubleDual_comparison_evaluation X Y
  have hη : η_ (X ⊗ Y) ((Yᘁ : C) ⊗ (Xᘁ : C)) ≫ (X ⊗ Y) ◁ (rightDualTensorIso X Y).inv =
      η_ (X ⊗ Y) ((X ⊗ Y)ᘁ : C) :=
    Pivotal.RigidDuals.coevaluation_comp_whiskerLeft_rightDualIso_inv
      (HasRightDual.exact (X := X ⊗ Y))
      (ExactPairing.tensor (X₁ := X) (Y₁ := (Xᘁ : C)) (X₂ := Y) (Y₂ := (Yᘁ : C)))
  have h1 : quantumTraceB Ψ = η_ (X ⊗ Y) ((Yᘁ : C) ⊗ (Xᘁ : C)) ≫
      (ψ ⊗ₘ φ) ▷ ((Yᘁ : C) ⊗ (Xᘁ : C)) ≫
        ε_ ((Yᘁ : C) ⊗ (Xᘁ : C)) (((Xᘁ : C)ᘁ : C) ⊗ ((Yᘁ : C)ᘁ : C)) := by
    unfold quantumTraceB
    rw [← hη, ← h, comp_whiskerRight, Category.assoc, Category.assoc, hdd, whisker_exchange_assoc]
  rw [h1, ExactPairing.tensor_evaluation, ExactPairing.tensor_coevaluation, tensorHom_def']
  unfold quantumTraceB
  calc
    _ = η_ X (Xᘁ : C) ⊗≫ (X ◁ (η_ Y (Yᘁ : C) ≫ φ ▷ (Yᘁ : C))) ▷ (Xᘁ : C) ⊗≫
          (ψ ▷ (((Yᘁ : C)ᘁ : C) ⊗ (Yᘁ : C)) ≫
            ((Xᘁ : C)ᘁ : C) ◁ ε_ (Yᘁ : C) ((Yᘁ : C)ᘁ : C)) ▷ (Xᘁ : C) ⊗≫
          ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) := by
      monoidal
    _ = _ := by
      rw [← whisker_exchange]
      monoidal

end Trace

section Positive

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] (ϕ : maxCyclotomicReal k →+* ℝ)
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] [IsFusion k C]

/-- The squared norm of a simple object of a fusion category is the square of a real cyclotomic
number, which can be chosen positive for a given embedding. -/
theorem exists_pos_sq_eq_squaredNorm (X : C) [Simple X] :
    ∃ z : maxCyclotomicReal k, 0 < ϕ z ∧ (z : k) ^ 2 = squaredNorm k X := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  obtain ⟨A, hA, -, h⟩ :=
    StandardForms.GlobalDimension.exists_lift_squaredNorm_eq k two_ne_zero X
  set d := PivotalCategoryB.scalarDim k A
  have hd : d ∈ maxCyclotomic k := StandardForms.GlobalDimension.scalarDim_mem_maxCyclotomic k
    (SphericalCover.isFusion k two_ne_zero) A
  have hreal : d ∈ maxCyclotomicReal k := by
    obtain ⟨ι⟩ := maxCyclotomic.nonempty_ringHom_complex (k := k)
    refine RealCyclotomic.mem_of_im_map_eq_zero ι (z := ⟨d, hd⟩) ?_
    obtain ⟨r, hr, hr'⟩ := StandardForms.GlobalDimension.isTotallyPositiveB_squaredNorm k X _
      (MinpolyRoots.aeval_apply_minpoly_coe ι ⟨squaredNorm k X, h ▸ pow_mem hd 2⟩)
    have hsq : ι ⟨d, hd⟩ ^ 2 = r := by
      rw [← hr', ← map_pow]
      exact congrArg ι (Subtype.ext h.symm)
    have h1 := congrArg Complex.re hsq
    have h2 := congrArg Complex.im hsq
    simp only [sq, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at h1 h2
    by_contra him
    have hre : (ι ⟨d, hd⟩).re = 0 := by
      have h3 : (ι ⟨d, hd⟩).re * (ι ⟨d, hd⟩).im = 0 := by linarith
      exact (mul_eq_zero.1 h3).resolve_right him
    rw [hre] at h1
    nlinarith [mul_self_nonneg (ι ⟨d, hd⟩).im]
  have hne : (⟨d, hreal⟩ : maxCyclotomicReal k) ≠ 0 := fun h0 =>
    StandardForms.GlobalDimension.squaredNorm_ne_zero k X
      (by rw [h, show d = 0 from congrArg Subtype.val h0, zero_pow two_ne_zero])
  rcases lt_or_gt_of_ne ((map_ne_zero ϕ).2 hne) with hlt | hgt
  · exact ⟨-⟨d, hreal⟩, by rw [map_neg]; linarith, by rw [h]; simp⟩
  · exact ⟨⟨d, hreal⟩, hgt, h.symm⟩

/-- The norm `|X|` of a simple object for an embedding `ϕ` of the real cyclotomic numbers: the
square root of its squared norm that `ϕ` maps to a positive number. -/
noncomputable def simpleNorm (X : C) [Simple X] : maxCyclotomicReal k :=
  (exists_pos_sq_eq_squaredNorm ϕ X).choose

/-- The norm of a simple object is positive. -/
theorem simpleNorm_pos (X : C) [Simple X] : 0 < ϕ (simpleNorm ϕ X) :=
  (exists_pos_sq_eq_squaredNorm ϕ X).choose_spec.1

/-- The square of the norm of a simple object is its squared norm. -/
theorem simpleNorm_sq (X : C) [Simple X] : (simpleNorm ϕ X : k) ^ 2 = squaredNorm k X :=
  (exists_pos_sq_eq_squaredNorm ϕ X).choose_spec.2

/-- A simple object `X` has an isomorphism `X ≅ Xᘁᘁ` both of whose traces are the norm of `X`. -/
theorem exists_iso_quantumTrace_eq_simpleNorm (X : C) [Simple X] :
    ∃ a : X ≅ ((Xᘁ : C)ᘁ : C), quantumTraceB a.hom = (simpleNorm ϕ X : k) • 𝟙 (𝟙_ C) ∧
      quantumTraceB (a.invᘁ) = (simpleNorm ϕ X : k) • 𝟙 (𝟙_ C) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have hU := IsTensor.unit_end (k := k) (C := C)
  obtain ⟨a, ha⟩ := exists_iso_quantumTrace_eq k X
  obtain ⟨t, ht⟩ := exists_smul_id_eq hU (quantumTraceB a.hom)
  have hsq : t ^ 2 = (simpleNorm ϕ X : k) ^ 2 := by
    rw [simpleNorm_sq, squaredNorm_eq_squaredNormOf k X a, squaredNormOf_eq, ← ha, ← ht,
      endScalar_smul_id k (id_ne_zero_of_bijective_algebraMap hU), sq]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with rfl | rfl
  · exact ⟨a, ht.symm, by rw [← ha, ht]⟩
  · refine ⟨⟨-a.hom, -a.inv, by simp, by simp⟩, ?_, ?_⟩
    · change quantumTraceB (-a.hom) = _
      rw [← neg_one_smul k a.hom, quantumTrace_const_smul, ← ht, smul_smul, neg_one_mul, neg_neg]
    · change quantumTraceB ((-a.inv)ᘁ) = _
      rw [← neg_one_smul k a.inv, rightAdjointMate_smul, quantumTrace_const_smul, ← ha, ← ht,
        smul_smul, neg_one_mul, neg_neg]

/-- The isomorphism of the representative of a class of simple objects with its double dual whose
two traces are the norm. -/
noncomputable def simpleIso (c : SimpleClass C) : c.out ≅ ((c.outᘁ : C)ᘁ : C) :=
  (exists_iso_quantumTrace_eq_simpleNorm ϕ c.out).choose

/-- Both traces of the isomorphism of a representative with its double dual are its norm. -/
theorem quantumTrace_simpleIso (c : SimpleClass C) :
    quantumTraceB (simpleIso ϕ c).hom = (simpleNorm ϕ c.out : k) • 𝟙 (𝟙_ C) ∧
      quantumTraceB ((simpleIso ϕ c).invᘁ) = (simpleNorm ϕ c.out : k) • 𝟙 (𝟙_ C) :=
  (exists_iso_quantumTrace_eq_simpleNorm ϕ c.out).choose_spec

/-- The isomorphism of an object with its double dual that is made of those of its simple summands
whose traces are positive. -/
noncomputable def positiveIso (V : C) : V ≅ ((Vᘁ : C)ᘁ : C) :=
  stdIso k (simpleIso ϕ) V

/-- The positive dimension of an object: the norms of its simple summands, added up. -/
noncomputable def positiveDim (V : C) : maxCyclotomicReal k :=
  ∑ᶠ c : SimpleClass C, Module.finrank k (c.out ⟶ V) • simpleNorm ϕ c.out

/-- The positive isomorphisms are natural. -/
theorem comp_positiveIso {V W : C} (f : V ⟶ W) :
    f ≫ (positiveIso ϕ W).hom = (positiveIso ϕ V).hom ≫ (fᘁ)ᘁ :=
  comp_stdIso_hom k (simpleIso ϕ) f

/-- The two traces that a positive isomorphism defines on endomorphisms agree. -/
theorem isBalancedIso_positiveIso (V : C) : IsBalancedIso (positiveIso ϕ V) :=
  isBalancedIso_stdIso k (simpleIso ϕ)
    (fun c => (quantumTrace_simpleIso ϕ c).1.trans (quantumTrace_simpleIso ϕ c).2.symm) V

/-- The positive dimension is the sum of the norms of the summands of any decomposition into simple
objects. -/
theorem positiveDim_eq_sum {V : C} (D : Decomposition (fun c : SimpleClass C => c.out) V) :
    positiveDim ϕ V = ∑ j, simpleNorm ϕ (D.idx j).out := by
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have := Fintype.ofFinite (SimpleClass C)
  have : Limits.HasKernels C := IsLocallyFinite.hasKernels k C
  rw [positiveDim, finsum_eq_sum_of_fintype, D.sum_idx (k := k) SimpleClass.homOrthogonal_out
    (fun a f => IsLocallyFinite.exists_eq_smul_id_of_simple k a.out inferInstance f)
    SimpleClass.id_out_ne_zero fun c => simpleNorm ϕ c.out]

/-- The trace of the positive isomorphism of a retract `W` of `V` is computed in `V`. -/
theorem quantumTrace_retract {V W : C} {i : W ⟶ V} {e : V ⟶ W} (h : i ≫ e = 𝟙 W) :
    quantumTraceB (e ≫ i ≫ (positiveIso ϕ V).hom) = quantumTraceB (positiveIso ϕ W).hom := by
  rw [quantumTrace_comp, comp_positiveIso, Category.assoc, ← doubleDual_comp, h, doubleDual_id,
    Category.comp_id]

/-- The trace of the positive isomorphism of `V` is the positive dimension of `V`. -/
theorem quantumTrace_positiveIso (V : C) :
    quantumTraceB (positiveIso ϕ V).hom = (positiveDim ϕ V : k) • 𝟙 (𝟙_ C) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have : IsSemisimple C := IsMultifusion.toIsSemisimple (k := k)
  obtain ⟨D⟩ := nonempty_decomposition_out k V
  have h : ∀ j, quantumTraceB (D.π j ≫ D.ι j ≫ (positiveIso ϕ V).hom) =
      (simpleNorm ϕ (D.idx j).out : k) • 𝟙 (𝟙_ C) := fun j => by
    rw [quantumTrace_retract ϕ (D.ι_π j), positiveIso, stdIso_hom_out]
    exact (quantumTrace_simpleIso ϕ (D.idx j)).1
  rw [← D.total_comp (positiveIso ϕ V).hom, quantumTrace_sum, Finset.sum_congr rfl fun j _ => h j,
    ← Finset.sum_smul, positiveDim_eq_sum ϕ D, AddSubmonoidClass.coe_finsetSum]

/-- On a tensor product `X ⊗ Y` the positive isomorphism differs from the tensor product of those
of `X` and `Y` by an involution: the latter is the positive isomorphism with the sign changed on a
direct summand `W` of `X ⊗ Y`. -/
theorem exists_retract_tensor (X Y : C) :
    ∃ (W : C) (i : W ⟶ X ⊗ Y) (e : X ⊗ Y ⟶ W), i ≫ e = 𝟙 W ∧
      ((positiveIso ϕ (X ⊗ Y)).hom - (2 : k) • (e ≫ i ≫ (positiveIso ϕ (X ⊗ Y)).hom)) ≫
        doubleDualTensorHom X Y = (positiveIso ϕ X).hom ⊗ₘ (positiveIso ϕ Y).hom := by
  have hab := IsLocallyFinite.toAbelian k C
  set s := positiveIso ϕ (X ⊗ Y)
  let Ψ : X ⊗ Y ≅ (((X ⊗ Y)ᘁ : C)ᘁ : C) :=
    (positiveIso ϕ X ⊗ᵢ positiveIso ϕ Y) ≪≫ (asIso (doubleDualTensorHom X Y)).symm
  have hΨ : Ψ.hom ≫ doubleDualTensorHom X Y = (positiveIso ϕ X).hom ⊗ₘ (positiveIso ϕ Y).hom := by
    change (((positiveIso ϕ X).hom ⊗ₘ (positiveIso ϕ Y).hom) ≫ inv (doubleDualTensorHom X Y)) ≫
      doubleDualTensorHom X Y = _
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have hbal : IsBalancedIso Ψ :=
    (isBalancedIso_positiveIso ϕ X).tensor (isBalancedIso_positiveIso ϕ Y) hΨ
  obtain ⟨u, hus⟩ : ∃ u : X ⊗ Y ⟶ X ⊗ Y, u ≫ s.hom = Ψ.hom :=
    ⟨Ψ.hom ≫ s.inv, by rw [Category.assoc, s.inv_hom_id, Category.comp_id]⟩
  have hnat : u ≫ s.hom = s.hom ≫ (uᘁ)ᘁ := comp_positiveIso ϕ u
  have huu : u ≫ u = 𝟙 (X ⊗ Y) := by
    have h := hbal.comp_doubleMate_eq k (simpleIso ϕ) fun c =>
      (quantumTrace_simpleIso ϕ c).1.trans (quantumTrace_simpleIso ϕ c).2.symm
    rw [← cancel_mono (stdFourthIso k (simpleIso ϕ) (X ⊗ Y)).hom, Category.id_comp]
    change (u ≫ u) ≫ s.hom ≫ (s.homᘁ)ᘁ = s.hom ≫ (s.homᘁ)ᘁ
    calc (u ≫ u) ≫ s.hom ≫ (s.homᘁ)ᘁ = u ≫ (s.hom ≫ (uᘁ)ᘁ) ≫ (s.homᘁ)ᘁ := by
          rw [← hnat]
          simp only [Category.assoc]
      _ = (u ≫ s.hom) ≫ ((u ≫ s.hom)ᘁ)ᘁ := by
          rw [doubleDual_comp]
          simp only [Category.assoc]
      _ = s.hom ≫ (s.homᘁ)ᘁ := by rw [hus]; exact h
  have hp : ((2 : k)⁻¹ • (𝟙 (X ⊗ Y) - u)) ≫ ((2 : k)⁻¹ • (𝟙 (X ⊗ Y) - u)) =
      (2 : k)⁻¹ • (𝟙 (X ⊗ Y) - u) := by
    rw [Linear.smul_comp, Linear.comp_smul, smul_smul, Preadditive.sub_comp, Category.id_comp,
      Preadditive.comp_sub, Category.comp_id, huu]
    module
  obtain ⟨W, i, e, hie, hei⟩ := IsIdempotentComplete.idempotents_split _ _ hp
  refine ⟨W, i, e, hie, ?_⟩
  rw [← hΨ, ← hus, ← Category.assoc e i, hei, Linear.smul_comp, smul_smul,
    mul_inv_cancel₀ two_ne_zero, one_smul]
  simp only [Preadditive.sub_comp, Category.id_comp, sub_sub_cancel]

/-- The positive dimension is not negative. -/
theorem positiveDim_nonneg (V : C) : 0 ≤ ϕ (positiveDim ϕ V) := by
  have : IsSemisimple C := IsMultifusion.toIsSemisimple (k := k)
  obtain ⟨D⟩ := nonempty_decomposition_out k V
  rw [positiveDim_eq_sum ϕ D, map_sum]
  exact Finset.sum_nonneg fun j _ => (simpleNorm_pos ϕ (D.idx j).out).le

/-- An object of positive dimension zero is a zero object. -/
theorem id_eq_zero_of_positiveDim_eq_zero {V : C} (h : ϕ (positiveDim ϕ V) = 0) : 𝟙 V = 0 := by
  have : IsSemisimple C := IsMultifusion.toIsSemisimple (k := k)
  obtain ⟨D⟩ := nonempty_decomposition_out k V
  rw [positiveDim_eq_sum ϕ D, map_sum,
    Finset.sum_eq_zero_iff_of_nonneg fun j _ => (simpleNorm_pos ϕ (D.idx j).out).le] at h
  rw [← D.total]
  exact Finset.sum_eq_zero fun j hj => absurd (h j hj) (simpleNorm_pos ϕ (D.idx j).out).ne'

/-- **Positive dimensions are supermultiplicative**, and where they are multiplicative the positive
isomorphisms are compatible with the tensor product. -/
theorem positiveDim_tensor (X Y : C) :
    ϕ (positiveDim ϕ X) * ϕ (positiveDim ϕ Y) ≤ ϕ (positiveDim ϕ (X ⊗ Y)) ∧
      (ϕ (positiveDim ϕ (X ⊗ Y)) = ϕ (positiveDim ϕ X) * ϕ (positiveDim ϕ Y) →
        (positiveIso ϕ (X ⊗ Y)).hom ≫ doubleDualTensorHom X Y =
          (positiveIso ϕ X).hom ⊗ₘ (positiveIso ϕ Y).hom) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have hU := id_ne_zero_of_bijective_algebraMap (IsTensor.unit_end (k := k) (C := C))
  obtain ⟨W, i, e, hie, h⟩ := exists_retract_tensor ϕ X Y
  have key : positiveDim ϕ X * positiveDim ϕ Y =
      positiveDim ϕ (X ⊗ Y) - 2 * positiveDim ϕ W := by
    have h1 := quantumTrace_tensor h
    rw [quantumTrace_sub, quantumTrace_const_smul, quantumTrace_retract ϕ hie,
      quantumTrace_positiveIso, quantumTrace_positiveIso, smul_smul, ← sub_smul,
      quantumTrace_positiveIso, MonoidalLinear.whiskerLeft_smul, whiskerLeft_id,
      Linear.smul_comp, Linear.comp_smul, Category.id_comp, Iso.inv_hom_id_assoc,
      quantumTrace_const_smul, quantumTrace_positiveIso, smul_smul] at h1
    exact Subtype.ext ((mul_comm _ _).trans (smul_id_injective k hU h1).symm)
  have key' := congrArg ϕ key
  rw [map_mul, map_sub, map_mul, map_ofNat] at key'
  refine ⟨by linarith [positiveDim_nonneg ϕ W], fun h0 => ?_⟩
  have hW : 𝟙 W = 0 := id_eq_zero_of_positiveDim_eq_zero ϕ (by linarith)
  rw [← h, ← Category.id_comp i, hW]
  simp

/-- Positive dimensions are bounded by a multiple of the Frobenius–Perron dimensions. -/
theorem exists_positiveDim_le_mul_FPdim :
    ∃ K : ℝ, ∀ V : C, ϕ (positiveDim ϕ V) ≤ K * FPdim V := by
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have := Fintype.ofFinite (SimpleClass C)
  refine ⟨∑ c : SimpleClass C, ϕ (simpleNorm ϕ c.out), fun V => ?_⟩
  rw [positiveDim, finsum_eq_sum_of_fintype, FPdim_eq_sum_finrank_mul k V, Finset.mul_sum, map_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  have h1 : ϕ (simpleNorm ϕ c.out) ≤ ∑ c : SimpleClass C, ϕ (simpleNorm ϕ c.out) :=
    Finset.single_le_sum (f := fun c : SimpleClass C => ϕ (simpleNorm ϕ c.out))
      (fun c _ => (simpleNorm_pos ϕ c.out).le) (Finset.mem_univ c)
  have h2 : 1 ≤ FPdim c.out := FrobeniusPerron.one_le_FPdim k c.out (Simple.not_isZero _)
  have h3 : ϕ (simpleNorm ϕ c.out) ≤
      (∑ c : SimpleClass C, ϕ (simpleNorm ϕ c.out)) * FPdim c.out :=
    h1.trans (le_mul_of_one_le_right ((simpleNorm_pos ϕ c.out).le.trans h1) h2)
  rw [map_nsmul, nsmul_eq_mul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)

/-- **The positive dimension of an object is at most its Frobenius–Perron dimension.** -/
theorem positiveDim_le_FPdim (X : C) : ϕ (positiveDim ϕ X) ≤ FPdim X := by
  obtain ⟨K, hK⟩ := exists_positiveDim_le_mul_FPdim ϕ (C := C)
  have hpow : ∀ n : ℕ, ∃ V : C, ϕ (positiveDim ϕ X) ^ (n + 1) ≤ ϕ (positiveDim ϕ V) ∧
      FPdim V = FPdim X ^ (n + 1) := by
    intro n
    induction n with
    | zero => exact ⟨X, by simp, by simp⟩
    | succ n ih =>
      obtain ⟨V, h1, h2⟩ := ih
      refine ⟨V ⊗ X, ?_, by rw [FrobeniusPerron.FPdim_tensor k, h2, pow_succ _ (n + 1)]⟩
      rw [pow_succ]
      exact (mul_le_mul_of_nonneg_right h1 (positiveDim_nonneg ϕ X)).trans
        (positiveDim_tensor ϕ V X).1
  have hX : 0 ≤ FPdim X := FrobeniusPerron.FPdim_nonneg X
  rcases hX.eq_or_lt with h0 | h0
  · simpa [← h0] using hK X
  · by_contra hlt
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt K ((one_lt_div h0).2 (not_le.1 hlt))
    obtain ⟨V, h1, h2⟩ := hpow n
    have h3 : (ϕ (positiveDim ϕ X) / FPdim X) ^ (n + 1) ≤ K := by
      rw [div_pow, div_le_iff₀ (pow_pos h0 _), ← h2]
      exact h1.trans (hK V)
    have h4 : (ϕ (positiveDim ϕ X) / FPdim X) ^ n ≤ (ϕ (positiveDim ϕ X) / FPdim X) ^ (n + 1) :=
      pow_le_pow_right₀ ((one_lt_div h0).2 (not_le.1 hlt)).le n.le_succ
    linarith

end Positive

end Checks.Pseudounitary
