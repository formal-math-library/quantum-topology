/-
The matrix of the forgetful functor from the Drinfeld centre on classes of simple objects.
-/
import Canon.Lemmas.Center.InductionDimension
import Canon.Lemmas.CategoryTheory.MonoidalDual
import Canon.Lemmas.DrinfeldCenter.Regular
import Canon.Lemmas.Semisimple.MorphismFormula
import Canon.Lemmas.Semisimple.SchurMultiplicity
import Canon.Lemmas.Semisimple.TensorClass
import Canon.Lemmas.TensorCat.SimpleClassDual

/-!
# The matrix of the forgetful functor from the Drinfeld centre

Let `C` be a fusion category over an algebraically closed field `k` whose Drinfeld centre is a
fusion category. The forgetful functor from the centre to `C` has a matrix of multiplicities:
`CenterInduction.forgetMult k z x` is the multiplicity of the class `x` of simple objects of `C`
in the underlying object of the class `z` of simple objects of the centre. This file proves the
four identities of this matrix that express that the forgetful functor is monoidal, preserves
duals, and has the induction `V ↦ ⨁ₜ t* ⊗ V ⊗ t` as an adjoint:

* `CenterInduction.forgetMult_unit`: the unit of the centre lies over the unit of `C`;
* `CenterInduction.forgetMult_dual`: the matrix is invariant under passing to dual classes;
* `CenterInduction.sum_fusionCoeff_mul_forgetMult`: the matrix intertwines the fusion
  multiplicities of the centre and of `C`;
* `CenterInduction.sum_forgetMult_mul_forgetMult'`: the sum over the classes `z` of the centre
  of the products of the multiplicities of `x` and of `y` is the multiplicity of `y` in
  `⨁ₜ t* ⊗ x ⊗ t`.

They are first proved for finite split semisimple families (`CenterInduction.IsSplitSemisimple`)
of `C` and of the centre: `finrank_hom_forget`, `sum_finrank_hom_tensor_mul_forget`,
`finrank_hom_forget_dual`, `sum_finrank_hom_forget_mul'`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Semisimple

universe v u w w'

namespace CenterInduction

open TensorCat

section Family

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [MonoidalPreadditive C]
variable {k : Type*} [Field k] [Linear k C]
variable {ι : Type w} [Fintype ι] {X : ι → C}

/-- Multiplicities in a tensor product whose right factor is decomposed over a finite split
semisimple family `X`: the multiplicity of `X j` in `P ⊗ Q` is the sum over `u` of the
multiplicity of `X u` in `Q` times the multiplicity of `X j` in `P ⊗ X u`. -/
theorem finrank_hom_tensor_decomp_right (h : IsSplitSemisimple k X) (h0 : ∀ i, 𝟙 (X i) ≠ 0)
    (P Q : C) (j : ι) :
    Module.finrank k (X j ⟶ P ⊗ Q) =
      ∑ u, Module.finrank k (X u ⟶ Q) * Module.finrank k (X j ⟶ P ⊗ X u) := by
  have hfin : ∀ u, Module.Finite k (X j ⟶ (tensorLeft P).obj (X u)) := fun u =>
    (h.decomp _).some.finite_hom h.orth h.scalar h0 j
  exact (h.decomp Q).some.finrank_hom_map (tensorLeft P) h.orth h.scalar h0 (X j)

/-- Multiplicities in a tensor product whose left factor is decomposed over a finite split
semisimple family `X`: the multiplicity of `X j` in `P ⊗ Q` is the sum over `u` of the
multiplicity of `X u` in `P` times the multiplicity of `X j` in `X u ⊗ Q`. -/
theorem finrank_hom_tensor_decomp_left (h : IsSplitSemisimple k X) (h0 : ∀ i, 𝟙 (X i) ≠ 0)
    (P Q : C) (j : ι) :
    Module.finrank k (X j ⟶ P ⊗ Q) =
      ∑ u, Module.finrank k (X u ⟶ P) * Module.finrank k (X j ⟶ X u ⊗ Q) := by
  have hfin : ∀ u, Module.Finite k (X j ⟶ (tensorRight Q).obj (X u)) := fun u =>
    (h.decomp _).some.finite_hom h.orth h.scalar h0 j
  exact (h.decomp P).some.finrank_hom_map (tensorRight Q) h.orth h.scalar h0 (X j)

variable [MonoidalLinear k C]

omit [Fintype ι] in
/-- Morphisms between duals: for exact pairings `(x, x')` and `(W, W')`, the spaces of morphisms
`x' ⟶ W'` and `W ⟶ x` have the same dimension. -/
theorem finrank_hom_dual (x x' W W' : C) [ExactPairing x x'] [ExactPairing W W'] :
    Module.finrank k (x' ⟶ W') = Module.finrank k (W ⟶ x) := by
  have e1 : Module.finrank k (x' ⊗ W ⟶ 𝟙_ C) = Module.finrank k (x' ⟶ W') :=
    (tensorRightHomLinearEquiv (k := k) x' W W' (𝟙_ C)).finrank_eq.trans
      (Linear.homCongr k (Iso.refl x') (λ_ W')).finrank_eq
  have e2 : Module.finrank k (x' ⊗ W ⟶ 𝟙_ C) = Module.finrank k (W ⟶ x) :=
    (tensorLeftHomLinearEquiv (k := k) W x x' (𝟙_ C)).finrank_eq.trans
      (Linear.homCongr k (Iso.refl W) (ρ_ x)).finrank_eq
  rw [← e1, e2]

variable {A : Type*} [Fintype A] {Y : A → DrinfeldCenter C}

omit [Fintype ι] in
/-- **Multiplicities under the forgetful functor.** The multiplicity of `X j` in the underlying
object of an object `Z` of the Drinfeld centre is the sum over the family `Y` of the centre of
the multiplicity of `Y a` in `Z` times the multiplicity of `X j` in the underlying object of
`Y a`. -/
theorem finrank_hom_forget (h : IsSplitSemisimple k X) (h0 : ∀ i, 𝟙 (X i) ≠ 0)
    (hY : IsSplitSemisimple k Y) (hY0 : ∀ a, 𝟙 (Y a) ≠ 0) (Z : DrinfeldCenter C) (j : ι) :
    Module.finrank k (X j ⟶ (DrinfeldCenter.forget C).obj Z) =
      ∑ a, Module.finrank k (Y a ⟶ Z) *
        Module.finrank k (X j ⟶ (DrinfeldCenter.forget C).obj (Y a)) := by
  have hfin : ∀ a, Module.Finite k (X j ⟶ (DrinfeldCenter.forget C).obj (Y a)) := fun a =>
    (h.decomp _).some.finite_hom h.orth h.scalar h0 j
  exact (hY.decomp Z).some.finrank_hom_map (DrinfeldCenter.forget C) hY.orth hY.scalar hY0 (X j)

/-- **The forgetful functor and tensor products.** For members `Y a`, `Y b` of a finite split
semisimple family of the Drinfeld centre and a member `X i` of a finite split semisimple family
of `C`: the sum over `c` of the multiplicity of `Y c` in `Y a ⊗ Y b` times the multiplicity of
`X i` in the underlying object of `Y c` is the sum over `i₁`, `i₂` of the multiplicities of
`X i₁` and `X i₂` in the underlying objects of `Y a` and `Y b` times the multiplicity of `X i` in
`X i₁ ⊗ X i₂`. -/
theorem sum_finrank_hom_tensor_mul_forget (h : IsSplitSemisimple k X) (h0 : ∀ i, 𝟙 (X i) ≠ 0)
    (hY : IsSplitSemisimple k Y) (hY0 : ∀ a, 𝟙 (Y a) ≠ 0) (a b : A) (i : ι) :
    ∑ c, Module.finrank k (Y c ⟶ Y a ⊗ Y b) *
        Module.finrank k (X i ⟶ (DrinfeldCenter.forget C).obj (Y c)) =
      ∑ i₁, ∑ i₂, Module.finrank k (X i₁ ⟶ (DrinfeldCenter.forget C).obj (Y a)) *
        Module.finrank k (X i₂ ⟶ (DrinfeldCenter.forget C).obj (Y b)) *
          Module.finrank k (X i ⟶ X i₁ ⊗ X i₂) := by
  rw [← finrank_hom_forget h h0 hY hY0 (Y a ⊗ Y b) i]
  change Module.finrank k (X i ⟶ (DrinfeldCenter.forget C).obj (Y a) ⊗
    (DrinfeldCenter.forget C).obj (Y b)) = _
  rw [finrank_hom_tensor_decomp_left h h0]
  refine Finset.sum_congr rfl fun i₁ _ => ?_
  rw [finrank_hom_tensor_decomp_right h h0, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i₂ _ => (mul_assoc _ _ _).symm

omit [Fintype ι] in
/-- **The forgetful functor and duals.** For an exact pairing `(T, T')` of the Drinfeld centre
and an exact pairing `(X i, x')` of `C`, the multiplicity of `x'` in the underlying object of
`T'`, counted by morphisms from `x'`, is the multiplicity of `X i` in the underlying object of
`T`. -/
theorem finrank_hom_forget_dual (h : IsSplitSemisimple k X) (h0 : ∀ i, 𝟙 (X i) ≠ 0)
    (T T' : DrinfeldCenter C) [ExactPairing T T'] (i : ι) (x' : C) [ExactPairing (X i) x'] :
    Module.finrank k (x' ⟶ (DrinfeldCenter.forget C).obj T') =
      Module.finrank k (X i ⟶ (DrinfeldCenter.forget C).obj T) := by
  let _ : ExactPairing ((DrinfeldCenter.forget C).obj T) ((DrinfeldCenter.forget C).obj T') :=
    Functor.Monoidal.mapExactPairing (DrinfeldCenter.forget C) T T'
  rw [finrank_hom_dual (k := k) (X i) x' ((DrinfeldCenter.forget C).obj T)
    ((DrinfeldCenter.forget C).obj T')]
  exact (h.decomp _).some.finrank_hom_comm h.orth h.scalar h0 i

variable (X' : ι → C) [∀ i, ExactPairing (X i) (X' i)] [RigidCategory C]
  [∀ i, HasBiproduct (summand X X' (X i))]

/-- **The induction identity.** For finite split semisimple families `X` of `C` and `Y` of the
Drinfeld centre: the sum over `a` of the products of the multiplicities of `X i` and of `X j` in
the underlying object of `Y a` is the multiplicity of `X j` in `⨁ₜ X' t ⊗ X i ⊗ X t`, the
underlying object of the induction of `X i`. -/
theorem sum_finrank_hom_forget_mul_eq_finrank_indObj (h : IsSplitSemisimple k X)
    (h0 : ∀ i, 𝟙 (X i) ≠ 0) (hY : IsSplitSemisimple k Y) (hY0 : ∀ a, 𝟙 (Y a) ≠ 0) (i j : ι) :
    ∑ a, Module.finrank k (X i ⟶ (DrinfeldCenter.forget C).obj (Y a)) *
        Module.finrank k (X j ⟶ (DrinfeldCenter.forget C).obj (Y a)) =
      ∑ t, Module.finrank k (X j ⟶ X' t ⊗ X i ⊗ X t) := by
  let I : DrinfeldCenter C := induction X' (X i) h
  have h1 := finrank_hom_forget h h0 hY hY0 I j
  have h2 : ∀ a, Module.finrank k (Y a ⟶ I) =
      Module.finrank k (X i ⟶ (DrinfeldCenter.forget C).obj (Y a)) := fun a => by
    rw [← (hY.decomp I).some.finrank_hom_comm hY.orth hY.scalar hY0 a]
    exact finrank_induction_hom X' h (Y a)
  rw [Finset.sum_congr rfl fun a _ => by rw [h2 a]] at h1
  rw [← h1]
  have hfin : ∀ t, Module.Finite k (X j ⟶ summand X X' (X i) t) := fun t =>
    (h.decomp _).some.finite_hom h.orth h.scalar h0 j
  change Module.finrank k (X j ⟶ ⨁ summand X X' (X i)) = _
  exact finrank_hom_biproduct_eq_sum (k := k) (summand X X' (X i)) (X j)

/-- The induction identity with the multiplicity of `X j` in `(X' t ⊗ X i) ⊗ X t` expanded
through the summands `X u` of `X' t ⊗ X i`. -/
theorem sum_finrank_hom_forget_mul' (h : IsSplitSemisimple k X) (h0 : ∀ i, 𝟙 (X i) ≠ 0)
    (hY : IsSplitSemisimple k Y) (hY0 : ∀ a, 𝟙 (Y a) ≠ 0) (i j : ι) :
    ∑ a, Module.finrank k (X i ⟶ (DrinfeldCenter.forget C).obj (Y a)) *
        Module.finrank k (X j ⟶ (DrinfeldCenter.forget C).obj (Y a)) =
      ∑ t, ∑ u, Module.finrank k (X u ⟶ X' t ⊗ X i) * Module.finrank k (X j ⟶ X u ⊗ X t) := by
  rw [sum_finrank_hom_forget_mul_eq_finrank_indObj X' h h0 hY hY0 i j]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← (Linear.homCongr k (Iso.refl (X j)) (α_ (X' t) (X i) (X t))).finrank_eq]
  exact finrank_hom_tensor_decomp_left h h0 (X' t ⊗ X i) (X t) j

end Family

section SimpleClass

variable (k : Type w') [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The multiplicity of the chosen representative of a class `x` of simple objects of `C` in the
underlying object of the chosen representative of a class `z` of simple objects of the Drinfeld
centre of `C`: the matrix of the forgetful functor on the classes of simple objects. -/
noncomputable def forgetMult (z : SimpleClass (DrinfeldCenter C)) (x : SimpleClass C) : ℕ :=
  Module.finrank k (x.out ⟶ (DrinfeldCenter.forget C).obj z.out)

variable [IsFusion k C] [IsFusion k (DrinfeldCenter C)]

open Classical in
/-- **The forgetful functor preserves the unit.** The underlying object of the unit object of
the Drinfeld centre is the unit object of `C`: the class of the unit occurs once in it and no
other class occurs. -/
theorem forgetMult_unit (x : SimpleClass C) :
    forgetMult k (SimpleClass.unit k (DrinfeldCenter C)) x =
      if x = SimpleClass.unit k C then 1 else 0 := by
  have hC : IsFusion k C := inferInstance
  have h := isSplitSemisimple_out k hC
  have hs := IsFusion.simple_unit k (DrinfeldCenter C)
  have hs' := IsFusion.simple_unit k C
  obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso (𝟙_ (DrinfeldCenter C))
  obtain ⟨e'⟩ := SimpleClass.nonempty_out_mk_iso (𝟙_ C)
  have e₁ : (DrinfeldCenter.forget C).obj (SimpleClass.unit k (DrinfeldCenter C)).out ≅
      (SimpleClass.unit k C).out := (DrinfeldCenter.forget C).mapIso e ≪≫ e'.symm
  unfold forgetMult
  rw [(Linear.homCongr k (Iso.refl x.out) e₁).finrank_eq]
  exact finrank_hom_family h.orth h.scalar (fun i => SimpleClass.id_out_ne_zero i) x
    (SimpleClass.unit k C)

/-- **The forgetful functor preserves duals.** The multiplicity of the dual class of `x` in the
underlying object of the dual class of `z` is the multiplicity of `x` in the underlying object
of `z`. -/
theorem forgetMult_dual (z : SimpleClass (DrinfeldCenter C)) (x : SimpleClass C) :
    forgetMult k (SimpleClass.dual k z) (SimpleClass.dual k x) = forgetMult k z x := by
  have hC : IsFusion k C := inferInstance
  have h := isSplitSemisimple_out k hC
  obtain ⟨p⟩ := SimpleClass.nonempty_exactPairing_out_dual k z
  obtain ⟨q⟩ := SimpleClass.nonempty_exactPairing_out_dual k x
  exact finrank_hom_forget_dual h (fun i => SimpleClass.id_out_ne_zero i) z.out
    (SimpleClass.dual k z).out x (SimpleClass.dual k x).out

variable [Fintype (SimpleClass C)] [Fintype (SimpleClass (DrinfeldCenter C))]

/-- **The forgetful functor is monoidal, on multiplicities.** For classes `z`, `z'` of simple
objects of the Drinfeld centre and a class `x` of simple objects of `C`: the sum over the classes
`w` of the centre of the fusion multiplicity of `w` in `z ⊗ z'` times the multiplicity of `x` in
the underlying object of `w` is the sum over the classes `x₁`, `x₂` of `C` of their
multiplicities in the underlying objects of `z` and `z'` times the fusion multiplicity of `x` in
`x₁ ⊗ x₂`. -/
theorem sum_fusionCoeff_mul_forgetMult (z z' : SimpleClass (DrinfeldCenter C))
    (x : SimpleClass C) :
    ∑ w, fusionCoeff k z.out z'.out w.out * forgetMult k w x =
      ∑ x₁ : SimpleClass C, ∑ x₂ : SimpleClass C,
        forgetMult k z x₁ * forgetMult k z' x₂ * fusionCoeff k x₁.out x₂.out x.out := by
  have hC : IsFusion k C := inferInstance
  have hZ : IsFusion k (DrinfeldCenter C) := inferInstance
  exact sum_finrank_hom_tensor_mul_forget (isSplitSemisimple_out k hC)
    (fun i => SimpleClass.id_out_ne_zero i) (isSplitSemisimple_out k hZ)
    (fun a => SimpleClass.id_out_ne_zero a) z z' x

/-- **The induction identity for the matrix of the forgetful functor.** For classes `x`, `y` of
simple objects of `C`: the sum over the classes `z` of simple objects of the Drinfeld centre of
the products of the multiplicities of `x` and of `y` in the underlying object of `z` is the
multiplicity of `y` in `⨁ₜ (t* ⊗ x) ⊗ t`, written with fusion multiplicities as the sum over the
classes `t`, `u` of `N_{t*,x}^u N_{u,t}^y`. -/
theorem sum_forgetMult_mul_forgetMult' (x y : SimpleClass C) :
    ∑ z, forgetMult k z x * forgetMult k z y =
      ∑ t : SimpleClass C, ∑ u : SimpleClass C,
        fusionCoeff k (SimpleClass.dual k t).out x.out u.out *
          fusionCoeff k u.out t.out y.out := by
  have hC : IsFusion k C := inferInstance
  have hZ : IsFusion k (DrinfeldCenter C) := inferInstance
  obtain ⟨R⟩ := IsMultitensor.rigid (k := k) (C := C)
  let X' : SimpleClass C → C := fun t => (SimpleClass.dual k t).out
  let _ : ∀ t : SimpleClass C, ExactPairing t.out (X' t) := fun t =>
    (SimpleClass.nonempty_exactPairing_out_dual k t).some
  have h := isSplitSemisimple_out k hC
  have hY := isSplitSemisimple_out k hZ
  obtain ⟨ab, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  have : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  exact sum_finrank_hom_forget_mul' X' h (fun i => SimpleClass.id_out_ne_zero i) hY
    (fun a => SimpleClass.id_out_ne_zero a) x y

end SimpleClass

end CenterInduction
