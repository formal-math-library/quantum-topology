/-
The Müger centre of `C_A` from the monodromy around the pipes.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Fusion
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.KirbyColour
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Transparent.PipeTrace
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Twist
import Canon.Lemmas.TensorCat.MugerCenterSimple
import Canon.Lemmas.TensorCat.RibbonScalarDim

/-!
# The Müger centre of `C_A` is trivial

Summed over the simple objects of `C_A`, the monodromy with a transparent simple object `X` has
trace `d(X)` times the dimension of `C_A`.  Through the objects that represent `x ↦ (x ⟶ a)`,
the pipes, the same sum is one over the simple objects `a` of `C` of traces around pipes, which
vanishes when `X` has no morphisms to the unit.  So every transparent simple object is the unit if
the dimension of `C_A` is not zero.

## Main results

* `FieldTheoryResults.Orbifold.sum_dim_mul_ribbonTrace_pipe_eq_of_transparent`: the sum over the pipes.
* `FieldTheoryResults.Orbifold.hasTrivialMugerCenter_of_pipeMonodromy`: the criterion.
-/

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

open CategoryTheory MonoidalCategory DefectTQFT DefectTQFT.SpecialOrbifoldDatum

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [IsIdempotentComplete C] {k : Type w} [Field k] [IsAlgClosed k]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [TensorCat.IsFusion k C] {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ}

attribute [local instance] CrossingObject.monoidalCategory CrossingObject.braidedCategory
  CrossingObject.rightRigidCategory

open TensorCat in
/-- **The weighted traces of a transparent object around all pipes** sum to `(tr ψ⁴)²` times its
dimension and that of `C_A`, given objects that represent `x ↦ (x ⟶ a)` whose weighted
monodromy with it has that trace. -/
theorem sum_dim_mul_ribbonTrace_pipe_eq_of_transparent (hC : IsPremodular k θ) (hD : D.IsSimple)
    {X : D.CrossingObject} (hXt : mugerCenter D.CrossingObject X) (R : C → D.CrossingObject)
    (φ : ∀ a (Y : D.CrossingObject), (Y ⟶ R a) ≃ₗ[k] (Y.X ⟶ a))
    (hφ : ∀ a (Y Z : D.CrossingObject) (u : Y ⟶ Z) (f : Z ⟶ R a),
      φ a Y (u ≫ f) = u.1 ≫ φ a Z f)
    (fo : X.X ⊗ (D.Tᘁ : C) ⟶ (D.Tᘁ : C) ⊗ X.X)
    (gi go : (D.Tᘁ : C) ⊗ X.X ⟶ X.X ⊗ (D.Tᘁ : C))
    (h : ∀ a, endScalar k (ribbonTrace (orbifoldTwist D)
          (((β_ X (R a)).hom ≫ (β_ (R a) X).hom) ≫ X ◁ weightEndo (φ a))) •
          ribbonTrace θ (D.psi.hom ≫ D.psi.hom ≫ D.psi.hom ≫ D.psi.hom) =
        ribbonTrace θ (pipeFront X fo a ≫ pipeBack X gi go a))
    [Fintype (SimpleClass C)] :
    ∑ a : SimpleClass C, ribbonScalarDim k θ a.out *
        endScalar k (ribbonTrace θ (pipeFront X fo a.out ≫ pipeBack X gi go a.out)) =
      endScalar k (ribbonTrace θ (D.psi.hom ≫ D.psi.hom ≫ D.psi.hom ≫ D.psi.hom)) ^ 2 *
        ribbonScalarDim k (orbifoldTwist D) X * premodularDim k (orbifoldTwist D) := by
  have := isFusion_crossingObject D hD
  have := CrossingObject.monoidalPreadditive (D := D)
  have := CrossingObject.monoidalLinear (D := D)
  have hA : IsPremodular k (orbifoldTwist D) := ⟨inferInstance, isRibbon_orbifoldTwist D hD⟩
  have : Finite (SimpleClass D.CrossingObject) :=
    SimpleClass.finite_of_isFiniteAbelian k D.CrossingObject
  have := Fintype.ofFinite (SimpleClass D.CrossingObject)
  obtain ⟨tr, htr, -, -, hone, -⟩ := exists_cyclicTrace_of_isPremodular k θ hC
  obtain ⟨trA, htrA, hcycA, -, -, -⟩ :=
    exists_cyclicTrace_of_isPremodular k (orbifoldTwist D) hA
  let T : ∀ A : D.CrossingObject, (A ⟶ A) →ₗ[k] k := fun A =>
    { toFun := fun f => trA (X ⊗ A) (((β_ X A).hom ≫ (β_ A X).hom) ≫ X ◁ f)
      map_add' := fun f g => by rw [MonoidalPreadditive.whiskerLeft_add, Preadditive.comp_add,
        map_add]
      map_smul' := fun c f => by
        rw [MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, map_smul, RingHom.id_apply] }
  have hT : ∀ (A B : D.CrossingObject) (f : A ⟶ B) (g : B ⟶ A),
      T A (f ≫ g) = T B (g ≫ f) := fun A B f g => by
    change trA _ _ = trA _ _
    have e : ((β_ X A).hom ≫ (β_ A X).hom) ≫ X ◁ f =
        X ◁ f ≫ (β_ X B).hom ≫ (β_ B X).hom := by
      rw [Category.assoc, ← BraidedCategory.braiding_naturality_left, ← Category.assoc,
        ← BraidedCategory.braiding_naturality_right, Category.assoc]
    rw [MonoidalCategory.whiskerLeft_comp, ← Category.assoc, e, Category.assoc, hcycA]
    simp
  have key := sum_dim_smul_eq_sum_weight_smul hC (fun a => R a.out) (fun a => φ a.out)
    (fun a => hφ a.out) T hT
  let t := endScalar k (ribbonTrace θ (D.psi.hom ≫ D.psi.hom ≫ D.psi.hom ≫ D.psi.hom))
  have hne1 : 𝟙 (𝟙_ C) ≠ 0 := fun e => hD.ribbonTrace_psi_ne_zero
    ((Category.comp_id _).symm.trans (by rw [e, Limits.comp_zero]))
  have hsmul : ∀ (c : k) (z : 𝟙_ C ⟶ 𝟙_ C), endScalar k (c • z) = c * endScalar k z := fun c z => by
    conv_lhs => rw [← endScalar_smul_self k ⟨_, (hone z).symm⟩, smul_smul,
      endScalar_smul_id k hne1]
  have lhs : ∀ a : SimpleClass C, T (R a.out) (weightEndo (φ a.out)) * t =
      endScalar k (ribbonTrace θ
        (pipeFront X fo a.out ≫ pipeBack X gi go a.out)) := fun a => by
    rw [← h a.out, hsmul, ← htrA]
    rfl
  -- the sum over the simple objects is the dimension
  have rhs : ∀ x : SimpleClass D.CrossingObject,
      endScalar k (ribbonTrace θ x.out.weightSq) • T x.out (𝟙 x.out) =
        t * ribbonScalarDim k (orbifoldTwist D) X *
          ribbonScalarDim k (orbifoldTwist D) x.out ^ 2 := fun x => by
    have h1 : T x.out (𝟙 x.out) = ribbonScalarDim k (orbifoldTwist D) X *
        ribbonScalarDim k (orbifoldTwist D) x.out := by
      change trA _ _ = _
      rw [show (β_ X x.out).hom ≫ (β_ x.out X).hom = 𝟙 _ from (mugerCenter_iff _).1 hXt x.out,
        MonoidalCategory.whiskerLeft_id, Category.comp_id, htrA]
      change endScalar k (ribbonDim (orbifoldTwist D) (X ⊗ x.out)) = _
      rw [ribbonDim_tensor (isRibbon_orbifoldTwist D hD).1,
        endScalar_comp hD.bijective_algebraMap_unitObject]
      rfl
    have h2 : endScalar k (ribbonTrace θ x.out.weightSq) =
        ribbonScalarDim k (orbifoldTwist D) x.out * t := by
      rw [← Category.id_comp x.out.weightSq, ← CrossingObject.id_fst,
        ← smul_ribbonTrace_psi_eq hD, hsmul]
      rfl
    rw [h1, h2, smul_eq_mul]
    ring
  simp only [← lhs, ← mul_assoc, ← Finset.sum_mul]
  simp only [smul_eq_mul] at key rhs
  rw [key, Finset.sum_congr rfl fun x _ => rhs x, ← Finset.mul_sum, hA.premodularDim_eq,
    premodularDimAux, finsum_eq_sum_of_fintype]
  ring

open TensorCat in
/-- **The Müger centre of `C_A` is trivial** if its dimension is not zero, given objects that
represent `x ↦ (x ⟶ a)` whose weighted monodromy with every object has the trace of that object
around a pipe. -/
theorem hasTrivialMugerCenter_of_pipeMonodromy (hC : IsModular k θ) (hD : D.IsSimple)
    (hdim : premodularDim k (orbifoldTwist D) ≠ 0) (R : C → D.CrossingObject)
    (φ : ∀ a (X : D.CrossingObject), (X ⟶ R a) ≃ₗ[k] (X.X ⟶ a))
    (hφ : ∀ a (X Y : D.CrossingObject) (u : X ⟶ Y) (f : Y ⟶ R a),
      φ a X (u ≫ f) = u.1 ≫ φ a Y f)
    (fo : ∀ X : D.CrossingObject, X.X ⊗ (D.Tᘁ : C) ⟶ (D.Tᘁ : C) ⊗ X.X)
    (gi go : ∀ X : D.CrossingObject, (D.Tᘁ : C) ⊗ X.X ⟶ X.X ⊗ (D.Tᘁ : C))
    (h : ∀ (X : D.CrossingObject) a,
      endScalar k (ribbonTrace (orbifoldTwist D)
          (((β_ X (R a)).hom ≫ (β_ (R a) X).hom) ≫ X ◁ weightEndo (φ a))) •
          ribbonTrace θ (D.psi.hom ≫ D.psi.hom ≫ D.psi.hom ≫ D.psi.hom) =
        ribbonTrace θ (pipeFront X (fo X) a ≫ pipeBack X (gi X) (go X) a)) :
    HasTrivialMugerCenter D.CrossingObject := by
  have := isFusion_crossingObject D hD
  have := CrossingObject.monoidalPreadditive (D := D)
  have := CrossingObject.monoidalLinear (D := D)
  have hA : IsPremodular k (orbifoldTwist D) := ⟨inferInstance, isRibbon_orbifoldTwist D hD⟩
  have : Simple (𝟙_ D.CrossingObject) := simple_unit_of_isSemisimple k
  rw [hasTrivialMugerCenter_iff_forall_simple k]
  intro X hXs hXt
  by_contra hne
  have := (CrossingObject.isFiniteAbelian D).toIsLocallyFinite
  have : Limits.HasKernels D.CrossingObject := by
    obtain ⟨a', ha'⟩ := IsLocallyFinite.abelian (k := k) (C := D.CrossingObject)
    rw [← ha']
    exact a'.has_kernels
  have hX : ∀ u : X ⟶ D.unitObject, u = 0 := fun u => by
    by_contra hu
    have : IsIso (u : X ⟶ 𝟙_ D.CrossingObject) := isIso_of_hom_simple hu
    exact hne ⟨asIso (u : X ⟶ 𝟙_ D.CrossingObject)⟩
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have := Fintype.ofFinite (SimpleClass C)
  have key := sum_dim_mul_ribbonTrace_pipe_eq_of_transparent hC.1 hD hXt R φ hφ (fo X) (gi X)
    (go X) (h X)
  rw [sum_dim_mul_ribbonTrace_pipeFront_pipeBack_eq_zero X hC hX (fo X) (gi X) (go X)] at key
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hD.endScalar_psi_ne_zero)
    (ribbonScalarDim_ne_zero k (orbifoldTwist D) X)) hdim key.symm

end FieldTheoryResults.Orbifold

end
