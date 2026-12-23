import Canon.Lemmas.Bicategory.Presemisimple.HomDimUniform
import Canon.Lemmas.HigherFusion.FusionTwo.UnitEnd
import Canon.Lemmas.TensorCat.GlobalDimPositive

/-!
# The dimension of a finite presemisimple 2-category through global dimensions

Over an algebraically closed field the endomorphisms of a simple object of a finite presemisimple
2-category form a fusion category.  The dimension that the 2-category gives them is the global
dimension of this fusion category, so it is not zero in characteristic zero, and the dimension of
the 2-category adds up the reciprocals over one simple object of each component.

## Main results

* `CategoryTheory.Bicategory.IsFinitePresemisimple.homDim_self_eq_globalDim`
* `CategoryTheory.Bicategory.IsFinitePresemisimple.homDim_self_ne_zero`
* `CategoryTheory.Bicategory.IsFinitePresemisimple.dim_eq_sum`
-/

universe w' w v u

namespace CategoryTheory.Bicategory

open MonoidalCategory

section

variable {B : Type u} [Bicategory.{w, v} B] {a : B}

/-- An exact pairing of 1-endomorphisms is an adjunction between them. -/
def adjunctionEnd (f g : EndMonoidal a) [ExactPairing f g] :
    Adjunction (B := B) (a := a) (b := a) f g where
  unit := η_ f g
  counit := ε_ f g
  left_triangle := by
    have h := ExactPairing.evaluation_coevaluation f g
    simp only [leftZigzag, bicategoricalComp, BicategoricalCoherence.iso,
      Iso.trans_hom, Iso.refl_hom, whiskerRightIso_hom, Category.comp_id,
      id_whiskerRight]
    exact h
  right_triangle := by
    have h := ExactPairing.coevaluation_evaluation f g
    simp only [rightZigzag, bicategoricalComp, BicategoricalCoherence.iso,
      Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerRightIso_hom,
      Category.id_comp, id_whiskerRight]
    exact h

end

namespace IsFinitePresemisimple

variable {C : Type u} [Bicategory.{w, v} C] [∀ a b : C, Preadditive (a ⟶ b)]
  {k : Type w'} [Field k] [∀ a b : C, Linear k (a ⟶ b)] [LocallyLinear k C]
  [hC : IsFinitePresemisimple k C] [IsAlgClosed k] {X : C}

include hC in
/-- The category of endomorphisms of a simple object is fusion. -/
theorem isFusion_end (hX : IsSimple X) : TensorCat.IsFusion k (EndMonoidal X) where
  toIsMultifusion := HigherFusion.isMultifusion_end (hC.isFiniteSemisimple X X) fun f =>
    let ⟨_, h, _⟩ := hC.presemisimple
    h f
  unit_end := by
    have := hC.presemisimple.simple_id_of_isSimple hX
    have := isPresemisimple_hom (k := k) X X
    have : Module.Finite k (End (𝟙 X)) := (hC.isFiniteSemisimple X X).2.1 _ _
    exact bijective_algebraMap_end_of_simple k (𝟙 X)

include hC in
/-- The squared norm of a simple 1-endomorphism of a simple object is that of the object of the
fusion category of endomorphisms. -/
theorem squaredNorm_end (hX : IsSimple X) [RightRigidCategory (EndMonoidal X)]
    (f : EndMonoidal X) [Simple f] :
    haveI := isFusion_end (k := k) hX
    Bicategory.squaredNorm k (A := X) (B := X) f = TensorCat.squaredNorm k f := by
  have := isFusion_end (k := k) hX
  have hu := TensorCat.IsFusion.unit_end (k := k) (C := EndMonoidal X)
  have h0 : 𝟙 (𝟙_ (EndMonoidal X)) ≠ 0 := TensorCat.id_ne_zero_of_bijective_algebraMap hu
  obtain ⟨ψ⟩ := TensorCat.nonempty_iso_rightDual_rightDual k f
  have hs (g : 𝟙 X ⟶ 𝟙 X) : Bicategory.endScalar k g =
      TensorCat.endScalar k (X := 𝟙_ (EndMonoidal X)) g := by
    obtain ⟨c, rfl⟩ := TensorCat.exists_smul_id_eq hu g
    rw [TensorCat.endScalar_smul_id k h0]
    exact Bicategory.endScalar_smul_id k h0 c
  rw [Bicategory.squaredNorm_eq_squaredNormWith k LocallyLinear.whiskerLeft_smul
    LocallyLinear.smul_whiskerRight (adjunctionEnd f (fᘁ : EndMonoidal X))
    (adjunctionEnd (fᘁ : EndMonoidal X) ((fᘁ : EndMonoidal X)ᘁ : EndMonoidal X)) ψ
    fun φ => exists_eq_smul_id _ φ, TensorCat.squaredNorm_eq_squaredNormOf k f ψ]
  exact congrArg₂ (· * ·) (hs _) (hs _)

include hC in
/-- **The dimension of the category of endomorphisms** of a simple object is the global dimension of
this fusion category. -/
theorem homDim_self_eq_globalDim (hX : IsSimple X) [RightRigidCategory (EndMonoidal X)] :
    haveI := isFusion_end (k := k) hX
    homDim k X X = TensorCat.globalDim k (EndMonoidal X) := by
  have := isFusion_end (k := k) hX
  have := TensorCat.SimpleClass.finite_of_isFiniteAbelian k (EndMonoidal X)
  have := Fintype.ofFinite (TensorCat.SimpleClass (EndMonoidal X))
  rw [Bicategory.homDim_eq_sum k LocallyLinear.whiskerLeft_smul LocallyLinear.smul_whiskerRight
    (ι := TensorCat.SimpleClass (EndMonoidal X)) (fun a => a.out)
    (fun a => TensorCat.SimpleClass.simple_out a)
    (fun _ _ h => TensorCat.SimpleClass.eq_of_nonempty_out_iso h)
    (fun g hg => ⟨@TensorCat.SimpleClass.mk _ _ _ g hg,
      ⟨(@TensorCat.SimpleClass.nonempty_out_mk_iso _ _ _ g hg).some.symm⟩⟩)
    fun a φ => exists_eq_smul_id _ φ, TensorCat.globalDim_eq_finsum, finsum_eq_sum_of_fintype]
  exact Finset.sum_congr rfl fun a _ => squaredNorm_end hX a.out

include hC in
/-- **In characteristic zero the dimension of the endomorphisms of a simple object is not zero.** -/
theorem homDim_self_ne_zero [CharZero k] (hX : IsSimple X) : homDim k X X ≠ 0 := by
  have := isFusion_end (k := k) hX
  obtain ⟨R⟩ := HigherFusion.nonempty_rigidCategory_end (a := X) fun f =>
    let ⟨_, h, _⟩ := hC.presemisimple
    h f
  rw [homDim_self_eq_globalDim hX]
  intro h
  obtain ⟨r, hr, hr'⟩ := TensorCat.isTotallyPositive_globalDim k (EndMonoidal X) 0
    (by rw [h, minpoly.zero, Polynomial.aeval_X])
  exact hr.ne' (Complex.ofReal_eq_zero.1 hr'.symm)

include hC in
/-- **The dimension of a finite presemisimple 2-category** is the sum of `1 / dim (End x)` over one
simple object `x` of each component, whichever are chosen. -/
theorem dim_eq_sum {ι : Type*} [Fintype ι] {x : ι → {X : C // IsSimple X}}
    (hx : Function.Bijective fun i => (Quot.mk SameComponent (x i) : SimpleComponents C)) :
    dim C k = ∑ i, (homDim k (x i).1 (x i).1)⁻¹ := by
  rw [dim, ← finsum_eq_sum_of_fintype]
  exact (finsum_eq_of_bijective _ hx fun i => by rw [componentDim_mk]).symm

end IsFinitePresemisimple

end CategoryTheory.Bicategory
