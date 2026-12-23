import Canon.Other.Proofs.Lemmas.Category.Modular.GaussSum
import Canon.Other.Proofs.Lemmas.Category.Modular.Encircling

/-!
# The twisted Kirby colour round an object

In a modular category the loop in the colour `∑ θ(U) dim U • U` round an object is the Gauss sum
times its inverse twist, and the loop in the colour `∑ θ(U)⁻¹ dim U • U` is the other Gauss sum
times its twist. Both are natural, so it is enough to compare them on simple objects, where they
are columns of the S-matrix.

## Main results

* `Canon.RibbonValue.sum_twist_qdim_smul_monodromyTrace`
* `Canon.RibbonValue.sum_twist_inv_qdim_smul_monodromyTrace`
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon.RibbonValue

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsModularCategory k C]
  [∀ s : SimpleClass C, HasScalarEnd_o k s.rep] [Fintype (SimpleClass C)]

omit [IsModularCategory k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [∀ s : SimpleClass C, HasScalarEnd_o k s.rep] in
/-- The weighted loops round objects commute with all morphisms. -/
theorem sum_smul_monodromyTrace_naturality (w : SimpleClass C → k) {U V : C} (f : U ⟶ V) :
    (f ≫ ∑ s : SimpleClass C, w s • rightPartialTrace s.rep ((β_ V s.rep).hom ≫ (β_ s.rep V).hom))
      = (∑ s : SimpleClass C,
          w s • rightPartialTrace s.rep ((β_ U s.rep).hom ≫ (β_ s.rep U).hom)) ≫ f := by
  simp only [Preadditive.comp_sum, Preadditive.sum_comp, Linear.comp_smul, Linear.smul_comp]
  refine Finset.sum_congr rfl fun s _ => congrArg _ ?_
  have e : f ▷ s.rep ≫ ((β_ V s.rep).hom ≫ (β_ s.rep V).hom) ≫ (𝟙 V) ▷ s.rep =
      (𝟙 U) ▷ s.rep ≫ ((β_ U s.rep).hom ≫ (β_ s.rep U).hom) ≫ f ▷ s.rep := by
    simp
  have h := congrArg (rightPartialTrace s.rep) e
  rwa [rightPartialTrace_naturality, rightPartialTrace_naturality, Category.comp_id,
    Category.id_comp] at h

/-- Weighted loops that agree with a natural endomorphism on the simple objects agree with it
everywhere. -/
theorem sum_smul_monodromyTrace_eq (w : SimpleClass C → k) (θ : ∀ U : C, U ⟶ U)
    (hθ : ∀ {U V : C} (f : U ⟶ V), f ≫ θ V = θ U ≫ f) (c : SimpleClass C → k)
    (hc : ∀ t : SimpleClass C, θ t.rep = c t • 𝟙 t.rep)
    (h : ∀ t : SimpleClass C, ∑ s : SimpleClass C, w s * sMatrix k C t s = c t * qdim k t.rep)
    (S : C) :
    ∑ s : SimpleClass C, w s • rightPartialTrace s.rep ((β_ S s.rep).hom ≫ (β_ s.rep S).hom) =
      θ S := by
  classical
  have := isFiniteSemisimpleSpherical_of_isFusionCategory k (C := C)
  have := simple_unit k (C := C)
  rw [← sub_eq_zero]
  refine (isCompleteSimpleFamily_rep k).eq_zero_of_forall_comp_left fun t p => ?_
  rw [Preadditive.comp_sub, sub_eq_zero, sum_smul_monodromyTrace_naturality, hθ p]
  refine congrArg (· ≫ p) ?_
  simp only [rightPartialTrace_monodromy k, smul_smul, ← Finset.sum_smul, hc t]
  refine congrArg (· • 𝟙 t.rep) (mul_right_cancel₀ (qdim_ne_zero (k := k) t.rep (id_nonzero _)) ?_)
  rw [Finset.sum_mul, ← h t]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [sMatrix, Matrix.of_apply, hopfLinkScalar_eq_loopScalar_mul, mul_assoc]

/-- The loop in the twisted Kirby colour is the Gauss sum times the inverse twist. -/
theorem sum_twist_qdim_smul_monodromyTrace (S : C) :
    ∑ s : SimpleClass C, (twistScalar k s.rep * qdim k s.rep) •
        rightPartialTrace s.rep ((β_ S s.rep).hom ≫ (β_ s.rep S).hom) =
      gaussSum k C • (RibbonCategory.twist S).inv := by
  refine sum_smul_monodromyTrace_eq _ (fun U => gaussSum k C • (RibbonCategory.twist U).inv)
    (fun f => ?_) (fun t => gaussSum k C * (twistScalar k t.rep)⁻¹) (fun t => ?_) (fun t => ?_) S
  · have hn : f ≫ (RibbonCategory.twist _).inv = (RibbonCategory.twist _).inv ≫ f := by
      rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
      exact (RibbonCategory.twist_naturality f).symm
    simp only [Linear.comp_smul, Linear.smul_comp, hn]
  · have hi : (RibbonCategory.twist t.rep).inv = (twistScalar k t.rep)⁻¹ • 𝟙 t.rep := by
      rw [← cancel_mono (RibbonCategory.twist t.rep).hom, Iso.inv_hom_id,
        twist_eq_smul (k := k) t.rep, Linear.smul_comp, Category.id_comp, smul_smul,
        inv_mul_cancel₀ (twistScalar_ne_zero _), one_smul]
    simp only [hi, smul_smul]
  · refine mul_right_cancel₀ (twistScalar_ne_zero (k := k) t.rep) ?_
    simp only [sMatrix_comm t]
    refine Eq.trans ?_ ((sum_twist_mul_qdim_mul_sMatrix (k := k) t).trans ?_)
    · exact congrArg (· * twistScalar k t.rep)
        (Finset.sum_congr (by ext; simp) fun _ _ => rfl)
    · field_simp [twistScalar_ne_zero (k := k) t.rep]

/-- The loop in the inversely twisted Kirby colour is the Gauss sum of the inverse twists times
the twist. -/
theorem sum_twist_inv_qdim_smul_monodromyTrace [IsAlgClosed k] (S : C) :
    ∑ s : SimpleClass C, ((twistScalar k s.rep)⁻¹ * qdim k s.rep) •
        rightPartialTrace s.rep ((β_ S s.rep).hom ≫ (β_ s.rep S).hom) =
      gaussSumInv k C • (RibbonCategory.twist S).hom := by
  refine sum_smul_monodromyTrace_eq _ (fun U => gaussSumInv k C • (RibbonCategory.twist U).hom)
    (fun f => ?_) (fun t => gaussSumInv k C * twistScalar k t.rep) (fun t => ?_) (fun t => ?_) S
  · simp only [Linear.comp_smul, Linear.smul_comp, RibbonCategory.twist_naturality f]
  · simp only [twist_eq_smul (k := k) t.rep, smul_smul]
  · rw [mul_assoc, ← sum_sMatrix_mul_inv_twist_qdim (IsModularCategory.isUnit_sMatrix (k := k)) t]
    exact Finset.sum_congr (by ext; simp) fun s _ => mul_comm _ _

end Canon.RibbonValue

end
