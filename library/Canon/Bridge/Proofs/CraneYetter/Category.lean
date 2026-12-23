import Canon.Bridge.Proofs.TensorCat.Fusion
import Canon.Bridge.Proofs.TensorCat.Ribbon
import Canon.CraneYetter.FifteenJ
import Canon.Lemmas.CraneYetter.Splitting
import Canon.Lemmas.TensorCat.EndScalar
import Canon.Lemmas.TensorCat.SemisimpleSpherical
import Canon.Other.Proofs.Category.Modular.Basic
import Canon.Other.Proofs.Category.Ribbon.Pivotal
import Canon.Other.Proofs.Lemmas.StateSum.DouglasReutter
import Canon.Other.Proofs.QuantumInvariant.StateSum.CraneYetter
import Canon.TensorCat.Modular

/-!
# Ribbon fusion categories in the two parts of the library, for the state sums in dimension four

For a ribbon category of `Canon.RibbonCategory` with the twist of a ribbon structure, the traces,
dimensions and splittings of basis vectors of the two parts of the library agree.

## Main results

* `CraneYetter.Bridge.exists_rigidCategory`: right duals extend to duals on both sides.
* `CraneYetter.Bridge.catTrace_eq_ribbonTrace`, `CraneYetter.Bridge.qdim_eq_ribbonScalarDim`:
  traces and dimensions.
* `CraneYetter.Bridge.splitting_eq_splitting`: the splittings of the basis vectors agree.
-/

universe w v u i

namespace CraneYetter.Bridge

open CategoryTheory MonoidalCategory Limits TensorCat

variable {C : Type u} [Category.{v} C]

variable [MonoidalCategory C]

/-- Some rigid structure extends given right duals, when the category has duals on both
sides. -/
theorem exists_rigidCategory [R : RightRigidCategory C] (h : Nonempty (RigidCategory C)) :
    ∃ S : RigidCategory C, S.toRightRigidCategory = R :=
  ⟨{ toRightRigidCategory := R, toLeftRigidCategory := h.some.toLeftRigidCategory }, rfl⟩

variable [BraidedCategory C] [RightRigidCategory C]

variable [Canon.RibbonCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- The trace of the pivotal structure of a ribbon category is the trace of its twist. -/
theorem catTrace_eq_ribbonTrace
    (hθ : ∀ X : C, (Canon.RibbonCategory.twist X).hom = θ.hom.app X) {X : C} (f : X ⟶ X) :
    Canon.catTrace f = ribbonTrace θ f := by
  show Canon.leftQuantumTrace
    (f ≫ (Canon.RibbonCategory.twist X).hom ≫ Canon.drinfeldMorphism X) = _
  rw [hθ]
  rfl

variable {k : Type w} [Field k] [Preadditive C] [Linear k C]

/-- The dimensions of the two parts of the library agree. -/
theorem qdim_eq_ribbonScalarDim [Canon.HasScalarEnd_o k (𝟙_ C)]
    (hθ : ∀ X : C, (Canon.RibbonCategory.twist X).hom = θ.hom.app X) (X : C) :
    Canon.qdim k X = ribbonScalarDim k θ X := by
  rw [Canon.qdim, TensorCat.otherEndScalar_eq k, ← Canon.catTrace_id, catTrace_eq_ribbonTrace hθ]
  rfl

variable [MonoidalPreadditive C] [MonoidalLinear k C]
  [Canon.IsFiniteSemisimpleSpherical k C] {ι : Type i} {J : ι → C}

open Classical in
/-- In a complete family the splittings of the two parts of the library of a basis vector agree. -/
theorem splitting_eq_splitting [Fintype ι]
    (hJ : Canon.IsCompleteSimpleFamily k J) (B : Canon.StateSum.VertexBases k J)
    {a b c : ι} (n : Fin (Module.finrank k (J a ⊗ J b ⟶ J c))) :
    Canon.StateSum.splitting k J B a b c n = fifteenJ.splitting k (B a b c) n := by
  have := hJ.hasScalarEnd c
  have hc : Canon.qdim k (J c) ≠ 0 := Canon.StateSum.qdim_family_ne_zero hJ c
  have key : ∀ (g : J c ⟶ J a ⊗ J b) (m : Fin (Module.finrank k (J a ⊗ J b ⟶ J c))),
      Canon.StateSum.homTracePairing k (J a ⊗ J b) (J c) (B a b c m) g =
        Canon.endScalar k (g ≫ B a b c m) * Canon.qdim k (J c) := by
    intro g m
    show Canon.endScalar k (Canon.catTrace _) = _
    rw [Canon.catTrace_comp_comm]
    conv_lhs => rw [← Canon.endScalar_smul_id (k := k) (g ≫ B a b c m), Canon.catTrace_smul,
      Canon.endScalar_smul, Canon.catTrace_id]
    rfl
  have hs : ∀ m, Canon.StateSum.splitting k J B a b c n ≫ B a b c m =
      if m = n then 𝟙 (J c) else 0 := by
    intro m
    have h := Canon.pairing_pairingDualBasis
      (Canon.StateSum.homTracePairing k (J a ⊗ J b) (J c))
      (Canon.StateSum.homTracePairing_flip_bijective k _ _) (B a b c) m n
    rw [key] at h
    have h' : Canon.endScalar k (Canon.StateSum.splitting k J B a b c n ≫ B a b c m) =
        if m = n then 1 else 0 := by
      rw [Canon.StateSum.splitting, Linear.smul_comp, Canon.endScalar_smul, mul_comm]
      exact h
    rw [Canon.endScalar_eq_iff.1 h']
    split_ifs <;> simp
  have huniq : ∀ s : J c ⟶ J a ⊗ J b,
      (∀ m, s ≫ B a b c m = if m = n then 𝟙 (J c) else 0) →
        s = Canon.StateSum.splitting k J B a b c n := by
    intro s h
    rw [← sub_eq_zero]
    refine (Canon.StateSum.homTracePairing_flip_bijective k (J a ⊗ J b) (J c)).1 ?_
    refine (B a b c).ext fun m => ?_
    rw [LinearMap.flip_apply, LinearMap.flip_apply, key, key, Preadditive.sub_comp, h m, hs m,
      sub_self, zero_comp]
  have h : ∃! s : J c ⟶ J a ⊗ J b, ∀ m, s ≫ B a b c m = if m = n then 𝟙 (J c) else 0 :=
    ⟨_, hs, huniq⟩
  unfold fifteenJ.splitting
  split
  case isFalse h' => exact absurd (by convert h) h'
  case isTrue h' =>
    exact (huniq _ fun m => by convert h'.choose_spec.1 m).symm

end CraneYetter.Bridge
