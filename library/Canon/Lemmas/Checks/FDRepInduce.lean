import Canon.Algebra.ExtendScalars
import Canon.Hopf.FDRep.Induce
import Canon.Lemmas.Algebra.ExtendScalars
import Canon.Lemmas.Checks.FDRep

/-!
# Induced representations and extension of scalars

Let `φ : A → B` be a morphism of algebras over a field, with `B` finite-dimensional.  Induction of
finite-dimensional representations along `φ` is the functor `B ⊗_A -` of modules, restricted to
finite-dimensional ones.

## Main result

* `Checks.FDRep.exists_induce_iso`
-/

universe u v

open CategoryTheory TensorProduct Hopf.FDRep

namespace Checks.FDRep

variable {k : Type u} {A : Type v} {B : Type u} [Field k] [Ring A] [Algebra k A] [Ring B]
  [Algebra k B] [FiniteDimensional k B] (φ : A →ₐ[k] B)

section Space

variable (X : Hopf.FDRep k A)

/-- The map from `B ⊗_A X` to the induced representation, with `b ⊗ x ↦ b ⊗ x`. -/
noncomputable def toInduced :
    letI := moduleOf X
    letI := moduleOf (inducedObj φ X)
    ExtendScalars φ X.V →ₗ[B] InducedSpace φ X :=
  letI := moduleOf X
  letI := moduleOf (inducedObj φ X)
  ExtendScalars.lift φ (inducedMk φ X 1).toAddMonoidHom fun a x => by
    change inducedMk φ X 1 (X.ρ a x) = inducedMk φ X (φ a * 1) x
    refine ((Submodule.Quotient.eq _).2 ?_).symm
    exact Submodule.subset_span ⟨(1, a, x), by simp⟩

/-- The map sends `b ⊗ x` to `b ⊗ x`. -/
theorem toInduced_tmul (b : B) (x : X.V) :
    letI := moduleOf X
    toInduced φ X (ExtendScalars.tmul φ b x) = inducedMk φ X b x := by
  let _ := moduleOf X
  let _ := moduleOf (inducedObj φ X)
  rw [ExtendScalars.tmul_eq_smul_mk, map_smul, toInduced, ExtendScalars.lift_mk]
  exact congrArg (fun c => inducedMk φ X c x) (mul_one b)

omit [FiniteDimensional k B] in
/-- There is a map back, with `b ⊗ x ↦ b ⊗ x`. -/
theorem exists_fromInduced :
    letI := moduleOf X
    ∃ g : InducedSpace φ X →+ ExtendScalars φ X.V,
      ∀ b x, g (inducedMk φ X b x) = ExtendScalars.tmul φ b x := by
  let _ := moduleOf X
  let _ : Module k (ExtendScalars φ X.V) := Module.compHom _ (algebraMap k B)
  have hc : ∀ (c : k) (y : ExtendScalars φ X.V), c • y = algebraMap k B c • y := fun _ _ => rfl
  have hx : ∀ (c : k) (x : X.V), c • x = algebraMap k A c • x := fun c x => by
    change _ = X.ρ (algebraMap k A c) x
    rw [AlgHom.commutes, Module.algebraMap_end_apply]
  let β : B →ₗ[k] X.V →ₗ[k] ExtendScalars φ X.V :=
    LinearMap.mk₂ k (ExtendScalars.tmul φ)
      (fun a b x => by
        rw [ExtendScalars.tmul_eq_smul_mk, ExtendScalars.tmul_eq_smul_mk,
          ExtendScalars.tmul_eq_smul_mk, add_smul])
      (fun c b x => by rw [hc, ExtendScalars.smul_tmul, Algebra.smul_def])
      (ExtendScalars.tmul_add φ)
      (fun c b x => by
        rw [hc, hx, ExtendScalars.tmul_smul, ExtendScalars.smul_tmul, AlgHom.commutes,
          Algebra.commutes])
  refine ⟨((inducedRelations φ X).liftQ (TensorProduct.lift β) ?_).toAddMonoidHom, fun b x => rfl⟩
  rw [inducedRelations, Submodule.span_le]
  rintro _ ⟨⟨b, a, x⟩, rfl⟩
  exact (LinearMap.map_sub _ _ _).trans (sub_eq_zero.2 (ExtendScalars.tmul_smul φ b a x).symm)

/-- The map is bijective. -/
theorem bijective_toInduced :
    letI := moduleOf X
    Function.Bijective (toInduced φ X) := by
  let _ := moduleOf X
  let _ := moduleOf (inducedObj φ X)
  obtain ⟨g, hg⟩ := exists_fromInduced φ X
  refine ⟨Function.LeftInverse.injective (g := g) fun y => ?_, fun y => ?_⟩
  · induction y using ExtendScalars.induction_on φ with
    | h0 => rw [map_zero, map_zero]
    | hmk b x => rw [← ExtendScalars.tmul_eq_smul_mk, toInduced_tmul, hg]
    | hadd x y hx hy => rw [map_add, map_add, hx, hy]
  · obtain ⟨t, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | tmul b x => exact ⟨ExtendScalars.tmul φ b x, toInduced_tmul φ X b x⟩
    | add x y hx hy =>
      obtain ⟨x', hx⟩ := hx
      obtain ⟨y', hy⟩ := hy
      exact ⟨x' + y', by rw [map_add, hx, hy]; rfl⟩

/-- The induced representation as a module: an isomorphism with `B ⊗_A X`. -/
noncomputable def inducedIso :
    (toFGModule k A ⋙ forget₂ (FGModuleCat.{u} A) (ModuleCat.{u} A) ⋙
        ExtendScalars.functor φ).obj X ≅
      (Hopf.FDRep.induce φ ⋙ toFGModule k B ⋙
        forget₂ (FGModuleCat.{u} B) (ModuleCat.{u} B)).obj X :=
  letI := moduleOf X
  letI := moduleOf (inducedObj φ X)
  LinearEquiv.toModuleIso (LinearEquiv.ofBijective (toInduced φ X) (bijective_toInduced φ X))

end Space

attribute [local instance] moduleOf in
/-- Induction of finite-dimensional representations is the restriction of the functor `B ⊗_A -` of
modules. -/
theorem exists_induce_iso :
    ∃ e : toFGModule k A ⋙ forget₂ (FGModuleCat.{u} A) (ModuleCat.{u} A) ⋙
        ExtendScalars.functor φ ≅
      Hopf.FDRep.induce φ ⋙ toFGModule k B ⋙ forget₂ (FGModuleCat.{u} B) (ModuleCat.{u} B),
      ∀ (X : Hopf.FDRep k A) (b : B) (x : X.V),
        (e.hom.app X).hom (ExtendScalars.tmul φ b x) = inducedMk φ X b x := by
  refine ⟨NatIso.ofComponents (inducedIso φ) fun {X Y} f => ?_, fun X b x =>
    toInduced_tmul φ X b x⟩
  let _ := moduleOf X
  let _ := moduleOf Y
  let _ := moduleOf (inducedObj φ Y)
  refine ModuleCat.hom_ext (ExtendScalars.hom_ext φ fun x => ?_)
  exact (toInduced_tmul φ Y 1 (f.1 x)).trans
    (congrArg (((Hopf.FDRep.induce φ).map f).1) (toInduced_tmul φ X 1 x)).symm

end Checks.FDRep
