import Canon.Lemmas.ClassicalLanglands.DerivedTensor.BimoduleHom
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.Composite
import Canon.Lemmas.ClassicalLanglands.SixOperations.TransferCompose

/-!
# Composition of transfer bimodules

For `f : X ⟶ Y` and `g : Y ⟶ Z`, composition of differential operators along the maps is a map of
bimodules `D_{X→Y} ⊗_{f⁻¹D_Y} f⁻¹D_{Y→Z} ⟶ D_{X→Z}`.

## Main results

* `ClassicalLanglands.transferComposition`, with `isBimoduleMap_transferComposition`.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry
open ClassicalLanglands.RelativeBimodule (Nhds nhdsOver)

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] {X Y Z : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y) (g : Y ⟶ Z)

/-- The transfer bimodule of a composite, along the composite of the continuous maps. -/
abbrev transferBimoduleComp : RelativeBimodule (f.left.base ≫ g.left.base)
    (differentialOperatorSheaf X).obj (differentialOperatorSheaf Z).obj :=
  transferBimodule (f ≫ g)

/-- Composition, as a pairing of sections of the transfer bimodules. -/
def composePairing {U : X.left.Opens} (V : Nhds f.left.base U) :
    (transferBimodule f).carrier.obj (op U) →+ (transferBimodule g).carrier.obj (op V.1) →+
      (transferBimodule (f ≫ g)).carrier.obj (op U) :=
  composeOperators (f := f) (g := g) (V₀ := V.1) V.2

theorem composePairing_smul {U : X.left.Opens} (V : Nhds f.left.base U)
    (s : (differentialOperatorSheaf X).obj.obj (op U))
    (φ : (transferBimodule f).carrier.obj (op U))
    (ψ : (transferBimodule g).carrier.obj (op V.1)) :
    composePairing f g V (s • φ) ψ = RingHom.id _ s • composePairing f g V φ ψ :=
  OperatorSetting.operators_ext fun _ _ => rfl

theorem composePairing_act {U : X.left.Opens} (V : Nhds f.left.base U)
    (r : (differentialOperatorSheaf Y).obj.obj (op V.1))
    (φ : (transferBimodule f).carrier.obj (op U))
    (ψ : (transferBimodule g).carrier.obj (op V.1)) :
    composePairing f g V ((transferBimodule f).act V.2 (MulOpposite.op r) φ) ψ =
      composePairing f g V φ (r • ψ) :=
  composeOperators_transferPrecompose V.2 r φ ψ

theorem composePairing_map {U : X.left.Opens} (V V' : Nhds f.left.base U) (j : V'.1 ⟶ V.1)
    (φ : (transferBimodule f).carrier.obj (op U))
    (ψ : (transferBimodule g).carrier.obj (op V.1)) :
    composePairing f g V φ ψ =
      composePairing f g V' φ ((transferBimodule g).carrier.map j.op ψ) :=
  (composeOperators_restrict j.le V'.2 V.2 φ ψ).symm

/-- Composition, as a map out of the tensor product on one open. -/
def transferCompositionApp (U : X.left.Opens) :
    (transferBimodule f).TensorObj (transferBimodule g).carrier U →ₗ[
        (differentialOperatorSheaf X).obj.obj (op U)]
      (transferBimodule (f ≫ g)).carrier.obj (op U) :=
  (transferBimodule f).lift (RingHom.id _) (composePairing f g) (composePairing_smul f g)
    (composePairing_act f g) (composePairing_map f g)

theorem transferCompositionApp_tmul {U : X.left.Opens} (V : Nhds f.left.base U)
    (φ : (transferBimodule f).carrier.obj (op U))
    (ψ : (transferBimodule g).carrier.obj (op V.1)) :
    transferCompositionApp f g U
        ((transferBimodule f).tmul (M := (transferBimodule g).carrier) V φ ψ) =
      composeOperators (f := f) (g := g) V.2 φ ψ :=
  (transferBimodule f).lift_tmul (RingHom.id _) (composePairing f g) (composePairing_smul f g)
    (composePairing_act f g) (composePairing_map f g) V φ ψ

/-- **Composition `D_{X→Y} ⊗_{f⁻¹D_Y} f⁻¹D_{Y→Z} ⟶ D_{X→Z}`.** -/
def transferComposition :
    ((transferBimodule f).comp (transferBimodule g)).carrier ⟶
      (transferBimoduleComp f g).carrier :=
  PresheafOfModules.homMk
    { app := fun U => AddCommGrpCat.ofHom (transferCompositionApp f g U.unop).toAddMonoidHom
      naturality := fun U U' i => AddCommGrpCat.hom_ext ((transferBimodule f).tensor_ext
        fun V φ ψ => by
          change transferCompositionApp f g U'.unop ((transferBimodule f).restrict i.unop
              ((transferBimodule f).tmul (M := (transferBimodule g).carrier) V φ ψ)) =
            (functionSetting (f ≫ g)).restrict i.unop.le
              (transferCompositionApp f g U.unop
                ((transferBimodule f).tmul (M := (transferBimodule g).carrier) V φ ψ))
          rw [RelativeBimodule.restrict_tmul]
          refine (transferCompositionApp_tmul f g (RelativeBimodule.nhdsMap i.unop V)
            ((transferBimodule f).res i.unop φ) ψ).trans (Eq.symm ?_)
          exact (congrArg ((functionSetting (f ≫ g)).restrict
            i.unop.le) (transferCompositionApp_tmul f g V φ ψ)).trans
              (restrict_composeOperators i.unop.le V.2 φ ψ)) }
    fun U s z => (transferCompositionApp f g U.unop).map_smul s z

/-- Composition of a tensor acted on from the right. -/
theorem transferCompositionApp_compActFun {U : X.left.Opens} {W : Z.left.Opens}
    (h : U ≤ (Opens.map (f.left.base ≫ g.left.base)).obj W)
    (r : (differentialOperatorSheaf Z).obj.obj (op W)) (V : Nhds f.left.base U)
    (φ : (transferBimodule f).carrier.obj (op U))
    (ψ : (transferBimodule g).carrier.obj (op V.1)) :
    transferCompositionApp f g U ((transferBimodule f).compActFun (transferBimodule g) h r
        ((transferBimodule f).tmul (M := (transferBimodule g).carrier) V φ ψ)) =
      (transferBimodule (f ≫ g)).act h (MulOpposite.op r) (transferCompositionApp f g U
        ((transferBimodule f).tmul (M := (transferBimodule g).carrier) V φ ψ)) := by
  refine (congrArg (transferCompositionApp f g U)
    ((transferBimodule f).compActFun_tmul (transferBimodule g) h r V φ ψ)).trans ?_
  refine (transferCompositionApp_tmul f g (nhdsOver h V) φ _).trans (Eq.symm ?_)
  refine (congrArg ((transferBimodule (f ≫ g)).act h (MulOpposite.op r))
    (transferCompositionApp_tmul f g V φ ψ)).trans ?_
  exact (congrArg (transferPrecompose (f ≫ g) h r)
    (composeOperators_restrict (f := f) (g := g) inf_le_left (nhdsOver h V).2 V.2 φ ψ).symm).trans
      (transferPrecompose_composeOperators (nhdsOver h V).2 inf_le_right h r φ _)

/-- Composition commutes with the right action of `D_Z`. -/
theorem isBimoduleMap_transferComposition :
    RelativeBimodule.IsBimoduleMap ((transferBimodule f).comp (transferBimodule g))
      (transferBimoduleComp f g) (transferComposition f g) := fun {U _} h r t =>
  DFunLike.congr_fun ((transferBimodule f).tensor_ext
    (φ := (transferCompositionApp f g U).toAddMonoidHom.comp
      ((transferBimodule f).compActFun (transferBimodule g) h r).toAddMonoidHom)
    (ψ := ((transferBimodule (f ≫ g)).act h (MulOpposite.op r)).toAddMonoidHom.comp
      (transferCompositionApp f g U).toAddMonoidHom)
    fun V φ ψ => transferCompositionApp_compActFun f g h r V φ ψ) t

end ClassicalLanglands
