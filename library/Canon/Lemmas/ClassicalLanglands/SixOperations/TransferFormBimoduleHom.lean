import Canon.Lemmas.ClassicalLanglands.SixOperations.DirectImageCompositionMap
import Canon.Lemmas.ClassicalLanglands.SixOperations.TransferFormLinear

/-!
# The composition map of the left transfer bimodules

For maps `g : X ⟶ Z` and `p : Z ⟶ Y` of smooth schemes, composing germs of operators on forms with
operators on forms is a map of bimodules `g⁻¹D_{Y←Z} ⊗_{g⁻¹D_Z} D_{Z←X} ⟶ D_{Y←X}` over
`g⁻¹p⁻¹D_Y ≅ (g ≫ p)⁻¹D_Y`.

## Main definitions

* `ClassicalLanglands.formCompositionHom`: the map of bimodules.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry
open ClassicalLanglands.RelativeBimodule (Nhds nhdsOver nhdsMap)

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {X Z Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Z.hom] [Smooth Y.hom] (g : X ⟶ Z) (p : Z ⟶ Y)

/-- The ring map `g⁻¹p⁻¹D_Y(W) ⟶ (g ≫ p)⁻¹D_Y(W)`. -/
abbrev transferScalarMap (W : X.left.Opens) :
    TransferScalars g p W →+*
      (inverseImageRing (g ≫ p).left.base (differentialOperatorSheaf Y).obj).obj.obj (op W) :=
  germsCompHom g.left.base p.left.base (differentialOperatorSheaf Y).obj W

/-- The composite, as a pairing of the sections of the two bimodules. -/
def formPairing {W : X.left.Opens} (V : Nhds (𝟙 X.left.toTopCat) W) :
    (transferGermsBimodule g p).carrier.obj (op W) →+
      (transferBimoduleLeft g).carrier.obj (op V.1) →+
        (transferBimoduleLeft (g ≫ p)).carrier.obj (op W) :=
  (formComposite g p W).compl₂ ((formSetting g).restrict (V.2 : W ≤ V.1))

theorem formPairing_apply {W : X.left.Opens} (V : Nhds (𝟙 X.left.toTopCat) W)
    (t : TransferGerms g p W) (ψ : (formSetting g).operators V.1) :
    formPairing g p V t ψ =
      formComposite g p W t ((formSetting g).restrict (V.2 : W ≤ V.1) ψ) :=
  rfl

theorem formPairing_smul {W : X.left.Opens} (V : Nhds (𝟙 X.left.toTopCat) W)
    (s : TransferScalars g p W) (t : (transferGermsBimodule g p).carrier.obj (op W))
    (ψ : (transferBimoduleLeft g).carrier.obj (op V.1)) :
    formPairing g p V (s • t) ψ = transferScalarMap g p W s • formPairing g p V t ψ :=
  formComposite_smul s t _

theorem formPairing_act {W : X.left.Opens} (V : Nhds (𝟙 X.left.toTopCat) W)
    (r : (inverseImageRing g.left.base (differentialOperatorSheaf Z).obj).obj.obj (op V.1))
    (t : (transferGermsBimodule g p).carrier.obj (op W))
    (ψ : (transferBimoduleLeft g).carrier.obj (op V.1)) :
    formPairing g p V ((transferGermsBimodule g p).act V.2 (MulOpposite.op r) t) ψ =
      formPairing g p V t (r • ψ) :=
  (formComposite_inverseImageAct (V.2 : W ≤ V.1) r t _).trans
    (congrArg (formComposite g p W t) ((transferBimoduleLeft g).res_smul
      (homOfLE (V.2 : W ≤ V.1)) r ψ).symm)

theorem formPairing_map {W : X.left.Opens} (V V' : Nhds (𝟙 X.left.toTopCat) W) (j : V'.1 ⟶ V.1)
    (t : (transferGermsBimodule g p).carrier.obj (op W))
    (ψ : (transferBimoduleLeft g).carrier.obj (op V.1)) :
    formPairing g p V t ψ =
      formPairing g p V' t ((transferBimoduleLeft g).carrier.map j.op ψ) :=
  rfl

/-- The composition map on one open. -/
def formCompositionApp (W : X.left.Opens) :
    (transferGermsBimodule g p).TensorObj (transferBimoduleLeft g).carrier W →ₛₗ[
        transferScalarMap g p W]
      (transferBimoduleLeft (g ≫ p)).carrier.obj (op W) :=
  (transferGermsBimodule g p).lift (transferScalarMap g p W) (formPairing g p)
    (formPairing_smul g p) (formPairing_act g p) (formPairing_map g p)

theorem formCompositionApp_tmul {W : X.left.Opens} (V : Nhds (𝟙 X.left.toTopCat) W)
    (t : (transferGermsBimodule g p).carrier.obj (op W))
    (ψ : (transferBimoduleLeft g).carrier.obj (op V.1)) :
    formCompositionApp g p W
        ((transferGermsBimodule g p).tmul (M := (transferBimoduleLeft g).carrier) V t ψ) =
      formPairing g p V t ψ :=
  (transferGermsBimodule g p).lift_tmul (transferScalarMap g p W) (formPairing g p)
    (formPairing_smul g p) (formPairing_act g p) (formPairing_map g p) V t ψ

/-- The pairing commutes with restriction. -/
theorem formPairing_res {W W' : X.left.Opens} (i : W' ⟶ W) (V : Nhds (𝟙 X.left.toTopCat) W)
    (t : (transferGermsBimodule g p).carrier.obj (op W))
    (ψ : (transferBimoduleLeft g).carrier.obj (op V.1)) :
    formPairing g p (nhdsMap i V) ((transferGermsBimodule g p).res i t) ψ =
      (transferBimoduleLeft (g ≫ p)).res i (formPairing g p V t ψ) :=
  (formComposite_restrict i.le t
    ((formSetting g).restrict (V.2 : W ≤ V.1) ψ)).symm

/-- The pairing commutes with the operators of `X`. -/
theorem formPairing_rightAct {W : X.left.Opens} {V' : Opens X.left.toTopCat}
    (h : W ≤ (Opens.map (𝟙 X.left.toTopCat ≫ 𝟙 X.left.toTopCat)).obj V')
    (Q : (differentialOperatorSheaf X).obj.obj (op V')) (V : Nhds (𝟙 X.left.toTopCat) W)
    (t : (transferGermsBimodule g p).carrier.obj (op W))
    (ψ : (transferBimoduleLeft g).carrier.obj (op V.1)) :
    formPairing g p (nhdsOver h V) t
        ((transferBimoduleLeft g).act (U := (nhdsOver h V).1) inf_le_right (MulOpposite.op Q)
          ((transferBimoduleLeft g).res (homOfLE inf_le_left) ψ)) =
      (transferBimoduleLeft (g ≫ p)).act (U := W) (V := V') h (MulOpposite.op Q)
        (formPairing g p V t ψ) := by
  have e := formRightAction_res g (homOfLE (nhdsOver h V).2) (V := V') inf_le_right Q
    ((formSetting g).restrict (inf_le_left : (nhdsOver h V).1 ≤ V.1) ψ)
  refine (congrArg (formComposite g p W t) e).trans ?_
  exact formComposite_formRightAction (g := g) (p := p) (W := W) (V := V') h Q t
    ((formSetting g).restrict (V.2 : W ≤ V.1) ψ)

/-- The composition map commutes with restriction. -/
theorem formCompositionApp_restrict {W W' : X.left.Opens} (i : W' ⟶ W)
    (z : (transferGermsBimodule g p).TensorObj (transferBimoduleLeft g).carrier W) :
    formCompositionApp g p W' ((transferGermsBimodule g p).restrict i z) =
      (transferBimoduleLeft (g ≫ p)).res i (formCompositionApp g p W z) :=
  DFunLike.congr_fun ((transferGermsBimodule g p).tensor_ext
    (φ := (formCompositionApp g p W').toAddMonoidHom.comp
      ((transferGermsBimodule g p).restrict (M := (transferBimoduleLeft g).carrier)
        i).toAddMonoidHom)
    (ψ := ((transferBimoduleLeft (g ≫ p)).res i).comp (formCompositionApp g p W).toAddMonoidHom)
    fun V t ψ => (congrArg (formCompositionApp g p W')
      ((transferGermsBimodule g p).restrict_tmul i V t ψ)).trans
        ((formCompositionApp_tmul g p (nhdsMap i V) _ ψ).trans
          ((formPairing_res g p i V t ψ).trans
            (congrArg ((transferBimoduleLeft (g ≫ p)).res i)
              (formCompositionApp_tmul g p V t ψ)).symm))) z

/-- The composition map commutes with the operators of `X`. -/
theorem formCompositionApp_compActFun {W : X.left.Opens} {V' : Opens X.left.toTopCat}
    (h : W ≤ (Opens.map (𝟙 X.left.toTopCat ≫ 𝟙 X.left.toTopCat)).obj V')
    (Q : (differentialOperatorSheaf X).obj.obj (op V'))
    (z : (transferGermsBimodule g p).TensorObj (transferBimoduleLeft g).carrier W) :
    formCompositionApp g p W
        ((transferGermsBimodule g p).compActFun (transferBimoduleLeft g) h Q z) =
      (transferBimoduleLeft (g ≫ p)).act (U := W) (V := V') h (MulOpposite.op Q)
        (formCompositionApp g p W z) :=
  DFunLike.congr_fun ((transferGermsBimodule g p).tensor_ext
    (φ := (formCompositionApp g p W).toAddMonoidHom.comp
      ((transferGermsBimodule g p).compActFun (transferBimoduleLeft g) h Q).toAddMonoidHom)
    (ψ := ((transferBimoduleLeft (g ≫ p)).act (U := W) (V := V') h
      (MulOpposite.op Q)).toAddMonoidHom.comp (formCompositionApp g p W).toAddMonoidHom)
    fun V t ψ => (congrArg (formCompositionApp g p W)
      ((transferGermsBimodule g p).compActFun_tmul (transferBimoduleLeft g) h Q V t ψ)).trans
        ((formCompositionApp_tmul g p (nhdsOver h V) t _).trans
          ((formPairing_rightAct g p h Q V t ψ).trans
            (congrArg ((transferBimoduleLeft (g ≫ p)).act (U := W) (V := V') h
              (MulOpposite.op Q)) (formCompositionApp_tmul g p V t ψ)).symm))) z

/-- **The composition map `g⁻¹D_{Y←Z} ⊗ D_{Z←X} ⟶ D_{Y←X}`.** -/
def formCompositionHom :
    RelativeBimodule.SquareHom
      (RelativeBimodule.idRingHom (differentialOperatorSheaf X)).hom
      (inverseImageRingCompHom g.left.base p.left.base (differentialOperatorSheaf Y)).hom
      (rfl : 𝟙 X.left.toTopCat ≫ 𝟙 X.left.toTopCat = 𝟙 X.left.toTopCat ≫ 𝟙 X.left.toTopCat)
      (RelativeBimodule.inverseImageComp g.left.base (transferBimoduleLeft p)
        (isSheaf_transferBimoduleLeft p) (transferBimoduleLeft g))
      (transferBimoduleLeft (g ≫ p)) where
  app W := (formCompositionApp g p W).toAddMonoidHom
  app_res i z := formCompositionApp_restrict g p i z
  app_smul {W} s z := (formCompositionApp g p W).map_smulₛₗ s z
  app_act V r z := formCompositionApp_compActFun g p V.2 r z

end ClassicalLanglands
