import Canon.FusionFieldTheory.Proofs.LaxCoslice.TensorAssociativity

/-!
# The side of an exchange closes bijectively

Let three objects with boundaries be given, an elbow on the last two whose value is the evaluation
of an exact pairing under the units, and an invertible value of a strand of the first.  The value
of the strand beside the elbow, read at the first two objects beside the last through the
associator, is then universal among the cells out of composites with the last boundary, and the
bent dual boundary is left adjoint to the last boundary.

## Main results

* `FusionFieldTheory.Extension.isUniversal_exchangeSide`,
  `isUniversal_exchangeSide_of_iso`: the side of an exchange is universal.
-/

universe u

open CategoryTheory HigherCat CobordismLow.DimensionTwo.DualPart
open scoped Bicategory
open FusionFieldTheory.UnderUnits (unitTensor tensorIso segalDiagram)

noncomputable section

namespace FusionFieldTheory.Extension

open MonoidalCategory

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} {hC : IsSymmetricMonoidalComplete C}
  {U : ∀ m : SegalGamma, LabelBicat hC m}
  (hU : ∀ {m m' : SegalGamma} (g : m ⟶ m'), (labelMap hC g).obj (U m) = U m')
  {x y z P Q T o : LabelBicat hC oneLabel} {fx : U oneLabel ⟶ x} {fy : U oneLabel ⟶ y}
  {fz : U oneLabel ⟶ z} {fo fo' : U oneLabel ⟶ o} {zt : TripleObj hC x y z}
  {l : TensorObj hC x y P} {ol : TensorObj hC P z T} {wy : TensorObj hC y z Q}
  {or' : TensorObj hC x Q T} {zu : TripleObj hC (U oneLabel) (U oneLabel) (U oneLabel)}
  (hu : TripleObj.Bracketing zu (unitTensor hU) (unitTensor hU) (unitTensor hU) (unitTensor hU))
  (ht : TripleObj.Bracketing zt l ol wy or') (eu : TensorObj hC o (U oneLabel) o)
  (θ : x ⟶ o) (ξ : fx ≫ θ ⟶ fo') (ev : Q ⟶ U oneLabel)
  (ε : (sideBend (unitTensor hU) wy ev fz).obj fy ⟶ 𝟙 (U oneLabel))
  (split' : (TensorObj.tensor (unitTensor hU) eu).obj (fo', 𝟙 _) ≅ fo)

/-- The value of a strand beside an elbow, at the first two objects beside the last. -/
def exchangeSideValue :
    (sideBend (unitTensor hU) ol ((TensorObj.tensor or' eu).obj (θ, ev)) fz).obj
        ((TensorObj.tensor (unitTensor hU) l).obj (fx, fy)) ⟶ fo :=
  ((TripleObj.assocIso hu ht).app (fx, (fy, fz))).hom ▷ (TensorObj.tensor or' eu).obj (θ, ev) ≫
    ((TensorObj.interchangeApp (unitTensor hU) or' eu fx
        ((TensorObj.tensor (unitTensor hU) wy).obj (fy, fz)) θ ev).hom ≫
      (TensorObj.tensor (unitTensor hU) eu).map (Prod.mkHom ξ ε :
        (fx ≫ θ, (TensorObj.tensor (unitTensor hU) wy).obj (fy, fz) ≫ ev) ⟶
          (fo', 𝟙 (U oneLabel)))) ≫ split'.hom

/-- The regrouping of a strand beside an elbow. -/
private theorem regroup {D : Type*} [Category D] {A B E F G H J K L N : D} {a : A ⟶ B} {b : B ⟶ E}
    {c : E ⟶ F} {s₀ : A ⟶ G} {m₁ : G ⟶ H} {d : H ⟶ F} {m₂ : H ⟶ J} {e : J ⟶ K} {r : F ⟶ K}
    {m₃ : G ⟶ L} {m₄ : L ⟶ J} {s : K ⟶ N} (h₃ : a ≫ b ≫ c = s₀ ≫ m₁ ≫ d)
    (h₂ : m₂ ≫ e = d ≫ r) (hm : m₁ ≫ m₂ = m₃ ≫ m₄) :
    a ≫ b ≫ c ≫ r ≫ s = s₀ ≫ m₃ ≫ m₄ ≫ e ≫ s := by
  rw [reassoc_of% h₃, ← reassoc_of% h₂, reassoc_of% hm]

variable (uz : TensorObj hC (U oneLabel) z z)
  (split : (TensorObj.tensor (unitTensor hU) uz).obj (𝟙 (U oneLabel), fz) ≅ fz)
  [ExactPairing (underObj hU fz) (underObj hU fy)]
  (i : 𝟙_ (gammaLevel (UnderUnits.diagram hU) 1) ≅ underObj hU (𝟙 (U oneLabel)))
  (hε : (tensorIso hU wy fy fz).hom ≫
      BicatCoslice.homMk (X := (⟨Q, _⟩ : BicatCoslice (U oneLabel)))
        (Y := ⟨U oneLabel, 𝟙 _⟩) ev ε =
    ε_ (underObj hU fz) (underObj hU fy) ≫ i.hom)

include hε in
/-- **The side of an exchange is universal.** -/
theorem isUniversal_exchangeSide [(TensorObj.bendBefore uz wy ev).Full] [IsIso ξ]
    (hzu : zu.triple = U threeLabel) :
    BicatCoslice.IsUniversal (underHom hU
      ((TensorObj.bendBefore uz ol ((TensorObj.tensor or' eu).obj (θ, ev))).obj
        ((TensorObj.tensor (unitTensor hU) l).obj (fx, fy)))
      (((sideBendIso (unitTensor hU) ol _ split).app _).inv ≫
        exchangeSideValue hU hu ht eu θ ξ ev ε split')) := by
  let M := gammaLevel (UnderUnits.diagram hU) 1
  let R := (TensorObj.tensor or' eu).obj (θ, ev)
  let t : underObj hU fx ⟶ underObj hU fo' := underHom hU θ ξ
  let q : underObj hU fx ⊗ 𝟙_ M ⟶ underObj hU fo :=
    (segalDiagram hU).tensorFunctor.map (Prod.mkHom t i.hom) ≫
      (tensorIso hU eu fo' (𝟙 _)).hom ≫ (BicatCoslice.cellIso split').hom
  obtain ⟨tx, htx⟩ := BicatCoslice.exists_tight_of_isInvertible
    (UnderUnits.isInvertible_hom_unitObj hU) (underObj hU fx)
  have hq : BicatCoslice.IsTight q := by
    have hi : BicatCoslice.IsTight i.hom :=
      (@BicatCoslice.isStrong_of_isIso _ _ _ _ _ _ i.isIso_hom).isTight
    exact (UnderUnits.isTight_tensor hU (r₁ := t) ⟨_, _, rfl, inferInstance⟩ hi).comp
      (((@BicatCoslice.isStrong_of_isIso _ _ _ _ _ _ (Iso.isIso_hom _)).isTight).comp
        (@BicatCoslice.isStrong_of_isIso _ _ _ _ _ _ (Iso.isIso_hom _)).isTight)
  refine isUniversal_bendBefore hU uz wy ev ε split i hε ol R
    (exchangeSideValue hU hu ht eu θ ξ ev ε split') (fx := fx) (tx := tx)
    (tensorIso hU l fx fy) (q := q) ?_ htx hq
  have h₁ : underHom hU R (exchangeSideValue hU hu ht eu θ ξ ev ε split') =
      (BicatCoslice.cellIso ((TripleObj.assocIso hu ht).app (fx, (fy, fz)))).hom ≫
        BicatCoslice.homMk (X := (⟨T, _⟩ : BicatCoslice (U oneLabel))) (Y := ⟨o, _⟩) R
          ((TensorObj.interchangeApp (unitTensor hU) or' eu fx _ θ ev).hom ≫
            (TensorObj.tensor (unitTensor hU) eu).map (Prod.mkHom ξ ε :
              (fx ≫ θ, (TensorObj.tensor (unitTensor hU) wy).obj (fy, fz) ≫ ev) ⟶
                (fo', 𝟙 (U oneLabel)))) ≫
          (BicatCoslice.cellIso split').hom := by
    rw [BicatCoslice.comp_cellIso_hom, BicatCoslice.cellIso_hom_comp]
    rfl
  have h₂ := UnderUnits.tensor_map_comp_tensorIso hU or' eu fx
    ((TensorObj.tensor (unitTensor hU) wy).obj (fy, fz)) fo' (𝟙 _) θ ev ξ ε
  have h₃ := UnderUnits.tensorIso_assoc hU hu ht hzu fx fy fz
  refine (congrArg (fun H ↦ _ ≫ _ ≫ H) h₁).trans (regroup h₃ h₂ ?_)
  let e₁ := Prod.mkHom (𝟙 (underObj hU fx)) (ε_ (underObj hU fz) (underObj hU fy))
  refine ((segalDiagram hU).tensorFunctor.map_comp _ _).symm.trans
    (Eq.trans ?_ ((segalDiagram hU).tensorFunctor.map_comp e₁ (Prod.mkHom t i.hom)))
  exact congrArg (segalDiagram hU).tensorFunctor.map (Prod.ext rfl hε)

/-- The value of a bending moved along an invertible change of the closing 1-morphism. -/
private theorem bend_congr {B : Type*} [Bicategory B] {e z v r : B} {f : e ⟶ z} {t : z ⟶ v}
    {R R' : v ⟶ r} {W : e ⟶ v} {D : e ⟶ r} (ρ : R' ≅ R) (c : f ≫ t ⟶ W) (a : W ≫ R ⟶ D)
    {ν : f ≫ t ≫ R ⟶ W ≫ R} {ν' : f ≫ t ≫ R' ⟶ W ≫ R'}
    (h : ν = (α_ f t R).inv ≫ ((f ≫ t) ◁ 𝟙 R ≫ c ▷ R))
    (h' : ν' = (α_ f t R').inv ≫ ((f ≫ t) ◁ 𝟙 R' ≫ c ▷ R')) :
    ν' ≫ W ◁ ρ.hom ≫ a = f ◁ t ◁ ρ.hom ≫ ν ≫ a := by
  subst h h'
  simp [← Bicategory.whisker_exchange_assoc]

include hε in
/-- The side of an exchange is universal, for every closing 1-morphism isomorphic to the strand
beside the elbow. -/
theorem isUniversal_exchangeSide_of_iso [(TensorObj.bendBefore uz wy ev).Full] [IsIso ξ]
    (hzu : zu.triple = U threeLabel) {R : T ⟶ o}
    (ρ : R ≅ (TensorObj.tensor or' eu).obj (θ, ev)) :
    BicatCoslice.IsUniversal (underHom hU
      ((TensorObj.bendBefore uz ol R).obj ((TensorObj.tensor (unitTensor hU) l).obj (fx, fy)))
      (((sideBendIso (unitTensor hU) ol R split).app _).inv ≫
        Bicategory.whiskerLeft _ ρ.hom ≫ exchangeSideValue hU hu ht eu θ ξ ev ε split')) := by
  let fP := (TensorObj.tensor (unitTensor hU) l).obj (fx, fy)
  let v := (TensorObj.tensor uz ol).obj (fP, 𝟙 z)
  let R₀ := (TensorObj.tensor or' eu).obj (θ, ev)
  let μ : v ≫ R ≅ v ≫ R₀ := Bicategory.whiskerLeftIso v ρ
  let c : fz ≫ v ≫ R₀ ⟶ fo := ((sideBendIso (unitTensor hU) ol R₀ split).app fP).inv ≫
    exchangeSideValue hU hu ht eu θ ξ ev ε split'
  let c' : fz ≫ v ≫ R ⟶ fo := ((sideBendIso (unitTensor hU) ol R split).app fP).inv ≫
    Bicategory.whiskerLeft _ ρ.hom ≫ exchangeSideValue hU hu ht eu θ ξ ev ε split'
  have h : BicatCoslice.IsUniversal (underHom hU (v ≫ R₀) c) :=
    isUniversal_exchangeSide hU hu ht eu θ ξ ev ε split' uz split i hε hzu
  change BicatCoslice.IsUniversal (underHom hU (v ≫ R) c')
  suffices hc : c' = Bicategory.whiskerLeft fz μ.hom ≫ c by
    exact (congrArg BicatCoslice.IsUniversal (BicatCoslice.homMk_eq
      (X := (⟨z, fz⟩ : BicatCoslice (U oneLabel))) (Y := ⟨o, fo⟩) μ hc.symm)).mpr h
  exact bend_congr (f := fz) (t := v) ρ
    (ν := ((sideBendIso (unitTensor hU) ol R₀ split).app fP).inv)
    (ν' := ((sideBendIso (unitTensor hU) ol R split).app fP).inv)
    (((Bicategory.whiskerLeft fz (𝟙 v) ≫ Bicategory.whiskerRight (split.inv ≫ 𝟙 _) v) ≫
      (TensorObj.interchangeApp (unitTensor hU) uz ol (𝟙 _) fz fP (𝟙 z)).hom) ≫
      (TensorObj.tensor (unitTensor hU) ol).map
        (Prod.mkHom (Bicategory.leftUnitor fP).hom (Bicategory.rightUnitor fz).hom :
        (𝟙 _ ≫ fP, fz ≫ 𝟙 z) ⟶ (fP, fz)))
    (exchangeSideValue hU hu ht eu θ ξ ev ε split') (by rfl) (by rfl)

end FusionFieldTheory.Extension
