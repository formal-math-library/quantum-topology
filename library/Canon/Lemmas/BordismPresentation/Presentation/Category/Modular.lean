/-
The category of a modular object is modular, and anomaly-free when the object is.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Category.Numerics
import Canon.Lemmas.BordismPresentation.Presentation.Category.Ribbon
import Canon.Lemmas.BordismPresentation.Presentation.Category.Cells
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.RibbonLaws

/-!
# The category of a modular object

* `CategoryOfModularObject.adjunctionFunctor`: a biadjoint pair of 1-cells of `LinCat^ss_k` as an
  adjunction of functors.
* `CategoryOfModularObject.exists_isMultimodular_category`: a modular object of `LinCat^ss_k`
  whose two hexagons hold makes a modular category of its underlying category, and the bubble
  with the twist acts on each factor by a square root of the anomaly.
* `CategoryOfModularObject.exists_isAnomalyFree_category`: an anomaly-free modular object of
  `LinCat^ss_k` whose two hexagons hold makes an anomaly-free modular category of its underlying
  category, with the twist of the data and with the identity a braided equivalence to the
  category of its cells.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace BordismPresentation

namespace CategoryOfModularObject

open FinSemisimpleLinCat DeligneSymMonBicat LinearTrace ModularObjectOfCategory FactorScalars

variable {k : Type w} [Field k]

/-- Cells with the two zigzag identities as an adjunction of functors. -/
def adjunctionFunctor {C D : FinSemisimpleLinCat.{w, v, u} k} {F : C ⟶ D} {G : D ⟶ C}
    (η : 𝟙 C ⟶ F ≫ G) (ε : G ≫ F ⟶ 𝟙 D) (hl : leftZigzag η ε = (λ_ _).hom ≫ (ρ_ _).inv)
    (hr : rightZigzag η ε = (ρ_ _).hom ≫ (λ_ _).inv) : F.functor ⊣ G.functor where
  unit := η
  counit := ε
  left_triangle_components X := by
    have h : NatTrans.app (η ▷ F ≫ (α_ F G F).hom ≫ F ◁ ε) X =
        NatTrans.app ((λ_ F).hom ≫ (ρ_ F).inv) X :=
      congrArg (fun t => NatTrans.app t X) ((leftZigzag_eq _ _).symm.trans hl)
    exact ((congrArg (_ ≫ ·) (Category.id_comp _)).symm.trans h).trans (Category.id_comp _)
  right_triangle_components Y := by
    have h : NatTrans.app (G ◁ η ≫ (α_ G F G).inv ≫ ε ▷ G) Y =
        NatTrans.app ((ρ_ G).hom ≫ (λ_ G).inv) Y :=
      congrArg (fun t => NatTrans.app t Y) ((rightZigzag_eq _ _).symm.trans hr)
    exact ((congrArg (_ ≫ ·) (Category.id_comp _)).symm.trans h).trans (Category.id_comp _)

variable [IsAlgClosed k]

/-- A modular object whose two hexagons hold makes a modular category of its underlying category.
The scalar at a factor of the bubble with the twist is a square root of the anomaly of the factor,
and it is one when the modular object is anomaly-free. -/
theorem exists_isMultimodular_category (V : DeligneSymMonBicat.{w, v, u} k)
    (D : ModularObjectData V.toSymMonBicat) (hD : D.IsModular)
    (hH : BalancedPseudomonoid.HexagonLaw' V.symmetric.hexagonators D.mul D.assoc D.braid) :
    let A : FinSemisimpleLinCat.{w, v, u} k := D.obj
    ∃ (_ : MonoidalCategory A.carrier) (_ : BraidedCategory A.carrier)
      (_ : RightRigidCategory A.carrier) (θ : 𝟭 A.carrier ≅ 𝟭 A.carrier),
      TensorCat.IsMultimodular k θ ∧ twistCell θ = D.twist ∧
        V.IsBraidedEquivalenceOf D.mul D.unit D.assoc D.leftUnit D.rightUnit D.braid
          (CategoryTheory.Equivalence.refl (C := A.carrier)) ∧
        (∀ y : A.carrier, (∀ f : MonoidalCategoryStruct.tensorUnit A.carrier ⟶ y, f = 0) →
          (NatTrans.app (show 𝟙 A ⟶ 𝟙 A from D.muDagger ≫ D.mu) y : y ⟶ y) = 0) ∧
        ∀ s : TensorCat.UnitFactor A.carrier, ∃ a : k,
          (NatTrans.app (show 𝟙 A ⟶ 𝟙 A from D.bubble D.twist.hom (𝟙 _))
              (s.subobject : A.carrier) :
              (s.subobject : A.carrier) ⟶ s.subobject) = a • 𝟙 (s.subobject : A.carrier) ∧
            a ^ 2 = s.anomaly k θ ∧
            (NatTrans.app (show 𝟙 A ⟶ 𝟙 A from D.muDagger ≫ D.mu) (s.subobject : A.carrier) :
                (s.subobject : A.carrier) ⟶ s.subobject) =
              (s.gaussSum k θ 1 / a) • 𝟙 (s.subobject : A.carrier) ∧
            (D.anomaly = 𝟙 _ → s.gaussSum k θ 1 = s.gaussSum k θ (-1)) := by
  intro A
  obtain ⟨hrbn, hmod⟩ := hD
  have hp := pentagonLaw_of_isRibbon hrbn
  have ht := triangleLaw_of_isRibbon hrbn
  have hh := hexagonLaw_of_isRibbon hrbn
  have hbal := balanceLaw_of_isRibbon hrbn
  have hrig := rigidityLaw_of_isRibbon hrbn
  have hrib := ribbonLaw_of_isRibbon hrbn
  have hbi := biadjointLaw_of_isRibbon hrbn
  have hpiv := pivotalityLaw_of_isRibbon hrbn
  obtain ⟨⟨hl₁, hr₁⟩, ⟨hl₂, hr₂⟩, ⟨hl₃, hr₃⟩, hl₄, hr₄⟩ := hbi
  obtain ⟨i, j, hθ, hE⟩ := V.exists_isBraidedEquivalenceOf_refl (A := A) hp ht hh hH
  let _ := i
  let _ := j
  let tw : 𝟙 A ≅ 𝟙 A := D.twist
  let θ : 𝟭 A.carrier ≅ 𝟭 A.carrier :=
    NatIso.ofComponents (fun x => appIso tw x) fun f => NatTrans.naturality tw.hom f
  have hθD : twistCell θ = D.twist := Iso.ext (hom₂_ext fun _ => rfl)
  let K : V.BraidedCells A := cells hE
  let Δ : A ⟶ V.monoidal.tensorObj A A := D.comul
  let cap : A ⟶ V.monoidal.tensorUnit.unit := D.counit
  let adjm : K.m.functor ⊣ Δ.functor := adjunctionFunctor D.eta D.epsilon hl₁ hr₁
  let adje : K.e.functor ⊣ cap.functor := adjunctionFunctor D.nu D.mu hl₂ hr₂
  let adjd : Δ.functor ⊣ K.m.functor :=
    adjunctionFunctor D.epsilonDagger D.etaDagger hl₃ hr₃
  let adjc : cap.functor ⊣ K.e.functor :=
    adjunctionFunctor D.muDagger D.nuDagger hl₄ hr₄
  have := monoidalPreadditive hE
  have := monoidalLinear hE
  have hd := exists_rightDual K adjm adjd hrig.1.2
  let hR : RightRigidCategory A.carrier :=
    { rightDual := fun x => { rightDual := (hd x).choose, exact := (hd x).choose_spec.some } }
  obtain ⟨hfin, hss⟩ := ModularObjectOfCategory.isFiniteAbelian_and_isSemisimple_carrier A
  have : TensorCat.IsMultifusion k A.carrier :=
    { toIsLocallyFinite := hfin.toIsLocallyFinite
      toIsSemisimple := hss
      rigid := ⟨BraidedCategory.rigidCategoryOfRightRigidCategory⟩
      monoidalPreadditiveB := inferInstance
      monoidalLinear := inferInstance
      enoughProjectives := hfin.enoughProjectives
      finite_simples := hfin.finite_simples }
  have := TensorCat.SimpleClass.finite_of_isFiniteAbelian k A.carrier
  have := Fintype.ofFinite (TensorCat.SimpleClass A.carrier)
  have htw : TensorCat.IsTwist θ := fun x y => hθ D.twist hbal x y
  have hribbon : TensorCat.IsRibbon θ := isRibbon_of_ribbonLaw K adje (hθD.symm ▸ hrib) htw
  have hu := fun x hs => cellScalar_unit_comp_counit_eq_zero K adje adjc (i := x) hs
  obtain ⟨hmm, hroot⟩ := isMultimodular_of_bubble K adjm adjd hrig.1.1 hribbon hu hpiv.1
    (hθD.symm ▸ hmod.1)
  refine ⟨i, j, hR, θ, hmm, hθD, hE,
    fun y hy => app_unit_comp_counit_eq_zero K adje adjc hy, fun s => ?_⟩
  let w : 𝟙 A ⟶ 𝟙 A := D.bubble D.twist.hom (𝟙 _)
  have h1 := (hroot s).1
  rw [hθD] at h1
  have hg := gaussSum_eq_mul_cellScalar K adjm adjd hrig.1.1 hribbon hu hpiv.1 s
  rw [hθD] at hg
  let u : 𝟙 A ⟶ 𝟙 A := D.muDagger ≫ D.mu
  have hwu : s.gaussSum k θ 1 = cellScalar w (unitClass s) * cellScalar u (unitClass s) := hg
  have hne : cellScalar w (unitClass s) ≠ 0 := fun h0 => by
    have h := (hroot s).2.1
    rw [hwu, h0, zero_mul, zero_mul] at h
    exact (hroot s).2.2 (pow_eq_zero_iff two_ne_zero |>.1 h.symm)
  refine ⟨cellScalar w (unitClass s), app_subobject w s, h1, ?_, fun hano => ?_⟩
  · rw [hwu, mul_div_cancel_left₀ _ hne]
    exact app_subobject u s
  exact (isAnomalyFree_of_bubble K adjm adjd hrig.1.1 hribbon hu hpiv.1 (hθD.symm ▸ hmod.1)
    (hθD.symm ▸ fun t => cellScalar_unitClass_of_anomaly K adje _ hano t)).2 s

/-- An anomaly-free modular object whose two hexagons hold makes an anomaly-free modular category
of its underlying category. -/
theorem exists_isAnomalyFree_category (V : DeligneSymMonBicat.{w, v, u} k)
    (D : ModularObjectData V.toSymMonBicat) (hD : D.IsAnomalyFree)
    (hH : BalancedPseudomonoid.HexagonLaw' V.symmetric.hexagonators D.mul D.assoc D.braid) :
    let A : FinSemisimpleLinCat.{w, v, u} k := D.obj
    ∃ (_ : MonoidalCategory A.carrier) (_ : BraidedCategory A.carrier)
      (_ : RightRigidCategory A.carrier) (θ : 𝟭 A.carrier ≅ 𝟭 A.carrier),
      TensorCat.IsAnomalyFree k θ ∧ twistCell θ = D.twist ∧
        V.IsBraidedEquivalenceOf D.mul D.unit D.assoc D.leftUnit D.rightUnit D.braid
          (CategoryTheory.Equivalence.refl (C := A.carrier)) := by
  intro A
  obtain ⟨i, j, hR, θ, hθ, hθD, hE, -, hroot⟩ := exists_isMultimodular_category V D hD.1 hH
  refine ⟨i, j, hR, θ, ⟨hθ, fun s => ?_⟩, hθD, hE⟩
  obtain ⟨-, -, -, -, h⟩ := hroot s
  exact h hD.2

end CategoryOfModularObject

end BordismPresentation
