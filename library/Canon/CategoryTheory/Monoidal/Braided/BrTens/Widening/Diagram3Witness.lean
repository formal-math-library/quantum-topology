import Canon.CategoryTheory.Monoidal.Braided.BrTens.Widening.Diagram3
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Presentable.StrongGenerator
import Mathlib.CategoryTheory.Presentable.Presheaf
import Mathlib.CategoryTheory.Monoidal.FunctorCategory
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Colimits

namespace CategoryTheory.BrTensDiagram3

open Limits MonoidalCategory MonoidalCategory.MonoidalLeftAction
  MonoidalCategory.MonoidalRightAction Functor.LaxMonoidal Functor.OplaxMonoidal Pr Opposite

/-- In a braided monoidal category, a natural family of automorphisms `θ_U` of the objects that
is monoidal (`θ_{U ⊗ U'} = θ_U ⊗ θ_{U'}`) twists the braiding of any object `L` into a
half-braiding `L ⊗ U ≅ U ⊗ L`, `L ◁ θ_U` followed by `β_{L,U}`.
See more: ours (a construction of objects of the Drinfeld centre, used to compare BJS
Definition 3.9, diagram (3), p. 40, with the tensor law of `CenteredStructure`).
Catalogue: qt-not-a-b-centered-structure-a-b-centered-bimodule-abbreviation. -/
@[simps]
def twistHalfBraiding {W : Type*} [Category W] [MonoidalCategory W] [BraidedCategory W]
    (θ : ∀ U : W, U ≅ U) (hθn : ∀ {U U' : W} (f : U ⟶ U'), f ≫ (θ U').hom = (θ U).hom ≫ f)
    (hθt : ∀ U U' : W, (θ (U ⊗ U')).hom = (θ U).hom ⊗ₘ (θ U').hom) (L : W) :
    HalfBraiding L where
  β U := whiskerLeftIso L (θ U) ≪≫ β_ L U
  monoidal U U' := by
    simp only [Iso.trans_hom, whiskerLeftIso_hom, hθt]
    rw [BraidedCategory.braiding_naturality_right, BraidedCategory.braiding_tensor_right_hom]
    simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc,
      BraidedCategory.braiding_naturality_right, tensorHom_def]
    congr 1
    rw [associator_naturality_left_assoc, ← whisker_exchange_assoc]
    monoidal
  naturality f := by
    simp only [Iso.trans_hom, whiskerLeftIso_hom]
    rw [← whiskerLeft_comp_assoc, hθn, whiskerLeft_comp_assoc,
      BraidedCategory.braiding_naturality_right]
    simp

/-- The printed diagram (3), as we read it, does not hold for every centered structure of the module: on
`Rep ℚˣ`, over the identity of its Drinfeld centre, the regular bimodule centered by the
half-braidings takes the route `η_{a, b ⊗ m}` then `η_{b, m ⊗ a}` to `η_{a ⊗ b, m}` followed by
the double braiding, which on the character `g ↦ g` twisted by `2` is not the identity. So the
tensor law of `CenteredStructure` and the printed diagram (3) are different conditions.
See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories, Definition 3.9
(the counter-example is ours).
Catalogue: qt-not-a-b-centered-structure-a-b-centered-bimodule-abbreviation. -/
theorem not_forall_printed_diagram3 :
    ¬ ∀ {X : Type 1} [Category.{0} X] [MonoidalCategory X] {C D : Pr.{0, 0, 1} ℚ}
      [MonoidalCategory C] [IsTensorCategory ℚ C] [MonoidalCategory D] [IsTensorCategory ℚ D]
      {F : X ⥤ Center C} [F.Monoidal] {G : X ⥤ Center D} [G.Monoidal] {M : Pr.{0, 0, 1} ℚ}
      [MonoidalLeftAction C M] [MonoidalRightAction D M] [BimoduleCategory C D M]
      (s : CenteredStructure F G M) (a b : X) (m : M),
      (δ F a b).f ⊵ₗ m ≫ (αₗ (F.obj a).1 (F.obj b).1 m).hom ≫ (s.η a ((F.obj b).1 ⊙ₗ m)).hom ≫
        (BimoduleAction.middleAssoc (F.obj b).1 m (G.obj a).1).hom ≫
        (s.η b (m ⊙ᵣ (G.obj a).1)).hom ≫ (αᵣ m (G.obj a).1 (G.obj b).1).inv ≫
        m ⊴ᵣ (μ G a b).f = (s.η (a ⊗ b) m).hom := by
  intro h
  have := Cardinal.fact_isRegular_aleph0.{0}
  have hfp : IsFinitelyPresentable.{0} (ModuleCat.of ℚ ℚ) := by
    rw [isFinitelyPresentable_iff_preservesFilteredColimitsOfSize]
    exact ⟨fun J _ _ => preservesColimitsOfShape_of_natIso (NatIso.ofComponents
      (fun M => (ModuleCat.homLinearEquiv.trans (LinearMap.ringLmapEquivSelf ℚ ℚ M)).toEquiv.toIso)
      (by intros; rfl) :
        coyoneda.obj (op (ModuleCat.of ℚ ℚ)) ≅ forget (ModuleCat.{0} ℚ)).symm⟩
  have hsep : (ObjectProperty.singleton (ModuleCat.of ℚ ℚ)).IsSeparating := by
    intro X Y f g hfg
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    have h1 : f.hom (LinearMap.toSpanSingleton ℚ X x 1) =
        g.hom (LinearMap.toSpanSingleton ℚ X x 1) :=
      congrArg (fun h : ModuleCat.of ℚ ℚ ⟶ Y => h.hom 1)
        (hfg _ ((ObjectProperty.singleton_iff _ _).2 rfl)
          (ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ X x)))
    rwa [LinearMap.toSpanSingleton_apply_one] at h1
  have hgen : (ObjectProperty.singleton (ModuleCat.of ℚ ℚ)).IsStrongGenerator := by
    rw [ObjectProperty.isStrongGenerator_iff]
    refine ⟨hsep, fun X Y i _ hi => ?_⟩
    rw [ConcreteCategory.isIso_iff_bijective]
    refine ⟨(ModuleCat.mono_iff_injective i).1 inferInstance, fun y => ?_⟩
    obtain ⟨f, hf⟩ := hi _ ((ObjectProperty.singleton_iff _ _).2 rfl)
      (ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ Y y))
    refine ⟨f.hom 1, ?_⟩
    show i.hom (f.hom 1) = y
    exact (congrArg (fun g : ModuleCat.of ℚ ℚ ⟶ Y => g.hom 1) hf).trans
      (LinearMap.toSpanSingleton_apply_one ℚ Y y)
  have hLP : IsLocallyPresentable.{0} (ModuleCat.{0} ℚ) :=
    ⟨⟨_, Cardinal.fact_isRegular_aleph0,
      (IsCardinalLocallyPresentable.iff_exists_isStrongGenerator (ModuleCat.{0} ℚ)
        Cardinal.aleph0.{0}).2
        ⟨ObjectProperty.singleton (ModuleCat.of ℚ ℚ), inferInstance, hgen,
          ObjectProperty.singleton_le_iff.2 hfp⟩⟩⟩
  let W : Pr.{0, 0, 1} ℚ := ⟨(SingleObj ℚˣ)ᵒᵖ ⥤ ModuleCat.{0} ℚ⟩
  have hTR : ∀ Y : ModuleCat.{0} ℚ, PreservesColimitsOfSize.{0, 0} (tensorRight Y) :=
    fun Y => preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight Y)
  have hT : IsTensorCategory ℚ W := by
    refine ⟨⟨fun A => ?_, fun B => ?_⟩⟩
    · have hP : PreservesColimitsOfSize.{0, 0} ((curriedTensor W).obj A) := by
        refine preservesColimits_of_evaluation _ fun j => ?_
        have e1 : PreservesColimitsOfSize.{0, 0}
            ((evaluation (SingleObj ℚˣ)ᵒᵖ (ModuleCat.{0} ℚ)).obj j) := inferInstance
        have e2 : PreservesColimitsOfSize.{0, 0} (tensorLeft (A.obj j)) := inferInstance
        have e3 := comp_preservesColimits ((evaluation (SingleObj ℚˣ)ᵒᵖ (ModuleCat.{0} ℚ)).obj j)
          (tensorLeft (A.obj j))
        exact preservesColimits_of_natIso (NatIso.ofComponents
          (fun Y => Iso.refl _) (fun f => (Category.comp_id _).trans (Category.id_comp _).symm) :
            (evaluation _ _).obj j ⋙ tensorLeft (A.obj j) ≅
              (curriedTensor W).obj A ⋙ (evaluation _ _).obj j)
      refine ⟨⟨fun {Y Z f g} => NatTrans.ext (funext fun j => ?_)⟩, ⟨fun {Y Z} f r => ?_⟩, hP⟩
      · change A.obj j ◁ (f + g).app j = A.obj j ◁ f.app j + A.obj j ◁ g.app j
        rw [NatTrans.app_add, MonoidalPreadditive.whiskerLeft_add]
      refine NatTrans.ext (funext fun j => ?_)
      change A.obj j ◁ (r • f).app j = r • (A.obj j ◁ f.app j)
      rw [NatTrans.app_smul, MonoidalLinear.whiskerLeft_smul]
    · have hP : PreservesColimitsOfSize.{0, 0} ((curriedTensor W).flip.obj B) := by
        refine preservesColimits_of_evaluation _ fun j => ?_
        have e1 : PreservesColimitsOfSize.{0, 0}
            ((evaluation (SingleObj ℚˣ)ᵒᵖ (ModuleCat.{0} ℚ)).obj j) := inferInstance
        have e2 : PreservesColimitsOfSize.{0, 0} (tensorRight (B.obj j)) := hTR _
        have e3 := comp_preservesColimits ((evaluation (SingleObj ℚˣ)ᵒᵖ (ModuleCat.{0} ℚ)).obj j)
          (tensorRight (B.obj j))
        exact preservesColimits_of_natIso (NatIso.ofComponents
          (fun Y => Iso.refl _) (fun f => (Category.comp_id _).trans (Category.id_comp _).symm) :
            (evaluation _ _).obj j ⋙ tensorRight (B.obj j) ≅
              (curriedTensor W).flip.obj B ⋙ (evaluation _ _).obj j)
      refine ⟨⟨fun {Y Z f g} => NatTrans.ext (funext fun j => ?_)⟩, ⟨fun {Y Z} f r => ?_⟩, hP⟩
      · change (f + g).app j ▷ B.obj j = f.app j ▷ B.obj j + g.app j ▷ B.obj j
        rw [NatTrans.app_add, MonoidalPreadditive.add_whiskerRight]
      refine NatTrans.ext (funext fun j => ?_)
      change (r • f).app j ▷ B.obj j = r • (f.app j ▷ B.obj j)
      rw [NatTrans.app_smul, MonoidalLinear.smul_whiskerRight]
  let hB : BimoduleCategory W W W :=
    { isBilinearCocontinuous_leftAction := IsTensorCategory.isBilinearCocontinuous_tensor
      isBilinearCocontinuous_rightAction := IsTensorCategory.isBilinearCocontinuous_tensor
      middleAssoc := fun a m b => α_ a m b
      middleAssoc_naturality_left := by intros; simp
      middleAssoc_naturality_mid := by intros; simp
      middleAssoc_naturality_right := by intros; simp
      pentagon_left := by intros; simp
      pentagon_right := by intros; simp
      triangle_left := by intros; simp
      triangle_right := by intros; simp }
  let z : ℚˣ → ∀ d : W, d ⟶ d := fun u d =>
    { app := fun j => d.map (Quiver.Hom.op (u : unop j ⟶ unop j))
      naturality := fun j j' f => by
        rw [← d.map_comp, ← d.map_comp]
        congr 1
        apply Quiver.Hom.unop_inj
        simp only [unop_comp, Quiver.Hom.unop_op]
        exact mul_comm (G := ℚˣ) f.unop u }
  have z_nat : ∀ (u : ℚˣ) {d d' : W} (f : d ⟶ d'), f ≫ z u d' = z u d ≫ f := fun u _ _ f =>
    NatTrans.ext (funext fun j => (f.naturality _).symm)
  have z_tensor : ∀ (u : ℚˣ) (d d' : W), z u (d ⊗ d') = z u d ⊗ₘ z u d' := fun u d d' =>
    NatTrans.ext (funext fun j => rfl)
  have z_inv : ∀ (u : ℚˣ) (d : W), z u d ≫ z u⁻¹ d = 𝟙 _ := fun u d =>
    NatTrans.ext (funext fun j => by
      change d.map _ ≫ d.map _ = 𝟙 _
      rw [← d.map_comp, ← d.map_id]
      congr 1
      apply Quiver.Hom.unop_inj
      exact mul_inv_cancel u)
  have z_inv' : ∀ (u : ℚˣ) (d : W), z u⁻¹ d ≫ z u d = 𝟙 _ := fun u d => by
    simpa using z_inv u⁻¹ d
  have z_one : ∀ d : W, z 1 d = 𝟙 d := fun d =>
    NatTrans.ext (funext fun j => by
      change d.map _ = 𝟙 _
      rw [← d.map_id]
      rfl)
  let θ : ℚˣ → ∀ U : W, U ≅ U := fun u U => ⟨z u U, z u⁻¹ U, z_inv u U, z_inv' u U⟩
  let L : W :=
    { obj := fun _ => ModuleCat.of ℚ ℚ
      map := fun g => ModuleCat.ofHom (Units.val (α := ℚ) g.unop • LinearMap.id)
      map_id := fun j => by
        ext
        simp only [unop_id, SingleObj.id_as_one]
        simp
      map_comp := fun f g => by
        ext
        simp only [unop_comp, SingleObj.comp_as_mul]
        simp [mul_comm]
        exact Units.val_mul _ _ }
  let u2 : ℚˣ := Units.mk0 2 two_ne_zero
  let a : Center W := ⟨L, twistHalfBraiding (θ u2) (fun f => z_nat u2 f)
    (fun U U' => z_tensor u2 U U') L⟩
  let b : Center W := ⟨L, twistHalfBraiding (θ 1) (fun f => z_nat 1 f)
    (fun U U' => z_tensor 1 U U') L⟩
  obtain ⟨s, -⟩ : ∃ s : CenteredStructure (𝟭 (Center W)) (𝟭 (Center W)) W,
      ∀ x c, s.η x c = x.2.β c := by
    refine ⟨{ η := fun x c => x.2.β c
              naturality_left := fun f m => f.comm m
              naturality_right := fun x _ _ g => x.2.naturality g
              action_left := fun x c m => x.2.monoidal c m
              action_right := fun x m d => x.2.monoidal m d
              tensor := fun x y c => ?_ }, fun _ _ => rfl⟩
    change ((x ⊗ y).2.β c).hom = (δ (𝟭 (Center W)) x y).f ▷ c ≫
      (α_ x.1 y.1 c).hom ≫ x.1 ◁ (y.2.β c).hom ≫ (α_ x.1 c y.1).inv ≫
      (x.2.β c).hom ▷ y.1 ≫ (α_ c x.1 y.1).hom ≫ c ◁ (μ (𝟭 (Center W)) x y).f
    simp [Center.tensor_β]
    erw [MonoidalCategory.id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp,
      Category.comp_id]
  have key := h (X := Center W) (C := W) (D := W) (F := 𝟭 (Center W)) (G := 𝟭 (Center W))
    (M := W) s a b (𝟙_ W)
  rw [centeredStructure_route_eq_iff s (𝟙_ W) (β_ a b).hom (β_ b a).hom (by simp) (by simp)]
    at key
  have e1 : (𝟙_ W) ◁ ((β_ a b).hom.f ≫ (β_ b a).hom.f) = 𝟙 _ := key
  have e2 : (β_ a b).hom.f ≫ (β_ b a).hom.f = 𝟙 _ := by
    have hl := leftUnitor_naturality ((β_ a b).hom.f ≫ (β_ b a).hom.f)
    rw [e1, Category.id_comp] at hl
    exact (cancel_epi _).1 (hl.symm.trans (Category.comp_id _).symm)
  have e2' : (L ◁ z u2 L ≫ (β_ L L).hom) ≫ (L ◁ z 1 L ≫ (β_ L L).hom) = 𝟙 _ := e2
  have e3 : L ◁ z u2 L = 𝟙 _ := by
    rw [z_one, MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.assoc,
      SymmetricCategory.symmetry, Category.comp_id] at e2'
    exact e2'
  have e4 : (ModuleCat.of ℚ ℚ ◁ ModuleCat.ofHom ((2 : ℚ) • LinearMap.id)).hom
      ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) = (1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ) :=
    congrArg (fun φ : L ⊗ L ⟶ L ⊗ L =>
      (φ.app (op (SingleObj.star ℚˣ))).hom ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ))) e3
  rw [ModuleCat.MonoidalCategory.whiskerLeft_apply] at e4
  have e5 := congrArg (TensorProduct.lid ℚ ℚ) e4
  simp at e5

end CategoryTheory.BrTensDiagram3
