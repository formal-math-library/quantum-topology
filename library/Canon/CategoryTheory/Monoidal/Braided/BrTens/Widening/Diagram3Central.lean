import Canon.CategoryTheory.Monoidal.Braided.BrTens.Widening.Diagram3
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Presentable.StrongGenerator

namespace CategoryTheory.BrTensDiagram3

open Limits MonoidalCategory MonoidalCategory.MonoidalLeftAction
  MonoidalCategory.MonoidalRightAction Functor.LaxMonoidal Functor.OplaxMonoidal Pr Opposite

/-- The printed diagram (3) is met at some central structure: over `Vect_ℚ` with the central
structure `(a, b) ↦ a ⊗ b` (lifted to the centre by the symmetry) and the regular bimodule
centered by the half-braidings, the route `η_{a, b ⊗ m}` then `η_{b, m ⊗ a}` is `η_{a ⊗ b, m}`.
So the hypotheses of `tensor_printed` are met by a closed central structure.
See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories, Definition 3.9
(the instance is ours).
Catalogue: qt-not-a-b-centered-structure-a-b-centered-bimodule-abbreviation. -/
theorem not_forall_printed_diagram3_ne :
    ¬ ∀ {A B C : Pr.{0, 0, 1} ℚ} [MonoidalCategory A] [BraidedCategory A]
      [IsTensorCategory ℚ A] [MonoidalCategory B] [BraidedCategory B] [IsTensorCategory ℚ B]
      [MonoidalCategory C] [IsTensorCategory ℚ C] {M : Pr.{0, 0, 1} ℚ}
      [MonoidalLeftAction C M] [MonoidalRightAction C M] [BimoduleCategory C C M]
      (σ : CentralStructure A B C) (s : CenteredStructure σ.functor σ.functor M) (a b : A × B)
      (m : M),
      (δ σ.functor a b).f ⊵ₗ m ≫ (αₗ (σ.functor.obj a).1 (σ.functor.obj b).1 m).hom ≫
        (s.η a ((σ.functor.obj b).1 ⊙ₗ m)).hom ≫
        (BimoduleAction.middleAssoc (σ.functor.obj b).1 m (σ.functor.obj a).1).hom ≫
        (s.η b (m ⊙ᵣ (σ.functor.obj a).1)).hom ≫
        (αᵣ m (σ.functor.obj a).1 (σ.functor.obj b).1).inv ≫ m ⊴ᵣ (μ σ.functor a b).f ≠
      (s.η (a ⊗ b) m).hom := by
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
  let V : Pr.{0, 0, 1} ℚ := ⟨ModuleCat.{0} ℚ⟩
  have hT : IsTensorCategory ℚ V :=
    ⟨⟨fun _ => ⟨inferInstance, inferInstance, inferInstance⟩,
      fun Y => ⟨inferInstance, inferInstance,
        preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight Y)⟩⟩⟩
  let hB : BimoduleCategory V V V :=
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
  have key : ∀ x₁ x₂ y₁ y₂ : ModuleCat.{0} ℚ, (β_ x₁ y₁).hom ⊗ₘ (β_ y₂ x₂).inv =
      tensorδ x₁ x₂ y₁ y₂ ≫ (β_ (x₁ ⊗ x₂) (y₁ ⊗ y₂)).hom ≫ tensorμ y₁ y₂ x₁ x₂ := by
    intro x₁ x₂ y₁ y₂
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro m n
    induction m using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      induction n using TensorProduct.induction_on with
      | zero => simp
      | tmul c d => rfl
      | add u v hu hv => simp only [TensorProduct.tmul_add, map_add, hu, hv]
    | add u v hu hv => simp only [TensorProduct.add_tmul, map_add, hu, hv]
  let Fσ : ModuleCat.{0} ℚ × ModuleCat.{0} ℚ ⥤ Center (ModuleCat.{0} ℚ) :=
    tensor _ ⋙ Center.ofBraided _
  let σ : CentralStructure V V V :=
    { functor := Fσ
      map_braiding := fun x y => by
        ext1
        simp only [Fσ, Functor.comp_map, Center.ofBraided_map_f, tensor_map, Center.comp_f,
          Functor.OplaxMonoidal.comp_δ, Functor.LaxMonoidal.comp_μ, Center.ofBraided_δ_f,
          Center.ofBraided_μ_f, tensor_δ, tensor_μ, Functor.comp_obj]
        exact key x.1 x.2 y.1 y.2
      isBilinearCocontinuous := by
        obtain ⟨h1, h2⟩ := hT.isBilinearCocontinuous_tensor
        refine ⟨fun X => ?_, fun Y => ?_⟩
        · obtain ⟨hA, hL, hP⟩ := h1 X
          let e : (curriedTensor V).obj X ≅ (Functor.curryObj (Fσ ⋙ Center.forget V)).obj X :=
            NatIso.ofComponents (fun _ => Iso.refl _) (fun g => by
              simp only [Fσ, Functor.curryObj, Iso.refl_hom]
              exact (Category.comp_id _).trans ((Category.id_comp _).trans (by simp)).symm)
          exact ⟨Functor.additive_of_iso (e := e), Functor.linear_of_iso (R := ℚ) (e := e),
            preservesColimits_of_natIso e⟩
        · obtain ⟨hA, hL, hP⟩ := h2 Y
          let e : (curriedTensor V).flip.obj Y ≅
              (Functor.curryObj (Fσ ⋙ Center.forget V)).flip.obj Y :=
            NatIso.ofComponents (fun _ => Iso.refl _) (fun g => by
              simp only [Fσ, Functor.curryObj, Iso.refl_hom]
              exact (Category.comp_id _).trans ((Category.id_comp _).trans (by simp)).symm)
          exact ⟨Functor.additive_of_iso (e := e), Functor.linear_of_iso (R := ℚ) (e := e),
            preservesColimits_of_natIso e⟩ }
  obtain ⟨s, -⟩ : ∃ s : CenteredStructure σ.functor σ.functor V,
      ∀ x c, s.η x c = (σ.functor.obj x).2.β c := by
    refine ⟨{ η := fun x c => (σ.functor.obj x).2.β c
              naturality_left := fun f m => (σ.functor.map f).comm m
              naturality_right := fun x _ _ g => (σ.functor.obj x).2.naturality g
              action_left := fun x c m => (σ.functor.obj x).2.monoidal c m
              action_right := fun x m d => (σ.functor.obj x).2.monoidal m d
              tensor := fun x y c => ?_ }, fun _ _ => rfl⟩
    change ((σ.functor.obj (x ⊗ y)).2.β c).hom = (δ σ.functor x y).f ▷ c ≫
      (α_ (σ.functor.obj x).1 (σ.functor.obj y).1 c).hom ≫
      (σ.functor.obj x).1 ◁ ((σ.functor.obj y).2.β c).hom ≫
      (α_ (σ.functor.obj x).1 c (σ.functor.obj y).1).inv ≫
      ((σ.functor.obj x).2.β c).hom ▷ (σ.functor.obj y).1 ≫
      (α_ c (σ.functor.obj x).1 (σ.functor.obj y).1).hom ≫ c ◁ (μ σ.functor x y).f
    have h1 := (δ σ.functor x y).comm c
    have h2 : (δ σ.functor x y).f ≫ (μ σ.functor x y).f = 𝟙 _ := by
      rw [← Center.comp_f, Functor.Monoidal.δ_μ, Center.id_f]
    calc ((σ.functor.obj (x ⊗ y)).2.β c).hom
        = ((σ.functor.obj (x ⊗ y)).2.β c).hom ≫ c ◁ (δ σ.functor x y).f ≫
            c ◁ (μ σ.functor x y).f := by
          rw [← whiskerLeft_comp, h2, whiskerLeft_id, Category.comp_id]
      _ = (δ σ.functor x y).f ▷ c ≫ ((σ.functor.obj x ⊗ σ.functor.obj y).2.β c).hom ≫
            c ◁ (μ σ.functor x y).f := by
          rw [← reassoc_of% h1]
      _ = _ := by simp [Center.tensor_β]
  exact h (A := V) (B := V) (C := V) (M := V) σ s (𝟙_ _) (𝟙_ _) (𝟙_ _)
    (tensor_printed_of_symmetric (fun x y => SymmetricCategory.symmetry x y)
      (fun x y => SymmetricCategory.symmetry x y) σ σ s _ _ _)

end CategoryTheory.BrTensDiagram3
