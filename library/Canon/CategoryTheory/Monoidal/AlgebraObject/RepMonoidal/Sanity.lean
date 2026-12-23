import Canon.CategoryTheory.Monoidal.AlgebraObject.RepMonoidal
import Canon.CategoryTheory.Monoidal.AlgebraObject.Bimodule
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

noncomputable section

universe v u

namespace CategoryTheory.Mod.RepMonoidalCompanion

open MonoidalCategory MonObj Limits

section Rows

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] (A : C) [MonObj A] [IsCommMonObj A]

attribute [local instance] repMonoidal

/-- The projection `p V W : V ⊗ W ↠ V ⊗_A W`, the `coequalizer.π` of the pair of
`Bimod.tensorBimod` for `toBimodBraided V` and `toBimodBraided W`.
See more: Kirillov–Ostrik, On a q-analogue of the McKay correspondence and the ADE classification
of sl₂ conformal field theories, Theorem 1.5 and its proof (pdf pp. 6–7).
Catalogue: qt-con-monoidal-structure-on-rep-a. -/
def proj (V W : Mod C A) : V.X ⊗ W.X ⟶ (V ⊗ W).X :=
  coequalizer.π ((toBimodBraided V).actRight ▷ W.X)
    ((α_ V.X A W.X).hom ≫ V.X ◁ (toBimodBraided W).actLeft)

/-- The carrier of `V ⊗ W` is Mathlib's relative tensor product of the two bimodules.
See more: Kirillov–Ostrik, On a q-analogue of the McKay correspondence and the ADE classification
of sl₂ conformal field theories, Theorem 1.5 and its proof (pdf pp. 6–7).
Catalogue: qt-con-monoidal-structure-on-rep-a. -/
theorem tensorObj_X (V W : Mod C A) :
    (V ⊗ W).X = ((toBimodBraided V).tensorBimod (toBimodBraided W)).X := rfl

/-- the unit object of `Rep A` has carrier `A`.
See more: Kirillov–Ostrik, On a q-analogue of the McKay correspondence and the ADE classification
of sl₂ conformal field theories, Theorem 1.5 and its proof (pdf pp. 6–7).
Catalogue: qt-con-monoidal-structure-on-rep-a. -/
theorem tensorUnit_X : (𝟙_ (Mod C A)).X = A := rfl

/-- The unit object of `Rep A` is `A` acting on itself.
See more: Kirillov–Ostrik, On a q-analogue of the McKay correspondence and the ADE classification
of sl₂ conformal field theories, Theorem 1.5 and its proof (pdf pp. 6–7).
Catalogue: qt-con-monoidal-structure-on-rep-a. -/
theorem tensorUnit_iso_regular : Nonempty (𝟙_ (Mod C A) ≅ Mod.regular A) := ⟨Iso.refl _⟩

/-- `p V W` is a coequalizer of the printed `μ₁ = μ_V ⊗ id_W` and
`μ₂ = (id_V ⊗ μ_W) R_{A,V}` (`R_{A,V} = (β_ A V.X).hom`), and the action on `V ⊗_A W` is `μ₁`
pushed through `p`.
See more: Kirillov–Ostrik, On a q-analogue of the McKay correspondence and the ADE classification
of sl₂ conformal field theories, Theorem 1.5 and its proof (pdf pp. 6–7).
Catalogue: qt-con-monoidal-structure-on-rep-a. -/
theorem coequalizer_mu (V W : Mod C A) :
    (∃ h : ((α_ A V.X W.X).inv ≫ ModObj.smul (M := A) (X := V.X) ▷ W.X) ≫ proj A V W =
        ((α_ A V.X W.X).inv ≫ (β_ A V.X).hom ▷ W.X ≫ (α_ V.X A W.X).hom ≫
          V.X ◁ ModObj.smul (M := A) (X := W.X)) ≫ proj A V W,
      Nonempty (IsColimit (Cofork.ofπ (proj A V W) h))) ∧
    ((α_ A V.X W.X).inv ≫ ModObj.smul (M := A) (X := V.X) ▷ W.X) ≫ proj A V W =
      A ◁ proj A V W ≫ ModObj.smul (M := A) (X := (V ⊗ W).X) := by
  let φ : A ⊗ V.X ⊗ W.X ≅ (V.X ⊗ A) ⊗ W.X :=
    (α_ A V.X W.X).symm ≪≫ whiskerRightIso (β_ A V.X) W.X
  have hf : (α_ A V.X W.X).inv ≫ ModObj.smul (M := A) (X := V.X) ▷ W.X =
      φ.hom ≫ ((β_ A V.X).inv ≫ ModObj.smul (M := A) (X := V.X)) ▷ W.X := by
    change _ = ((α_ A V.X W.X).inv ≫ (β_ A V.X).hom ▷ W.X) ≫
      ((β_ A V.X).inv ≫ ModObj.smul (M := A) (X := V.X)) ▷ W.X
    rw [comp_whiskerRight, Category.assoc, hom_inv_whiskerRight_assoc]
  have hg : (α_ A V.X W.X).inv ≫ (β_ A V.X).hom ▷ W.X ≫ (α_ V.X A W.X).hom ≫
      V.X ◁ ModObj.smul (M := A) (X := W.X) =
      φ.hom ≫ (α_ V.X A W.X).hom ≫ V.X ◁ ModObj.smul (M := A) (X := W.X) := by
    change _ = ((α_ A V.X W.X).inv ≫ (β_ A V.X).hom ▷ W.X) ≫ (α_ V.X A W.X).hom ≫
      V.X ◁ ModObj.smul (M := A) (X := W.X)
    simp only [Category.assoc]
  have hcond : ((β_ A V.X).inv ≫ ModObj.smul (M := A) (X := V.X)) ▷ W.X ≫ proj A V W =
      ((α_ V.X A W.X).hom ≫ V.X ◁ ModObj.smul (M := A) (X := W.X)) ≫ proj A V W :=
    coequalizer.condition ((toBimodBraided V).actRight ▷ W.X)
      ((α_ V.X A W.X).hom ≫ V.X ◁ (toBimodBraided W).actLeft)
  have h : ((α_ A V.X W.X).inv ≫ ModObj.smul (M := A) (X := V.X) ▷ W.X) ≫ proj A V W =
      ((α_ A V.X W.X).inv ≫ (β_ A V.X).hom ▷ W.X ≫ (α_ V.X A W.X).hom ≫
        V.X ◁ ModObj.smul (M := A) (X := W.X)) ≫ proj A V W := by
    rw [hf, hg]
    simpa only [Category.assoc] using congrArg (fun x => φ.hom ≫ x) hcond
  refine ⟨⟨h, ⟨Cofork.IsColimit.mk' _ fun s => ?_⟩⟩, ?_⟩
  · have hs : ((β_ A V.X).inv ≫ ModObj.smul (M := A) (X := V.X)) ▷ W.X ≫ s.π =
        ((α_ V.X A W.X).hom ≫ V.X ◁ ModObj.smul (M := A) (X := W.X)) ≫ s.π := by
      apply (cancel_epi φ.hom).1
      have hs0 : (φ.hom ≫ ((β_ A V.X).inv ≫ ModObj.smul (M := A) (X := V.X)) ▷ W.X) ≫ s.π =
          (φ.hom ≫ (α_ V.X A W.X).hom ≫ V.X ◁ ModObj.smul (M := A) (X := W.X)) ≫ s.π := by
        rw [← hf, ← hg]
        exact s.condition
      simpa only [Category.assoc] using hs0
    refine ⟨(coequalizer.desc (f := (toBimodBraided V).actRight ▷ W.X)
      (g := (α_ V.X A W.X).hom ≫ V.X ◁ (toBimodBraided W).actLeft) s.π hs :
        (V ⊗ W).X ⟶ s.pt), coequalizer.π_desc _ _, fun {m} hm => ?_⟩
    exact coequalizer.hom_ext (hm.trans (coequalizer.π_desc _ _).symm)
  · exact (Category.assoc _ _ _).trans
      (Bimod.TensorBimod.whiskerLeft_π_actLeft (toBimodBraided V) (toBimodBraided W)).symm

/-- K: for preadditive `C`, `p V W` is a cokernel of `μ₁ - μ₂`, KO's `V ⊗ W / Im(μ₁ - μ₂)`.
See more: Kirillov–Ostrik, On a q-analogue of the McKay correspondence and the ADE classification
of sl₂ conformal field theories, Theorem 1.5 and its proof (pdf pp. 6–7).
Catalogue: qt-con-monoidal-structure-on-rep-a. -/
theorem cokernel_mu [Preadditive C] (V W : Mod C A) :
    ∃ h : (((α_ A V.X W.X).inv ≫ ModObj.smul (M := A) (X := V.X) ▷ W.X) -
        ((α_ A V.X W.X).inv ≫ (β_ A V.X).hom ▷ W.X ≫ (α_ V.X A W.X).hom ≫
          V.X ◁ ModObj.smul (M := A) (X := W.X))) ≫ proj A V W = 0,
      Nonempty (IsColimit (CokernelCofork.ofπ (proj A V W) h)) := by
  obtain ⟨⟨h, ⟨hc⟩⟩, -⟩ := coequalizer_mu A V W
  refine ⟨by rw [Preadditive.sub_comp, h, sub_self], ⟨CokernelCofork.IsColimit.ofπ _ _
    (fun k hk => Cofork.IsColimit.desc hc k
      (sub_eq_zero.1 (by rw [← Preadditive.sub_comp]; exact hk)))
    (fun k hk => Cofork.IsColimit.π_desc' hc k _)
    (fun k hk m hm => Cofork.IsColimit.hom_ext hc ?_)⟩⟩
  rw [Cofork.IsColimit.π_desc']
  exact hm

/-- L: the left unitor is KO's `μ_V : A ⊗_A V → V`, its inverse `ι_A ⊗ id_V` followed by `p`.
See more: Kirillov–Ostrik, On a q-analogue of the McKay correspondence and the ADE classification
of sl₂ conformal field theories, Theorem 1.5 and its proof (pdf pp. 6–7).
Catalogue: qt-con-monoidal-structure-on-rep-a. -/
theorem leftUnitor_hom (V : Mod C A) :
    proj A (𝟙_ _) V ≫ (λ_ V).hom.hom = ModObj.smul (M := A) (X := V.X) ∧
      (λ_ V).inv.hom = (λ_ V.X).inv ≫ η[A] ▷ V.X ≫ proj A (𝟙_ _) V := by
  constructor
  · unfold_projs
    dsimp only
    delta Bimod.monBicategory
    unfold_projs
    simp [proj, Functor.FullyFaithful.preimageIso, Bimod.leftUnitorBimod,
      Bimod.LeftUnitorBimod.hom, toBimodBraided]
    unfold_projs
    simp
    refine (coequalizer.π_colimMap_desc ..).trans ?_
    exact (congrArg (fun x => x ≫ _) (MonoidalCategory.id_whiskerRight A V.X)).trans
      (Category.id_comp _)
  · unfold_projs
    dsimp only
    delta Bimod.monBicategory
    unfold_projs
    simp [proj, Functor.FullyFaithful.preimageIso, Bimod.leftUnitorBimod,
      Bimod.LeftUnitorBimod.inv, toBimodBraided]
    unfold_projs
    simp
    refine (Category.assoc _ _ _).trans (whisker_eq _ ((Category.assoc _ _ _).trans
      (whisker_eq _ ((ι_colimMap ..).trans ?_))))
    exact (congrArg (fun x => x ≫ _) (MonoidalCategory.id_whiskerRight A V.X)).trans
      (Category.id_comp _)

/-- R: the right unitor is induced by `μ_V ∘ R_{A,V}⁻¹ : V ⊗ A → V`.
See more: Kirillov–Ostrik, On a q-analogue of the McKay correspondence and the ADE classification
of sl₂ conformal field theories, Theorem 1.5 and its proof (pdf pp. 6–7).
Catalogue: qt-con-monoidal-structure-on-rep-a. -/
theorem rightUnitor_hom (V : Mod C A) :
    proj A V (𝟙_ _) ≫ (ρ_ V).hom.hom = (β_ A V.X).inv ≫ ModObj.smul (M := A) (X := V.X) := by
  unfold_projs
  dsimp only
  delta Bimod.monBicategory
  unfold_projs
  simp [proj, Functor.FullyFaithful.preimageIso, Bimod.rightUnitorBimod,
    Bimod.RightUnitorBimod.hom, toBimodBraided]
  unfold_projs
  simp
  refine (coequalizer.π_colimMap_desc ..).trans ?_
  exact (congrArg (fun x => x ≫ _) (MonoidalCategory.whiskerLeft_id V.X A)).trans
    (Category.id_comp _)

/-- F: `f ⊗ g` is induced by `f.hom ⊗ g.hom` through the projections.
See more: Kirillov–Ostrik, On a q-analogue of the McKay correspondence and the ADE classification
of sl₂ conformal field theories, Theorem 1.5 and its proof (pdf pp. 6–7).
Catalogue: qt-con-monoidal-structure-on-rep-a. -/
theorem tensorHom_hom {V V' W W' : Mod C A} (f : V ⟶ V') (g : W ⟶ W') :
    proj A V W ≫ (f ⊗ₘ g).hom = (f.hom ⊗ₘ g.hom) ≫ proj A V' W' := by
  unfold_projs
  dsimp only
  simp [proj, toBimodBraided]
  refine (ι_colimMap_assoc ..).trans ((whisker_eq _ (ι_colimMap ..)).trans ?_)
  simp only [parallelPairHom_app_one]
  exact ((congrArg (fun x => x ≫ _) (MonoidalCategory.tensorHom_def f.hom g.hom)).trans
    (Category.assoc _ _ _)).symm

end Rows

/-- A braided abelian left rigid category has
coequalizers, preserved by tensoring on either side.
See more: Kirillov–Ostrik, On a q-analogue of the McKay correspondence and the ADE classification
of sl₂ conformal field theories, Theorem 1.5 and its proof (pdf pp. 6–7).
Catalogue: qt-con-monoidal-structure-on-rep-a. -/
theorem regime_of_abelian_leftRigid (D : Type u) [Category.{v} D] [MonoidalCategory D]
    [BraidedCategory D] [Abelian D] [LeftRigidCategory D] :
    HasCoequalizers D ∧ (∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorLeft X)) ∧
      ∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorRight X) := by
  let _ : MonoidalClosed D := monoidalClosedOfLeftRigidCategory D
  have hl : ∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorLeft X) := fun X =>
    (ihom.adjunction X).leftAdjoint_preservesColimits
  exact ⟨inferInstance, hl, fun X =>
    preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight X)⟩

section Symmetric

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

attribute [local instance] repMonoidal

/-- In a symmetric category, `V ⊗_A W` agrees with the library's `Mod.relTensor`, built
with the symmetry as crossing.
See more: Kirillov–Ostrik, On a q-analogue of the McKay correspondence and the ADE classification
of sl₂ conformal field theories, Theorem 1.5 and its proof (pdf pp. 6–7).
Catalogue: qt-con-monoidal-structure-on-rep-a. -/
theorem tensorObj_iso_relTensor (A : Mon C) [IsCommMonObj A.X] (V W : Mod C A.X) :
    Nonempty ((V ⊗ W).X ≅ (Mod.relTensor (A := A) V W).X) := by
  change Nonempty (coequalizer ((toBimodBraided V).actRight ▷ W.X)
      ((α_ V.X A.X W.X).hom ≫ V.X ◁ (toBimodBraided W).actLeft) ≅
    coequalizer ((toBimod (A := A) V).actRight ▷ W.X)
      ((α_ V.X A.X W.X).hom ≫ V.X ◁ (toBimod (A := A) W).actLeft))
  exact ⟨HasColimit.isoOfNatIso (parallelPair.ext (Iso.refl _) (Iso.refl _)
    (by simp [toBimodBraided, toBimod, SymmetricCategory.braiding_swap_eq_inv_braiding])
    (by simp [toBimodBraided, toBimod]))⟩

end Symmetric

end CategoryTheory.Mod.RepMonoidalCompanion

