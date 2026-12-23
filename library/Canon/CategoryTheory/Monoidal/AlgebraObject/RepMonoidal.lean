import Canon.CategoryTheory.Monoidal.AlgebraObject.RepA

noncomputable section

universe v u

namespace CategoryTheory.Mod

open MonoidalCategory MonObj Limits

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] (A : C) [MonObj A] [IsCommMonObj A]

/-- The monoidal category `(Rep A, ⊗_A, A)` of left modules over a commutative algebra `A` in a
braided monoidal category `C`: `V ⊗_A W` is the coequalizer of `μ₁ = μ_V ⊗ id_W` and
`μ₂ = (id_V ⊗ μ_W) R_{A,V}` (KO's `V ⊗ W / Im(μ₁ - μ₂)`), with `A` acting through `V`; the unit
is `A`, the left unitor `μ_V : A ⊗_A V → V` with inverse `ι_A ⊗ id_V`, the right unitor induced
by `μ_V ∘ R_{A,V}⁻¹`, and the associator induced by that of `C`. The carrier of `V ⊗ W` is
Mathlib's `Bimod.tensorBimod` of `toBimodBraided V` and `toBimodBraided W`; the structure is
induced along the fully faithful functor `M ↦ toBimodBraided M` into the monoidal category of
`A`-bimodules (the endomorphisms of `A` in `Bimod.monBicategory`). The defining passage lies
inside the proof of KO Theorem 1.5. Wider than the print: KO's semisimple abelian, `ℂ`-linear,
finite-dimensional `Hom`, rigid, balanced, simple-unit regime and `dim Hom(𝟙, A) = 1` are dropped;
coequalizers preserved by `⊗` on each side are assumed instead. Not claimed: that the opposite
crossing gives the same structure (it does not, off the symmetric case); anything on `Rep⁰ A`.
See more: Kirillov–Ostrik, On a q-analogue of the McKay correspondence and the ADE classification
of sl₂ conformal field theories, Theorem 1.5 and its proof (pdf pp. 6–7).
Catalogue: qt-con-monoidal-structure-on-rep-a. -/
@[instance_reducible]
def repMonoidal : MonoidalCategory (Mod C A) :=
  letI : Bicategory (Mon C) := Bimod.monBicategory
  letI : MonoidalCategory (Bimod (Mon.mk A) (Mon.mk A)) :=
    (inferInstance : MonoidalCategory (EndMonoidal (Mon.mk A)))
  let F : Mod C A ⥤ Bimod (Mon.mk A) (Mon.mk A) :=
    { obj := toBimodBraided
      map := fun {M N} f =>
        { hom := f.hom
          left_act_hom := IsModHom.smul_hom (A := A) (f := f.hom)
          right_act_hom := by
            have h : ModObj.smul (M := A) (X := M.X) ≫ f.hom =
                A ◁ f.hom ≫ ModObj.smul (M := A) (X := N.X) :=
              IsModHom.smul_hom (A := A) (f := f.hom)
            show ((β_ A M.X).inv ≫ _) ≫ f.hom = f.hom ▷ A ≫ (β_ A N.X).inv ≫ _
            rw [Category.assoc, h, BraidedCategory.braiding_inv_naturality_left_assoc] }
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  let hF : F.FullyFaithful :=
    { preimage := fun g => Hom.mk' g.hom g.left_act_hom
      map_preimage := fun _ => rfl
      preimage_map := fun _ => rfl }
  let T : Mod C A → Mod C A → Mod C A := fun V W =>
    { X := ((toBimodBraided V).tensorBimod (toBimodBraided W)).X
      mod :=
        { smul := ((toBimodBraided V).tensorBimod (toBimodBraided W)).actLeft
          one_smul := ((toBimodBraided V).tensorBimod (toBimodBraided W)).one_actLeft
          mul_smul := ((toBimodBraided V).tensorBimod (toBimodBraided W)).left_assoc } }
  have key : ∀ (R : Mon C) (P Q : Bimod R R),
      P.actRight = (β_ R.X P.X).inv ≫ P.actLeft →
      Q.actRight = (β_ R.X Q.X).inv ≫ Q.actLeft →
      (P.tensorBimod Q).actRight = (β_ R.X _).inv ≫ (P.tensorBimod Q).actLeft := by
    intro R P Q hP hQ
    have hc : (β_ R.X P.X).inv ▷ Q.X ≫ P.actLeft ▷ Q.X ≫
        coequalizer.π (P.actRight ▷ Q.X) ((α_ P.X R.X Q.X).hom ≫ P.X ◁ Q.actLeft) =
        (α_ P.X R.X Q.X).hom ≫ P.X ◁ Q.actLeft ≫ coequalizer.π _ _ := by
      rw [← comp_whiskerRight_assoc, ← hP]
      simpa only [Category.assoc] using
        coequalizer.condition (P.actRight ▷ Q.X) ((α_ P.X R.X Q.X).hom ≫ P.X ◁ Q.actLeft)
    have hn : coequalizer.π (P.actRight ▷ Q.X) ((α_ P.X R.X Q.X).hom ≫ P.X ◁ Q.actLeft) ▷
        R.X ≫ (β_ R.X (coequalizer (P.actRight ▷ Q.X)
          ((α_ P.X R.X Q.X).hom ≫ P.X ◁ Q.actLeft))).inv ≫
            Bimod.TensorBimod.actLeft P Q =
        (β_ R.X (P.X ⊗ Q.X)).inv ≫ R.X ◁
          coequalizer.π (P.actRight ▷ Q.X) ((α_ P.X R.X Q.X).hom ≫ P.X ◁ Q.actLeft) ≫
            Bimod.TensorBimod.actLeft P Q :=
      BraidedCategory.braiding_inv_naturality_left_assoc _ _ _
    refine (cancel_epi ((tensorRight R.X).map (coequalizer.π (P.actRight ▷ Q.X)
      ((α_ P.X R.X Q.X).hom ≫ P.X ◁ Q.actLeft)))).1 ?_
    change coequalizer.π (P.actRight ▷ Q.X) ((α_ P.X R.X Q.X).hom ≫ P.X ◁ Q.actLeft) ▷
        R.X ≫ Bimod.TensorBimod.actRight P Q =
      coequalizer.π (P.actRight ▷ Q.X) ((α_ P.X R.X Q.X).hom ≫ P.X ◁ Q.actLeft) ▷
        R.X ≫ (β_ R.X (coequalizer (P.actRight ▷ Q.X)
          ((α_ P.X R.X Q.X).hom ≫ P.X ◁ Q.actLeft))).inv ≫
            Bimod.TensorBimod.actLeft P Q
    have hcoh : ∀ {Z : C} (g : P.X ⊗ Q.X ⟶ Z), (β_ R.X P.X).inv ▷ Q.X ≫ P.actLeft ▷ Q.X ≫ g =
        (α_ P.X R.X Q.X).hom ≫ P.X ◁ Q.actLeft ≫ g → (α_ P.X Q.X R.X).hom ≫ P.X ◁ Q.actRight ≫ g =
          (β_ R.X (P.X ⊗ Q.X)).inv ≫ (α_ R.X P.X Q.X).inv ≫ P.actLeft ▷ Q.X ≫ g := by
      intro Z g hg
      rw [hQ, BraidedCategory.braiding_tensor_right_inv]
      simp only [Category.assoc, Iso.hom_inv_id_assoc, MonoidalCategory.whiskerLeft_comp, hg,
        Iso.inv_hom_id_assoc]
    rw [Bimod.TensorBimod.π_tensor_id_actRight P Q, hn, Bimod.TensorBimod.whiskerLeft_π_actLeft P Q]
    exact hcoh _ hc
  have hl : ∀ {X : C} (f g : A ⊗ X ⟶ X), f = g → f ≫ 𝟙 X = A ◁ 𝟙 X ≫ g := by
    intro X f g h; subst h; simp only [Category.comp_id, whiskerLeft_id, Category.id_comp]
  have hr : ∀ {X : C} (f g : X ⊗ A ⟶ X), f = g → f ≫ 𝟙 X = 𝟙 X ▷ A ≫ g := by
    intro X f g h; subst h; simp only [Category.comp_id, id_whiskerRight, Category.id_comp]
  let m : ∀ V W : Mod C A, F.obj V ⊗ F.obj W ≅ F.obj (T V W) := fun V W =>
    Bimod.isoOfIso (Iso.refl _) (hl _ _ rfl) (hr _ _ (key _ (F.obj V) (F.obj W) rfl rfl))
  have hcomm : (β_ A A).inv ≫ μ[A] = μ[A] := by rw [Iso.inv_comp_eq, IsCommMonObj.mul_comm]
  let ε : 𝟙_ (Bimod (Mon.mk A) (Mon.mk A)) ≅ F.obj (Mod.regular A) :=
    Bimod.isoOfIso (Iso.refl A) (hl _ _ rfl) (hr _ _ hcomm.symm)
  letI : MonoidalCategoryStruct (Mod C A) :=
    { tensorObj := T
      whiskerLeft := fun V _ _ f => hF.preimage ((m V _).inv ≫ (F.obj V ◁ F.map f) ≫ (m V _).hom)
      whiskerRight := fun f W => hF.preimage ((m _ W).inv ≫ (F.map f ▷ F.obj W) ≫ (m _ W).hom)
      tensorHom := fun f g => hF.preimage ((m _ _).inv ≫ (F.map f ⊗ₘ F.map g) ≫ (m _ _).hom)
      tensorUnit := Mod.regular A
      associator := fun U V W => hF.preimageIso
        (((m _ _).symm ≪≫ ((m _ _).symm ⊗ᵢ .refl _)) ≪≫ α_ (F.obj U) (F.obj V) (F.obj W) ≪≫
          ((.refl _ ⊗ᵢ m _ _) ≪≫ m _ _))
      leftUnitor := fun V => hF.preimageIso
        (((m _ _).symm ≪≫ (ε.symm ⊗ᵢ .refl _)) ≪≫ λ_ (F.obj V))
      rightUnitor := fun V => hF.preimageIso
        (((m _ _).symm ≪≫ (.refl _ ⊗ᵢ ε.symm)) ≪≫ ρ_ (F.obj V)) }
  haveI := hF.faithful
  Monoidal.induced F
    { μIso := m
      whiskerLeft_eq := fun _ _ _ _ => hF.map_preimage _
      whiskerRight_eq := fun _ _ => hF.map_preimage _
      tensorHom_eq := fun _ _ => hF.map_preimage _
      εIso := ε
      associator_eq := fun _ _ _ => hF.map_preimage _
      leftUnitor_eq := fun _ => hF.map_preimage _
      rightUnitor_eq := fun _ => hF.map_preimage _ }

end CategoryTheory.Mod
