import Canon.Lemmas.DeligneProduct.Solvable.Defs
import Canon.Lemmas.Bimod.Ambient
import Canon.Lemmas.Bimod.Splitting

/-!
# The tensor product over the external product of two algebras

* `BimodCatB.nonempty_tensor_iso_of_split`: a bimodule `Y` with a split epimorphism
  `f : X.X ⊗ X'.X ⟶ Y.X` that identifies the two middle actions, respects the outer actions and
  whose section `g` satisfies `f ≫ g = (m ⊗ n ↦ ∑ m b' ⊗ b'' n)` for a section `c` of the right
  action of `X`, is the tensor product of `X` and `X'` over the algebra.
* `CategoryTheory.Functor.μ_map_coequalizes`, `CategoryTheory.Functor.μ_map_actLeft`,
  `CategoryTheory.Functor.μ_map_actRight`, `CategoryTheory.Functor.μ_map_map_δ`,
  `CategoryTheory.Functor.map_δ_μ_map`: a monoidal functor `F` carries such a presentation of
  `Q` by `M`, `M'` to one of `F Q` by `F M`, `F M'`, with `μ_F ≫ F f` and `F g ≫ δ_F`.
* `TensorCat.deligneBimod_tensor`: the tensor product over `T (B, B')` of the images of two
  pairs of bimodules is the image of the pair of tensor products, for special Frobenius `B`, `B'`.
-/

universe w v v₁ v₂ u₁ u₂ u₃

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory MonObj

namespace BimodCatB

variable {E : Type u₂} [Category.{v₂} E] [MonoidalCategory E] [HasCoequalizers E]
  [∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorRight X)] {A : Mon E}

/-- A split presentation of a tensor product of bimodules. Let `f : X.X ⊗ X'.X ⟶ Y.X` identify
the two actions of `A` in the middle and respect the left and the right action, and let `g` be
a section of `f` such that `f ≫ g` is `m ⊗ n ↦ c(m) n`, where `c : X.X ⟶ X.X ⊗ A.X` is a
section of the right action of `X`. Then `Y` is isomorphic to the tensor product of `X` and
`X'` over `A`. -/
theorem nonempty_tensor_iso_of_split (X X' Y : BimodCatB A) (f : X.X ⊗ X'.X ⟶ Y.X)
    (g : Y.X ⟶ X.X ⊗ X'.X) (c : X.X ⟶ X.X ⊗ A.X)
    (hcond : X.actRight ▷ X'.X ≫ f = (α_ X.X A.X X'.X).hom ≫ X.X ◁ X'.actLeft ≫ f)
    (hgf : g ≫ f = 𝟙 Y.X) (hc : c ≫ X.actRight = 𝟙 X.X)
    (hfg : f ≫ g = c ▷ X'.X ≫ (α_ X.X A.X X'.X).hom ≫ X.X ◁ X'.actLeft)
    (hl : A.X ◁ f ≫ Y.actLeft = (α_ A.X X.X X'.X).inv ≫ X.actLeft ▷ X'.X ≫ f)
    (hr : f ▷ A.X ≫ Y.actRight = (α_ X.X X'.X A.X).hom ≫ X.X ◁ X'.actRight ≫ f) :
    Nonempty (X ⊗ X' ≅ Y) := by
  have h1 : desc X X' f hcond ≫ g ≫ π X X' = 𝟙 (X ⊗ X' : BimodCatB A).X := by
    rw [← cancel_epi (π X X'), ← Category.assoc, π_desc, reassoc_of% hfg, ← condition,
      ← comp_whiskerRight_assoc, hc, id_whiskerRight, Category.id_comp, Category.comp_id]
  have h2 : (g ≫ π X X') ≫ desc X X' f hcond = 𝟙 Y.X := by
    rw [Category.assoc, π_desc, hgf]
  refine ⟨Bimod.isoOfIso ⟨desc X X' f hcond, g ≫ π X X', h1, h2⟩ ?_ ?_⟩
  · change (X ⊗ X' : BimodCatB A).actLeft ≫ desc X X' f hcond =
      A.X ◁ desc X X' f hcond ≫ Y.actLeft
    rw [← cancel_epi (A.X ◁ π X X'), whiskerLeft_π_actLeft_assoc, π_desc,
      ← whiskerLeft_comp_assoc, π_desc, hl]
  · change (X ⊗ X' : BimodCatB A).actRight ≫ desc X X' f hcond =
      desc X X' f hcond ▷ A.X ≫ Y.actRight
    rw [← cancel_epi (π X X' ▷ A.X), π_whiskerRight_actRight_assoc, π_desc,
      ← comp_whiskerRight_assoc, π_desc, hr]

end BimodCatB

namespace CategoryTheory.Functor

open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal

variable {P : Type u₁} [Category.{v₁} P] [MonoidalCategory P]
  {E : Type u₂} [Category.{v₂} E] [MonoidalCategory E]
  (F : P ⥤ E) [F.Monoidal] {A : Mon P} (M M' Q : Bimod A A)

/-- If `π : M.X ⊗ M'.X ⟶ Q.X` identifies the two actions of `A` in the middle, then
`μ_F ≫ F π` identifies the two actions of `F A` in the middle of `F M.X ⊗ F M'.X`. -/
theorem μ_map_coequalizes {π : M.X ⊗ M'.X ⟶ Q.X}
    (hcond : M.actRight ▷ M'.X ≫ π = (α_ M.X A.X M'.X).hom ≫ M.X ◁ M'.actLeft ≫ π) :
    (LaxMonoidal.μ F M.X A.X ≫ F.map M.actRight) ▷ F.obj M'.X ≫
        LaxMonoidal.μ F M.X M'.X ≫ F.map π =
      (α_ (F.obj M.X) (F.obj A.X) (F.obj M'.X)).hom ≫
        F.obj M.X ◁ (LaxMonoidal.μ F A.X M'.X ≫ F.map M'.actLeft) ≫
          LaxMonoidal.μ F M.X M'.X ≫ F.map π := by
  rw [comp_whiskerRight, Category.assoc, μ_natural_left_assoc, ← F.map_comp, hcond,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, μ_natural_right_assoc, F.map_comp,
    F.map_comp, LaxMonoidal.associativity_assoc]

/-- If `π : M.X ⊗ M'.X ⟶ Q.X` respects the left actions of `A`, then `μ_F ≫ F π` respects the
left actions of `F A`. -/
theorem μ_map_actLeft {π : M.X ⊗ M'.X ⟶ Q.X}
    (hl : A.X ◁ π ≫ Q.actLeft = (α_ A.X M.X M'.X).inv ≫ M.actLeft ▷ M'.X ≫ π) :
    F.obj A.X ◁ (LaxMonoidal.μ F M.X M'.X ≫ F.map π) ≫
        LaxMonoidal.μ F A.X Q.X ≫ F.map Q.actLeft =
      (α_ (F.obj A.X) (F.obj M.X) (F.obj M'.X)).inv ≫
        (LaxMonoidal.μ F A.X M.X ≫ F.map M.actLeft) ▷ F.obj M'.X ≫
          LaxMonoidal.μ F M.X M'.X ≫ F.map π := by
  rw [comp_whiskerRight, Category.assoc, μ_natural_left_assoc, ← F.map_comp,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, μ_natural_right_assoc, ← F.map_comp, hl]
  simp only [F.map_comp]
  rw [LaxMonoidal.associativity_inv_assoc]

/-- If `π : M.X ⊗ M'.X ⟶ Q.X` respects the right actions of `A`, then `μ_F ≫ F π` respects the
right actions of `F A`. -/
theorem μ_map_actRight {π : M.X ⊗ M'.X ⟶ Q.X}
    (hr : π ▷ A.X ≫ Q.actRight = (α_ M.X M'.X A.X).hom ≫ M.X ◁ M'.actRight ≫ π) :
    (LaxMonoidal.μ F M.X M'.X ≫ F.map π) ▷ F.obj A.X ≫
        LaxMonoidal.μ F Q.X A.X ≫ F.map Q.actRight =
      (α_ (F.obj M.X) (F.obj M'.X) (F.obj A.X)).hom ≫
        F.obj M.X ◁ (LaxMonoidal.μ F M'.X A.X ≫ F.map M'.actRight) ≫
          LaxMonoidal.μ F M.X M'.X ≫ F.map π := by
  rw [comp_whiskerRight, Category.assoc, μ_natural_left_assoc, ← F.map_comp, hr,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, μ_natural_right_assoc]
  simp only [F.map_comp]
  rw [LaxMonoidal.associativity_assoc]

/-- If `π ≫ σ` is `m ⊗ n ↦ c(m) n` on `M.X ⊗ M'.X`, then `(μ_F ≫ F π) ≫ (F σ ≫ δ_F)` is
`m ⊗ n ↦ (F c ≫ δ_F)(m) n` on `F M.X ⊗ F M'.X`. -/
theorem μ_map_map_δ {π : M.X ⊗ M'.X ⟶ Q.X} {σ : Q.X ⟶ M.X ⊗ M'.X} {c : M.X ⟶ M.X ⊗ A.X}
    (hπσ : π ≫ σ = c ▷ M'.X ≫ (α_ M.X A.X M'.X).hom ≫ M.X ◁ M'.actLeft) :
    (LaxMonoidal.μ F M.X M'.X ≫ F.map π) ≫ F.map σ ≫ OplaxMonoidal.δ F M.X M'.X =
      (F.map c ≫ OplaxMonoidal.δ F M.X A.X) ▷ F.obj M'.X ≫
        (α_ (F.obj M.X) (F.obj A.X) (F.obj M'.X)).hom ≫
          F.obj M.X ◁ (LaxMonoidal.μ F A.X M'.X ≫ F.map M'.actLeft) := by
  have key : LaxMonoidal.μ F (M.X ⊗ A.X) M'.X ≫ F.map (α_ M.X A.X M'.X).hom ≫
        OplaxMonoidal.δ F M.X (A.X ⊗ M'.X) =
      OplaxMonoidal.δ F M.X A.X ▷ F.obj M'.X ≫
        (α_ (F.obj M.X) (F.obj A.X) (F.obj M'.X)).hom ≫
          F.obj M.X ◁ LaxMonoidal.μ F A.X M'.X := by
    rw [← cancel_epi (LaxMonoidal.μ F M.X A.X ▷ F.obj M'.X), LaxMonoidal.associativity_assoc, μ_δ,
      Category.comp_id, whiskerRight_μ_δ_assoc]
  rw [Category.assoc, ← F.map_comp_assoc, hπσ, F.map_comp, F.map_comp, Category.assoc,
    Category.assoc, ← μ_natural_left_assoc, ← δ_natural_right, reassoc_of% key, comp_whiskerRight,
    MonoidalCategory.whiskerLeft_comp]
  simp only [Category.assoc]

/-- If `σ` is a section of `π : X ⊗ Y ⟶ Z`, then `F σ ≫ δ_F` is a section of `μ_F ≫ F π`. -/
theorem map_δ_μ_map {X Y Z : P} {σ : Z ⟶ X ⊗ Y} {π : X ⊗ Y ⟶ Z} (h : σ ≫ π = 𝟙 Z) :
    (F.map σ ≫ OplaxMonoidal.δ F X Y) ≫ LaxMonoidal.μ F X Y ≫ F.map π = 𝟙 (F.obj Z) := by
  rw [Category.assoc, δ_μ_assoc, ← F.map_comp, h, F.map_id]

end CategoryTheory.Functor

namespace TensorCat

variable {C : Type u₁} [Category.{v} C] [MonoidalCategory C] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  {D : Type u₂} [Category.{v} D] [MonoidalCategory D] [HasCoequalizers D]
  [∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  {E : Type u₃} [Category.{v} E] [MonoidalCategory E] [HasCoequalizers E]
  [∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  (T : C × D ⥤ E) [T.Monoidal] (B : Mon C) (B' : Mon D)

/-- The tensor product over `T (B, B')` of the images of two pairs
of bimodules is the image of the pair of tensor products. -/
theorem deligneBimod_tensor (hB : IsSpecialFrobenius B.X) (hB' : IsSpecialFrobenius B'.X)
    (M M' : BimodCatB B) (N N' : BimodCatB B') :
    Nonempty ((deligneBimod T B B').obj (M, N) ⊗ (deligneBimod T B B').obj (M', N') ≅
      (deligneBimod T B B').obj (M ⊗ M', N ⊗ N')) := by
  obtain ⟨-, b, -, -, hc, hd⟩ := hB
  obtain ⟨-, b', -, -, hc', hd'⟩ := hB'
  have hcond : (Bimod.prod M N).actRight ▷ (Bimod.prod M' N').X ≫
        Prod.mkHom (BimodCatB.π M M') (BimodCatB.π N N') =
      (α_ (Bimod.prod M N).X (Mon.prod B B').X (Bimod.prod M' N').X).hom ≫
        (Bimod.prod M N).X ◁ (Bimod.prod M' N').actLeft ≫
          Prod.mkHom (BimodCatB.π M M') (BimodCatB.π N N') :=
    Prod.ext (BimodCatB.condition M M') (BimodCatB.condition N N')
  have hσπ : Prod.mkHom (BimodCatB.splitting b hc M M') (BimodCatB.splitting b' hc' N N') ≫
        Prod.mkHom (BimodCatB.π M M') (BimodCatB.π N N') =
      𝟙 (Bimod.prod (M ⊗ M' : BimodCatB B) (N ⊗ N' : BimodCatB B')).X :=
    Prod.ext (BimodCatB.splitting_π b hc hd M M') (BimodCatB.splitting_π b' hc' hd' N N')
  have hcr : Prod.mkHom (BimodCatB.coactRight b M) (BimodCatB.coactRight b' N) ≫
      (Bimod.prod M N).actRight = 𝟙 (Bimod.prod M N).X :=
    Prod.ext (BimodCatB.coactRight_actRight b hd M) (BimodCatB.coactRight_actRight b' hd' N)
  have hπσ : Prod.mkHom (BimodCatB.π M M') (BimodCatB.π N N') ≫
        Prod.mkHom (BimodCatB.splitting b hc M M') (BimodCatB.splitting b' hc' N N') =
      Prod.mkHom (BimodCatB.coactRight b M) (BimodCatB.coactRight b' N) ▷ (Bimod.prod M' N').X ≫
        (α_ (Bimod.prod M N).X (Mon.prod B B').X (Bimod.prod M' N').X).hom ≫
          (Bimod.prod M N).X ◁ (Bimod.prod M' N').actLeft :=
    Prod.ext (BimodCatB.π_splitting b hc M M') (BimodCatB.π_splitting b' hc' N N')
  have hl : (Mon.prod B B').X ◁ Prod.mkHom (BimodCatB.π M M') (BimodCatB.π N N') ≫
        (Bimod.prod (M ⊗ M' : BimodCatB B) (N ⊗ N' : BimodCatB B')).actLeft =
      (α_ (Mon.prod B B').X (Bimod.prod M N).X (Bimod.prod M' N').X).inv ≫
        (Bimod.prod M N).actLeft ▷ (Bimod.prod M' N').X ≫
          Prod.mkHom (BimodCatB.π M M') (BimodCatB.π N N') :=
    Prod.ext (BimodCatB.whiskerLeft_π_actLeft M M') (BimodCatB.whiskerLeft_π_actLeft N N')
  have hr : Prod.mkHom (BimodCatB.π M M') (BimodCatB.π N N') ▷ (Mon.prod B B').X ≫
        (Bimod.prod (M ⊗ M' : BimodCatB B) (N ⊗ N' : BimodCatB B')).actRight =
      (α_ (Bimod.prod M N).X (Bimod.prod M' N').X (Mon.prod B B').X).hom ≫
        (Bimod.prod M N).X ◁ (Bimod.prod M' N').actRight ≫
          Prod.mkHom (BimodCatB.π M M') (BimodCatB.π N N') :=
    Prod.ext (BimodCatB.π_whiskerRight_actRight M M') (BimodCatB.π_whiskerRight_actRight N N')
  refine BimodCatB.nonempty_tensor_iso_of_split _ _ _
    (Functor.LaxMonoidal.μ T (Bimod.prod M N).X (Bimod.prod M' N').X ≫
      T.map (Prod.mkHom (BimodCatB.π M M') (BimodCatB.π N N')))
    (T.map (Prod.mkHom (BimodCatB.splitting b hc M M') (BimodCatB.splitting b' hc' N N')) ≫
      Functor.OplaxMonoidal.δ T (Bimod.prod M N).X (Bimod.prod M' N').X)
    (T.map (Prod.mkHom (BimodCatB.coactRight b M) (BimodCatB.coactRight b' N)) ≫
      Functor.OplaxMonoidal.δ T (Bimod.prod M N).X (Mon.prod B B').X) ?_ ?_ ?_ ?_ ?_ ?_
  · exact T.μ_map_coequalizes (Bimod.prod M N) (Bimod.prod M' N')
      (Bimod.prod (M ⊗ M' : BimodCatB B) (N ⊗ N' : BimodCatB B')) hcond
  · exact T.map_δ_μ_map (X := (Bimod.prod M N).X) (Y := (Bimod.prod M' N').X) hσπ
  · exact T.map_δ_μ_map (X := (Bimod.prod M N).X) (Y := (Mon.prod B B').X) hcr
  · exact T.μ_map_map_δ (Bimod.prod M N) (Bimod.prod M' N')
      (Bimod.prod (M ⊗ M' : BimodCatB B) (N ⊗ N' : BimodCatB B')) hπσ
  · exact T.μ_map_actLeft (Bimod.prod M N) (Bimod.prod M' N')
      (Bimod.prod (M ⊗ M' : BimodCatB B) (N ⊗ N' : BimodCatB B')) hl
  · exact T.μ_map_actRight (Bimod.prod M N) (Bimod.prod M' N')
      (Bimod.prod (M ⊗ M' : BimodCatB B) (N ⊗ N' : BimodCatB B')) hr

end TensorCat
