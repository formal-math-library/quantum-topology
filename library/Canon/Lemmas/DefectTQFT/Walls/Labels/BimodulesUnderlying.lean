/-
Bimodules between label algebras and their underlying bimodules over the pair.
-/
import Canon.Lemmas.DefectTQFT.Walls.Labels.Bimodules

/-!
# The bimodules between two labels, in both categories

* `DefectTQFT.Walls.underlyingIso`: a bimodule between label algebras comes from its underlying
  bimodule.
* `DefectTQFT.Walls.labelBimoduleFunctor`: bimodules over `(A, B)` between two labels as bimodules
  between their algebras in bimodules over the pair.
* `DefectTQFT.Walls.labelBimoduleFunctor_isEquivalence`: it is an equivalence of categories.
-/

universe v u

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory
open TensorCat (FrobeniusAlgebraOver)

namespace DefectTQFT.Walls

open BimodulesOverPair

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E] {A B : E}
  [IsIdempotentComplete E] [FrobeniusObj A] [FrobeniusObj B] [IsCommMonObj A]
  [IsCommMonObj B] (hA : Δ[A] ≫ μ[A] = 𝟙 A) (hB : Δ[B] ≫ μ[B] = 𝟙 B)
  [RightRigidCategory E] [PivotalCategoryB E] {F G : WallLabel A B}

variable {hA hB} in
/-- The object of a bimodule between label algebras, as a bimodule. -/
def carrier (N : Bimod (labelMon hA hB F) (labelMon hA hB G)) : Bimod (Mon.mk A) (Mon.mk B) :=
  N.X

variable {hA hB} in
/-- The left action, as a map of bimodules. -/
def carrierActLeft (N : Bimod (labelMon hA hB F) (labelMon hA hB G)) :
    tensor hA hB (labelBimod F.algebra) (carrier N) ⟶ carrier N :=
  N.actLeft

variable {hA hB} in
/-- The right action, as a map of bimodules. -/
def carrierActRight (N : Bimod (labelMon hA hB F) (labelMon hA hB G)) :
    tensor hA hB (carrier N) (labelBimod G.algebra) ⟶ carrier N :=
  N.actRight

variable {hA hB} in
/-- The left action on underlying objects. -/
noncomputable abbrev underlyingActLeft (N : Bimod (labelMon hA hB F) (labelMon hA hB G)) :
    F.algebra.obj ⊗ (carrier N).X ⟶ (carrier N).X :=
  proj hA hB (labelBimod F.algebra) (carrier N) ≫ (carrierActLeft N).hom

variable {hA hB} in
/-- The right action on underlying objects. -/
noncomputable abbrev underlyingActRight (N : Bimod (labelMon hA hB F) (labelMon hA hB G)) :
    (carrier N).X ⊗ G.algebra.obj ⟶ (carrier N).X :=
  proj hA hB (carrier N) (labelBimod G.algebra) ≫ (carrierActRight N).hom

variable {hA hB} (N : Bimod (labelMon hA hB F) (labelMon hA hB G))

/-- The unit of the first label acts as the identity on underlying objects. -/
theorem one_underlyingActLeft :
    η[F.algebra.obj] ▷ (carrier N).X ≫ underlyingActLeft N = (λ_ (carrier N).X).hom := by
  have h1 : (tensorMap hA hB (labelUnit F.algebra) (𝟙 (carrier N)) ≫ (carrierActLeft N)).hom =
      (leftUnitIso hA hB (carrier N)).hom.hom :=
    congrArg Bimod.Hom.hom N.one_actLeft
  have h2 := congrArg (fun f => pairUnitElement A B ▷ (carrier N).X ≫
      proj hA hB (pairUnit A B) (carrier N) ≫ f) h1
  simp only [Bimod.comp_hom', proj_leftUnitIso, proj_tensorMap_assoc, Bimod.id_hom',
    tensorHom_id] at h2
  rw [← comp_whiskerRight_assoc, pairUnitElement_labelUnit] at h2
  refine h2.trans ?_
  exact ((Iso.inv_comp_eq _).1 (pairUnitElement_pairUnitAct (carrier N))).trans
    (Category.comp_id _)

/-- The unit of the second label acts as the identity on underlying objects. -/
theorem one_underlyingActRight :
    (carrier N).X ◁ η[G.algebra.obj] ≫ underlyingActRight N = (ρ_ (carrier N).X).hom := by
  have h1 : (tensorMap hA hB (𝟙 (carrier N)) (labelUnit G.algebra) ≫ (carrierActRight N)).hom =
      (rightUnitIso hA hB (carrier N)).hom.hom :=
    congrArg Bimod.Hom.hom N.actRight_one
  have h2 := congrArg (fun f => (carrier N).X ◁ pairUnitElement A B ≫
      proj hA hB (carrier N) (pairUnit A B) ≫ f) h1
  simp only [Bimod.comp_hom', proj_rightUnitIso, proj_tensorMap_assoc, Bimod.id_hom',
    id_tensorHom] at h2
  rw [← whiskerLeft_comp_assoc, pairUnitElement_labelUnit] at h2
  refine h2.trans ?_
  exact ((Iso.inv_comp_eq _).1 (actPairUnit_pairUnitElement (carrier N))).trans
    (Category.comp_id _)

/-- The underlying left action commutes with the action of `A`. -/
theorem underlyingActLeft_actLeft :
    A ◁ underlyingActLeft N ≫ (carrier N).actLeft =
      pairLeftFst (labelBimod F.algebra) (carrier N) ≫ underlyingActLeft N := by
  have h : (tensor hA hB (labelBimod F.algebra) (carrier N)).actLeft ≫ (carrierActLeft N).hom =
      A ◁ (carrierActLeft N).hom ≫ (carrier N).actLeft := (carrierActLeft N).left_act_hom
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, ← h,
      reassoc_of% (proj_actLeft hA hB (labelBimod F.algebra) (carrier N))]

/-- The underlying left action commutes with the action of `B`. -/
theorem underlyingActLeft_actRight :
    underlyingActLeft N ▷ B ≫ (carrier N).actRight =
      pairRightFst (labelBimod F.algebra) (carrier N) ≫ underlyingActLeft N := by
  have h : (tensor hA hB (labelBimod F.algebra) (carrier N)).actRight ≫ (carrierActLeft N).hom =
      (carrierActLeft N).hom ▷ B ≫ (carrier N).actRight := (carrierActLeft N).right_act_hom
  rw [comp_whiskerRight, Category.assoc, ← h, reassoc_of% (proj_actRight hA hB
      (labelBimod F.algebra) (carrier N)),
    reassoc_of% (proj_balanced hA hB (labelBimod F.algebra) (carrier N)).2]

/-- The underlying right action commutes with the action of `A`. -/
theorem underlyingActRight_actLeft :
    A ◁ underlyingActRight N ≫ (carrier N).actLeft =
      pairLeftSnd (carrier N) (labelBimod G.algebra) ≫ underlyingActRight N := by
  have h : (tensor hA hB (carrier N) (labelBimod G.algebra)).actLeft ≫ (carrierActRight N).hom =
      A ◁ (carrierActRight N).hom ≫ (carrier N).actLeft := (carrierActRight N).left_act_hom
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, ← h,
      reassoc_of% (proj_actLeft hA hB (carrier N) (labelBimod G.algebra)),
    reassoc_of% (proj_balanced hA hB (carrier N) (labelBimod G.algebra)).1]

/-- The underlying right action commutes with the action of `B`. -/
theorem underlyingActRight_actRight :
    underlyingActRight N ▷ B ≫ (carrier N).actRight =
      pairRightSnd (carrier N) (labelBimod G.algebra) ≫ underlyingActRight N := by
  have h : (tensor hA hB (carrier N) (labelBimod G.algebra)).actRight ≫ (carrierActRight N).hom =
      (carrierActRight N).hom ▷ B ≫ (carrier N).actRight := (carrierActRight N).right_act_hom
  rw [comp_whiskerRight, Category.assoc, ← h, reassoc_of% (proj_actRight hA hB (carrier N)
      (labelBimod G.algebra))]

/-- The action of `A` is that of its image in the first label. -/
theorem leftElement_underlyingActLeft :
    leftElement F.algebra ▷ (carrier N).X ≫ underlyingActLeft N = (carrier N).actLeft := by
  have h := congrArg
    (fun f => (A ◁ ((λ_ (carrier N).X).inv ≫ η[F.algebra.obj] ▷ (carrier N).X)) ≫ f)
    (underlyingActLeft_actLeft N)
  rw [← whiskerLeft_comp_assoc, Category.assoc, one_underlyingActLeft, Iso.inv_hom_id,
    MonoidalCategory.whiskerLeft_id, Category.id_comp] at h
  rw [h]
  simp only [leftElement, pairLeftFst, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
    Category.assoc]
  monoidal

/-- The action of `A` is that of its image in the second label, after passing over. -/
theorem braiding_leftElement_underlyingActRight :
    (β_ A (carrier N).X).hom ≫ (carrier N).X ◁ leftElement G.algebra ≫ underlyingActRight N =
      (carrier N).actLeft := by
  have h := congrArg
    (fun f => (A ◁ ((ρ_ (carrier N).X).inv ≫ (carrier N).X ◁ η[G.algebra.obj])) ≫ f)
    (underlyingActRight_actLeft N)
  rw [← whiskerLeft_comp_assoc, Category.assoc, one_underlyingActRight, Iso.inv_hom_id,
    MonoidalCategory.whiskerLeft_id, Category.id_comp] at h
  rw [h]
  simp only [leftElement, pairLeftSnd, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    associator_naturality_right_assoc]
  monoidal

/-- The action of `B` is that of its image in the second label. -/
theorem rightElement_underlyingActRight :
    (carrier N).X ◁ rightElement G.algebra ≫ underlyingActRight N = (carrier N).actRight := by
  have h := congrArg
    (fun f => (((ρ_ (carrier N).X).inv ≫ (carrier N).X ◁ η[G.algebra.obj]) ▷ B) ≫ f)
    (underlyingActRight_actRight N)
  rw [← comp_whiskerRight_assoc, Category.assoc, one_underlyingActRight, Iso.inv_hom_id,
    id_whiskerRight, Category.id_comp] at h
  rw [h]
  simp only [rightElement, pairRightSnd, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
    Category.assoc]
  monoidal

/-- The action of `B` is that of its image in the first label, after passing under. -/
theorem braiding_rightElement_underlyingActLeft :
    (β_ (carrier N).X B).hom ≫ rightElement F.algebra ▷ (carrier N).X ≫ underlyingActLeft N =
      (carrier N).actRight := by
  have h := congrArg
    (fun f => (((λ_ (carrier N).X).inv ≫ η[F.algebra.obj] ▷ (carrier N).X) ▷ B) ≫ f)
    (underlyingActLeft_actRight N)
  rw [← comp_whiskerRight_assoc, Category.assoc, one_underlyingActLeft, Iso.inv_hom_id,
    id_whiskerRight, Category.id_comp] at h
  rw [h]
  simp only [rightElement, pairRightFst, comp_whiskerRight, Category.assoc]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left_assoc]
  monoidal

/-- A bimodule between label algebras, as a bimodule between the labels. -/
noncomputable def underlyingBimodule : Bimod F.mon G.mon where
  X := (carrier N).X
  actLeft := underlyingActLeft N
  actRight := underlyingActRight N
  one_actLeft := one_underlyingActLeft N
  left_assoc := by
    have h1 : (tensorMap hA hB (labelMul hA hB F.algebra) (𝟙 (carrier N)) ≫
        (carrierActLeft N)).hom =
        ((assocIso hA hB (labelBimod F.algebra) (labelBimod F.algebra) (carrier N)).hom ≫
          tensorMap hA hB (𝟙 (labelBimod F.algebra)) (carrierActLeft N) ≫ (carrierActLeft N)).hom :=
      congrArg Bimod.Hom.hom N.left_assoc
    have h2 := congrArg (fun f => proj hA hB (labelBimod F.algebra) (labelBimod F.algebra) ▷
        (carrier N).X ≫
      proj hA hB (tensor hA hB (labelBimod F.algebra) (labelBimod F.algebra)) (carrier N) ≫ f) h1
    rw [Bimod.comp_hom', Bimod.comp_hom', Bimod.comp_hom', proj_assocIso_assoc,
      proj_tensorMap_assoc, proj_tensorMap_assoc, Bimod.id_hom', Bimod.id_hom',
      tensorHom_id, id_tensorHom, ← comp_whiskerRight_assoc, proj_labelMul] at h2
    simpa only [underlyingActLeft, MonoidalCategory.whiskerLeft_comp, Category.assoc] using h2
  actRight_one := one_underlyingActRight N
  right_assoc := by
    have h1 : (tensorMap hA hB (𝟙 (carrier N)) (labelMul hA hB G.algebra) ≫
        (carrierActRight N)).hom =
        ((assocIso hA hB (carrier N) (labelBimod G.algebra) (labelBimod G.algebra)).inv ≫
          tensorMap hA hB (carrierActRight N) (𝟙 (labelBimod G.algebra)) ≫
              (carrierActRight N)).hom :=
      congrArg Bimod.Hom.hom N.right_assoc
    have h2 := congrArg (fun f => proj hA hB (carrier N) (labelBimod G.algebra) ▷
        (labelBimod G.algebra).X ≫
      proj hA hB (tensor hA hB (carrier N) (labelBimod G.algebra)) (labelBimod G.algebra) ≫
        (assocIso hA hB (carrier N) (labelBimod G.algebra) (labelBimod G.algebra)).hom.hom ≫ f) h1
    rw [← Bimod.comp_hom' _ (_ ≫ _ ≫ _), Iso.hom_inv_id_assoc, Bimod.comp_hom',
      Bimod.comp_hom', proj_assocIso_assoc,
      proj_tensorMap_assoc, proj_tensorMap_assoc, Bimod.id_hom', Bimod.id_hom',
      tensorHom_id, id_tensorHom, ← whiskerLeft_comp_assoc, proj_labelMul] at h2
    refine (Iso.eq_inv_comp _).2 ?_
    simpa only [underlyingActRight, comp_whiskerRight, Category.assoc] using h2
  middle_assoc := by
    have h1 : (tensorMap hA hB (carrierActLeft N) (𝟙 (labelBimod G.algebra)) ≫
        (carrierActRight N)).hom =
        ((assocIso hA hB (labelBimod F.algebra) (carrier N) (labelBimod G.algebra)).hom ≫
          tensorMap hA hB (𝟙 (labelBimod F.algebra)) (carrierActRight N) ≫
              (carrierActLeft N)).hom :=
      congrArg Bimod.Hom.hom N.middle_assoc
    have h2 := congrArg (fun f => proj hA hB (labelBimod F.algebra) (carrier N) ▷
        (labelBimod G.algebra).X ≫
      proj hA hB (tensor hA hB (labelBimod F.algebra) (carrier N)) (labelBimod G.algebra) ≫ f) h1
    rw [Bimod.comp_hom', Bimod.comp_hom', Bimod.comp_hom', proj_assocIso_assoc,
      proj_tensorMap_assoc, proj_tensorMap_assoc, Bimod.id_hom', Bimod.id_hom',
      tensorHom_id, id_tensorHom] at h2
    simpa only [underlyingActLeft, underlyingActRight, comp_whiskerRight,
      MonoidalCategory.whiskerLeft_comp, Category.assoc] using h2

/-- The underlying bimodule is a bimodule over `(A, B)`. -/
theorem isBimoduleOver_underlyingBimodule :
    WallLabel.isBimoduleOver F G (underlyingBimodule N) :=
  ⟨(leftElement_underlyingActLeft N).trans (braiding_leftElement_underlyingActRight N).symm,
    (rightElement_underlyingActRight N).trans (braiding_rightElement_underlyingActLeft N).symm⟩

/-- The underlying bimodule has the object of the bimodule, with its actions of `A` and `B`. -/
noncomputable def carrierIso : pairBimod (underlyingBimodule N) ≅ carrier N :=
  Bimod.isoOfIso (Iso.refl _)
    (by
      change (leftElement F.algebra ▷ (carrier N).X ≫ underlyingActLeft N) ≫ 𝟙 _ =
        A ◁ 𝟙 _ ≫ (carrier N).actLeft
      rw [leftElement_underlyingActLeft]; simp)
    (by
      change ((carrier N).X ◁ rightElement G.algebra ≫ underlyingActRight N) ≫ 𝟙 _ =
        𝟙 _ ▷ B ≫ (carrier N).actRight
      rw [rightElement_underlyingActRight]; simp)

/-- A bimodule between label algebras is that of its underlying bimodule. -/
noncomputable def underlyingIso :
    labelBimodule hA hB (underlyingBimodule N) (isBimoduleOver_underlyingBimodule N) ≅ N :=
  Bimod.isoOfIso (carrierIso N)
    (by
      apply Bimod.hom_ext
      refine (cancel_epi (proj hA hB (labelBimod F.algebra)
        (pairBimod (underlyingBimodule N)))).1 ?_
      change proj hA hB _ _ ≫
        (labelActLeft hA hB _ (isBimoduleOver_underlyingBimodule N)).hom ≫ 𝟙 _ =
        proj hA hB _ _ ≫ (tensorMap hA hB (𝟙 (labelBimod F.algebra)) (carrierIso N).hom).hom ≫
          (carrierActLeft N).hom
      rw [reassoc_of% proj_labelActLeft, proj_tensorMap_assoc, Bimod.id_hom', id_tensorHom]
      simp [underlyingBimodule, underlyingActLeft, carrierIso])
    (by
      apply Bimod.hom_ext
      refine (cancel_epi (proj hA hB (pairBimod (underlyingBimodule N))
        (labelBimod G.algebra))).1 ?_
      change proj hA hB _ _ ≫
        (labelActRight hA hB _ (isBimoduleOver_underlyingBimodule N)).hom ≫ 𝟙 _ =
        proj hA hB _ _ ≫ (tensorMap hA hB (carrierIso N).hom (𝟙 (labelBimod G.algebra))).hom ≫
          (carrierActRight N).hom
      rw [reassoc_of% proj_labelActRight, proj_tensorMap_assoc, Bimod.id_hom', tensorHom_id]
      simp [underlyingBimodule, underlyingActRight, carrierIso])

omit [IsIdempotentComplete E] [IsCommMonObj A] [IsCommMonObj B] in
/-- A morphism of bimodules between labels respects the actions of `A` and `B`. -/
theorem pairBimod_hom {P Q : Bimod F.mon G.mon} (f : P ⟶ Q) :
    (leftElement F.algebra ▷ P.X ≫ P.actLeft) ≫ f.hom =
        A ◁ f.hom ≫ leftElement F.algebra ▷ Q.X ≫ Q.actLeft ∧
      (P.X ◁ rightElement G.algebra ≫ P.actRight) ≫ f.hom =
        f.hom ▷ B ≫ Q.X ◁ rightElement G.algebra ≫ Q.actRight :=
  ⟨by rw [Category.assoc, whisker_exchange_assoc, ← f.left_act_hom],
    by rw [Category.assoc, ← whisker_exchange_assoc, ← f.right_act_hom]⟩

/-- A morphism of bimodules between labels as a morphism of `A`–`B`-bimodules. -/
def pairBimodMap {P Q : Bimod F.mon G.mon} (f : P ⟶ Q) : pairBimod P ⟶ pairBimod Q where
  hom := f.hom
  left_act_hom := (pairBimod_hom f).1
  right_act_hom := (pairBimod_hom f).2

variable (hA hB) in
/-- The bimodule between label algebras of a morphism of bimodules. -/
noncomputable def labelBimoduleMap {P Q : Bimod F.mon G.mon}
    (hP : WallLabel.isBimoduleOver F G P) (hQ : WallLabel.isBimoduleOver F G Q) (f : P ⟶ Q) :
    labelBimodule hA hB P hP ⟶ labelBimodule hA hB Q hQ where
  hom := pairBimodMap f
  left_act_hom := by
    apply Bimod.hom_ext
    refine (cancel_epi (proj hA hB (labelBimod F.algebra) (pairBimod P))).1 ?_
    change proj hA hB _ _ ≫ (labelActLeft hA hB P hP).hom ≫ f.hom =
      proj hA hB _ _ ≫ (tensorMap hA hB (𝟙 (labelBimod F.algebra)) (pairBimodMap f)).hom ≫
        (labelActLeft hA hB Q hQ).hom
    rw [reassoc_of% proj_labelActLeft, proj_tensorMap_assoc, proj_labelActLeft, Bimod.id_hom',
      id_tensorHom]
    exact f.left_act_hom
  right_act_hom := by
    apply Bimod.hom_ext
    refine (cancel_epi (proj hA hB (pairBimod P) (labelBimod G.algebra))).1 ?_
    change proj hA hB _ _ ≫ (labelActRight hA hB P hP).hom ≫ f.hom =
      proj hA hB _ _ ≫ (tensorMap hA hB (pairBimodMap f) (𝟙 (labelBimod G.algebra))).hom ≫
        (labelActRight hA hB Q hQ).hom
    rw [reassoc_of% proj_labelActRight, proj_tensorMap_assoc, proj_labelActRight, Bimod.id_hom',
      tensorHom_id]
    exact f.right_act_hom

variable (hA hB F G) in
/-- Bimodules over `(A, B)` between labels as bimodules between their algebras of bimodules over
the pair. -/
noncomputable def labelBimoduleFunctor :
    (WallLabel.isBimoduleOver F G).FullSubcategory ⥤
      Bimod (labelMon hA hB F) (labelMon hA hB G) where
  obj P := labelBimodule hA hB P.obj P.property
  map {P Q} f := labelBimoduleMap hA hB P.property Q.property f.hom

variable (hA hB F G) in
/-- Between two labels this is an equivalence of categories. -/
theorem labelBimoduleFunctor_isEquivalence : (labelBimoduleFunctor hA hB F G).IsEquivalence := by
  have : (labelBimoduleFunctor hA hB F G).Faithful :=
    ⟨fun h => ObjectProperty.hom_ext _ (Bimod.hom_ext _ _
      (congrArg (fun t => t.hom.hom) h))⟩
  have : (labelBimoduleFunctor hA hB F G).Full := ⟨fun {P Q} g =>
    let φ : pairBimod P.obj ⟶ pairBimod Q.obj := g.hom
    ⟨ObjectProperty.homMk
      { hom := φ.hom
        left_act_hom := by
          have h1 : ((labelActLeft hA hB P.obj P.property) ≫ φ).hom =
              (tensorMap hA hB (𝟙 (labelBimod F.algebra)) φ ≫
                labelActLeft hA hB Q.obj Q.property).hom :=
            congrArg Bimod.Hom.hom g.left_act_hom
          have h2 := congrArg (proj hA hB (labelBimod F.algebra) (pairBimod P.obj) ≫ ·) h1
          simp only [Bimod.comp_hom', proj_tensorMap_assoc, reassoc_of% proj_labelActLeft,
            proj_labelActLeft, Bimod.id_hom', id_tensorHom] at h2
          exact h2
        right_act_hom := by
          have h1 : ((labelActRight hA hB P.obj P.property) ≫ φ).hom =
              (tensorMap hA hB φ (𝟙 (labelBimod G.algebra)) ≫
                labelActRight hA hB Q.obj Q.property).hom :=
            congrArg Bimod.Hom.hom g.right_act_hom
          have h2 := congrArg (proj hA hB (pairBimod P.obj) (labelBimod G.algebra) ≫ ·) h1
          simp only [Bimod.comp_hom', proj_tensorMap_assoc, reassoc_of% proj_labelActRight,
            proj_labelActRight, Bimod.id_hom', tensorHom_id] at h2
          exact h2 },
      Bimod.hom_ext _ _ (Bimod.hom_ext _ _ rfl)⟩⟩
  have : (labelBimoduleFunctor hA hB F G).EssSurj := ⟨fun N =>
    ⟨⟨underlyingBimodule N, isBimoduleOver_underlyingBimodule N⟩,
      ⟨underlyingIso N⟩⟩⟩
  exact { }

end DefectTQFT.Walls
