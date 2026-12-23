/-
The category of objects identified by a monoidal functor.
-/
import Canon.Lemmas.CategoryTheory.MonoidalDual

/-!
# The category of objects identified by a monoidal functor

For a monoidal functor `F : C ⥤ D` the triples `(X, Y, e : F X ≅ Y)`, with the morphisms of their
first objects, form a monoidal category, braided and right rigid with `C` and `D`.  Both
projections carry products, the unit and the right duals to those of `C` and of `D` as
equalities of objects.

## Main definitions

* `DefectTQFT.IsoGraph F`: the category of the triples.
* `DefectTQFT.IsoGraph.fst`, `DefectTQFT.IsoGraph.snd`: the projections.
* `DefectTQFT.IsoGraph.of F X`: the triple `(X, F X, id)`.
* `DefectTQFT.IsoGraph.twist θ`: an automorphism of the identity of `C` on the triples.
-/

universe v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

noncomputable section

namespace DefectTQFT

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- An object of `C`, an object of `D` and an isomorphism from the image of the first to the
second. -/
structure IsoGraph (F : C ⥤ D) where
  /-- The object of the source. -/
  left : C
  /-- The object of the target. -/
  right : D
  /-- The identification. -/
  iso : F.obj left ≅ right

namespace IsoGraph

variable {F : C ⥤ D}

/-- The morphisms of triples are those of their first objects. -/
instance category : Category.{v₁} (IsoGraph F) where
  Hom X Y := X.left ⟶ Y.left
  id X := 𝟙 X.left
  comp f g := CategoryStruct.comp (obj := C) f g
  id_comp f := Category.id_comp (obj := C) f
  comp_id f := Category.comp_id (obj := C) f
  assoc f g h := Category.assoc (obj := C) f g h

variable (F) in
/-- The triple of an object, its image and the identity. -/
def of (X : C) : IsoGraph F :=
  ⟨X, F.obj X, Iso.refl _⟩

/-- The first projection. -/
@[simps]
def fst : IsoGraph F ⥤ C where
  obj X := X.left
  map f := f

/-- The second projection. -/
@[simps]
def snd : IsoGraph F ⥤ D where
  obj X := X.right
  map {X Y} f := X.iso.inv ≫ F.map f ≫ Y.iso.hom
  map_id X := by
    show X.iso.inv ≫ F.map (𝟙 X.left) ≫ X.iso.hom = 𝟙 X.right
    simp
  map_comp {X Y Z} f g := by
    show X.iso.inv ≫ F.map (CategoryStruct.comp (obj := C) f g) ≫ Z.iso.hom = _
    simp

/-- An isomorphism of first objects is one of triples. -/
@[simps]
def isoMk {X Y : IsoGraph F} (e : X.left ≅ Y.left) : X ≅ Y where
  hom := e.hom
  inv := e.inv
  hom_inv_id := e.hom_inv_id
  inv_hom_id := e.inv_hom_id

instance faithful_fst : (fst : IsoGraph F ⥤ C).Faithful where
  map_injective h := h

instance full_fst : (fst : IsoGraph F ⥤ C).Full where
  map_surjective f := ⟨f, rfl⟩

instance faithful_snd [F.Faithful] : (snd : IsoGraph F ⥤ D).Faithful where
  map_injective {X Y} f g h := F.map_injective
    ((cancel_mono Y.iso.hom).1 ((cancel_epi X.iso.inv).1 h))

instance full_snd [F.Full] : (snd : IsoGraph F ⥤ D).Full where
  map_surjective {X Y} g := by
    let g' : X.right ⟶ Y.right := g
    refine ⟨F.preimage (X.iso.hom ≫ g' ≫ Y.iso.inv), ?_⟩
    show X.iso.inv ≫ F.map (F.preimage (X.iso.hom ≫ g' ≫ Y.iso.inv)) ≫ Y.iso.hom = g'
    simp

/-- Every object of the target is a second object. -/
theorem surjective_snd [F.EssSurj] : Function.Surjective (snd : IsoGraph F ⥤ D).obj :=
  fun Y => ⟨⟨F.objPreimage Y, Y, F.objObjPreimageIso Y⟩, rfl⟩

/-- An automorphism of the identity of `C` on the triples. -/
def twist (θ : 𝟭 C ≅ 𝟭 C) : 𝟭 (IsoGraph F) ≅ 𝟭 (IsoGraph F) :=
  NatIso.ofComponents (fun X => isoMk (θ.app X.left)) fun f => θ.hom.naturality f

/-- The second projection of the twist is a twist that `F` intertwines with `θ`. -/
theorem snd_map_twist {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D}
    (h : ∀ X : C, F.map (θ.hom.app X) = θ'.hom.app (F.obj X)) (X : IsoGraph F) :
    snd.map ((twist θ).hom.app X) = θ'.hom.app X.right := by
  show X.iso.inv ≫ F.map (θ.hom.app X.left) ≫ X.iso.hom = _
  rw [h]
  have e := θ'.hom.naturality X.iso.hom
  simp only [Functor.id_map] at e
  rw [← e, Iso.inv_hom_id_assoc]

section Monoidal

variable [MonoidalCategory C] [MonoidalCategory D] [F.Monoidal]

/-- Products, the unit and the structure morphisms are taken in both places. -/
instance monoidalCategoryStruct : MonoidalCategoryStruct (IsoGraph F) where
  tensorObj X Y := ⟨X.left ⊗ Y.left, X.right ⊗ Y.right,
    (Functor.Monoidal.μIso F X.left Y.left).symm ≪≫ (X.iso ⊗ᵢ Y.iso)⟩
  tensorUnit := ⟨𝟙_ C, 𝟙_ D, (Functor.Monoidal.εIso F).symm⟩
  tensorHom f g := MonoidalCategoryStruct.tensorHom (C := C) f g
  whiskerLeft X _ _ f := MonoidalCategoryStruct.whiskerLeft (C := C) X.left f
  whiskerRight f Y := MonoidalCategoryStruct.whiskerRight (C := C) f Y.left
  associator X Y Z := isoMk (α_ X.left Y.left Z.left)
  leftUnitor X := isoMk (λ_ X.left)
  rightUnitor X := isoMk (ρ_ X.left)

/-- The laws are those of `C`. -/
instance monoidalCategory : MonoidalCategory (IsoGraph F) where
  tensorHom_def f g := MonoidalCategory.tensorHom_def (C := C) f g
  id_tensorHom_id X Y := MonoidalCategory.id_tensorHom_id (C := C) X.left Y.left
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ :=
    MonoidalCategory.tensorHom_comp_tensorHom (C := C) f₁ f₂ g₁ g₂
  whiskerLeft_id X Y := MonoidalCategory.whiskerLeft_id (C := C) X.left Y.left
  id_whiskerRight X Y := MonoidalCategory.id_whiskerRight (C := C) X.left Y.left
  associator_naturality f₁ f₂ f₃ := MonoidalCategory.associator_naturality (C := C) f₁ f₂ f₃
  leftUnitor_naturality f := MonoidalCategory.leftUnitor_naturality (C := C) f
  rightUnitor_naturality f := MonoidalCategory.rightUnitor_naturality (C := C) f
  pentagon W X Y Z := MonoidalCategory.pentagon (C := C) W.left X.left Y.left Z.left
  triangle X Y := MonoidalCategory.triangle (C := C) X.left Y.left

/-- The first projection is monoidal, with identities as structure morphisms. -/
def fstCoreMonoidal : (fst : IsoGraph F ⥤ C).CoreMonoidal where
  εIso := Iso.refl (𝟙_ C)
  μIso X Y := Iso.refl (X.left ⊗ Y.left)
  μIso_hom_natural_left {X Y} f Z := by
    show fst.map f ▷ Z.left ≫ 𝟙 (Y.left ⊗ Z.left) =
      𝟙 (X.left ⊗ Z.left) ≫ fst.map f ▷ Z.left
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  μIso_hom_natural_right {X Y} Z f := by
    show Z.left ◁ fst.map f ≫ 𝟙 (Z.left ⊗ Y.left) =
      𝟙 (Z.left ⊗ X.left) ≫ Z.left ◁ fst.map f
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  associativity X Y Z := by
    show 𝟙 (X.left ⊗ Y.left) ▷ Z.left ≫ 𝟙 ((X.left ⊗ Y.left) ⊗ Z.left) ≫
        (α_ X.left Y.left Z.left).hom =
      (α_ X.left Y.left Z.left).hom ≫ X.left ◁ 𝟙 (Y.left ⊗ Z.left) ≫
        𝟙 (X.left ⊗ Y.left ⊗ Z.left)
    simp
  left_unitality X := by
    show (λ_ X.left).hom = 𝟙 (𝟙_ C) ▷ X.left ≫ 𝟙 (𝟙_ C ⊗ X.left) ≫ (λ_ X.left).hom
    simp
  right_unitality X := by
    show (ρ_ X.left).hom = X.left ◁ 𝟙 (𝟙_ C) ≫ 𝟙 (X.left ⊗ 𝟙_ C) ≫ (ρ_ X.left).hom
    simp

instance monoidal_fst : (fst : IsoGraph F ⥤ C).Monoidal :=
  fstCoreMonoidal.toMonoidal

/-- The second projection carries products of morphisms to products. -/
theorem snd_map_tensorHom {X X' Y Y' : IsoGraph F} (f : X ⟶ X') (g : Y ⟶ Y') :
    snd.map (f ⊗ₘ g) = snd.map f ⊗ₘ snd.map g := by
  show (
    ((X.iso.inv ⊗ₘ Y.iso.inv) ≫ μ F X.left Y.left) ≫
      F.map (MonoidalCategoryStruct.tensorHom (C := C) f g) ≫
        δ F X'.left Y'.left ≫ (X'.iso.hom ⊗ₘ Y'.iso.hom)) = _
  simp only [Category.assoc, ← Functor.LaxMonoidal.μ_natural_assoc, Functor.Monoidal.μ_δ_assoc,
    MonoidalCategory.tensorHom_comp_tensorHom]
  rfl

/-- The second projection carries associators to associators. -/
theorem snd_map_associator (X Y Z : IsoGraph F) :
    snd.map (α_ X Y Z).hom = (α_ X.right Y.right Z.right).hom := by
  show ((((X.iso.inv ⊗ₘ Y.iso.inv) ≫ μ F X.left Y.left) ⊗ₘ Z.iso.inv) ≫
      μ F (X.left ⊗ Y.left) Z.left) ≫ F.map (α_ X.left Y.left Z.left).hom ≫
      δ F X.left (Y.left ⊗ Z.left) ≫ (X.iso.hom ⊗ₘ (δ F Y.left Z.left ≫
        (Y.iso.hom ⊗ₘ Z.iso.hom))) = _
  rw [Functor.Monoidal.map_associator]
  simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc, ← MonoidalCategory.tensorHom_id,
    ← MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom_assoc,
    Category.comp_id, Category.id_comp, Functor.Monoidal.μ_δ,
    MonoidalCategory.associator_naturality_assoc, MonoidalCategory.tensorHom_comp_tensorHom,
    Iso.inv_hom_id, MonoidalCategory.id_tensorHom_id]

/-- The second projection carries left unitors to left unitors. -/
theorem snd_map_leftUnitor (X : IsoGraph F) : snd.map (λ_ X).hom = (λ_ X.right).hom := by
  show ((ε F ⊗ₘ X.iso.inv) ≫ μ F (𝟙_ C) X.left) ≫ F.map (λ_ X.left).hom ≫ X.iso.hom = _
  rw [Functor.Monoidal.map_leftUnitor]
  simp [MonoidalCategory.tensorHom_def']

/-- The second projection carries right unitors to right unitors. -/
theorem snd_map_rightUnitor (X : IsoGraph F) : snd.map (ρ_ X).hom = (ρ_ X.right).hom := by
  show ((X.iso.inv ⊗ₘ ε F) ≫ μ F X.left (𝟙_ C)) ≫ F.map (ρ_ X.left).hom ≫ X.iso.hom = _
  rw [Functor.Monoidal.map_rightUnitor]
  simp [MonoidalCategory.tensorHom_def]

/-- The second projection is monoidal, with identities as structure morphisms. -/
def sndCoreMonoidal : (snd : IsoGraph F ⥤ D).CoreMonoidal where
  εIso := Iso.refl (𝟙_ D)
  μIso X Y := Iso.refl (X.right ⊗ Y.right)
  μIso_hom_natural_left {X Y} f Z := by
    show snd.map f ▷ Z.right ≫ 𝟙 (Y.right ⊗ Z.right) =
      𝟙 (X.right ⊗ Z.right) ≫ snd.map (f ▷ Z)
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    rw [← MonoidalCategory.tensorHom_id f, snd_map_tensorHom, snd.map_id]
    exact (MonoidalCategory.tensorHom_id _ _).symm
  μIso_hom_natural_right {X Y} Z f := by
    show Z.right ◁ snd.map f ≫ 𝟙 (Z.right ⊗ Y.right) =
      𝟙 (Z.right ⊗ X.right) ≫ snd.map (Z ◁ f)
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    rw [← MonoidalCategory.id_tensorHom Z f, snd_map_tensorHom, snd.map_id]
    exact (MonoidalCategory.id_tensorHom _ _).symm
  associativity X Y Z := by
    show 𝟙 (X.right ⊗ Y.right) ▷ Z.right ≫ 𝟙 ((X.right ⊗ Y.right) ⊗ Z.right) ≫
        snd.map (α_ X Y Z).hom =
      (α_ X.right Y.right Z.right).hom ≫ X.right ◁ 𝟙 (Y.right ⊗ Z.right) ≫
        𝟙 (X.right ⊗ Y.right ⊗ Z.right)
    rw [snd_map_associator, id_whiskerRight, MonoidalCategory.whiskerLeft_id]
    exact (Category.id_comp _).trans ((Category.id_comp _).trans
      ((congrArg _ (Category.id_comp _)).trans (Category.comp_id _)).symm)
  left_unitality X := by
    show (λ_ X.right).hom = 𝟙 (𝟙_ D) ▷ X.right ≫ 𝟙 (𝟙_ D ⊗ X.right) ≫ snd.map (λ_ X).hom
    rw [snd_map_leftUnitor, id_whiskerRight]
    exact ((Category.id_comp _).trans (Category.id_comp _)).symm
  right_unitality X := by
    show (ρ_ X.right).hom = X.right ◁ 𝟙 (𝟙_ D) ≫ 𝟙 (X.right ⊗ 𝟙_ D) ≫ snd.map (ρ_ X).hom
    rw [snd_map_rightUnitor, MonoidalCategory.whiskerLeft_id]
    exact ((Category.id_comp _).trans (Category.id_comp _)).symm

instance monoidal_snd : (snd : IsoGraph F ⥤ D).Monoidal :=
  sndCoreMonoidal.toMonoidal

section Rigid

variable [RightRigidCategory C] [RightRigidCategory D]

/-- The dual of `X` in `C` and the dual of its partner are identified. -/
def dualIso (X : IsoGraph F) : F.obj (X.leftᘁ) ≅ X.rightᘁ :=
  rightDualIso
    (@exactPairingCongrLeft D _ _ X.right (F.obj X.left) (F.obj (X.leftᘁ))
      (Functor.Monoidal.mapExactPairing F X.left X.leftᘁ) X.iso.symm)
    (inferInstance : ExactPairing X.right X.rightᘁ)

/-- The triples of the duals. -/
def dual (X : IsoGraph F) : IsoGraph F :=
  ⟨X.leftᘁ, X.rightᘁ, dualIso X⟩

/-- Duals are taken in both places. -/
instance exactPairing (X : IsoGraph F) : ExactPairing X (dual X) where
  coevaluation' := η_ X.left X.leftᘁ
  evaluation' := ε_ X.left X.leftᘁ
  coevaluation_evaluation' := ExactPairing.coevaluation_evaluation X.left X.leftᘁ
  evaluation_coevaluation' := ExactPairing.evaluation_coevaluation X.left X.leftᘁ

instance rightRigidCategory : RightRigidCategory (IsoGraph F) where
  rightDual X := ⟨dual X⟩

/-- The identification of the duals respects the coevaluations. -/
theorem coevaluation_dualIso (X : IsoGraph F) :
    (ε F ≫ F.map (η_ X.left X.leftᘁ) ≫ δ F X.left X.leftᘁ) ≫
      (X.iso.hom ⊗ₘ (dualIso X).hom) = η_ X.right X.rightᘁ := by
  let p := @exactPairingCongrLeft D _ _ X.right (F.obj X.left) (F.obj (X.leftᘁ))
    (Functor.Monoidal.mapExactPairing F X.left X.leftᘁ) X.iso.symm
  have h := @coevaluation_comp_rightAdjointMate D _ _ X.right X.right
    ⟨X.rightᘁ⟩ (@HasRightDual.mk D _ _ X.right (F.obj (X.leftᘁ)) p) (𝟙 X.right)
  rw [MonoidalCategory.tensorHom_def, ← Category.assoc]
  refine h.trans ?_
  rw [id_whiskerRight]
  exact Category.comp_id _

/-- The identification of the duals respects the evaluations. -/
theorem evaluation_dualIso (X : IsoGraph F) :
    ((dualIso X).hom ⊗ₘ X.iso.hom) ≫ ε_ X.right X.rightᘁ =
      μ F X.leftᘁ X.left ≫ F.map (ε_ X.left X.leftᘁ) ≫ CategoryTheory.Functor.OplaxMonoidal.η F := by
  let p := @exactPairingCongrLeft D _ _ X.right (F.obj X.left) (F.obj (X.leftᘁ))
    (Functor.Monoidal.mapExactPairing F X.left X.leftᘁ) X.iso.symm
  have h := @rightAdjointMate_comp_evaluation D _ _ X.right X.right
    ⟨X.rightᘁ⟩ (@HasRightDual.mk D _ _ X.right (F.obj (X.leftᘁ)) p) (𝟙 X.right)
  rw [MonoidalCategory.tensorHom_def', Category.assoc]
  refine (congrArg (fun g => F.obj (X.leftᘁ) ◁ X.iso.hom ≫ g) h).trans ?_
  rw [MonoidalCategory.whiskerLeft_id, Category.id_comp]
  exact whiskerLeft_hom_inv_assoc _ _ _

/-- The second projection carries coevaluations to coevaluations. -/
theorem snd_map_coevaluation (X : IsoGraph F) :
    snd.map (η_ X Xᘁ) = η_ X.right X.rightᘁ := by
  refine Eq.trans ?_ (coevaluation_dualIso X)
  simp only [Category.assoc]
  rfl

/-- The second projection carries evaluations to evaluations. -/
theorem snd_map_evaluation (X : IsoGraph F) :
    snd.map (ε_ X Xᘁ) = ε_ X.right X.rightᘁ := by
  have h := evaluation_dualIso X
  show (((dualIso X).inv ⊗ₘ X.iso.inv) ≫ μ F X.leftᘁ X.left) ≫
    F.map (ε_ X.left X.leftᘁ) ≫ CategoryTheory.Functor.OplaxMonoidal.η F = _
  rw [Category.assoc, ← h, ← Category.assoc]
  simp

end Rigid

end Monoidal

section Braided

variable [MonoidalCategory C] [MonoidalCategory D] [BraidedCategory C] [BraidedCategory D] [F.Braided]

/-- The braidings are taken in both places. -/
instance braidedCategory : BraidedCategory (IsoGraph F) where
  braiding X Y := isoMk (β_ X.left Y.left)
  braiding_naturality_right X _ _ f :=
    BraidedCategory.braiding_naturality_right (C := C) X.left f
  braiding_naturality_left f Z := BraidedCategory.braiding_naturality_left (C := C) f Z.left
  hexagon_forward X Y Z := BraidedCategory.hexagon_forward (C := C) X.left Y.left Z.left
  hexagon_reverse X Y Z := BraidedCategory.hexagon_reverse (C := C) X.left Y.left Z.left

instance braided_fst : (fst : IsoGraph F ⥤ C).Braided where
  braided X Y := by
    show 𝟙 (X.left ⊗ Y.left) ≫ (β_ X.left Y.left).hom =
      (β_ X.left Y.left).hom ≫ 𝟙 (Y.left ⊗ X.left)
    simp

/-- The second projection carries braidings to braidings. -/
theorem snd_map_braiding (X Y : IsoGraph F) : snd.map (β_ X Y).hom = (β_ X.right Y.right).hom := by
  show ((X.iso.inv ⊗ₘ Y.iso.inv) ≫ μ F X.left Y.left) ≫ F.map (β_ X.left Y.left).hom ≫
    δ F Y.left X.left ≫ (Y.iso.hom ⊗ₘ X.iso.hom) = _
  rw [Functor.map_braiding]
  simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc, ← BraidedCategory.braiding_naturality,
    MonoidalCategory.tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id]
  simp

instance braided_snd : (snd : IsoGraph F ⥤ D).Braided where
  braided X Y := by
    show 𝟙 (X.right ⊗ Y.right) ≫ snd.map (β_ X Y).hom =
      (β_ X.right Y.right).hom ≫ 𝟙 (Y.right ⊗ X.right)
    rw [snd_map_braiding]
    exact (Category.id_comp _).trans (Category.comp_id _).symm

end Braided

end IsoGraph

end DefectTQFT

end
