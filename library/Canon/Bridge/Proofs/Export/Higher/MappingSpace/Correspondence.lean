import Canon.AlgebraicTopology.SimplicialSet.Smooth
import Canon.Lemmas.SimplicialPresheaf.Cotensor

/-!
# Maps into the mapping space of diagrams of simplicial sets

For diagrams `X Y : J ⥤ SSet` a map `K ⟶ Map(X, Y)` is the same as a natural family of maps
`X j ⊗ K ⟶ Y j`, naturally in `K`, `X` and `Y`. In particular the `n`-simplices of the mapping
space are the natural transformations `X × Δ[n] ⟶ Y`.
-/

open CategoryTheory MonoidalCategory Limits Opposite Simplicial SimplicialPresheaf

noncomputable section

universe u

namespace Export.Higher.MapSpace

/-- Maps into an internal hom of simplicial sets are maps out of the product. -/
def homObjEquiv (A B K : SSet.{u}) : (K ⟶ A.functorHom B) ≃ (A ⊗ K ⟶ B) :=
  (Functor.functorHomEquiv A B K).trans (Functor.homObjEquiv A B K)

/-- Restriction along a map into the source of an internal hom. -/
theorem homObjEquiv_whiskerRight {A A' B K : SSet.{u}} (f : A ⟶ A') (m : K ⟶ A'.functorHom B) :
    homObjEquiv A B K (m ≫ eHomWhiskerRight SSet.{u} f B) = f ▷ K ≫ homObjEquiv A' B K m := by
  ext l ⟨a, k⟩
  rfl

/-- Composition with a map out of the target of an internal hom. -/
theorem homObjEquiv_whiskerLeft {A B B' K : SSet.{u}} (g : B ⟶ B') (m : K ⟶ A.functorHom B) :
    homObjEquiv A B' K (m ≫ eHomWhiskerLeft SSet.{u} A g) = homObjEquiv A B K m ≫ g := by
  ext l ⟨a, k⟩
  rfl

/-- Composition with a map into the source of a map into an internal hom. -/
theorem homObjEquiv_comp {A B K L : SSet.{u}} (i : K ⟶ L) (m : L ⟶ A.functorHom B) :
    homObjEquiv A B K (i ≫ m) = A ◁ i ≫ homObjEquiv A B L m := by
  ext l ⟨a, k⟩
  rfl

variable {J : Type u} [SmallCategory J] {X X' Y Y' : J ⥤ SSet.{u}} {K L : SSet.{u}}

/-- Maps into the mapping space of diagrams are natural families of maps `X j ⊗ K ⟶ Y j`. -/
def homEquiv : (K ⟶ mappingSpace X Y) ≃ (X ⋙ tensorRight K ⟶ Y) where
  toFun m :=
    { app := fun j ↦
        homObjEquiv _ _ K (m ≫ Enriched.FunctorCategory.enrichedHomπ SSet.{u} X Y j)
      naturality := fun i j g ↦ by
        change X.map g ▷ K ≫ _ = _
        rw [← homObjEquiv_whiskerRight, ← homObjEquiv_whiskerLeft, Category.assoc, Category.assoc,
          Enriched.FunctorCategory.enrichedHom_condition] }
  invFun φ := end_.lift (fun j ↦ (homObjEquiv _ _ K).symm (φ.app j)) fun i j g ↦ by
    apply (homObjEquiv (X.obj i) (Y.obj j) K).injective
    change homObjEquiv _ _ K (_ ≫ eHomWhiskerLeft SSet.{u} (X.obj i) (Y.map g)) =
      homObjEquiv _ _ K (_ ≫ eHomWhiskerRight SSet.{u} (X.map g) (Y.obj j))
    rw [homObjEquiv_whiskerLeft, homObjEquiv_whiskerRight]
    erw [(homObjEquiv _ _ K).apply_symm_apply, (homObjEquiv _ _ K).apply_symm_apply]
    exact (φ.naturality g).symm
  left_inv m := end_.hom_ext fun j ↦
    (end_.lift_π _ _ j).trans ((homObjEquiv _ _ K).symm_apply_apply _)
  right_inv φ := by
    ext j : 2
    exact (congrArg (homObjEquiv _ _ K) (end_.lift_π _ _ j)).trans
      ((homObjEquiv _ _ K).apply_symm_apply _)

/-- The correspondence is natural in the simplicial set. -/
theorem homEquiv_comp (i : K ⟶ L) (m : L ⟶ mappingSpace X Y) :
    homEquiv (i ≫ m) =
      Functor.whiskerLeft X ((tensoringRight SSet.{u}).map i) ≫ homEquiv m := by
  ext j : 2
  change homObjEquiv _ _ K ((i ≫ m) ≫ _) = X.obj j ◁ i ≫ homObjEquiv _ _ L _
  rw [Category.assoc, homObjEquiv_comp]

/-- Precomposition of mapping spaces is precomposition of natural families. -/
theorem homEquiv_precomp (f : X ⟶ X') (m : K ⟶ mappingSpace X' Y) :
    homEquiv (m ≫ mappingSpacePrecomp f Y) =
      Functor.whiskerRight f (tensorRight K) ≫ homEquiv m := by
  ext j : 2
  change homObjEquiv _ _ K ((m ≫ _) ≫ _) = f.app j ▷ K ≫ homObjEquiv _ _ K _
  rw [Category.assoc, SSet.MappingSpace.mappingSpacePrecomp_π, ← homObjEquiv_whiskerRight,
    Category.assoc]

/-- Composition with a map out of the target, on mapping spaces. -/
def postcomp (X : J ⥤ SSet.{u}) (g : Y ⟶ Y') : mappingSpace X Y ⟶ mappingSpace X Y' :=
  (ρ_ _).inv ≫ mappingSpace X Y ◁ Enriched.FunctorCategory.homEquiv SSet.{u} g ≫
    Enriched.FunctorCategory.enrichedComp SSet.{u} X Y Y'

/-- Composition with a map out of the target is computed at each object. -/
theorem postcomp_π (g : Y ⟶ Y') (j : J) :
    postcomp X g ≫ Enriched.FunctorCategory.enrichedHomπ SSet.{u} X Y' j =
      Enriched.FunctorCategory.enrichedHomπ SSet.{u} X Y j ≫
        eHomWhiskerLeft SSet.{u} (X.obj j) (g.app j) := by
  rw [postcomp, Category.assoc, Category.assoc]
  erw [Enriched.FunctorCategory.enrichedComp_π]
  erw [MonoidalCategory.whiskerLeft_comp_tensorHom_assoc]
  erw [Enriched.FunctorCategory.homEquiv_apply_π]
  erw [MonoidalCategory.tensorHom_def_assoc, rightUnitor_inv_naturality_assoc]
  rfl

/-- Postcomposition of mapping spaces is postcomposition of natural families. -/
theorem homEquiv_postcomp (g : Y ⟶ Y') (m : K ⟶ mappingSpace X Y) :
    homEquiv (m ≫ postcomp X g) = homEquiv m ≫ g := by
  ext j : 2
  change homObjEquiv _ _ K ((m ≫ _) ≫ _) = homObjEquiv _ _ K _ ≫ g.app j
  rw [Category.assoc, postcomp_π, ← homObjEquiv_whiskerLeft, Category.assoc]

/-- Composition with two maps is composition with their composite. -/
theorem postcomp_comp {Y'' : J ⥤ SSet.{u}} (g : Y ⟶ Y') (h : Y' ⟶ Y'') :
    postcomp X (g ≫ h) = postcomp X g ≫ postcomp X h :=
  homEquiv.injective (by
    rw [← Category.id_comp (postcomp X (g ≫ h)), ← Category.id_comp (postcomp X g ≫ postcomp X h),
      ← Category.assoc _ (postcomp X g), homEquiv_postcomp, homEquiv_postcomp, homEquiv_postcomp,
      Category.assoc])

/-- Composition with an identity. -/
theorem postcomp_id (X Y : J ⥤ SSet.{u}) : postcomp X (𝟙 Y) = 𝟙 (mappingSpace X Y) :=
  homEquiv.injective (by
    rw [← Category.id_comp (postcomp X (𝟙 Y)), homEquiv_postcomp, Category.comp_id])

end Export.Higher.MapSpace
