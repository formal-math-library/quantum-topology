/-
The orbifold theory of a consistent system of state sums.
-/
import Canon.DefectTQFT.Orbifold.ReshetikhinTuraev

/-!
# The orbifold theory of a consistent system of state sums

A state sum gives a linear map to every extended bordism with triangulated ends.  When this map
does not depend on the triangulation and its foam inside the bordism, absorbs the maps of cylinders
and respects disjoint unions and the empty surface, the images of the cylinder maps form an
orbifold of the Reshetikhin–Turaev theory.

## Main definitions

* `FieldTheoryResults.Orbifold.IsFoamSum`: consistent values of the state sum.
* `FieldTheoryResults.Orbifold.IsFoamSum.theory`: the orbifold theory on the images of the cylinders.

## Main results

* `FieldTheoryResults.Orbifold.IsFoamSum.existsUnique_lift`: its spaces are limits.
* `FieldTheoryResults.Orbifold.IsFoamSum.finite_obj`: its spaces are finite-dimensional.
-/

open scoped Manifold
open BordismB CategoryTheory MonoidalCategory DGGPR DefectTQFT

noncomputable section

universe v u

namespace FieldTheoryResults.Orbifold

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C} {r : k}
  (D : SpecialOrbifoldDatum k θ) (Z : RTTheory k θ r)

/-- A value for every extended bordism and every pair of ordered triangulations of its ends. -/
abbrev StateValues :=
  ∀ {S S' : ExtendedSurface}, ExtendedBordismB S S' →
    ∀ (τ : OrderedTriangulation S.surface) (τ' : OrderedTriangulation S'.surface),
      Z.obj (D.dualSurface S τ) ⟶ Z.obj (D.dualSurface S' τ')

/-- The cylinder of weight `0` over an extended surface. -/
abbrev trivialCylinder (S : ExtendedSurface) : ExtendedBordismB S S :=
  ⟨BordismB.cylinder S.surface, 0⟩

variable {D} in
/-- An extended bordism with a graph between the dual surfaces of its ends, as a decorated cobordism
of the same weight. -/
abbrev graphCobordism {S S' : ExtendedSurface} {τ : OrderedTriangulation S.surface}
    {τ' : OrderedTriangulation S'.surface} (W : ExtendedBordismB S S')
    (G : CobordismGraph (S := D.dualSurface S τ) (S' := D.dualSurface S' τ') W.toBordismB) :
    DecoratedCobordism (D.dualSurface S τ) (D.dualSurface S' τ') :=
  ⟨W.toBordismB, G, W.weight⟩

/-- The values `V` are those of a consistent state sum: triangulations and ribbonisations of their
dual foams exist, all of them compute `V`, and the values absorb cylinders on both sides and respect
disjoint unions and the empty surface. -/
structure IsFoamSum (V : StateValues D Z) : Prop where
  /-- Every surface has a triangulation. -/
  exists_triangulation : ∀ S : ExtendedSurface, Nonempty (OrderedTriangulation S.surface)
  /-- Every bordism has a triangulation, extending those of its ends, with a ribbonisation of its
  dual foam. -/
  exists_foam : ∀ {S S' : ExtendedSurface} (W : BordismB S.surface S'.surface)
    (τ : OrderedTriangulation S.surface) (τ' : OrderedTriangulation S'.surface),
    ∃ (t : BordismTriangulation W τ τ')
      (G : CobordismGraph (S := D.dualSurface S τ) (S' := D.dualSurface S' τ') W),
      D.IsRibbonisation t (fun _ => ⟨D.T, D.bimodule⟩) (D.discLabel t) (D.pointLabel t) G
  /-- Every such ribbonisation computes the value. -/
  map_foam : ∀ {S S' : ExtendedSurface} (W : ExtendedBordismB S S')
    (τ : OrderedTriangulation S.surface) (τ' : OrderedTriangulation S'.surface)
    (t : BordismTriangulation W.toBordismB τ τ')
    (G : CobordismGraph (S := D.dualSurface S τ) (S' := D.dualSurface S' τ') W.toBordismB),
    D.IsRibbonisation t (fun _ => ⟨D.T, D.bimodule⟩) (D.discLabel t) (D.pointLabel t) G →
      D.volumeFactor t • Z.map (graphCobordism W G) = V W τ τ'
  /-- A cylinder before a bordism changes only the incoming triangulation. -/
  cylinder_comp : ∀ {S S' : ExtendedSurface} (W : ExtendedBordismB S S')
    (τ σ : OrderedTriangulation S.surface) (τ' : OrderedTriangulation S'.surface),
    V (trivialCylinder S) τ σ ≫ V W σ τ' = V W τ τ'
  /-- A cylinder after a bordism changes only the outgoing triangulation. -/
  comp_cylinder : ∀ {S S' : ExtendedSurface} (W : ExtendedBordismB S S')
    (τ : OrderedTriangulation S.surface) (σ τ' : OrderedTriangulation S'.surface),
    V W τ σ ≫ V (trivialCylinder S') σ τ' = V W τ τ'
  /-- Two triangulations have a union, whose dual surface is the union of theirs. -/
  exists_sum : ∀ (S S' : ExtendedSurface) (τ : OrderedTriangulation S.surface)
    (τ' : OrderedTriangulation S'.surface),
    ∃ τ'' : OrderedTriangulation (S.sum S').surface,
      (∃ a b, OrderedTriangulation.IsSum (X := S.surface) (Y := S'.surface) τ'' τ τ' a b) ∧
        (D.dualSurface S τ).sum (D.dualSurface S' τ') = D.dualSurface (S.sum S') τ''
  /-- Cylinders of unions are the products of the cylinders. -/
  cylinder_sum : ∀ {S S' : ExtendedSurface} (τ σ : OrderedTriangulation S.surface)
    (τ' σ' : OrderedTriangulation S'.surface) (τ'' σ'' : OrderedTriangulation (S.sum S').surface),
    (∃ a b, OrderedTriangulation.IsSum (X := S.surface) (Y := S'.surface) τ'' τ τ' a b) →
    (∃ a b, OrderedTriangulation.IsSum (X := S.surface) (Y := S'.surface) σ'' σ σ' a b) →
    ∀ (h : (D.dualSurface S τ).sum (D.dualSurface S' τ') = D.dualSurface (S.sum S') τ'')
      (h' : (D.dualSurface S σ).sum (D.dualSurface S' σ') = D.dualSurface (S.sum S') σ''),
      (V (trivialCylinder S) τ σ ⊗ₘ V (trivialCylinder S') τ' σ') ≫ (Z.μ _ _).hom ≫
          eqToHom (congrArg Z.obj h') =
        (Z.μ _ _).hom ≫ eqToHom (congrArg Z.obj h) ≫ V (trivialCylinder (S.sum S')) τ'' σ''
  /-- The dual surface of the empty surface is empty. -/
  dualSurface_empty : ∀ τ : OrderedTriangulation ExtendedSurface.empty.surface,
    DecoratedSurface.empty = D.dualSurface ExtendedSurface.empty τ
  /-- Cylinders of the empty surface are identities. -/
  cylinder_empty : ∀ (τ σ : OrderedTriangulation ExtendedSurface.empty.surface)
    (h : DecoratedSurface.empty = D.dualSurface ExtendedSurface.empty τ)
    (h' : DecoratedSurface.empty = D.dualSurface ExtendedSurface.empty σ),
    eqToHom (congrArg Z.obj h) ≫ V (trivialCylinder ExtendedSurface.empty) τ σ =
      eqToHom (congrArg Z.obj h')

namespace IsFoamSum

variable {D Z} {V : StateValues D Z} (hV : IsFoamSum D Z V)

/-- A chosen triangulation of a surface. -/
def base (S : ExtendedSurface) : OrderedTriangulation S.surface :=
  (hV.exists_triangulation S).some

/-- The space of a surface: the image of the cylinder of the chosen triangulation. -/
def imageSpace (S : ExtendedSurface) : ModuleCat.{v} k :=
  ModuleCat.of k (LinearMap.range (V (trivialCylinder S) (hV.base S) (hV.base S)).hom)

/-- The image inside the space of the chosen dual surface. -/
def baseIncl (S : ExtendedSurface) : hV.imageSpace S ⟶ Z.obj (D.dualSurface S (hV.base S)) :=
  ModuleCat.ofHom (LinearMap.range (V (trivialCylinder S) (hV.base S) (hV.base S)).hom).subtype

/-- The projection onto the image. -/
def baseProj (S : ExtendedSurface) : Z.obj (D.dualSurface S (hV.base S)) ⟶ hV.imageSpace S :=
  ModuleCat.ofHom (V (trivialCylinder S) (hV.base S) (hV.base S)).hom.rangeRestrict

/-- The projection followed by the inclusion is the cylinder. -/
@[reassoc]
theorem baseProj_baseIncl (S : ExtendedSurface) :
    hV.baseProj S ≫ hV.baseIncl S = V (trivialCylinder S) (hV.base S) (hV.base S) := by
  ext x
  rfl

/-- The cylinder fixes the image. -/
@[reassoc]
theorem baseIncl_cylinder (S : ExtendedSurface) :
    hV.baseIncl S ≫ V (trivialCylinder S) (hV.base S) (hV.base S) = hV.baseIncl S := by
  ext ⟨x, y, rfl⟩
  exact congrArg (fun f => (ModuleCat.Hom.hom f) y)
    (hV.cylinder_comp (trivialCylinder S) (hV.base S) (hV.base S) (hV.base S))

/-- The image is a retract of the space of the chosen dual surface. -/
@[reassoc]
theorem baseIncl_baseProj (S : ExtendedSurface) :
    hV.baseIncl S ≫ hV.baseProj S = 𝟙 (hV.imageSpace S) := by
  ext x
  exact Subtype.ext (congrArg (fun f => (ModuleCat.Hom.hom f) x) (hV.baseIncl_cylinder S))

/-- The inclusion of the space of a surface into that of any dual surface. -/
def triangulationIncl (S : ExtendedSurface) (τ : OrderedTriangulation S.surface) :
    hV.imageSpace S ⟶ Z.obj (D.dualSurface S τ) :=
  hV.baseIncl S ≫ V (trivialCylinder S) (hV.base S) τ

/-- The projection from the space of any dual surface. -/
def triangulationProj (S : ExtendedSurface) (τ : OrderedTriangulation S.surface) :
    Z.obj (D.dualSurface S τ) ⟶ hV.imageSpace S :=
  V (trivialCylinder S) τ (hV.base S) ≫ hV.baseProj S

/-- The space of a surface is a retract of the space of every dual surface. -/
@[reassoc]
theorem triangulationIncl_proj (S : ExtendedSurface) (τ : OrderedTriangulation S.surface) :
    hV.triangulationIncl S τ ≫ hV.triangulationProj S τ = 𝟙 (hV.imageSpace S) := by
  rw [triangulationIncl, triangulationProj, Category.assoc,
    ← Category.assoc (V (trivialCylinder S) (hV.base S) τ), hV.cylinder_comp,
    hV.baseIncl_cylinder_assoc, hV.baseIncl_baseProj]

/-- The retraction splits the cylinder of every triangulation. -/
@[reassoc]
theorem triangulationProj_incl (S : ExtendedSurface) (τ : OrderedTriangulation S.surface) :
    hV.triangulationProj S τ ≫ hV.triangulationIncl S τ = V (trivialCylinder S) τ τ := by
  rw [triangulationIncl, triangulationProj, Category.assoc, hV.baseProj_baseIncl_assoc,
    hV.cylinder_comp, hV.cylinder_comp]

/-- The inclusions commute with the values of cylinders. -/
@[reassoc]
theorem triangulationIncl_cylinder (S : ExtendedSurface) (τ σ : OrderedTriangulation S.surface) :
    hV.triangulationIncl S τ ≫ V (trivialCylinder S) τ σ = hV.triangulationIncl S σ := by
  rw [triangulationIncl, triangulationIncl, Category.assoc, hV.cylinder_comp]

/-- The inclusion is injective. -/
theorem injective_triangulationIncl (S : ExtendedSurface)
    (τ : OrderedTriangulation S.surface) :
    Function.Injective (hV.triangulationIncl S τ).hom := fun x y h => by
  have hx : ∀ z, (hV.triangulationProj S τ).hom ((hV.triangulationIncl S τ).hom z) = z := fun z =>
    congrArg (fun f => (ModuleCat.Hom.hom f) z) (hV.triangulationIncl_proj S τ)
  rw [← hx x, ← hx y, h]

/-- The image of the inclusion is that of the cylinder. -/
theorem range_triangulationIncl (S : ExtendedSurface) (τ : OrderedTriangulation S.surface) :
    LinearMap.range (hV.triangulationIncl S τ).hom =
      LinearMap.range (V (trivialCylinder S) τ τ).hom := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    exact ⟨(hV.triangulationIncl S τ).hom x,
      congrArg (fun f => (ModuleCat.Hom.hom f) x) (hV.triangulationIncl_cylinder S τ τ)⟩
  · rw [← hV.triangulationProj_incl S τ, ModuleCat.hom_comp]
    exact LinearMap.range_comp_le_range _ _

/-- **The space of a surface is the limit of the spaces of its dual surfaces**: maps to the latter
that commute with the values of cylinders come from exactly one map to the former. -/
theorem existsUnique_lift (S : ExtendedSurface) {A : ModuleCat.{v} k}
    (f : ∀ τ : OrderedTriangulation S.surface, A ⟶ Z.obj (D.dualSurface S τ))
    (hf : ∀ τ τ', f τ ≫ V (trivialCylinder S) τ τ' = f τ') :
    ∃! g : A ⟶ hV.imageSpace S, ∀ τ, g ≫ hV.triangulationIncl S τ = f τ := by
  refine ⟨f (hV.base S) ≫ hV.triangulationProj S (hV.base S), fun τ => ?_, fun g hg => ?_⟩
  · rw [← hV.triangulationIncl_cylinder S (hV.base S) τ, Category.assoc,
      hV.triangulationProj_incl_assoc, reassoc_of% hf, hf]
  · rw [← hg, Category.assoc, hV.triangulationIncl_proj, Category.comp_id]

/-- The map of a bordism on the images. -/
def imageMap {S S' : ExtendedSurface} (W : ExtendedBordismB S S') :
    hV.imageSpace S ⟶ hV.imageSpace S' :=
  hV.baseIncl S ≫ V W (hV.base S) (hV.base S') ≫ hV.baseProj S'

/-- The map of a bordism restricts its value between any triangulations. -/
theorem imageMap_incl {S S' : ExtendedSurface} (W : ExtendedBordismB S S')
    (τ : OrderedTriangulation S.surface) (τ' : OrderedTriangulation S'.surface) :
    hV.imageMap W ≫ hV.triangulationIncl S' τ' = hV.triangulationIncl S τ ≫ V W τ τ' := by
  simp only [imageMap, triangulationIncl, Category.assoc, hV.baseProj_baseIncl_assoc,
    hV.comp_cylinder, hV.cylinder_comp]

/-- A chosen union of two triangulations. -/
def unionTriangulation (S S' : ExtendedSurface) (τ : OrderedTriangulation S.surface)
    (τ' : OrderedTriangulation S'.surface) : OrderedTriangulation (S.sum S').surface :=
  (hV.exists_sum S S' τ τ').choose

/-- The chosen union is a union. -/
theorem isSum_unionTriangulation (S S' : ExtendedSurface) (τ : OrderedTriangulation S.surface)
    (τ' : OrderedTriangulation S'.surface) :
    ∃ a b, OrderedTriangulation.IsSum (X := S.surface) (Y := S'.surface)
      (hV.unionTriangulation S S' τ τ') τ τ' a b :=
  (hV.exists_sum S S' τ τ').choose_spec.1

/-- The dual of the chosen union is the union of the duals. -/
theorem dualSurface_unionTriangulation (S S' : ExtendedSurface)
    (τ : OrderedTriangulation S.surface) (τ' : OrderedTriangulation S'.surface) :
    (D.dualSurface S τ).sum (D.dualSurface S' τ') =
      D.dualSurface (S.sum S') (hV.unionTriangulation S S' τ τ') :=
  (hV.exists_sum S S' τ τ').choose_spec.2

/-- The comparison of the product of two dual spaces with that of the union. -/
def unionIso (S S' : ExtendedSurface) (τ : OrderedTriangulation S.surface)
    (τ' : OrderedTriangulation S'.surface) :
    Z.obj (D.dualSurface S τ) ⊗ Z.obj (D.dualSurface S' τ') ≅
      Z.obj (D.dualSurface (S.sum S') (hV.unionTriangulation S S' τ τ')) :=
  Z.μ _ _ ≪≫ eqToIso (congrArg Z.obj (hV.dualSurface_unionTriangulation S S' τ τ'))

/-- Cylinders respect chosen unions. -/
theorem unionIso_cylinder (S S' : ExtendedSurface) (τ σ : OrderedTriangulation S.surface)
    (τ' σ' : OrderedTriangulation S'.surface) :
    (V (trivialCylinder S) τ σ ⊗ₘ V (trivialCylinder S') τ' σ') ≫
        (hV.unionIso S S' σ σ').hom =
      (hV.unionIso S S' τ τ').hom ≫
        V (trivialCylinder (S.sum S')) (hV.unionTriangulation S S' τ τ')
          (hV.unionTriangulation S S' σ σ') := by
  simpa only [unionIso, Iso.trans_hom, eqToIso.hom, Category.assoc] using
    hV.cylinder_sum τ σ τ' σ' _ _ (hV.isSum_unionTriangulation S S' τ τ')
      (hV.isSum_unionTriangulation S S' σ σ') (hV.dualSurface_unionTriangulation S S' τ τ')
      (hV.dualSurface_unionTriangulation S S' σ σ')

/-- The space of a union is the product of the spaces. -/
def imageTensor (S S' : ExtendedSurface) :
    hV.imageSpace S ⊗ hV.imageSpace S' ≅ hV.imageSpace (S.sum S') where
  hom := (hV.triangulationIncl S (hV.base S) ⊗ₘ hV.triangulationIncl S' (hV.base S')) ≫
    (hV.unionIso S S' _ _).hom ≫ hV.triangulationProj (S.sum S') _
  inv := hV.triangulationIncl (S.sum S') _ ≫
    (hV.unionIso S S' (hV.base S) (hV.base S')).inv ≫
      (hV.triangulationProj S (hV.base S) ⊗ₘ hV.triangulationProj S' (hV.base S'))
  hom_inv_id := by
    simp only [Category.assoc, hV.triangulationProj_incl_assoc,
      ← reassoc_of% hV.unionIso_cylinder, Iso.hom_inv_id_assoc, tensorHom_comp_tensorHom,
      hV.triangulationIncl_cylinder_assoc, hV.triangulationIncl_proj, id_tensorHom_id]
  inv_hom_id := by
    simp only [Category.assoc, tensorHom_comp_tensorHom_assoc, hV.triangulationProj_incl,
      reassoc_of% hV.unionIso_cylinder, Iso.inv_hom_id_assoc, hV.triangulationIncl_cylinder_assoc,
      hV.triangulationIncl_proj]

/-- The tensor isomorphism followed by the inclusion for any two triangulations. -/
theorem imageTensor_incl (S S' : ExtendedSurface) (τ : OrderedTriangulation S.surface)
    (τ' : OrderedTriangulation S'.surface) :
    (hV.imageTensor S S').hom ≫
        hV.triangulationIncl (S.sum S') (hV.unionTriangulation S S' τ τ') =
      (hV.triangulationIncl S τ ⊗ₘ hV.triangulationIncl S' τ') ≫
        (hV.unionIso S S' τ τ').hom := by
  simp only [imageTensor, Category.assoc]
  rw [← hV.triangulationIncl_cylinder (S.sum S') (hV.unionTriangulation S S' (hV.base S)
    (hV.base S')) (hV.unionTriangulation S S' τ τ'), hV.triangulationProj_incl_assoc,
    hV.cylinder_comp, ← hV.unionIso_cylinder, tensorHom_comp_tensorHom_assoc,
    hV.triangulationIncl_cylinder, hV.triangulationIncl_cylinder]

/-- The tensor isomorphism followed by the inclusion for any union of the two triangulations. -/
theorem imageTensor_incl_of_isSum {S S' : ExtendedSurface} {τ : OrderedTriangulation S.surface}
    {τ' : OrderedTriangulation S'.surface} {σ : OrderedTriangulation (S.sum S').surface}
    (hσ : ∃ a b, OrderedTriangulation.IsSum (X := S.surface) (Y := S'.surface) σ τ τ' a b)
    (h : (D.dualSurface S τ).sum (D.dualSurface S' τ') = D.dualSurface (S.sum S') σ) :
    (hV.imageTensor S S').hom ≫ hV.triangulationIncl (S.sum S') σ =
      (hV.triangulationIncl S τ ⊗ₘ hV.triangulationIncl S' τ') ≫ (Z.μ _ _).hom ≫
        eqToHom (congrArg Z.obj h) := by
  rw [← hV.triangulationIncl_cylinder (S.sum S') (hV.unionTriangulation S S' τ τ') σ,
    ← Category.assoc, hV.imageTensor_incl, Category.assoc, unionIso, Iso.trans_hom, eqToIso.hom,
    Category.assoc, ← hV.cylinder_sum τ τ τ' τ' _ σ (hV.isSum_unionTriangulation S S' τ τ') hσ
      (hV.dualSurface_unionTriangulation S S' τ τ') h,
    tensorHom_comp_tensorHom_assoc, hV.triangulationIncl_cylinder, hV.triangulationIncl_cylinder]

/-- The space of the empty surface is the line. -/
def imageUnit : 𝟙_ (ModuleCat.{v} k) ≅ hV.imageSpace ExtendedSurface.empty where
  hom := Z.unit.hom ≫ eqToHom (congrArg Z.obj (hV.dualSurface_empty (hV.base _))) ≫ hV.baseProj _
  inv := hV.baseIncl _ ≫ eqToHom (congrArg Z.obj (hV.dualSurface_empty (hV.base _)).symm) ≫
    Z.unit.inv
  hom_inv_id := by
    simp only [Category.assoc, hV.baseProj_baseIncl_assoc]
    rw [← Category.assoc (eqToHom _) (V (trivialCylinder ExtendedSurface.empty) _ _),
      hV.cylinder_empty _ _ (hV.dualSurface_empty _) (hV.dualSurface_empty _)]
    simp
  inv_hom_id := by
    simp [hV.baseIncl_baseProj]

/-- The isomorphism with the line followed by the inclusion. -/
theorem imageUnit_incl (τ : OrderedTriangulation ExtendedSurface.empty.surface)
    (h : DecoratedSurface.empty = D.dualSurface ExtendedSurface.empty τ) :
    hV.imageUnit.hom ≫ hV.triangulationIncl ExtendedSurface.empty τ =
      Z.unit.hom ≫ eqToHom (congrArg Z.obj h) := by
  simp only [imageUnit, triangulationIncl, Category.assoc, hV.baseProj_baseIncl_assoc,
    hV.cylinder_comp]
  rw [hV.cylinder_empty _ _ (hV.dualSurface_empty _) h]

/-- **The orbifold theory of a consistent state sum.** -/
def theory (hθ : TensorCat.IsModular k θ) : OrbifoldRTTheory D Z where
  isModular := hθ
  obj := hV.imageSpace
  map := hV.imageMap
  μ := hV.imageTensor
  unit := hV.imageUnit
  incl := hV.triangulationIncl
  existsUnique_lift S _ f hf := hV.existsUnique_lift S f fun τ τ' => by
    obtain ⟨⟨t, G, hG⟩, h⟩ := hf τ τ'
    rw [← hV.map_foam (trivialCylinder S) τ τ' t G hG]
    exact h t G hG
  incl_transition S τ τ' := ⟨hV.exists_foam (BordismB.cylinder S.surface) τ τ', fun t G hG =>
    (congrArg (hV.triangulationIncl S τ ≫ ·) (hV.map_foam (trivialCylinder S) τ τ' t G hG)).trans
      (hV.triangulationIncl_cylinder S τ τ')⟩
  map_incl W τ τ' := ⟨hV.exists_foam W.toBordismB τ τ', fun t G hG =>
    (hV.imageMap_incl W τ τ').trans
      (congrArg (hV.triangulationIncl _ τ ≫ ·) (hV.map_foam W τ τ' t G hG).symm)⟩
  μ_incl _ _ _ _ _ hσ h := hV.imageTensor_incl_of_isSum hσ h
  unit_incl τ h := hV.imageUnit_incl τ h

/-- When the theory of the category has finite-dimensional spaces, so does its orbifold. -/
theorem finite_obj (hθ : TensorCat.IsModular k θ) (hZ : ∀ X, Module.Finite k (Z.obj X))
    (S : ExtendedSurface) : Module.Finite k ((hV.theory hθ).obj S) :=
  have := hZ (D.dualSurface S (hV.base S))
  inferInstanceAs (Module.Finite k
    (LinearMap.range (V (trivialCylinder S) (hV.base S) (hV.base S)).hom))

end IsFoamSum

end FieldTheoryResults.Orbifold

end
