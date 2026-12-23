import Canon.AlgebraicGeometry.Spectral.AbelianVariety.FourierMukai
import Mathlib.AlgebraicTopology.SimplicialNerve
import Mathlib.AlgebraicTopology.SimplicialCategory.SimplicialObject
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.LinearAlgebra.Contraction
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

namespace HT.Witnesses.AlgebraicGeometry.Spectral.AbelianVariety.FourierMukai

open CategoryTheory MonoidalCategory SSet Simplicial TensorProduct

/-- The Kan complexes, the full subcategory of `SSet` whose homotopy coherent nerve is to be the
∞-category `S` of spaces. -/
abbrev KanComplexes := ObjectProperty.FullSubcategory (fun X : SSet.{0} => SSet.KanComplex X)

/-- The Kan complexes form a simplicial category (a full subcategory of `SSet`); its homotopy
coherent nerve is not yet a `Quasicategory` in Mathlib. -/
instance kanComplexesSimplicial : SimplicialCategory KanComplexes := inferInstance

noncomputable section

universe u v

/-- An isomorphism of a category gives an inverse of its edge in the nerve. -/
def invStructOfIso {C : Type u} [Category.{v} C] {a b : C} (e : a ≅ b) :
    (nerve.edgeMk e.hom).InvStruct where
  inv := nerve.edgeMk e.inv
  homInvId := by
    rw [← nerve.edgeMk_id]
    exact ((nerve.nonempty_compStruct_iff _ _ _).2 e.hom_inv_id).some
  invHomId := by
    rw [← nerve.edgeMk_id]
    exact ((nerve.nonempty_compStruct_iff _ _ _).2 e.inv_hom_id).some

/-- An invertible edge is an isomorphism in the homotopy category. -/
def isoOfInvStruct {Q : SSet.{u}} {x y : Q _⦋0⦌} {e : Edge x y} (I : e.InvStruct) :
    Truncated.HomotopyCategory.mk (V := (truncation 2).obj Q) x ≅ .mk y where
  hom := Truncated.HomotopyCategory.homMk e.toTruncated
  inv := Truncated.HomotopyCategory.homMk I.inv.toTruncated
  hom_inv_id := by
    rw [Truncated.HomotopyCategory.homMk_comp_homMk I.homInvId.toTruncated]
    exact Truncated.HomotopyCategory.homMk_id (V := (truncation 2).obj Q) x
  inv_hom_id := by
    rw [Truncated.HomotopyCategory.homMk_comp_homMk I.invHomId.toTruncated]
    exact Truncated.HomotopyCategory.homMk_id (V := (truncation 2).obj Q) y

/-- Vertices of a nerve with isomorphic objects are equivalent. -/
theorem areEquivalent_of_iso {C : Type u} [Category.{v} C] {x y : (nerve C) _⦋0⦌}
    (e : nerveEquiv x ≅ nerveEquiv y) : AreEquivalent x y := by
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective y
  exact ⟨isoOfInvStruct (invStructOfIso (a := a) (b := b) e)⟩

/-- An edge of a nerve whose morphism is invertible is an isomorphism. -/
theorem isIso_of_isIso_homEquiv {C : Type u} [Category.{v} C] {x y : (nerve C) _⦋0⦌}
    (e : Edge x y) (h : IsIso (nerve.homEquiv e)) : e.IsEquivalence := by
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective y
  obtain ⟨φ, rfl⟩ := nerve.edgeMk_surjective e
  rw [nerve.homEquiv_edgeMk] at h
  exact (isoOfInvStruct (invStructOfIso (@asIso _ _ _ _ φ h))).isIso_hom

/-- 2-simplices of a nerve from commuting triangles. -/
theorem nonempty_compStruct {C : Type u} [Category.{v} C] {x₀ x₁ x₂ : (nerve C) _⦋0⦌}
    (e₀₁ : Edge x₀ x₁) (e₁₂ : Edge x₁ x₂) (e₀₂ : Edge x₀ x₂)
    (h : nerve.homEquiv e₀₁ ≫ nerve.homEquiv e₁₂ = nerve.homEquiv e₀₂) :
    Nonempty (Edge.CompStruct e₀₁ e₁₂ e₀₂) := by
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective x₀
  obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective x₁
  obtain ⟨c, rfl⟩ := nerveEquiv.symm.surjective x₂
  obtain ⟨φ, rfl⟩ := nerve.edgeMk_surjective e₀₁
  obtain ⟨ψ, rfl⟩ := nerve.edgeMk_surjective e₁₂
  obtain ⟨χ, rfl⟩ := nerve.edgeMk_surjective e₀₂
  simp only [nerve.homEquiv_edgeMk] at h
  exact (nerve.nonempty_compStruct_iff _ _ _).2 h

/-- The morphism of a mapped edge of a nerve. -/
theorem homEquiv_map {C D : Type u} [Category.{v} C] [Category.{v} D] (F : C ⥤ D)
    {x y : ComposableArrows C 0} (e : (nerve C).Edge x y) :
    nerve.homEquiv (e.map (nerveMap F)) = F.map (nerve.homEquiv e) := by
  change eqToHom _ ≫ (e.map (nerveMap F)).edge.hom ≫ eqToHom _ =
    F.map (eqToHom _ ≫ e.edge.hom ≫ eqToHom _)
  rw [Functor.map_comp, Functor.map_comp]
  erw [eqToHom_map, eqToHom_map]
  rfl

/-- The functor `h N(C) ⥤ C` computing objects and morphisms. -/
abbrev nerveDesc (C : Type u) [SmallCategory C] :
    ((truncation 2).obj (nerve C)).HomotopyCategory ⥤ C :=
  Truncated.HomotopyCategory.descOfTruncation (𝟙 ((truncation 2).obj (nerve C)))

/-- Equivalent vertices of a nerve have isomorphic objects. -/
theorem nonempty_iso_of_areEquivalent {C : Type u} [SmallCategory C] {x y : (nerve C) _⦋0⦌}
    (h : AreEquivalent x y) : Nonempty (nerveEquiv x ≅ nerveEquiv y) :=
  h.map (nerveDesc C).mapIso

/-- An isomorphism edge of a nerve has an invertible morphism. -/
theorem isIso_homEquiv_of_isIso {C : Type u} [SmallCategory C] {x y : ComposableArrows C 0}
    (e : (nerve C).Edge x y) (h : e.IsEquivalence) : IsIso (nerve.homEquiv e) := by
  have : IsIso (Truncated.HomotopyCategory.homMk e.toTruncated) := h
  have h' := (nerveDesc C).map_isIso (Truncated.HomotopyCategory.homMk e.toTruncated)
  exact cast (congrArg (fun g => IsIso g)
    (Truncated.HomotopyCategory.descOfTruncation_map_homMk _ e.toTruncated)) h'

/-- A functor carries the morphism of an isomorphism edge of the nerve to an iso. -/
theorem isIso_map_of_isIso {C D : Type u} [SmallCategory C] [SmallCategory D] (F : C ⥤ D)
    {x y : ComposableArrows C 0} (e : (nerve C).Edge x y)
    (he : (e.map (nerveMap F)).IsEquivalence) :
    IsIso (F.map (nerve.homEquiv e)) :=
  cast (congrArg (fun g => IsIso g) (homEquiv_map F e)) (isIso_homEquiv_of_isIso _ he)

/-- The edge of an invertible morphism is an isomorphism. -/
theorem isIso_symm {C : Type u} [Category.{v} C] {x y : ComposableArrows C 0}
    (g : nerveEquiv x ⟶ nerveEquiv y) (h : IsIso g) : (nerve.homEquiv.symm g).IsEquivalence :=
  isIso_of_isIso_homEquiv _ (by rwa [Equiv.apply_symm_apply])

/-- Identity edges have invertible morphisms. -/
theorem isIso_homEquiv_id {C : Type u} [Category.{v} C] (x : ComposableArrows C 0) :
    IsIso (nerve.homEquiv (Edge.id (X := nerve C) x)) := by
  rw [nerve.homEquiv_id]
  infer_instance

/-- Composites of edges with invertible morphisms. -/
theorem isIso_homEquiv_comp {C : Type u} [Category.{v} C] {x₀ x₁ x₂ : ComposableArrows C 0}
    {e₀₁ : (nerve C).Edge x₀ x₁} {e₁₂ : (nerve C).Edge x₁ x₂} {e₀₂ : (nerve C).Edge x₀ x₂}
    (c : Edge.CompStruct e₀₁ e₁₂ e₀₂) (h₁ : IsIso (nerve.homEquiv e₀₁))
    (h₂ : IsIso (nerve.homEquiv e₁₂)) : IsIso (nerve.homEquiv e₀₂) := by
  rw [← nerve.homEquiv_comp c]
  exact IsIso.comp_isIso' h₁ h₂

/-- `(g ≫ f⁻¹) ≫ f = g` for edges of a nerve. -/
theorem comp_inv_fac {C : Type u} [Category.{v} C] {x y z : ComposableArrows C 0}
    (g : (nerve C).Edge x z) (f : (nerve C).Edge y z) [IsIso (nerve.homEquiv f)] :
    nerve.homEquiv (nerve.homEquiv.symm (nerve.homEquiv g ≫ inv (nerve.homEquiv f))) ≫
      nerve.homEquiv f = nerve.homEquiv g := by
  rw [Equiv.apply_symm_apply]
  simp

/-- An adjunction of categories gives one of the homotopy categories of their nerves. -/
def adjOfNerve {C D : Type u} [SmallCategory C] [SmallCategory D] {F : C ⥤ D} {G : D ⥤ C}
    (adj : F ⊣ G) :
    (hoFunctor.map (nerveMap F)).toFunctor ⊣ (hoFunctor.map (nerveMap G)).toFunctor := by
  let eC := Cat.equivOfIso (nerveFunctorCompHoFunctorIso.app (Cat.of C))
  let eD := Cat.equivOfIso (nerveFunctorCompHoFunctorIso.app (Cat.of D))
  have hF : (hoFunctor.map (nerveMap F)).toFunctor ⋙ eD.functor = eC.functor ⋙ F :=
    congrArg Cat.Hom.toFunctor (nerveFunctorCompHoFunctorIso.hom.naturality F.toCatHom)
  have hG : (hoFunctor.map (nerveMap G)).toFunctor ⋙ eC.functor = eD.functor ⋙ G :=
    congrArg Cat.Hom.toFunctor (nerveFunctorCompHoFunctorIso.hom.naturality G.toCatHom)
  let isoF : (hoFunctor.map (nerveMap F)).toFunctor ≅ (eC.functor ⋙ F) ⋙ eD.inverse :=
    (Functor.rightUnitor _).symm ≪≫ Functor.isoWhiskerLeft _ eD.unitIso ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (eqToIso hF) eD.inverse
  let isoG : (hoFunctor.map (nerveMap G)).toFunctor ≅ eD.functor ⋙ G ⋙ eC.inverse :=
    (Functor.rightUnitor _).symm ≪≫ Functor.isoWhiskerLeft _ eC.unitIso ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (eqToIso hG) eC.inverse ≪≫
        Functor.associator _ _ _
  exact (((eC.toAdjunction.comp adj).comp eD.symm.toAdjunction).ofNatIsoLeft
    isoF.symm).ofNatIsoRight isoG.symm

/-- The category of `R`-modules, made small. -/
abbrev Mod (R : CommRingCat.{0}) : Type 1 := AsSmall.{1} (ModuleCat.{0} R)

/-- A functor of module categories, on the small copies. -/
abbrev liftF {R S : CommRingCat.{0}} (F : ModuleCat.{0} R ⥤ ModuleCat.{0} S) : Mod R ⥤ Mod S :=
  AsSmall.down ⋙ F ⋙ AsSmall.up

/-- An adjunction of module categories, on the small copies. -/
def liftAdj {R S : CommRingCat.{0}} {F : ModuleCat.{0} R ⥤ ModuleCat.{0} S}
    {G : ModuleCat.{0} S ⥤ ModuleCat.{0} R} (adj : F ⊣ G) : liftF F ⊣ liftF G :=
  (AsSmall.equiv.symm.toAdjunction.comp adj).comp AsSmall.equiv.toAdjunction

/-- A morphism of the small copy is invertible if its underlying morphism is. -/
theorem isIso_of_down {C : Type*} [Category C] {a b : AsSmall.{1} C} (m : a ⟶ b)
    (h : IsIso m.down) : IsIso m :=
  ⟨⟨⟨inv m.down⟩, ULift.ext _ _ (IsIso.hom_inv_id m.down),
    ULift.ext _ _ (IsIso.inv_hom_id m.down)⟩⟩

/-- The underlying morphism of an invertible morphism of the small copy is invertible. -/
theorem isIso_down {C : Type*} [Category C] {a b : AsSmall.{1} C} (m : a ⟶ b) (h : IsIso m) :
    IsIso m.down :=
  ⟨⟨(inv m).down, congrArg ULift.down (IsIso.hom_inv_id m),
    congrArg ULift.down (IsIso.inv_hom_id m)⟩⟩

/-- Extension of scalars along equal ring maps. -/
def extendCongr {R S : CommRingCat.{0}} {φ ψ : R ⟶ S} (h : φ = ψ) (M : ModuleCat.{0} R) :
    (ModuleCat.extendScalars φ.hom).obj M ≅ (ModuleCat.extendScalars ψ.hom).obj M :=
  eqToIso (by rw [h])

/-- Extension of scalars along a ring isomorphism, followed by extension along its
inverse, is the identity. -/
def extendInvIso {R S : CommRingCat.{0}} (φ : R ≅ S) :
    ModuleCat.extendScalars φ.hom.hom ⋙ ModuleCat.extendScalars φ.inv.hom ≅ 𝟭 _ :=
  (ModuleCat.extendScalarsComp φ.hom.hom φ.inv.hom).symm ≪≫
    eqToIso (congrArg ModuleCat.extendScalars (by
      rw [← CommRingCat.hom_comp, φ.hom_inv_id, CommRingCat.hom_id])) ≪≫
    ModuleCat.extendScalarsId R

/-- The contraction `M ⊗ M^∨ → R` of a module isomorphic to `R` is bijective. -/
theorem contractRight_bijective {R : Type} [CommRing R] {M : Type} [AddCommGroup M]
    [Module R M] (e : M ≃ₗ[R] R) : Function.Bijective (contractRight R M) := by
  have h : contractRight R M = ((LinearMap.ringLmapEquivSelf R R R).toLinearMap ∘ₗ
      (TensorProduct.lid R (Module.Dual R R)).toLinearMap) ∘ₗ
      (TensorProduct.congr e e.symm.dualMap).toLinearMap := by
    apply TensorProduct.ext'
    intro x φ
    have hx : x = e x • e.symm 1 := by
      rw [← LinearEquiv.map_smul, smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.congr_tmul,
      TensorProduct.lid_tmul, LinearMap.ringLmapEquivSelf_apply, contractRight_apply,
      LinearMap.smul_apply, LinearEquiv.dualMap_apply, smul_eq_mul]
    conv_lhs => rw [hx]
    rw [LinearMap.map_smul, smul_eq_mul]
  rw [h]
  exact (((TensorProduct.congr e e.symm.dualMap).trans
    (TensorProduct.lid R (Module.Dual R R))).trans
      (LinearMap.ringLmapEquivSelf R R R)).bijective

/-- Affine schemes, `CommRingᵒᵖ`. -/
abbrev Aff : Type 1 := CommRingCat.{0}ᵒᵖ

/-- The ring of a vertex of `N(Aff)`. -/
abbrev ringOf (X : (nerve Aff) _⦋0⦌) : CommRingCat.{0} := (nerveEquiv X).unop

/-- The ring map of an edge `U → X` of `N(Aff)`. -/
abbrev homOf {U X : (nerve Aff) _⦋0⦌} (f : Edge U X) : ringOf X ⟶ ringOf U :=
  (nerve.homEquiv f).unop

/-- The underlying module of a vertex of `N(Mod R)`. -/
abbrev modOf {R : CommRingCat.{0}} (L : (nerve (Mod R)) _⦋0⦌) : ModuleCat.{0} R :=
  AsSmall.down.obj (nerveEquiv L)

/-- `⊗_R` on the small copy. -/
abbrev modTensor (R : CommRingCat.{0}) : Mod R × Mod R ⥤ Mod R :=
  (AsSmall.down.prod AsSmall.down) ⋙ MonoidalCategory.tensor (ModuleCat.{0} R) ⋙ AsSmall.up

/-- `⊗_R : N(Mod R) × N(Mod R) → N(Mod R)`. -/
def nerveTensor (R : CommRingCat.{0}) : nerve (Mod R) ⊗ nerve (Mod R) ⟶ nerve (Mod R) where
  app n := TypeCat.ofHom fun (p : (nerve (Mod R)).obj n × (nerve (Mod R)).obj n) =>
    (Functor.prod' p.1 p.2 ⋙ modTensor R : ComposableArrows _ _)
  naturality _ _ _ := rfl

/-- The pullback `f^*` along an edge of `N(Aff)`, extension of scalars. -/
abbrev affPullback {U X : (nerve Aff) _⦋0⦌} (f : Edge U X) :
    nerve (Mod (ringOf X)) ⟶ nerve (Mod (ringOf U)) :=
  nerveMap (liftF (ModuleCat.extendScalars (homOf f).hom))

/-- The dual `Hom_R(L, R)`. -/
abbrev affDual (X : (nerve Aff) _⦋0⦌) (L : (nerve (Mod (ringOf X))) _⦋0⦌) :
    (nerve (Mod (ringOf X))) _⦋0⦌ :=
  nerveEquiv.symm (AsSmall.up.obj (ModuleCat.of _ (Module.Dual (ringOf X) (modOf L))))

/-- The structure sheaf `R`. -/
abbrev affUnit (X : (nerve Aff) _⦋0⦌) : (nerve (Mod (ringOf X))) _⦋0⦌ :=
  nerveEquiv.symm (AsSmall.up.obj (𝟙_ (ModuleCat.{0} (ringOf X))))

/-- The contraction edge `L ⊗ L^∨ → R`. -/
def affEv (X : (nerve Aff) _⦋0⦌) (L : (nerve (Mod (ringOf X))) _⦋0⦌) :
    Edge ((nerveTensor (ringOf X)).app _ (L, affDual X L)) (affUnit X) :=
  nerve.homEquiv.symm (AsSmall.up.map (ModuleCat.ofHom (contractRight (ringOf X) (modOf L))))

/-- The contraction of a module equivalent to `R` is an isomorphism. -/
theorem affEv_isIso (X : (nerve Aff) _⦋0⦌) (L : (nerve (Mod (ringOf X))) _⦋0⦌)
    (h : AreEquivalent L (affUnit X)) : (affEv X L).IsEquivalence := by
  obtain ⟨i⟩ := nonempty_iso_of_areEquivalent h
  refine isIso_symm _ (isIso_of_down _ ?_)
  exact (LinearEquiv.ofBijective _
    (contractRight_bijective (AsSmall.down.mapIso i).toLinearEquiv)).toModuleIso.isIso_hom

/-- Extension of scalars along an isomorphism of `N(Aff)` reflects isomorphisms. -/
theorem isIso_of_isIso_extend {R S : CommRingCat.{0}} (φ : R ⟶ S) (hφ : IsIso φ)
    {M N : Mod R} (m : M ⟶ N)
    (h : IsIso ((liftF (ModuleCat.extendScalars φ.hom)).map m)) : IsIso m := by
  refine isIso_of_down _ ?_
  have : IsIso ((ModuleCat.extendScalars φ.hom).map m.down) := isIso_down _ h
  have : IsIso φ := hφ
  have h₂ : IsIso ((ModuleCat.extendScalars φ.hom ⋙ ModuleCat.extendScalars
      (inv φ).hom).map m.down) := Functor.map_isIso (ModuleCat.extendScalars (inv φ).hom) _
  exact (NatIso.isIso_map_iff (extendInvIso (asIso φ)) m.down).1 h₂

/-- A module whose extension along an isomorphism is equivalent to the unit is. -/
theorem iso_unit_of_extend {R S : CommRingCat.{0}} (φ : R ⟶ S) (hφ : IsIso φ)
    (M : ModuleCat.{0} R)
    (i : (ModuleCat.extendScalars φ.hom).obj M ≅ 𝟙_ (ModuleCat.{0} S)) :
    Nonempty (M ≅ 𝟙_ (ModuleCat.{0} R)) :=
  ⟨(extendInvIso (asIso φ)).symm.app M ≪≫
    (ModuleCat.extendScalars (inv φ).hom).mapIso
      (i ≪≫ Functor.Monoidal.εIso (ModuleCat.extendScalars φ.hom)) ≪≫
    (extendInvIso (asIso φ)).app _⟩

/-- The classical affine model of the data of Definition 4.1.1: `N(CommRingᵒᵖ)`, `QCoh(Spec R)`
the nerve of `R`-modules, `⊗_R`, `O = R`, `f^*` extension of scalars, `L^∨ = Hom_R(L, R)` with the
contraction `L ⊗ L^∨ → R`, the isomorphisms as étale surjections. -/
def affineStacks : _root_.AlgebraicGeometry.Spectral.QCohStacks.{1} where
  dmStacks := nerve Aff
  qcoh X := nerve (Mod (ringOf X))
  qcoh_quasicategory _ := inferInstance
  tensor X := nerveTensor (ringOf X)
  structureSheaf := affUnit
  tensor_structureSheaf _ L :=
    areEquivalent_of_iso (AsSmall.up.mapIso (ρ_ (modOf L)))
  tensor_assoc _ L M N :=
    areEquivalent_of_iso (AsSmall.up.mapIso (α_ (modOf L) (modOf M) (modOf N)))
  tensor_comm _ L M :=
    areEquivalent_of_iso (AsSmall.up.mapIso (β_ (modOf L) (modOf M)))
  pullback := affPullback
  pullback_structureSheaf f := areEquivalent_of_iso (AsSmall.up.mapIso
    (Functor.Monoidal.εIso (ModuleCat.extendScalars (homOf f).hom)).symm)
  pullback_tensor f L M := areEquivalent_of_iso (AsSmall.up.mapIso
    (Functor.Monoidal.μIso (ModuleCat.extendScalars (homOf f).hom) (modOf L) (modOf M)).symm)
  pullback_comp {_ _ _ g f h} c L := by
    have hc : homOf h = homOf f ≫ homOf g :=
      congrArg Quiver.Hom.unop (nerve.homEquiv_comp c).symm
    exact areEquivalent_of_iso (AsSmall.up.mapIso (extendCongr hc (modOf L) ≪≫
      (ModuleCat.extendScalarsComp (homOf f).hom (homOf g).hom).app (modOf L)))
  pullback_id X L := by
    have hc : homOf (Edge.id X) = 𝟙 _ :=
      congrArg Quiver.Hom.unop (nerve.homEquiv_id X)
    exact areEquivalent_of_iso (AsSmall.up.mapIso (extendCongr hc (modOf L) ≪≫
      (ModuleCat.extendScalarsId (ringOf X)).app (modOf L)))
  IsEtaleSurjection f := IsIso (nerve.homEquiv f)
  isEtaleSurjection_id X := isIso_homEquiv_id X
  isEtaleSurjection_comp c hf hg := isIso_homEquiv_comp c hg hf
  exists_baseChange {_ _ Y} f g hf := by
    refine ⟨Y, Edge.id Y, nerve.homEquiv.symm (nerve.homEquiv g ≫ @inv _ _ _ _ _ hf), g,
      ?_, ⟨Edge.CompStruct.idComp g⟩, nonempty_compStruct _ _ _ ?_⟩
    · exact isIso_homEquiv_id Y
    · have : IsIso (nerve.homEquiv f) := hf
      exact comp_inv_fac g f
  isIso_of_isIso_pullback {_ X} f hf {_ _} e he := by
    refine isIso_of_isIso_homEquiv (C := Mod (ringOf X)) e ?_
    have h₁ := isIso_map_of_isIso _ e he
    exact isIso_of_isIso_extend (homOf f) (by
      change IsIso (nerve.homEquiv f).unop
      exact @isIso_unop _ _ _ _ _ hf) _ h₁
  dual := affDual
  ev := affEv
  isIso_ev := affEv_isIso
  pullback_ev {U X} f L hf hL := by
    have hf' : IsIso (homOf f) := by
      change IsIso (nerve.homEquiv f).unop
      exact @isIso_unop _ _ _ _ _ hf
    obtain ⟨i⟩ := nonempty_iso_of_areEquivalent hL
    obtain ⟨j⟩ := iso_unit_of_extend (homOf f) hf' (modOf L) (AsSmall.down.mapIso i)
    have hX : (affEv X L).IsEquivalence :=
      affEv_isIso X L (areEquivalent_of_iso (AsSmall.up.mapIso j))
    have hU := affEv_isIso U ((affPullback f).app _ L) hL
    obtain ⟨β⟩ : AreEquivalent ((affPullback f).app _ (affUnit X)) (affUnit U) :=
      areEquivalent_of_iso (AsSmall.up.mapIso
        (Functor.Monoidal.εIso (ModuleCat.extendScalars (homOf f).hom)).symm)
    have : IsIso (Truncated.HomotopyCategory.homMk (affEv X L).toTruncated) := hX
    have hXf : IsIso (Truncated.HomotopyCategory.homMk
        ((affEv X L).map (affPullback f)).toTruncated) :=
      @Functor.map_isIso _ _ _ _ _ _ (hoFunctor.map (affPullback f)).toFunctor
        (Truncated.HomotopyCategory.homMk (affEv X L).toTruncated) hX
    let eU := @asIso _ _ _ _ _ hU
    refine ⟨(@asIso _ _ _ _ _ hXf ≪≫ β) ≪≫ eU.symm, β, ?_⟩
    rw [Iso.trans_hom, Category.assoc, Iso.symm_hom]
    change _ = _ ≫ eU.inv ≫ eU.hom
    rw [eU.inv_hom_id, Category.comp_id]
    rfl

/-- `Spec ℤ`. -/
abbrev specZ : affineStacks.dmStacks _⦋0⦌ := nerveEquiv.symm (Opposite.op (CommRingCat.of ℤ))

/-- `Spec ℤ[i]`. -/
abbrev specZi : affineStacks.dmStacks _⦋0⦌ :=
  nerveEquiv.symm (Opposite.op (CommRingCat.of GaussianInt))

/-- The finite flat map `f : Spec ℤ[i] → Spec ℤ`. -/
abbrev gaussianEdge : Edge specZi specZ :=
  nerve.edgeMk (CommRingCat.ofHom (Int.castRingHom GaussianInt)).op

/-- The pushforward `f_*` along `f : Spec ℤ[i] → Spec ℤ`: restriction of scalars, right adjoint to
extension of scalars. -/
def gaussianPush : affineStacks.Pushforward gaussianEdge where
  functor := nerveMap (liftF (ModuleCat.restrictScalars (homOf gaussianEdge).hom))
  adj := adjOfNerve (liftAdj (ModuleCat.extendRestrictScalarsAdj (homOf gaussianEdge).hom))

/-- `f^! = Hom_ℤ(ℤ[i], −)` along the finite flat `f : Spec ℤ[i] → Spec ℤ`: coextension of scalars,
right adjoint to the pushforward `f_*` (restriction of scalars), in the classical affine model
`affineStacks`; its value at `O = ℤ` is the relative dualizing module `ω = Hom_ℤ(ℤ[i], ℤ)`
(Hartshorne III Ex. 6.10, 7.2). -/
def gaussianExceptional : affineStacks.Exceptional gaussianPush where
  functor := nerveMap (liftF (ModuleCat.coextendScalars (homOf gaussianEdge).hom))
  adj := adjOfNerve (liftAdj (ModuleCat.restrictCoextendScalarsAdj (homOf gaussianEdge).hom))

end

end HT.Witnesses.AlgebraicGeometry.Spectral.AbelianVariety.FourierMukai
