import Canon.InfinityCat.AccessibleFunctor
import Canon.InfinityCat.CatInfty
import Canon.InfinityCat.PreservesLimits

/-!
# The subcategories of presentable infinity-categories

The infinity-category `PrR` has the presentable infinity-categories as objects and the
accessible functors that preserve small limits as morphisms.  Like `PrL` it is the homotopy
coherent nerve of a simplicial category whose mapping objects are unions of components of cores
of infinity-categories of maps, so both map into the infinity-category `CatInfty` of
infinity-categories.

## Main definitions

* `InfinityCat.PrR`: the infinity-category of presentable infinity-categories and accessible
  functors preserving small limits.
* `InfinityCat.PrL.inclusion`, `InfinityCat.PrR.inclusion`: the inclusions into
  `InfinityCat.CatInfty`.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet

namespace InfinityCat

/-- A map is a morphism of `PrR` if it is accessible and preserves small limits. -/
def IsRightMap {C D : SSet.{u}} (f : C ⟶ D) : Prop :=
  IsAccessibleFunctor.{w} f ∧ PreservesSmallLimits.{w} f

/-- A diagram that is `τ`-filtered is `κ`-filtered for every smaller cardinal `κ`. -/
theorem isCardinalFiltered_of_le {K : SSet.{u}} {κ τ : Cardinal.{w}} (h : κ ≤ τ)
    (hK : SSet.IsCardinalFiltered.{w} τ K) : SSet.IsCardinalFiltered.{w} κ K :=
  ⟨hK.1, fun A p hA => hK.2 A p (hA.trans_le (Cardinal.lift_le.2 h))⟩

/-- The identity is accessible and preserves small limits. -/
theorem isRightMap_id (A : SSet.{u}) : IsRightMap.{w} (𝟙 A) := by
  refine ⟨⟨Cardinal.aleph0, Cardinal.isRegular_aleph0, fun K hK p c _ hc => ?_⟩,
    fun K hK p c hc => ?_⟩
  · rw [MapsToColimit, Category.comp_id]
    exact ⟨c, by simp only [NatTrans.id_app, id_apply], rfl, hc⟩
  · rw [Category.comp_id]
    exact ⟨c, by simp only [NatTrans.id_app, id_apply], rfl, hc⟩

/-- A composite of accessible maps that preserve small limits is accessible and preserves small
limits. -/
theorem isRightMap_comp {A B C : SSet.{u}} {f : A ⟶ B} {g : B ⟶ C}
    (hf : IsRightMap.{w} f) (hg : IsRightMap.{w} g) : IsRightMap.{w} (f ≫ g) := by
  obtain ⟨⟨κ, hκ, hf⟩, hfl⟩ := hf
  obtain ⟨⟨τ, hτ, hg⟩, hgl⟩ := hg
  refine ⟨⟨max κ τ, ?_, fun K hK p c hF hc => ?_⟩, fun K hK p c hc => ?_⟩
  · rcases le_total κ τ with h | h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  · obtain ⟨c₁, a₁, l₁, h₁⟩ := hf K hK p c (isCardinalFiltered_of_le (le_max_left κ τ) hF) hc
    obtain ⟨c₂, a₂, l₂, h₂⟩ :=
      hg K hK _ c₁ (isCardinalFiltered_of_le (le_max_right κ τ) hF) h₁
    rw [MapsToColimit, ← Category.assoc]
    exact ⟨c₂, by rw [a₂, a₁]; rfl,
      by rw [l₂, l₁]; simp only [Functor.map_comp, NatTrans.comp_app]; rfl, h₂⟩
  · obtain ⟨c₁, a₁, l₁, h₁⟩ := hfl K hK p c hc
    obtain ⟨c₂, a₂, l₂, h₂⟩ := hgl K hK _ c₁ h₁
    rw [← Category.assoc]
    exact ⟨c₂, by rw [a₂, a₁]; rfl,
      by rw [l₂, l₁]; simp only [Functor.map_comp, NatTrans.comp_app]; rfl, h₂⟩

/-- The presentable infinity-categories, as the objects of `PrR`. -/
def PresentableObjR : Type (u + 1) :=
  PresentableObj.{w, u}

namespace PresentableObjR

/-- The underlying simplicial set of an object of `PrR`. -/
abbrev carrier (X : PresentableObjR.{w, u}) : SSet.{u} :=
  X.1

instance (X : PresentableObjR.{w, u}) : X.carrier.Quasicategory :=
  X.2.1

variable (X Y Z : PresentableObjR.{w, u})

/-- The mapping space of two objects of `PrR`: the simplices of the simplicial set of maps all
of whose edges are invertible and all of whose vertices are accessible maps that preserve small
limits. -/
noncomputable def mappingSpace : (sHom X.carrier Y.carrier).Subcomplex :=
  core (sHom X.carrier Y.carrier) ⊓ fullSubcomplex (sHom X.carrier Y.carrier)
    {v | IsRightMap.{w} ((homEquiv' X.carrier Y.carrier).symm v)}

variable {X Y Z}

/-- A map is a vertex of the mapping space exactly when it is accessible and preserves small
limits. -/
theorem homEquiv'_mem_mappingSpace_iff (f : X.carrier ⟶ Y.carrier) :
    homEquiv' X.carrier Y.carrier f ∈ (mappingSpace X Y).obj (op ⦋0⦌) ↔
      IsRightMap.{w} f := by
  refine ⟨fun h => ?_, fun h => ⟨CatObj.homEquiv'_mem_core f, fun v => ?_⟩⟩
  · have h' := h.2 (𝟙 _)
    simpa using h'
  · have hv : v = 𝟙 _ := Subsingleton.elim _ _
    subst hv
    simpa using h

/-- Composition of maps carries the mapping spaces to the mapping space. -/
theorem range_tensorHom_comp_le :
    Subcomplex.range (((mappingSpace X Y).ι ⊗ₘ (mappingSpace Y Z).ι) ≫
      sHomComp X.carrier Y.carrier Z.carrier) ≤ mappingSpace X Z := by
  rintro Δ _ ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, rfl⟩
  refine ⟨CatObj.range_tensorHom_comp_le_core _ _ _ Δ ⟨(⟨a, ha.1⟩, ⟨b, hb.1⟩), rfl⟩,
    fun v => ?_⟩
  change IsRightMap.{w} ((homEquiv' _ _).symm _)
  have h := NatTrans.naturality_apply (sHomComp X.carrier Y.carrier Z.carrier) v.op
    (show (sHom X.carrier Y.carrier ⊗ sHom Y.carrier Z.carrier : SSet.{u}).obj Δ from (a, b))
  have key := isRightMap_comp (ha.2 v) (hb.2 v)
  rw [← (homEquiv' X.carrier Z.carrier).symm_apply_apply
    ((homEquiv' _ _).symm _ ≫ (homEquiv' _ _).symm _), CoherentNerve.homEquiv'_comp,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply] at key
  exact h ▸ key

/-- Accessible maps that preserve small limits. -/
noncomputable instance : Category.{u} PresentableObjR.{w, u} where
  Hom X Y := {f : X.carrier ⟶ Y.carrier // IsRightMap.{w} f}
  id _ := ⟨𝟙 _, isRightMap_id _⟩
  comp f g := ⟨f.1 ≫ g.1, isRightMap_comp f.2 g.2⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

/-- The composition of mapping spaces. -/
noncomputable def mappingComp (X Y Z : PresentableObjR.{w, u}) :
    ((mappingSpace X Y : SSet.{u}) ⊗ (mappingSpace Y Z : SSet.{u})) ⟶
      (mappingSpace X Z : SSet.{u}) :=
  Subcomplex.lift (((mappingSpace X Y).ι ⊗ₘ (mappingSpace Y Z).ι) ≫
    sHomComp X.carrier Y.carrier Z.carrier) range_tensorHom_comp_le

/-- The identity vertex of a mapping space. -/
noncomputable def mappingId (X : PresentableObjR.{w, u}) :
    𝟙_ SSet.{u} ⟶ (mappingSpace X X : SSet.{u}) :=
  (SSet.unitHomEquiv _).symm ⟨homEquiv' X.carrier X.carrier (𝟙 _),
    (homEquiv'_mem_mappingSpace_iff _).2 (isRightMap_id _)⟩

/-- The mapping spaces make presentable infinity-categories a simplicial category whose
underlying category is that of accessible maps preserving small limits. -/
noncomputable instance : SimplicialCategory PresentableObjR.{w, u} where
  Hom X Y := (mappingSpace X Y : SSet.{u})
  id := mappingId
  comp := mappingComp
  id_comp X Y := by
    rw [← cancel_mono (mappingSpace X Y).ι]
    have h := EnrichedCategory.id_comp (V := SSet.{u}) X.carrier Y.carrier
    ext Δ s
    exact ConcreteCategory.congr_hom (congr_app h Δ) s.1
  comp_id X Y := by
    rw [← cancel_mono (mappingSpace X Y).ι]
    have h := EnrichedCategory.comp_id (V := SSet.{u}) X.carrier Y.carrier
    ext Δ s
    exact ConcreteCategory.congr_hom (congr_app h Δ) s.1
  assoc W X Y Z := by
    rw [← cancel_mono (mappingSpace W Z).ι]
    have h := EnrichedCategory.assoc (V := SSet.{u}) W.carrier X.carrier Y.carrier Z.carrier
    ext Δ ⟨a, b, c⟩
    exact ConcreteCategory.congr_hom (congr_app h Δ)
      (show (sHom W.carrier X.carrier ⊗
        (sHom X.carrier Y.carrier ⊗ sHom Y.carrier Z.carrier) : SSet.{u}).obj Δ from
          (a.1, b.1, c.1))
  homEquiv {X Y} :=
    ({ toFun := fun f => ⟨homEquiv' _ _ f.1, (homEquiv'_mem_mappingSpace_iff _).2 f.2⟩
       invFun := fun v => ⟨(homEquiv' _ _).symm v.1,
         (homEquiv'_mem_mappingSpace_iff _).1 (by rw [Equiv.apply_symm_apply]; exact v.2)⟩
       left_inv := fun f => Subtype.ext ((homEquiv' _ _).symm_apply_apply f.1)
       right_inv := fun v => Subtype.ext ((homEquiv' _ _).apply_symm_apply v.1) } :
      (X ⟶ Y) ≃ (mappingSpace X Y : SSet.{u}) _⦋0⦌).trans (SSet.unitHomEquiv _).symm
  homEquiv_id _ := rfl
  homEquiv_comp {X Y Z} f g := by
    apply (SSet.unitHomEquiv _).injective
    exact Subtype.ext (CoherentNerve.homEquiv'_comp (C := SSet.{u}) f.1 g.1)

/-- The simplicial functor that forgets presentability. -/
noncomputable def forget : EnrichedFunctor SSet.{u} PresentableObjR.{w, u} CatObj.{u} where
  obj X := (⟨X.carrier, inferInstance⟩ : SSet.QCat.{u})
  map _ _ := Subcomplex.homOfLE inf_le_left
  map_id _ := rfl
  map_comp _ _ _ := rfl

end PresentableObjR

/-- The simplicial functor that forgets presentability. -/
noncomputable def PresentableObj.forget :
    EnrichedFunctor SSet.{u} PresentableObj.{w, u} CatObj.{u} where
  obj X := (⟨X.carrier, inferInstance⟩ : SSet.QCat.{u})
  map _ _ := Subcomplex.homOfLE inf_le_left
  map_id _ := rfl
  map_comp _ _ _ := rfl

/-- The infinity-category `PrR` of presentable infinity-categories.  Its objects are the
presentable infinity-categories, relative to the universe `w` of small simplicial sets, and its
mapping space from `C` to `D` consists of the components of the core of the infinity-category of
maps from `C` to `D` at the accessible maps that preserve all small limits.  It is the homotopy
coherent nerve of this simplicial category, so it lies in `CatInfty.{u}` as the subcategory of
presentable objects and such maps, which is not full.

See more: lurie-htt p.484
Convention: quasicategories in SSet.{u}, u any universe (the source's large is u = w + 1); small means w-small; presentable as in IsPresentable; a core is the simplices with invertible edges. -/
noncomputable def PrR : SSet.{u + 1} :=
  SimplicialNerve (PresentableObjR.{w, u})

/-- The inclusion of `PrL` in the infinity-category of infinity-categories: it forgets
presentability and cocontinuity.

See more: lurie-htt p.484 -/
noncomputable def PrL.inclusion : PrL.{w, u} ⟶ CatInfty.{u} where
  app _ := ↾fun S => EnrichedFunctor.comp SSet S PresentableObj.forget
  naturality _ _ _ := rfl

/-- The inclusion of `PrR` in the infinity-category of infinity-categories: it forgets
presentability, accessibility and preservation of limits.

See more: lurie-htt p.484 -/
noncomputable def PrR.inclusion : PrR.{w, u} ⟶ CatInfty.{u} where
  app _ := ↾fun S => EnrichedFunctor.comp SSet S PresentableObjR.forget
  naturality _ _ _ := rfl

end InfinityCat
