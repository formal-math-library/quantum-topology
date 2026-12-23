import Canon.InfinityCat.ClassifyingDiagram
import Canon.InfinityCat.FullSubcomplex
import Canon.InfinityCat.PresentableCategory
import Canon.InfinityCat.CoherentNerve
import Mathlib.AlgebraicTopology.SimplicialCategory.SimplicialObject

/-!
# The infinity-category of presentable infinity-categories

Presentable infinity-categories, relative to a universe `w` of small simplicial sets, are the
objects of a simplicial category: the mapping object from `C` to `D` is the union of the
components of cocontinuous maps in the core of the infinity-category of maps from `C` to `D`.
The homotopy coherent nerve of this simplicial category is the infinity-category `PrL`.

## Main definitions

* `InfinityCat.PrL`: the infinity-category of presentable infinity-categories and cocontinuous
  maps.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet

namespace InfinityCat

/-- An edge of a product of simplicial sets both of whose projections are invertible is
invertible. -/
theorem IsInvertibleEdge.of_prod {X Y : SSet.{u}} {p q : (X ⊗ Y : SSet.{u}) _⦋0⦌} {e : Edge p q}
    (h₁ : IsInvertibleEdge (e.map (fst X Y))) (h₂ : IsInvertibleEdge (e.map (snd X Y))) :
    IsInvertibleEdge e := by
  obtain ⟨g, l, ⟨c⟩, ⟨d⟩⟩ := h₁
  obtain ⟨g', l', ⟨c'⟩, ⟨d'⟩⟩ := h₂
  exact ⟨Edge.mk (X := (X ⊗ Y : SSet.{u})) (g.edge, g'.edge) (Prod.ext g.src_eq g'.src_eq)
      (Prod.ext g.tgt_eq g'.tgt_eq),
    Edge.mk (X := (X ⊗ Y : SSet.{u})) (l.edge, l'.edge) (Prod.ext l.src_eq l'.src_eq)
      (Prod.ext l.tgt_eq l'.tgt_eq),
    ⟨Edge.CompStruct.mk (c.simplex, c'.simplex) (Prod.ext c.d₂ c'.d₂) (Prod.ext c.d₀ c'.d₀)
      (Prod.ext c.d₁ c'.d₁)⟩,
    ⟨Edge.CompStruct.mk (d.simplex, d'.simplex) (Prod.ext d.d₂ d'.d₂) (Prod.ext d.d₀ d'.d₀)
      (Prod.ext d.d₁ d'.d₁)⟩⟩

/-- The type of presentable infinity-categories, relative to the universe `w`: the simplicial
sets that are quasicategories and are presentable. -/
def PresentableObj : Type (u + 1) :=
  {C : SSet.{u} // ∃ _ : C.Quasicategory, IsPresentable.{w} C}

namespace PresentableObj

/-- The underlying simplicial set of a presentable infinity-category. -/
abbrev carrier (X : PresentableObj.{w, u}) : SSet.{u} :=
  X.1

instance (X : PresentableObj.{w, u}) : X.carrier.Quasicategory :=
  X.2.1

/-- The underlying simplicial set is presentable. -/
theorem isPresentable (X : PresentableObj.{w, u}) : IsPresentable.{w} X.carrier :=
  X.2.2

variable (X Y Z : PresentableObj.{w, u})

/-- The mapping space of two presentable infinity-categories: the simplices of the simplicial
set of maps all of whose edges are invertible and all of whose vertices are cocontinuous
maps. -/
noncomputable def mappingSpace : (sHom X.carrier Y.carrier).Subcomplex :=
  core (sHom X.carrier Y.carrier) ⊓ fullSubcomplex (sHom X.carrier Y.carrier)
    {v | PreservesSmallColimits.{w} ((homEquiv' X.carrier Y.carrier).symm v)}

variable {X Y Z}

/-- A composite of maps that preserve small colimits preserves small colimits. -/
theorem preservesSmallColimits_comp {A B C : SSet.{u}} {f : A ⟶ B} {g : B ⟶ C}
    (hf : PreservesSmallColimits.{w} f) (hg : PreservesSmallColimits.{w} g) :
    PreservesSmallColimits.{w} (f ≫ g) := by
  intro K hK p c hc
  obtain ⟨c₁, a₁, l₁, h₁⟩ := hf K hK p c hc
  obtain ⟨c₂, a₂, l₂, h₂⟩ := hg K hK _ c₁ h₁
  rw [MapsToColimit, ← Category.assoc]
  exact ⟨c₂, by rw [a₂, a₁]; rfl,
    by rw [l₂, l₁]; simp only [Functor.map_comp, NatTrans.comp_app]; rfl, h₂⟩

/-- The identity preserves small colimits. -/
theorem preservesSmallColimits_id (A : SSet.{u}) : PreservesSmallColimits.{w} (𝟙 A) := by
  intro K hK p c hc
  rw [MapsToColimit, Category.comp_id]
  exact ⟨c, by simp only [NatTrans.id_app, id_apply], rfl, hc⟩

/-- A map is a vertex of the mapping space exactly when it preserves small colimits. -/
theorem homEquiv'_mem_mappingSpace_iff (f : X.carrier ⟶ Y.carrier) :
    homEquiv' X.carrier Y.carrier f ∈ (mappingSpace X Y).obj (op ⦋0⦌) ↔
      PreservesSmallColimits.{w} f := by
  refine ⟨fun h => ?_, fun h => ⟨fun e => ?_, fun v => ?_⟩⟩
  · have h' := h.2 (𝟙 _)
    simpa using h'
  · have he : e = SimplexCategory.σ 0 := Subsingleton.elim _ _
    subst he
    exact isInvertibleEdge_of_edge_eq (f := Edge.id _) rfl (isInvertibleEdge_id _)
  · have hv : v = 𝟙 _ := Subsingleton.elim _ _
    subst hv
    simpa using h

/-- Composition of maps carries the mapping spaces to the mapping space. -/
theorem range_tensorHom_comp_le :
    Subcomplex.range (((mappingSpace X Y).ι ⊗ₘ (mappingSpace Y Z).ι) ≫
      sHomComp X.carrier Y.carrier Z.carrier) ≤ mappingSpace X Z := by
  rintro Δ _ ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, rfl⟩
  refine ⟨fun e => ?_, fun v => ?_⟩
  · refine isInvertibleEdge_of_edge_eq ?_ ((IsInvertibleEdge.of_prod
      (e := Edge.mk' (X := (sHom X.carrier Y.carrier ⊗ sHom Y.carrier Z.carrier : SSet.{u}))
        ((sHom X.carrier Y.carrier).map e.op a, (sHom Y.carrier Z.carrier).map e.op b))
      (isInvertibleEdge_of_edge_eq rfl (ha.1 e))
      (isInvertibleEdge_of_edge_eq rfl (hb.1 e))).map (sHomComp X.carrier Y.carrier Z.carrier))
    exact (NatTrans.naturality_apply (sHomComp X.carrier Y.carrier Z.carrier) e.op
      (show (sHom X.carrier Y.carrier ⊗ sHom Y.carrier Z.carrier : SSet.{u}).obj Δ from (a, b)))
  · change PreservesSmallColimits.{w} ((homEquiv' _ _).symm _)
    have h := NatTrans.naturality_apply (sHomComp X.carrier Y.carrier Z.carrier) v.op
      (show (sHom X.carrier Y.carrier ⊗ sHom Y.carrier Z.carrier : SSet.{u}).obj Δ from (a, b))
    have key := preservesSmallColimits_comp (ha.2 v) (hb.2 v)
    rw [← (homEquiv' X.carrier Z.carrier).symm_apply_apply
      ((homEquiv' _ _).symm _ ≫ (homEquiv' _ _).symm _), CoherentNerve.homEquiv'_comp,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply] at key
    exact h ▸ key

/-- Cocontinuous maps. -/
noncomputable instance : Category.{u} (PresentableObj.{w, u}) where
  Hom X Y := {f : X.carrier ⟶ Y.carrier // PreservesSmallColimits.{w} f}
  id _ := ⟨𝟙 _, preservesSmallColimits_id _⟩
  comp f g := ⟨f.1 ≫ g.1, preservesSmallColimits_comp f.2 g.2⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

/-- The composition of mapping spaces. -/
noncomputable def mappingComp (X Y Z : PresentableObj.{w, u}) :
    ((mappingSpace X Y : SSet.{u}) ⊗ (mappingSpace Y Z : SSet.{u})) ⟶
      (mappingSpace X Z : SSet.{u}) :=
  Subcomplex.lift (((mappingSpace X Y).ι ⊗ₘ (mappingSpace Y Z).ι) ≫
    sHomComp X.carrier Y.carrier Z.carrier) range_tensorHom_comp_le

/-- The identity vertex of a mapping space. -/
noncomputable def mappingId (X : PresentableObj.{w, u}) :
    𝟙_ SSet.{u} ⟶ (mappingSpace X X : SSet.{u}) :=
  (SSet.unitHomEquiv _).symm ⟨homEquiv' X.carrier X.carrier (𝟙 _),
    (homEquiv'_mem_mappingSpace_iff _).2 (preservesSmallColimits_id _)⟩

/-- The mapping spaces make presentable infinity-categories a simplicial category whose
underlying category is that of cocontinuous maps. -/
noncomputable instance : SimplicialCategory (PresentableObj.{w, u}) where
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
    exact Subtype.ext (CoherentNerve.homEquiv'_comp f.1 g.1)

end PresentableObj

/-- The infinity-category `PrL` of presentable infinity-categories.  Its objects are the
presentable infinity-categories, relative to the universe `w` of small simplicial sets, and its
mapping space from `C` to `D` consists of the components of the core of the infinity-category of
maps from `C` to `D` at the maps that preserve all small colimits.  It is the homotopy coherent
nerve of this simplicial category, so it lies in the infinity-category of all
infinity-categories of the size `u` as the subcategory of presentable objects and cocontinuous
maps, which is not full.

See more: standard textbooks
Convention: quasicategories in SSet.{u}, u any universe (the source's large is u = w + 1); small means w-small; presentable as in IsPresentable; a core is the simplices with invertible edges. The vertices of a mapping space are exactly the cocontinuous maps. -/
noncomputable def PrL : SSet.{u + 1} :=
  SimplicialNerve (PresentableObj.{w, u})

end InfinityCat
