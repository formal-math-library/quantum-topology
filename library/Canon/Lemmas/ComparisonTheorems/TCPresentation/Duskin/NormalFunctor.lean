/-
The map of Duskin nerves given by a normal pseudofunctor.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Colimits.PseudofunctorArrow
import Mathlib.CategoryTheory.Bicategory.Functor.StrictlyUnitary

/-!
# Normal pseudofunctors and Duskin nerves

A pseudofunctor that keeps identities is called normal.  It sends diagrams to diagrams, so that it
gives a map of Duskin nerves.

* `ComparisonTheorems.TCPresentation.duskinMap`: the map of Duskin nerves.
* `ComparisonTheorems.TCPresentation.isOnCells_duskinMap`: it acts on cells as the pseudofunctor does.
-/

universe u v w w' v₂ w₂ w₂'

open CategoryTheory Simplicial SSet Bicategory Published2.DuskinNerve

namespace ComparisonTheorems.TCPresentation

section

variable {K : SSet.{u}} {B : Type v} [Bicategory.{w, w'} B] {C : Type v₂} [Bicategory.{w₂, w₂'} C]
  (F : StrictlyUnitaryPseudofunctor B C)

/-- The comparison of a normal pseudofunctor at an identity on the left. -/
theorem mapComp_inv_map₂_leftUnitor {x y : B} {i : x ⟶ x} (hi : i = 𝟙 x) (f : x ⟶ y)
    (h : i ≫ f = 𝟙 x ≫ f) (h' : F.map i ≫ F.map f = 𝟙 (F.obj x) ≫ F.map f) :
    (F.mapComp i f).inv ≫ F.map₂ (eqToHom h ≫ (λ_ f).hom) = eqToHom h' ≫ (λ_ (F.map f)).hom := by
  subst hi
  simp [F.mapId_eq_eqToIso]

/-- The comparison of a normal pseudofunctor at an identity on the right. -/
theorem mapComp_inv_map₂_rightUnitor {x y : B} {i : y ⟶ y} (hi : i = 𝟙 y) (f : x ⟶ y)
    (h : f ≫ i = f ≫ 𝟙 y) (h' : F.map f ≫ F.map i = F.map f ≫ 𝟙 (F.obj y)) :
    (F.mapComp f i).inv ≫ F.map₂ (eqToHom h ≫ (ρ_ f).hom) = eqToHom h' ≫ (ρ_ (F.map f)).hom := by
  subst hi
  simp [F.mapId_eq_eqToIso]

/-- A normal pseudofunctor keeps the equation of a tetrahedron. -/
theorem map_tetrahedron {a b c d : B} {ab : a ⟶ b} {bc : b ⟶ c} {cd : c ⟶ d} {ac : a ⟶ c}
    {bd : b ⟶ d} {ad : a ⟶ d} {t₀ : bc ≫ cd ⟶ bd} {t₁ : ac ≫ cd ⟶ ad} {t₂ : ab ≫ bd ⟶ ad}
    {t₃ : ab ≫ bc ⟶ ac} (h : t₃ ▷ cd ≫ t₁ = (α_ ab bc cd).hom ≫ ab ◁ t₀ ≫ t₂) :
    ((F.mapComp ab bc).inv ≫ F.map₂ t₃) ▷ F.map cd ≫ (F.mapComp ac cd).inv ≫ F.map₂ t₁ =
      (α_ (F.map ab) (F.map bc) (F.map cd)).hom ≫
        F.map ab ◁ ((F.mapComp bc cd).inv ≫ F.map₂ t₀) ≫ (F.mapComp ab bd).inv ≫ F.map₂ t₂ := by
  have h' := congrArg F.map₂ h
  simp only [PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_right,
    Pseudofunctor.map₂_associator, Pseudofunctor.map₂_whisker_left, Category.assoc,
    Iso.inv_hom_id_assoc, cancel_epi] at h'
  simp [h']

/-- The image of a diagram under a normal pseudofunctor. -/
def mapDiagram (X : Diagram K B) : Diagram K C where
  obj x := F.obj (X.obj x)
  map e := F.map (X.map e)
  comp t := (F.mapComp _ _).symm ≪≫ F.map₂Iso (X.comp t)
  map_id x := (congrArg F.map (X.map_id x)).trans (F.map_id _)
  comp_idComp e := (congrArg (fun α => _ ≫ F.map₂ α) (X.comp_idComp e)).trans
    (mapComp_inv_map₂_leftUnitor F (X.map_id _) _ _ _)
  comp_compId e := (congrArg (fun α => _ ≫ F.map₂ α) (X.comp_compId e)).trans
    (mapComp_inv_map₂_rightUnitor F (X.map_id _) _ _ _)
  comp_assoc t₀ t₁ t₂ t₃ s h₀ h₁ h₂ h₃ := map_tetrahedron F (X.comp_assoc t₀ t₁ t₂ t₃ s h₀ h₁ h₂ h₃)

end

variable {B C : Type v} [Bicategory.{w, w'} B] [Bicategory.{w, w'} C]
  (F : StrictlyUnitaryPseudofunctor B C) {x y z : B}

/-- The map of Duskin nerves given by a normal pseudofunctor. -/
def duskinMap : duskinNerve B ⟶ duskinNerve C where
  app _ := ↾mapDiagram F

/-- The map of a normal pseudofunctor on vertices. -/
theorem duskinMap_cellVertex (x : B) :
    (duskinMap F).app _ (cellVertex x) = cellVertex (F.obj x) :=
  vertex_ext rfl

/-- The map of a normal pseudofunctor on edges. -/
theorem duskinMap_cellEdge (f : x ⟶ y) :
    (duskinMap F).app _ (cellEdge f) = cellEdge (F.map f) := by
  refine ext_of_lt (fun i => ?_) (fun {i j} h h' => ?_) fun {i j l} _ _ h h' => by omega
  · fin_cases i <;> rfl
  · obtain ⟨rfl, rfl⟩ := eq_zero_one_of_lt h'
    rfl

/-- The map of a normal pseudofunctor on triangles. -/
theorem duskinMap_cellTriangle {f : x ⟶ y} {g : y ⟶ z} {h : x ⟶ z} (θ : f ≫ g ≅ h) :
    (duskinMap F).app _ (cellTriangle θ) =
      cellTriangle ((F.mapComp f g).symm ≪≫ F.map₂Iso θ) := by
  refine ext_of_lt (fun i => ?_) (fun {i j} h h' => ?_) fun {i j l} h₁ h₂ h h' => ?_
  · fin_cases i <;> rfl
  · fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h' (by decide)
  · fin_cases i <;> fin_cases j <;> fin_cases l <;>
      first | rfl | exact absurd (And.intro h h') (by decide)

/-- The map of a normal pseudofunctor acts on cells as the pseudofunctor does. -/
theorem isOnCells_duskinMap : IsOnCells F.toPseudofunctor fun _ => (duskinMap F).app _ :=
  ⟨duskinMap_cellVertex F, duskinMap_cellEdge F, duskinMap_cellTriangle F⟩

end ComparisonTheorems.TCPresentation
