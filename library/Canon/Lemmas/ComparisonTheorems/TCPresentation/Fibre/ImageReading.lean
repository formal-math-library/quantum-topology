/-
The readings of the images of cocones under a normal pseudofunctor.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Compatible.Homotopies
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Fibre.ImageCocone

/-!
# The readings of the images of cocones

A cocone in the Duskin nerve of a bicategory `C` that is read as a cocone `F` in `C` is sent by the
map of a normal pseudofunctor to a cocone that is read as the image of `F`.

* `ComparisonTheorems.TCPresentation.IsReadAs.mapCocone`
-/

universe u v w w' v₂ w₂ w₂'

open CategoryTheory Simplicial SSet Bicategory Published2.DuskinNerve

namespace ComparisonTheorems.TCPresentation.Diagrams

section

variable {B : Type v} [Bicategory.{w, w'} B] {C : Type v₂} [Bicategory.{w₂, w₂'} C]
  (J : StrictlyUnitaryPseudofunctor C B)

/-- A normal pseudofunctor keeps the equation of a transformation on a triangle. -/
theorem map_naturality_comp {x y z x' y' z' : C} {e : x ⟶ y} {f : y ⟶ z} {g : x ⟶ z} {e' : x' ⟶ y'}
    {f' : y' ⟶ z'} {g' : x' ⟶ z'} {s₀ : x ⟶ x'} {s₁ : y ⟶ y'} {s₂ : z ⟶ z'} {t : e ≫ f ⟶ g}
    {t' : e' ≫ f' ⟶ g'} {ne : e ≫ s₁ ⟶ s₀ ≫ e'} {nf : f ≫ s₂ ⟶ s₁ ≫ f'} {ng : g ≫ s₂ ⟶ s₀ ≫ g'}
    (h : t ▷ s₂ ≫ ng = (α_ _ _ _).hom ≫ e ◁ nf ≫ (α_ _ _ _).inv ≫ ne ▷ f' ≫ (α_ _ _ _).hom ≫
      s₀ ◁ t') :
    ((J.mapComp e f).inv ≫ J.map₂ t) ▷ J.map s₂ ≫
        (J.mapComp g s₂).inv ≫ J.map₂ ng ≫ (J.mapComp s₀ g').hom =
      (α_ _ _ _).hom ≫ J.map e ◁ ((J.mapComp f s₂).inv ≫ J.map₂ nf ≫ (J.mapComp s₁ f').hom) ≫
        (α_ _ _ _).inv ≫ ((J.mapComp e s₁).inv ≫ J.map₂ ne ≫ (J.mapComp s₀ e').hom) ▷ J.map f' ≫
          (α_ _ _ _).hom ≫ J.map s₀ ◁ ((J.mapComp e' f').inv ≫ J.map₂ t') := by
  have key {a b c d : C} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
      J.map₂ (α_ f g h).inv = (J.mapComp f (g ≫ h)).hom ≫ J.map f ◁ (J.mapComp g h).hom ≫
        (α_ _ _ _).inv ≫ (J.mapComp f g).inv ▷ J.map h ≫ (J.mapComp (f ≫ g) h).inv := by
    rw [← cancel_mono (J.map₂ (α_ f g h).hom), ← J.map₂_comp]
    simp
  have h' := congrArg (fun α => α ≫ (J.mapComp s₀ g').hom) (congrArg J.map₂ h)
  simp only [PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_right,
    Pseudofunctor.map₂_associator, key, Pseudofunctor.map₂_whisker_left,
    Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id, cancel_epi] at h'
  simp [h']

end

section

open MonoidalCategoryStruct (tensorObj)

variable {K L : SSet.{u}} {B : Type v} [Bicategory.{w, w'} B] {C : Type v₂} [Bicategory.{w₂, w₂'} C]
  (J : StrictlyUnitaryPseudofunctor C B)

/-- The image of a transformation of diagrams under a normal pseudofunctor. -/
def imageTrans {X Y : Diagrams K C} (σ : X ⟶ Y) :
    (⟨mapDiagram J X.as⟩ : Diagrams K B) ⟶ ⟨mapDiagram J Y.as⟩ :=
  Trans.mk (fun x => J.map (σ.app x))
    (fun e => (J.mapComp _ _).symm ≪≫ J.map₂Iso (σ.naturality e) ≪≫ J.mapComp _ _)
    fun t => map_naturality_comp J (σ.naturality_comp t)

/-- The transformation on an edge of the image of a diagram on a product. -/
theorem curryMap_mapDiagram (S : Diagram (tensorObj K L) C) {a b : L _⦋0⦌} (s : Edge a b) :
    Curry.map (mapDiagram J S) s = imageTrans J (Curry.map S s) := by
  have key {x y y' z : C} {e : x ⟶ y} {f : y ⟶ z} {e' : x ⟶ y'} {f' : y' ⟶ z} {g : x ⟶ z}
      (s : e ≫ f ≅ g) (t : e' ≫ f' ≅ g) :
      ((J.mapComp e f).symm ≪≫ J.map₂Iso s) ≪≫ ((J.mapComp e' f').symm ≪≫ J.map₂Iso t).symm =
        (J.mapComp e f).symm ≪≫ J.map₂Iso (s ≪≫ t.symm) ≪≫ J.mapComp e' f' := by
    ext
    change ((J.mapComp e f).inv ≫ J.map₂ s.hom) ≫ J.map₂ t.inv ≫ (J.mapComp e' f').hom =
      (J.mapComp e f).inv ≫ J.map₂ (s.hom ≫ t.inv) ≫ (J.mapComp e' f').hom
    simp
  exact eq_of_heq (trans_heq rfl rfl (fun _ => .rfl) fun e => heq_of_eq (key _ _))

/-- The image of a constant diagram is constant. -/
theorem mapDiagram_const (Z : C) :
    (⟨mapDiagram J (const K Z).as⟩ : Diagrams K B) = const K (J.obj Z) := by
  have key {i : J.obj Z ⟶ J.obj Z} (hi : i = 𝟙 _) {α : i ≫ i ≅ i}
      (hα : α.hom = eqToHom (by rw [hi]) ≫ (λ_ i).hom) : α ≍ λ_ (𝟙 (J.obj Z)) := by
    subst hi
    exact heq_of_eq (Iso.ext (hα.trans (Category.id_comp _)))
  refine congrArg Diagrams.mk (Diagram.ext_heq (fun _ => rfl) (fun _ => heq_of_eq (J.map_id Z))
    fun t => key (J.map_id Z) ?_)
  exact (congrArg (fun α => (J.mapComp _ _).inv ≫ J.map₂ α) (Category.id_comp _).symm).trans
    (mapComp_inv_map₂_leftUnitor J rfl (𝟙 Z) rfl (by rw [J.map_id]))

/-- The image of a cocone as a transformation. -/
theorem imageTrans_heq {Y : Diagrams K C} {Z : C} (F : Y ⟶ const K Z) :
    imageTrans J F ≍ mapCocone J F := by
  refine trans_heq rfl (mapDiagram_const J Z) (fun _ => .rfl) fun {x y} e => ?_
  have key {x y : C} {f : x ⟶ y} {g : x ⟶ Z} {h : y ⟶ Z} (n : f ≫ h ≅ g ≫ 𝟙 Z)
      (H : J.map g ≫ 𝟙 (J.obj Z) = J.map g ≫ J.map (𝟙 Z)) :
      (J.mapComp f h).inv ≫ J.map₂ n.hom ≫ (J.mapComp g (𝟙 Z)).hom =
        eqToHom rfl ≫ (((J.mapComp f h).inv ≫ J.map₂ (n.hom ≫ (ρ_ g).hom)) ≫
          (ρ_ (J.map g)).inv) ≫ eqToHom H := by
    simp [J.mapId_eq_eqToIso]
  have h : J.map (leg F x) ≫ 𝟙 (J.obj Z) = J.map (leg F x) ≫ J.map (𝟙 Z) := by rw [J.map_id]
  exact iso_heq_of_hom_eq rfl h.symm (key (F.naturality e) h)

end

end ComparisonTheorems.TCPresentation.Diagrams

namespace ComparisonTheorems.TCPresentation

open MonoidalCategory CartesianMonoidalCategory InfinityCat Diagrams

variable {B C : Type (v + 1)} [Bicategory.{v, v} B] [Bicategory.{v, v} C]
  (J : StrictlyUnitaryPseudofunctor C B)

/-- The diagram of a map to the Duskin nerve composed with a normal pseudofunctor. -/
theorem homEquiv_symm_comp_duskinMap {K : SSet.{v + 1}} (c : K ⟶ duskinNerve C) :
    Diagram.homEquiv.symm (c ≫ duskinMap J) = mapDiagram J (Diagram.homEquiv.symm c) := by
  obtain ⟨S, rfl⟩ := Diagram.homEquiv.surjective c
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_eq]
  rfl

/-- The image of a cocone that is read from a map is read from the image of the map. -/
theorem IsReadAs.mapCocone {K : SSet.{v + 1}} {Y : Diagrams K C} {Z : C} {F : Y ⟶ const K Z}
    {c : K ⊗ Δ[1] ⟶ duskinNerve C} (hc : IsReadAs c F) :
    IsReadAs (c ≫ duskinMap J) (mapCocone J F) := by
  have key {X Y X' Y' : Diagrams K C} (hX : X = X') (hY : Y = Y') {σ : X ⟶ Y} {σ' : X' ⟶ Y'}
      (H : σ ≍ σ') : imageTrans J σ ≍ imageTrans J σ' := by
    subst hX hY H
    rfl
  obtain ⟨h₀, h₁, H⟩ := heq_of_cellEdge_eq
    ((cellEdge_map.{v + 1, v + 1, v + 1} (curry (Diagram.homEquiv.symm c))).trans hc)
  refine (congrArg curry (homEquiv_symm_comp_duskinMap J c)).trans
    ((cellEdge_map.{v + 1, v + 1, v + 1} _).symm.trans ?_)
  refine cellEdge_congr (congrArg (fun X : Diagrams K C => Diagrams.mk (mapDiagram J X.as)) h₀)
    ((congrArg (fun X : Diagrams K C => Diagrams.mk (mapDiagram J X.as)) h₁).trans
      (mapDiagram_const J Z)) ?_
  exact (heq_of_eq (curryMap_mapDiagram J (Diagram.homEquiv.symm c) edge₁)).trans
    ((key h₀ h₁ H).trans (imageTrans_heq J F))

end ComparisonTheorems.TCPresentation
