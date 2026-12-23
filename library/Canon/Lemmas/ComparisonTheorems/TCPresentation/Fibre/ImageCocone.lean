/-
The images of cocones under a normal pseudofunctor.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Colimits.Universal
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.NormalFunctor

/-!
# The images of cocones under a normal pseudofunctor

Let `J : C ⟶ B` be a normal pseudofunctor of bicategories, `X` a diagram in `B`, `Y` a diagram in
`C`, and `Λ` a transformation from `X` to the image of `Y`.  If composition with the 1-cells of `Λ`
is a bijection on invertible 2-cells of `C`, then a cocone under `Y` is universal as soon as its
composite with `Λ` is universal among the cocones under `X` of this kind.

* `ComparisonTheorems.TCPresentation.Diagrams.mapCocone`: the image of a cocone.
* `ComparisonTheorems.TCPresentation.Diagrams.IsFullOn`: the condition on `Λ`.
* `ComparisonTheorems.TCPresentation.Diagrams.IsUniversalAmong`: universality among some cocones.
* `ComparisonTheorems.TCPresentation.Diagrams.IsFullOn.isUniversal`: the result.
-/

universe u v w w' v₂ w₂ w₂'

open CategoryTheory Simplicial SSet Bicategory Published2.DuskinNerve

namespace ComparisonTheorems.TCPresentation.Diagrams


section

variable {K : SSet.{u}} {B : Type v} [Bicategory.{w, w'} B] {X : Diagrams K B} {Z : B}

/-- The cocone with given 1-cells and given 2-cells. -/
def ofCells (l : ∀ x, X.as.obj x ⟶ Z)
    (c : ∀ {x y : K _⦋0⦌} (e : Edge x y), X.as.map e ≫ l y ≅ l x)
    (h : ∀ {x y z : K _⦋0⦌} {e : Edge x y} {f : Edge y z} {g : Edge x z}
      (t : Edge.CompStruct e f g), (X.as.comp t).hom ▷ l z ≫ (c g).hom =
        (α_ _ _ _).hom ≫ X.as.map e ◁ (c f).hom ≫ (c e).hom) : X ⟶ const K Z :=
  Trans.mk l (fun {x y} e => c e ≪≫ (ρ_ (l x)).symm) fun {x y z e f g} t => by
    have H : ((X.as.comp t).hom ▷ l z ≫ (c g).hom) ≫ (ρ_ (l x)).inv =
        (α_ _ _ _).hom ≫ X.as.map e ◁ ((c f).hom ≫ (ρ_ (l y)).inv) ≫ (α_ _ _ _).inv ≫
          ((c e).hom ≫ (ρ_ (l x)).inv) ▷ 𝟙 Z ≫ (α_ _ _ _).hom ≫ l x ◁ (λ_ (𝟙 Z)).hom := by
      rw [h]
      bicategory
    exact (Category.assoc _ _ _).symm.trans H

/-- The 2-cells of a cocone with given cells. -/
theorem cell_ofCells {l : ∀ x, X.as.obj x ⟶ Z}
    {c : ∀ {x y : K _⦋0⦌} (e : Edge x y), X.as.map e ≫ l y ≅ l x} {h} {x y : K _⦋0⦌}
    (e : Edge x y) : cell (ofCells l c h) e = c e := by
  ext
  exact (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (ρ_ (l x)).inv_hom_id).trans (Category.comp_id _))

/-- The 2-cells of the composite of a transformation and a cocone. -/
theorem cell_comp_cocone {Y : Diagrams K B} (σ : X ⟶ Y) (F : Y ⟶ const K Z) {x y : K _⦋0⦌}
    (e : Edge x y) : (cell (σ ≫ F) e).hom = (α_ _ _ _).inv ≫ (σ.naturality e).hom ▷ leg F y ≫
      (α_ _ _ _).hom ≫ σ.app x ◁ (cell F e).hom := by
  have key : ∀ n : Y.as.map e ≫ leg F y ≅ leg F x ≫ 𝟙 Z,
      ((α_ _ _ _).inv ≫ (σ.naturality e).hom ▷ leg F y ≫ (α_ _ _ _).hom ≫ σ.app x ◁ n.hom ≫
        (α_ _ _ _).inv) ≫ (ρ_ (σ.app x ≫ leg F x)).hom =
      (α_ _ _ _).inv ≫ (σ.naturality e).hom ▷ leg F y ≫ (α_ _ _ _).hom ≫
        σ.app x ◁ (n.hom ≫ (ρ_ (leg F x)).hom) := fun n => by
    simp
  exact key (F.naturality e)

end

section

variable {K : SSet.{u}} {B : Type v} [Bicategory.{w, w'} B] {C : Type v₂} [Bicategory.{w₂, w₂'} C]
  (J : StrictlyUnitaryPseudofunctor B C) {X : Diagrams K B} {Z : B}

/-- The image of a cocone under a normal pseudofunctor. -/
def mapCocone (F : X ⟶ const K Z) : (⟨mapDiagram J X.as⟩ : Diagrams K C) ⟶ const K (J.obj Z) :=
  ofCells (fun x => J.map (leg F x)) (fun e => (J.mapComp _ _).symm ≪≫ J.map₂Iso (cell F e))
    fun t => map_tetrahedron J (cell_comp F t)

/-- The 2-cells of the image of a cocone. -/
theorem cell_mapCocone (F : X ⟶ const K Z) {x y : K _⦋0⦌} (e : Edge x y) :
    (cell (mapCocone J F) e).hom = (J.mapComp _ _).inv ≫ J.map₂ (cell F e).hom :=
  congrArg Iso.hom (cell_ofCells e)

end

section

variable {B : Type v} [Bicategory.{w, w'} B] {C : Type v₂} [Bicategory.{w₂, w₂'} C]
  (J : StrictlyUnitaryPseudofunctor C B)

/-- A square of 2-cells under a square with an invertible 2-cell. -/
theorem whiskerLeft_map₂_eq {a b : B} {c d e : C} {m : a ⟶ b} {r : c ⟶ d} {l : a ⟶ J.obj c}
    {l' : b ⟶ J.obj d} (n : m ≫ l' ≅ l ≫ J.map r) {h h' : d ⟶ e} {g g' : c ⟶ e} {s : r ≫ h ⟶ g}
    {s' : r ≫ h' ⟶ g'} {β : h ⟶ h'} {γ : g ⟶ g'}
    (H : m ◁ l' ◁ J.map₂ β ≫ (α_ _ _ _).inv ≫ n.hom ▷ J.map h' ≫ (α_ _ _ _).hom ≫
        l ◁ ((J.mapComp r h').inv ≫ J.map₂ s') =
      ((α_ _ _ _).inv ≫ n.hom ▷ J.map h ≫ (α_ _ _ _).hom ≫
        l ◁ ((J.mapComp r h).inv ≫ J.map₂ s)) ≫ l ◁ J.map₂ γ) :
    l ◁ J.map₂ (r ◁ β ≫ s') = l ◁ J.map₂ (s ≫ γ) := by
  have key : m ◁ l' ◁ J.map₂ β ≫ (α_ _ _ _).inv ≫ n.hom ▷ J.map h' ≫ (α_ _ _ _).hom =
      (α_ _ _ _).inv ≫ n.hom ▷ J.map h ≫ (α_ _ _ _).hom ≫ l ◁ J.map r ◁ J.map₂ β := by
    rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, associator_naturality_right]
  refine (cancel_epi ((α_ _ _ _).inv ≫ n.hom ▷ J.map h ≫ (α_ _ _ _).hom ≫
    l ◁ (J.mapComp r h).inv)).1 (Eq.trans ?_ (H.trans ?_))
  · rw [reassoc_of% key]
    simp
  · simp

/-- The images of compatible 2-cells are compatible. -/
theorem map₂_cells {c d e : C} {r : c ⟶ d} {h h' : d ⟶ e} {g g' : c ⟶ e} {s : r ≫ h ⟶ g}
    {s' : r ≫ h' ⟶ g'} {β : h ⟶ h'} {γ : g ⟶ g'} (H : r ◁ β ≫ s' = s ≫ γ) :
    J.map r ◁ J.map₂ β ≫ (J.mapComp r h').inv ≫ J.map₂ s' =
      ((J.mapComp r h).inv ≫ J.map₂ s) ≫ J.map₂ γ := by
  refine Eq.trans ?_ ((congrArg (fun α => (J.mapComp r h).inv ≫ J.map₂ α) H).trans ?_) <;> simp

/-- The images of composite 2-cells are composites. -/
theorem map₂_cell_comp {c d e e' : C} {r : c ⟶ d} {h : d ⟶ e} {g : c ⟶ e} (s : r ≫ h ⟶ g)
    (f : e ⟶ e') :
    J.map r ◁ (J.mapComp h f).hom ≫ (α_ _ _ _).inv ≫ ((J.mapComp r h).inv ≫ J.map₂ s) ▷ J.map f =
      ((J.mapComp r (h ≫ f)).inv ≫ J.map₂ ((α_ _ _ _).inv ≫ s ▷ f)) ≫ (J.mapComp g f).hom := by
  have key : J.map₂ (α_ r h f).inv = (J.mapComp r (h ≫ f)).hom ≫ J.map r ◁ (J.mapComp h f).hom ≫
      (α_ _ _ _).inv ≫ (J.mapComp r h).inv ▷ J.map f ≫ (J.mapComp (r ≫ h) f).inv := by
    rw [← cancel_mono (J.map₂ (α_ r h f).hom), ← J.map₂_comp]
    simp
  simp [key]

/-- The comparison of two composites with a 1-cell is natural in this 1-cell. -/
theorem mapComp_whiskerRight_naturality {a : B} {c d e : C} {l : a ⟶ J.obj c} {f : c ⟶ d}
    {k : a ⟶ J.obj d} (t : l ≫ J.map f ⟶ k) {g g' : d ⟶ e} (τ : g ⟶ g') :
    (l ◁ (J.mapComp f g).hom ≫ (α_ _ _ _).inv ≫ t ▷ J.map g) ≫ k ◁ J.map₂ τ =
      l ◁ J.map₂ (f ◁ τ) ≫ l ◁ (J.mapComp f g').hom ≫ (α_ _ _ _).inv ≫ t ▷ J.map g' := by
  rw [Category.assoc, Category.assoc, ← whisker_exchange, ← associator_inv_naturality_right_assoc]
  simp

end

section

variable {K : SSet.{u}} {B : Type v} [Bicategory.{w, w'} B] {C : Type v₂} [Bicategory.{w₂, w₂'} C]
  {J : StrictlyUnitaryPseudofunctor C B} {X : Diagrams K B} {Y : Diagrams K C}
  (Λ : X ⟶ (⟨mapDiagram J Y.as⟩ : Diagrams K B))

/-- Composition with the 1-cells of a transformation to the image of a diagram is bijective on the
invertible 2-cells of the source of the pseudofunctor. -/
def IsFullOn : Prop :=
  ∀ (x : K _⦋0⦌) {W : C} (g g' : Y.as.obj x ⟶ W),
    Function.Bijective fun θ : g ≅ g' => whiskerLeftIso (Λ.app x) (J.map₂Iso θ)

variable {Λ}

/-- Composition with the 1-cells is injective. -/
theorem IsFullOn.hom_ext (h : IsFullOn Λ) {x : K _⦋0⦌} {W : C} {g g' : Y.as.obj x ⟶ W}
    {θ θ' : g ≅ g'} (H : Λ.app x ◁ J.map₂ θ.hom = Λ.app x ◁ J.map₂ θ'.hom) : θ = θ' :=
  (h x g g').1 (Iso.ext H)

/-- Isomorphisms of the composites of two cocones with the transformation come from isomorphisms of
the cocones. -/
theorem IsFullOn.exists_iso (h : IsFullOn Λ) {W : C} {H H' : Y ⟶ const K W}
    (α : Λ ≫ mapCocone J H ≅ Λ ≫ mapCocone J H') :
    ∃ β : H ≅ H', ∀ x, Λ.app x ◁ J.map₂ (β.hom.app x) = α.hom.app x := by
  choose β hβ using fun x => (h x (leg H x) (leg H' x)).2 (isoApp α x)
  have hβ : ∀ x, Λ.app x ◁ J.map₂ (β x).hom = α.hom.app x := fun x => congrArg Iso.hom (hβ x)
  refine ⟨isoMk β (cellMod (F := H) (G := H') (fun x => (β x).hom)
    fun {x y} e => ?_).naturality, hβ⟩
  suffices H : whiskerLeftIso (Y.as.map e) (β y) ≪≫ cell H' e = cell H e ≪≫ β x from
    congrArg Iso.hom H
  refine h.hom_ext (whiskerLeft_map₂_eq J (Λ.naturality e) ?_)
  have c := comm α.hom e
  rw [cell_comp_cocone, cell_comp_cocone, cell_mapCocone, cell_mapCocone, ← hβ, ← hβ] at c
  exact c

/-- The image of an isomorphism of cocones under a normal pseudofunctor. -/
def mapCoconeIso (J : StrictlyUnitaryPseudofunctor C B) {Z : C} {F G : Y ⟶ const K Z} (ψ : F ≅ G) :
    mapCocone J F ≅ mapCocone J G :=
  isoMk (fun x => J.map₂Iso (isoApp ψ x)) (cellMod (F := mapCocone J F) (G := mapCocone J G)
    (fun x => J.map₂ (ψ.hom.app x)) fun {x y} e => by
      rw [cell_mapCocone, cell_mapCocone]
      exact map₂_cells J (comm ψ.hom e)).naturality

/-- The image of the composite of a cocone and a 1-cell. -/
def mapCoconeComp (J : StrictlyUnitaryPseudofunctor C B) {Z W : C} (F : Y ⟶ const K Z) (g : Z ⟶ W) :
    mapCocone J (F ≫ constMap K g) ≅ mapCocone J F ≫ constMap K (J.map g) :=
  isoMk (fun x => J.mapComp (leg F x) g) (cellMod (F := mapCocone J (F ≫ constMap K g))
    (G := mapCocone J F ≫ constMap K (J.map g)) (fun x => (J.mapComp (leg F x) g).hom)
    fun {x y} e => by
      rw [cell_comp_constMap, cell_mapCocone, cell_mapCocone, cell_comp_constMap]
      exact map₂_cell_comp J (cell F e).hom g).naturality

variable (J) in
/-- The cocone `F` whose vertex is in the image of `J` is universal among the cocones with vertex in
the image whose 1-cells have the property `P`. -/
structure IsUniversalAmong (P : ∀ (x : K _⦋0⦌) {W : C}, (X.as.obj x ⟶ J.obj W) → Prop) {Z : C}
    (F : X ⟶ const K (J.obj Z)) : Prop where
  /-- Every such cocone factors through `F`. -/
  exists_iso {W : C} (G : X ⟶ const K (J.obj W)) : (∀ x, P x (leg G x)) →
    ∃ g : Z ⟶ W, Nonempty (F ≫ constMap K (J.map g) ≅ G)
  /-- The invertible 2-cells between 1-cells out of the vertex are the isomorphisms of the
  composites. -/
  bijective {W : C} (g g' : Z ⟶ W) : Function.Bijective fun θ : g ≅ g' =>
    whiskerLeftIso F ((constPseudofunctor K B).map₂Iso (J.map₂Iso θ))

/-- **Universality in the source of the pseudofunctor.** A cocone is universal if its composite with
a transformation as above is universal among the cocones with the property `P`, and the composites
of the 1-cells of the transformation have this property. -/
theorem IsFullOn.isUniversal (h : IsFullOn Λ)
    {P : ∀ (x : K _⦋0⦌) {W : C}, (X.as.obj x ⟶ J.obj W) → Prop}
    (hP : ∀ (x : K _⦋0⦌) {W : C} (g : Y.as.obj x ⟶ W), P x (Λ.app x ≫ J.map g)) {Z : C}
    {F : X ⟶ const K (J.obj Z)} (hF : IsUniversalAmong J P F) {F' : Y ⟶ const K Z}
    (θ : Λ ≫ mapCocone J F' ≅ F) : IsUniversal F' := by
  let ω {W : C} (g : Z ⟶ W) : Λ ≫ mapCocone J (F' ≫ constMap K g) ≅ F ≫ constMap K (J.map g) :=
    whiskerLeftIso Λ (mapCoconeComp J F' g) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso θ (constMap K (J.map g))
  have hω {W : C} {g g' : Z ⟶ W} (τ : g ⟶ g') (x : K _⦋0⦌) : (ω g).hom.app x ≫ leg F x ◁ J.map₂ τ =
      Λ.app x ◁ J.map₂ (leg F' x ◁ τ) ≫ (ω g').hom.app x :=
    mapComp_whiskerRight_naturality J (θ.hom.app x) τ
  refine ⟨fun {W} G => ?_, fun {W} g g' => ⟨fun τ τ' H => ?_, fun ψ => ?_⟩⟩
  · obtain ⟨g, ⟨β⟩⟩ := hF.exists_iso (Λ ≫ mapCocone J G) fun x => hP x (leg G x)
    obtain ⟨γ, -⟩ := h.exists_iso (ω g ≪≫ β)
    exact ⟨g, ⟨γ⟩⟩
  · refine (hF.bijective g g').1 (Iso.ext (modification_ext fun x => ?_))
    have H : leg F' x ◁ τ.hom = leg F' x ◁ τ'.hom := congrArg (fun α => α.hom.app x) H
    refine (cancel_epi (isoApp (ω g) x).hom).1 ((hω τ.hom x).trans (Eq.trans ?_ (hω τ'.hom x).symm))
    rw [H]
  · obtain ⟨τ, hτ⟩ := (hF.bijective g g').2
      ((ω g).symm ≪≫ whiskerLeftIso Λ (mapCoconeIso J ψ) ≪≫ ω g')
    refine ⟨τ, Iso.ext (modification_ext fun x => ?_)⟩
    have H : leg F x ◁ J.map₂ τ.hom = (isoApp (ω g) x).inv ≫ Λ.app x ◁ J.map₂ (ψ.hom.app x) ≫
        (isoApp (ω g') x).hom := congrArg (fun α => α.hom.app x) hτ
    refine congrArg Iso.hom (h.hom_ext (θ := whiskerLeftIso (leg F' x) τ) (θ' := isoApp ψ x)
      ((cancel_mono (isoApp (ω g') x).hom).1 ?_))
    exact (hω τ.hom x).symm.trans ((congrArg ((isoApp (ω g) x).hom ≫ ·) H).trans
      ((isoApp (ω g) x).hom_inv_id_assoc _))

end

end ComparisonTheorems.TCPresentation.Diagrams
