import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.LevelStringOps
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.Product
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.Transformation
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Points.Arrows

/-!
# The diagrams in `Rex_k` of level diagrams and of their morphisms

A simplicial set over the nerve of the category of places gives, for every level diagram, a diagram
of finite families of finitely cocomplete categories.  Morphisms of level diagrams give
transformations of these diagrams, and icons give modifications.

## Main definitions

* `ComparisonTheorems.TCPresentation.Points.levelDiagram`: the diagram of a level diagram.
* `ComparisonTheorems.TCPresentation.Points.levelTrans`: the transformation of a morphism of level
  diagrams, as a functor.
-/

universe w u

noncomputable section

open CategoryTheory Bicategory Simplicial SSet Canon Published2.DuskinNerve

namespace ComparisonTheorems.TCPresentation.Points

section

/-- An equation with identities. -/
theorem map_id_comp_comp_id {C D : Type*} [Category C] [Category D] (F : C ⥤ D) (X : C) {Y : D}
    (f : F.obj X ⟶ Y) : (F.map (𝟙 X) ≫ f) ≫ 𝟙 Y = 𝟙 (F.obj X) ≫ f := by
  simp

/-- An equation with identities. -/
theorem comp_id_comp_id {C : Type*} [Category C] {X Y : C} (f : X ⟶ Y) :
    (f ≫ 𝟙 Y) ≫ 𝟙 Y = 𝟙 X ≫ f := by
  simp

variable {B : Type*} [Bicategory B] {x y z y' : B}

/-- 2-cells that are compatible with the triangles of two squares are compatible with the
squares. -/
theorem square_naturality {f f' : x ⟶ y} {g : y ⟶ z} {h h' : x ⟶ z} {e : x ⟶ y'} {d d' : y' ⟶ z}
    {α : f ⟶ f'} {β : g ⟶ g} {γ : e ⟶ e} {δ : d ⟶ d'} {η : h ⟶ h'} {A : e ≫ d ≅ h}
    {A' : e ≫ d' ≅ h'} {C : f ≫ g ≅ h} {C' : f' ≫ g ≅ h'} (hγ : γ = 𝟙 e) (hβ : β = 𝟙 g)
    (H : (γ ▷ d ≫ e ◁ δ) ≫ A'.hom = A.hom ≫ η) (H' : (α ▷ g ≫ f' ◁ β) ≫ C'.hom = C.hom ≫ η) :
    e ◁ δ ≫ (A' ≪≫ C'.symm).hom = (A ≪≫ C.symm).hom ≫ α ▷ g := by
  subst hγ hβ
  rw [id_whiskerRight, Category.id_comp] at H
  rw [whiskerLeft_id, Category.comp_id] at H'
  rw [← cancel_mono C'.hom]
  simp [reassoc_of% H, H']

end

variable {k : Type w} [Field k] {m a : ℕ} {K : SSet.{u}} (P : K ⟶ nerve (Place.{u} m a))

/-- The place of a vertex. -/
abbrev placeAt (s : K _⦋0⦌) : Place.{u} m a :=
  nerveEquiv (P.app _ s)

/-- The morphism of places of an edge. -/
abbrev placeHom {s t : K _⦋0⦌} (e : Edge s t) : placeAt P s ⟶ placeAt P t :=
  nerve.homEquiv (e.map P)

/-- The morphism of places of a degenerate edge is the identity. -/
theorem placeHom_id (s : K _⦋0⦌) : placeHom P (.id s) = 𝟙 (placeAt P s) := by
  rw [placeHom, Edge.map_id]
  exact nerve.homEquiv_id _

/-- The morphisms of places of the edges of a triangle are composed. -/
theorem placeHom_comp {s t r : K _⦋0⦌} {e : Edge s t} {f : Edge t r} {g : Edge s r}
    (T : Edge.CompStruct e f g) : placeHom P e ≫ placeHom P f = placeHom P g :=
  nerve.homEquiv_comp (T.map P)

/-- The diagram of the families of categories of a level diagram at places. -/
def levelDiagram (L : LevelData k m (Fin (a + 1))) : Diagrams K (RexOp.{w} k) where
  as :=
    { obj := fun s => (placeAt P s).family L
      map := fun e => Place.arrow (LevelHom.id L) (placeHom P e)
      comp := fun t => Place.arrowComp (LevelHom.idCompIso (LevelHom.id L)) (placeHom_comp P t)
      map_id := fun s => Place.arrow_of_eq_id rfl (placeHom_id P s)
      comp_idComp := fun {x _} _ => Place.arrowComp_id_left rfl _
        (fun _ _ _ _ _ => Category.comp_id _) _ (placeHom_id P x) _
      comp_compId := fun {_ y} _ => Place.arrowComp_id_right rfl _
        (fun _ _ _ _ _ => Category.comp_id _) _ (placeHom_id P y) _
      comp_assoc := fun _ _ _ _ _ _ _ _ _ => Place.arrowComp_assoc _ _ _ _
        (by intros; rfl) _ _ _ _ }

variable {L L' : LevelData k m (Fin (a + 1))}

/-- The 2-cell of a morphism of level diagrams and a morphism of places. -/
def levelSquare (G : LevelHom L L') {p q : Place.{u} m a} (u : p ⟶ q) :
    Place.arrow (LevelHom.id L) u ≫ Place.arrow G (𝟙 q) ≅
      Place.arrow G (𝟙 p) ≫ Place.arrow (LevelHom.id L') u :=
  Place.arrowComp (LevelHom.idCompIso G) (Category.comp_id u) ≪≫
    (Place.arrowComp (LevelHom.compIdIso G) (Category.id_comp u)).symm

/-- The 2-cells of morphisms of level diagrams are natural for icons. -/
theorem levelSquare_naturality {G G' : LevelHom L L'} (η : G ⟶ G') {p q : Place.{u} m a}
    (u : p ⟶ q) :
    Place.arrow (LevelHom.id L) u ◁ (Place.arrows (𝟙 q)).map η ≫ (levelSquare G' u).hom =
      (levelSquare G u).hom ≫ (Place.arrows (𝟙 p)).map η ▷ Place.arrow (LevelHom.id L') u :=
  square_naturality ((Place.arrows u).map_id _) ((Place.arrows u).map_id _)
    (Place.arrowComp_naturality _ _ (𝟙 _) η η (fun _ _ _ _ _ => map_id_comp_comp_id _ _ _) _)
    (Place.arrowComp_naturality _ _ η (𝟙 _) η (fun _ _ _ _ _ => comp_id_comp_id _) _)

variable (L L') in
/-- The transformation of diagrams of a morphism of level diagrams. -/
def levelTrans : LevelHom L L' ⥤ (levelDiagram P L ⟶ levelDiagram P L') where
  obj G := Diagrams.Trans.mk (fun s => Place.arrow G (𝟙 (placeAt P s)))
    (fun e => levelSquare G (placeHom P e)) fun t => naturality_comp_of_faces
      (Place.arrowComp_assoc _ _ _ (LevelHom.idCompIso G)
        (by intros; exact congrArg (· ≫ 𝟙 _) (CategoryTheory.Functor.map_id _ _)) _ _ _
          (placeHom_comp P t))
      (Place.arrowComp_assoc _ (LevelHom.compIdIso G) _ _ (by intros; rfl) _
        (placeHom_comp P t) _ _)
      (Place.arrowComp_assoc _ _ _ _ (by intros; rfl) _ _ _ _)
  map η := Diagrams.Modification.mk (fun s => (Place.arrows (𝟙 (placeAt P s))).map η)
    fun e => levelSquare_naturality η (placeHom P e)
  map_id G := Diagrams.modification_ext fun s => (Place.arrows (𝟙 (placeAt P s))).map_id G
  map_comp η θ := Diagrams.modification_ext fun s =>
    (Place.arrows (𝟙 (placeAt P s))).map_comp η θ

end ComparisonTheorems.TCPresentation.Points
