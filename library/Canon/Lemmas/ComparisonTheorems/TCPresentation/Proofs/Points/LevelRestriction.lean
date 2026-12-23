import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Points.StringCurry
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Points.StringBase

/-!
# Restrictions of the diagrams of level diagrams

A map of colours and a monotone map `[a'] → [a]` restrict level diagrams, and carry the places of
the source to those of the target. The diagram of a restriction at a map `P` to the nerve of the
places is the diagram of the level diagram at the places to which `P` is carried. The same holds for
the transformations of the morphisms of level diagrams.

## Main results

* `levelDiagram_pullback`: the diagram of a restriction.
* `pullbackFunctor_comp_levelTransBase`: the transformation of the restriction of a morphism.
-/

universe w u

noncomputable section

open CategoryTheory Bicategory Simplicial SSet Canon Published2.DuskinNerve

namespace ComparisonTheorems.TCPresentation.Points

variable {k : Type w} [Field k] {m a m' a' : ℕ} {K : SSet.{u}} (P : K ⟶ nerve (Place.{u} m' a'))
  (φ₀ : ColourMap m' m) (f₀ : Fin (a' + 1) →o Fin (a + 1)) {L M O : LevelData k m (Fin (a + 1))}

/-- Equal squares of equal triangles. -/
theorem square_heq {B : Type*} [Bicategory B] {x y z t x' y' z' t' : B} (hx : x = x') (hy : y = y')
    (hz : z = z') (ht : t = t') {f : x ⟶ y} {f' : x' ⟶ y'} {g : y ⟶ z} {g' : y' ⟶ z'} {e : x ⟶ t}
    {e' : x' ⟶ t'} {d : t ⟶ z} {d' : t' ⟶ z'} {h : x ⟶ z} {h' : x' ⟶ z'} (hf : f ≍ f')
    (hg : g ≍ g') (he : e ≍ e') (hd : d ≍ d') (hh : h ≍ h') {A : f ≫ g ≅ h} {A' : f' ≫ g' ≅ h'}
    {D : e ≫ d ≅ h} {D' : e' ≫ d' ≅ h'} (hA : A ≍ A') (hD : D ≍ D') :
    A ≪≫ D.symm ≍ A' ≪≫ D'.symm := by
  subst hx hy hz ht hf hg he hd hh hA hD
  rfl

/-- Equal functors to categories of 1-cells have equal values. -/
theorem functor_map_heq {B C : Type*} [Bicategory B] [Category C] {x y x' y' : B} (hx : x = x')
    (hy : y = y') {A : C ⥤ (x ⟶ y)} {A' : C ⥤ (x' ⟶ y')} (h : A ≍ A') {c d : C} (η : c ⟶ d) :
    A.map η ≍ A'.map η := by
  subst hx hy h
  rfl

section

variable {p q s : Place.{u} m' a'} {u : p ⟶ q} {v : q ⟶ s} {uv : p ⟶ s}
  {u' : (Place.base φ₀ f₀).obj p ⟶ (Place.base φ₀ f₀).obj q}
  {v' : (Place.base φ₀ f₀).obj q ⟶ (Place.base φ₀ f₀).obj s}
  {uv' : (Place.base φ₀ f₀).obj p ⟶ (Place.base φ₀ f₀).obj s}

variable (L p) in
/-- The families of categories of a restriction. -/
theorem Place.family_base :
    p.family (L.pullback φ₀ f₀) = ((Place.base φ₀ f₀).obj p).family L :=
  rfl

/-- The 1-cells of a restriction. -/
theorem arrow_base_heq (F : LevelHom L M) (hu : u' = (Place.base φ₀ f₀).map u) :
    Place.arrow (F.pullback φ₀ f₀) u ≍ Place.arrow F u' :=
  hu ▸ Place.arrow_base φ₀ f₀ F u

/-- The 2-cells of a restriction. -/
theorem arrows_map_base_heq {F G : LevelHom L M} (η : F ⟶ G) (hu : u' = (Place.base φ₀ f₀).map u) :
    (Place.arrows u).map ((LevelHom.pullbackFunctor φ₀ f₀).map η) ≍ (Place.arrows u').map η := by
  subst hu
  exact functor_map_heq (Place.family_base φ₀ f₀ L p) (Place.family_base φ₀ f₀ M q)
    (Place.arrows_base φ₀ f₀ u) η

/-- The 2-cells of composites of a restriction. -/
theorem arrowComp_base_heq {F : LevelHom L M} {G : LevelHom M O} {H : LevelHom L O}
    (c : F.comp G ≅ H) (hu : u' = (Place.base φ₀ f₀).map u) (hv : v' = (Place.base φ₀ f₀).map v)
    (huv : uv' = (Place.base φ₀ f₀).map uv) (h : u ≫ v = uv) (h' : u' ≫ v' = uv') :
    Place.arrowComp (F := F.pullback φ₀ f₀) (G := G.pullback φ₀ f₀) (H := H.pullback φ₀ f₀)
      ((LevelHom.pullbackFunctor φ₀ f₀).mapIso c) h ≍ Place.arrowComp c h' := by
  subst hu hv huv
  exact Place.arrowComp_base φ₀ f₀ c h h'

/-- The 2-cells of the squares of a restriction. -/
theorem levelSquare_base_heq (F : LevelHom L M) (hu : u' = (Place.base φ₀ f₀).map u) :
    levelSquare (F.pullback φ₀ f₀) u ≍ levelSquare F u' := by
  have hp : 𝟙 ((Place.base φ₀ f₀).obj p) = (Place.base φ₀ f₀).map (𝟙 p) :=
    ((Place.base φ₀ f₀).map_id p).symm
  have hq : 𝟙 ((Place.base φ₀ f₀).obj q) = (Place.base φ₀ f₀).map (𝟙 q) :=
    ((Place.base φ₀ f₀).map_id q).symm
  have h₁ := arrowComp_base_heq φ₀ f₀ (LevelHom.idCompIso F) hu hq hu (Category.comp_id u)
    (Category.comp_id u')
  have h₂ := arrowComp_base_heq φ₀ f₀ (LevelHom.compIdIso F) hp hu hu (Category.id_comp u)
    (Category.id_comp u')
  exact square_heq (Place.family_base φ₀ f₀ L p) (Place.family_base φ₀ f₀ L q)
    (Place.family_base φ₀ f₀ M q) (Place.family_base φ₀ f₀ M p)
    (arrow_base_heq φ₀ f₀ (LevelHom.id L) hu) (arrow_base_heq φ₀ f₀ F hq)
    (arrow_base_heq φ₀ f₀ F hp) (arrow_base_heq φ₀ f₀ (LevelHom.id M) hu)
    (arrow_base_heq φ₀ f₀ F hu) h₁ h₂

end

/-- The morphism of places of an edge. -/
theorem placeHom_base {s t : K _⦋0⦌} (e : Edge s t) :
    placeHom (P ≫ nerveMap (Place.base φ₀ f₀)) e = (Place.base φ₀ f₀).map (placeHom P e) :=
  InfinityCat.homEquiv_map_nerveMap (Place.base φ₀ f₀) (e.map P)

variable (L) in
/-- The diagram of a restriction of a level diagram. -/
theorem levelDiagram_pullback :
    levelDiagram P (L.pullback φ₀ f₀) = levelDiagram (P ≫ nerveMap (Place.base φ₀ f₀)) L := by
  refine congrArg Diagrams.mk (Diagram.ext_heq (fun _ => rfl) (fun e => ?_) fun t => ?_)
  · exact arrow_base_heq φ₀ f₀ (LevelHom.id L) (placeHom_base P φ₀ f₀ e)
  · dsimp only
    exact arrowComp_base_heq φ₀ f₀ (LevelHom.idCompIso (LevelHom.id L))
      (placeHom_base P φ₀ f₀ _) (placeHom_base P φ₀ f₀ _) (placeHom_base P φ₀ f₀ _) _ _

section

variable {B : Type*} [Bicategory B] {C : Type*} [Category C] {X X' Y Y' : Diagrams K B}

/-- Modifications between equal transformations with the same 2-cells are equal. -/
theorem modification_heq (hX : X = X') (hY : Y = Y') {σ τ : X ⟶ Y} {σ' τ' : X' ⟶ Y'} (hσ : σ ≍ σ')
    (hτ : τ ≍ τ') {α : σ ⟶ τ} {α' : σ' ⟶ τ'}
    (h : ∀ x, Diagrams.Modification.app α x ≍ Diagrams.Modification.app α' x) : α ≍ α' := by
  subst hX hY hσ hτ
  exact heq_of_eq (Diagrams.modification_ext fun x => eq_of_heq (h x))

/-- Functors to the transformations between equal diagrams are equal if their values are. -/
theorem functor_heq_of_app (hX : X = X') (hY : Y = Y') {F : C ⥤ (X ⟶ Y)} {F' : C ⥤ (X' ⟶ Y')}
    (h : ∀ c, F.obj c ≍ F'.obj c) (h' : ∀ {c d : C} (u : c ⟶ d) (x : K _⦋0⦌),
      Diagrams.Modification.app (F.map u) x ≍ Diagrams.Modification.app (F'.map u) x) : F ≍ F' := by
  have key {c d : C} (u : c ⟶ d) : F.map u ≍ F'.map u := modification_heq hX hY (h c) (h d) (h' u)
  subst hX hY
  exact heq_of_eq (CategoryTheory.Functor.hext (fun c => eq_of_heq (h c)) fun _ _ => key)

/-- Full functors to the transformations between equal diagrams. -/
theorem full_of_heq (hX : X = X') (hY : Y = Y') {F : C ⥤ (X ⟶ Y)} {F' : C ⥤ (X' ⟶ Y')} (h : F ≍ F')
    (hF : F.Full) : F'.Full := by
  subst hX hY h
  exact hF

/-- Faithful functors to the transformations between equal diagrams. -/
theorem faithful_of_heq (hX : X = X') (hY : Y = Y') {F : C ⥤ (X ⟶ Y)} {F' : C ⥤ (X' ⟶ Y')}
    (h : F ≍ F') (hF : F.Faithful) : F'.Faithful := by
  subst hX hY h
  exact hF

end

variable (L M) in
/-- The transformations of the restrictions of morphisms of level diagrams. -/
theorem pullbackFunctor_comp_levelTrans_heq :
    LevelHom.pullbackFunctor φ₀ f₀ ⋙ levelTrans P (L.pullback φ₀ f₀) (M.pullback φ₀ f₀) ≍
      levelTrans (P ≫ nerveMap (Place.base φ₀ f₀)) L M := by
  refine functor_heq_of_app (levelDiagram_pullback P φ₀ f₀ L) (levelDiagram_pullback P φ₀ f₀ M)
    (fun F => ?_) fun {F G} η s => ?_
  · refine Diagrams.trans_heq (levelDiagram_pullback P φ₀ f₀ L) (levelDiagram_pullback P φ₀ f₀ M)
      (fun s => ?_) fun {s t} e => ?_
    · exact arrow_base_heq φ₀ f₀ F ((Place.base φ₀ f₀).map_id (placeAt P s)).symm
    · dsimp only [Functor.comp_obj, levelTrans]
      exact levelSquare_base_heq φ₀ f₀ F (placeHom_base P φ₀ f₀ e)
  · exact arrows_map_base_heq φ₀ f₀ η ((Place.base φ₀ f₀).map_id (placeAt P s)).symm

variable (L M) in
/-- The transformations of the morphisms between the restrictions of two level diagrams, between the
restrictions of their diagrams. -/
def levelTransBase : LevelHom (L.pullback φ₀ f₀) (M.pullback φ₀ f₀) ⥤
    (levelDiagram (P ≫ nerveMap (Place.base φ₀ f₀)) L ⟶
      levelDiagram (P ≫ nerveMap (Place.base φ₀ f₀)) M) :=
  cast (congrArg₂ (fun X Y : Diagrams K (RexOp k) =>
      LevelHom (L.pullback φ₀ f₀) (M.pullback φ₀ f₀) ⥤ (X ⟶ Y))
    (levelDiagram_pullback P φ₀ f₀ L) (levelDiagram_pullback P φ₀ f₀ M))
      (levelTrans P (L.pullback φ₀ f₀) (M.pullback φ₀ f₀))

/-- The transformations between the restrictions of diagrams are those of the diagrams of the
restrictions. -/
theorem levelTransBase_heq :
    levelTransBase P φ₀ f₀ L M ≍ levelTrans P (L.pullback φ₀ f₀) (M.pullback φ₀ f₀) :=
  cast_heq _ _

/-- The transformation of the restriction of a morphism. -/
theorem pullbackFunctor_comp_levelTransBase :
    LevelHom.pullbackFunctor φ₀ f₀ ⋙ levelTransBase P φ₀ f₀ L M =
      levelTrans (P ≫ nerveMap (Place.base φ₀ f₀)) L M := by
  refine eq_of_heq (HEq.trans ?_ (pullbackFunctor_comp_levelTrans_heq P φ₀ f₀ L M))
  have key {X Y X' Y' : Diagrams K (RexOp k)} (hX : X = X') (hY : Y = Y')
      {F : LevelHom (L.pullback φ₀ f₀) (M.pullback φ₀ f₀) ⥤ (X ⟶ Y)}
      {F' : LevelHom (L.pullback φ₀ f₀) (M.pullback φ₀ f₀) ⥤ (X' ⟶ Y')} (h : F ≍ F') :
      LevelHom.pullbackFunctor φ₀ f₀ ⋙ F ≍ LevelHom.pullbackFunctor φ₀ f₀ ⋙ F' := by
    subst hX hY h
    rfl
  exact key (levelDiagram_pullback P φ₀ f₀ L).symm (levelDiagram_pullback P φ₀ f₀ M).symm
    (levelTransBase_heq P φ₀ f₀)

/-- The transformation of the restriction of a morphism, on objects. -/
theorem levelTransBase_obj_pullback (F : LevelHom L M) :
    (levelTransBase P φ₀ f₀ L M).obj (F.pullback φ₀ f₀) =
      (levelTrans (P ≫ nerveMap (Place.base φ₀ f₀)) L M).obj F := by
  rw [← pullbackFunctor_comp_levelTransBase P φ₀ f₀, Functor.comp_obj]
  exact congrArg _ rfl

end ComparisonTheorems.TCPresentation.Points
