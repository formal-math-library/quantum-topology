import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.CollagePoints.Chains
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Points.LevelDiagram
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Points.PlaceFunctor

/-!
# The places of chains

At the identity of the pointed set with one point, the places of families of algebras are those of
the level diagrams with one colour at the chains of elements of `[a]`.

## Main definitions

* `ComparisonTheorems.TCPresentation.Points.colourPlaces`: the map from the nerve of the category of
  simplices over `[a]` to that of the places, at a map of pointed finite sets.
* `ComparisonTheorems.TCPresentation.Points.chainPlaces`: the map from the nerve of the category of chains
  to that of the places.
-/

universe u

noncomputable section

open CategoryTheory Simplicial SSet Opposite Canon InfinityCat

namespace ComparisonTheorems.TCPresentation.Points

/-- The places of the algebra at a map of pointed finite sets. -/
def colourPlaces {A B : FinPtd.{u}} (f : A ⟶ B) (I : Fin 1 → SimplexCategory) :
    NDelta.over.{u} I ⟶ nerve (Place.{u} A.card (I 0).len) :=
  nerveMap (CategoryTheory.Prod.sectR (Under.mk f) _ ⋙ placeFunctor A I)

/-- The cells of a simplex are numbered in their order. -/
theorem val_cellEquiv (I : Fin 1 → SimplexCategory) (x : DeltaN.Cell I) :
    (DeltaN.cellEquiv I x : ℕ) = x 0 := by
  refine (finPiFinEquiv_apply _).trans ?_
  rw [Fin.sum_univ_one]
  exact Nat.mul_one _

/-- The points of the smash product of the pointed set with one point and the cells of a simplex are
numbered in the order of the cells. -/
theorem val_smashCells {A : FinPtd.{u}} (hA : A.card = 1) (I : Fin 1 → SimplexCategory)
    (q : Fin (A.card * DeltaN.numCells I)) : ((smashCells A I q).2 : ℕ) = q := by
  obtain ⟨⟨a, y⟩, rfl⟩ := finProdFinEquiv.surjective q
  obtain ⟨x, rfl⟩ := (DeltaN.cellEquiv I).surjective y
  have ha : (a : ℕ) = 0 := by omega
  rw [smashCells_apply, finProdFinEquiv_apply_val, ha, mul_zero, add_zero, val_cellEquiv]

/-- The functor to places at the identity of the pointed set with one point. -/
abbrev idPlaceFunctor (a : ℕ) : (Over (DeltaN.of.{u} fun _ : Fin 1 => ⦋a⦌))ᵒᵖ ⥤ Place.{u} 1 a :=
  Prod.sectR (Under.mk (𝟙 (FinPtd.ofGamma.{u}.obj (1 : ℕ)))) _ ⋙
    placeFunctor (FinPtd.ofGamma.{u}.obj (1 : ℕ)) fun _ => ⦋a⦌

/-- The functor from chains to the places of the level diagrams with one colour.  It is the functor
to places at the identity of the pointed set with one point, where the preimages of subsets are the
subsets. -/
def chainPlaceFunctor (a : ℕ) : (Over (DeltaN.of.{u} fun _ : Fin 1 => ⦋a⦌))ᵒᵖ ⥤ Place.{u} 1 a where
  obj x := { (idPlaceFunctor a).obj x with colourMap := ColourMap.id 1 }
  map f :=
    { (idPlaceFunctor a).map f with
      colourMap := ColourMap.id 1
      comp_colourMap := rfl }
  map_id x := (idPlaceFunctor a).map_id x
  map_comp f g := (idPlaceFunctor a).map_comp f g

/-- The places of the chains of elements of `[a]`. -/
def chainPlaces (a : ℕ) : chainShape.{u} a ⟶ nerve (Place.{u} 1 a) :=
  nerveMap (chainPlaceFunctor a)

/-- The morphism of places of an edge of a nerve. -/
theorem placeHom_nerveMap {m a : ℕ} {C : Type u} [Category.{0} C] (F : C ⥤ Place.{u} m a)
    {s t : (nerve C) _⦋0⦌} (e : Edge s t) :
    placeHom (nerveMap F) e = F.map (nerve.homEquiv e) := by
  obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective s
  obtain ⟨Y, rfl⟩ := nerveEquiv.symm.surjective t
  obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective e
  exact (nerve.homEquiv_edgeMk_map_nerveMap f F).trans
    (congrArg F.map (nerve.homEquiv_edgeMk f).symm)

variable {a : ℕ}

/-- The map of indices of an edge of the chains of elements of `[a]`. -/
theorem index_chainPlaces {s t : (chainShape.{u} a) _⦋0⦌} (e : Edge s t) :
    (placeHom (chainPlaces a) e).index = chainMap e :=
  congrArg Place.Hom.index (placeHom_nerveMap _ e)

/-- The cells at a chain are numbered in the order of its steps. -/
theorem val_cells_chainPlaces (s : (chainShape.{u} a) _⦋0⦌)
    (q : Fin (placeAt (chainPlaces a) s).size) :
    (((placeAt (chainPlaces a) s).cells q).2 : ℕ) = q :=
  val_smashCells (A := FinPtd.of.{u} 1) rfl _ q

end ComparisonTheorems.TCPresentation.Points
