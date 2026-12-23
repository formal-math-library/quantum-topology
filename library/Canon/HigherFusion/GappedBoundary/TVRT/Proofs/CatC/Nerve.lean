import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.Cells
import Canon.Lemmas.HigherCat.EdgeClass
import Canon.Lemmas.HigherCat.Suspension
import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Universe.Strings

/-!
# The space of a simplicial category

A simplicial category, the strings of a 2-category in one column, has a 2-uple simplicial space:
at `[b]` and `[c]` the nerve of the groupoid of chains of length `c` in the category at `[b]`. When
the category of points is thin, the strings with given vertices map to the spaces of arrows and of
composition witnesses.

## Main definitions

* `FurtherProofs.CatC.chainNerve`: the spaces of categories.
* `FurtherProofs.CatC.point`, `chainVertex`, `chainArrow`: their objects and arrows.
* `FurtherProofs.CatC.edgesMap`, `trianglesMap`: strings with given vertices as arrows and
  composition witnesses.
-/

open CategoryTheory HigherCat Simplicial Opposite BraidedDualizability.BrTensModel.Universe
  HigherCat.NUpleSimplicialSpace MonoidalCategory CartesianMonoidalCategory

universe w

noncomputable section

namespace FurtherProofs.CatC

/-- The 1-uple simplicial space of a category: at `[c]` the nerve of the groupoid of chains of
length `c`. -/
def chainNerve : Cat.{w, w} ⥤ NUpleSimplicialSpace.{w} 1 where
  obj A := ((Functor.const _).obj A).prod' (Pi.eval (fun _ : Fin 1 => SimplexCategory) 0).op ⋙
    coreNerve.{w}
  map F := Functor.whiskerRight (NatTrans.prod' ((Functor.const _).map F) (𝟙 _)) coreNerve.{w}
  map_id _ := rfl
  map_comp _ _ := rfl

variable (C : SimplexCategoryᵒᵖ ⥤ Cat.{w, w})

/-- The levels of the space of a simplicial category in the first direction. -/
def levelIso (b : SimplexCategoryᵒᵖ) : chainNerve.obj (C.obj b) ≅ (columnNerve.obj C).curry.obj b :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun {K K'} f => by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    refine congrArg (coreNerve.{w}.map (X := (C.obj b, op (K.unop 0)))
      (Y := (C.obj b, op (K'.unop 0)))) (Prod.ext (C.map_id b).symm rfl)

theorem levelIso_naturality {b b' : SimplexCategoryᵒᵖ} (f : b ⟶ b') :
    (levelIso C b).hom ≫ (columnNerve.obj C).curry.map f =
      chainNerve.map (C.map f) ≫ (levelIso C b').hom := by
  ext K : 2
  refine (Category.id_comp _).trans (Eq.trans ?_ (Category.comp_id _).symm)
  rfl

/-- The object of the space of a simplicial category given by a point. -/
def point (x : C.obj (op ⦋0⦌)) : (columnNerve.obj C).Obj :=
  ComposableArrows.mk₀ (⟨ComposableArrows.mk₀ x⟩ : Core (ComposableArrows (C.obj (op ⦋0⦌)) 0))

/-- The map of a diagram to the point. -/
def toPoint {J : Type*} [Category J] (F : J ⥤ SSet.{w}) : F ⟶ (Functor.const J).obj Δ[0] where
  app _ := SSet.stdSimplex.isTerminalObj₀.from _
  naturality _ _ _ := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

variable {C}

/-- The strings of length `n` with given vertices. -/
abbrev Strings {n : ℕ} (v : Fin (n + 1) → C.obj (op ⦋0⦌)) : Type w :=
  ObjectProperty.FullSubcategory fun s : C.obj (op ⦋n⦌) =>
    ∀ i : Fin (n + 1), (stringVertex C (a := ⦋n⦌) i).obj s = v i

/-- Restriction of strings with given vertices. -/
def stringsMap {a b : ℕ} (f : (⦋a⦌ : SimplexCategory) ⟶ ⦋b⦌) {v : Fin (b + 1) → C.obj (op ⦋0⦌)}
    {v' : Fin (a + 1) → C.obj (op ⦋0⦌)} (h : ∀ i, v (f.toOrderHom i) = v' i) :
    Strings v ⥤ Strings v' :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ restrictFunctor C f) fun s i => by
    refine Eq.trans ?_ ((s.property (f.toOrderHom i)).trans (h i))
    exact congrArg (fun F => F.toFunctor.obj s.obj) (C.map_comp f.op
      (SimplexCategory.const ⦋0⦌ ⦋a⦌ i).op).symm

section

variable (x y z : C.obj (op ⦋0⦌))

/-- The edge of a triangle from vertex `0` to vertex `1`. -/
abbrev firstEdge : Strings ![x, y, z] ⥤ Strings ![x, y] :=
  stringsMap (SimplexCategory.δ (2 : Fin 3)) (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)

/-- The edge of a triangle from vertex `1` to vertex `2`. -/
abbrev secondEdge : Strings ![x, y, z] ⥤ Strings ![y, z] :=
  stringsMap (SimplexCategory.δ (0 : Fin 3)) (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)

/-- The edge of a triangle from vertex `0` to vertex `2`. -/
abbrev longEdge : Strings ![x, y, z] ⥤ Strings ![x, z] :=
  stringsMap (SimplexCategory.δ (1 : Fin 3)) (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)

end

/-- Over a thin category of points a functor that is constant on objects gives a constant map. -/
theorem chainNerve_map_const [Quiver.IsThin (C.obj (op ⦋0⦌))] {A : Cat.{w, w}}
    (F : A ⟶ C.obj (op ⦋0⦌)) (x : C.obj (op ⦋0⦌)) (hF : ∀ a, F.toFunctor.obj a = x) :
    chainNerve.map F ≫ (levelIso C (op ⦋0⦌)).hom =
      toPoint _ ≫ (columnNerve.obj C).objPoint (point C x) := by
  obtain rfl : F = ((Functor.const A).obj x).toCatHom := by
    ext1
    exact CategoryTheory.Functor.ext hF fun _ _ _ => Subsingleton.elim _ _
  ext K l s
  have hc : ∀ n, Quiver.IsThin (Core (ComposableArrows (C.obj (op ⦋0⦌)) n)) := fun n a b =>
    ⟨fun f g => Core.hom_ext (NatTrans.ext (funext fun _ => Subsingleton.elim _ _))⟩
  have := hc (K.unop 0).len
  refine CategoryTheory.Functor.ext (F := (show ComposableArrows (Core (ComposableArrows
    (C.obj (op ⦋0⦌)) (K.unop 0).len)) l.unop.len from _)) (fun i => ?_)
    fun _ _ _ => Subsingleton.elim _ _
  refine congrArg Core.mk (CategoryTheory.Functor.ext (fun j => ?_)
    fun _ _ _ => Subsingleton.elim _ _)
  have h (f : (⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌) : (C.map f.op).toFunctor.obj x = x := by
    rw [show f.op = 𝟙 _ from congrArg Quiver.Hom.op (Subsingleton.elim f (𝟙 _)), C.map_id]
    rfl
  exact (h _).symm

/-- The inclusion of the strings with given vertices. -/
def stringsIncl {n : ℕ} (v : Fin (n + 1) → C.obj (op ⦋0⦌)) :
    Cat.of (Strings v) ⟶ C.obj (op ⦋n⦌) :=
  (ObjectProperty.ι _ : Strings v ⥤ C.obj (op ⦋n⦌)).toCatHom

variable [Quiver.IsThin (C.obj (op ⦋0⦌))]

theorem strings_vertex {n : ℕ} (v : Fin (n + 1) → C.obj (op ⦋0⦌)) (i : Fin (n + 1)) :
    (chainNerve.map (stringsIncl v) ≫
        (levelIso C (op ⦋n⦌)).hom) ≫
          (columnNerve.obj C).curry.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op =
      toPoint _ ≫ (columnNerve.obj C).objPoint (point C (v i)) := by
  rw [Category.assoc, levelIso_naturality, ← Category.assoc, ← Functor.map_comp]
  exact chainNerve_map_const _ _ fun s => s.property i

/-- Edges with given ends, as arrows with constant paths. -/
def edgesMap (x y : C.obj (op ⦋0⦌)) : chainNerve.obj (Cat.of (Strings ![x, y])) ⟶
    (columnNerve.obj C).homSpace (point C x) (point C y) :=
  hoPullbackFunctor.lift (a := chainNerve.map (stringsIncl ![x, y]) ≫ (levelIso C (op ⦋1⦌)).hom)
    (b := toPoint _) (by
      ext : 1
      · simpa using strings_vertex ![x, y] 0
      · simpa using strings_vertex ![x, y] 1)

/-- Triangles with given vertices, as composition witnesses with constant paths. -/
def trianglesMap (x y z : C.obj (op ⦋0⦌)) : chainNerve.obj (Cat.of (Strings ![x, y, z])) ⟶
    (columnNerve.obj C).compSpace (point C x) (point C y) (point C z) :=
  hoPullbackFunctor.lift
    (a := chainNerve.map (stringsIncl ![x, y, z]) ≫ (levelIso C (op ⦋2⦌)).hom) (b := toPoint _) (by
      ext : 1
      · simpa using strings_vertex ![x, y, z] 0
      ext : 1
      · simpa using strings_vertex ![x, y, z] 1
      · simpa using strings_vertex ![x, y, z] 2)

/-- The object of the nerve of a category given by an object. -/
def chainVertex {A : Cat.{w, w}} (a : A) : (chainNerve.obj A).Obj :=
  ComposableArrows.mk₀ (⟨ComposableArrows.mk₀ a⟩ : Core (ComposableArrows A 0))

/-- The arrow of the nerve of a category given by a morphism, with constant paths. -/
def chainArrow {A : Cat.{w, w}} {a b : A} (f : a ⟶ b) :
    ((chainNerve.obj A).homSpace (chainVertex a) (chainVertex b)).Obj :=
  hoCat.edgeArrow (chainNerve.obj A)
    (ComposableArrows.mk₀ (⟨ComposableArrows.mk₁ f⟩ : Core (ComposableArrows A 1)))
    (ComposableArrows.ext₀ rfl) (ComposableArrows.ext₀ rfl)

end FurtherProofs.CatC
