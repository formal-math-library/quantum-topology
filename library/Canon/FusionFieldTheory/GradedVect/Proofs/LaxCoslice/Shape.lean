import Canon.CobordismLow.Structured.Proofs.Local.Corepresentable

/-!
# The total simplicial space of a bisimplicial space

For a functor `C` from Segal's category to bisimplicial spaces, the simplices of length `n` of its
total simplicial space are the maps into the fibrant replacement of `C` out of the part of the
square `(n, n)` whose vertices `(j, i)` have `i ≤ j`: a path of vertical steps `i` before
horizontal steps `j`. When `C` is the décalage at a unit object of a bicategory-like object, these
are the chains of lax triangles under the unit.

## Main definitions

* `FusionFieldTheory.Codiagonal.triangle r n`: the faces with every `i` at most every `j`.
* `FusionFieldTheory.Codiagonal.obj C`: the total simplicial space.
* `FusionFieldTheory.Codiagonal.map α`: its functoriality.
-/

open CategoryTheory Simplicial Opposite HigherCat
open CobordismLow.Local (Face Index Diagram part corep corepMap IsTarget model vertexMap)

noncomputable section

namespace FusionFieldTheory.Codiagonal

/-- The square multi-index on a simplex. -/
abbrev plane (n : SimplexCategory) : Fin 2 → SimplexCategory := fun _ ↦ n

/-- The faces of the square in which every vertex of the second direction is at most every vertex
of the first. -/
def triangle (r : ℕ) (n : SimplexCategory) : LowerSet (Face r (plane n)) where
  carrier := {G | ∀ a ∈ G.1 1, ∀ b ∈ G.1 0, a.val ≤ b.val}
  lower' _ _ hle h a ha b hb := h a (hle.1 1 ha) b (hle.1 0 hb)

/-- A map out of the square lies in the triangle exactly when each value in the second direction
is at most each value in the first. -/
theorem mem_triangle_iff {r : ℕ} {n : SimplexCategory} {d : Index 2}
    (f : Index.mk r (plane n) ⟶ d) :
    CobordismLow.Local.face f ∈ triangle r n ↔
      ∀ x y, (vertexMap f 1 x).val ≤ (vertexMap f 0 y).val := by
  refine ⟨fun h x y ↦ h _ (Finset.mem_image_of_mem _ (Finset.mem_univ x)) _
    (Finset.mem_image_of_mem _ (Finset.mem_univ y)), fun h a ha b hb ↦ ?_⟩
  obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 ha
  obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hb
  exact h x y

/-- The map of squares of a map of the labels and of the simplices. -/
def planeIndex {x y : SegalGamma × (Fin 1 → SimplexCategory)ᵒᵖ} (u : x ⟶ y) :
    Index.mk x.1 (plane (x.2.unop 0)) ⟶ Index.mk y.1 (plane (y.2.unop 0)) :=
  (u.1, Quiver.Hom.op fun _ ↦ u.2.unop 0)

/-- The triangle at an index. -/
abbrev shapeObj (x : SegalGamma × (Fin 1 → SimplexCategory)ᵒᵖ) : Diagram 2 :=
  (part (triangle x.1 (x.2.unop 0))).toDiagram

/-- Triangles go to triangles. -/
theorem mem_triangle_planeIndex_comp {x y : SegalGamma × (Fin 1 → SimplexCategory)ᵒᵖ}
    (u : x ⟶ y) {d : Index 2} (f : Index.mk y.1 (plane (y.2.unop 0)) ⟶ d)
    (h : CobordismLow.Local.face f ∈ triangle y.1 (y.2.unop 0)) :
    CobordismLow.Local.face (planeIndex u ≫ f) ∈ triangle x.1 (x.2.unop 0) :=
  (mem_triangle_iff _).2 fun a b ↦
    (u.2.unop 0).toOrderHom.monotone ((mem_triangle_iff f).1 h a b)

/-- The map of triangles of a map of indices. -/
def shapeMap {x y : SegalGamma × (Fin 1 → SimplexCategory)ᵒᵖ} (u : x ⟶ y) :
    shapeObj y ⟶ shapeObj x :=
  CobordismLow.Local.Sub.lift ((part (triangle y.1 (y.2.unop 0))).ι ≫ corepMap (planeIndex u))
    (part (triangle x.1 (x.2.unop 0))) fun {d _} z ↦
      mem_triangle_planeIndex_comp u (d := d) z.1 z.2

/-- The map of triangles of the identity. -/
theorem shapeMap_id (x : SegalGamma × (Fin 1 → SimplexCategory)ᵒᵖ) :
    shapeMap (𝟙 x) = 𝟙 (shapeObj x) := by
  refine (cancel_mono (part (triangle x.1 (x.2.unop 0))).ι).1 ?_
  ext d l z
  exact Category.id_comp (z.1 : Index.mk x.1 (plane (x.2.unop 0)) ⟶ d)

/-- The maps of triangles compose contravariantly. -/
theorem shapeMap_comp {x y z : SegalGamma × (Fin 1 → SimplexCategory)ᵒᵖ} (u : x ⟶ y) (v : y ⟶ z) :
    shapeMap (u ≫ v) = shapeMap v ≫ shapeMap u := by
  refine (cancel_mono (part (triangle x.1 (x.2.unop 0))).ι).1 ?_
  ext d l w
  exact Category.assoc (planeIndex u) (planeIndex v) _

/-- The total simplicial spaces at all labels, as one diagram. -/
def diagram (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) :
    SegalGamma × (Fin 1 → SimplexCategory)ᵒᵖ ⥤ SSet.{0} where
  obj x := Canon.mapSpace (shapeObj x) (model C)
  map u := Canon.mapSpace.precomp (shapeMap u) (model C)
  map_id x := by rw [shapeMap_id, Canon.mapSpace.precomp_id]
  map_comp u v := by rw [shapeMap_comp, Canon.mapSpace.precomp_comp]

/-- The total simplicial space of a functor to bisimplicial spaces. -/
def obj (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) :
    SegalGamma ⥤ NUpleSimplicialSpace.{0} 1 :=
  Functor.curry.obj (diagram C)

/-- The map of replacements of a map of functors to bisimplicial spaces. -/
abbrev modelMap {C D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (α : C ⟶ D) :
    model C ⟶ model D :=
  Canon.InjectiveReplacement.map (Functor.uncurry.map α)

/-- The map of diagrams of total simplicial spaces. -/
def diagramMap {C D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (α : C ⟶ D) :
    diagram C ⟶ diagram D where
  app x := Canon.mapSpace.postcomp (shapeObj x) (modelMap α)
  naturality x y u := by
    ext l φ
    rfl

/-- The map of total simplicial spaces of a map of functors to bisimplicial spaces. -/
def map {C D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (α : C ⟶ D) : obj C ⟶ obj D :=
  Functor.curry.map (diagramMap α)

/-- The levels of the total simplicial space of a target are Kan complexes. -/
theorem kanComplex_obj {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (hC : IsTarget C)
    (x : SegalGamma × (Fin 1 → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex ((diagram C).obj x) :=
  CobordismLow.Local.kanComplex_mapSpace_model hC _

end FusionFieldTheory.Codiagonal
