import Canon.CobordismLow.DimensionOne.Proofs.Cells.PairingData
import Canon.CobordismLow.DimensionOne.Proofs.Pairing.EdgeRelations
import Canon.Lemmas.HigherCat.InvertibleComponent

/-!
# Values of a map out of a class of families

A vertex of the maps out of a class of families sends a family of the class to a vertex of the
target, compatibly with maps of indices.  A family over two levels so gives a morphism in a
homotopy category; maps of labels act on these morphisms, and degenerate families give
isomorphisms.

## Main definitions and results

* `CobordismLow.DimensionOne.classValue`: the value at a family.
* `CobordismLow.DimensionOne.edgeMorphism`: the morphism of an edge between its own ends.
* `CobordismLow.DimensionOne.map_edgeMorphism`: maps of labels act on morphisms of edges.
* `CobordismLow.DimensionOne.isIso_edgeMorphism_degenerate`: degenerate edges give isomorphisms.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open Canon (mapSpace)

namespace CobordismLow.DimensionOne

open Local

variable {G : Diagram} {m m' k k' : ℕ}

/-- The morphism of an edge between its own ends. -/
noncomputable abbrev edgeMorphism (e : (G.obj (Index.mk m 1)) _⦋0⦌) :
    hoCat.mk (edgeStart e) ⟶ hoCat.mk (edgeEnd e) :=
  edgeClass e rfl rfl

/-- The morphism of an edge between renamed ends. -/
theorem edgeClass_eq_eqToHom_comp (e : (G.obj (Index.mk m 1)) _⦋0⦌) {x y : (atLabels G m).Obj}
    (hs : edgeStart e = x) (ht : edgeEnd e = y) :
    edgeClass e hs ht =
      eqToHom (congrArg hoCat.mk hs.symm) ≫ edgeMorphism e ≫ eqToHom (congrArg hoCat.mk ht) := by
  subst hs ht
  simp

/-- A map of labels carries the morphism of an edge to that of its image. -/
theorem map_edgeMorphism (f : @Quiver.Hom SegalGamma _ m m') (e : (G.obj (Index.mk m 1)) _⦋0⦌) :
    (hoCat.map ((levelsOf G).map f)).map (edgeMorphism e) =
      eqToHom (congrArg hoCat.mk (map_vertexIndex_labelsIndex f 0 e).symm) ≫
        edgeMorphism ((G.map (labelsIndex f 1)).app (op ⦋0⦌) e) ≫
          eqToHom (congrArg hoCat.mk (map_vertexIndex_labelsIndex f 1 e)) :=
  (map_edgeClass_label f e rfl rfl).trans (edgeClass_eq_eqToHom_comp _ _ _)

/-- The degenerate edge at a point gives an isomorphism. -/
theorem isIso_edgeMorphism_degenerate {e : (G.obj (Index.mk m 1)) _⦋0⦌}
    {x : (G.obj (Index.mk m 0)) _⦋0⦌}
    (he : e = (G.map (vertexIndex m (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0))).app (op ⦋0⦌) x) :
    IsIso (edgeMorphism e) := by
  have hσ : (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) = SimplexCategory.σ (0 : Fin 1) :=
    SimplexCategory.isTerminalZero.hom_ext _ _
  rw [hσ] at he
  subst he
  have h (i : Fin 2) : (G.map (vertexIndex m (SimplexCategory.const ⦋0⦌ ⦋1⦌ i))).app (op ⦋0⦌)
      ((G.map (vertexIndex m (SimplexCategory.σ (0 : Fin 1)))).app (op ⦋0⦌) x) = x := by
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, ← G.map_comp, vertexIndex_comp,
      SimplexCategory.isTerminalZero.hom_ext (_ ≫ _) (𝟙 _)]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (G.map_id (Index.mk m 0)) _) x
  rw [edgeMorphism, edgeClass_degenerate x rfl (h 0).symm (h 1).symm rfl rfl]
  infer_instance

section Values

open Lists Cells

variable {W : FamilyClass} (ψ : (mapSpace W.sub.toDiagram G) _⦋0⦌)

/-- The value of a vertex of the maps out of a class at a family of the class. -/
noncomputable def classValue (F : Family m k) (hF : W.Mem F) : (G.obj (Index.mk m k)) _⦋0⦌ :=
  valueAt (corepToClass W hF) ψ

/-- The value only depends on the family. -/
theorem classValue_congr {F F' : Family m k} (h : F = F') (hF : W.Mem F) (hF' : W.Mem F') :
    classValue ψ F hF = classValue ψ F' hF' := by
  subst h
  rfl

/-- A map out of a corepresented diagram which picks a family of the class has its value. -/
theorem eval_precomp_eq_classValue {f : corep (Index.mk m k) ⟶ W.sub.toDiagram} {F : Family m k}
    (hF : W.Mem F) (h : f ≫ W.sub.ι = corepAt (familyVertex F)) :
    (mapSpace.precomp f G ≫ (evalLevel G (Index.mk m k)).hom).app (op ⦋0⦌) ψ =
      classValue ψ F hF := by
  obtain rfl : f = corepToClass W hF := (cancel_mono W.sub.ι).1 h
  rfl

/-- Maps of indices take values to values of images. -/
theorem map_classValue (u : Index.mk m k ⟶ Index.mk m' k') (F : Family m k) (hF : W.Mem F) :
    (G.map u).app (op ⦋0⦌) (classValue ψ F hF) =
      classValue ψ (F.pull (Lists.labelMap u.1) (u.2.unop 0).toOrderHom)
        (W.mem_pull _ _ hF) :=
  (map_valueAt u _ ψ).trans (eval_precomp_eq_classValue ψ (W.mem_pull _ _ hF) (by
    rw [Category.assoc, corepToClass_ι, corepMap_corepAt, map_familyVertex]))

/-- A map of labels takes values to values of images. -/
theorem map_labelsIndex_classValue (f : @Quiver.Hom SegalGamma _ m m') {F : Family m k}
    {F' : Family m' k} (hF : W.Mem F) (hF' : W.Mem F')
    (h : F.pull (Lists.labelMap f) OrderHom.id = F') :
    (G.map (labelsIndex f k)).app (op ⦋0⦌) (classValue ψ F hF) = classValue ψ F' hF' :=
  (map_classValue ψ _ F hF).trans (classValue_congr ψ h _ _)

/-- An end of an edge which is a value is the value at the face. -/
theorem map_vertexIndex_classValue (θ : ⦋k'⦌ ⟶ ⦋k⦌) {F : Family m k} {F' : Family m k'}
    (hF : W.Mem F) (hF' : W.Mem F') (h : F.pull some θ.toOrderHom = F') :
    (G.map (vertexIndex m θ)).app (op ⦋0⦌) (classValue ψ F hF) = classValue ψ F' hF' :=
  (map_classValue ψ _ F hF).trans (classValue_congr ψ
    ((congrArg (fun φ => F.pull φ θ.toOrderHom) (Lists.labelMap_id _)).trans h) _ _)

end Values

end CobordismLow.DimensionOne
