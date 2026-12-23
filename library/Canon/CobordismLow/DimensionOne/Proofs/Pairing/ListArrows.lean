import Canon.Bridge.Proofs.HigherCat.HomotopyCategory.EdgeImage
import Canon.CobordismLow.DimensionOne.Proofs.Cells.Base
import Canon.HigherCat.DwyerKan.Witnesses.SegalEquivalentObj
import Canon.HigherCat.HoInvertible.Witnesses.EdgeClass
import Canon.Lemmas.HigherCat.InvertibleComponent

/-!
# Arrows of families of lists in a target

A map from the diagram of families of lists to a diagram over `Γ` of simplicial spaces sends a
family over one level to an object of a homotopy category and a family over two levels to a
morphism between the images of its two faces.  Families over three levels compose, labels act by
the functors of the maps of labels, and families with a renaming to a degenerate one give
isomorphisms.

## Main definitions

* `Lists.listsGamma`: the diagram of families as a functor on `Γ`.
* `Lists.pointClass`, `Lists.arrowClass`: objects and morphisms of families.
-/

open CategoryTheory Simplicial Opposite HigherCat NUpleSimplicialSpace

namespace CobordismLow.DimensionOne.Lists

/-- The diagram of families of lists as a functor on `Γ`. -/
noncomputable abbrev listsGamma : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 1) :=
  Functor.curry.obj listsDiagram

variable {m m' : ℕ} {k k' : ℕ}

/-- A map of levels sends the vertex of a family to that of its image. -/
theorem listsGamma_map_vertex {K K' : (Fin 1 → SimplexCategory)ᵒᵖ} (u : K ⟶ K')
    (F : Family m (K.unop 0).len) :
    ((listsGamma.obj m).map u).app (op ⦋0⦌) (ComposableArrows.mk₀ F) =
      ComposableArrows.mk₀ (F.pull some (u.unop 0).toOrderHom) :=
  ComposableArrows.ext₀ (congrArg (fun φ => F.pull φ (u.unop 0).toOrderHom)
    (labelMap_id (m : SegalGamma)))

/-- A map of labels sends the vertex of a family to that of its image. -/
theorem listsGamma_map_app_vertex (f : @Quiver.Hom SegalGamma _ m m')
    {K : (Fin 1 → SimplexCategory)ᵒᵖ} (F : Family m (K.unop 0).len) :
    ((listsGamma.map f).app K).app (op ⦋0⦌) (ComposableArrows.mk₀ F) =
      ComposableArrows.mk₀ (F.pull (labelMap f) OrderHom.id) :=
  ComposableArrows.ext₀ rfl

variable {G : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 1)} (z : listsGamma ⟶ G)

/-- The image of a family over several levels. -/
noncomputable def familyCell (F : Family m k) : (((G.obj m).zeroSlice) _⦋k⦌) _⦋0⦌ :=
  ((z.app (m : SegalGamma)).app (op ((consFunctor 0).obj (⦋k⦌, zeroIndex 0)))).app (op ⦋0⦌)
    (ComposableArrows.mk₀ F)

/-- The image of a family over one level, as an object. -/
noncomputable def familyObj (F : Family m 0) : (G.obj m).Obj :=
  ((z.app (m : SegalGamma)).app (op (zeroIndex 1))).app (op ⦋0⦌) (ComposableArrows.mk₀ F)

/-- Maps of levels act on images of families. -/
theorem zeroSlice_map_familyCell (θ : ⦋k'⦌ ⟶ ⦋k⦌) (F : Family m k) :
    ((G.obj m).zeroSlice.map θ.op).app (op ⦋0⦌) (familyCell z F) =
      familyCell z (F.pull some θ.toOrderHom) := by
  let u : op ((consFunctor 0).obj (⦋k⦌, zeroIndex 0)) ⟶
      op ((consFunctor 0).obj (⦋k'⦌, zeroIndex 0)) := ((consFunctor 0).map (θ, 𝟙 (zeroIndex 0))).op
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app ((z.app (m : SegalGamma)).naturality u) (op ⦋0⦌)) (ComposableArrows.mk₀ F)
  exact h.symm.trans (congrArg
    (((z.app (m : SegalGamma)).app _).app (op ⦋0⦌)) (listsGamma_map_vertex u F))

/-- The point of an object of a family is its image at level zero. -/
theorem objZero_familyObj (F : Family m 0) :
    (G.obj m).objZero (familyObj z F) = familyCell z F := by
  let u := (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app ((z.app (m : SegalGamma)).naturality u) (op ⦋0⦌)) (ComposableArrows.mk₀ F)
  refine h.symm.trans (congrArg (((z.app (m : SegalGamma)).app _).app (op ⦋0⦌)) ?_)
  refine (listsGamma_map_vertex u F).trans (congrArg ComposableArrows.mk₀ ?_)
  refine Eq.trans (congrArg (F.pull some) ?_) Family.pull_id
  ext i
  exact congrArg Fin.val ((inferInstance : Subsingleton (Fin 1)).elim _ i)

/-- The object of a family over one level in the homotopy category. -/
noncomputable abbrev pointClass (F : Family m 0) : hoCat (G.obj m) :=
  hoCat.mk (familyObj z F)

/-- The source of the image of a family over two levels. -/
theorem edgeSource_familyCell {F : Family m 1} {x : Family m 0}
    (hx : F.pull some (SimplexCategory.δ (1 : Fin 2)).toOrderHom = x) :
    edgeSource (G.obj m).zeroSlice (familyCell z F) = (G.obj m).objZero (familyObj z x) := by
  rw [objZero_familyObj, edgeSource, zeroSlice_map_familyCell, ← hx]
  refine congrArg (fun θ => familyCell z (F.pull some θ)) ?_
  ext i
  fin_cases i
  rfl

/-- The target of the image of a family over two levels. -/
theorem edgeTarget_familyCell {F : Family m 1} {y : Family m 0}
    (hy : F.pull some (SimplexCategory.δ (0 : Fin 2)).toOrderHom = y) :
    edgeTarget (G.obj m).zeroSlice (familyCell z F) = (G.obj m).objZero (familyObj z y) := by
  rw [objZero_familyObj, edgeTarget, zeroSlice_map_familyCell, ← hy]
  refine congrArg (fun θ => familyCell z (F.pull some θ)) ?_
  ext i
  fin_cases i
  rfl

/-- The morphism of a family over two levels between the objects of its faces. -/
noncomputable def arrowClass (F : Family m 1) {x y : Family m 0}
    (hx : F.pull some (SimplexCategory.δ (1 : Fin 2)).toOrderHom = x)
    (hy : F.pull some (SimplexCategory.δ (0 : Fin 2)).toOrderHom = y) :
    pointClass z x ⟶ pointClass z y :=
  hoCat.homOfEdge (familyCell z F) (edgeSource_familyCell z hx) (edgeTarget_familyCell z hy)

/-- A family over three levels composes the morphisms of its outer faces to that of the middle
one. -/
theorem arrowClass_comp (σ : Family m 2) {F F' F'' : Family m 1} {x y w : Family m 0}
    (h₂ : σ.pull some (SimplexCategory.δ (2 : Fin 3)).toOrderHom = F)
    (h₀ : σ.pull some (SimplexCategory.δ (0 : Fin 3)).toOrderHom = F')
    (h₁ : σ.pull some (SimplexCategory.δ (1 : Fin 3)).toOrderHom = F'')
    (hx : F.pull some (SimplexCategory.δ (1 : Fin 2)).toOrderHom = x)
    (hy : F.pull some (SimplexCategory.δ (0 : Fin 2)).toOrderHom = y)
    (hy' : F'.pull some (SimplexCategory.δ (1 : Fin 2)).toOrderHom = y)
    (hw : F'.pull some (SimplexCategory.δ (0 : Fin 2)).toOrderHom = w)
    (hx' : F''.pull some (SimplexCategory.δ (1 : Fin 2)).toOrderHom = x)
    (hw' : F''.pull some (SimplexCategory.δ (0 : Fin 2)).toOrderHom = w) :
    arrowClass z F hx hy ≫ arrowClass z F' hy' hw = arrowClass z F'' hx' hw' := by
  let X := (G.obj m).zeroSlice
  have d : ∀ j : Fin 3, (X.δ j).app (op ⦋0⦌) (familyCell z σ) =
      familyCell z (σ.pull some (SimplexCategory.δ j).toOrderHom) := fun j =>
    zeroSlice_map_familyCell z (SimplexCategory.δ j) σ
  have e₀ : triangleVertex X (familyCell z σ) 0 = (G.obj m).objZero (familyObj z x) :=
    ((edgeSource_δ X (familyCell z σ) 2).symm.trans
      (congrArg (edgeSource X) ((d 2).trans (congrArg (familyCell z) h₂)))).trans
      (edgeSource_familyCell z hx)
  have e₁ : triangleVertex X (familyCell z σ) 1 = (G.obj m).objZero (familyObj z y) :=
    ((edgeTarget_δ X (familyCell z σ) 2).symm.trans
      (congrArg (edgeTarget X) ((d 2).trans (congrArg (familyCell z) h₂)))).trans
      (edgeTarget_familyCell z hy)
  have e₂ : triangleVertex X (familyCell z σ) 2 = (G.obj m).objZero (familyObj z w) :=
    ((edgeTarget_δ X (familyCell z σ) 0).symm.trans
      (congrArg (edgeTarget X) ((d 0).trans (congrArg (familyCell z) h₀)))).trans
      (edgeTarget_familyCell z hw)
  have h := hoCat.homOfEdge_comp_of_triangle (G.obj m) (familyCell z σ) e₀ e₁ e₂
  rw [hoCat.homOfEdge_congr _ ((d 2).trans (congrArg (familyCell z) h₂)) _ _
      (edgeSource_familyCell z hx) (edgeTarget_familyCell z hy),
    hoCat.homOfEdge_congr _ ((d 0).trans (congrArg (familyCell z) h₀)) _ _
      (edgeSource_familyCell z hy') (edgeTarget_familyCell z hw),
    hoCat.homOfEdge_congr _ ((d 1).trans (congrArg (familyCell z) h₁)) _ _
      (edgeSource_familyCell z hx') (edgeTarget_familyCell z hw')] at h
  exact h

/-- Maps of labels act on objects of families. -/
theorem hoMap_obj_pointClass (f : @Quiver.Hom SegalGamma _ m m') (F : Family m 0) :
    (hoCat.map (G.map f)).obj (pointClass z F) =
      pointClass z (F.pull (labelMap f) OrderHom.id) := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app
    (NatTrans.congr_app (z.naturality f) (op (zeroIndex 1))) (op ⦋0⦌)) (ComposableArrows.mk₀ F)
  exact congrArg hoCat.mk (h.symm.trans (congrArg
    (((z.app (m' : SegalGamma)).app (op (zeroIndex 1))).app (op ⦋0⦌))
    (listsGamma_map_app_vertex f (K := op (zeroIndex 1)) F)))

/-- Maps of labels act on morphisms of families. -/
theorem hoMap_map_arrowClass (f : @Quiver.Hom SegalGamma _ m m') {F : Family m 1}
    {x y : Family m 0} (hx : F.pull some (SimplexCategory.δ (1 : Fin 2)).toOrderHom = x)
    (hy : F.pull some (SimplexCategory.δ (0 : Fin 2)).toOrderHom = y) {F' : Family m' 1}
    (hF : F.pull (labelMap f) OrderHom.id = F') {x' y' : Family m' 0}
    (hx' : F'.pull some (SimplexCategory.δ (1 : Fin 2)).toOrderHom = x')
    (hy' : F'.pull some (SimplexCategory.δ (0 : Fin 2)).toOrderHom = y') :
    (hoCat.map (G.map f)).map (arrowClass z F hx hy) =
      eqToHom ((hoMap_obj_pointClass z f x).trans (congrArg (pointClass z) (by
          subst hx hx' hF
          simp [Family.pull_pull]))) ≫
        arrowClass z F' hx' hy' ≫
          eqToHom (((hoMap_obj_pointClass z f y).trans (congrArg (pointClass z) (by
            subst hy hy' hF
            simp [Family.pull_pull]))).symm) := by
  obtain ⟨hs, ht, e⟩ := hoCat.exists_map_homOfEdge_eq (G.map f) (familyCell z F)
    (edgeSource_familyCell z hx) (edgeTarget_familyCell z hy)
  have hc : ((G.map f).app (op ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)))).app (op ⦋0⦌)
      (familyCell z F) = familyCell z F' := by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app
      (NatTrans.congr_app (z.naturality f) (op ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))))
      (op ⦋0⦌)) (ComposableArrows.mk₀ F)
    exact h.symm.trans (congrArg (((z.app (m' : SegalGamma)).app _).app (op ⦋0⦌))
      ((listsGamma_map_app_vertex f (K := op ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))) F).trans
        (congrArg ComposableArrows.mk₀ hF)))
  refine e.trans ?_
  have ex : (hoCat.map (G.map f)).obj (pointClass z x) = pointClass z x' :=
    (hoMap_obj_pointClass z f x).trans (congrArg (pointClass z) (by
      subst hx hx' hF
      simp [Family.pull_pull]))
  have ey : (hoCat.map (G.map f)).obj (pointClass z y) = pointClass z y' :=
    (hoMap_obj_pointClass z f y).trans (congrArg (pointClass z) (by
      subst hy hy' hF
      simp [Family.pull_pull]))
  rw [hoCat.homOfEdge_congr _ hc hs ht (hc ▸ hs) (hc ▸ ht)]
  exact hoCat.homOfEdge_eq_eqToHom_comp (G.obj m') (hoCat.mk_bijective.1 ex)
    (hoCat.mk_bijective.1 ey) _ _ _ (edgeSource_familyCell z hx') (edgeTarget_familyCell z hy')

/-- Families with a renaming between them have invertible morphisms together, and a family
renamed to a degenerate one has an invertible morphism. -/
theorem isIso_arrowClass (hG : IsSymmetricMonoidal G) {F : Family m 1} {x y : Family m 0}
    (hx : F.pull some (SimplexCategory.δ (1 : Fin 2)).toOrderHom = x)
    (hy : F.pull some (SimplexCategory.δ (0 : Fin 2)).toOrderHom = y) (p : Family m 0)
    (f : p.pull some (SimplexCategory.σ (0 : Fin 1)).toOrderHom ⟶ F) :
    IsIso (arrowClass z F hx hy) := by
  refine hoCat.isIso_homOfEdge_of_isInvertible _ _ _ _ ?_
  refine (isInvertible_congr_of_edge (fun l => (hG.1 m).1.kanComplex_obj 0 _) ?_).1
    (isInvertible_degenerate (G.obj m).zeroSlice (familyCell z p))
  let φ := (z.app (m : SegalGamma)).app (op ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)))
  refine SSet.Edge.mk (φ.app (op ⦋1⦌) (ComposableArrows.mk₁ f)) ?_ ?_
  · refine ((φ.naturality_apply (SimplexCategory.δ (1 : Fin 2)).op _).symm).trans ?_
    refine Eq.trans (congrArg (φ.app (op ⦋0⦌)) (ComposableArrows.ext₀ ?_))
      (zeroSlice_map_familyCell z (SimplexCategory.σ (0 : Fin 1)) p).symm
    rfl
  · refine ((φ.naturality_apply (SimplexCategory.δ (0 : Fin 2)).op _).symm).trans ?_
    exact congrArg (φ.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)

end CobordismLow.DimensionOne.Lists
