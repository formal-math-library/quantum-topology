import Canon.CobordismLow.DimensionOne.Proofs.Pairing.PairingClass

/-!
# Values of maps at indices, and relations between the classes of edges

A map out of the diagram corepresented by an index has a value there.  The classes of the edges
obey the relations of the homotopy category: maps of labels act by their functors, the edge of a
degeneracy is an identity, and a triangle composes.

## Main definitions

* `CobordismLow.DimensionOne.valueAt`: the value of a map at a map out of a corepresentable
  diagram.

## Main results

* `CobordismLow.DimensionOne.map_edgeClass_label`, `edgeClass_degenerate`,
  `edgeClass_comp_of_triangle`: the relations.
-/

open CategoryTheory Simplicial Opposite HigherCat NUpleSimplicialSpace
open Canon (mapSpace)

namespace CobordismLow.DimensionOne

open Local

variable {G X Y : Diagram} {d d' : Index} {m m' k k' : ℕ}

/-- The value of a point of a space of maps at a map out of a corepresentable diagram. -/
noncomputable abbrev valueAt (f : corep d ⟶ X) (z : (mapSpace X G) _⦋0⦌) : (G.obj d) _⦋0⦌ :=
  (mapSpace.precomp f G ≫ (evalLevel G d).hom).app _ z

/-- Maps of indices act on values by composition. -/
theorem map_valueAt (a : d ⟶ d') (f : corep d ⟶ X) (z : (mapSpace X G) _⦋0⦌) :
    (G.map a).app _ (valueAt f z) = valueAt (corepMap a ≫ f) z := by
  change ((mapSpace.precomp f G ≫ (evalLevel G d).hom) ≫ G.map a).app _ z = _
  rw [Category.assoc, ← precomp_evalLevel, ← Category.assoc, ← Canon.mapSpace.precomp_comp]

/-- The values of a restriction. -/
theorem valueAt_precomp (f : corep d ⟶ X) (g : X ⟶ Y) (z : (mapSpace Y G) _⦋0⦌) :
    valueAt f ((mapSpace.precomp g G).app _ z) = valueAt (f ≫ g) z := by
  change (mapSpace.precomp g G ≫ mapSpace.precomp f G ≫ (evalLevel G d).hom).app _ z = _
  rw [← Category.assoc, ← Canon.mapSpace.precomp_comp]

/-- The class of an edge depends only on it and the names of its ends. -/
theorem edgeClass_congr {e e' : (G.obj (Index.mk m 1)) _⦋0⦌} (h : e = e') {x y : (atLabels G m).Obj}
    (hs : edgeStart e = x) (ht : edgeEnd e = y) :
    edgeClass e hs ht = edgeClass e' (h ▸ hs) (h ▸ ht) := by
  subst h
  rfl

/-- The ends of the image of an edge under a map of labels are the images of its ends. -/
theorem map_vertexIndex_labelsIndex (f : @Quiver.Hom SegalGamma _ m m') (j : Fin 2)
    (e : (G.obj (Index.mk m 1)) _⦋0⦌) :
    (G.map (vertexIndex m' (SimplexCategory.const ⦋0⦌ ⦋1⦌ j))).app _
        ((G.map (labelsIndex f 1)).app _ e) =
      objMap ((Functor.curry.obj G).map f)
        ((G.map (vertexIndex m (SimplexCategory.const ⦋0⦌ ⦋1⦌ j))).app _ e) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (G.map_comp _ _) _) e).symm.trans
    ((congrArg (fun u ↦ (G.map u).app (op ⦋0⦌) e) (show labelsIndex f 1 ≫
          vertexIndex m' (SimplexCategory.const ⦋0⦌ ⦋1⦌ j) =
        vertexIndex m (SimplexCategory.const ⦋0⦌ ⦋1⦌ j) ≫ labelsIndex f 0 from Prod.ext
      ((Category.comp_id f).trans (Category.id_comp f).symm)
      (Quiver.Hom.unop_inj (funext fun _ ↦ SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
        (funext fun _ ↦ rfl)))))).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (G.map_comp _ _) _) e))

/-- The functor of a map of labels sends the class of an edge to that of its image. -/
theorem map_edgeClass_label (f : @Quiver.Hom SegalGamma _ m m')
    (e : (G.obj (Index.mk m 1)) _⦋0⦌) {x y : (atLabels G m).Obj} (hs : edgeStart e = x)
    (ht : edgeEnd e = y) :
    (hoCat.map ((Functor.curry.obj G).map f)).map (edgeClass e hs ht) =
      edgeClass (x := objMap ((Functor.curry.obj G).map f) x)
        (y := objMap ((Functor.curry.obj G).map f) y) ((G.map (labelsIndex f 1)).app _ e)
        ((map_vertexIndex_labelsIndex f 0 e).trans (congrArg _ hs))
        ((map_vertexIndex_labelsIndex f 1 e).trans (congrArg _ ht)) := by
  obtain ⟨h₁, h₂, h⟩ := hoCat.exists_map_homOfEdge_eq ((Functor.curry.obj G).map f)
    (sliceSimplex e) ((map_sliceSimplex_one e 0).trans (congrArg _ hs))
    ((map_sliceSimplex_one e 1).trans (congrArg _ ht))
  exact h.trans (hoCat.homOfEdge_congr _ (ConcreteCategory.congr_hom (NatTrans.congr_app
    (((Functor.curry.obj G).map f).naturality (consIndexIso 1).hom.op) _) e) _ _ _ _)

/-- Maps of vertices act on simplices of the slice by restriction. -/
theorem map_sliceSimplex (θ : (⦋k'⦌ : SimplexCategory) ⟶ ⦋k⦌)
    (e : (G.obj (Index.mk m k)) _⦋0⦌) :
    ((atLabels G m).zeroSlice.map θ.op).app _ (sliceSimplex e) =
      sliceSimplex ((G.map (vertexIndex m θ)).app _ e) := by
  change ((atLabels G m).map _).app _ (((atLabels G m).map _).app _ e) =
    ((atLabels G m).map _).app _ (((atLabels G m).map (Quiver.Hom.op fun _ ↦ θ)).app _ e)
  simp only [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, ← Functor.map_comp]
  refine congrArg (fun u ↦ ((atLabels G m).map u).app (op ⦋0⦌) e) (Quiver.Hom.unop_inj ?_)
  funext i
  obtain rfl : i = 0 := Fin.fin_one_eq_zero i
  exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦ rfl))

/-- The simplices of dimension zero are the objects. -/
theorem sliceSimplex_zero (x : (G.obj (Index.mk m 0)) _⦋0⦌) :
    sliceSimplex x = (atLabels G m).objZero x := by
  refine congrArg (fun u ↦ ((atLabels G m).map (Quiver.Hom.op u)).app (op ⦋0⦌) x) ?_
  funext i
  exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun c ↦
    Subsingleton.elim (α := Fin 1) _ _))

/-- The edge of a degeneracy is an identity. -/
theorem edgeClass_degenerate {e : (G.obj (Index.mk m 1)) _⦋0⦌} (x : (atLabels G m).Obj)
    (he : (G.map (vertexIndex m (SimplexCategory.σ (0 : Fin 1)))).app _ x = e)
    {y z : (atLabels G m).Obj} (hy : x = y) (hz : x = z) (hs : edgeStart e = y)
    (ht : edgeEnd e = z) :
    edgeClass e hs ht = eqToHom (congrArg hoCat.mk (hy.symm.trans hz)) := by
  subst he hy hz
  have h : sliceSimplex ((G.map (vertexIndex m (SimplexCategory.σ (0 : Fin 1)))).app _ x) =
      ((atLabels G m).zeroSlice.σ 0).app _ ((atLabels G m).objZero x) :=
    (map_sliceSimplex _ _).symm.trans (congrArg _ (sliceSimplex_zero x))
  rw [eqToHom_refl]
  exact (hoCat.homOfEdge_congr _ h _ _ (h ▸ (map_sliceSimplex_one _ 0).trans (congrArg _ hs))
    (h ▸ (map_sliceSimplex_one _ 1).trans (congrArg _ ht))).trans (hoCat.homOfEdge_σ _ x _ _ _)

/-- A triangle composes the classes of its sides. -/
theorem edgeClass_comp_of_triangle (t : (G.obj (Index.mk m 2)) _⦋0⦌)
    {a b c : (G.obj (Index.mk m 1)) _⦋0⦌}
    (h₂ : (G.map (vertexIndex m (SimplexCategory.δ (2 : Fin 3)))).app _ t = a)
    (h₀ : (G.map (vertexIndex m (SimplexCategory.δ (0 : Fin 3)))).app _ t = b)
    (h₁ : (G.map (vertexIndex m (SimplexCategory.δ (1 : Fin 3)))).app _ t = c)
    {x y z : (atLabels G m).Obj} (hax : edgeStart a = x) (hay : edgeEnd a = y)
    (hby : edgeStart b = y) (hbz : edgeEnd b = z) (hcx : edgeStart c = x) (hcz : edgeEnd c = z) :
    edgeClass a hax hay ≫ edgeClass b hby hbz = edgeClass c hcx hcz := by
  let X := atLabels G m
  subst h₂ h₀ h₁
  have hd : ∀ j : Fin 3, (X.zeroSlice.δ j).app (op ⦋0⦌) (sliceSimplex t) =
      sliceSimplex ((G.map (vertexIndex m (SimplexCategory.δ j))).app _ t) := fun j ↦
    map_sliceSimplex _ t
  have e₀ : triangleVertex X.zeroSlice (sliceSimplex t) 0 = X.objZero x :=
    ((edgeSource_δ X.zeroSlice (sliceSimplex t) 2).symm.trans
      (congrArg (edgeSource X.zeroSlice) (hd 2))).trans
      ((map_sliceSimplex_one _ 0).trans (congrArg _ hax))
  have e₁ : triangleVertex X.zeroSlice (sliceSimplex t) 1 = X.objZero y :=
    ((edgeTarget_δ X.zeroSlice (sliceSimplex t) 2).symm.trans
      (congrArg (edgeTarget X.zeroSlice) (hd 2))).trans
      ((map_sliceSimplex_one _ 1).trans (congrArg _ hay))
  have e₂ : triangleVertex X.zeroSlice (sliceSimplex t) 2 = X.objZero z :=
    ((edgeTarget_δ X.zeroSlice (sliceSimplex t) 0).symm.trans
      (congrArg (edgeTarget X.zeroSlice) (hd 0))).trans
      ((map_sliceSimplex_one _ 1).trans (congrArg _ hbz))
  have h := hoCat.homOfEdge_comp_of_triangle X (sliceSimplex t) e₀ e₁ e₂
  rw [hoCat.homOfEdge_congr _ (hd 2) _ _ ((map_sliceSimplex_one _ 0).trans (congrArg _ hax))
      ((map_sliceSimplex_one _ 1).trans (congrArg _ hay)),
    hoCat.homOfEdge_congr _ (hd 0) _ _ ((map_sliceSimplex_one _ 0).trans (congrArg _ hby))
      ((map_sliceSimplex_one _ 1).trans (congrArg _ hbz)),
    hoCat.homOfEdge_congr _ (hd 1) _ _ ((map_sliceSimplex_one _ 0).trans (congrArg _ hcx))
      ((map_sliceSimplex_one _ 1).trans (congrArg _ hcz))] at h
  exact h

end CobordismLow.DimensionOne
