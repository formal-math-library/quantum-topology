import Canon.Bridge.Proofs.HigherCat.HomotopyCategory.EdgeImage
import Canon.CobordismLow.DimensionOne.Proofs.Pairing.DualSpace.Good
import Canon.CobordismLow.DimensionOne.Proofs.Pairing.InnerStep
import Canon.Lemmas.HigherCat.GammaOfFun
import Canon.Lemmas.HigherCat.EdgeClass

/-!
# The class of a pairing datum

An edge at an index gives a morphism in the homotopy category of the simplicial space at its
labels.  A pairing datum, a map out of the outer cell of least dimension, so gives an object over
`⟨2⟩` and a morphism from its fold to an object over `⟨1⟩`.

## Main definitions

* `CobordismLow.DimensionOne.edgeClass`: the morphism given by an edge.
* `CobordismLow.DimensionOne.datumObj`, `datumHom`: the object and the morphism of a pairing
  datum.
-/

open CategoryTheory Simplicial Opposite HigherCat NUpleSimplicialSpace
open Canon (mapSpace)

namespace CobordismLow.DimensionOne

open Local

variable {G G' : Diagram} {m : ℕ}

/-- The simplicial space of a diagram at a number of labels. -/
abbrev atLabels (G : Diagram) (m : ℕ) : NUpleSimplicialSpace.{0} (0 + 1) :=
  (levelsOf G).obj (m : SegalGamma)

/-- The maps out of a corepresentable diagram are the level at its index. -/
noncomputable def evalLevel (G : Diagram) (d : Index) : mapSpace (corep d) G ≅ G.obj d :=
  Canon.mapSpace.evalCorep d G

/-- Restriction along a map of corepresentable diagrams is the map of levels. -/
theorem precomp_evalLevel (G : Diagram) {d d' : Index} (f : d ⟶ d') :
    mapSpace.precomp (corepMap f) G ≫ (evalLevel G d').hom = (evalLevel G d).hom ≫ G.map f :=
  Canon.mapSpace.precomp_corepMap f G

/-- Putting a simplex in front of the empty multi-index gives the constant one. -/
def consIndexIso (a : ℕ) :
    (consFunctor 0).obj (⦋a⦌, zeroIndex 0) ≅ fun _ ↦ (⦋a⦌ : SimplexCategory) :=
  Pi.isoMk (Fin.cases (Iso.refl _) fun i ↦ i.elim0)

/-- A change of labels at an index of simplices. -/
abbrev labelsIndex {m m' : ℕ} (f : @Quiver.Hom SegalGamma _ m m') (k : ℕ) :
    Index.mk m k ⟶ Index.mk m' k :=
  (f, 𝟙 _)

/-- The source of an edge. -/
abbrev edgeStart (e : (G.obj (Index.mk m 1)) _⦋0⦌) : (atLabels G m).Obj :=
  (G.map (vertexIndex m (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))).app _ e

/-- The target of an edge. -/
abbrev edgeEnd (e : (G.obj (Index.mk m 1)) _⦋0⦌) : (atLabels G m).Obj :=
  (G.map (vertexIndex m (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1))).app _ e

/-- A simplex at an index, in the slice at zero of the simplicial space at its labels. -/
def sliceSimplex {k : ℕ} (e : (G.obj (Index.mk m k)) _⦋0⦌) :
    ((atLabels G m).zeroSlice _⦋k⦌) _⦋0⦌ :=
  ((atLabels G m).map (consIndexIso k).hom.op).app _ e

/-- The vertices of an edge in the slice. -/
theorem map_sliceSimplex_one (e : (G.obj (Index.mk m 1)) _⦋0⦌) (i : Fin 2) :
    ((atLabels G m).zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app _ (sliceSimplex e) =
      (atLabels G m).objZero
        ((G.map (vertexIndex m (SimplexCategory.const ⦋0⦌ ⦋1⦌ i))).app _ e) := by
  change ((atLabels G m).map _).app _ (((atLabels G m).map _).app _ e) =
    ((atLabels G m).map _).app _ (((atLabels G m).map
      (Quiver.Hom.op fun _ ↦ SimplexCategory.const ⦋0⦌ ⦋1⦌ i)).app _ e)
  simp only [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, ← Functor.map_comp]
  refine congrArg (fun f ↦ ((atLabels G m).map f).app (op ⦋0⦌) e) (Quiver.Hom.unop_inj ?_)
  funext j
  obtain rfl : j = 0 := Fin.fin_one_eq_zero j
  exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ rfl))

/-- The morphism given by an edge between given names of its ends. -/
noncomputable def edgeClass (e : (G.obj (Index.mk m 1)) _⦋0⦌) {x y : (atLabels G m).Obj}
    (hs : edgeStart e = x) (ht : edgeEnd e = y) : hoCat.mk x ⟶ hoCat.mk y :=
  hoCat.homOfEdge (sliceSimplex e) ((map_sliceSimplex_one e 0).trans (congrArg _ hs))
    ((map_sliceSimplex_one e 1).trans (congrArg _ ht))

/-- The point of the outer cell of least dimension: its two labels before the apex. -/
def cellPoint : corep (Index.mk 2 0) ⟶ (outerCell 0).toDiagram :=
  Sub.lift (corepMap (vertexIndex 2 (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))) (outerCell 0)
    fun {_ _} z ↦ ⟨fun _ hx ↦ absurd hx (show ¬((0 : Fin (0 + 1 + 1)) = Fin.last 1) by decide),
      Or.inr (Or.inr (LowerSet.mem_Iic_iff.2 (Finset.subset_univ _)))⟩

/-- The edge of the outer cell of least dimension: its folded simplex. -/
def cellEdge : corep (Index.mk 1 1) ⟶ (outerCell 0).toDiagram :=
  Sub.lift (foldPull (OrderIso.refl (Fin 1)).toOrderEmbedding) (outerCell 0) fun {_ _} y ↦
    ⟨fun _ _ ↦ (elementLabel_foldPull _ y 0).trans (elementLabel_foldPull _ y 1).symm,
      Or.inr (Or.inr (LowerSet.mem_Iic_iff.2 (Finset.subset_univ _)))⟩

/-- The edge starts at the fold of the point. -/
theorem source_cellEdge :
    corepMap (vertexIndex 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)) ≫ cellEdge =
      corepMap ((SegalGamma.ofFun ![1, 1], 𝟙 _) : Index.mk 2 0 ⟶ Index.mk 1 0) ≫ cellPoint := by
  refine (cancel_mono (outerCell 0).ι).1 ?_
  change corepMap _ ≫ corepMap _ = corepMap _ ≫ corepMap _
  rw [corepMap_comp, corepMap_comp]
  refine congrArg corepMap (Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
    (Quiver.Hom.unop_inj ?_))
  funext i
  obtain rfl := Subsingleton.elim i 0
  exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ rfl))

variable (p : (mapSpace (outerCell 0).toDiagram G) _⦋0⦌)

/-- The point of a pairing datum. -/
noncomputable abbrev datumPoint : (G.obj (Index.mk 2 0)) _⦋0⦌ :=
  (mapSpace.precomp cellPoint G ≫ (evalLevel G (Index.mk 2 0)).hom).app _ p

/-- The edge of a pairing datum. -/
noncomputable abbrev datumEdge : (G.obj (Index.mk 1 1)) _⦋0⦌ :=
  (mapSpace.precomp cellEdge G ≫ (evalLevel G (Index.mk 1 1)).hom).app _ p

/-- The object over two labels of a pairing datum. -/
noncomputable abbrev datumObj : hoCat (atLabels G 2) :=
  hoCat.mk (datumPoint p)

/-- The target of a pairing datum. -/
noncomputable abbrev datumTarget : hoCat (atLabels G 1) :=
  hoCat.mk (edgeEnd (datumEdge p))

/-- The edge of a pairing datum starts at the fold of its point. -/
theorem edgeStart_datumEdge : edgeStart (datumEdge p) =
    objMap ((Functor.curry.obj G).map (X := (2 : ℕ)) (Y := (1 : ℕ)) (SegalGamma.ofFun ![1, 1]))
      (datumPoint p) := by
  change ((mapSpace.precomp cellEdge G ≫ (evalLevel G (Index.mk 1 1)).hom) ≫
      G.map (vertexIndex 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))).app _ p =
    ((mapSpace.precomp cellPoint G ≫ (evalLevel G (Index.mk 2 0)).hom) ≫
      G.map ((SegalGamma.ofFun ![1, 1], 𝟙 _) : Index.mk 2 0 ⟶ Index.mk 1 0)).app _ p
  simp only [Category.assoc, ← precomp_evalLevel]
  rw [← Category.assoc, ← Canon.mapSpace.precomp_comp, source_cellEdge,
    Canon.mapSpace.precomp_comp, Category.assoc]

/-- The morphism of a pairing datum, out of the fold of its object. -/
noncomputable def datumHom :
    (hoCat.map ((Functor.curry.obj G).map (X := (2 : ℕ)) (Y := (1 : ℕ))
      (SegalGamma.ofFun ![1, 1]))).obj (datumObj p) ⟶ datumTarget p :=
  edgeClass (datumEdge p) (edgeStart_datumEdge p) rfl

end CobordismLow.DimensionOne
