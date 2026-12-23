import Canon.Bridge.Proofs.HigherCat.PointedMorita.Ambient.Algebras
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Ambient.GridSplit
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Tensor.OuterStable
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.EquivalenceRestriction
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.Lifting

/-!
# Grids of the algebras of a shape

A section of the grids in `k` directions of the algebras of a shape in `r` further directions is
a section of the grids in `k + r` directions over the product with the shape, which sends the
inert edges of the shape to equivalences at every vertex.

## Main definitions

* `Canon.SymmetricMonoidalQuasicategory.gridJoinIso`
* `Canon.SymmetricMonoidalQuasicategory.joinSection`
* `Canon.SymmetricMonoidalQuasicategory.splitSection`

## Main results

* `Canon.SymmetricMonoidalQuasicategory.joinSection_splitSection`
* `Canon.SymmetricMonoidalQuasicategory.isEquivalenceEdge_joinSection`
* `Canon.NerveSection.IsEquivalentTo.joinSection`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace Canon

namespace MultiSimplex

/-- A map of joined multi-simplices is inert exactly when both maps are. -/
theorem isInert_joinIndex_map_iff {k r : ℕ} {a a' : MultiSimplex k} {b b' : MultiSimplex r}
    (f : a ⟶ a') (g : b ⟶ b') :
    IsInert ((joinIndex k r).map (CategoryTheory.Prod.mkHom f g : (a, b) ⟶ (a', b'))) ↔
      IsInert f ∧ IsInert g := by
  refine ⟨fun h ↦ ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩, fun h i j ↦ ?_⟩
  · have := h (Fin.castAdd r i)
      (Fin.cast (congrArg SimplexCategory.len (joinIndex_left a b i)).symm j)
    rwa [joinIndex_map_left, joinIndex_map_left] at this
  · have := h (Fin.natAdd k i)
      (Fin.cast (congrArg SimplexCategory.len (joinIndex_right a b i)).symm j)
    rwa [joinIndex_map_right, joinIndex_map_right] at this
  · induction i using Fin.addCases with
    | left i =>
      rw [joinIndex_map_left, joinIndex_map_left]
      exact h.1 i (Fin.cast (congrArg SimplexCategory.len (joinIndex_left a b i)) j)
    | right i =>
      rw [joinIndex_map_right, joinIndex_map_right]
      exact h.2 i (Fin.cast (congrArg SimplexCategory.len (joinIndex_right a b i)) j)

/-- The pairs of multi-simplices, joined. -/
abbrev joinOp (k r : ℕ) : (MultiSimplex k)ᵒᵖ × (MultiSimplex r)ᵒᵖ ⥤ (MultiSimplex (k + r))ᵒᵖ :=
  (prodOpEquiv (MultiSimplex k)).inverse ⋙ (joinIndex k r).op

theorem inert_joinOp_map_iff {k r : ℕ} {x y : (MultiSimplex k)ᵒᵖ × (MultiSimplex r)ᵒᵖ}
    (f : x ⟶ y) : inert (k + r) ((joinOp k r).map f) ↔ inert k f.1 ∧ inert r f.2 :=
  isInert_joinIndex_map_iff f.1.unop f.2.unop

end MultiSimplex

/-- The grids of tuples of edges, smashed with a fixed pointed set. -/
noncomputable abbrev SegalGamma.gridsAt (k : ℕ) (j : SegalGamma) :
    (MultiSimplex k)ᵒᵖ ⥤ SegalGamma :=
  SegalGamma.ofSimplices k ⋙ (Functor.curry.obj SegalGamma.smash).obj j

namespace SymmetricMonoidalQuasicategory

open NerveSection MultiSimplex
open SegalGamma (gridsAt gridSplitIso)

variable (S : SymmetricMonoidalQuasicategory.{u}) (k r : ℕ)

/-- Uncurrying a composite with a curried functor. -/
theorem uncurry_map_comp_gridDiagram (G : (MultiSimplex k)ᵒᵖ ⥤ SegalGamma)
    {x y : (MultiSimplex k)ᵒᵖ × (MultiSimplex r)ᵒᵖ} (f : x ⟶ y) :
    (Functor.uncurry.obj (G ⋙ S.gridDiagram r)).map f =
      S.diagram.map (SegalGamma.smash.map
        (CategoryTheory.Prod.mkHom (G.map f.1) ((SegalGamma.ofSimplices r).map f.2))) := by
  show S.diagram.map _ ≫ S.diagram.map _ = _
  rw [← S.diagram.map_comp, ← SegalGamma.smash.map_comp]
  refine congrArg (fun h ↦ S.diagram.map (SegalGamma.smash.map h)) (Prod.ext ?_ ?_)
  · exact Category.comp_id (G.map f.1)
  · show (SegalGamma.ofSimplices r).map (𝟙 x.2) ≫ _ = _
    rw [CategoryTheory.Functor.map_id, Category.id_comp]
    rfl

/-- **Grids of grids are grids of joined multi-simplices**, at a fixed pointed set. -/
noncomputable def gridJoinIso (j : SegalGamma) :
    Functor.uncurry.obj (gridsAt k j ⋙ S.gridDiagram r) ≅
      joinOp k r ⋙ (S.gridDiagram (k + r)).obj j :=
  NatIso.ofComponents (fun x ↦ S.diagram.mapIso ((gridSplitIso k r).app (j, x)).symm) fun {x y} f ↦ by
    have h := congrArg S.diagram.map ((gridSplitIso k r).inv.naturality
      (CategoryTheory.Prod.mkHom (𝟙 j) f : (j, x) ⟶ (j, y)))
    rw [S.diagram.map_comp, S.diagram.map_comp] at h
    exact (congrArg (· ≫ _) (S.uncurry_map_comp_gridDiagram k r (gridsAt k j) f)).trans h

/-- The identification of grids of grids is natural in the pointed set. -/
theorem gridJoinIso_naturality {j j' : SegalGamma} (φ : j ⟶ j')
    (x : (MultiSimplex k)ᵒᵖ × (MultiSimplex r)ᵒᵖ) :
    ((S.gridDiagram r).map (SegalGamma.smash.map (CategoryTheory.Prod.mkHom φ
        ((SegalGamma.ofSimplices k).map (𝟙 x.1)) : (j, _) ⟶ (j', _)))).app x.2 ≫
        (S.gridJoinIso k r j').hom.app x =
      (S.gridJoinIso k r j).hom.app x ≫
        ((S.gridDiagram (k + r)).map φ).app ((joinOp k r).obj x) := by
  have h := congrArg S.diagram.map ((gridSplitIso k r).inv.naturality
    (CategoryTheory.Prod.mkHom φ (𝟙 x) : (j, x) ⟶ (j', x)))
  rw [S.diagram.map_comp, S.diagram.map_comp] at h
  refine h.trans ?_
  refine congrArg (fun a ↦ _ ≫ S.diagram.map a)
    (congrArg SegalGamma.smash.map (Prod.ext rfl ?_))
  exact congrArg (SegalGamma.ofSimplices (k + r)).map ((joinOp k r).map_id x)

variable {k r} {j : SegalGamma} {K X : SSet.{0}} {q : K ⟶ nerve (MultiSimplex k)ᵒᵖ}
  {p : X ⟶ nerve (MultiSimplex r)ᵒᵖ}

/-- A section of grids of algebras of a shape as a section of grids over the product. -/
noncomputable def joinSection (s : NerveSection q (((S.shapeAlgebras p).gridDiagram k).obj j)) :
    NerveSection (pairMap q p ≫ nerveMap (joinOp k r)) ((S.gridDiagram (k + r)).obj j) :=
  ofComp ((NerveSection.unpack (F := gridsAt k j ⋙ S.gridDiagram r) (E := inertEdges p) s).push
    (S.gridJoinIso k r j).hom)

/-- Joined sections of a pushed forward section are the pushed forward ones. -/
theorem joinSection_push {j' : SegalGamma}
    (s : NerveSection q (((S.shapeAlgebras p).gridDiagram k).obj j)) (φ : j ⟶ j') :
    S.joinSection (s.push (((S.shapeAlgebras p).gridDiagram k).map φ)) =
      (S.joinSection s).push ((S.gridDiagram (k + r)).map φ) :=
  NerveSection.ext (funext fun m ↦ funext fun z ↦
    (ConcreteCategory.congr_hom (NatTrans.congr_app
      (S.gridJoinIso_naturality k r φ (chain (pairMap q p) z).right) m)
      ((NerveSection.unpack (F := gridsAt k j ⋙ S.gridDiagram r) (E := inertEdges p) s).app z) :))

/-- Joined sections of a restricted section are the restricted ones. -/
theorem joinSection_pullback {K' : SSet.{0}} (ψ : K' ⟶ K)
    (s : NerveSection q (((S.shapeAlgebras p).gridDiagram k).obj j)) :
    S.joinSection (s.pullback ψ) = (S.joinSection s).pullback (ψ ▷ X) :=
  rfl

/-- A joined section is an equivalence at a pair of an equivalence and an inert edge. -/
theorem isEquivalenceEdge_joinSection
    (s : NerveSection q (((S.shapeAlgebras p).gridDiagram k).obj j)) {e : K _⦋1⦌}
    (he : SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (s.app (m := op ⦋1⦌) e))) {f : X _⦋1⦌}
    (hf : f ∈ inertEdges p) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' ((S.joinSection s).app (m := op ⦋1⦌)
      ((e, f) : (K ⊗ X) _⦋1⦌))) :=
  SSet.isEquivalenceEdge_mk'_app (NerveSection.isEquivalenceEdge_unpack_pair
    (F := gridsAt k j ⋙ S.gridDiagram r) (fun _ _ ↦ S.isQuasicategory _) s he hf) _

/-- A section over the product inverts the inert edges of the shape at the vertices. -/
def InvertsShape
    (T : NerveSection (pairMap q p ≫ nerveMap (joinOp k r)) ((S.gridDiagram (k + r)).obj j)) :
    Prop :=
  ∀ (v : K _⦋0⦌), ∀ e ∈ inertEdges p, SSet.IsEquivalenceEdge_o (SSet.Edge.mk'
    (T.app (m := op ⦋1⦌) ((K.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v, e) : (K ⊗ X) _⦋1⦌)))

variable {S}

theorem InvertsShape.invertsAtVertices
    {T : NerveSection (pairMap q p ≫ nerveMap (joinOp k r)) ((S.gridDiagram (k + r)).obj j)}
    (hT : S.InvertsShape T) :
    InvertsAtVertices (F := gridsAt k j ⋙ S.gridDiagram r) (inertEdges p)
      ((toComp T).push (S.gridJoinIso k r j).inv) :=
  fun v e he ↦ SSet.isEquivalenceEdge_mk'_app (hT v e he) _

variable (S)

/-- A section of grids over the product as a section of grids of algebras of the shape. -/
noncomputable def splitSection
    (T : NerveSection (pairMap q p ≫ nerveMap (joinOp k r)) ((S.gridDiagram (k + r)).obj j))
    (hT : S.InvertsShape T) : NerveSection q (((S.shapeAlgebras p).gridDiagram k).obj j) :=
  NerveSection.pack (F := gridsAt k j ⋙ S.gridDiagram r) _ hT.invertsAtVertices

/-- Every section over the product inverting the inert edges of the shape is joined from one. -/
theorem joinSection_splitSection
    (T : NerveSection (pairMap q p ≫ nerveMap (joinOp k r)) ((S.gridDiagram (k + r)).obj j))
    (hT : S.InvertsShape T) : S.joinSection (S.splitSection T hT) = T := by
  refine NerveSection.ext (funext fun m ↦ funext fun z ↦ ?_)
  refine (congrArg (((S.gridJoinIso k r j).hom.app _).app m)
    (congrArg (fun R : NerveSection (pairMap q p) _ ↦ R.app z)
      (NerveSection.unpack_pack (F := gridsAt k j ⋙ S.gridDiagram r) _
        hT.invertsAtVertices))).trans ?_
  exact ConcreteCategory.congr_hom
    (NatTrans.congr_app ((S.gridJoinIso k r j).inv_hom_id_app _) m) _

end SymmetricMonoidalQuasicategory

/-- Equivalent sections of grids of algebras of a shape join to equivalent sections. -/
theorem NerveSection.IsEquivalentTo.joinSection {S : SymmetricMonoidalQuasicategory.{u}}
    {k r : ℕ} {j : SegalGamma} {K X : SSet.{0}} {q : K ⟶ nerve (MultiSimplex k)ᵒᵖ}
    {p : X ⟶ nerve (MultiSimplex r)ᵒᵖ}
    {s s' : NerveSection q (((S.shapeAlgebras p).gridDiagram k).obj j)}
    (h : s.IsEquivalentTo s'.app) :
    (S.joinSection s).IsEquivalentTo (S.joinSection s').app := by
  obtain ⟨H, h₀, h₁, hH⟩ := NerveSection.IsEquivalentTo.push
    (h.unpack (F := SegalGamma.gridsAt k j ⋙ S.gridDiagram r) fun _ _ ↦ S.isQuasicategory _)
    (S.gridJoinIso k r j).hom
  exact ⟨NerveSection.ofComp H, h₀, h₁, hH⟩

end Canon
