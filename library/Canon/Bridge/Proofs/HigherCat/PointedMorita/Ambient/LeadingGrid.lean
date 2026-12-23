import Canon.Bridge.Proofs.HigherCat.PointedMorita.Ambient.PackUnpack

/-!
# Grids of the algebras of a shape in leading directions

A section of the grids in `k` directions of the algebras of a shape in `r` directions is a section
of the grids in `r + k` directions over the product with the shape, the directions of the shape
first, which sends the inert edges of the shape to equivalences at every vertex; and every such
section arises exactly once.

## Main definitions

* `Canon.SymmetricMonoidalQuasicategory.gridLeadingIso`
* `Canon.SymmetricMonoidalQuasicategory.leadingJoin`
* `Canon.SymmetricMonoidalQuasicategory.leadingSplit`

## Main results

* `Canon.SymmetricMonoidalQuasicategory.leadingJoin_leadingSplit`
* `Canon.SymmetricMonoidalQuasicategory.leadingJoin_injective`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace Canon

namespace MultiSimplex

/-- The pairs of multi-simplices, joined with the second one in front. -/
abbrev joinLeadingOp (k r : ℕ) :
    (MultiSimplex k)ᵒᵖ × (MultiSimplex r)ᵒᵖ ⥤ (MultiSimplex (r + k))ᵒᵖ :=
  CategoryTheory.Prod.swap _ _ ⋙ joinOp r k

theorem inert_joinLeadingOp_map_iff {k r : ℕ} {x y : (MultiSimplex k)ᵒᵖ × (MultiSimplex r)ᵒᵖ}
    (f : x ⟶ y) : inert (r + k) ((joinLeadingOp k r).map f) ↔ inert k f.1 ∧ inert r f.2 :=
  (inert_joinOp_map_iff _).trans and_comm

end MultiSimplex

namespace SymmetricMonoidalQuasicategory

open NerveSection MultiSimplex
open SegalGamma (gridsAt gridSplitSwapIso)

variable (S : SymmetricMonoidalQuasicategory.{u}) (k r : ℕ)

/-- Grids of grids are grids of joined multi-simplices, the inner block in front. -/
noncomputable def gridLeadingIso (j : SegalGamma) :
    Functor.uncurry.obj (gridsAt k j ⋙ S.gridDiagram r) ≅
      joinLeadingOp k r ⋙ (S.gridDiagram (r + k)).obj j :=
  NatIso.ofComponents
    (fun x ↦ S.diagram.mapIso ((gridSplitSwapIso r k).app (j, (x.2, x.1))).symm) fun {x y} f ↦ by
    have h := congrArg S.diagram.map ((gridSplitSwapIso r k).inv.naturality
      (CategoryTheory.Prod.mkHom (𝟙 j) (CategoryTheory.Prod.mkHom f.2 f.1) :
        (j, (x.2, x.1)) ⟶ (j, (y.2, y.1))))
    rw [S.diagram.map_comp, S.diagram.map_comp] at h
    exact (congrArg (· ≫ _) (S.uncurry_map_comp_gridDiagram k r (gridsAt k j) f)).trans h

variable {k r} {j : SegalGamma} {K X : SSet.{0}} {q : K ⟶ nerve (MultiSimplex k)ᵒᵖ}
  {p : X ⟶ nerve (MultiSimplex r)ᵒᵖ}

/-- A section of grids of algebras of a shape as a section of grids over the product, the
directions of the shape in front. -/
noncomputable def leadingJoin (s : NerveSection q (((S.shapeAlgebras p).gridDiagram k).obj j)) :
    NerveSection (pairMap q p ≫ nerveMap (joinLeadingOp k r))
      ((S.gridDiagram (r + k)).obj j) :=
  ofComp ((NerveSection.unpack (F := gridsAt k j ⋙ S.gridDiagram r) (E := inertEdges p) s).push
    (S.gridLeadingIso k r j).hom)

/-- A section joined in front is an equivalence at a pair of an equivalence and an inert edge. -/
theorem isEquivalenceEdge_leadingJoin
    (s : NerveSection q (((S.shapeAlgebras p).gridDiagram k).obj j)) {e : K _⦋1⦌}
    (he : SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (s.app (m := op ⦋1⦌) e))) {f : X _⦋1⦌}
    (hf : f ∈ inertEdges p) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' ((S.leadingJoin s).app (m := op ⦋1⦌)
      ((e, f) : (K ⊗ X) _⦋1⦌))) :=
  SSet.isEquivalenceEdge_mk'_app (NerveSection.isEquivalenceEdge_unpack_pair
    (F := gridsAt k j ⋙ S.gridDiagram r) (fun _ _ ↦ S.isQuasicategory _) s he hf) _

/-- A section over the product, the shape in front, inverts the inert edges of the shape at the
vertices. -/
def InvertsLeading
    (T : NerveSection (pairMap q p ≫ nerveMap (joinLeadingOp k r))
      ((S.gridDiagram (r + k)).obj j)) : Prop :=
  ∀ (v : K _⦋0⦌), ∀ e ∈ inertEdges p, SSet.IsEquivalenceEdge_o (SSet.Edge.mk'
    (T.app (m := op ⦋1⦌) ((K.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v, e) : (K ⊗ X) _⦋1⦌)))

theorem invertsLeading_leadingJoin
    (s : NerveSection q (((S.shapeAlgebras p).gridDiagram k).obj j)) :
    S.InvertsLeading (S.leadingJoin s) :=
  fun v _ he ↦ SSet.isEquivalenceEdge_mk'_app
    (InvertsAtVertices.unpack (F := gridsAt k j ⋙ S.gridDiagram r) s v _ he) _

variable {S}

theorem InvertsLeading.invertsAtVertices
    {T : NerveSection (pairMap q p ≫ nerveMap (joinLeadingOp k r))
      ((S.gridDiagram (r + k)).obj j)}
    (hT : S.InvertsLeading T) :
    InvertsAtVertices (F := gridsAt k j ⋙ S.gridDiagram r) (inertEdges p)
      ((toComp T).push (S.gridLeadingIso k r j).inv) :=
  fun v e he ↦ SSet.isEquivalenceEdge_mk'_app (hT v e he) _

variable (S)

/-- A section over the product, the shape in front, as a section of grids of algebras of the
shape. -/
noncomputable def leadingSplit
    (T : NerveSection (pairMap q p ≫ nerveMap (joinLeadingOp k r))
      ((S.gridDiagram (r + k)).obj j))
    (hT : S.InvertsLeading T) : NerveSection q (((S.shapeAlgebras p).gridDiagram k).obj j) :=
  NerveSection.pack (F := gridsAt k j ⋙ S.gridDiagram r) _ hT.invertsAtVertices

/-- Every section over the product inverting the inert edges of the shape is joined from one. -/
theorem leadingJoin_leadingSplit
    (T : NerveSection (pairMap q p ≫ nerveMap (joinLeadingOp k r))
      ((S.gridDiagram (r + k)).obj j))
    (hT : S.InvertsLeading T) : S.leadingJoin (S.leadingSplit T hT) = T := by
  refine NerveSection.ext (funext fun m ↦ funext fun z ↦ ?_)
  refine (congrArg (((S.gridLeadingIso k r j).hom.app _).app m)
    (congrArg (fun R : NerveSection (pairMap q p) _ ↦ R.app z)
      (NerveSection.unpack_pack (F := gridsAt k j ⋙ S.gridDiagram r) _
        hT.invertsAtVertices))).trans ?_
  exact ConcreteCategory.congr_hom
    (NatTrans.congr_app ((S.gridLeadingIso k r j).inv_hom_id_app _) m) _

/-- A section over grids of algebras of a shape is determined by its join in front. -/
theorem leadingJoin_injective :
    Function.Injective (S.leadingJoin (j := j) (q := q) (p := p)) := fun s s' h ↦ by
  refine NerveSection.unpack_injective (F := gridsAt k j ⋙ S.gridDiagram r)
    (NerveSection.ext (funext fun m ↦ funext fun z ↦ ?_))
  have e := congrArg ((((S.gridLeadingIso k r j).inv.app (chain (pairMap q p) z).right)).app m)
    (congrArg (fun R : NerveSection (pairMap q p ≫ nerveMap (joinLeadingOp k r))
      ((S.gridDiagram (r + k)).obj j) ↦ R.app z) h)
  have hid : ∀ v, (((S.gridLeadingIso k r j).inv.app (chain (pairMap q p) z).right)).app m
      ((((S.gridLeadingIso k r j).hom.app (chain (pairMap q p) z).right)).app m v) = v := fun v ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app
      ((S.gridLeadingIso k r j).hom_inv_id_app (chain (pairMap q p) z).right) m) v
  exact (hid _).symm.trans (e.trans (hid _))

end SymmetricMonoidalQuasicategory

/-- Equivalent sections of grids of algebras of a shape join in front to equivalent sections. -/
theorem NerveSection.IsEquivalentTo.leadingJoin {S : SymmetricMonoidalQuasicategory.{u}}
    {k r : ℕ} {j : SegalGamma} {K X : SSet.{0}} {q : K ⟶ nerve (MultiSimplex k)ᵒᵖ}
    {p : X ⟶ nerve (MultiSimplex r)ᵒᵖ}
    {s s' : NerveSection q (((S.shapeAlgebras p).gridDiagram k).obj j)}
    (h : s.IsEquivalentTo s'.app) :
    (S.leadingJoin s).IsEquivalentTo (S.leadingJoin s').app := by
  obtain ⟨H, h₀, h₁, hH⟩ := NerveSection.IsEquivalentTo.push
    (h.unpack (F := SegalGamma.gridsAt k j ⋙ S.gridDiagram r) fun _ _ ↦ S.isQuasicategory _)
    (S.gridLeadingIso k r j).hom
  exact ⟨NerveSection.ofComp H, h₀, h₁, hH⟩

end Canon
