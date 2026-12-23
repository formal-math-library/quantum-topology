/-
Detection of pointed actions on edges with one component degenerate.
-/
import Canon.Lemmas.InfinityCat.FreeModuleArrowsRestriction
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.SmallTracks

/-!
# Detection of pointed actions along lines

A map on small families and `L` over the smash product is a pointed action as soon as it has
coCartesian values on the inert edges of the module colour, on all edges at the families of
algebra colours, on forgetting the module point and on the projections to it, and on the inert
edges of small families at one vertex with an edge to every vertex: at the algebra colours the
inert edges spread from that vertex along the squares, and the tracks detect the others (Lurie,
*Higher algebra*, 4.2.2.9).

## Main results

* `FieldTheoryResults.DefectTriple.isPointedAction_of_lines`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat ChainFactorization
open SSet.Truncated (HomotopyCategory)
open InfinityCat.LocalizationExistence (pairEdge pairCompStruct homMk_square)

noncomputable section

namespace FieldTheoryResults.DefectTriple

open SplitFamily

variable {L E V : SSet.{u}}

/-- The end of the tracks of an inert edge is inert. -/
theorem isCoCartesianEdge_smallDrop_end {e : (nerve SmallFamily.{u}) _⦋1⦌}
    (he : IsCoCartesianEdge moduleEnvelope ((smallInclusion ≫ nerveMap splitInclusion).app _ e)) :
    IsCoCartesianEdge moduleEnvelope ((smallInclusion ≫ nerveMap splitInclusion).app _
      (smallDrop.app _ ((SSet.const (stdSimplex.obj₀Equiv.symm 1) :
        nerve SmallFamily.{u} ⟶ Δ[1]).app _ e, e))) := by
  obtain ⟨X, Y, φ, rfl⟩ := ComposableArrows.mk₁_surjective e
  change IsCoCartesianEdge moduleEnvelope ((nerveMap splitInclusion).app _
    (smallInclusion.app _ (ComposableArrows.mk₁ φ))) at he
  rw [CategoryTheory.nerveMap_app_mk₁, CategoryTheory.nerveMap_app_mk₁] at he
  change IsCoCartesianEdge moduleEnvelope ((nerveMap splitInclusion).app _
    (smallInclusion.app _ _))
  rw [show smallInclusion.app (op ⦋1⦌) (smallDrop.app _ ((SSet.const
      (stdSimplex.obj₀Equiv.symm 1) : nerve SmallFamily.{u} ⟶ Δ[1]).app _
        (ComposableArrows.mk₁ φ), ComposableArrows.mk₁ φ)) =
      ComposableArrows.mk₁ (dropModules.map φ.hom) from
    (congrArg (fun g => g.app (op ⦋1⦌) (smallInclusion.app _ (ComposableArrows.mk₁ φ)))
      (HigherCat.nerveHomotopyMap_ι₁ dropUnit.{u})).trans
        ((congrArg ((nerveMap dropModules.{u}).app (op ⦋1⦌))
          (CategoryTheory.nerveMap_app_mk₁ isSmall.ι φ)).trans
            (CategoryTheory.nerveMap_app_mk₁ dropModules φ.hom)),
    CategoryTheory.nerveMap_app_mk₁]
  exact isCoCartesianEdge_dropModules_map φ.hom he

variable {q : V ⟶ NFin.{u}} {t : L ⟶ E} {p : E ⟶ NFin.{u}}

/-- **Pointed actions are detected along lines.** -/
theorem isPointedAction_of_lines [IsSymmetricMonoidal q] [Quasicategory L]
    (g : nerve SmallFamily.{u} ⊗ L ⟶ V) (hg : g ≫ q = smallProj t p) (N : Set (L _⦋1⦌))
    (hB : ∀ l ∈ N, IsCoCartesianEdge q
      (g.app _ ((nerve SmallFamily.{u}).σ 0 (nerveEquiv.symm smallModule), l)))
    (hmark : ∀ x : SmallFamily.{u}, IsAlgebraFamily x.obj → ∀ l : L _⦋1⦌, IsCoCartesianEdge q
      (g.app _ ((nerve SmallFamily.{u}).σ 0 (nerveEquiv.symm x), l)))
    (hdrop : ∀ (x : SmallFamily.{u}) (h : L _⦋0⦌),
      IsCoCartesianEdge q (g.app _ (toSmallDrop x, L.σ 0 h)))
    (hpoint : ∀ k c, IsCoCartesianEdge q (g.app _ (smallPointEdge k c).edge))
    (z : L _⦋0⦌) (hz : ∀ h : L _⦋0⦌, Nonempty (Edge z h))
    (hstart : ∀ e : (nerve SmallFamily.{u}) _⦋1⦌,
      IsCoCartesianEdge moduleEnvelope ((smallInclusion ≫ nerveMap splitInclusion).app _ e) →
        IsCoCartesianEdge q (g.app _ (e, L.σ 0 z))) :
    IsPointedAction q N Set.univ g := by
  refine ⟨fun e l hl he => ?_, fun x hx l _ => hmark x hx l⟩
  have hq := (IsSymmetricMonoidal.isCoCartesianFibration (p := q)).1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : Quasicategory V := quasicategory_of_innerFibration q
  refine isCoCartesianEdge_of_smallTracks g hg (smallTracks L ≫ g)
    (by rw [Category.assoc, hg])
    (by rw [← Category.assoc, endIncl_zero_smallTracks, Category.id_comp])
    (fun k => ?_) hpoint e l he ?_ (hB l hl)
  · refine (congrArg (IsCoCartesianEdge q) ?_).mpr (hdrop (nerveEquiv k.1) k.2)
    exact (cylinderEdge_comp _ g k).trans (congrArg (g.app _) (cylinderEdge_smallTracks k))
  -- the end of the tracks, an inert edge between families of algebra colours
  let e' := smallDrop.app (op ⦋1⦌) ((SSet.const (stdSimplex.obj₀Equiv.symm 1) :
    nerve SmallFamily.{u} ⟶ Δ[1]).app _ e, e)
  change IsCoCartesianEdge q (g.app _ (e', l))
  have he' : IsCoCartesianEdge moduleEnvelope
      ((smallInclusion ≫ nerveMap splitInclusion).app _ e') := isCoCartesianEdge_smallDrop_end he
  have hm : e' ∈ smallAlgebra.obj (op ⦋1⦌) := smallDrop_end_mem e
  obtain ⟨x, y, φ, hφ⟩ := ComposableArrows.mk₁_surjective e'
  clear_value e'
  subst hφ
  have hx : IsAlgebraFamily x.obj := hm (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
  have hy : IsAlgebraFamily y.obj := hm (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)
  let a := L.δ 1 l
  let b := L.δ 0 l
  let me := nerve.edgeMk (C := SmallFamily.{u}) φ
  obtain ⟨ε⟩ := hz a
  -- the values at `a` by the square over `z ⟶ a`
  let g₁ := (pairEdge me (Edge.id z)).map g
  let g₂ := (pairEdge (Edge.id (nerveEquiv.symm y)) ε).map g
  let g₃ := (pairEdge (Edge.id (nerveEquiv.symm x)) ε).map g
  let g₄ := (pairEdge me (Edge.id a)).map g
  obtain ⟨k, hk⟩ := TwoCells.exists_homMk_eq
    (HomotopyCategory.homMk g₁.toTruncated ≫ HomotopyCategory.homMk g₂.toTruncated)
  have hkc : IsCoCartesianEdge q k.edge :=
    IsCoCartesianEdge.comp_of_homMk_eq hq (f := g₁) (g := g₂) hk.symm (hstart _ he')
      (hmark y hy ε.edge)
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff g₃ g₄ k).2
    ((homMk_square g me ε).symm.trans hk.symm)
  have h₄ : IsCoCartesianEdge q g₄.edge := by
    rw [← s.d₀]
    exact IsCoCartesianEdge.second_of_triangle hq s.simplex
      (s.d₂.symm ▸ hmark x hx ε.edge) (s.d₁.symm ▸ hkc)
  -- and then along `l`
  let g₅ := (pairEdge (Edge.id (nerveEquiv.symm y)) (Edge.mk' l)).map g
  let g₆ := (pairEdge me (Edge.mk' l)).map g
  have h₅ : IsCoCartesianEdge q g₅.edge := hmark y hy l
  have hc : HomotopyCategory.homMk g₄.toTruncated ≫ HomotopyCategory.homMk g₅.toTruncated =
      HomotopyCategory.homMk g₆.toTruncated :=
    HomotopyCategory.homMk_comp_homMk ((pairCompStruct (Edge.CompStruct.compId me)
      (Edge.CompStruct.idComp (Edge.mk' l))).map g).toTruncated
  exact (IsCoCartesianEdge.comp_of_homMk_eq hq hc h₄ h₅ :)

end FieldTheoryResults.DefectTriple

end
