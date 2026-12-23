import Canon.Bridge.Proofs.HigherCat.PointedMorita.Fold.DiscsFoldShape
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Fold.DiscsFoldRule
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Fold.DiscsSection
import Canon.Other.Proofs.HigherCategory.Morita.Category

/-!
# Folded algebras over the maps into a pair of simplices

An inert map over `k` matches the points of the folded grids. So an algebra over planar discs,
read through a lift to the rule of folded discs and pushed along the folding onto the pairs of
edges, is a section over the maps into `k` which sends inert maps to equivalences; these sections
commute with changes of `k`.

## Main definitions

* `Canon.FoldGrid.foldedSection`

## Main results

* `Canon.FoldGrid.isInert_count_map`
* `Canon.FoldGrid.preservesCocartesian_foldedSection`
* `Canon.FoldGrid.pullback_foldedSection`
-/

open CategoryTheory Opposite Simplicial

universe u

namespace Canon

namespace FoldGrid

variable {k k' : MultiSimplex 2} (U : LowerSet (∀ i, Fin ((k i).len + 1))) {a b : (Over k)ᵒᵖ}
  (f : a ⟶ b)

theorem corners_eq_of_isInert (hf : MultiSimplex.IsInert f.unop.left)
    {β : Fin (∏ i, (a.unop.left i).len)} {γ : Fin (∏ i, (b.unop.left i).len)}
    (h : ((SegalGamma.ofSimplices 2).map ((Over.forget k).op.map f)).toFun β = some γ) :
    low a.unop β = low b.unop γ ∧ high a.unop β = high b.unop γ := by
  have e : ∀ i, (finPiFinEquiv.symm β i).castSucc =
      (f.unop.left i).toOrderHom (finPiFinEquiv.symm γ i).castSucc ∧
      (finPiFinEquiv.symm β i).succ =
        (f.unop.left i).toOrderHom (finPiFinEquiv.symm γ i).succ := fun i ↦ by
    have h₁ := (covers_of_map_eq f h i).1
    have h₂ := (covers_of_map_eq f h i).2
    have h₃ := hf i (finPiFinEquiv.symm γ i)
    constructor <;> apply Fin.ext <;> simp only [Fin.val_castSucc, Fin.val_succ] <;> omega
  exact ⟨funext fun i ↦ (congrArg (a.unop.hom i).toOrderHom (e i).1).trans (comp_hom_apply f i _),
    funext fun i ↦ (congrArg (a.unop.hom i).toOrderHom (e i).2).trans (comp_hom_apply f i _)⟩

/-- A map matching the cells of two folded grids and their types matches the points. -/
theorem isInert_count_map_of {X Y : FoldGrid} (g : X ⟶ Y)
    (h : ∀ t, ∃ q, g.toFun q = some t ∧ (∀ q', g.toFun q' = some t → q' = q) ∧
      (t.1 ∉ Y.inner → q.1 ∉ X.inner)) : SegalGamma.IsInert (count.map g) := by
  intro j
  obtain ⟨w, rfl⟩ := Y.index.surjective j
  obtain ⟨q, hq, huniq, hinner⟩ := h w.1.1
  let p : X.Point := ⟨(q, w.1.2), fun e ↦ g.fold _ _ hq (w.2 e)⟩
  have hp : pointMap g p = some w := by
    simp only [pointMap, p, hq, Option.map_some, Option.some.injEq]
    split_ifs with hw
    · rfl
    · refine Subtype.ext (Prod.ext rfl ?_)
      cases hs : w.1.2
      · exact absurd (w.2 hs) hw
      · rfl
  refine ⟨X.index p, (count_map_toFun g p).trans (congrArg (Option.map Y.index) hp), fun i hi ↦ ?_⟩
  obtain ⟨p', rfl⟩ := X.index.surjective i
  replace hi : pointMap g p' = some w :=
    Option.map_injective Y.index.injective ((count_map_toFun g p').symm.trans hi)
  have hcell : p'.1.1 = q := huniq _ (exists_of_pointMap_eq_some hi)
  refine congrArg X.index (Subtype.ext (Prod.ext hcell ?_))
  have e := exists_of_pointMap_eq_some hi
  simp only [pointMap, e, Option.map_some, Option.some.injEq] at hi
  by_cases hw : w.1.1.1 ∈ Y.inner
  · rw [dif_pos hw] at hi
    exact congrArg (fun x : Y.Point ↦ x.1.2) hi
  · rw [dif_neg hw] at hi
    have hsign : true = w.1.2 := congrArg (fun x : Y.Point ↦ x.1.2) hi
    show p'.1.2 = w.1.2
    cases hs : p'.1.2
    · exact absurd (hcell ▸ p'.2 hs) (hinner hw)
    · exact hsign

/-- **An inert map over `k` matches the points of the folded grids.** -/
theorem isInert_count_map (hf : MultiSimplex.IsInert f.unop.left) :
    SegalGamma.IsInert (count.map ((ofLower U).map f)) := by
  refine isInert_count_map_of ((ofLower U).map f) fun (t : (lowerGrid U b.unop).Cell) ↦ ?_
  obtain ⟨β, hβ, huniq⟩ := Bordism.FamilyBoxes.isInert_ofSimplicesHom hf (cellEdge t)
  obtain ⟨hlow, hhigh⟩ := corners_eq_of_isInert f hf hβ
  have hmem : low a.unop β ∈ U := hlow ▸ low_cellEdge_mem t
  refine ⟨edgeCell β hmem, Option.map_injective (cellEdge_injective b.unop)
    ((map_lowerMap U f _).trans ((congrArg _ (cellEdge_edgeCell β hmem)).trans hβ)),
    fun q' h ↦ cellEdge_injective a.unop ((huniq _ (map_eq_of_lowerMap U f h)).trans
      (cellEdge_edgeCell β hmem).symm), fun ht hq ↦ ht ?_⟩
  have := (mem_inner_iff (edgeCell β hmem)).1 hq
  rw [cellEdge_edgeCell, hhigh] at this
  exact (mem_inner_iff t).2 this

variable {S : SymmetricMonoidalQuasicategory.{u}}
  (A : NerveSection (nerveMap count) S.diagram)

/-- A section over folded grids read over the maps into `k` and pushed onto the pairs of edges. -/
noncomputable def foldedSection :
    NerveSection (nerveMap (Over.forget k).op) ((S.gridDiagram 2).obj (SegalGamma.mk 1)) :=
  (NerveSection.toComp (q := nerveMap (Over.forget k).op) (G₀ := SegalGamma.ofSimplices 2)
    (NerveSection.pushAlong (K := 𝟭 SegalGamma) (G := ofLower U ⋙ count)
      (A.restrictAlong (ofLower U) rfl) (foldEdges U))).push (inv (S.oneLabel 2))

/-- A folded section sends inert maps to equivalences when the section over folded grids does. -/
theorem preservesCocartesian_foldedSection
    (hA : ∀ e : ComposableArrows FoldGrid 1, SegalGamma.IsInert (count.map e.hom) →
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (A.app (m := op ⦋1⦌) e))) :
    (foldedSection U A).PreservesCocartesian (MultiSimplex.inert 2) := fun e _ he ↦
  SSet.isEquivalenceEdge_mk'_app (SSet.isEquivalenceEdge_mk'_app
    (hA (e ⋙ ofLower U) (isInert_count_map U e.hom he)) _) _

/-- **Folded sections commute with changes of `k`.** -/
theorem pullback_foldedSection (g : k' ⟶ k) :
    ((foldedSection U A).pullback (nerveMap (Over.map g).op) :
      NerveSection (nerveMap (Over.forget k').op) ((S.gridDiagram 2).obj (SegalGamma.mk 1))) =
      foldedSection (pullLower U g) A :=
  NerveSection.ext (funext fun _ ↦ funext fun _ ↦ rfl)

end FoldGrid

end Canon
