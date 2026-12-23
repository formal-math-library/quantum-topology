import Canon.Lemmas.InfinityCat.LocalObjects.Precomposition
import Canon.Lemmas.FurtherNotions.InfinityCat.Generation
import Canon.Lemmas.SSet.ContractibleCompact

/-!
# Edges between objects without maps to a given object

If the spaces of maps from both ends of an edge to an object `z` are contractible, the edge is
orthogonal to the fat slice over `z`, so `z` is local for it.  Orthogonality passes from one side
of a pushout square to the parallel side.

## Main results

* `ComplementaryLemmas.isOrth_of_arrowsFill`: edges between objects without maps to `z`.
* `ComplementaryLemmas.isOrth_of_isPushoutSquare`: pushout squares.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat

noncomputable section

namespace ComplementaryLemmas

variable {C : SSet.{u}} [Quasicategory C] {v w z : C _⦋0⦌}

/-- If spheres of maps from `v` to `z` fill, there is exactly one class of families of such maps
for every parameter. -/
theorem nonempty_unique_constHom (h : ∀ n, ArrowsFill v z n) (M : SSet.{u}) :
    Nonempty (Unique (Truncated.HomotopyCategory.mk
        (V := (truncation 2).obj (SimplicialCategory.sHom M C))
        (MapEdge.mapVertex (SSet.const v)) ⟶
      Truncated.HomotopyCategory.mk (MapEdge.mapVertex (SSet.const z)))) := by
  have ht : trivialFibrations (toUnit (C.mapSpace v z)) :=
    (FurtherNotions.Generation.trivialFibrations_toUnit_homSpace_iff v z).2 h
  have hext := fun g₀ g₁ : M ⟶ C.mapSpace v z =>
    exists_extension_ends_of_contractible ht (⊥ : M.Subcomplex)
      (fst _ _ ≫ (⊥ : M.Subcomplex).ι ≫ g₀) g₀ g₁ (Subcomplex.isInitialBot.hom_ext _ _)
      (Subcomplex.isInitialBot.hom_ext _ _)
  have := ht (⊥ : M.Subcomplex).ι (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq (Subcomplex.isInitialBot.to (C.mapSpace v z)) (⊥ : M.Subcomplex).ι
    (toUnit (C.mapSpace v z)) (toUnit M) := ⟨toUnit_unique _ _⟩
  refine ⟨⟨⟨MappingClass.cls sq.lift⟩, fun a => ?_⟩⟩
  obtain ⟨g, rfl⟩ := MappingClass.exists_cls_eq a
  obtain ⟨H, -, h₀, h₁⟩ := hext g sq.lift
  exact MappingClass.cls_eq_cls_of_homotopy
    { h := H, h₀ := h₀, h₁ := h₁, rel := by ext _ ⟨⟨_, hx⟩, _⟩; simp at hx }

/-- An edge between objects whose spaces of maps to `z` are contractible is orthogonal to the fat
slice over `z`. -/
theorem isOrth_of_arrowsFill (e : Edge v w) (hv : ∀ n, ArrowsFill v z n)
    (hw : ∀ n, ArrowsFill w z n) :
    IsOrth (altSliceOver.forget (SSet.yonedaEquiv.symm z : Δ[0] ⟶ C))
      (SSet.yonedaEquiv.symm e.edge)
      (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1]) := by
  refine (isOrth_iff_bijective_constCls e z).2 fun M => ?_
  obtain ⟨hv'⟩ := nonempty_unique_constHom hv M
  obtain ⟨hw'⟩ := nonempty_unique_constHom hw M
  exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨default, Subsingleton.elim _ _⟩⟩

/-- In a pushout square the side parallel to an edge that is orthogonal to the fat slice over `z` is
orthogonal to it too. -/
theorem isOrth_of_isPushoutSquare (q : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ C) (z : C _⦋0⦌)
    (hq : IsPushoutSquare ((unitSquareTriangle 0 1).map q) ((unitSquareTriangle 1 0).map q))
    (h : IsOrth (altSliceOver.forget (SSet.yonedaEquiv.symm z : Δ[0] ⟶ C))
      (SSet.yonedaEquiv.symm ((unitSquareEdge 0 0 0 1).map q).edge)
      (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1])) :
    IsOrth (altSliceOver.forget (SSet.yonedaEquiv.symm z : Δ[0] ⟶ C))
      (SSet.yonedaEquiv.symm ((unitSquareEdge 1 0 1 1).map q).edge)
      (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1]) := by
  have hπ := LiftsHomotopiesFromOne.altSliceOver_forget z
  have hcol := (isPushoutSquare_iff_isColimitCocone q).1 hq
  have hx := ι₁_spanCollapse_comp q
  let k : (Λ[2, 0] : SSet.{u}) _⦋0⦌ := horn₂₀.ι₀₁.{u}.app _ (stdSimplex.obj₀Equiv.symm 1)
  have hbase : coneBase _ ≫ coneDesc _ _ hx = hornSpan ((unitSquareEdge 0 0 1 0).map q)
      ((unitSquareEdge 0 0 0 1).map q) :=
    (coneBase_coneDesc _ _ hx).trans (ι₀_spanCollapse_comp q)
  have hk : (SSet.const k : Δ[0] ⟶ Λ[2, 0]) =
      SSet.const (stdSimplex.obj₀Equiv.symm 1) ≫ horn₂₀.ι₀₁.{u} := (const_comp _ _).symm
  have hleg := IsOrth.leg hπ k (coneDesc _ _ hx) (by
    rw [hbase, hk]
    refine IsOrth.comp (hπ.isOrth_const_one _) (IsOrth.of_isPushout horn₂₀.isPushout ?_)
    rw [← KanHomotopy.const_zero_eq_δ_one]
    convert h using 1
    exact horn₂₀.isPushout.inr_desc _ _ _) (isOrth_coneBase _ _ hcol hx z)
  convert hleg using 1
  have hedge : coneEdge k ≫ coneDesc _ _ hx =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1]) ≫ horn₂₀.ι₀₁.{u} ▷ Δ[1] ≫
        spanCollapse ≫ q := by
    rw [coneEdge, coneDesc, Category.assoc, Limits.pushout.inl_desc, lift_whiskerRight_assoc, const_comp]
  rw [hedge, ← Category.assoc (horn₂₀.ι₀₁ ▷ _), ι₀₁_spanCollapse]
  refine SSet.yonedaEquiv.injective ?_
  rw [Equiv.apply_symm_apply]
  refine congrArg (q.app _) (Prod.ext ?_ ?_) <;>
    exact SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl

end ComplementaryLemmas
