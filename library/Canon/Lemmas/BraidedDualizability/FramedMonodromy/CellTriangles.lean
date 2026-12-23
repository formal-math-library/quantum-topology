/-
Triangles of cells with empty boundary give relations between monodromies.
-/
import Canon.Lemmas.BraidedDualizability.FramedMonodromy.CellMonodromy
import Canon.Lemmas.HigherCat.LoopActionUnit

/-!
# Triangles of cells and monodromy

A triangle of cells of `F⟨1⟩` with its corners at closed cells lifts to a triangle of closed
cells when the simplices with empty boundary form a componentwise inclusion. So the monodromies
of paths over its edges compose, whatever the lifts of the edges are.

## Main results

* `BraidedDualizability.FFT.map_homOfPath_comp_of_triangle`: the monodromy of the long edge is
  the composite of those of the two short ones.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace

namespace BraidedDualizability.FFT

variable (k : ℕ) {F B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + k)}

/-- A cell with unit faces has empty boundary. -/
theorem hasEmptyBoundary_of_hasUnitFaces {K : Fin 1 → SimplexCategory}
    {p : ((F.obj (1 : ℕ)).obj (op (loopIndex k K))) _⦋0⦌}
    (h : closedCells.HasUnitFaces k F K p) :
    HasEmptyBoundary k F (1 : ℕ) (op (loopIndex k K)) (op ⦋0⦌) p := fun M' φ i hi hφ =>
  ((h M'.unop φ.unop i hi hφ).trans (congrArg (fun t => t.app (op ⦋0⦌) p)
    ((noEntries F (1 : ℕ)).naturality φ).symm)).symm

/-- The cell under the object of a closed cell is that of the closed cell, read there. -/
theorem toCell_app_objZero_ofCell (p : ((F.obj (1 : ℕ)).obj (op (loopIndex k (zeroIndex 1)))) _⦋0⦌)
    (hp : closedCells.HasUnitFaces k F (zeroIndex 1) p) (K : Fin 1 → SimplexCategory) :
    (closedCells.toCell k F K).app (op ⦋0⦌)
        (((closedCells k F).map (toZero K).op).app (op ⦋0⦌)
          (closedCells.ofCell k F (zeroIndex 1) p hp)) =
      ((F.obj (1 : ℕ)).map (loopIndexMap k (toZero K)).op).app (op ⦋0⦌) p :=
  (congrArg (fun t => t.app (op ⦋0⦌) (closedCells.ofCell k F (zeroIndex 1) p hp))
    (relLooping_toCell_naturality k (F.map (SegalGamma.unitHom (1 : ℕ))) (toZero K))).trans
    (congrArg (((F.obj (1 : ℕ)).map (loopIndexMap k (toZero K)).op).app (op ⦋0⦌))
      (closedCells.toCell_ofCell k F _ p hp))

/-- The cell under the object of a closed cell has empty boundary. -/
theorem toCell_app_objZero_ofCell_mem
    (p : ((F.obj (1 : ℕ)).obj (op (loopIndex k (zeroIndex 1)))) _⦋0⦌)
    (hp : closedCells.HasUnitFaces k F (zeroIndex 1) p) (K : Fin 1 → SimplexCategory) :
    (closedCells.toCell k F K).app (op ⦋0⦌)
        (((closedCells k F).map (toZero K).op).app (op ⦋0⦌)
          (closedCells.ofCell k F (zeroIndex 1) p hp)) ∈
      Set.range ((((emptyBoundaryIncl k F).app (1 : ℕ)).app _).app (op ⦋0⦌)) :=
  ⟨⟨_, (hasEmptyBoundary_of_hasUnitFaces k hp).map (loopIndexMap k (toZero K)).op⟩,
    (toCell_app_objZero_ofCell k p hp K).symm⟩

/-- A triangle of cells with its corners at cells with unit faces lifts to a triangle of closed
cells with its corners at the closed cells on them. -/
theorem exists_triangle
    (hmono : ∀ M, IsComponentwiseMono (((emptyBoundaryIncl k F).app (1 : ℕ)).app M))
    {K : Fin 1 → SimplexCategory} (hK : K = zeroIndex 1)
    (p : (Δ[2] : SSet.{u}) _⦋0⦌ → ((F.obj (1 : ℕ)).obj (op (loopIndex k (zeroIndex 1)))) _⦋0⦌)
    (hp : ∀ w, closedCells.HasUnitFaces k F (zeroIndex 1) (p w))
    (τ : Δ[2] ⟶ (F.obj (1 : ℕ)).obj (op (loopIndex k K)))
    (hτ : ∀ w, τ.app (op ⦋0⦌) w = ((F.obj (1 : ℕ)).map
      (eqToHom (congrArg (fun L => op (loopIndex k L)) hK.symm))).app (op ⦋0⦌) (p w)) :
    ∃ T : Δ[2] ⟶ (closedCells k F).obj (op K), T ≫ closedCells.toCell k F K = τ ∧
      ∀ w, T.app (op ⦋0⦌) w = ((closedCells k F).map (eqToHom (congrArg op hK.symm))).app (op ⦋0⦌)
        (closedCells.ofCell k F _ (p w) (hp w)) := by
  subst hK
  simp only [eqToHom_refl, CategoryTheory.Functor.map_id] at hτ ⊢
  -- the whole triangle has empty boundary, as a corner has
  let s := SSet.stdSimplex.objEquiv.symm (𝟙 ⦋2⦌)
  obtain ⟨⟨_, hE⟩, rfl⟩ : τ.app (op ⦋2⦌) s ∈
      Set.range ((((emptyBoundaryIncl k F).app (1 : ℕ)).app _).app (op ⦋2⦌)) := by
    refine (hmono _).2 _ _ (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0) ?_
    rw [← NatTrans.naturality_apply τ, hτ]
    exact ⟨⟨_, hasEmptyBoundary_of_hasUnitFaces k (hp _)⟩, rfl⟩
  obtain ⟨T, hT₁, hT₂⟩ := relLooping.exists_lift k (F.map (SegalGamma.unitHom (1 : ℕ)))
    (zeroIndex 1) τ (τ ≫ (F.map (SegalGamma.zeroHom (1 : ℕ))).app _) fun L φ i hi hφ => by
      refine SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans ?_)
      refine Eq.trans ?_ ((SSet.yonedaEquiv_comp _ _).trans (congrArg _
        ((SSet.yonedaEquiv_comp _ _).trans (congrArg _ (SSet.yonedaEquiv_comp _ _))))).symm
      exact (hE (op L) φ.op i hi hφ).symm.trans
        (congrArg (fun t => t.app (op ⦋2⦌) (τ.app (op ⦋2⦌) s))
          ((noEntries F (1 : ℕ)).naturality φ.op))
  refine ⟨T, hT₁, fun w => ?_⟩
  exact (hT₂ w (p w) (closedCells.unitCell F _ (p w)) (hτ w)
    (congrArg (((F.map (SegalGamma.zeroHom (1 : ℕ))).app _).app _) (hτ w)) (hp w)).trans
      (closedCells.ofCell_eq_ofParallel k F _ (p w) (hp w)).symm

/-- If the cells under three paths of closed cells are the edges of a triangle of cells, the
monodromy of the path on the edge opposite to the middle corner is the composite of the other
two. -/
theorem map_homOfPath_comp_of_triangle (α : F ⟶ B)
    (kB : ∀ (m : SegalGamma) M, SSet.KanComplex ((B.obj m).obj M))
    {e : (F.obj (0 : ℕ)).Obj} (P : Contraction (F.obj (0 : ℕ)) e)
    (hmono : ∀ M, IsComponentwiseMono (((emptyBoundaryIncl k F).app (1 : ℕ)).app M))
    {p : Fin 3 → ((F.obj (1 : ℕ)).obj (op (loopIndex k (zeroIndex 1)))) _⦋0⦌}
    (hp : ∀ i, closedCells.HasUnitFaces k F (zeroIndex 1) (p i))
    (τ : Δ[2] ⟶ (F.obj (1 : ℕ)).obj (op (loopIndex k ((consFunctor 0).obj (⦋0⦌, zeroIndex 0)))))
    (hτ : ∀ i, τ.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm i) = ((F.obj (1 : ℕ)).map
      (loopIndexMap k (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0)))).op).app (op ⦋0⦌) (p i))
    {q r s : Δ[1] ⟶ (closedCells k F).zeroSlice _⦋0⦌}
    (hq : ∀ i : Fin 2, intervalVertex i ≫ q = SSet.const ((closedCells k F).objZero
      (closedCells.ofCell k F _ (p (![0, 1] i)) (hp _))))
    (hr : ∀ i : Fin 2, intervalVertex i ≫ r = SSet.const ((closedCells k F).objZero
      (closedCells.ofCell k F _ (p (![1, 2] i)) (hp _))))
    (hs : ∀ i : Fin 2, intervalVertex i ≫ s = SSet.const ((closedCells k F).objZero
      (closedCells.ofCell k F _ (p (![0, 2] i)) (hp _))))
    (cq : q ≫ closedCells.toCell k F _ = SSet.stdSimplex.δ 2 ≫ τ)
    (cr : r ≫ closedCells.toCell k F _ = SSet.stdSimplex.δ 0 ≫ τ)
    (cs : s ≫ closedCells.toCell k F _ = SSet.stdSimplex.δ 1 ≫ τ) :
    (hoCat.map (closedCellsMap k α)).map (hoCat.homOfPath q (hq 0) (hq 1)) ≫
        (hoCat.map (closedCellsMap k α)).map (hoCat.homOfPath r (hr 0) (hr 1)) =
      (hoCat.map (closedCellsMap k α)).map (hoCat.homOfPath s (hs 0) (hs 1)) := by
  let K₀ : Fin 1 → SimplexCategory := (consFunctor 0).obj (⦋0⦌, zeroIndex 0)
  have hK : K₀ = zeroIndex 1 := funext fun i => by fin_cases i; rfl
  have hz : eqToHom (congrArg op hK.symm) = (toZero K₀).op :=
    Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _)
  have hz' : eqToHom (congrArg (fun L => op (loopIndex k L)) hK.symm) =
      (loopIndexMap k (toZero K₀)).op := by
    clear_value K₀
    subst hK
    rw [hom_zeroIndex_ext (toZero _) (𝟙 _), loopIndexMap_id]
    rfl
  obtain ⟨T, hT, hv⟩ := exists_triangle k hmono hK
    (fun w => p (SSet.stdSimplex.obj₀Equiv w)) (fun w => hp _) τ fun w => by
      obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective w
      rw [Equiv.apply_symm_apply, hz']
      exact hτ i
  rw [hz] at hv
  have hedge : ∀ (j : Fin 3) (i : Fin 2), intervalVertex i ≫ SSet.stdSimplex.δ j ≫ T =
      SSet.const ((closedCells k F).objZero
        (closedCells.ofCell k F _ (p (j.succAbove i)) (hp _))) := fun j i =>
    (Category.assoc _ _ _).symm.trans (SSet.yonedaEquiv.injective
      (((SSet.yonedaEquiv_comp _ _).trans (hv _)).trans (SSet.yonedaEquiv_const _).symm))
  have hcell : ∀ (j : Fin 3), (SSet.stdSimplex.δ j ≫ T) ≫ closedCells.toCell k F K₀ =
      SSet.stdSimplex.δ j ≫ τ := fun j =>
    (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hT)
  have e₂ := map_homOfPath_eq_of_toCell_eq k α kB P hmono
    (x := closedCells.ofCell k F _ (p 0) (hp 0))
    (y := closedCells.ofCell k F _ (p 1) (hp 1)) (toCell_app_objZero_ofCell_mem k _ (hp 0) K₀)
    (hq 0) (hq 1) (hedge 2 0) (hedge 2 1) (cq.trans (hcell 2).symm)
  have e₀ := map_homOfPath_eq_of_toCell_eq k α kB P hmono
    (x := closedCells.ofCell k F _ (p 1) (hp 1))
    (y := closedCells.ofCell k F _ (p 2) (hp 2)) (toCell_app_objZero_ofCell_mem k _ (hp 1) K₀)
    (hr 0) (hr 1) (hedge 0 0) (hedge 0 1) (cr.trans (hcell 0).symm)
  have e₁ := map_homOfPath_eq_of_toCell_eq k α kB P hmono
    (x := closedCells.ofCell k F _ (p 0) (hp 0))
    (y := closedCells.ofCell k F _ (p 2) (hp 2)) (toCell_app_objZero_ofCell_mem k _ (hp 0) K₀)
    (hs 0) (hs 1) (hedge 1 0) (hedge 1 1) (cs.trans (hcell 1).symm)
  exact (congrArg₂ (· ≫ ·) e₂ e₀).trans (((hoCat.map (closedCellsMap k α)).map_comp _ _).symm.trans
    ((congrArg _ (homOfPath_comp T _ _ _ rfl rfl rfl _ _ _ _ _ _)).trans e₁.symm))

end BraidedDualizability.FFT
