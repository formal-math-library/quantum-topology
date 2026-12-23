/-
The monodromy of loops as a function on edges of cells.
-/
import Canon.Lemmas.Bordism.Higher.FramedEmptyBoundary
import Canon.Lemmas.BraidedDualizability.FramedMonodromy.CellTriangles
import Canon.Lemmas.BraidedDualizability.FramedMonodromy.EdgeCocycles

/-!
# Monodromy as a function on edges

Every edge of cells between closed cells lifts to a path of closed cells, when the simplices
with empty boundary form a componentwise inclusion, and all lifts have one monodromy after a map
into a functor with Kan levels. So at one closed cell monodromy is a function on edges, one on
the degenerate edge and multiplicative on triangles.

## Main results

* `BraidedDualizability.FFT.exists_edgeMonodromy`: the function.
-/

universe w u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace HigherBord

namespace BraidedDualizability.FFT

variable (k : ℕ) {F B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + k)}

/-- The index of the space of objects, written with a first entry. -/
abbrev objIndex : Fin 1 → SimplexCategory := (consFunctor 0).obj (⦋0⦌, zeroIndex 0)

/-- The index of the space of objects is the zero index. -/
theorem objIndex_eq : objIndex = zeroIndex 1 := funext fun i => by fin_cases i; rfl

/-- A cell read at the level of objects. -/
noncomputable abbrev objCell
    (p : ((F.obj (1 : ℕ)).obj (op (loopIndex k (zeroIndex 1)))) _⦋0⦌) :
    ((F.obj (1 : ℕ)).obj (op (loopIndex k objIndex))) _⦋0⦌ :=
  ((F.obj (1 : ℕ)).map (loopIndexMap k (toZero objIndex)).op).app (op ⦋0⦌) p

/-- The change to the level of objects is an identity of levels. -/
theorem eqToHom_eq_loopIndexMap {K : Fin 1 → SimplexCategory} (hK : K = zeroIndex 1) :
    eqToHom (congrArg (fun L => op (loopIndex k L)) hK.symm) =
      (loopIndexMap k (toZero K)).op := by
  subst hK
  rw [hom_zeroIndex_ext (toZero _) (𝟙 _), loopIndexMap_id]
  rfl

/-- An edge of cells between two closed cells lifts to a path of closed cells. -/
theorem exists_path_of_edge
    (hmono : ∀ M, IsComponentwiseMono (((emptyBoundaryIncl k F).app (1 : ℕ)).app M))
    (p : Fin 2 → ((F.obj (1 : ℕ)).obj (op (loopIndex k (zeroIndex 1)))) _⦋0⦌)
    (hp : ∀ i, closedCells.HasUnitFaces k F (zeroIndex 1) (p i))
    (γ : Δ[1] ⟶ (F.obj (1 : ℕ)).obj (op (loopIndex k objIndex)))
    (hγ : ∀ i, intervalVertex i ≫ γ = SSet.const (objCell k (p i))) :
    ∃ q : Δ[1] ⟶ (closedCells k F).zeroSlice _⦋0⦌,
      (∀ i, intervalVertex i ≫ q =
        SSet.const ((closedCells k F).objZero (closedCells.ofCell k F _ (p i) (hp i)))) ∧
      q ≫ closedCells.toCell k F _ = γ := by
  have hz : eqToHom (congrArg op objIndex_eq.symm) = (toZero objIndex).op :=
    Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _)
  have hv' : ∀ i : Fin 2, γ.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm i) = objCell k (p i) :=
    fun i => by
      have e := congrArg SSet.yonedaEquiv (hγ i)
      refine Eq.trans ?_ ((SSet.yonedaEquiv_comp _ _).symm.trans
        (e.trans (SSet.yonedaEquiv_const _)))
      exact congrArg (γ.app (op ⦋0⦌)) (SSet.yonedaEquiv_const _).symm
  obtain ⟨T, hT, hv⟩ := exists_triangle k hmono objIndex_eq
    (fun w => p (SSet.stdSimplex.obj₀Equiv ((SSet.stdSimplex.σ 0).app (op ⦋0⦌) w)))
    (fun _ => hp _) (SSet.stdSimplex.σ 0 ≫ γ) fun w => by
      rw [eqToHom_eq_loopIndexMap k objIndex_eq]
      exact (congrArg (γ.app (op ⦋0⦌)) (Equiv.symm_apply_apply _ _).symm).trans (hv' _)
  rw [hz] at hv
  refine ⟨SSet.stdSimplex.δ 0 ≫ T, fun i => ?_, ?_⟩
  · refine (Category.assoc _ _ _).symm.trans (SSet.yonedaEquiv.injective
      (((SSet.yonedaEquiv_comp _ _).trans (hv _)).trans (Eq.trans ?_
        (SSet.yonedaEquiv_const _).symm)))
    fin_cases i <;> rfl
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hT).trans ?_)
    rw [← Category.assoc, CosimplicialObject.δ_comp_σ_self' _ (by rfl), Category.id_comp]

/-- After a map into a functor with Kan levels monodromy is a function on edges of cells with
both ends at a closed cell, one on the degenerate edge and multiplicative on triangles. -/
theorem exists_edgeMonodromy (α : F ⟶ B)
    (kB : ∀ (m : SegalGamma) M, SSet.KanComplex ((B.obj m).obj M))
    {e : (F.obj (0 : ℕ)).Obj} (P : Contraction (F.obj (0 : ℕ)) e)
    (hmono : ∀ M, IsComponentwiseMono (((emptyBoundaryIncl k F).app (1 : ℕ)).app M))
    (p : ((F.obj (1 : ℕ)).obj (op (loopIndex k (zeroIndex 1)))) _⦋0⦌)
    (hp : closedCells.HasUnitFaces k F (zeroIndex 1) p) :
    ∃ μ : ((F.obj (1 : ℕ)).obj (op (loopIndex k objIndex))) _⦋1⦌ →
        End (hoCat.mk (objMap (closedCellsMap k α) (closedCells.ofCell k F _ p hp))),
      (∀ (q : Δ[1] ⟶ (closedCells k F).zeroSlice _⦋0⦌)
        (hq : ∀ i, intervalVertex i ≫ q =
          SSet.const ((closedCells k F).objZero (closedCells.ofCell k F _ p hp))),
        μ (SSet.yonedaEquiv (q ≫ closedCells.toCell k F _)) =
          (hoCat.map (closedCellsMap k α)).map (hoCat.homOfPath q (hq 0) (hq 1))) ∧
      μ (SSet.yonedaEquiv (SSet.const (objCell k p))) = 1 ∧
      ∀ τ : Δ[2] ⟶ (F.obj (1 : ℕ)).obj (op (loopIndex k objIndex)),
        (∀ v, τ.app (op ⦋0⦌) v = objCell k p) →
        μ (SSet.yonedaEquiv (SSet.stdSimplex.δ 1 ≫ τ)) =
          μ (SSet.yonedaEquiv (SSet.stdSimplex.δ 0 ≫ τ)) *
            μ (SSet.yonedaEquiv (SSet.stdSimplex.δ 2 ≫ τ)) := by
  classical
  let Lift := fun γ => ∃ q : Δ[1] ⟶ (closedCells k F).zeroSlice _⦋0⦌,
    (∀ i, intervalVertex i ≫ q =
      SSet.const ((closedCells k F).objZero (closedCells.ofCell k F _ p hp))) ∧
      SSet.yonedaEquiv (q ≫ closedCells.toCell k F _) = γ
  let μ : ((F.obj (1 : ℕ)).obj (op (loopIndex k objIndex))) _⦋1⦌ →
      End (hoCat.mk (objMap (closedCellsMap k α) (closedCells.ofCell k F _ p hp))) := fun γ =>
    if h : Lift γ then (hoCat.map (closedCellsMap k α)).map
      (hoCat.homOfPath h.choose (h.choose_spec.1 0) (h.choose_spec.1 1)) else 𝟙 _
  have hμ : ∀ (q : Δ[1] ⟶ (closedCells k F).zeroSlice _⦋0⦌)
      (hq : ∀ i, intervalVertex i ≫ q =
        SSet.const ((closedCells k F).objZero (closedCells.ofCell k F _ p hp))),
      μ (SSet.yonedaEquiv (q ≫ closedCells.toCell k F _)) =
        (hoCat.map (closedCellsMap k α)).map (hoCat.homOfPath q (hq 0) (hq 1)) := fun q hq => by
    have h : Lift (SSet.yonedaEquiv (q ≫ closedCells.toCell k F _)) := ⟨q, hq, rfl⟩
    refine (dif_pos h).trans ?_
    exact map_homOfPath_eq_of_toCell_eq k α kB P hmono
      (toCell_app_objZero_ofCell_mem k p hp objIndex) (h.choose_spec.1 0) (h.choose_spec.1 1)
      (hq 0) (hq 1) (SSet.yonedaEquiv.injective h.choose_spec.2)
  have hconst := toCell_app_objZero_ofCell k p hp objIndex
  refine ⟨μ, hμ, ?_, fun τ hτ => ?_⟩
  · have e : SSet.yonedaEquiv
        (SSet.const ((closedCells k F).objZero (closedCells.ofCell k F _ p hp)) ≫
          closedCells.toCell k F objIndex) =
        SSet.yonedaEquiv (SSet.const (objCell k p) : Δ[1] ⟶ _) :=
      congrArg SSet.yonedaEquiv ((SSet.const_comp _ _).trans (congrArg SSet.const hconst))
    refine (congrArg μ e).symm.trans ((hμ _ fun i => SSet.comp_const _ _).trans ?_)
    rw [homOfPath_const, CategoryTheory.Functor.map_id]
    rfl
  · have hedge : ∀ j : Fin 3, ∃ q : Δ[1] ⟶ (closedCells k F).zeroSlice _⦋0⦌,
        (∀ i, intervalVertex i ≫ q =
          SSet.const ((closedCells k F).objZero (closedCells.ofCell k F _ p hp))) ∧
        q ≫ closedCells.toCell k F _ = SSet.stdSimplex.δ j ≫ τ := fun j =>
      exists_path_of_edge k hmono (fun _ => p) (fun _ => hp) _ fun i =>
        (Category.assoc _ _ _).symm.trans (SSet.yonedaEquiv.injective
          (((SSet.yonedaEquiv_comp _ _).trans (hτ _)).trans (SSet.yonedaEquiv_const _).symm))
    choose q hq cq using hedge
    rw [← cq 0, ← cq 1, ← cq 2, hμ _ (hq 0), hμ _ (hq 1), hμ _ (hq 2)]
    exact (map_homOfPath_comp_of_triangle k α kB P hmono (p := fun _ => p) (fun _ => hp) τ
      (fun _ => hτ _) (hq 2) (hq 0) (hq 1) (cq 2) (cq 0) (cq 1)).symm

end BraidedDualizability.FFT
