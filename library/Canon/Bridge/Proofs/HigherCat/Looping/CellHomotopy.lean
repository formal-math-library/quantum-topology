import Canon.Lemmas.HigherCat.LoopingCellIso
import Canon.Bridge.Proofs.HigherCat.Looping.HomotopyIso

/-!
# Homotopies of cells and the homotopy categories of loopings

Moving the cells of a looping along a natural homotopy and lifting them back induces, in a
Segal space with contractible levels at the boundary, the same functor of homotopy categories.

## Main results

* `HigherCat.nonempty_hoCat_iso_of_cells`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

open NUpleSimplicialSpace

/-- On homotopy categories of loopings, moving the cells along a homotopy changes nothing. -/
theorem nonempty_hoCat_iso_of_cells {k : ℕ} {X P T : NUpleSimplicialSpace.{u} (1 + k)} (j : X ⟶ P)
    (g : P ⟶ T) {x : X.Obj} {p : P.Obj} {t : T.Obj} (hj : objMap j x = p) (hg : objMap g p = t)
    (hjg : objMap (j ≫ g) x = t) (kP : ∀ M, SSet.KanComplex (P.obj M))
    (hP : ∀ (L : Fin (1 + k) → SimplexCategory) (i : Fin (1 + k)), (i : ℕ) < k → L i = ⦋0⦌ →
        (∀ a : Fin (1 + k), a < i → L a = ⦋1⦌) → IsWeakEquivalence (toUnit (P.obj (op L))))
    (hS : IsSegalSpace (iteratedLooping k P p).zeroSlice)
    (h : loopSlice k X ⟶ loopSlice k X)
    (H : ∀ K, Δ[1] ⊗ (loopSlice k X).obj K ⟶ (loopSlice k X).obj K)
    (hH : ∀ {K K'} (φ : K ⟶ K'),
      (Δ[1] ◁ (loopSlice k X).map φ) ≫ H K' = H K ≫ (loopSlice k X).map φ)
    (h₀ : ∀ K, pathSpace.incl ((loopSlice k X).obj K) 0 ≫ H K = 𝟙 _)
    (h₁ : ∀ K, pathSpace.incl ((loopSlice k X).obj K) 1 ≫ H K = h.app K)
    (lam : loopSlice k X ⟶ iteratedLooping k X x) (hlam : lam ≫ loopCells k X x = 𝟙 _) :
    Nonempty (hoCat.map (loopCells k X x ≫ h ≫ lam ≫ iteratedLoopingMap k (j ≫ g) hjg) ≅
      hoCat.map (iteratedLoopingMap k (j ≫ g) hjg)) := by
  obtain ⟨hSlice, hE⟩ := isEquivalence_hoCat_map_cells P p kP hP hS
  obtain ⟨α⟩ := nonempty_hoCat_map_iso_of_homotopy (loopSliceMap k j) (h ≫ loopSliceMap k j)
    hSlice (fun K => kP _) (fun K => H K ≫ (loopSliceMap k j).app K)
    (fun {K K'} φ => by
      rw [← Category.assoc, hH φ, Category.assoc, Category.assoc, (loopSliceMap k j).naturality φ])
    (fun K => by rw [← Category.assoc, h₀, Category.id_comp])
    (fun K => by rw [← Category.assoc, h₁, NatTrans.comp_app])
  let u := iteratedLoopingMap k j hj
  let u₁ := loopCells k X x ≫ h ≫ lam ≫ u
  have e₀ : hoCat.map u ⋙ hoCat.map (loopCells k P p) =
      hoCat.map (loopCells k X x) ⋙ hoCat.map (loopSliceMap k j) := by
    rw [← hoCat.map_comp, ← hoCat.map_comp, iteratedLoopingMap_comp_cells]
  have e₁ : hoCat.map u₁ ⋙ hoCat.map (loopCells k P p) =
      hoCat.map (loopCells k X x) ⋙ hoCat.map (h ≫ loopSliceMap k j) := by
    rw [← hoCat.map_comp, ← hoCat.map_comp]
    simp only [u₁, u, Category.assoc, iteratedLoopingMap_comp_cells, reassoc_of% hlam]
  let β : hoCat.map u₁ ≅ hoCat.map u :=
    Functor.fullyFaithfulCancelRight (hoCat.map (loopCells k P p))
    (eqToIso e₁ ≪≫ Functor.isoWhiskerLeft _ α.symm ≪≫ eqToIso e₀.symm)
  refine ⟨eqToIso ?_ ≪≫ Functor.isoWhiskerRight β (hoCat.map (iteratedLoopingMap k g hg)) ≪≫
    eqToIso ?_⟩
  · rw [← hoCat.map_comp]
    simp only [u₁, u, Category.assoc, ← iteratedLoopingMap_comp k j g hj hg hjg]
  · rw [← hoCat.map_comp, ← iteratedLoopingMap_comp k j g hj hg hjg]

end HigherCat
