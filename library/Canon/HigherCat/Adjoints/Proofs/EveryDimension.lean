import Canon.CobordismLurie.HomotopyBicategory.Proofs.Comparison
import Canon.CobordismLurie.HomotopyBicategory.Proofs.EdgeSurjective
import Canon.HigherCat.Adjoints.Proofs.HomCells

/-!
# Adjoints of morphisms of every dimension

Two objects of an `(∞, n)`-category `X` have an `(∞, n - 1)`-category of morphisms between them, two
objects of that one are two parallel 1-morphisms of `X` and have an `(∞, n - 2)`-category of
morphisms between them, and so on. After `k` steps the 1-morphisms are `(k + 1)`-morphisms of `X`,
and Lurie and Ayala and Francis take their adjoints in the homotopy 2-category of what has been
reached. In a complete n-fold Segal space these are the adjoints that
`HigherCat.AdmitsAdjoints.IsAdjointPair` finds among all `(k + 1)`-morphisms at once.

## Main definitions and results

* `HigherCat.ParallelTower k X`: the ways of going `k` steps down, with the space of morphisms that
  is reached, `ParallelTower.homSpace`, and the `(k + 1)`-morphism of `X` beneath one of its
  1-morphisms, `ParallelTower.morphism`.
* `HigherCat.homotopyBicategory_adjoints_iff_isAdjointPair_cells`: the comparison.
-/

universe u

open CategoryTheory CobordismLurie HigherCat.Bridge

namespace HigherCat

variable {n : ℕ}

/-- A tower of `k` pairs of parallel morphisms of `X`: two objects of `X`, two objects of the space
of morphisms from the first to the second, and so on, up to two parallel `(k - 1)`-morphisms. -/
def ParallelTower : (k : ℕ) → NUpleSimplicialSpace.{u} (n + k) → Type u
  | 0, _ => PUnit
  | k + 1, X => Σ a b : X.Obj, ParallelTower k (X.homSpace a b)

namespace ParallelTower

open AdmitsAdjoints

/-- The space of morphisms between the last two morphisms of a tower, and `X` itself for the tower
without any. -/
noncomputable def homSpace : {k : ℕ} → {X : NUpleSimplicialSpace.{u} (n + k)} →
    ParallelTower k X → NUpleSimplicialSpace.{u} n
  | 0, X, _ => X
  | _ + 1, _, ⟨_, _, S⟩ => S.homSpace

/-- The spaces of morphisms of a complete fold Segal space are complete. -/
theorem isCompleteNFoldSegal_homSpace : {k : ℕ} → {X : NUpleSimplicialSpace.{u} (n + k)} →
    (S : ParallelTower k X) → IsCompleteNFoldSegal X → IsCompleteNFoldSegal S.homSpace
  | 0, _, _, hX => hX
  | _ + 1, _, ⟨a, b, S⟩, hX =>
    S.isCompleteNFoldSegal_homSpace (RecursiveAdjoints.isCompleteNFoldSegal_homSpace hX a b)

/-- The 1-morphisms and 2-morphisms of the space of morphisms of a tower of `k` pairs, among the
`(k + 1)`-morphisms and `(k + 2)`-morphisms of `X`. -/
noncomputable def cells : {k : ℕ} → {X : NUpleSimplicialSpace.{u} (n + k)} →
    (S : ParallelTower k X) → (S.homSpace.cells 1 ⟶ X.cells (k + 1))
  | 0, X, _ => 𝟙 (X.cells 1)
  | k + 1, X, ⟨a, b, S⟩ => S.cells ≫ arrowCells X a b k.succ_pos

/-- A 1-morphism of the space of morphisms of a tower has a left adjoint exactly when the
`(k + 1)`-morphism of `X` beneath it has one. -/
theorem exists_isAdjointPair_left_iff : {k : ℕ} → {X : NUpleSimplicialSpace.{u} (n + 2 + k)} →
    IsCompleteNFoldSegal X → (S : ParallelTower k X) → (f : levelPoint (S.homSpace.cells 1) 1) →
    ((∃ l, IsAdjointPair (S.homSpace.cells 1) l f) ↔
      ∃ l, IsAdjointPair (X.cells (k + 1)) l (mapPoint S.cells f))
  | 0, _, _, _, _ => Iff.rfl
  | k + 1, _, hX, ⟨a, b, S⟩, f =>
    (exists_isAdjointPair_left_iff (RecursiveAdjoints.isCompleteNFoldSegal_homSpace hX a b) S
      f).trans (exists_isAdjointPair_left_homSpace_iff hX k.succ_pos
        (show k + 1 < n + 2 + k by omega) a b _)

/-- A 1-morphism of the space of morphisms of a tower has a right adjoint exactly when the
`(k + 1)`-morphism of `X` beneath it has one. -/
theorem exists_isAdjointPair_right_iff : {k : ℕ} → {X : NUpleSimplicialSpace.{u} (n + 2 + k)} →
    IsCompleteNFoldSegal X → (S : ParallelTower k X) → (f : levelPoint (S.homSpace.cells 1) 1) →
    ((∃ r, IsAdjointPair (S.homSpace.cells 1) f r) ↔
      ∃ r, IsAdjointPair (X.cells (k + 1)) (mapPoint S.cells f) r)
  | 0, _, _, _, _ => Iff.rfl
  | k + 1, _, hX, ⟨a, b, S⟩, f =>
    (exists_isAdjointPair_right_iff (RecursiveAdjoints.isCompleteNFoldSegal_homSpace hX a b) S
      f).trans (exists_isAdjointPair_right_homSpace_iff hX k.succ_pos
        (show k + 1 < n + 2 + k by omega) a b _)

/-- Every `(k + 1)`-morphism of `X` lies beneath a 1-morphism of the space of morphisms of a tower
of `k` pairs. -/
theorem exists_mapPoint_cells_eq : {k : ℕ} → {X : NUpleSimplicialSpace.{u} (n + 2 + k)} →
    IsCompleteNFoldSegal X → (x : levelPoint (X.cells (k + 1)) 1) →
    ∃ (S : ParallelTower k X) (f : levelPoint (S.homSpace.cells 1) 1), mapPoint S.cells f = x
  | 0, _, _, x => ⟨PUnit.unit, x, rfl⟩
  | k + 1, _, hX, x =>
    let ⟨a, b, y, hy⟩ := exists_mapPoint_arrowCells_eq hX k.succ_pos x
    let ⟨S, f, hf⟩ := exists_mapPoint_cells_eq
      (RecursiveAdjoints.isCompleteNFoldSegal_homSpace hX a b) y
    ⟨⟨a, b, S⟩, f, (congrArg (mapPoint (arrowCells _ a b k.succ_pos)) hf).trans hy⟩

end ParallelTower

open Simplicial

variable {k : ℕ} {X : NUpleSimplicialSpace.{u} (n + 2 + k)}

/-- The `(k + 1)`-morphism of `X` beneath a 1-morphism `f` of the homotopy 2-category of the space
of morphisms of a tower of `k` pairs. -/
noncomputable def ParallelTower.morphism (S : ParallelTower k X) {hS : IsNFoldSegal S.homSpace}
    {a b : HomotopyBicategory S.homSpace hS} (f : a ⟶ b) : ((X.cells (k + 1) _⦋1⦌) _⦋0⦌) _⦋0⦌ :=
  mapPoint S.cells (HomotopyBicategory.edge f)

open AdmitsAdjoints in
/-- **Adjoints of morphisms of every dimension are those of homotopy 2-categories.** Let `X` be a
complete `(n + 2 + k)`-fold Segal space and let `S` be a tower of `k` pairs of parallel morphisms
of `X`. A 1-morphism `f` of the homotopy 2-category of the space of morphisms of `S` has a left
adjoint in this bicategory if and only if the `(k + 1)`-morphism of `X` beneath it has one given by
a 4-simplex with unit, counit and triangle identities; likewise for right adjoints. Every
`(k + 1)`-morphism of `X` lies beneath such an `f`, so all of them are covered, in every dimension
above `0` and below that of `X`. For `k = 0` the space of morphisms is `X` itself, and this is
`CobordismLurie.homotopyBicategory_adjoints_iff_isAdjointPair`. -/
theorem homotopyBicategory_adjoints_iff_isAdjointPair_cells (hX : IsCompleteNFoldSegal X) :
    (∀ (S : ParallelTower k X)
        (a b : HomotopyBicategory S.homSpace (S.isCompleteNFoldSegal_homSpace hX).1) (f : a ⟶ b),
      ((∃ g : b ⟶ a, Nonempty (Bicategory.Adjunction g f)) ↔
          ∃ l, IsAdjointPair (X.cells (k + 1)) l (S.morphism f)) ∧
        ((∃ g : b ⟶ a, Nonempty (Bicategory.Adjunction f g)) ↔
          ∃ r, IsAdjointPair (X.cells (k + 1)) (S.morphism f) r)) ∧
      ∀ x : ((X.cells (k + 1) _⦋1⦌) _⦋0⦌) _⦋0⦌,
        ∃ (S : ParallelTower k X)
          (a b : HomotopyBicategory S.homSpace (S.isCompleteNFoldSegal_homSpace hX).1) (f : a ⟶ b),
          S.morphism f = x := by
  refine ⟨fun S a b f => ?_, fun x => ?_⟩
  · have hS := S.isCompleteNFoldSegal_homSpace hX
    exact ⟨(HomotopyBicategory.exists_leftAdjoint_iff_isAdjointPair hS.1 hS f).trans
        (S.exists_isAdjointPair_left_iff hX _),
      (HomotopyBicategory.exists_rightAdjoint_iff_isAdjointPair hS.1 hS f).trans
        (S.exists_isAdjointPair_right_iff hX _)⟩
  · obtain ⟨S, y, rfl⟩ := ParallelTower.exists_mapPoint_cells_eq hX x
    obtain ⟨a, b, f, rfl⟩ :=
      HomotopyBicategory.exists_edge_eq (S.isCompleteNFoldSegal_homSpace hX).1 y
    exact ⟨S, a, b, f, rfl⟩

end HigherCat
