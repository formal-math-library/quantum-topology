/-
The block algebra of a grid at a lattice point and the grid with that point deleted.
-/
import Canon.Lemmas.Dowlin.BlockOps
import Canon.Lemmas.Dowlin.CrossingCone
import Canon.Lemmas.Dowlin.DeletePoint
import Canon.Lemmas.Grid.StabilizationDefs

/-!
# Deleting the point of a block algebra

The grid states through the lattice point `(c.succ, j.succ)` are the states of the grid with the
two circles through it deleted (`Grid.throughEquiv`).  Under this identification the map
`dX + t • centre` of the block algebra at the point is the weighted boundary of the small grid
with merged weights and the weight `t` at the centre (`Grid.blockAlgebra_deletePoint`); for
`t = -2` it is the diagonal of `BlockAlgebra.smoothing`.

## Main declarations

* `Grid.throughEquiv`.
* `Grid.blockAlgebra_deletePoint`.
-/

namespace Grid

variable {n : ℕ} {A : Type*} [CommRing A]

/-- The states of the small grid as the states through the point. -/
def throughStateEquiv (c j : Fin n) : Equiv.Perm (Fin n) ≃ ThroughState (c.succ, j.succ) where
  toFun x := ⟨insertPoint c.succ j.succ x, insertPoint_apply_self _ _ x⟩
  invFun y := removePoint c.succ j.succ y.1
  left_inv x := removePoint_insertPoint _ _ x
  right_inv y := Subtype.ext (insertPoint_removePoint _ _ _ y.2)

variable (A) in
/-- The module of the small grid as the module on the states through the point. -/
noncomputable def throughEquiv (c j : Fin n) :
    (Equiv.Perm (Fin n) →₀ A) ≃ₗ[A] (ThroughState (c.succ, j.succ) →₀ A) :=
  Finsupp.domLCongr (throughStateEquiv c j)

/-- `throughEquiv` on a state. -/
theorem throughEquiv_single (c j : Fin n) (x : Equiv.Perm (Fin n)) (a : A) :
    throughEquiv A c j (Finsupp.single x a) =
      Finsupp.single ⟨insertPoint c.succ j.succ x, insertPoint_apply_self _ _ x⟩ a :=
  Finsupp.domLCongr_single _ _ _

variable (c : Fin n × Fin n)

/-- The composite of the rectangles `q`, then `p` with `r`, then `s`, between states through the
point passes only through states off it. -/
theorem restrictStates_blockOp_comp_three (S : SignAssignment n) (w : Fin n × Fin n → A) :
    restrictStates (fun x => x c.1 = c.2) (fun x => x c.1 = c.2)
        (blockOp S w c (0, 0, 0, 1) ∘ₗ blockOp S w c (1, 0, 1, 0) ∘ₗ blockOp S w c (0, 1, 0, 0)) =
      restrictStates (fun x => ¬ x c.1 = c.2) (fun x => x c.1 = c.2)
          (blockOp S w c (0, 0, 0, 1)) ∘ₗ
        restrictStates (fun x => ¬ x c.1 = c.2) (fun x => ¬ x c.1 = c.2)
            (blockOp S w c (1, 0, 1, 0)) ∘ₗ
          restrictStates (fun x => x c.1 = c.2) (fun x => ¬ x c.1 = c.2)
            (blockOp S w c (0, 1, 0, 0)) := by
  have h1 : restrictStates (fun x => x c.1 = c.2) (fun x => x c.1 = c.2)
      (blockOp S w c (0, 1, 0, 0)) = 0 :=
    restrictStates_blockOp_through_through c S w (by decide)
  have h2 : restrictStates (fun x => x c.1 = c.2) (fun x => x c.1 = c.2)
      (blockOp S w c (0, 0, 0, 1)) = 0 :=
    restrictStates_blockOp_through_through c S w (by decide)
  rw [restrictStates_comp c, h2, LinearMap.zero_comp, zero_add, restrictStates_comp c, h1,
    LinearMap.comp_zero, zero_add]

/-- **Deleting the point of a block algebra.**  On the states through the point, `dX + t • centre`
is the weighted boundary of the merged grid with the weight `t` at the centre. -/
theorem blockAlgebra_deletePoint {c j : Fin n} {S : SignAssignment n}
    {S' : SignAssignment (n + 1)} (hS : IsSignRestriction c.succ j.succ S.sign S'.sign)
    (hS₁ : IsSignRestrictionThrough c.succ j.succ S.sign S'.sign) (hn : 2 ≤ n + 1)
    (w : Fin (n + 1) × Fin (n + 1) → A) (t : A) (v : Equiv.Perm (Fin n) →₀ A) :
    ((blockAlgebra (c.succ, j.succ) S' w hn).dX +
        t • (blockAlgebra (c.succ, j.succ) S' w hn).centre) (throughEquiv A c j v) =
      throughEquiv A c j
        (weightedBoundary S (Function.update (mergeWeight c j w) (c, j) t) v) := by
  refine LinearMap.congr_fun (f := ((blockAlgebra (c.succ, j.succ) S' w hn).dX +
      t • (blockAlgebra (c.succ, j.succ) S' w hn).centre) ∘ₗ (throughEquiv A c j).toLinearMap)
    (g := (throughEquiv A c j).toLinearMap ∘ₗ
      weightedBoundary S (Function.update (mergeWeight c j w) (c, j) t)) ?_ v
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun y => ?_)
  have h := DFunLike.congr_fun (LinearMap.congr_fun
    (blockCount_comp_insertState hS hS₁ w t) (Finsupp.single x 1)) y.1
  have hy : y.1 = insertPoint c.succ j.succ ((throughStateEquiv c j).symm y) :=
    (insertPoint_removePoint _ _ _ y.2).symm
  have h3 : (blockAlgebra (c.succ, j.succ) S' w hn).centre =
      -restrictStates (fun z => z c.succ = j.succ) (fun z => z c.succ = j.succ)
        (blockOp S' w (c.succ, j.succ) (0, 0, 0, 1) ∘ₗ
          blockOp S' w (c.succ, j.succ) (1, 0, 1, 0) ∘ₗ
          blockOp S' w (c.succ, j.succ) (0, 1, 0, 0)) := by
    rw [restrictStates_blockOp_comp_three (c.succ, j.succ)]
    exact LinearMap.ext fun z => (blockAlgebra (c.succ, j.succ) S' w hn).phiR_east _
  have hinj : Function.Injective (insertPoint c.succ j.succ : Equiv.Perm (Fin n) → _) :=
    Function.LeftInverse.injective (removePoint_insertPoint _ _)
  have hr : ∀ u : Equiv.Perm (Fin n) →₀ A, Finsupp.mapDomain (insertPoint c.succ j.succ) u y.1 =
      u ((throughStateEquiv c j).symm y) := fun u => by
    rw [hy]
    exact Finsupp.mapDomain_apply hinj u _
  simp only [insertState, LinearMap.comp_apply, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single, LinearMap.sub_apply, LinearMap.smul_apply, Finsupp.sub_apply,
    Finsupp.smul_apply, smul_eq_mul, hr] at h
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearEquiv.coe_coe, throughEquiv_single,
    h3, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.neg_apply, Finsupp.add_apply,
    Finsupp.smul_apply, Finsupp.neg_apply, restrictStates_single_apply, smul_eq_mul, mul_neg]
  rw [show (blockAlgebra (c.succ, j.succ) S' w hn).dX = restrictStates (fun z => z c.succ = j.succ)
    (fun z => z c.succ = j.succ) (blockOp S' w (c.succ, j.succ) 0) from rfl,
    restrictStates_single_apply, ← sub_eq_add_neg]
  refine h.trans ?_
  simp [throughEquiv, Finsupp.domLCongr_apply, Finsupp.equivMapDomain_apply]

end Grid
