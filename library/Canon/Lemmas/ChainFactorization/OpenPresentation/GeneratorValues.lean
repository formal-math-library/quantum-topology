/-
The values of the generators of the category of open surfaces.
-/
import Canon.Lemmas.ChainFactorization.OpenPresentation.CellBesideValue
import Canon.Lemmas.ChainFactorization.OpenPresentation.UnionMap

/-!
# Values of the generators

Read on the intervals themselves, the values of the chains of the generators give back the
structure of the extended category: identifications act by permutations, concatenation after the
comparison at a union is the comparison map and a disc beside strips is, times its weight, the
operation.

## Main results

* `valueChains_relabelling`, `valueChains_appendIso_unionMap`, `valueChains_cellBeside`.
-/

universe w u v

open scoped TensorProduct

namespace ChainFactorization

variable {K : Type w} [CommRing K] {L : Type u} {dim : ℤ}
  (Φ : UnitalExtendedCalabiYau.{w, u, v} K L dim)

/-- The chain of strips of an identification acts by the permutation of the intervals. -/
theorem valueChains_relabelling {α β : OpenClosedBoundary L} (hα : α.numClosed = 0)
    (hβ : β.numClosed = 0) (e : BoundaryIso α β) (x : Φ.obj (openIntervals α)) :
    valueChains Φ hα hβ (chainClass K dim (CellList.relabelling α β e.closed e.intervals)) x =
      Φ.perm e.intervalPerm x := by
  rw [valueChains_chainClass Φ hα hβ
      (CellList.isNodal_relabelling α β _ _ e.src_eq e.tgt_eq),
    CellList.value_relabelling Φ e hα]

/-- The identification of a permutation of intervals permutes them in the same way. -/
theorem intervalPerm_boundaryIso {a b : List (L × L)} (σ : IntervalPerm a b) :
    σ.boundaryIso.intervalPerm =
      ((IntervalPerm.ofEq (openIntervals_openBoundary a)).trans σ).trans
        (IntervalPerm.ofEq (openIntervals_openBoundary b).symm) :=
  IntervalPerm.ext_val fun _ => rfl

/-- The chain of strips of a permutation of intervals acts by that permutation. -/
theorem valueChains_boundaryIso {a b : List (L × L)} (σ : IntervalPerm a b) (x : Φ.obj a) :
    valueChains Φ rfl rfl
        (chainClass K dim (CellList.relabelling (openBoundary a) (openBoundary b)
          σ.boundaryIso.closed σ.boundaryIso.intervals))
        (Φ.perm (IntervalPerm.ofEq (openIntervals_openBoundary a).symm) x) =
      Φ.perm (IntervalPerm.ofEq (openIntervals_openBoundary b).symm) (Φ.perm σ x) := by
  refine (valueChains_relabelling Φ _ _ σ.boundaryIso _).trans ?_
  rw [intervalPerm_boundaryIso]
  simp only [Φ.perm_trans, Φ.perm_ofEq_trans, Φ.perm_ofEq_self]

/-- Concatenation after the comparison map at a union is the comparison map. -/
theorem valueChains_appendIso_unionMap (a b : List (L × L)) (x : Φ.obj a) (y : Φ.obj b) :
    valueChains Φ rfl rfl
        (chainClass K dim (CellList.relabelling ((openBoundary a).union (openBoundary b))
          (openBoundary (a ++ b)) (appendIso a b).closed (appendIso a b).intervals))
        (unionMap Φ (openBoundary a) (openBoundary b)
          (Φ.perm (IntervalPerm.ofEq (openIntervals_openBoundary a).symm) x ⊗ₜ
            Φ.perm (IntervalPerm.ofEq (openIntervals_openBoundary b).symm) y)) =
      Φ.perm (IntervalPerm.ofEq (openIntervals_openBoundary (a ++ b)).symm)
        (Φ.comparison a b (x ⊗ₜ y)) := by
  refine (valueChains_relabelling Φ _ _ (appendIso a b) _).trans ?_
  rw [intervalPerm_appendIso, unionMap_tmul, Φ.comparison_perm, ← Φ.perm_trans, ← Φ.perm_trans]
  refine congrArg (fun σ => Φ.perm σ _) (IntervalPerm.ext_val fun i => ?_)
  simp only [IntervalPerm.val_trans, IntervalPerm.val_ofEq, IntervalPerm.val_append]
  split_ifs <;> simp [openIntervals_openBoundary]; omega

/-- The chain of a disc beside strips acts as the weight times the operation of the disc. -/
theorem valueChains_cellBeside (g : Disc L) (a : List (L × L)) (x : Φ.obj (a ++ g.source)) :
    valueChains Φ rfl rfl (chainClass K dim (g.cellBeside a))
        (Φ.perm (IntervalPerm.ofEq (openIntervals_openBoundary (a ++ g.source)).symm) x) =
      g.weight • Φ.perm (IntervalPerm.ofEq (openIntervals_openBoundary (a ++ g.target)).symm)
        (Φ.act g a x) := by
  rw [valueChains_chainClass Φ rfl rfl (g.isNodal_cellBeside a), g.value_cellBeside]

end ChainFactorization
