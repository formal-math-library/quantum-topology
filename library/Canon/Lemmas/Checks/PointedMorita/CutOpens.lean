/-
Open subsets of the line without finitely many cuts.
-/
import Canon.FactorizationHomology.OpenFamilies
import Canon.Lemmas.Checks.PointedMorita.CutSets
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Open subsets of the line without finitely many cuts

Let `x` be a sequence of points of an open subset `U` of the line.  For every nonempty finite set `K`
of natural numbers the points `x i` with `i` in `K` are removed from `U`.

## Main definitions

* `FactorizationHomology.cutOpen`: the open subset without the cuts.
* `FactorizationHomology.cutTop`: the inclusions in the open subset with which one began.
-/

open CategoryTheory Opposite TopologicalSpace

namespace FactorizationHomology

variable (U : Opens ℝ) (x : ℕ → ℝ)

/-- The open subset `U` without the points `x i` with `i` in `K`. -/
def cutOpen (K : CutSet) : Opens ℝ :=
  ⟨U \ x '' K.1, U.isOpen.sdiff (K.1.finite_toSet.image x).isClosed⟩

theorem cutOpen_le (K : CutSet) : cutOpen U x K ≤ U :=
  Set.sdiff_subset

theorem cutOpen_anti {K L : CutSet} (h : K ≤ L) : cutOpen U x L ≤ cutOpen U x K :=
  Set.sdiff_subset_sdiff_right (Set.image_mono h)

theorem cutOpen_mono {U V : Opens ℝ} (h : U ≤ V) (K : CutSet) : cutOpen U x K ≤ cutOpen V x K :=
  Set.sdiff_subset_sdiff_left h

/-- The functor that removes cuts from `U`. -/
def cutFunctor : CutSetᵒᵖ ⥤ OpenFam ℝ where
  obj K := OpenFam.single.obj (cutOpen U x K.unop)
  map f := OpenFam.single.map (homOfLE (cutOpen_anti U x (leOfHom f.unop)))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The inclusions in `U` of the open subsets without cuts. -/
def cutTop : cutFunctor U x ⟶ (Functor.const CutSetᵒᵖ).obj (OpenFam.single.obj U) where
  app K := OpenFam.single.map (homOfLE (cutOpen_le U x K.unop))
  naturality _ _ _ := rfl

end FactorizationHomology
