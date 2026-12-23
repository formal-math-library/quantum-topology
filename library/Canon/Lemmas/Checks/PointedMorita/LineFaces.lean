/-
Maps of the line that give the faces of factorization algebras with marked points.
-/
import Canon.FactorizationHomology.OpenFamilies
import Mathlib.Order.Monotone.Odd
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# Maps of the line

A composite of two morphisms that are given by one factorization algebra with two marked points is
its push-forward along the map that collapses the interval between them.  The two morphisms are its
restrictions along embeddings of the line with bounded image.

## Main definitions

* `FactorizationHomology.OpenFam.mapOpens`: the functor on families of open subsets of a monotone
  map that preserves disjointness.
* `FactorizationHomology.collapse`: the map that collapses the interval from `0` to `1`.
* `FactorizationHomology.shrink`: an embedding of the line with image `(-1, 1)`.
-/

universe u v

open CategoryTheory TopologicalSpace

namespace FactorizationHomology

/-- The functor from families of open subsets of `X` to families of open subsets of `Y` that applies
a monotone map to each member.  The map has to send disjoint open subsets to disjoint ones. -/
def OpenFam.mapOpens {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (P : Opens X →o Opens Y)
    (hP : ∀ U V : Opens X, Disjoint (U : Set X) V → Disjoint (P U : Set Y) (P V)) :
    OpenFam X ⥤ OpenFam Y where
  obj U := ⟨U.card, fun i => P (U.mem i)⟩
  map g := ⟨g.1, fun a b h => P.monotone (g.2.1 a b h),
    fun a b c h k hne => hP _ _ (g.2.2 a b c h k hne)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The monotone map that sends an open subset to its image under an open map. -/
def imageOpens {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
    (hf : IsOpenMap f) : Opens X →o Opens Y where
  toFun U := ⟨f '' U, hf U U.isOpen⟩
  monotone' _ _ h := Set.image_mono h

/-- The map from the line to itself that collapses the interval from `0` to `1`: it fixes the
numbers below `0` and subtracts `1` from the numbers above `1`. -/
def collapse : C(ℝ, ℝ) := ⟨fun t => min t 0 + max (t - 1) 0, by fun_prop⟩

theorem lt_collapse_iff {a t : ℝ} : a < collapse t ↔ (if 0 ≤ a then a + 1 else a) < t := by
  change a < min t 0 + max (t - 1) 0 ↔ _
  split_ifs with h <;> rcases le_total t 0 with ht | ht <;> rcases le_total t 1 with ht' | ht' <;>
    simp only [ht, ht', min_eq_left, min_eq_right, max_eq_left, max_eq_right, sub_nonneg,
      sub_nonpos] <;> constructor <;> intro <;> linarith

theorem collapse_lt_iff {b t : ℝ} : collapse t < b ↔ t < if 0 < b then b + 1 else b := by
  change min t 0 + max (t - 1) 0 < b ↔ _
  split_ifs with h <;> rcases le_total t 0 with ht | ht <;> rcases le_total t 1 with ht' | ht' <;>
    simp only [ht, ht', min_eq_left, min_eq_right, max_eq_left, max_eq_right, sub_nonneg,
      sub_nonpos] <;> constructor <;> intro <;> linarith

/-- The embedding of the line in itself with image `(-1, 1)` that sends `t` to `t / (1 + |t|)`. -/
noncomputable def shrink (t : ℝ) : ℝ := t / (1 + |t|)

theorem one_add_abs_pos (t : ℝ) : 0 < 1 + |t| := by positivity

theorem continuous_shrink : Continuous shrink :=
  continuous_id.div (by fun_prop) fun t => (one_add_abs_pos t).ne'

theorem strictMono_shrink : StrictMono shrink :=
  strictMono_of_odd_strictMonoOn_nonneg (fun t => by simp only [shrink, abs_neg, neg_div])
    fun s hs t ht h => by
      rw [shrink, shrink, abs_of_nonneg hs, abs_of_nonneg ht,
        div_lt_div_iff₀ (by linarith [Set.mem_Ici.1 hs]) (by linarith [Set.mem_Ici.1 ht])]
      linarith

theorem shrink_lt_one (t : ℝ) : shrink t < 1 :=
  (div_lt_one (one_add_abs_pos t)).2 ((le_abs_self t).trans_lt (lt_one_add _))

theorem neg_one_lt_shrink (t : ℝ) : -1 < shrink t := by
  rw [shrink, lt_div_iff₀ (one_add_abs_pos t)]
  linarith [neg_abs_le t]

theorem shrink_zero : shrink 0 = 0 := zero_div _

/-- A strictly increasing continuous map of the line is open. -/
theorem isOpenMap_of_strictMono {f : ℝ → ℝ} (hf : StrictMono f) (hc : Continuous f) :
    IsOpenMap f :=
  Real.isTopologicalBasis_Ioo_rat.isOpenMap_iff.2 fun s hs => by
    simp only [Set.mem_iUnion, Set.mem_singleton_iff] at hs
    obtain ⟨a, b, _, rfl⟩ := hs
    exact hc.image_Ioo_of_strictMono hf ▸ isOpen_Ioo

end FactorizationHomology
