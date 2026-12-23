import Canon.Lemmas.ComplementaryLemmas.FormalGroupPoints.Add
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Topology.Algebra.ConstMulAction

/-!
# Sums of conjugates under a formal group law

Let a finite group `G` act on a complete Hausdorff linearly topologised `A`-algebra `B` by
continuous automorphisms of `A`-algebras, and let `F` be a commutative formal group law over `A`.
The sum under `F` of the conjugates `g x` of a topologically nilpotent element `x` does not depend
on the order of the summands, and `G` fixes it.
-/

noncomputable section

open MvPowerSeries

namespace ComplementaryLemmas.FormalGroup

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] [UniformSpace B]
  [IsUniformAddGroup B] [IsTopologicalRing B] [IsLinearTopology B B] [CompleteSpace B] [T2Space B]
  (F : FormalGroup A) {ι : Type*} {f : ι → B}

/-- The sum `f(i₁) +_F (f(i₂) +_F ⋯ (f(iₙ) +_F 0))` is topologically nilpotent if the `f(i)` are. -/
theorem isTopologicallyNilpotent_foldr (hf : ∀ i, IsTopologicallyNilpotent (f i)) (l : List ι) :
    IsTopologicallyNilpotent (l.foldr (fun i y => F.evalAdd (f i) y) 0) := by
  induction l with
  | nil => exact .zero
  | cons i l ih => exact isTopologicallyNilpotent_evalAdd F (hf i) ih

/-- The sum under a commutative law does not depend on the order of the summands. -/
theorem foldr_evalAdd_perm [F.IsComm] (hf : ∀ i, IsTopologicallyNilpotent (f i)) {l l' : List ι}
    (h : l.Perm l') :
    l.foldr (fun i y => F.evalAdd (f i) y) 0 = l'.foldr (fun i y => F.evalAdd (f i) y) 0 := by
  induction h with
  | nil => rfl
  | cons i _ ih => exact congrArg (F.evalAdd (f i)) ih
  | swap i j l =>
    have hl := isTopologicallyNilpotent_foldr F hf l
    simp only [List.foldr_cons]
    rw [← evalAdd_assoc F (hf j) (hf i) hl, evalAdd_comm F (hf j) (hf i),
      evalAdd_assoc F (hf i) (hf j) hl]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

variable {G : Type*} [Group G] [MulSemiringAction G B] [SMulCommClass G A B]
  [ContinuousConstSMul G B]

/-- Automorphisms respect addition under `F`. -/
theorem smul_evalAdd (g : G) {x y : B} (hx : IsTopologicallyNilpotent x)
    (hy : IsTopologicallyNilpotent y) : g • F.evalAdd x y = F.evalAdd (g • x) (g • y) :=
  map_evalAdd F (MulSemiringAction.toAlgHom A B g) (continuous_const_smul g) hx hy

omit [IsUniformAddGroup B] [IsTopologicalRing B] [IsLinearTopology B B] [CompleteSpace B]
  [T2Space B] in
/-- Conjugates of topologically nilpotent elements are topologically nilpotent. -/
theorem isTopologicallyNilpotent_smul (g : G) {x : B} (hx : IsTopologicallyNilpotent x) :
    IsTopologicallyNilpotent (g • x) :=
  hx.map (φ := MulSemiringAction.toRingHom G B g) (continuous_const_smul g)

/-- The group fixes the sum of all conjugates. -/
theorem smul_foldr_univ [F.IsComm] [Fintype G] (g : G) {x : B} (hx : IsTopologicallyNilpotent x) :
    g • (Finset.univ : Finset G).toList.foldr (fun h y => F.evalAdd (h • x) y) 0 =
      (Finset.univ : Finset G).toList.foldr (fun h y => F.evalAdd (h • x) y) 0 := by
  have hf (h : G) := isTopologicallyNilpotent_smul h hx
  have key (l : List G) : g • l.foldr (fun h y => F.evalAdd (h • x) y) 0 =
      (l.map (g * ·)).foldr (fun h y => F.evalAdd (h • x) y) 0 := by
    induction l with
    | nil => exact smul_zero g
    | cons h l ih =>
      simp only [List.foldr_cons, List.map_cons]
      rw [smul_evalAdd F g (hf h) (isTopologicallyNilpotent_foldr F hf l), ih, mul_smul]
  rw [key]
  refine foldr_evalAdd_perm F hf ((List.perm_ext_iff_of_nodup
    ((Finset.nodup_toList _).map (mul_right_injective g)) (Finset.nodup_toList _)).2 fun h => ?_)
  simp only [List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and, iff_true]
  exact ⟨g⁻¹ * h, mul_inv_cancel_left g h⟩

end ComplementaryLemmas.FormalGroup
