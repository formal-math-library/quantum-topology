import Canon.Bridge.Proofs.ShadowStateSum.Value.RowCount
import Canon.Bridge.Proofs.ShadowStateSum.Value.RowRegion

/-!
# The regions along the walks of a triangulated shadow

A sector or a cycle stays in one class of triangles, for classes that agree across the edges that
are not singular.  So the triangles of a class less the pairs of two strands in it and plus the
circles in it are its triangles less its edges plus its vertices off the singular graph.

## Main definitions

* `Canon.ShadowRow.rowEuler`: the triangles of a class less its edges plus its vertices.
* `Canon.ShadowRow.circleTriangle`: a triangle at a circle.

## Main results

* `Canon.ShadowRow.region_sectorTriangle`, `Canon.ShadowRow.region_discTriangle`: walks stay in
  their class.
* `Canon.ShadowRow.card_region_sub_doublePair`: the count.
-/

noncomputable section

open Geometry Geometry.SimplicialComplex Canon.GluingSpines

namespace Canon.ShadowRow

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {T : SimplicialComplex ℝ E}

/-- The triangles of a class less the edges off the singular graph beside one of them plus the
vertices off it that are on one of them. -/
def rowEuler (T : SimplicialComplex ℝ E) {Q : Type*} (region : Finset E → Q) (Y : Q) : ℤ :=
  (Nat.card {Δ : Triangle T // region Δ.1 = Y} : ℤ) -
    Nat.card {e : RegularEdge T //
      ∃ z, T.IsOrderedFace ![e.1.1, e.1.2, z] ∧ region {e.1.1, e.1.2, z} = Y} +
    Nat.card {v : DiscVertex T //
      ∃ a b, T.IsOrderedFace ![v.1, a, b] ∧ region {v.1, a, b} = Y}

variable (ε : T.RegionOrientation) (F : T.GermFrame) [Nonempty (Triangle T)]

/-- A triangle at a circle, through its vertex: the first of its walk. -/
def circleTriangle : (Σ s : Sector ε F, Fin (sectorLength ε s.1.1.1.1 (sectorStart ε F s) - 1)) ⊕
    (Σ v : DiscVertex T, Fin (discLength ε v.1 - 2)) → Triangle T :=
  Sum.elim (fun p ↦ chainTriangle ε p.1.1.1.1.1 p.1.1.1.1.2 (sectorStart ε F p.1) 0)
    fun p ↦ chainTriangle ε p.1.1 (discStart T p.1.1) (nextPoint ε p.1.1 (discStart T p.1.1)) 0

variable (hK : IsSpineComplex T) {Q : Type*} {region : Finset E → Q}
  (hbeside : ∀ v y a b, IsRegularEdge T v y → T.IsOrderedFace ![v, y, a] →
    T.IsOrderedFace ![v, y, b] → region {v, y, a} = region {v, y, b})

include hbeside in
omit [Nonempty (Triangle T)] in
/-- A walk through edges that are not singular stays in its class. -/
theorem region_walk {v : E} (p : ℕ → E) : ∀ m : ℕ,
    (∀ i ≤ m, ε.toFun ![v, p i, p (i + 1)] = 1) →
    (∀ i, 1 ≤ i → i ≤ m → IsRegularEdge T v (p i)) →
    region {v, p m, p (m + 1)} = region {v, p 0, p 1}
  | 0, _, _ => rfl
  | m + 1, h₁, h₂ => by
    rw [← region_walk p m (fun i hi ↦ h₁ i (by omega)) fun i hi hi' ↦ h₂ i hi (by omega),
      Finset.pair_comm (p m)]
    obtain ⟨hvp, hvq, hpq, hf⟩ :=
      isOrderedFace_triple.1 (isOrderedFace_of_eq_one ε (h₁ m (by omega)))
    exact hbeside v _ _ _ (h₂ _ (by omega) le_rfl) (isOrderedFace_of_eq_one ε (h₁ _ le_rfl))
      (isOrderedFace_triple.2 ⟨hvq, hvp, hpq.symm, by rwa [Finset.pair_comm (p (m + 1))]⟩)

include hK hbeside in
/-- The triangles of a sector are in the class of its first. -/
theorem region_sectorTriangle {v x y : E} (hx : T.IsSingularEdge v x)
    (hy : ε.toFun ![v, x, y] = 1) {n : ℕ} (hn : n ≤ sectorLength ε v y) :
    region (chainTriangle (T := T) ε v x y n).1 = region {v, x, y} := by
  have hspec := fun j (hj : j ≤ n) ↦ chainPoint_spec ε hK hx hy (hj.trans hn)
  rw [chainTriangle, val_toTriangle (isOrderedFace_of_eq_one ε (hspec n le_rfl).1)]
  exact region_walk ε hbeside (chainPoint ε v x y) n (fun j hj ↦ (hspec j hj).1)
    fun j h hj ↦ (hspec j hj).2 h

include hK hbeside in
/-- The triangles of a cycle are in the class of its first. -/
theorem region_discTriangle (v : DiscVertex T) (n : ℕ) :
    region (chainTriangle (T := T) ε v.1 (discStart T v.1) (nextPoint ε v.1 (discStart T v.1)) n).1 =
      region {v.1, discStart T v.1, nextPoint ε v.1 (discStart T v.1)} := by
  let p := chainPoint ε v.1 (discStart T v.1) (nextPoint ε v.1 (discStart T v.1))
  have hstep : ∀ j, ε.toFun ![v.1, p j, p (j + 1)] = 1 := fun j ↦ by
    simp only [p, chainPoint_disc, Function.iterate_succ_apply']
    exact toFun_nextPoint ε hK (isRegularEdge_iterate_discStart ε hK v.2.1 v.2.2 j)
  rw [chainTriangle, val_toTriangle (isOrderedFace_of_eq_one ε (hstep n))]
  exact region_walk ε hbeside p n (fun j _ ↦ hstep j) fun j _ _ ↦ disc_node ε hK v j

include hK hbeside in
/-- The class of an edge off the singular graph is that of either triangle beside it. -/
theorem exists_region_regularEdge_iff (e : RegularEdge T) (Y : Q) :
    (∃ z, T.IsOrderedFace ![e.1.1, e.1.2, z] ∧ region {e.1.1, e.1.2, z} = Y) ↔
      region (toTriangle (T := T) {e.1.1, e.1.2, prevPoint ε e.1.1 e.1.2}).1 = Y := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ :=
    isOrderedFace_triple.1 (isOrderedFace_of_eq_one ε (toFun_prevPoint ε hK e.2.1))
  have hp : T.IsOrderedFace ![e.1.1, e.1.2, prevPoint ε e.1.1 e.1.2] :=
    isOrderedFace_triple.2 ⟨h₂, h₁, h₃.symm, by rwa [Finset.pair_comm e.1.2]⟩
  rw [val_toTriangle hp]
  exact ⟨fun ⟨z, hz, h⟩ ↦ (hbeside _ _ _ _ e.2.1 hp hz).trans h, fun h ↦ ⟨_, hp, h⟩⟩

include hK hbeside in
/-- The class of a vertex off the singular graph is that of each triangle round it. -/
theorem exists_region_discVertex_iff (v : DiscVertex T) (Y : Q) :
    (∃ a b, T.IsOrderedFace ![v.1, a, b] ∧ region {v.1, a, b} = Y) ↔
      region (chainTriangle (T := T) ε v.1 (discStart T v.1)
        (nextPoint ε v.1 (discStart T v.1)) 0).1 = Y := by
  have hreg : ∀ n, IsRegularEdge T v.1
      (chainPoint ε v.1 (discStart T v.1) (nextPoint ε v.1 (discStart T v.1)) n) :=
    disc_node ε hK v
  have hnext := isOrderedFace_of_eq_one ε (toFun_nextPoint ε hK (hreg 0))
  rw [region_discTriangle ε hK hbeside v 0]
  refine ⟨fun ⟨a, b, h, hY⟩ ↦ ?_, fun h ↦ ⟨_, _, hnext, h⟩⟩
  have hr : IsRegularEdge T v.1 a :=
    isRegularEdge_of_isOrderedFace h fun hs ↦ Set.notMem_empty a (v.2.1 ▸ hs)
  obtain ⟨n, -, -, hn⟩ := exists_disc_node ε hK v hr
  have hf : T.IsOrderedFace ![v.1, a, nextPoint ε v.1 a] :=
    isOrderedFace_of_eq_one ε (toFun_nextPoint ε hK hr)
  rw [← hY, hbeside _ _ _ _ hr h hf, ← region_discTriangle ε hK hbeside v n, chainTriangle]
  subst hn
  have e : chainPoint ε v.1 (discStart T v.1) (nextPoint ε v.1 (discStart T v.1)) (n + 1) =
      nextPoint ε v.1 (chainPoint ε v.1 (discStart T v.1)
        (nextPoint ε v.1 (discStart T v.1)) n) := by
    rw [chainPoint_disc, chainPoint_disc, Function.iterate_succ_apply']
  rw [e, val_toTriangle hf]

open Classical in
include hK hbeside in
/-- **The count of a class**: triangles less pairs of two strands plus circles. -/
theorem card_region_sub_doublePair [Fintype (Triangle T)] [Fintype (TwoJoint ε F)]
    [Fintype (Sector ε F)] [Fintype (DiscVertex T)] (n : Triangle T → ℤ) (Y : Q) :
    ((Finset.univ.filter fun Δ : Triangle T ↦ region Δ.1 = Y).card : ℤ) -
        (Finset.univ.filter fun c ↦ region ((rowData ε F hK n).doublePair c).1.1 = Y).card +
        (Finset.univ.filter fun p ↦ region (circleTriangle ε F p).1 = Y).card =
      rowEuler T region Y := by
  have := finite_regularEdge hK
  let _ := Fintype.ofFinite (RegularEdge T)
  have hS : ∀ v : DiscVertex T, (discLength ε v.1 - 2 : ℕ) = (discLength ε v.1 - 3 : ℕ) + 1 :=
    fun v ↦ by have := three_le_discLength ε hK v.2.1 v.2.2; omega
  let ind : Triangle T → ℤ := fun Δ ↦ if region Δ.1 = Y then 1 else 0
  have count : ∀ {α : Type} [Fintype α] (f : α → Triangle T),
      ((Finset.univ.filter fun a ↦ region (f a).1 = Y).card : ℤ) = ∑ a, ind (f a) := fun f ↦ by
    rw [Finset.sum_boole]
  have hj : ((Finset.univ.filter fun c ↦
      region ((rowData ε F hK n).doublePair c).1.1 = Y).card : ℤ) =
      ∑ x, ind ((rowData ε F hK n).doublePair ((twoJointEquiv ε F).symm x)).1 :=
    (count fun c ↦ ((rowData ε F hK n).doublePair c).1).trans
      ((twoJointEquiv ε F).symm.sum_comp fun c ↦ ind ((rowData ε F hK n).doublePair c).1).symm
  rw [hj, count (circleTriangle ε F), rowEuler, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Fintype.card_subtype, Fintype.card_subtype]
  simp only [exists_region_regularEdge_iff ε hK hbeside, exists_region_discVertex_iff ε hK hbeside,
    count, Fintype.sum_sum_type, Fintype.sum_sigma, twoJointEquiv, circleTriangle,
    Equiv.coe_fn_symm_mk, Sum.elim_inl, Sum.elim_inr]
  have he : ∀ e, ((rowData ε F hK n).doublePair (.edge e)).1 =
      toTriangle {e.1.1, e.1.2, prevPoint ε e.1.1 e.1.2} := fun _ ↦ rfl
  have hs : ∀ s i, ((rowData ε F hK n).doublePair (.sector s i)).1 =
      chainTriangle ε s.1.1.1.1 s.1.1.1.2 (sectorStart ε F s) 0 := fun _ _ ↦ rfl
  have hv : ∀ v i, ((rowData ε F hK n).doublePair (.disc v i)).1 =
      chainTriangle ε v.1 (discStart T v.1) (nextPoint ε v.1 (discStart T v.1)) 0 := fun _ _ ↦ rfl
  simp only [he, hs, hv, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hS, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one, add_mul, one_mul, Finset.sum_add_distrib]
  ring

end Canon.ShadowRow
