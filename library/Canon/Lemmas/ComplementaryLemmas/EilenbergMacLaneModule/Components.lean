import Canon.Lemmas.ComplementaryLemmas.EilenbergMacLaneModule.Discrete
import Mathlib.Topology.Connected.PathConnected

/-!
# The path components of the loop spaces of a discrete module

Let `M` be a discrete module and consider the union of the iterated loop spaces of its iterated
deloopings with coordinates from `n` on. For `n = 0` the path components of the union are the
elements of `M`. For all other `n` the union is path connected.

## Main definitions

* `ComplementaryLemmas.EilenbergMacLane.elem`: the point of an element of the module.

## Main results

* `ComplementaryLemmas.EilenbergMacLane.joined_zero`: the union is path connected for `n ≠ 0`.
* `ComplementaryLemmas.EilenbergMacLane.exists_joined_elem`,
  `ComplementaryLemmas.EilenbergMacLane.eq_of_joined_elem`: the path components for `n = 0`.
-/

universe u

open Set Function Filter Topology
open scoped unitInterval

noncomputable section

namespace ComplementaryLemmas.EilenbergMacLane

namespace LoopTower

variable {k : Type u} [NormedCommRing k] {T : LoopTower k} {n : ℤ}

/-- A family that is joined to zero gives a point that is joined to zero. -/
theorem joined_of_null {m : ℕ} {x : T.Family m} (hx : n ≤ m ∧ IsStage n m x)
    (h : Null (Ico n m) (faces (Ico n m)) x) : Joined 0 (point x hx) := by
  obtain ⟨j, hj, y, hy, hyx⟩ := h
  have hs (s : I) : n ≤ m ∧ IsStage n m (y.comp (slice j s)) :=
    ⟨hx.1, (hy.mono subset_rfl (subset_insert _ _)).comp_move (fun _ _ _ => rfl) subset_rfl
      fun q hq hqj => hj (hqj ▸ hq.1)⟩
  have h0 : y.comp (slice j 0) = 0 := ContinuousMap.ext fun t =>
    hy.face (j, 0) (mem_insert _ _) _ (update_self ..)
  have h1 : y.comp (slice j 1) = x := ContinuousMap.ext fun t =>
    (hyx _ (update_self ..)).trans (hx.2.congr _ _ fun i hi =>
      update_of_ne (fun h : i = j => hj (h ▸ hi)) _ _)
  exact ⟨⟨⟨fun s => point _ (hs s), (continuous_point_iff hs).2 (continuous_slice j y)⟩,
    Subtype.ext ((congrArg (T.ι m) h0).trans (map_zero _)), Subtype.ext (congrArg (T.ι m) h1)⟩⟩

/-- A point that is joined to zero comes, at a late stage, from a family that is joined to zero. -/
theorem exists_null_of_joined {m : ℕ} {x : T.Family m} (hx : n ≤ m ∧ IsStage n m x)
    (h : Joined 0 (point x hx)) :
    ∃ (j : ℕ) (hj : m ≤ j), Null (Ico n j) (faces (Ico n j)) (T.tr hj x) := by
  obtain ⟨γ⟩ := h
  obtain ⟨j, hj⟩ := exists_stage_of_isCompact (isCompact_range γ.continuous)
  choose z hz hzγ using fun s => hj (γ s) (mem_range_self s)
  have hm := le_max_left m j
  have hj := le_max_right m j
  generalize max m j = l at hm hj
  have hz' (s : I) : n ≤ l ∧ IsStage n l (T.tr hj (z s)) :=
    ⟨(hz s).1.trans (by exact_mod_cast hj), (hz s).2.tr hj (hz s).1⟩
  have hzγ' (s : I) : point _ (hz' s) = γ s := (point_tr (hz s) hj).trans (hzγ s)
  have hzc : Continuous fun s => T.tr hj (z s) :=
    (continuous_point_iff hz').1 (γ.continuous.congr fun s => (hzγ' s).symm)
  refine ⟨l, hm, n - 1, fun h => by have := h.1; omega,
    ⟨fun t => T.tr hj (z (t (n - 1))) t, (hzc.comp (continuous_apply (n - 1))).eval continuous_id⟩,
    ⟨fun t t' h => ?_, fun q hq t ht => ?_⟩, fun t ht => ?_⟩
  · change T.tr hj (z (t (n - 1))) t = T.tr hj (z (t' (n - 1))) t'
    rw [h _ (mem_insert _ _)]
    exact (hz' _).2.congr t t' fun i hi => h i (mem_insert_of_mem _ hi)
  · change T.tr hj (z (t (n - 1))) t = 0
    rcases hq with rfl | hq
    · rw [show t (n - 1) = 0 from ht, eq_zero_of_point_eq_zero ((hzγ' 0).trans γ.source)]
      rfl
    · exact (hz' _).2.face q hq t ht
  · change T.tr hj (z (t (n - 1))) t = T.tr hm x t
    rw [ht, eq_of_ι_eq (hz' 1).2 (hx.2.tr hm hx.1)]
    exact congrArg Subtype.val (((hzγ' 1).trans γ.target).trans (point_tr hx hm).symm)

end LoopTower

open LoopTower

variable {k M : Type u} [CommRing k] [AddCommGroup M] [Module k M] {n : ℤ}

theorem insert_Ico {j : ℕ} (h : n ≤ j) : insert (j : ℤ) (Ico n j) = Ico n (j + 1 : ℕ) := by
  ext i
  simp only [mem_insert_iff, mem_Ico]
  omega

/-- Every point is joined to a point of an early stage. -/
theorem exists_joined_point {m j : ℕ} (hn : n ≤ m) (hmj : m ≤ j) {x : (tower k M).Family j}
    (hx : n ≤ j ∧ IsStage n j x) : ∃ (y : (tower k M).Family m) (hy : n ≤ m ∧ IsStage n m y),
      Joined (point y hy) (point x hx) := by
  induction j, hmj using Nat.le_induction with
  | base => exact ⟨x, hx, .refl _⟩
  | succ j hmj ih =>
    have hnj : n ≤ j := hn.trans (by exact_mod_cast hmj)
    have hx' := hx.2
    rw [IsStage, ← insert_Ico hnj] at hx'
    obtain ⟨g, hg, h⟩ := (hasSmallPaths_level k M j).exists_null_sub_suspend (k := DiscreteNorm k)
      (finite_Ico n (j : ℤ)) (i := j) (fun h => h.2.false) hx'
    rw [insert_Ico hnj] at h
    have hg' : n ≤ j ∧ IsStage (T := tower k M) n j g := ⟨hnj, hg⟩
    obtain ⟨y, hy, hyg⟩ := ih hg'
    refine ⟨y, hy, hyg.trans ?_⟩
    have hgs : n ≤ (j + 1 : ℕ) ∧ IsStage n (j + 1) ((tower k M).susp j g) := ⟨hx.1, hg'.2.susp hnj⟩
    have h1 : point g hg' = point _ hgs := (point_tr hg' j.le_succ).symm.trans
      (Subtype.ext (congrArg ((tower k M).ι (j + 1))
        ((tr_succ le_rfl j.le_succ _).trans (congrArg ((tower k M).susp j) (tr_self _)))))
    have h2 : Joined 0 (point x hx - point _ hgs) := by
      rw [point_sub]
      exact joined_of_null _ h
    rw [h1]
    have h3 := h2.map (continuous_add_const (point _ hgs))
    rwa [zero_add, sub_add_cancel] at h3

/-- If a family of iterated loops is joined to zero, so is the family. -/
theorem null_of_null_tr {m j : ℕ} (hn : n ≤ m) (hmj : m ≤ j) {x : (tower k M).Family m}
    (hx : IsStage n m x) (h : Null (Ico n j) (faces (Ico n j)) ((tower k M).tr hmj x)) :
    Null (Ico n m) (faces (Ico n m)) x := by
  induction j, hmj using Nat.le_induction with
  | base => rwa [tr_self] at h
  | succ j hmj ih =>
    have hnj : n ≤ j := hn.trans (by exact_mod_cast hmj)
    rw [tr_succ hmj, ← insert_Ico hnj] at h
    exact ih ((hasSmallPaths_level k M j).null_of_suspend (k := DiscreteNorm k)
      (finite_Ico n (j : ℤ)) (i := j) (fun h => h.2.false) (hx.tr hmj hn) h)

/-- A family of elements of a discrete module is constant. -/
theorem eq_of_discreteNorm (f : C(Cube, DiscreteNorm M)) (t t' : Cube) : f t = f t' :=
  PreconnectedSpace.constant inferInstance f.continuous

/-- **The union is path connected for `n ≠ 0`.** -/
theorem joined_zero (hn : n ≠ 0) (X : (tower k M).Space n) : Joined 0 X := by
  rcases lt_or_gt_of_ne hn with hn | hn
  · obtain ⟨m, x, hx, rfl⟩ := exists_point_eq X
    obtain ⟨y, hy, h⟩ := exists_joined_point (m := 0) hn.le m.zero_le hx
    refine Joined.trans (joined_of_null hy ?_) h
    have h0 : y = 0 := ContinuousMap.ext fun t => (eq_of_discreteNorm y t 0).trans
      (hy.2.face (n, 0) ⟨⟨le_rfl, hn⟩, Or.inl rfl⟩ 0 rfl)
    exact ⟨n - 1, fun h => by have := h.1; omega, 0, .zero, fun _ _ => by rw [h0]⟩
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = (m + 1 : ℕ) := ⟨n.toNat - 1, by omega⟩
    obtain ⟨j, hj, x, hx, rfl⟩ := exists_point_eq_of_le X (m + 1)
    obtain ⟨y, hy, h⟩ := exists_joined_point (m := m + 1) le_rfl hj hx
    refine Joined.trans (joined_of_null hy ?_) h
    obtain ⟨f, hf, -⟩ := exists_proj_eq (k := DiscreteNorm k) (H := (levels k M m).carrier) (y 0)
    have hc := (IsCube.cutCube (k := DiscreteNorm k) (H := (levels k M m).carrier) (D := ∅) (F := ∅)
      (y := .const _ f) ⟨fun _ _ _ => rfl, fun _ h => h.elim⟩ 0)
    have hI : Ico ((m + 1 : ℕ) : ℤ) (m + 1 : ℕ) = ∅ := Ico_self _
    have hF : faces ∅ = ∅ := eq_empty_of_forall_notMem fun q hq => hq.1
    rw [hI, hF]
    refine ⟨0, notMem_empty _, _, hc, fun t ht => ?_⟩
    change proj _ _ (cut _ _ (t 0) f) = y t
    rw [ht, cut_one, hf]
    exact hy.2.congr _ _ fun i hi => (hI.le hi).elim

theorem isStage_const (a : DiscreteNorm M) :
    IsStage (T := tower k M) 0 0 (.const Cube a) :=
  ⟨fun _ _ _ => rfl, fun _ hq => (lt_irrefl _ (hq.1.1.trans_lt hq.1.2)).elim⟩

variable (k M) in
/-- The point of an element of the module. -/
def elem : DiscreteNorm M →ₗ[DiscreteNorm k] (tower k M).Space 0 where
  toFun a := point (m := 0) (.const Cube a) ⟨le_rfl, isStage_const a⟩
  map_add' a b := Subtype.ext (((tower k M).ι 0).map_add (.const Cube a) (.const Cube b))
  map_smul' c a := Subtype.ext (((tower k M).ι 0).map_smul c (.const Cube a))

/-- Every point is joined to the point of an element. -/
theorem exists_joined_elem (X : (tower k M).Space 0) : ∃ a, Joined (elem k M a) X := by
  obtain ⟨m, x, hx, rfl⟩ := exists_point_eq X
  obtain ⟨y, hy, h⟩ := exists_joined_point (m := 0) le_rfl m.zero_le hx
  have hy0 : .const Cube (y 0) = y := ContinuousMap.ext fun t => eq_of_discreteNorm y 0 t
  exact ⟨y 0, (Subtype.ext (congrArg ((tower k M).ι 0) hy0) : elem k M (y 0) = point y hy) ▸ h⟩

/-- **The path components for `n = 0` are the elements of the module.** -/
theorem eq_of_joined_elem {a b : DiscreteNorm M} (h : Joined (elem k M a) (elem k M b)) :
    a = b := by
  have h1 := h.map (continuous_sub_right (elem k M a))
  rw [sub_self, ← map_sub] at h1
  obtain ⟨j, hj, h2⟩ := exists_null_of_joined ⟨le_rfl, isStage_const (b - a)⟩ h1
  obtain ⟨i, -, y, hy, hyx⟩ := null_of_null_tr le_rfl hj (isStage_const (b - a)) h2
  have h3 := (hyx (fun _ => 1) rfl).symm.trans ((eq_of_discreteNorm y _ (fun _ => 0)).trans
    (hy.face (i, 0) (mem_insert _ _) _ rfl))
  exact (sub_eq_zero.1 h3).symm

end ComplementaryLemmas.EilenbergMacLane
