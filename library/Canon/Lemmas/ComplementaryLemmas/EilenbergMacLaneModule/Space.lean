import Canon.Lemmas.ComplementaryLemmas.EilenbergMacLaneModule.Tower
import Mathlib.Topology.Algebra.FilterBasis

/-!
# The topology of the union of the iterated loop spaces of a tower

The union of the iterated loop spaces of a tower is a topological group. A neighbourhood of zero
consists of the small elements whose distances from all the stages are small, where a different
bound is allowed for every stage. So a compact set lies in one stage.

## Main definitions

* `ComplementaryLemmas.EilenbergMacLane.LoopTower.Space`: the union with its topology.
* `ComplementaryLemmas.EilenbergMacLane.LoopTower.point`: the point of a family of iterated loops.

## Main results

* `ComplementaryLemmas.EilenbergMacLane.LoopTower.continuous_point_iff`: the topology of a stage.
* `ComplementaryLemmas.EilenbergMacLane.LoopTower.exists_stage_of_isCompact`
-/

universe u

open Set Function Filter Topology
open scoped unitInterval Pointwise

noncomputable section

namespace ComplementaryLemmas.EilenbergMacLane.LoopTower

/-- The point of the cube with the coordinates below `j` from the first point and the others from
the second one. -/
def mix (j : ℤ) : C(Cube × Cube, Cube) where
  toFun q i := if i < j then q.1 i else q.2 i
  continuous_toFun := continuous_pi fun i => by
    split_ifs
    · exact (continuous_apply i).comp continuous_fst
    · exact (continuous_apply i).comp continuous_snd

/-- The mixture with a fixed point. -/
abbrev mixWith (j : ℤ) (t : Cube) : C(Cube, Cube) := (mix j).curry t

theorem mixWith_of_lt {j : ℤ} {t t' : Cube} {i : ℤ} (h : i < j) : mixWith j t t' i = t i := if_pos h

theorem mixWith_of_le {j : ℤ} {t t' : Cube} {i : ℤ} (h : j ≤ i) : mixWith j t t' i = t' i :=
  if_neg (not_lt.2 h)

variable {k : Type u} [NormedCommRing k] {T : LoopTower k}

theorem susp_comp {m : ℕ} (x : T.Family m) {f : C(Cube, Cube)} (hf : ∀ t, f t m = t m) :
    (T.susp m x).comp f = T.susp m (x.comp f) :=
  ContinuousMap.ext fun t => by
    rw [ContinuousMap.comp_apply, susp_apply, susp_apply, hf, ContinuousMap.comp_apply]

theorem tr_comp {m j : ℕ} (h : m ≤ j) (x : T.Family m) {f : C(Cube, Cube)}
    (hf : ∀ t (i : ℕ), m ≤ i → f t i = t i) : (T.tr h x).comp f = T.tr h (x.comp f) := by
  induction j, h using Nat.le_induction with
  | base => rw [tr_self, tr_self]
  | succ j h ih => rw [tr_succ h, tr_succ h, susp_comp _ fun t => hf t j h, ih]

theorem isCube_const {m : ℕ} (D : Set ℤ) (g : (T.level m).carrier) :
    IsCube D ∅ (.const Cube g) := ⟨fun _ _ _ => rfl, fun _ h => h.elim⟩

/-- A small family whose distances from the stages are small. -/
structure Near (w : ℕ → ℝ) (n : ℤ) (m : ℕ) (x : T.Family m) : Prop where
  norm_lt : ‖x‖ < w 0
  exists_near : ∀ (j : ℕ) (h : j ≤ m), n ≤ j → ∀ t : Cube, ∃ g : (T.level j).carrier,
    ‖x.comp (mixWith j t) - T.tr h (.const _ g)‖ < w (j + 1)

namespace Near

variable {w w' : ℕ → ℝ} {n : ℤ} {m j : ℕ} {x y : T.Family m}

theorem mono (hx : Near w n m x) (h : ∀ j, w j ≤ w' j) : Near w' n m x :=
  ⟨hx.norm_lt.trans_le (h 0), fun j hj hn t => (hx.exists_near j hj hn t).imp fun _ hg =>
    hg.trans_le (h _)⟩

theorem of_norm_lt (hx : ∀ j ≤ m + 1, ‖x‖ < w j) : Near w n m x := by
  refine ⟨hx 0 (Nat.zero_le _), fun j hj _ t => ⟨0, lt_of_le_of_lt ?_ (hx (j + 1) (by omega))⟩⟩
  rw [show ContinuousMap.const Cube (0 : (T.level j).carrier) = 0 from rfl, map_zero, sub_zero]
  exact (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun t' => x.norm_coe_le_norm _

protected theorem add (hx : Near w n m x) (hy : Near w' n m y) : Near (w + w') n m (x + y) := by
  refine ⟨(norm_add_le _ _).trans_lt (add_lt_add hx.norm_lt hy.norm_lt), fun j hj hn t => ?_⟩
  obtain ⟨g, hg⟩ := hx.exists_near j hj hn t
  obtain ⟨g', hg'⟩ := hy.exists_near j hj hn t
  refine ⟨g + g', lt_of_le_of_lt ?_ (add_lt_add hg hg')⟩
  refine le_trans (le_of_eq (congrArg norm ?_)) (norm_add_le _ _)
  rw [show ContinuousMap.const Cube (g + g') = .const _ g + .const _ g' from rfl, map_add,
    ContinuousMap.add_comp]
  abel

protected theorem neg (hx : Near w n m x) : Near w n m (-x) := by
  refine ⟨by rw [norm_neg]; exact hx.norm_lt, fun j hj hn t => ?_⟩
  obtain ⟨g, hg⟩ := hx.exists_near j hj hn t
  refine ⟨-g, lt_of_eq_of_lt ?_ hg⟩
  rw [← norm_neg (x.comp _ - _), show ContinuousMap.const Cube (-g) = -.const _ g from rfl, map_neg]
  refine congrArg norm ?_
  ext t'
  simp only [ContinuousMap.sub_apply, ContinuousMap.neg_apply, ContinuousMap.comp_apply]
  abel

protected theorem smul {a : k} (ha : ‖a‖ ≤ 1) (hx : Near w n m x) : Near w n m (a • x) := by
  have h (y : T.Family m) : ‖a • y‖ ≤ ‖y‖ :=
    (norm_smul_le a y).trans (mul_le_of_le_one_left (norm_nonneg y) ha)
  refine ⟨(h x).trans_lt hx.norm_lt, fun j hj hn t => ?_⟩
  obtain ⟨g, hg⟩ := hx.exists_near j hj hn t
  refine ⟨a • g, lt_of_le_of_lt (le_of_eq_of_le (congrArg norm ?_) (h _)) hg⟩
  rw [smul_sub, ← map_smul]
  rfl

/-- The suspension of a family is as near to the stages as the family. -/
protected theorem susp (hw : ∀ j, 0 < w j) (hs : IsStage n m x) (hn : n ≤ m) (hx : Near w n m x) :
    Near w n (m + 1) (T.susp m x) := by
  refine ⟨(norm_susp_le m x).trans_lt hx.norm_lt, fun j hj hnj t => ?_⟩
  rcases Nat.lt_or_ge m j with h | h
  · obtain rfl : j = m + 1 := by omega
    refine ⟨T.susp m x t, ?_⟩
    rw [tr_self]
    refine lt_of_eq_of_lt ?_ (hw _)
    rw [norm_eq_zero, sub_eq_zero]
    refine ContinuousMap.ext fun t' => ?_
    exact (hs.susp hn).congr _ _ fun i hi => mixWith_of_lt hi.2
  · obtain ⟨g, hg⟩ := hx.exists_near j h hnj t
    refine ⟨g, lt_of_le_of_lt ?_ hg⟩
    rw [tr_succ h, susp_comp _ fun t' => mixWith_of_le (by exact_mod_cast h), ← map_sub]
    exact norm_susp_le m _

protected theorem tr (hw : ∀ j, 0 < w j) (hs : IsStage n m x) (hn : n ≤ m) (hx : Near w n m x)
    (h : m ≤ j) : Near w n j (T.tr h x) := by
  induction j, h using Nat.le_induction with
  | base => rwa [tr_self]
  | succ j h ih =>
    rw [tr_succ h]
    exact ih.susp hw (hs.tr h hn) (hn.trans (by exact_mod_cast h))

theorem of_tr (hs : IsStage n m x) (h : m ≤ j) (hx : Near w n j (T.tr h x)) : Near w n m x := by
  refine ⟨(norm_tr h hs.indep).2 ▸ hx.norm_lt, fun i hi hn t => ?_⟩
  obtain ⟨g, hg⟩ := hx.exists_near i (hi.trans h) hn t
  refine ⟨g, lt_of_eq_of_lt ?_ hg⟩
  rw [← tr_tr hi h, tr_comp h _ fun t' l hl => mixWith_of_le (by exact_mod_cast hi.trans hl),
    ← map_sub]
  refine (norm_tr h (IsCube.sub ⟨fun t' t'' htt => ?_, fun _ h => h.elim⟩
    (norm_tr hi (isCube_const _ g)).1)).2.symm
  refine hs.congr _ _ fun l hl => ?_
  change (if l < i then t l else t' l) = if l < i then t l else t'' l
  rw [htt l hl.2]

end Near

/-- The elements of the union that are near to all stages. -/
def nearZero (T : LoopTower k) (n : ℤ) (w : ℕ → ℝ) : Set (T.union n) :=
  {X | ∃ (m : ℕ) (x : T.Family m), n ≤ m ∧ IsStage n m x ∧ Near w n m x ∧ T.ι m x = X.1}

theorem nearZero_mono {n : ℤ} {w w' : ℕ → ℝ} (h : ∀ j, w j ≤ w' j) :
    nearZero T n w ⊆ nearZero T n w' := fun _ ⟨m, x, hm, hx, hw, hX⟩ =>
  ⟨m, x, hm, hx, hw.mono h, hX⟩

/-- A point of a stage is near to zero when its family is. -/
theorem near_of_mem_nearZero {n : ℤ} {w : ℕ → ℝ} (hw : ∀ j, 0 < w j) {X : T.union n}
    (hX : X ∈ nearZero T n w) {m : ℕ} {x : T.Family m} (hn : n ≤ m) (hx : IsStage n m x)
    (h : T.ι m x = X.1) : Near w n m x := by
  obtain ⟨j, y, hj, hy, hyw, hyX⟩ := hX
  have h1 : T.tr (le_max_left m j) x = T.tr (le_max_right m j) y :=
    eq_of_ι_eq (hx.tr _ hn) (hy.tr _ hj) (by rw [ι_tr, ι_tr, h, hyX])
  exact .of_tr hx (le_max_left m j) (h1 ▸ hyw.tr hw hy hj (le_max_right m j))

/-- The neighbourhoods of zero in the union. -/
@[instance_reducible]
def basis (T : LoopTower k) (n : ℤ) : AddGroupFilterBasis (T.union n) where
  sets := {V | ∃ w : ℕ → ℝ, (∀ j, 0 < w j) ∧ nearZero T n w = V}
  nonempty := ⟨_, fun _ => 1, fun _ => one_pos, rfl⟩
  inter_sets := by
    rintro _ _ ⟨w, hw, rfl⟩ ⟨w', hw', rfl⟩
    exact ⟨_, ⟨fun j => min (w j) (w' j), fun j => lt_min (hw j) (hw' j), rfl⟩,
      subset_inter (nearZero_mono fun _ => min_le_left _ _)
        (nearZero_mono fun _ => min_le_right _ _)⟩
  zero' := by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨n.toNat, 0, by omega, .zero, .of_norm_lt fun j _ => by rw [norm_zero]; exact hw j,
      map_zero _⟩
  add' := by
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨_, ⟨fun j => w j / 2, fun j => half_pos (hw j), rfl⟩, ?_⟩
    rintro _ ⟨X, ⟨m, x, hm, hx, hxw, hX⟩, Y, ⟨j, y, hj, hy, hyw, hY⟩, rfl⟩
    have h := (hxw.tr (fun j => half_pos (hw j)) hx hm (le_max_left m j)).add
      (hyw.tr (fun j => half_pos (hw j)) hy hj (le_max_right m j))
    refine ⟨max m j, _, hm.trans (by simp), (hx.tr _ hm).add (hy.tr _ hj),
      h.mono fun j => (add_halves (w j)).le, ?_⟩
    rw [map_add, ι_tr, ι_tr, hX, hY]
    rfl
  neg' := by
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨_, ⟨w, hw, rfl⟩, fun X ⟨m, x, hm, hx, hxw, hX⟩ => ⟨m, -x, hm, hx.neg, hxw.neg, ?_⟩⟩
    rw [map_neg, hX]
    rfl
  conj' X V hV := ⟨V, hV, fun Y hY => by
    change X + Y + -X ∈ V
    rwa [add_neg_cancel_comm]⟩

/-- The union of the iterated loops with coordinates from `n` on, as a topological module. -/
def Space (T : LoopTower k) (n : ℤ) : Type u := T.union n

variable {n : ℤ}

instance : AddCommGroup (T.Space n) := inferInstanceAs (AddCommGroup (T.union n))
instance : Module k (T.Space n) := inferInstanceAs (Module k (T.union n))
instance : TopologicalSpace (T.Space n) := (basis T n).topology
instance : IsTopologicalAddGroup (T.Space n) := (basis T n).isTopologicalAddGroup

theorem hasBasis_nhds_zero (T : LoopTower k) (n : ℤ) :
    (𝓝 (0 : T.Space n)).HasBasis (fun w : ℕ → ℝ => ∀ j, 0 < w j) (nearZero T n) := by
  refine ⟨fun V => ((basis T n).nhds_zero_hasBasis.mem_iff).trans ⟨?_, ?_⟩⟩
  · rintro ⟨_, ⟨w, hw, rfl⟩, h⟩
    exact ⟨w, hw, h⟩
  · rintro ⟨w, hw, h⟩
    exact ⟨_, ⟨w, hw, rfl⟩, h⟩

/-- The scalars of norm at most one act continuously. -/
theorem continuous_const_smul_of_norm_le {a : k} (ha : ‖a‖ ≤ 1) :
    Continuous fun X : T.Space n => a • X := by
  refine continuous_of_continuousAt_zero (DistribSMul.toAddMonoidHom (T.Space n) a) ?_
  rw [ContinuousAt, map_zero]
  refine ((hasBasis_nhds_zero T n).tendsto_iff (hasBasis_nhds_zero T n)).2 fun w hw => ⟨w, hw, ?_⟩
  rintro X ⟨m, x, hm, hx, hxw, hX⟩
  exact ⟨m, a • x, hm, hx.smul a, hxw.smul ha,
    (map_smul _ _ _).trans (congrArg (a • ·) hX)⟩

/-- The point of a family of iterated loops. -/
def point {m : ℕ} (x : T.Family m) (h : n ≤ m ∧ IsStage n m x) : T.Space n :=
  ⟨T.ι m x, m, x, h.1, h.2, rfl⟩

theorem exists_point_eq (X : T.Space n) :
    ∃ (m : ℕ) (x : T.Family m) (h : n ≤ m ∧ IsStage n m x), point x h = X := by
  obtain ⟨_, m, x, hm, hx, rfl⟩ := X
  exact ⟨m, x, ⟨hm, hx⟩, rfl⟩

/-- The point of a family at a later stage. -/
theorem point_tr {m j : ℕ} {x : T.Family m} (hx : n ≤ m ∧ IsStage n m x) (h : m ≤ j) :
    point (T.tr h x) ⟨hx.1.trans (by exact_mod_cast h), hx.2.tr h hx.1⟩ = point x hx :=
  Subtype.ext (ι_tr h x)

theorem point_sub {m : ℕ} {x y : T.Family m} (hx : n ≤ m ∧ IsStage n m x)
    (hy : n ≤ m ∧ IsStage n m y) :
    point x hx - point y hy = point (x - y) ⟨hx.1, hx.2.sub hy.2⟩ :=
  Subtype.ext (map_sub _ _ _).symm

/-- The points of a stage depend continuously on the family, and conversely. -/
theorem continuous_point_iff {Z : Type*} [TopologicalSpace Z] {m : ℕ} {f : Z → T.Family m}
    (hf : ∀ z, n ≤ m ∧ IsStage n m (f z)) :
    (Continuous fun z => point (f z) (hf z)) ↔ Continuous f := by
  simp only [continuous_iff_continuousAt, ContinuousAt]
  refine forall_congr' fun z => ?_
  rw [← tendsto_sub_nhds_zero_iff, ← tendsto_sub_nhds_zero_iff (x := f z),
    (hasBasis_nhds_zero T n).tendsto_right_iff]
  simp only [point_sub]
  constructor
  · refine fun h => Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [h (fun _ => ε) fun _ => hε] with z' hz'
    rw [dist_zero_right]
    exact (near_of_mem_nearZero (fun _ => hε) hz' (hf z).1 ((hf z').2.sub (hf z).2) rfl).norm_lt
  · intro h w hw
    have h1 : ∀ j ∈ Finset.range (m + 2), ∀ᶠ z' in 𝓝 z, ‖f z' - f z‖ < w j := fun j _ =>
      (Metric.tendsto_nhds.1 h (w j) (hw j)).mono fun z' hz' => by rwa [dist_zero_right] at hz'
    filter_upwards [(Finset.eventually_all _).2 h1] with z' hz'
    exact ⟨m, _, (hf z).1, (hf z').2.sub (hf z).2,
      .of_norm_lt fun j hj => hz' j (Finset.mem_range.2 (by omega)), rfl⟩

theorem tr_apply {m j : ℕ} (h : m ≤ j) (x : T.Family m) (t : Cube) :
    T.tr h x t = T.tr h (.const _ (x t)) t := by
  induction j, h using Nat.le_induction with
  | base => rw [tr_self, tr_self]; rfl
  | succ j h ih => rw [tr_succ h, tr_succ h, susp_apply, susp_apply, ih]

/-- The elements of a module are a closed part of the families of iterated loops. -/
theorem isClosedEmbedding_tr_const {m j : ℕ} (h : m ≤ j) :
    IsClosedEmbedding fun g : (T.level m).carrier => T.tr h (.const Cube g) := by
  refine (Isometry.of_dist_eq fun g g' => ?_).isClosedEmbedding
  rw [dist_eq_norm, ← map_sub, dist_eq_norm]
  have h1 : ContinuousMap.const Cube g - .const Cube g' = .const Cube (g - g') := rfl
  rw [h1, (norm_tr h (isCube_const _ _)).2]
  exact le_antisymm ((ContinuousMap.norm_le _ (norm_nonneg _)).2 fun _ => le_rfl)
    ((ContinuousMap.const Cube (g - g')).norm_coe_le_norm 0)

/-- A family whose distance from a stage is zero comes from the stage. -/
theorem exists_tr_eq {m j : ℕ} (h : j ≤ m) {y : T.Family m} (hy : IsStage n m y)
    (hyj : ∀ ε > 0, ∀ t : Cube, ∃ g : (T.level j).carrier,
      ‖y.comp (mixWith j t) - T.tr h (.const _ g)‖ < ε) :
    ∃ x : T.Family j, IsStage n j x ∧ T.tr h x = y := by
  have hL := isClosedEmbedding_tr_const (T := T) h
  have hmem (t : Cube) : y.comp (mixWith j t) ∈ range fun g : (T.level j).carrier =>
      T.tr h (.const Cube g) := by
    rw [← hL.isClosed_range.closure_eq]
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    obtain ⟨g, hg⟩ := hyj ε hε t
    exact ⟨_, ⟨g, rfl⟩, by rwa [dist_eq_norm]⟩
  choose g hg using hmem
  have hΦ : Continuous fun t : Cube => y.comp (mixWith j t) :=
    (ContinuousMap.continuous_postcomp y).comp (mix j).curry.continuous
  refine ⟨⟨g, hL.isInducing.continuous_iff.2 (hΦ.congr fun t => (hg t).symm)⟩,
    ⟨fun t t' htt' => hL.injective ?_, fun q hq t ht => hL.injective ?_⟩, ?_⟩
  · refine (hg t).trans (Eq.trans (ContinuousMap.ext fun t'' => ?_) (hg t').symm)
    refine hy.congr _ _ fun i hi => ?_
    rcases lt_or_ge i j with hij | hij
    · rw [mixWith_of_lt hij, mixWith_of_lt hij, htt' i ⟨hi.1, hij⟩]
    · rw [mixWith_of_le hij, mixWith_of_le hij]
  · refine (hg t).trans (Eq.trans (ContinuousMap.ext fun t'' => ?_)
      (map_zero (T.tr h)).symm)
    exact hy.face q ⟨⟨hq.1.1, hq.1.2.trans_le (by exact_mod_cast h)⟩, hq.2⟩ _
      ((mixWith_of_lt hq.1.2).trans ht)
  · refine ContinuousMap.ext fun t => ?_
    rw [tr_apply]
    refine (congrArg (fun f : T.Family m => f t) (hg t)).trans (congrArg y (funext fun i => ?_))
    exact ite_self _

/-- **A compact set lies in one stage.** -/
theorem exists_stage_of_isCompact {K : Set (T.Space n)} (hK : IsCompact K) :
    ∃ m : ℕ, ∀ X ∈ K, ∃ (x : T.Family m) (h : n ≤ m ∧ IsStage n m x), point x h = X := by
  by_contra! hm
  have key (m : ℕ) : ∃ ε > 0, n ≤ m → ∃ X ∈ K, ∃ (j : ℕ) (h : m ≤ j) (y : T.Family j)
      (hy : n ≤ j ∧ IsStage n j y), point y hy = X ∧ ∃ t : Cube, ∀ g : (T.level m).carrier,
        ε ≤ ‖y.comp (mixWith m t) - T.tr h (.const _ g)‖ := by
    by_cases hnm : n ≤ m
    · obtain ⟨X, hXK, hX⟩ := hm m
      obtain ⟨j, y, hy, rfl⟩ := exists_point_eq X
      have hmax := le_max_left j m
      by_contra! h
      obtain ⟨x, hx, hxy⟩ := exists_tr_eq (le_max_right j m) (hy.2.tr hmax hy.1) fun ε hε t => by
        obtain ⟨-, h⟩ := h ε hε
        exact h _ hXK _ (le_max_right j m) _ ⟨hy.1.trans (by simp), hy.2.tr hmax hy.1⟩
          (point_tr hy hmax) t
      refine hX x ⟨hnm, hx⟩ ?_
      rw [← point_tr ⟨hnm, hx⟩ (le_max_right j m), ← point_tr hy hmax]
      exact Subtype.ext (congrArg (T.ι _) hxy)
    · exact ⟨1, one_pos, fun h => (hnm h).elim⟩
  choose ε hε hX using key
  let w : ℕ → ℝ := fun j => j.casesOn 1 ε
  have hw (j : ℕ) : 0 < w j := by cases j; exacts [one_pos, hε _]
  obtain ⟨F, -, hF⟩ := hK.elim_nhds_subcover (fun f => {X | X - f ∈ nearZero T n w}) fun f _ => by
    have h : Tendsto (fun X : T.Space n => X - f) (𝓝 f) (𝓝 0) :=
      tendsto_sub_nhds_zero_iff.2 tendsto_id
    exact h ((hasBasis_nhds_zero T n).mem_of_mem hw)
  choose a z hz hza using fun f : T.Space n => exists_point_eq f
  let m := max n.toNat (F.sup a)
  obtain ⟨X, hXK, j, hmj, y, hy, rfl, t, ht⟩ := hX m (by omega)
  obtain ⟨f, hfF, hf⟩ := mem_iUnion₂.1 (hF hXK)
  have haf : a f ≤ m := (Finset.le_sup hfF).trans (le_max_right _ _)
  have hzm := (hz f).2.tr haf (hz f).1
  have hsub : y - T.tr hmj (T.tr haf (z f)) = y - T.tr (haf.trans hmj) (z f) := by rw [tr_tr]
  obtain ⟨g, hg⟩ := (near_of_mem_nearZero (T := T) hw hf hy.1
    (hy.2.sub ((hz f).2.tr (haf.trans hmj) (hz f).1)) (by
      rw [map_sub, ι_tr]
      exact congrArg (fun Y : T.union n => T.ι j y - Y.1) (hza f))).exists_near m hmj (by omega) t
  refine (ht (g + T.tr haf (z f) t)).not_gt (lt_of_eq_of_lt (congrArg norm ?_) hg)
  have h1 : (T.tr haf (z f)).comp (mixWith m t) = .const _ (T.tr haf (z f) t) :=
    ContinuousMap.ext fun t' => hzm.congr _ _ fun i hi => mixWith_of_lt hi.2
  have h2 : (T.tr hmj (T.tr haf (z f))).comp (mixWith m t) =
      T.tr hmj (.const _ (T.tr haf (z f) t)) := by
    rw [tr_comp hmj _ fun t' i hi => mixWith_of_le (by exact_mod_cast hi), h1]
  rw [← hsub, show ContinuousMap.const Cube (g + T.tr haf (z f) t) =
    .const _ g + .const _ (T.tr haf (z f) t) from rfl, map_add, ← h2]
  ext t'
  simp only [ContinuousMap.sub_apply, ContinuousMap.add_apply, ContinuousMap.comp_apply]
  abel

end ComplementaryLemmas.EilenbergMacLane.LoopTower
