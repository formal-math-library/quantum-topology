import Canon.Lemmas.ComplementaryLemmas.EilenbergMacLaneModule.Space
import Mathlib.Topology.Algebra.Group.CompactOpen
import Mathlib.Topology.Path

/-!
# The strict loop spaces of a tower

The union of the iterated loop spaces of a tower with coordinates from `n` on is homeomorphic to the
loop space of the union with coordinates from `n + 1` on.

## Main definitions

* `ComplementaryLemmas.EilenbergMacLane.LoopTower.evalAt`: the value of a point at a place of the interval.
* `ComplementaryLemmas.EilenbergMacLane.LoopTower.toLoop`: the homeomorphism.
-/

universe u

open Set Function Filter Topology
open scoped unitInterval

noncomputable section

namespace ComplementaryLemmas.EilenbergMacLane.LoopTower

variable {k : Type u} [NormedCommRing k] {T : LoopTower k} {n : ℤ}

variable (T) in
/-- The value of the coordinate `n`, for sequences of families. -/
def germEval (n : ℤ) (s : I) : T.Germ →ₗ[k] T.Germ :=
  Submodule.mapQ _ _
    { toFun := fun x m => (x m).comp (slice n s)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } fun x hx => by
        refine Eventually.mono hx fun m hm => ?_
        change (x m).comp (slice n s) = 0
        rw [hm]
        rfl

theorem slice_of_ne {s : I} {t : Cube} {i : ℤ} (h : i ≠ n) : slice n s t i = t i :=
  update_of_ne h _ _

theorem germEval_ι {m : ℕ} (hm : n + 1 ≤ m) (x : T.Family m) (s : I) :
    T.germEval n s (T.ι m x) = T.ι m (x.comp (slice n s)) := by
  refine (ι_eq_mk fun j hj => ?_).symm
  change _ = ((if h : m ≤ j then T.tr h else 0) x).comp (slice n s)
  rw [dif_pos hj, tr_comp hj _ fun t i hi => slice_of_ne (by omega)]

theorem IsStage.comp_slice {m : ℕ} (hm : n + 1 ≤ m) {x : T.Family m} (hx : IsStage n m x) (s : I) :
    IsStage (n + 1) m (x.comp (slice n s)) := by
  have hD : insert n (Ico (n + 1) (m : ℤ)) = Ico n m := by
    ext i
    simp only [mem_insert_iff, mem_Ico]
    omega
  have h : IsCube (insert n (Ico (n + 1) (m : ℤ))) (faces (Ico (n + 1) m)) x :=
    hx.mono hD.ge fun q hq => ⟨hD.le (mem_insert_of_mem _ hq.1), hq.2⟩
  exact h.comp_move (fun _ _ _ => rfl) subset_rfl fun q hq => by
    have := hq.1.1
    omega

theorem exists_point_eq_of_le (X : T.Space n) (j : ℕ) :
    ∃ (m : ℕ) (_ : j ≤ m) (x : T.Family m) (h : n ≤ m ∧ IsStage n m x), point x h = X := by
  obtain ⟨m, x, hx, rfl⟩ := exists_point_eq X
  exact ⟨max m j, le_max_right _ _, _, _, point_tr hx (le_max_left m j)⟩

variable (T n) in
/-- The value of a point at a place of the interval. -/
def evalAt (s : I) : T.Space n →ₗ[k] T.Space (n + 1) :=
  ((T.germEval n s).comp (T.union n).subtype).codRestrict (T.union (n + 1)) fun X => by
    obtain ⟨m, hm, x, hx, rfl⟩ := exists_point_eq_of_le (T := T) X (n + 1).toNat
    exact ⟨m, _, by omega, hx.2.comp_slice (by omega) s, (germEval_ι (by omega) x s).symm⟩

theorem evalAt_point {m : ℕ} (hm : n + 1 ≤ m) {x : T.Family m} (hx : n ≤ m ∧ IsStage n m x)
    (s : I) : evalAt T n s (point x hx) = point (x.comp (slice n s)) ⟨hm, hx.2.comp_slice hm s⟩ :=
  Subtype.ext (germEval_ι hm x s)

/-- The value depends continuously on the place. -/
theorem continuous_evalAt_left (X : T.Space n) : Continuous fun s => evalAt T n s X := by
  obtain ⟨m, hm, x, hx, rfl⟩ := exists_point_eq_of_le X (n + 1).toNat
  have hm' : n + 1 ≤ m := by omega
  simp only [evalAt_point hm']
  exact (continuous_point_iff fun s => ⟨hm', hx.2.comp_slice hm' s⟩).2 (continuous_slice n x)

/-- The values of a small point are small. -/
theorem evalAt_mem_nearZero {w : ℕ → ℝ} (hw : ∀ j, 0 < w j) {X : T.Space n}
    (hX : X ∈ nearZero T n w) (s : I) : evalAt T n s X ∈ nearZero T (n + 1) w := by
  obtain ⟨m, hm, x, hx, rfl⟩ := exists_point_eq_of_le X (n + 1).toNat
  have hm' : n + 1 ≤ m := by omega
  have h := near_of_mem_nearZero hw hX hx.1 hx.2 rfl
  refine ⟨m, _, hm', hx.2.comp_slice hm' s, ⟨?_, fun j hj hn t => ?_⟩, (germEval_ι hm' x s).symm⟩
  · exact lt_of_le_of_lt ((ContinuousMap.norm_le _ (norm_nonneg _)).2 fun t =>
      x.norm_coe_le_norm _) h.norm_lt
  · obtain ⟨g, hg⟩ := h.exists_near j hj (by omega) (slice n s t)
    refine ⟨g, lt_of_eq_of_lt (congrArg (fun y => ‖y - _‖) ?_) hg⟩
    refine ContinuousMap.ext fun t' => congrArg x (funext fun i => ?_)
    rcases eq_or_ne i n with rfl | hi
    · have h1 : mixWith j (slice i s t) t' i = slice i s t i := mixWith_of_lt (by omega)
      exact (update_self ..).trans ((h1.trans (update_self ..)).symm)
    · rw [slice_of_ne hi]
      rcases lt_or_ge i j with hij | hij
      · rw [mixWith_of_lt hij, mixWith_of_lt hij, slice_of_ne hi]
      · rw [mixWith_of_le hij, mixWith_of_le hij]

/-- The value depends continuously on the point and the place. -/
theorem continuous_evalAt : Continuous fun q : T.Space n × I => evalAt T n q.2 q.1 := by
  refine continuous_iff_continuousAt.2 fun ⟨X, s⟩ => ?_
  have h1 : Tendsto (fun q : T.Space n × I => evalAt T n q.2 (q.1 - X)) (𝓝 (X, s)) (𝓝 0) := by
    refine (hasBasis_nhds_zero T (n + 1)).tendsto_right_iff.2 fun w hw => ?_
    have h2 : Tendsto (fun q : T.Space n × I => q.1 - X) (𝓝 (X, s)) (𝓝 0) :=
      tendsto_sub_nhds_zero_iff.2 (continuous_fst.tendsto _)
    filter_upwards [h2 ((hasBasis_nhds_zero T n).mem_of_mem hw)] with q hq
    exact evalAt_mem_nearZero hw hq _
  have h3 : Tendsto (fun q : T.Space n × I => evalAt T n q.2 X) (𝓝 (X, s)) (𝓝 (evalAt T n s X)) :=
    ((continuous_evalAt_left X).comp continuous_snd).tendsto _
  have h4 := h1.add h3
  rw [zero_add] at h4
  exact h4.congr fun q => by rw [← map_add, sub_add_cancel]

/-- A point whose values are small is small. -/
theorem exists_mem_nearZero_of_evalAt {w : ℕ → ℝ} (hw : ∀ j, 0 < w j) :
    ∃ w' : ℕ → ℝ, (∀ j, 0 < w' j) ∧ ∀ X : T.Space n,
      (∀ s, evalAt T n s X ∈ nearZero T (n + 1) w') → X ∈ nearZero T n w := by
  let a := min (w 0) (w (n.toNat + 1))
  have ha : 0 < a := lt_min (hw _) (hw _)
  let w' : ℕ → ℝ := fun j => j.casesOn (a / 2) fun j => w (j + 1)
  have hw' (j : ℕ) : 0 < w' j := by cases j; exacts [half_pos ha, hw _]
  refine ⟨w', hw', fun X hX => ?_⟩
  obtain ⟨m, hm, x, hx, rfl⟩ := exists_point_eq_of_le X (n + 1).toNat
  have hm' : n + 1 ≤ m := by omega
  have h (s : I) := near_of_mem_nearZero hw' (hX s) hm' (hx.2.comp_slice hm' s)
    (germEval_ι hm' x s).symm
  have hself (t : Cube) : slice n (t n) t = t := update_eq_self _ _
  have hn : ‖x‖ < a := by
    refine lt_of_le_of_lt ((ContinuousMap.norm_le _ (half_pos ha).le).2 fun t => ?_)
      (half_lt_self ha)
    have := ((x.comp (slice n (t n))).norm_coe_le_norm t).trans (h (t n)).norm_lt.le
    rwa [ContinuousMap.comp_apply, hself] at this
  refine ⟨m, x, hx.1, hx.2, ⟨hn.trans_le (min_le_left _ _), fun j hj hnj t => ?_⟩, rfl⟩
  rcases eq_or_lt_of_le hnj with rfl | hnj
  · refine ⟨0, lt_of_le_of_lt ?_ (hn.trans_le (min_le_right _ _))⟩
    rw [show ContinuousMap.const Cube (0 : (T.level j).carrier) = 0 from rfl, map_zero, sub_zero]
    exact (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun t' => x.norm_coe_le_norm _
  · obtain ⟨g, hg⟩ := (h (t n)).exists_near j hj hnj t
    refine ⟨g, lt_of_eq_of_lt (congrArg (fun y => ‖y - _‖) ?_) hg⟩
    refine ContinuousMap.ext fun t' => congrArg x ?_
    have := hself (mixWith j t t')
    rw [mixWith_of_lt hnj] at this
    exact this.symm

variable (T n) in
/-- The loop of a point, as a map from the interval. -/
def toMap (X : T.Space n) : C(I, T.Space (n + 1)) :=
  ⟨fun s => evalAt T n s X, continuous_evalAt_left X⟩

theorem isInducing_toMap : IsInducing (toMap T n) := by
  refine isInducing_iff_nhds.2 fun X => le_antisymm ?_ ?_
  · exact ((ContinuousMap.continuous_of_continuous_uncurry _ continuous_evalAt).tendsto X).le_comap
  · intro V hV
    have h1 : (fun Z => X + Z) ⁻¹' V ∈ 𝓝 (0 : T.Space n) :=
      (continuous_const_add X).continuousAt.preimage_mem_nhds (by rwa [add_zero])
    obtain ⟨w, hw, hwV⟩ := (hasBasis_nhds_zero T n).mem_iff.1 h1
    obtain ⟨w', hw', h⟩ := exists_mem_nearZero_of_evalAt (T := T) (n := n) hw
    obtain ⟨O, hO, hOo, h0⟩ := mem_nhds_iff.1 ((hasBasis_nhds_zero T (n + 1)).mem_of_mem hw')
    refine ⟨(fun γ => γ - toMap T n X) ⁻¹' {γ | MapsTo γ univ O}, ?_, fun Y hY => ?_⟩
    · refine ((ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ hOo).preimage
        (continuous_id.sub continuous_const)).mem_nhds ?_
      intro s _
      change toMap T n X s - toMap T n X s ∈ O
      rwa [sub_self]
    · have := hwV (h (Y - X) fun s => hO (by
        rw [map_sub]
        exact hY (mem_univ s)))
      rwa [mem_preimage, add_sub_cancel] at this

theorem eq_zero_of_point_eq_zero {m : ℕ} {x : T.Family m} {h : n ≤ m ∧ IsStage n m x}
    (hx : point x h = 0) : x = 0 :=
  eq_of_ι_eq h.2 .zero ((congrArg Subtype.val hx).trans (map_zero (T.ι m)).symm)

theorem evalAt_end (X : T.Space n) {s : I} (hs : s = 0 ∨ s = 1) : evalAt T n s X = 0 := by
  obtain ⟨m, hm, x, hx, rfl⟩ := exists_point_eq_of_le X (n + 1).toNat
  have hm' : n + 1 ≤ m := by omega
  have h0 : x.comp (slice n s) = 0 := ContinuousMap.ext fun t =>
    hx.2.face (n, s) ⟨⟨le_rfl, by omega⟩, hs⟩ _ (update_self ..)
  rw [evalAt_point hm']
  exact Subtype.ext ((congrArg (T.ι m) h0).trans (map_zero _))

theorem injective_toMap : Injective (toMap T n) := by
  intro X Y h
  rw [← sub_eq_zero]
  have h0 (s : I) : evalAt T n s (X - Y) = 0 := by
    rw [map_sub]
    exact sub_eq_zero.2 (congrArg (fun γ : C(I, T.Space (n + 1)) => γ s) h)
  generalize X - Y = Z at h0
  obtain ⟨m, hm, x, hx, rfl⟩ := exists_point_eq_of_le Z (n + 1).toNat
  have hm' : n + 1 ≤ m := by omega
  have hx0 : x = 0 := ContinuousMap.ext fun t => by
    have h1 := h0 (t n)
    rw [evalAt_point hm'] at h1
    have h2 := congrArg (fun y : T.Family m => y t) (eq_zero_of_point_eq_zero h1)
    rwa [ContinuousMap.comp_apply, show slice n (t n) t = t from update_eq_self _ _] at h2
  exact Subtype.ext ((congrArg (T.ι m) hx0).trans (map_zero _))

/-- Every loop is the loop of a point. -/
theorem exists_toMap_eq {γ : C(I, T.Space (n + 1))} (h₀ : γ 0 = 0) (h₁ : γ 1 = 0) :
    ∃ X, toMap T n X = γ := by
  obtain ⟨m, hm⟩ := exists_stage_of_isCompact (isCompact_range γ.continuous)
  choose x hx hxγ using fun s => hm (γ s) (mem_range_self s)
  have hm' : n + 1 ≤ m := (hx 0).1
  have hxc : Continuous x := (continuous_point_iff hx).1 (γ.continuous.congr fun s => (hxγ s).symm)
  have hx0 : x 0 = 0 := eq_zero_of_point_eq_zero ((hxγ 0).trans h₀)
  have hx1 : x 1 = 0 := eq_zero_of_point_eq_zero ((hxγ 1).trans h₁)
  let y : T.Family m := ⟨fun t => x (t n) t, (hxc.comp (continuous_apply n)).eval continuous_id⟩
  have hy : IsStage n m y := by
    refine ⟨fun t t' h => ?_, fun q hq t ht => ?_⟩
    · change x (t n) t = x (t' n) t'
      rw [h n ⟨le_rfl, by omega⟩]
      exact (hx _).2.congr t t' fun i hi => h i ⟨by have := hi.1; omega, hi.2⟩
    · change x (t n) t = 0
      rcases eq_or_ne q.1 n with hqn | hqn
      · rw [← hqn, ht]
        rcases hq.2 with h | h
        · rw [h, hx0, ContinuousMap.zero_apply]
        · rw [h, hx1, ContinuousMap.zero_apply]
      · exact (hx _).2.face q ⟨⟨by have := hq.1.1; omega, hq.1.2⟩, hq.2⟩ t ht
  refine ⟨point y ⟨by omega, hy⟩, ContinuousMap.ext fun s => ?_⟩
  refine (evalAt_point hm' _ s).trans (Eq.trans ?_ (hxγ s))
  refine Subtype.ext (congrArg (T.ι m) (ContinuousMap.ext fun t => ?_))
  change x (update t n s n) (update t n s) = x s t
  rw [update_self]
  exact (hx s).2.congr _ _ fun i hi => update_of_ne (by have := hi.1; omega) _ _

variable (T n) in
/-- **The union is homeomorphic to the loop space of the next one.** -/
def toLoop : T.Space n ≃ₜ Path (0 : T.Space (n + 1)) 0 :=
  Equiv.toHomeomorphOfIsInducing
    (Equiv.ofBijective (fun X => ⟨toMap T n X, evalAt_end X (.inl rfl), evalAt_end X (.inr rfl)⟩)
      ⟨fun _ _ h => injective_toMap (congrArg Path.toContinuousMap h), fun γ => by
        obtain ⟨X, hX⟩ := exists_toMap_eq γ.source γ.target
        exact ⟨X, Path.ext (funext fun s => DFunLike.congr_fun hX s)⟩⟩)
    ((IsInducing.of_comp_iff (g := Path.toContinuousMap) ⟨rfl⟩).1 isInducing_toMap)

end ComplementaryLemmas.EilenbergMacLane.LoopTower
