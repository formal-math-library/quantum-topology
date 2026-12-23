import Canon.AlgebraicTopology.Operad.Augmentation
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real

/-!
# Step maps, and operads with contractible Hausdorff spaces

A *step map* to a set `X` is a map `[0, 1) → X` that is constant on an interval to the right of
every point. The distance of two step maps is the Lebesgue (outer) measure of the set where they
differ. So the step maps to `X` form a metric space, which is contractible if `X` has a point.

Everything built from finite products of sets by maps can be done pointwise, and the resulting maps
between spaces of step maps are continuous. This turns an operad `C`, whose topologies are
forgotten, into an operad `ComplementaryLemmas.StepMap.operad C` whose spaces are metric and contractible;
the symmetric groups act freely on it if they do on `C`.
-/

universe u v w

open MeasureTheory Topology Filter

namespace ComplementaryLemmas

/-- A step map to `X`: a map `[0, 1) → X` that is constant near each point, on its right. -/
@[ext]
structure StepMap (X : Type u) : Type u where
  /-- The underlying map. -/
  toFun : Set.Ico (0 : ℝ) 1 → X
  /-- Near `s` and to its right the map has the value that it takes at `s`. -/
  eventually_eq : ∀ s, ∀ᶠ t in 𝓝[≥] s, toFun t = toFun s

namespace StepMap

variable {X : Type u} {Y : Type v} {Z : Type w}

instance : FunLike (StepMap X) (Set.Ico (0 : ℝ) 1) X where
  coe := toFun
  coe_injective _ _ := StepMap.ext

/-- The set of points where two step maps differ. -/
def diff (f g : StepMap X) : Set ℝ :=
  Subtype.val '' {t | f t ≠ g t}

/-- The set where two step maps differ lies in `[0, 1)`, so its measure is finite. -/
theorem volume_diff_ne_top (f g : StepMap X) : volume (diff f g) ≠ ⊤ := by
  refine ((measure_mono (t := Set.Ico (0 : ℝ) 1) ?_).trans_lt ?_).ne
  · rintro _ ⟨t, -, rfl⟩
    exact t.2
  · rw [Real.volume_Ico]
    exact ENNReal.ofReal_lt_top

/-- The distance of two step maps is the outer measure of the set where they differ. -/
noncomputable instance : MetricSpace (StepMap X) where
  dist f g := volume.real (diff f g)
  dist_self f := by
    have : diff f f = ∅ := by simp [diff]
    rw [this, measureReal_empty]
  dist_comm f g := by simp only [diff, ne_comm]
  dist_triangle f g h := by
    refine (measureReal_mono (s₂ := diff f g ∪ diff g h) ?_ ?_).trans (measureReal_union_le _ _)
    · rintro _ ⟨t, ht, rfl⟩
      by_cases hfg : f t = g t
      · exact Or.inr ⟨t, fun hgh => ht (hfg.trans hgh), rfl⟩
      · exact Or.inl ⟨t, hfg, rfl⟩
    · exact (measure_union_lt_top (volume_diff_ne_top f g).lt_top
        (volume_diff_ne_top g h).lt_top).ne
  eq_of_dist_eq_zero {f g} h := by
    refine DFunLike.ext _ _ fun s => ?_
    by_contra hs
    have hev : ∀ᶠ t in 𝓝[≥] s, f t ≠ g t := by
      filter_upwards [f.eventually_eq s, g.eventually_eq s] with t hf hg
      exact fun ht => hs (hf.symm.trans (ht.trans hg))
    obtain ⟨u, hu, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 hev
    have hle : Set.Ico (s : ℝ) u ⊆ diff f g := fun t ht =>
      ⟨⟨t, s.2.1.trans ht.1, ht.2.trans u.2.2⟩, hsub ⟨ht.1, ht.2⟩, rfl⟩
    have hpos : 0 < volume (diff f g) := lt_of_lt_of_le (by
      rw [Real.volume_Ico, ENNReal.ofReal_pos, sub_pos]; exact hu) (measure_mono hle)
    exact (ENNReal.toReal_pos hpos.ne' (volume_diff_ne_top f g)).ne' h

/-- If two step maps agree outside a set, then their distance is at most its measure. -/
theorem dist_le_of_diff_subset {f g : StepMap X} {s : Set ℝ} (h : diff f g ⊆ s)
    (hs : volume s ≠ ⊤) : dist f g ≤ volume.real s :=
  measureReal_mono h hs

/-! ### Contractions -/

/-- The constant step map. -/
def const (x : X) : StepMap X :=
  ⟨fun _ => x, fun _ => .of_forall fun _ => rfl⟩

open Classical in
/-- The step map with value `x` before `a` that agrees with `f` from `a` on. -/
noncomputable def cut (x : X) (a : ℝ) (f : StepMap X) : StepMap X where
  toFun t := if t.1 < a then x else f t
  eventually_eq s := by
    by_cases hs : s.1 < a
    · filter_upwards [nhdsWithin_le_nhds ((continuous_subtype_val.tendsto s).eventually
        (Iio_mem_nhds hs))] with t ht
      rw [if_pos hs, if_pos ht]
    · filter_upwards [f.eventually_eq s, self_mem_nhdsWithin] with t ht hst
      rw [if_neg hs, if_neg fun h => hs (lt_of_le_of_lt hst h)]
      exact ht

/-- `cut x a f` depends continuously on the place `a` and on `f`. -/
theorem dist_cut_le (x : X) (a b : ℝ) (f g : StepMap X) :
    dist (cut x a f) (cut x b g) ≤ |a - b| + dist f g := by
  have hsub : diff (cut x a f) (cut x b g) ⊆ Set.Ico (min a b) (max a b) ∪ diff f g := by
    rintro _ ⟨t, ht, rfl⟩
    by_cases h : min a b ≤ t.1 ∧ t.1 < max a b
    · exact Or.inl h
    · refine Or.inr ⟨t, fun hfg => ht ?_, rfl⟩
      change (if t.1 < a then x else f t) = if t.1 < b then x else g t
      rw [hfg]
      rcases not_and_or.1 h with h | h
      · rw [not_le, lt_min_iff] at h
        rw [if_pos h.1, if_pos h.2]
      · rw [not_lt, max_le_iff] at h
        rw [if_neg h.1.not_gt, if_neg h.2.not_gt]
  refine (dist_le_of_diff_subset hsub ?_).trans ((measureReal_union_le _ _).trans ?_)
  · refine (measure_union_lt_top ?_ (volume_diff_ne_top f g).lt_top).ne
    rw [Real.volume_Ico]
    exact ENNReal.ofReal_lt_top
  · refine add_le_add (le_of_eq ?_) le_rfl
    rw [Real.volume_real_Ico_of_le min_le_max, max_sub_min_eq_abs, abs_sub_comm]

/-- The step maps to a set with a point form a contractible space. -/
instance [Nonempty X] : ContractibleSpace (StepMap X) := by
  refine (contractible_iff_id_nullhomotopic _).2 ⟨const (Classical.arbitrary X), ⟨?_⟩⟩
  exact
    { toFun := fun p => cut (Classical.arbitrary X) p.1 p.2
      continuous_toFun := by
        refine continuous_iff_continuousAt.2 fun q => tendsto_iff_dist_tendsto_zero.2 ?_
        refine squeeze_zero (fun _ => dist_nonneg)
          (fun p => dist_cut_le (Classical.arbitrary X) p.1 q.1 p.2 q.2) ?_
        have hc : Continuous fun p : unitInterval × StepMap X =>
            |(p.1 : ℝ) - q.1| + dist p.2 q.2 := by fun_prop
        simpa using hc.tendsto q
      map_zero_left := fun f => DFunLike.ext _ _ fun t => if_neg t.2.1.not_gt
      map_one_left := fun f => DFunLike.ext _ _ fun t => if_pos t.2.2 }

/-! ### Pointwise operations -/

/-- Apply a map to the values of a step map. -/
def map (φ : X → Y) (f : StepMap X) : StepMap Y :=
  ⟨fun t => φ (f t), fun s => (f.eventually_eq s).mono fun _ h => congrArg φ h⟩

/-- Apply a map of two variables to the values of two step maps. -/
def map₂ (φ : X → Y → Z) (f : StepMap X) (g : StepMap Y) : StepMap Z where
  toFun t := φ (f t) (g t)
  eventually_eq s := by
    filter_upwards [f.eventually_eq s, g.eventually_eq s] with t hf hg
    exact congrArg₂ φ hf hg

/-- A finite family of step maps is a step map to the product. -/
def pi {ι : Type*} [Finite ι] {Y : ι → Type v} (g : ∀ i, StepMap (Y i)) :
    StepMap (∀ i, Y i) where
  toFun t i := g i t
  eventually_eq s :=
    (eventually_all.2 fun i => (g i).eventually_eq s).mono fun _ h => funext h

/-- Applying a map to the values is continuous: it does not increase distances. -/
theorem continuous_map (φ : X → Y) : Continuous (map φ) := by
  refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun f g => ?_)
  rw [NNReal.coe_one, one_mul]
  refine dist_le_of_diff_subset ?_ (volume_diff_ne_top f g)
  rintro _ ⟨t, ht, rfl⟩
  exact ⟨t, fun h => ht (congrArg φ h), rfl⟩

/-- Where both arguments agree, so do the values of a map of two variables. -/
theorem dist_map₂_le (φ : X → Y → Z) (f f' : StepMap X) (g g' : StepMap Y) :
    dist (map₂ φ f g) (map₂ φ f' g') ≤ dist f f' + dist g g' := by
  refine (dist_le_of_diff_subset (s := diff f f' ∪ diff g g') ?_ ?_).trans
    (measureReal_union_le _ _)
  · rintro _ ⟨t, ht, rfl⟩
    by_cases hf : f t = f' t
    · exact Or.inr ⟨t, fun hg => ht (congrArg₂ φ hf hg), rfl⟩
    · exact Or.inl ⟨t, hf, rfl⟩
  · exact (measure_union_lt_top (volume_diff_ne_top f f').lt_top
      (volume_diff_ne_top g g').lt_top).ne

/-- Applying a map of two variables to the values is continuous. -/
theorem continuous_map₂ (φ : X → Y → Z) :
    Continuous fun p : StepMap X × StepMap Y => map₂ φ p.1 p.2 := by
  refine continuous_iff_continuousAt.2 fun q => tendsto_iff_dist_tendsto_zero.2 ?_
  refine squeeze_zero (fun _ => dist_nonneg) (fun p => dist_map₂_le φ p.1 q.1 p.2 q.2) ?_
  have hc : Continuous fun p : StepMap X × StepMap Y => dist p.1 q.1 + dist p.2 q.2 := by
    fun_prop
  simpa using hc.tendsto q

/-- Two families of step maps agree where all their members do. -/
theorem dist_pi_le {ι : Type*} [Fintype ι] {Y : ι → Type v} (g g' : ∀ i, StepMap (Y i)) :
    dist (pi g) (pi g') ≤ ∑ i, dist (g i) (g' i) := by
  refine (dist_le_of_diff_subset (s := ⋃ i ∈ Finset.univ, diff (g i) (g' i)) ?_ ?_).trans
    (measureReal_biUnion_finset_le _ _)
  · rintro _ ⟨t, ht, rfl⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.1 ht
    exact Set.mem_biUnion (Finset.mem_univ i) ⟨t, hi, rfl⟩
  · exact (measure_biUnion_lt_top (Finset.finite_toSet _)
      fun i _ => (volume_diff_ne_top (g i) (g' i)).lt_top).ne

/-- A finite family depends continuously, as a step map to the product, on its members. -/
theorem continuous_pi {ι : Type*} [Finite ι] {Y : ι → Type v} :
    Continuous (pi : (∀ i, StepMap (Y i)) → _) := by
  have := Fintype.ofFinite ι
  refine continuous_iff_continuousAt.2 fun q => tendsto_iff_dist_tendsto_zero.2 ?_
  refine squeeze_zero (fun _ => dist_nonneg) (fun p => dist_pi_le p q) ?_
  have hc : Continuous fun p : ∀ i, StepMap (Y i) => ∑ i, dist (p i) (q i) := by
    fun_prop
  simpa using hc.tendsto q

/-! ### Operads -/

/-- The operad whose operations are the step maps to the operations of `C`, with the structure of
`C` at each point. The topologies of `C` play no part. -/
noncomputable def operad (C : Operad.{u}) : Operad.{u} where
  ops n := StepMap (C.ops n)
  uniqueZero := ⟨⟨const default⟩, fun _ => DFunLike.ext _ _ fun _ => Subsingleton.elim _ _⟩
  one := const C.one
  relabel e := map (C.relabel e)
  comp js c d := map₂ (C.comp js) c (pi d)
  continuous_relabel _ := continuous_map _
  continuous_comp js := (continuous_map₂ (C.comp js)).comp
    (continuous_fst.prodMk (continuous_pi.comp continuous_snd))
  relabel_refl _ := StepMap.ext (funext fun _ => C.relabel_refl _)
  relabel_trans e f _ := StepMap.ext (funext fun _ => C.relabel_trans e f _)
  one_comp _ := StepMap.ext (funext fun _ => C.one_comp _)
  comp_one _ := StepMap.ext (funext fun _ => C.comp_one _)
  comp_assoc js ls c d e := StepMap.ext (funext fun t =>
    C.comp_assoc js ls (c t) (fun i => d i t) fun m => e m t)
  comp_relabel_left e js c d := StepMap.ext (funext fun t =>
    C.comp_relabel_left e js (c t) fun i => d i t)
  comp_relabel_right js js' τ c d := StepMap.ext (funext fun t =>
    C.comp_relabel_right js js' τ (c t) fun i => d i t)

variable {C : Operad.{u}}

/-- The spaces of `operad C` are Hausdorff. -/
theorem t2Space_operad (C : Operad.{u}) (n : ℕ) : T2Space ((operad C).ops n) :=
  inferInstanceAs (T2Space (StepMap (C.ops n)))

/-- The symmetric groups act freely on `operad C` if they do on `C`. -/
theorem isSigmaFree_operad (h : C.IsSigmaFree) : (operad C).IsSigmaFree := fun n g _ hc =>
  h n g _ (congrFun (congrArg StepMap.toFun hc) ⟨0, le_rfl, one_pos⟩)

/-- The spaces of `operad C` are contractible if `C` has operations in every arity. -/
theorem isLocalEquiv_operad (h : ∀ n, Nonempty (C.ops n)) :
    (Operad.Data.toComm (operad C).toData).IsLocalEquiv := fun n => by
  have := h n
  obtain ⟨y, hy⟩ := id_nullhomotopic (StepMap (C.ops n))
  exact ⟨.const _ y, hy.symm, by exact .refl _⟩

/-- The symmetric groups act freely on the associative operad. -/
theorem isSigmaFree_associative : Operad.associative.IsSigmaFree := fun n g c h => by
  have hw : (List.ofFn c).map g = List.ofFn c := by
    conv_rhs => rw [← h]
    exact (Equiv.Perm.ofFn_ofWord _
      ((List.isWord_ofFn (show Equiv.Perm (Fin n) from c)).map g)).symm
  refine Equiv.ext fun i => ?_
  obtain ⟨j, rfl⟩ := (show Equiv.Perm (Fin n) from c).surjective i
  rw [List.map_ofFn] at hw
  exact congrFun (List.ofFn_injective hw) j

/-- If the symmetric groups act freely on `C` and `C` has operations in every arity, then
`operad C` is an `E∞` operad. -/
theorem isEInfinity_operad (h : C.IsSigmaFree) (h' : ∀ n, Nonempty (C.ops n)) :
    (operad C).IsEInfinity :=
  ⟨isSigmaFree_operad h, isLocalEquiv_operad h', t2Space_operad C⟩

/-- The step maps to the permutations form an `E∞` operad. -/
theorem isEInfinity_operad_associative : (operad Operad.associative).IsEInfinity :=
  isEInfinity_operad isSigmaFree_associative fun n => ⟨(1 : Equiv.Perm (Fin n))⟩

end StepMap

end ComplementaryLemmas
