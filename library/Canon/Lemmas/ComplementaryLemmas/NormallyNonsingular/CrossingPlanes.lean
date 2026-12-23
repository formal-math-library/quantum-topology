import Canon.Lemmas.ComplementaryLemmas.NormallyNonsingular.AxisStratification
import Mathlib.Data.Sign.Basic
import Mathlib.Topology.LocallyClosed

/-!
# Two planes that cross in a line

The union of two planes that cross in a line is stratified by the line and four open half planes.
The strata are smooth and satisfy Whitney's condition, and a plane across the line is transverse to
all of them. So its intersection with the union, a pair of crossing lines, is normally nonsingular
of codimension `1`, although neither space is a manifold.

## Main results

* `ComplementaryLemmas.NormallyNonsingular.crossingStratification`: the stratification.
* `ComplementaryLemmas.NormallyNonsingular.isSubmanifold_crossing`: its strata are smooth.
* `ComplementaryLemmas.NormallyNonsingular.whitneyCondition_crossing`: they satisfy Whitney's condition.
* `ComplementaryLemmas.NormallyNonsingular.isTransverseTo_crossing`: the slice is transverse.
-/

open Set Filter Topology
open scoped Manifold ContDiff

namespace ComplementaryLemmas.NormallyNonsingular

/-- The union of the planes `x = 0` and `y = 0` in `ℝ³`. -/
def crossing : Set (ℝ × ℝ × ℝ) := {p | p.1 * p.2.1 = 0}

/-- The signs of the first two coordinates of a point. -/
noncomputable def signs (p : ℝ × ℝ × ℝ) : SignType × SignType :=
  (SignType.sign p.1, SignType.sign p.2.1)

/-- The points with given signs of the first two coordinates. -/
def stratum (s : SignType × SignType) : Set (ℝ × ℝ × ℝ) := {p | signs p = s}

/-- The subspace spanned by the points with given signs of the first two coordinates. -/
def stratumSpan (s : SignType × SignType) : Submodule ℝ (ℝ × ℝ × ℝ) where
  carrier := {v | (s.1 = 0 → v.1 = 0) ∧ (s.2 = 0 → v.2.1 = 0)}
  add_mem' := by
    rintro v w ⟨h1, h2⟩ ⟨h3, h4⟩
    exact ⟨fun h => by simp [h1 h, h3 h], fun h => by simp [h2 h, h4 h]⟩
  zero_mem' := ⟨fun _ => rfl, fun _ => rfl⟩
  smul_mem' := by
    rintro c v ⟨h1, h2⟩
    exact ⟨fun h => by simp [h1 h], fun h => by simp [h2 h]⟩

/-- The reals with a given sign other than `0` form an open set. -/
theorem isOpen_sign {s : SignType} (hs : s ≠ 0) : IsOpen {x : ℝ | SignType.sign x = s} := by
  rcases s with _ | _ | _
  · exact absurd rfl hs
  · have h : {x : ℝ | SignType.sign x = SignType.neg} = Iio 0 := by
      ext x; exact sign_eq_neg_one_iff
    exact h ▸ isOpen_Iio
  · have h : {x : ℝ | SignType.sign x = SignType.pos} = Ioi 0 := by
      ext x; exact sign_eq_one_iff
    exact h ▸ isOpen_Ioi

/-- The reals with a given sign or sign `0` form a closed set. -/
theorem isClosed_sign (s : SignType) :
    IsClosed {x : ℝ | SignType.sign x = 0 ∨ SignType.sign x = s} := by
  rcases s with _ | _ | _
  · have h : {x : ℝ | SignType.sign x = 0 ∨ SignType.sign x = SignType.zero} = {0} := by
      ext x; exact (or_self_iff).trans sign_eq_zero_iff
    exact h ▸ isClosed_singleton
  · have h : {x : ℝ | SignType.sign x = 0 ∨ SignType.sign x = SignType.neg} = Iic 0 := by
      ext x
      exact (or_congr sign_eq_zero_iff sign_eq_neg_one_iff).trans
        (or_comm.trans le_iff_lt_or_eq.symm)
    exact h ▸ isClosed_Iic
  · have h : {x : ℝ | SignType.sign x = 0 ∨ SignType.sign x = SignType.pos} = Ici 0 := by
      ext x
      exact (or_congr (sign_eq_zero_iff.trans eq_comm) sign_eq_one_iff).trans
        (or_comm.trans le_iff_lt_or_eq.symm)
    exact h ▸ isClosed_Ici

/-- Moving a real of sign `s` or `0` in the direction `s` gives a real of sign `s`. -/
theorem sign_add_mul {s : SignType} {x : ℝ} (hx : SignType.sign x = 0 ∨ SignType.sign x = s)
    {ε : ℝ} (hε : 0 < ε) : SignType.sign (x + ε * (s : ℝ)) = s := by
  rcases s with _ | _ | _
  · have : x = 0 := sign_eq_zero_iff.1 ((or_self_iff).1 hx)
    show SignType.sign (x + ε * ((0 : SignType) : ℝ)) = 0
    simp [this]
  · have : x ≤ 0 := by
      rcases hx with h | h
      · exact (sign_eq_zero_iff.1 h).le
      · exact (sign_eq_neg_one_iff.1 h).le
    show SignType.sign (x + ε * ((-1 : SignType) : ℝ)) = -1
    exact sign_eq_neg_one_iff.2 (by simp; linarith)
  · have : 0 ≤ x := by
      rcases hx with h | h
      · exact (sign_eq_zero_iff.1 h).ge
      · exact (sign_eq_one_iff.1 h).le
    show SignType.sign (x + ε * ((1 : SignType) : ℝ)) = 1
    exact sign_eq_one_iff.2 (by simp; linarith)

/-- The set of the points with given signs is open in its span. -/
theorem exists_stratum_eq_inter (s : SignType × SignType) :
    ∃ U : Set (ℝ × ℝ × ℝ), IsOpen U ∧ stratum s = (stratumSpan s : Set (ℝ × ℝ × ℝ)) ∩ U := by
  refine ⟨{p | s.1 ≠ 0 → SignType.sign p.1 = s.1} ∩ {p | s.2 ≠ 0 → SignType.sign p.2.1 = s.2},
    IsOpen.inter ?_ ?_, ?_⟩
  · by_cases h : s.1 = 0
    · simp [h]
    · simpa [h] using (isOpen_sign h).preimage continuous_fst
  · by_cases h : s.2 = 0
    · simp [h]
    · simpa [h] using (isOpen_sign h).preimage (continuous_fst.comp continuous_snd)
  · ext p
    constructor
    · rintro rfl
      exact ⟨⟨fun h => sign_eq_zero_iff.1 h, fun h => sign_eq_zero_iff.1 h⟩, fun _ => rfl,
        fun _ => rfl⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      refine Prod.ext ?_ ?_
      · by_cases h : s.1 = 0
        · exact (sign_eq_zero_iff.2 (h1 h)).trans h.symm
        · exact h3 h
      · by_cases h : s.2 = 0
        · exact (sign_eq_zero_iff.2 (h2 h)).trans h.symm
        · exact h4 h

/-- The tangent plane of the set of the points with given signs is its span. -/
theorem tangentPlaneIn_stratum {s : SignType × SignType} (x : ℝ × ℝ × ℝ) {y : ℝ × ℝ × ℝ}
    (hy : y ∈ stratum s) :
    tangentPlaneIn ℝ (chartAt (ℝ × ℝ × ℝ) x) (stratum s) y = stratumSpan s := by
  obtain ⟨U, hU, hs⟩ := exists_stratum_eq_inter s
  rw [hs] at hy
  rw [tangentPlaneIn_eq_span, hs, tangentConeAt_inter_nhds (hU.mem_nhds hy.2),
    Subset.antisymm (tangentConeAt_submodule_subset
      (stratumSpan s).closed_of_finiteDimensional hy.1) (subset_tangentConeAt_submodule hy.1),
    Submodule.span_eq]

/-- A subspace of a finite-dimensional space is a submanifold. -/
theorem isSubmanifoldAt_submodule {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (F : Submodule ℝ E) (y : E) :
    IsSubmanifoldAt ℝ E ∞ (Module.finrank ℝ (E ⧸ F)) F y := by
  refine ⟨chartAt E y, IsManifold.chart_mem_maximalAtlas y, mem_chart_source E y, F,
    (Module.finrank_eq_rank ℝ _).symm, ?_⟩
  simp [chartAt_self_eq]

/-- The points with given signs form a smooth submanifold. -/
theorem isSubmanifold_stratum (s : SignType × SignType) :
    IsSubmanifold ℝ (ℝ × ℝ × ℝ) ∞ (stratum s) := by
  obtain ⟨U, hU, hs⟩ := exists_stratum_eq_inter s
  intro y hy
  rw [hs] at hy
  exact ⟨_, isSubmanifoldAt_congr (isSubmanifoldAt_submodule (stratumSpan s) y) hU hy.2
    (by rw [hs, inter_comm, ← inter_assoc, inter_comm U, inter_assoc, inter_self])⟩

/-- A point of a stratum near the closure of another stratum lies in the span of the latter. -/
theorem mem_stratumSpan_of_tendsto {s t : SignType × SignType} {x : ℝ × ℝ × ℝ} (hx : x ∈ stratum t)
    {b : ℕ → ℝ × ℝ × ℝ} (hb : ∀ i, b i ∈ stratum s) (hbx : Tendsto b atTop (𝓝 x))
    {a : ℝ × ℝ × ℝ} (ha : a ∈ stratum t) : a ∈ stratumSpan s := by
  have hx' : signs a = signs x := ha.trans hx.symm
  constructor
  · intro h
    have h1 : ∀ i, (b i).1 = 0 := fun i =>
      sign_eq_zero_iff.1 ((congrArg Prod.fst (hb i)).trans h)
    have h2 : x.1 = 0 := tendsto_nhds_unique ((continuous_fst.tendsto x).comp hbx)
      (tendsto_const_nhds.congr fun i => (h1 i).symm)
    exact sign_eq_zero_iff.1 ((congrArg Prod.fst hx').trans (sign_eq_zero_iff.2 h2))
  · intro h
    have h1 : ∀ i, (b i).2.1 = 0 := fun i =>
      sign_eq_zero_iff.1 ((congrArg Prod.snd (hb i)).trans h)
    have h2 : x.2.1 = 0 :=
      tendsto_nhds_unique (((continuous_fst.comp continuous_snd).tendsto x).comp hbx)
        (tendsto_const_nhds.congr fun i => (h1 i).symm)
    exact sign_eq_zero_iff.1 ((congrArg Prod.snd hx').trans (sign_eq_zero_iff.2 h2))

/-- A point of a stratum lies in the span of the stratum. -/
theorem stratum_subset_span (s : SignType × SignType) :
    stratum s ⊆ (stratumSpan s : Set (ℝ × ℝ × ℝ)) := by
  obtain ⟨U, -, hs⟩ := exists_stratum_eq_inter s
  exact hs ▸ inter_subset_left

/-- The sets of the points with given signs satisfy Whitney's condition. -/
theorem whitneyCondition_stratum (s t : SignType × SignType) :
    WhitneyCondition ℝ (ℝ × ℝ × ℝ) (stratum s) (stratum t) := by
  intro x hx a b ℓ τ hτ ha hb hax hbx hℓ hT v hv
  simp only [fun i => tangentPlaneIn_stratum x (hb i).1] at hT
  obtain ⟨w, hw, hwv⟩ := exists_tendsto_of_tendsto_gap hℓ hv
  have hws : ∀ n, w n ∈ stratumSpan s := fun n => by
    refine (Submodule.span_singleton_le_iff_mem _ _).2 ?_ (hw n)
    simp only [chartAt_self_eq, OpenPartialHomeomorph.refl_apply]
    exact (stratumSpan s).sub_mem (stratum_subset_span s (hb n).1)
      (mem_stratumSpan_of_tendsto hx (fun i => (hb i).1) hbx (ha n).1)
  have hvs : v ∈ stratumSpan s :=
    (stratumSpan s).closed_of_finiteDimensional.mem_of_tendsto hwv (Eventually.of_forall hws)
  exact mem_of_tendsto_gap hτ hT (fun _ => hvs) tendsto_const_nhds

/-- The plane of height `0` is transverse to the sets of the points with given signs. -/
theorem isTransverseTo_stratum (s : SignType × SignType) :
    IsTransverseTo ℝ (ℝ × ℝ × ℝ) {p | p.2.2 = 0} (stratum s) := by
  rintro y ⟨hy, hys⟩
  rw [tangentPlaneIn_stratum y hys, tangentPlaneIn_eq_span, eq_top_iff]
  intro v _
  have h1 : (v.1, v.2.1, (0 : ℝ)) ∈ tangentConeAt ℝ {p : ℝ × ℝ × ℝ | p.2.2 = 0} y :=
    subset_tangentConeAt_submodule (F := LinearMap.ker height) hy rfl
  have h2 : ((0 : ℝ), (0 : ℝ), v.2.2) ∈ stratumSpan s := ⟨fun _ => rfl, fun _ => rfl⟩
  have h4 : v = (v.1, v.2.1, (0 : ℝ)) + ((0 : ℝ), (0 : ℝ), v.2.2) := by simp
  rw [h4]
  exact Submodule.add_mem_sup (Submodule.subset_span h1) h2

/-- The union of two crossing planes with the line and the four open half planes as strata. -/
noncomputable def crossingStratification :
    Stratification crossing (range fun p : crossing => signs p.1) where
  strat := rangeFactorization fun p : crossing => signs p.1
  surjective_strat := rangeFactorization_surjective
  locallyFinite := locallyFinite_of_finite _
  isLocallyClosed α := by
    obtain ⟨U, hU, hs⟩ := exists_stratum_eq_inter α.1
    have h : (rangeFactorization fun p : crossing => signs p.1) ⁻¹' {α} =
        Subtype.val ⁻¹' stratum α.1 := by
      ext p
      exact Subtype.ext_iff
    rw [h, hs, preimage_inter]
    exact IsLocallyClosed.inter ((stratumSpan α.1).closed_of_finiteDimensional.preimage
      continuous_subtype_val).isLocallyClosed (hU.preimage continuous_subtype_val).isLocallyClosed
  frontier_axiom α := by
    refine ⟨{β | (β.1.1 = 0 ∨ β.1.1 = α.1.1) ∧ (β.1.2 = 0 ∨ β.1.2 = α.1.2)}, ?_⟩
    apply Subset.antisymm
    · refine closure_minimal ?_ ?_
      · rintro p hp
        have h : signs p.1 = α.1 := Subtype.ext_iff.1 hp
        exact ⟨Or.inr (congrArg Prod.fst h), Or.inr (congrArg Prod.snd h)⟩
      · exact ((isClosed_sign α.1.1).preimage (continuous_fst.comp continuous_subtype_val)).inter
          ((isClosed_sign α.1.2).preimage
            ((continuous_fst.comp continuous_snd).comp continuous_subtype_val))
    · rintro p ⟨h1, h2⟩
      have hmem (ε : ℝ) : (p.1.1 + ε * (α.1.1 : ℝ)) * (p.1.2.1 + ε * (α.1.2 : ℝ)) = 0 := by
        obtain ⟨q, hq⟩ := α.2
        rcases mul_eq_zero.1 q.2 with h | h
        · have h3 : α.1.1 = 0 := (congrArg Prod.fst hq).symm.trans (sign_eq_zero_iff.2 h)
          have h4 : p.1.1 = 0 := sign_eq_zero_iff.1 (h1.elim id fun h' => h'.trans h3)
          simp [h3, h4]
        · have h3 : α.1.2 = 0 := (congrArg Prod.snd hq).symm.trans (sign_eq_zero_iff.2 h)
          have h4 : p.1.2.1 = 0 := sign_eq_zero_iff.1 (h2.elim id fun h' => h'.trans h3)
          simp [h3, h4]
      let f (ε : ℝ) : crossing :=
        ⟨(p.1.1 + ε * (α.1.1 : ℝ), p.1.2.1 + ε * (α.1.2 : ℝ), p.1.2.2), hmem ε⟩
      have hf : Continuous f := Continuous.subtype_mk (by fun_prop) _
      have h0 : f 0 = p := Subtype.ext (by simp [f])
      refine mem_closure_of_tendsto (b := 𝓝[>] (0 : ℝ))
        (h0 ▸ (hf.tendsto 0).mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact Subtype.ext (Prod.ext (sign_add_mul h1 hε) (sign_add_mul h2 hε))

/-- The strata of the union of two crossing planes are the sets of points with given signs. -/
theorem image_crossingStratification (α : range fun p : crossing => signs p.1) :
    (Subtype.val '' (crossingStratification.strat ⁻¹' {α}) : Set (ℝ × ℝ × ℝ)) = stratum α.1 := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact Subtype.ext_iff.1 hq
  · intro hp
    have hpc : p ∈ crossing := by
      obtain ⟨q, hq⟩ := α.2
      have h : signs p = signs q.1 := hp.trans hq.symm
      rcases mul_eq_zero.1 q.2 with h1 | h1
      · exact mul_eq_zero_of_left (sign_eq_zero_iff.1
          ((congrArg Prod.fst h).trans (sign_eq_zero_iff.2 h1))) _
      · exact mul_eq_zero_of_right _ (sign_eq_zero_iff.1
          ((congrArg Prod.snd h).trans (sign_eq_zero_iff.2 h1)))
    exact ⟨⟨p, hpc⟩, Subtype.ext hp, rfl⟩

/-- The strata of the union of two crossing planes are smooth submanifolds. -/
theorem isSubmanifold_crossing (α : range fun p : crossing => signs p.1) :
    IsSubmanifold ℝ (ℝ × ℝ × ℝ) ∞
      (Subtype.val '' (crossingStratification.strat ⁻¹' {α}) : Set (ℝ × ℝ × ℝ)) :=
  image_crossingStratification α ▸ isSubmanifold_stratum α.1

/-- The strata of the union of two crossing planes satisfy Whitney's condition. -/
theorem whitneyCondition_crossing (α β : range fun p : crossing => signs p.1) :
    WhitneyCondition ℝ (ℝ × ℝ × ℝ)
      (Subtype.val '' (crossingStratification.strat ⁻¹' {α}) : Set (ℝ × ℝ × ℝ))
      (Subtype.val '' (crossingStratification.strat ⁻¹' {β}) : Set (ℝ × ℝ × ℝ)) := by
  rw [image_crossingStratification, image_crossingStratification]
  exact whitneyCondition_stratum α.1 β.1

/-- The plane of height `0`, a submanifold of codimension `1` by `isSubmanifoldAt_plane`, is
transverse to the strata of the union of two crossing planes. -/
theorem isTransverseTo_crossing (α : range fun p : crossing => signs p.1) :
    IsTransverseTo ℝ (ℝ × ℝ × ℝ) {p | p.2.2 = 0}
      (Subtype.val '' (crossingStratification.strat ⁻¹' {α}) : Set (ℝ × ℝ × ℝ)) :=
  image_crossingStratification α ▸ isTransverseTo_stratum α.1

end ComplementaryLemmas.NormallyNonsingular
