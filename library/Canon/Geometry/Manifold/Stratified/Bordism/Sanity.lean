import Canon.Geometry.Manifold.Stratified.Bordism
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Models.FurtherNotions.OrientationSheaf
import Canon.QT.Witnesses.Topology.ThreeManifold.NonSemisimple.DecoratedSurface
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

/-!
# Tests for the four intervals of the standard neighbourhoods of a `1`-stratum

The standard neighbourhood of a `1`-stratum is a cylinder over a star-like disc whose interval
is one of `[0, 1]`, `[0, 1)`, `(0, 1]`, `(0, 1)`; `unitIntervals` is the set of these four. The
tests prove that each of the four is a member, that the closed interval `[0, 2]`, the line, the
empty set and the two end points alone are not, that the members are exactly the sets between
`(0, 1)` and `[0, 1]`, that there are four of them, told apart by which end points they contain,
and that `(0, 1)`, the interval for a `1`-stratum without end points, is the only open member
and `[0, 1]` the only closed one.
-/

namespace UnitIntervalsSanity

open Set

/-- Example. Each of the four intervals `[0, 1]`, `[0, 1)`, `(0, 1]`, `(0, 1)` is a member. -/
theorem mem_unitIntervals :
    Icc (0 : ℝ) 1 ∈ unitIntervals ∧ Ico (0 : ℝ) 1 ∈ unitIntervals ∧
      Ioc (0 : ℝ) 1 ∈ unitIntervals ∧ Ioo (0 : ℝ) 1 ∈ unitIntervals := by
  simp [unitIntervals]

/-- Property. The members are exactly the sets between the open and the closed unit interval:
the four intervals differ only in the end points that they contain. -/
theorem mem_unitIntervals_iff (I : Set ℝ) :
    I ∈ unitIntervals ↔ Ioo 0 1 ⊆ I ∧ I ⊆ Icc 0 1 := by
  constructor
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨Ioo_subset_Icc_self, subset_rfl⟩
    · exact ⟨Ioo_subset_Ico_self, Ico_subset_Icc_self⟩
    · exact ⟨Ioo_subset_Ioc_self, Ioc_subset_Icc_self⟩
    · exact ⟨subset_rfl, Ioo_subset_Icc_self⟩
  · rintro ⟨h, h'⟩
    have key : ∀ x, x ∈ I ↔ x ∈ Icc (0 : ℝ) 1 ∧ (x = 0 → (0 : ℝ) ∈ I) ∧ (x = 1 → (1 : ℝ) ∈ I) := by
      intro x
      constructor
      · exact fun hx => ⟨h' hx, fun h0 => h0 ▸ hx, fun h1 => h1 ▸ hx⟩
      · rintro ⟨⟨hx0, hx1⟩, h0, h1⟩
        rcases hx0.eq_or_lt with h0' | h0'
        · exact h0'.symm ▸ h0 h0'.symm
        rcases hx1.eq_or_lt with h1' | h1'
        · exact h1' ▸ h1 h1'
        · exact h ⟨h0', h1'⟩
    by_cases h0 : (0 : ℝ) ∈ I <;> by_cases h1 : (1 : ℝ) ∈ I
    · left
      ext x
      rw [key]
      exact ⟨fun hx => hx.1, fun hx => ⟨hx, fun _ => h0, fun _ => h1⟩⟩
    · right; left
      ext x
      rw [key]
      constructor
      · rintro ⟨⟨hx0, hx1⟩, -, hx⟩
        exact ⟨hx0, lt_of_le_of_ne hx1 fun e => h1 (hx e)⟩
      · rintro ⟨hx0, hx1⟩
        exact ⟨⟨hx0, hx1.le⟩, fun _ => h0, fun e => absurd e hx1.ne⟩
    · right; right; left
      ext x
      rw [key]
      constructor
      · rintro ⟨⟨hx0, hx1⟩, hx, -⟩
        exact ⟨lt_of_le_of_ne hx0 fun e => h0 (hx e.symm), hx1⟩
      · rintro ⟨hx0, hx1⟩
        exact ⟨⟨hx0.le, hx1⟩, fun e => absurd e hx0.ne', fun _ => h1⟩
    · right; right; right
      rw [mem_singleton_iff]
      ext x
      rw [key]
      constructor
      · rintro ⟨⟨hx0, hx1⟩, hx, hx'⟩
        exact ⟨lt_of_le_of_ne hx0 fun e => h0 (hx e.symm), lt_of_le_of_ne hx1 fun e => h1 (hx' e)⟩
      · rintro ⟨hx0, hx1⟩
        exact ⟨⟨hx0.le, hx1.le⟩, fun e => absurd e hx0.ne', fun e => absurd e hx1.ne⟩

/-- Non-example. The interval `[0, 2]`, the whole line, the empty set and the set of the two end
points are not members. -/
theorem notMem_unitIntervals :
    Icc (0 : ℝ) 2 ∉ unitIntervals ∧ (univ : Set ℝ) ∉ unitIntervals ∧
      (∅ : Set ℝ) ∉ unitIntervals ∧ ({0, 1} : Set ℝ) ∉ unitIntervals := by
  simp only [mem_unitIntervals_iff, not_and]
  refine ⟨fun _ h => ?_, fun _ h => ?_, fun h _ => ?_, fun h _ => ?_⟩
  · have := (h (show (2 : ℝ) ∈ Icc (0 : ℝ) 2 from ⟨by norm_num, le_rfl⟩)).2
    norm_num at this
  · have := (h (mem_univ (2 : ℝ))).2
    norm_num at this
  · exact h (show (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 from ⟨by norm_num, by norm_num⟩)
  · have := h (show (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 from ⟨by norm_num, by norm_num⟩)
    norm_num at this

/-- Property. A member is determined by the end points that it contains. -/
theorem eq_of_mem_unitIntervals {I J : Set ℝ} (hI : I ∈ unitIntervals) (hJ : J ∈ unitIntervals)
    (h0 : (0 : ℝ) ∈ I ↔ (0 : ℝ) ∈ J) (h1 : (1 : ℝ) ∈ I ↔ (1 : ℝ) ∈ J) : I = J := by
  rw [mem_unitIntervals_iff] at hI hJ
  have key : ∀ {A B : Set ℝ}, Ioo 0 1 ⊆ B → A ⊆ Icc 0 1 → ((0 : ℝ) ∈ A → (0 : ℝ) ∈ B) →
      ((1 : ℝ) ∈ A → (1 : ℝ) ∈ B) → A ⊆ B := by
    intro A B hB hA h0 h1 x hx
    obtain ⟨hx0, hx1⟩ := hA hx
    rcases hx0.eq_or_lt with e | hx0
    · subst e; exact h0 hx
    rcases hx1.eq_or_lt with e | hx1
    · subst e; exact h1 hx
    · exact hB ⟨hx0, hx1⟩
  exact (key hJ.1 hI.2 h0.1 h1.1).antisymm (key hI.1 hJ.2 h0.2 h1.2)

/-- Value. There are exactly four such intervals: the four are different sets. -/
theorem ncard_unitIntervals : unitIntervals.ncard = 4 := by
  have e0 : ∀ I : Set ℝ, I = Icc 0 1 ∨ I = Ico 0 1 → (0 : ℝ) ∈ I := by
    rintro I (rfl | rfl) <;> simp
  have n0 : ∀ I : Set ℝ, I = Ioc 0 1 ∨ I = Ioo 0 1 → (0 : ℝ) ∉ I := by
    rintro I (rfl | rfl) <;> simp
  have e1 : ∀ I : Set ℝ, I = Icc 0 1 ∨ I = Ioc 0 1 → (1 : ℝ) ∈ I := by
    rintro I (rfl | rfl) <;> simp
  have n1 : ∀ I : Set ℝ, I = Ico 0 1 ∨ I = Ioo 0 1 → (1 : ℝ) ∉ I := by
    rintro I (rfl | rfl) <;> simp
  have h1 : Icc (0 : ℝ) 1 ∉ ({Ico 0 1, Ioc 0 1, Ioo 0 1} : Set (Set ℝ)) := by
    rintro (h | h | h)
    · exact n1 _ (.inl h) (e1 _ (.inl rfl))
    · exact n0 _ (.inl h) (e0 _ (.inl rfl))
    · exact n0 _ (.inr h) (e0 _ (.inl rfl))
  have h2 : Ico (0 : ℝ) 1 ∉ ({Ioc 0 1, Ioo 0 1} : Set (Set ℝ)) := by
    rintro (h | h)
    · exact n0 _ (.inl h) (e0 _ (.inr rfl))
    · exact n0 _ (.inr h) (e0 _ (.inr rfl))
  have h3 : Ioc (0 : ℝ) 1 ≠ Ioo 0 1 := fun h => n1 _ (.inr h) (e1 _ (.inr rfl))
  rw [unitIntervals, ncard_insert_of_notMem h1, ncard_insert_of_notMem h2, ncard_pair h3]

/-- Property. The open interval `(0, 1)`, the one for a `1`-stratum without end points, is the
only open member, and `[0, 1]` is the only closed member. -/
theorem isOpen_iff_and_isClosed_iff {I : Set ℝ} (hI : I ∈ unitIntervals) :
    (IsOpen I ↔ I = Ioo 0 1) ∧ (IsClosed I ↔ I = Icc 0 1) := by
  have hI' := (mem_unitIntervals_iff I).1 hI
  have hcl : closure I = Icc 0 1 :=
    (closure_minimal hI'.2 isClosed_Icc).antisymm
      (by simpa [closure_Ioo (zero_ne_one' ℝ)] using closure_mono hI'.1)
  have hint : interior I = Ioo 0 1 :=
    (by simpa [interior_Icc] using interior_mono hI'.2 : interior I ⊆ Ioo 0 1).antisymm
      (interior_maximal hI'.1 isOpen_Ioo)
  exact ⟨⟨fun h => by rw [← h.interior_eq, hint], fun h => h ▸ isOpen_Ioo⟩,
    ⟨fun h => by rw [← h.closure_eq, hcl], fun h => h ▸ isClosed_Icc⟩⟩

end UnitIntervalsSanity

/-!
# Tests for stratumwise charts

`OrientedStratification.IsStratumwiseModelledAt N I s S x` says that the point `x` has a chart
from one of the models in `N`: an embedding of the model onto a neighbourhood of `x` in `S` that
carries labels to labels and is, stratum by stratum, a smooth immersion carrying orientations to
positive multiples. The tests prove that every point of a star-like disc, and every point of a
cylinder over one, also on its closed ends, has such a chart; that a chart that is smooth on the
whole of an open model is one; that a chart at a point of `S` covers the point; that there is no
chart from an empty set of models, none from a star-like disc where `S` has no stratum of
dimension `0`, none at the centre of a star-like disc from the disc whose centre carries the
other sign, none at the centre of the disc with one ray from the disc whose ray carries the
other sign, and none at the centre of the disc with one ray from a disc with two rays: a chart
is injective, so the number of rays that end at a point is the same in a chart. A chart need not
be smooth across strata: the star-like disc with two rays, folded along the line of its rays,
has the fold as a stratumwise chart, and no chart at its centre that is smooth on the whole of a
star-like disc.
-/

namespace StratumwiseChartSanity

open Set Topology Manifold OrientedStratification
open scoped Manifold ContDiff

variable {L : ℕ → Type*} {n : ℕ} {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]

/-- Example. A model whose carrier has unique derivatives, such as an open set or a convex set
with non-empty interior, is its own chart at each of its points: the identity is one. -/
theorem isStratumwiseModelledAt_self {N : Set (StratifiedModel L n)} {X : StratifiedModel L n}
    (hX : X ∈ N) (hu : UniqueDiffOn ℝ X.carrier) :
    ∀ x ∈ X.carrier, X.strat.IsStratumwiseModelledAt N 𝓘(ℝ, Fin n → ℝ) X.carrier x := by
  have hid : ∀ y ∈ X.carrier, mfderivWithin 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) id X.carrier y =
      ContinuousLinearMap.id ℝ _ := fun y hy => mfderivWithin_id (hu.uniqueMDiffOn y hy)
  refine fun x _ => ⟨X, hX, id, mapsTo_id _, injOn_id _, IsEmbedding.subtypeVal, ?_,
    fun y hy => ⟨rfl, id, Filter.EventuallyEq.rfl, contMDiffWithinAt_id, ?_, 1, one_pos, ?_⟩⟩
  · rw [image_id]
    exact self_mem_nhdsWithin
  · rw [hid y hy]
    exact Function.injective_id
  · rw [one_smul, hid y hy]
    exact (congrArg (fun f : ExteriorAlgebra ℝ (Fin n → ℝ) →ₐ[ℝ] ExteriorAlgebra ℝ (Fin n → ℝ) =>
      f (X.strat.orient y)) ExteriorAlgebra.map_id).symm

/-- Property. A chart from one of fewer models is a chart from one of more models. -/
theorem isStratumwiseModelledAt_mono {N N' : Set (StratifiedModel L n)} (hN : N ⊆ N')
    {I : ModelWithCorners ℝ E H} {s : OrientedStratification L E M} {S : Set M} {x : M}
    (h : s.IsStratumwiseModelledAt N I S x) : s.IsStratumwiseModelledAt N' I S x := by
  obtain ⟨X, hX, h⟩ := h
  exact ⟨X, hN hX, h⟩

/-- Non-example. There is no chart from an empty set of models. -/
theorem not_isStratumwiseModelledAt_empty (I : ModelWithCorners ℝ E H)
    (s : OrientedStratification L E M) (S : Set M) (x : M) :
    ¬ s.IsStratumwiseModelledAt (∅ : Set (StratifiedModel L n)) I S x := by
  rintro ⟨X, hX, -⟩
  exact hX

/-- Property. A chart at a point `x` of `S` covers `x`: some point of one of the models is sent
to `x`, so the label of `x` is a label of that model. -/
theorem exists_label_eq_of_isStratumwiseModelledAt {N : Set (StratifiedModel L n)}
    {I : ModelWithCorners ℝ E H} {s : OrientedStratification L E M} {S : Set M} {x : M}
    (h : s.IsStratumwiseModelledAt N I S x) (hx : x ∈ S) :
    ∃ X ∈ N, ∃ y ∈ X.carrier, X.strat.label y = s.label x := by
  obtain ⟨X, hX, φ, -, -, -, hn, h⟩ := h
  obtain ⟨y, hy, rfl⟩ := mem_of_mem_nhdsWithin hx hn
  exact ⟨X, hX, y, hy, (h y hy).1.symm⟩

/-- Property (the smooth charts of `OrientedStratification.IsModelledAt`). A chart that is smooth
on the whole of an open model, with injective differential, and carries labels and orientations
is a stratumwise chart. -/
theorem isStratumwiseModelledAt_of_isModelledAt {N : Set (StratifiedModel L n)}
    (hN : ∀ X ∈ N, IsOpen X.carrier) {I : ModelWithCorners ℝ E H}
    {s : OrientedStratification L E M} {S : Set M} {x : M} (h : s.IsModelledAt N I S x) :
    s.IsStratumwiseModelledAt N I S x := by
  obtain ⟨X, hX, φ, hm, hi, he, hn, hs, hd, hp⟩ := h
  refine ⟨X, hX, φ, hm, hi, he, hn, fun y hy => ?_⟩
  have hw : mfderivWithin 𝓘(ℝ, Fin n → ℝ) I φ X.carrier y = mfderiv 𝓘(ℝ, Fin n → ℝ) I φ y :=
    mfderivWithin_of_isOpen (hN X hX) hy
  obtain ⟨hl, c, hc, ho⟩ := hp y hy
  refine ⟨hl, φ, Filter.EventuallyEq.rfl, hs y hy, ?_, c, hc, ?_⟩
  · rw [hw]
    exact hd y hy
  · rw [hw]
    exact ho

/-- The star-like disc is open. -/
theorem isOpen_starDisc_carrier (p : ℕ) (ε : Fin (p + 2) → ℤˣ) : IsOpen (starDisc p ε).carrier :=
  isOpen_lt (by fun_prop) continuous_const

/-- The centre lies in the star-like disc. -/
theorem zero_mem_starDisc_carrier (p : ℕ) (ε : Fin (p + 2) → ℤˣ) :
    (0 : Fin 2 → ℝ) ∈ (starDisc p ε).carrier := by
  simp [starDisc]

/-- Value. The centre is the only point of the star-like disc on a stratum of dimension `0`. -/
theorem starDisc_label_fst_eq_zero_iff (p : ℕ) (ε : Fin (p + 2) → ℤˣ) (y : Fin 2 → ℝ) :
    ((starDisc p ε).strat.label y).1 = 0 ↔ y = 0 := by
  simp only [starDisc]
  split_ifs <;> simp_all

/-- Value. The centre of the star-like disc carries the sign `ε_{p+1}`. -/
theorem starDisc_orient_zero (p : ℕ) (ε : Fin (p + 2) → ℤˣ) :
    (starDisc p ε).strat.orient 0 =
      algebraMap ℝ (ExteriorAlgebra ℝ (Fin 2 → ℝ)) ((ε ⟨p, by omega⟩ : ℤ) : ℝ) := by
  simp [starDisc]

/-- Example. Every point of a star-like disc, in particular its centre, has a stratumwise chart
from a star-like disc. -/
theorem starDisc_isStratumwiseModelledAt (p : ℕ) (ε : Fin (p + 2) → ℤˣ) :
    ∀ x ∈ (starDisc p ε).carrier, (starDisc p ε).strat.IsStratumwiseModelledAt
      {X | ∃ p ε, X = starDisc p ε} 𝓘(ℝ, Fin 2 → ℝ) (starDisc p ε).carrier x :=
  isStratumwiseModelledAt_self ⟨p, ε, rfl⟩ (isOpen_starDisc_carrier p ε).uniqueDiffOn

/-- The cylinder over a star-like disc on a set between `(0, 1)` and `[0, 1]` is convex. -/
theorem convex_starCylinder_carrier (p : ℕ) (ε : Fin (p + 2) → ℤˣ) {I : Set ℝ}
    (h : Ioo 0 1 ⊆ I) (h' : I ⊆ Icc 0 1) : Convex ℝ (starCylinder p ε I).carrier := by
  have hI : Convex ℝ I := by
    refine Set.OrdConnected.convex ⟨fun a ha b hb z hz => ?_⟩
    rcases hz.1.eq_or_lt with rfl | h1
    · exact ha
    rcases hz.2.eq_or_lt with rfl | h2
    · exact hb
    · exact h ⟨(h' ha).1.trans_lt h1, h2.trans_le (h' hb).2⟩
  intro a ha b hb u v hu hv huv
  refine ⟨?_, hI ha.2 hb.2 hu hv huv⟩
  have h1 : a 0 ^ 2 + a 1 ^ 2 < 1 := ha.1
  have h2 : b 0 ^ 2 + b 1 ^ 2 < 1 := hb.1
  show (u * a 0 + v * b 0) ^ 2 + (u * a 1 + v * b 1) ^ 2 < 1
  have hv' : v = 1 - u := by linarith
  subst hv'
  have e : ∀ s t : ℝ, (u * s + (1 - u) * t) ^ 2 =
      u * s ^ 2 + (1 - u) * t ^ 2 - u * (1 - u) * (s - t) ^ 2 := fun s t => by ring
  rw [e, e]
  have h3 := mul_nonneg (mul_nonneg hu hv) (sq_nonneg (a 0 - b 0))
  have h4 := mul_nonneg (mul_nonneg hu hv) (sq_nonneg (a 1 - b 1))
  rcases hu.eq_or_lt with rfl | hu'
  · linarith
  · have h5 := mul_pos hu' (sub_pos.2 h1)
    have h6 := mul_nonneg hv (sub_pos.2 h2).le
    linarith

/-- The cylinder over a star-like disc on a set between `(0, 1)` and `[0, 1]` has unique
derivatives. -/
theorem uniqueDiffOn_starCylinder_carrier (p : ℕ) (ε : Fin (p + 2) → ℤˣ) {I : Set ℝ}
    (h : Ioo 0 1 ⊆ I) (h' : I ⊆ Icc 0 1) : UniqueDiffOn ℝ (starCylinder p ε I).carrier := by
  refine uniqueDiffOn_convex (convex_starCylinder_carrier p ε h h') ?_
  have ho : IsOpen {y : Fin 3 → ℝ | y 0 ^ 2 + y 1 ^ 2 < 1 ∧ y 2 ∈ Ioo (0 : ℝ) 1} :=
    (isOpen_lt (f := fun y : Fin 3 → ℝ => y 0 ^ 2 + y 1 ^ 2) (by fun_prop) continuous_const).inter
      (isOpen_Ioo.preimage (continuous_apply (2 : Fin 3)))
  have hs : {y : Fin 3 → ℝ | y 0 ^ 2 + y 1 ^ 2 < 1 ∧ y 2 ∈ Ioo (0 : ℝ) 1} ⊆
      (starCylinder p ε I).carrier := fun y hy => ⟨hy.1, h hy.2⟩
  exact ⟨![0, 0, 1 / 2], interior_maximal hs ho ⟨by simp, by simp; norm_num⟩⟩

/-- Example. Every point of a cylinder over a star-like disc, on each of the intervals `[0, 1]`,
`[0, 1)`, `(0, 1]`, `(0, 1)` (the sets between `(0, 1)` and `[0, 1]`), has a stratumwise chart
from that cylinder; this includes the points on the closed ends. -/
theorem starCylinder_isStratumwiseModelledAt (p : ℕ) (ε : Fin (p + 2) → ℤˣ) {I : Set ℝ}
    (h : Ioo 0 1 ⊆ I) (h' : I ⊆ Icc 0 1) :
    ∀ x ∈ (starCylinder p ε I).carrier, (starCylinder p ε I).strat.IsStratumwiseModelledAt
      {starCylinder p ε I} 𝓘(ℝ, Fin 3 → ℝ) (starCylinder p ε I).carrier x :=
  isStratumwiseModelledAt_self rfl (uniqueDiffOn_starCylinder_carrier p ε h h')

/-- Non-example. Where `S` has no stratum of dimension `0` there is no chart from a star-like
disc: such a chart sends the centre of the disc to a point of a `0`-stratum. -/
theorem not_isStratumwiseModelledAt_starDisc_of_forall_label_ne {I : ModelWithCorners ℝ E H}
    {s : OrientedStratification (fun _ => PUnit.{1}) E M} {S : Set M}
    (hS : ∀ z ∈ S, (s.label z).1 ≠ 0) (x : M) :
    ¬ s.IsStratumwiseModelledAt {X | ∃ p ε, X = starDisc p ε} I S x := by
  rintro ⟨X, ⟨p, ε, rfl⟩, φ, hφ, -, -, -, h⟩
  refine hS _ (hφ (zero_mem_starDisc_carrier p ε)) ?_
  rw [(h 0 (zero_mem_starDisc_carrier p ε)).1]
  exact (starDisc_label_fst_eq_zero_iff p ε 0).2 rfl

/-- Non-example. A star-like disc has no chart at its centre from the star-like disc whose centre
carries the other sign: a chart carries the sign of a `0`-stratum to itself. -/
theorem not_isStratumwiseModelledAt_starDisc_of_sign_ne {p : ℕ} {ε ε' : Fin (p + 2) → ℤˣ}
    (h : ε ⟨p, by omega⟩ ≠ ε' ⟨p, by omega⟩) :
    ¬ (starDisc p ε).strat.IsStratumwiseModelledAt {starDisc p ε'} 𝓘(ℝ, Fin 2 → ℝ) univ 0 := by
  rintro ⟨X, rfl, φ, -, -, -, hn, hφ⟩
  obtain ⟨y, hy, hy0⟩ := mem_of_mem_nhdsWithin (mem_univ _) hn
  obtain ⟨hl, ψ, -, -, -, c, hc, ho⟩ := hφ y hy
  have hy' : y = 0 := (starDisc_label_fst_eq_zero_iff p ε' y).1 (by
    rw [← hl, hy0]
    exact (starDisc_label_fst_eq_zero_iff p ε 0).2 rfl)
  subst hy'
  rw [hy0, starDisc_orient_zero, starDisc_orient_zero, AlgHom.commutes, ← Algebra.linearMap_apply,
    ← Algebra.linearMap_apply, ← map_smul, Algebra.linearMap_apply, Algebra.linearMap_apply,
    ExteriorAlgebra.algebraMap_inj, smul_eq_mul] at ho
  rcases Int.units_eq_one_or (ε ⟨p, by omega⟩) with h1 | h1 <;>
    rcases Int.units_eq_one_or (ε' ⟨p, by omega⟩) with h2 | h2
  · exact h (h1.trans h2.symm)
  · rw [h1, h2] at ho
    norm_num at ho
    linarith
  · rw [h1, h2] at ho
    norm_num at ho
    linarith
  · exact h (h1.trans h2.symm)

/-- The fold of the plane along its first axis into space: the half plane `y₁ ≥ 0` goes to the
half plane `z₂ = 0`, `z₁ ≥ 0`, and the half plane `y₁ ≤ 0` to the half plane `z₁ = 0`,
`z₂ ≥ 0`. -/
def fold (y : Fin 2 → ℝ) : Fin 3 → ℝ := ![y 0, max (y 1) 0, max (-y 1) 0]

/-- The unfolding `(z₀, z₁, z₂) ↦ (z₀, z₁ - z₂)`, a left inverse of the fold. -/
def unfold (z : Fin 3 → ℝ) : Fin 2 → ℝ := ![z 0, z 1 - z 2]

/-- The linear map `(a, b) ↦ (a, c b, d b)`: the fold is `page 1 0` on the half plane `y₁ ≥ 0`
and `page 0 (-1)` on the half plane `y₁ ≤ 0`. -/
def page (c d : ℝ) : (Fin 2 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearMap.pi ![ContinuousLinearMap.proj 0, c • ContinuousLinearMap.proj 1,
    d • ContinuousLinearMap.proj 1]

/-- A model of dimension `2` folded along its first axis: the stratification of space whose
labels and orientations at a point of the folded plane are those of the model at the unfolded
point, carried by the linear map of the page. -/
noncomputable def folded (X : StratifiedModel L 2) :
    OrientedStratification L (Fin 3 → ℝ) (Fin 3 → ℝ) :=
  ⟨fun z => X.strat.label (unfold z), fun z => ExteriorAlgebra.map
    (if z 2 = 0 then page 1 0 else page 0 (-1)).toLinearMap (X.strat.orient (unfold z))⟩

theorem unfold_fold (y : Fin 2 → ℝ) : unfold (fold y) = y := by
  ext i
  fin_cases i
  · simp [unfold, fold]
  · simp only [unfold, fold]
    rcases le_total (y 1) 0 with h | h
    · simp [max_eq_right h, max_eq_left (neg_nonneg.2 h)]
    · simp [max_eq_left h, max_eq_right (neg_nonpos.2 h)]

theorem page_apply (c d : ℝ) (y : Fin 2 → ℝ) : page c d y = ![y 0, c * y 1, d * y 1] := by
  ext i
  fin_cases i <;> simp [page]

theorem fold_eq_page_of_nonneg {y : Fin 2 → ℝ} (h : 0 ≤ y 1) : fold y = page 1 0 y := by
  rw [page_apply, fold, max_eq_left h, max_eq_right (neg_nonpos.2 h)]
  simp

theorem fold_eq_page_of_nonpos {y : Fin 2 → ℝ} (h : y 1 ≤ 0) : fold y = page 0 (-1) y := by
  rw [page_apply, fold, max_eq_right h, max_eq_left (neg_nonneg.2 h)]
  simp

theorem continuous_fold : Continuous fold := by
  unfold fold
  fun_prop

theorem continuous_unfold : Continuous unfold := by
  unfold unfold
  fun_prop

/-- Value. In the star-like disc with two rays the strata of dimension less than `2` lie on the
first axis, along which the two rays run. -/
theorem starDisc_two_label_fst_ne_two_iff (ε : Fin (2 + 2) → ℤˣ) (y : Fin 2 → ℝ) :
    ((starDisc 2 ε).strat.label y).1 ≠ 2 ↔ y 1 = 0 := by
  simp only [starDisc]
  split_ifs with h1 h2
  · simp [h1]
  · simp [Fin.exists_fin_two] at h2
    rcases h2 with ⟨r, -, rfl⟩ | ⟨r, -, rfl⟩ <;> simp
  · simp [Fin.exists_fin_two] at h2
    have h3 : y 1 ≠ 0 := by
      intro h
      rcases lt_trichotomy (y 0) 0 with h0 | h0 | h0
      · exact h2.2 (-y 0) (neg_pos.2 h0) (by ext i; fin_cases i <;> simp [h])
      · exact h1 (by ext i; fin_cases i <;> simp [h, h0])
      · exact h2.1 (y 0) h0 (by ext i; fin_cases i <;> simp [h])
    simp [h3]

theorem page_injective {c d : ℝ} (h : c ≠ 0 ∨ d ≠ 0) : Function.Injective (page c d) := by
  intro y y' e
  rw [page_apply, page_apply] at e
  have e0 := congrFun e 0
  have e1 := congrFun e 1
  have e2 := congrFun e 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at e0 e1 e2
  ext i
  fin_cases i
  · exact e0
  · rcases h with h | h
    · exact mul_left_cancel₀ h e1
    · exact mul_left_cancel₀ h e2

/-- Example (a chart that is not smooth across strata). The star-like disc with two rays, folded
along the line of the rays into two half planes that meet at a right angle, has a stratumwise
chart at each of its points: the fold, which is linear on each side of the line. -/
theorem folded_starDisc_isStratumwiseModelledAt (ε : Fin (2 + 2) → ℤˣ) :
    ∀ x ∈ fold '' (starDisc 2 ε).carrier,
      (folded (starDisc 2 ε)).IsStratumwiseModelledAt {X | ∃ p ε, X = starDisc p ε}
        𝓘(ℝ, Fin 3 → ℝ) (fold '' (starDisc 2 ε).carrier) x := by
  have ho := isOpen_starDisc_carrier 2 ε
  refine fun x _ => ⟨starDisc 2 ε, ⟨2, ε, rfl⟩, fold, mapsTo_image _ _,
    (Function.LeftInverse.injective unfold_fold).injOn, ?_, self_mem_nhdsWithin, fun y hy => ?_⟩
  · rw [Set.domRestrict_eq]
    exact (Function.LeftInverse.isEmbedding unfold_fold continuous_unfold continuous_fold).comp
      IsEmbedding.subtypeVal
  have hA : ∃ A : (Fin 2 → ℝ) →L[ℝ] (Fin 3 → ℝ),
      (if fold y 2 = 0 then page 1 0 else page 0 (-1)) = A ∧ Function.Injective A ∧
      ⇑A =ᶠ[𝓝[connectedComponentIn ((starDisc 2 ε).carrier ∩
        {z | ((starDisc 2 ε).strat.label z).1 = ((starDisc 2 ε).strat.label y).1}) y] y] fold := by
    rcases lt_trichotomy (y 1) 0 with h | h | h
    · refine ⟨page 0 (-1), if_neg ?_, page_injective (.inr (by norm_num)), ?_⟩
      · simp [fold, max_eq_left (neg_nonneg.2 h.le), h.ne]
      · refine Filter.EventuallyEq.filter_mono ?_ nhdsWithin_le_nhds
        filter_upwards [(isOpen_lt (continuous_apply (1 : Fin 2)) continuous_const).mem_nhds h]
          with z hz
        exact (fold_eq_page_of_nonpos (le_of_lt hz)).symm
    · refine ⟨page 1 0, if_pos ?_, page_injective (.inl one_ne_zero), ?_⟩
      · simp [fold, h]
      · refine Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun z hz => ?_
        have hz' := (connectedComponentIn_subset _ _ hz).2
        have h2 : z 1 = 0 := (starDisc_two_label_fst_ne_two_iff ε z).1 (by
          rw [show ((starDisc 2 ε).strat.label z).1 = ((starDisc 2 ε).strat.label y).1 from hz']
          exact (starDisc_two_label_fst_ne_two_iff ε y).2 h)
        exact (fold_eq_page_of_nonneg h2.ge).symm
    · refine ⟨page 1 0, if_pos ?_, page_injective (.inl one_ne_zero), ?_⟩
      · simp [fold, max_eq_right (neg_nonpos.2 h.le)]
      · refine Filter.EventuallyEq.filter_mono ?_ nhdsWithin_le_nhds
        filter_upwards [(isOpen_lt continuous_const (continuous_apply (1 : Fin 2))).mem_nhds h]
          with z hz
        exact (fold_eq_page_of_nonneg (le_of_lt hz)).symm
  obtain ⟨A, hA1, hA2, hA3⟩ := hA
  have hd : mfderivWithin 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) A (starDisc 2 ε).carrier y = A :=
    A.mfderivWithin_eq (ho.uniqueMDiffWithinAt hy)
  refine ⟨congrArg (starDisc 2 ε).strat.label (unfold_fold y), A, hA3,
    (A.contMDiff y).contMDiffWithinAt, ?_, 1, one_pos, ?_⟩
  · rw [hd]
    exact hA2
  · rw [one_smul, hd]
    show ExteriorAlgebra.map (if fold y 2 = 0 then page 1 0 else page 0 (-1)).toLinearMap
      ((starDisc 2 ε).strat.orient (unfold (fold y))) = _
    rw [hA1, unfold_fold]

/-- A map of the plane into space that is differentiable at a point where its last two
coordinates vanish, and whose last two coordinates are non-negative nearby, has no injective
derivative there: both coordinates have a local minimum. -/
theorem not_injective_fderiv_of_nonneg {f : (Fin 2 → ℝ) → (Fin 3 → ℝ)} {y : Fin 2 → ℝ}
    (hf : DifferentiableAt ℝ f y) (h : ∀ᶠ z in 𝓝 y, 0 ≤ f z 1 ∧ 0 ≤ f z 2) (h1 : f y 1 = 0)
    (h2 : f y 2 = 0) : ¬ Function.Injective (fderiv ℝ f y) := by
  have key : ∀ i : Fin 3, (∀ᶠ z in 𝓝 y, 0 ≤ f z i) → f y i = 0 → ∀ v, fderiv ℝ f y v i = 0 := by
    intro i hi h0 v
    have hmin : IsLocalMin (fun z => f z i) y := by
      filter_upwards [hi] with z hz
      rw [h0]
      exact hz
    have hd : HasFDerivAt (fun z => f z i) ((ContinuousLinearMap.proj i).comp (fderiv ℝ f y)) y :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt.comp y
        hf.hasFDerivAt
    exact congrArg (fun g : (Fin 2 → ℝ) →L[ℝ] ℝ => g v) (hmin.hasFDerivAt_eq_zero hd)
  have k1 := key 1 (h.mono fun z hz => hz.1) h1
  have k2 := key 2 (h.mono fun z hz => hz.2) h2
  intro hinj
  have hD : ∀ v w : Fin 2 → ℝ, fderiv ℝ f y v 0 = fderiv ℝ f y w 0 → v = w := by
    intro v w hvw
    refine hinj ?_
    ext i
    fin_cases i
    · exact hvw
    · exact (k1 v).trans (k1 w).symm
    · exact (k2 v).trans (k2 w).symm
  have e := hD (fderiv ℝ f y (Pi.single 1 1) 0 • Pi.single 0 1)
    (fderiv ℝ f y (Pi.single 0 1) 0 • Pi.single 1 1) (by
      rw [map_smul, map_smul]
      simp [mul_comm])
  have e0 := congrFun e 0
  have e1 := congrFun e 1
  simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, ne_eq, one_ne_zero,
    not_false_eq_true, Pi.single_eq_of_ne, mul_zero, zero_ne_one] at e0 e1
  have e' := hD (Pi.single 0 1) 0 (by rw [map_zero]; exact e1.symm ▸ rfl)
  have := congrFun e' 0
  simp at this

/-- Non-example for the smooth charts of `OrientedStratification.IsModelledAt`. The folded disc
has no chart at the centre, which lies on the crease, that is smooth on the whole of a star-like
disc with injective differential: the two notions of a chart differ. -/
theorem not_isModelledAt_folded_starDisc (ε : Fin (2 + 2) → ℤˣ) :
    ¬ (folded (starDisc 2 ε)).IsModelledAt {X | ∃ p ε, X = starDisc p ε} 𝓘(ℝ, Fin 3 → ℝ)
      (fold '' (starDisc 2 ε).carrier) 0 := by
  rintro ⟨X, ⟨p, ε', rfl⟩, φ, hm, -, -, hn, hs, hd, -⟩
  have h0 : (0 : Fin 3 → ℝ) ∈ fold '' (starDisc 2 ε).carrier :=
    ⟨0, zero_mem_starDisc_carrier 2 ε, by ext i; fin_cases i <;> simp [fold]⟩
  obtain ⟨y, hy, hy0⟩ := mem_of_mem_nhdsWithin h0 hn
  have ho := isOpen_starDisc_carrier p ε'
  refine not_injective_fderiv_of_nonneg (f := φ) (y := y)
    (mdifferentiableAt_iff_differentiableAt.1
      ((hs.contMDiffAt (ho.mem_nhds hy)).mdifferentiableAt (by simp))) ?_ (by rw [hy0]; rfl)
    (by rw [hy0]; rfl) (by rw [← mfderiv_eq_fderiv]; exact hd y hy)
  filter_upwards [ho.mem_nhds hy] with z hz
  obtain ⟨w, -, hw⟩ := hm hz
  rw [← hw]
  exact ⟨le_max_right _ _, le_max_right _ _⟩

/-- Value. The `1`-stratum of the star-like disc with one ray is the positive first axis. -/
theorem starDisc_one_label_fst_eq_one_iff (ε : Fin (1 + 2) → ℤˣ) (y : Fin 2 → ℝ) :
    ((starDisc 1 ε).strat.label y).1 = 1 ↔ 0 < y 0 ∧ y 1 = 0 := by
  simp only [starDisc]
  split_ifs with h1 h2
  · simp [h1]
  · simp at h2
    obtain ⟨r, hr, rfl⟩ := h2
    simp [hr]
  · simp at h2
    simp only [OfNat.ofNat_ne_one, false_iff, not_and]
    intro h0 h
    exact h2 (y 0) h0 (by ext i; fin_cases i <;> simp [h])

/-- Value. The ray of the star-like disc with one ray carries the outward radial direction when
its sign `ε_1` is `+`, and the inward one when it is `-`. -/
theorem starDisc_one_orient_ray (ε : Fin (1 + 2) → ℤˣ) {r : ℝ} (hr : 0 < r) :
    (starDisc 1 ε).strat.orient ![r, 0] =
      ((ε 0 : ℤ) : ℝ) • ExteriorAlgebra.ι ℝ (![r, 0] : Fin 2 → ℝ) := by
  have h0 : (![r, 0] : Fin 2 → ℝ) ≠ 0 := fun e => hr.ne' (congrFun e 0)
  have hray : ∃ α : Fin 1, (![r, 0] : Fin 2 → ℝ) ∈ {y : Fin 2 → ℝ | ∃ r : ℝ, 0 < r ∧
      y = r • ![Real.cos (2 * Real.pi * α / (1 : ℕ)), Real.sin (2 * Real.pi * α / (1 : ℕ))]} :=
    ⟨0, r, hr, by ext i; fin_cases i <;> simp⟩
  simp only [starDisc]
  rw [if_neg h0, dif_pos hray, Subsingleton.elim hray.choose 0]
  rfl

/-- Non-example. The star-like disc with one ray has no chart at its centre from the disc whose
ray carries the other sign: a chart fixes the centre and is continuous and injective along the
ray, so it moves outward along the ray and carries the outward direction to the outward one. -/
theorem not_isStratumwiseModelledAt_starDisc_one_of_ray_sign_ne {ε ε' : Fin (1 + 2) → ℤˣ}
    (h : ε 0 ≠ ε' 0) :
    ¬ (starDisc 1 ε).strat.IsStratumwiseModelledAt {starDisc 1 ε'} 𝓘(ℝ, Fin 2 → ℝ) univ 0 := by
  rintro ⟨X, rfl, φ, -, hinj, hemb, hn, hφ⟩
  have ho := isOpen_starDisc_carrier 1 ε'
  obtain ⟨y₀, hy₀, hy₀0⟩ := mem_of_mem_nhdsWithin (mem_univ _) hn
  have hy₀' : y₀ = 0 := (starDisc_label_fst_eq_zero_iff 1 ε' y₀).1 (by
    rw [← (hφ y₀ hy₀).1, hy₀0]
    exact (starDisc_label_fst_eq_zero_iff 1 ε 0).2 rfl)
  subst hy₀'
  have hcont : ContinuousOn φ (starDisc 1 ε').carrier :=
    continuousOn_iff_continuous_domRestrict.2 hemb.continuous
  have hγ : ∀ r : ℝ, r ∈ Ico (0 : ℝ) 1 → (![r, 0] : Fin 2 → ℝ) ∈ (starDisc 1 ε').carrier := by
    intro r hr
    show r ^ 2 + (0 : ℝ) ^ 2 < 1
    nlinarith [hr.1, hr.2]
  have hγc : Continuous fun r : ℝ => (![r, 0] : Fin 2 → ℝ) := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_id
    · exact continuous_const
  have hray : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < φ ![r, 0] 0 ∧ φ ![r, 0] 1 = 0 := by
    intro r hr
    rw [← starDisc_one_label_fst_eq_one_iff ε, (hφ _ (hγ r ⟨hr.1.le, hr.2⟩)).1]
    exact (starDisc_one_label_fst_eq_one_iff ε' _).2 ⟨hr.1, rfl⟩
  set f : ℝ → ℝ := fun r => φ ![r, 0] 0 with hf
  have hf0 : f 0 = 0 := by
    have e : (![0, 0] : Fin 2 → ℝ) = 0 := by
      ext i
      fin_cases i <;> rfl
    show φ ![0, 0] 0 = 0
    rw [e, hy₀0]
    rfl
  have hfc : ContinuousOn f (Ico 0 1) :=
    (continuous_apply 0).comp_continuousOn (hcont.comp hγc.continuousOn fun r hr => hγ r hr)
  have hfinj : InjOn f (Ico 0 1) := by
    intro r hr s hs e
    rcases hr.1.eq_or_lt with rfl | hr0 <;> rcases hs.1.eq_or_lt with rfl | hs0
    · rfl
    · exact absurd (hf0.symm.trans e) (hray s ⟨hs0, hs.2⟩).1.ne
    · exact absurd (e.trans hf0) (hray r ⟨hr0, hr.2⟩).1.ne'
    · have e' : φ ![r, 0] = φ ![s, 0] := by
        ext i
        fin_cases i
        · exact e
        · exact (hray r ⟨hr0, hr.2⟩).2.trans (hray s ⟨hs0, hs.2⟩).2.symm
      simpa using congrFun (hinj (hγ r hr) (hγ s hs) e') 0
  have hmono : StrictMonoOn f (Ico 0 1) := by
    intro r hr s hs hrs
    have hsub : Icc 0 s ⊆ Ico (0 : ℝ) 1 := fun x hx => ⟨hx.1, hx.2.trans_lt hs.2⟩
    rcases (hfc.mono hsub).strictMonoOn_of_injOn_Icc' (hr.1.trans hrs.le) (hfinj.mono hsub) with
      hm | ha
    · exact hm ⟨hr.1, hrs.le⟩ ⟨hr.1.trans hrs.le, le_rfl⟩ hrs
    · have h1 := ha ⟨le_rfl, hr.1.trans hrs.le⟩ ⟨hr.1.trans hrs.le, le_rfl⟩ (hr.1.trans_lt hrs)
      rw [hf0] at h1
      exact absurd h1 (not_lt.2 (hray s ⟨hr.1.trans_lt hrs, hs.2⟩).1.le)
  have ht : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hy := hγ (1 / 2) ⟨ht.1.le, ht.2⟩
  obtain ⟨-, ψ, hψ, hs, -, c, hc, hor⟩ := hφ _ hy
  have hψd : DifferentiableAt ℝ ψ ![1 / 2, 0] := mdifferentiableAt_iff_differentiableAt.1
    ((hs.contMDiffAt (ho.mem_nhds hy)).mdifferentiableAt (by simp))
  rw [mfderivWithin_of_isOpen ho hy, mfderiv_eq_fderiv] at hor
  have hev : (fun r : ℝ => ψ ![r, 0]) =ᶠ[𝓝 (1 / 2)] fun r => φ ![r, 0] := by
    refine hψ.comp_tendsto (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      hγc.continuousAt ?_)
    filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
    refine (IsPreconnected.subset_connectedComponentIn
      ((isPreconnected_Ioo (a := (0 : ℝ)) (b := 1)).image _ hγc.continuousOn)
      (mem_image_of_mem _ ht) ?_) (mem_image_of_mem _ hr)
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨hγ u ⟨hu.1.le, hu.2⟩, ?_⟩
    show ((starDisc 1 ε').strat.label ![u, 0]).1 = ((starDisc 1 ε').strat.label ![1 / 2, 0]).1
    rw [(starDisc_one_label_fst_eq_one_iff ε' _).2 ⟨hu.1, rfl⟩,
      (starDisc_one_label_fst_eq_one_iff ε' _).2 ⟨ht.1, rfl⟩]
  have hder : HasDerivAt (fun r : ℝ => φ ![r, 0]) (fderiv ℝ ψ ![1 / 2, 0] ![1, 0]) (1 / 2) := by
    have hγd : HasDerivAt (fun r : ℝ => (![r, 0] : Fin 2 → ℝ)) ![1, 0] (1 / 2) := by
      refine hasDerivAt_pi.2 fun i => ?_
      fin_cases i
      · exact hasDerivAt_id _
      · exact hasDerivAt_const _ _
    exact (hψd.hasFDerivAt.comp_hasDerivAt _ hγd).congr_of_eventuallyEq hev.symm
  have hnn : 0 ≤ fderiv ℝ ψ ![1 / 2, 0] ![1, 0] 0 := by
    have h1 := (hmono.monotoneOn.mono Ioo_subset_Ico_self).derivWithin_nonneg (x := 1 / 2)
    rwa [derivWithin_of_isOpen isOpen_Ioo ht, (hasDerivAt_pi.1 hder 0).deriv] at h1
  have hpt : φ ![1 / 2, 0] = ![f (1 / 2), 0] := by
    ext i
    fin_cases i
    · rfl
    · exact (hray _ ht).2
  have hlin : (![1 / 2, 0] : Fin 2 → ℝ) = (1 / 2 : ℝ) • ![1, 0] := by
    ext i
    fin_cases i <;> simp
  rw [hpt, starDisc_one_orient_ray ε (hray _ ht).1, starDisc_one_orient_ray ε' ht.1, map_smul,
    ExteriorAlgebra.map_apply_ι, ← map_smul, ← map_smul, ← map_smul, ExteriorAlgebra.ι_inj] at hor
  have h0 := congrFun hor 0
  rw [hlin, map_smul] at h0
  simp only [Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul] at h0
  have hpos := (hray _ ht).1
  have hcd := mul_nonneg hc.le hnn
  rcases Int.units_eq_one_or (ε 0) with e1 | e1 <;>
    rcases Int.units_eq_one_or (ε' 0) with e2 | e2
  · exact h (e1.trans e2.symm)
  · rw [e1, e2] at h0
    norm_num at h0
    nlinarith
  · rw [e1, e2] at h0
    norm_num at h0
    nlinarith
  · exact h (e1.trans e2.symm)

/-- Value. The `1`-stratum of the star-like disc with two rays is the first axis without the
centre. -/
theorem starDisc_two_label_fst_eq_one_iff (ε : Fin (2 + 2) → ℤˣ) (y : Fin 2 → ℝ) :
    ((starDisc 2 ε).strat.label y).1 = 1 ↔ y ≠ 0 ∧ y 1 = 0 := by
  have h0 := starDisc_label_fst_eq_zero_iff 2 ε y
  have h2 := starDisc_two_label_fst_ne_two_iff ε y
  have h3 : ((starDisc 2 ε).strat.label y).1 = 0 ∨ ((starDisc 2 ε).strat.label y).1 = 1 ∨
      ((starDisc 2 ε).strat.label y).1 = 2 := by
    simp only [starDisc]
    split_ifs <;> simp
  constructor
  · intro h
    exact ⟨fun e => by rw [h0.2 e] at h; exact absurd h (by norm_num),
      h2.1 (by rw [h]; norm_num)⟩
  · rintro ⟨hy, h1⟩
    rcases h3 with h | h | h
    · exact absurd (h0.1 h) hy
    · exact h
    · exact absurd h (h2.2 h1)

/-- Non-example. The star-like disc with one ray has no chart at its centre from a disc with two
rays: the number of rays that end at a point is the same in a chart. A chart fixes the centre
and carries each of the two rays of the model continuously into the one ray, so the images of
the two rays meet, and a chart is injective. -/
theorem not_isStratumwiseModelledAt_starDisc_one_of_starDisc_two (ε : Fin (1 + 2) → ℤˣ)
    (ε' : Fin (2 + 2) → ℤˣ) :
    ¬ (starDisc 1 ε).strat.IsStratumwiseModelledAt {starDisc 2 ε'} 𝓘(ℝ, Fin 2 → ℝ) univ 0 := by
  rintro ⟨X, rfl, φ, -, hinj, hemb, hn, hφ⟩
  obtain ⟨y₀, hy₀, hy₀0⟩ := mem_of_mem_nhdsWithin (mem_univ _) hn
  have hy₀' : y₀ = 0 := (starDisc_label_fst_eq_zero_iff 2 ε' y₀).1 (by
    rw [← (hφ y₀ hy₀).1, hy₀0]
    exact (starDisc_label_fst_eq_zero_iff 1 ε 0).2 rfl)
  subst hy₀'
  have hcont : ContinuousOn φ (starDisc 2 ε').carrier :=
    continuousOn_iff_continuous_domRestrict.2 hemb.continuous
  have hγ : ∀ σ : ℝ, |σ| = 1 → ∀ r ∈ Icc (0 : ℝ) (1 / 2),
      (![σ * r, 0] : Fin 2 → ℝ) ∈ (starDisc 2 ε').carrier := by
    intro σ hσ r hr
    show (σ * r) ^ 2 + (0 : ℝ) ^ 2 < 1
    have e : (σ * r) ^ 2 = r ^ 2 := by
      rw [mul_pow, ← sq_abs σ, hσ]
      ring
    nlinarith [hr.1, hr.2]
  have hγc : ∀ σ : ℝ, Continuous fun r : ℝ => (![σ * r, 0] : Fin 2 → ℝ) := by
    intro σ
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_const.mul continuous_id
    · exact continuous_const
  have hray : ∀ σ : ℝ, |σ| = 1 → ∀ r ∈ Ioc (0 : ℝ) (1 / 2),
      0 < φ ![σ * r, 0] 0 ∧ φ ![σ * r, 0] 1 = 0 := by
    intro σ hσ r hr
    rw [← starDisc_one_label_fst_eq_one_iff ε, (hφ _ (hγ σ hσ r ⟨hr.1.le, hr.2⟩)).1]
    refine (starDisc_two_label_fst_eq_one_iff ε' _).2 ⟨fun e => ?_, rfl⟩
    have e0 : σ * r = 0 := by simpa using congrFun e 0
    rcases mul_eq_zero.1 e0 with h | h
    · rw [h] at hσ
      norm_num at hσ
    · exact hr.1.ne' h
  have hzero : ∀ σ : ℝ, φ ![σ * 0, 0] 0 = 0 := by
    intro σ
    have e : (![σ * 0, 0] : Fin 2 → ℝ) = 0 := by
      ext i
      fin_cases i <;> simp
    rw [e, hy₀0]
    rfl
  have hivt : ∀ σ : ℝ, |σ| = 1 → ∀ m : ℝ, 0 < m → m ≤ φ ![σ * (1 / 2), 0] 0 →
      ∃ r ∈ Ioc (0 : ℝ) (1 / 2), φ ![σ * r, 0] = ![m, 0] := by
    intro σ hσ m hm hle
    have hc : ContinuousOn (fun r : ℝ => φ ![σ * r, 0] 0) (Icc 0 (1 / 2)) :=
      (continuous_apply 0).comp_continuousOn
        (hcont.comp (hγc σ).continuousOn fun r hr => hγ σ hσ r hr)
    obtain ⟨r, hr, e⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2) hc
      ⟨by rw [hzero]; exact hm.le, hle⟩
    have hr0 : 0 < r := by
      rcases hr.1.eq_or_lt with h | h
      · rw [← h] at e
        exact absurd ((hzero σ).symm.trans e) hm.ne
      · exact h
    refine ⟨r, ⟨hr0, hr.2⟩, ?_⟩
    ext i
    fin_cases i
    · exact e
    · exact (hray σ hσ r ⟨hr0, hr.2⟩).2
  have h1 : |(1 : ℝ)| = 1 := abs_one
  have h2 : |(-1 : ℝ)| = 1 := by rw [abs_neg, abs_one]
  have hhalf : (1 / 2 : ℝ) ∈ Ioc (0 : ℝ) (1 / 2) := ⟨by norm_num, le_rfl⟩
  have ha := (hray 1 h1 _ hhalf).1
  have hb := (hray (-1) h2 _ hhalf).1
  obtain ⟨r, hr, e1⟩ := hivt 1 h1 _ (lt_min ha hb) (min_le_left _ _)
  obtain ⟨s, hs, e2⟩ := hivt (-1) h2 _ (lt_min ha hb) (min_le_right _ _)
  have e := hinj (hγ 1 h1 r ⟨hr.1.le, hr.2⟩) (hγ (-1) h2 s ⟨hs.1.le, hs.2⟩) (e1.trans e2.symm)
  have e0 : 1 * r = -1 * s := by simpa using congrFun e 0
  linarith [hr.1, hs.1]

end StratumwiseChartSanity

/-!
# Tests for the cylinders over the star-like discs

`starCylinder p ε I` is the standard neighbourhood `D²_{p,ε} × I` of a `1`-stratum. The tests
prove that it is the set of points over the open unit disc with height in `I`; that each stratum
is the product of a stratum of the disc with `I`, of one dimension more, so that the `1`-stratum
is the axis and there is no `0`-stratum; that the axis points upward exactly when the sign of the
centre is `+`, that a `3`-stratum carries the orientation of the disc followed by the upward
direction, and that a sheet over a ray carries the outward radial direction followed by the
upward one; that over `(-1, 1)` it is the cylinder of `StratifiedModel.cylinder`; that different
intervals give different cylinders; and that points beyond the ends of the interval or on the
rim of the disc are not in it.

Which sign belongs to which ray: the `2`-strata are the sheets over the `p` rays at the angles
`2πα/p`, `α = 0, …, p - 1`, a point lies on at most one ray, and the ray at the angle `2πα/p`
and the sheet over it carry the sign `ε_{α+1}` (`ε α`). So the first ray is the positive first
axis and the rays are counted anticlockwise: with two rays the negative first axis carries
`ε_2`, and with three rays the rays at the angles `2π/3` and `4π/3` carry `ε_2` and `ε_3`.
-/

namespace StarCylinderSanity

open Set

/-- Value. The cylinder is the set of points over the open unit disc with height in `I`. -/
theorem mem_starCylinder_carrier (p : ℕ) (ε : Fin (p + 2) → ℤˣ) (I : Set ℝ) (y : Fin 3 → ℝ) :
    y ∈ (starCylinder p ε I).carrier ↔ y 0 ^ 2 + y 1 ^ 2 < 1 ∧ y 2 ∈ I :=
  Iff.rfl

/-- Non-example. A point beyond the ends of the interval, and a point over the rim of the disc,
are not in the cylinder on `[0, 1]`. -/
theorem notMem_starCylinder_carrier (p : ℕ) (ε : Fin (p + 2) → ℤˣ) :
    ![0, 0, 2] ∉ (starCylinder p ε (Icc 0 1)).carrier ∧
      ![1, 0, 1 / 2] ∉ (starCylinder p ε (Icc 0 1)).carrier := by
  constructor
  · rintro ⟨-, -, h⟩
    have h' : (2 : ℝ) ≤ 1 := h
    norm_num at h'
  · rintro ⟨h, -⟩
    have h' : ((1 : ℝ)) ^ 2 + (0 : ℝ) ^ 2 < 1 := h
    norm_num at h'

/-- Property. Different intervals give different cylinders. -/
theorem starCylinder_eq_iff (p : ℕ) (ε : Fin (p + 2) → ℤˣ) (I J : Set ℝ) :
    starCylinder p ε I = starCylinder p ε J ↔ I = J := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  ext t
  have e := congrArg (fun X : StratifiedModel (fun _ => PUnit.{1}) 3 => ![0, 0, t] ∈ X.carrier) h
  simp only [mem_starCylinder_carrier, eq_iff_iff] at e
  simpa using e

/-- Property (the cylinders of `StratifiedModel.cylinder`). Over the interval `(-1, 1)` the
cylinder is the cylinder over the star-like disc. -/
theorem starCylinder_Ioo_eq_cylinder (p : ℕ) (ε : Fin (p + 2) → ℤˣ) :
    starCylinder p ε (Ioo (-1) 1) =
      StratifiedModel.cylinder (L := fun _ => PUnit.{1}) (starDisc p ε) :=
  rfl

/-- Value. A point of the cylinder lies on a stratum of dimension one more than the stratum of
the star-like disc below it: `s × I` is a `(j + 1)`-stratum for a `j`-stratum `s`. -/
theorem starCylinder_label_fst (p : ℕ) (ε : Fin (p + 2) → ℤˣ) (I : Set ℝ) (y : Fin 3 → ℝ) :
    ((starCylinder p ε I).strat.label y).1 = ((starDisc p ε).strat.label ![y 0, y 1]).1 + 1 := by
  have h : Fin.init y = ![y 0, y 1] := by
    ext i
    fin_cases i <;> rfl
  show ((starDisc p ε).strat.label (Fin.init y)).1 + 1 = _
  rw [h]

/-- Value. The `1`-stratum of the cylinder is its axis, and the cylinder has no `0`-stratum. -/
theorem starCylinder_label_fst_eq_one_iff (p : ℕ) (ε : Fin (p + 2) → ℤˣ) (I : Set ℝ)
    (y : Fin 3 → ℝ) :
    (((starCylinder p ε I).strat.label y).1 = 1 ↔ y 0 = 0 ∧ y 1 = 0) ∧
      ((starCylinder p ε I).strat.label y).1 ≠ 0 := by
  rw [starCylinder_label_fst]
  refine ⟨?_, Nat.succ_ne_zero _⟩
  have h : ((starDisc p ε).strat.label ![y 0, y 1]).1 = 0 ↔ ![y 0, y 1] = 0 := by
    simp only [starDisc]
    split_ifs <;> simp_all
  rw [Nat.add_eq_right, h]
  constructor
  · intro e
    exact ⟨congrFun e 0, congrFun e 1⟩
  · rintro ⟨h0, h1⟩
    ext i
    fin_cases i <;> simp [h0, h1]

/-- Value. The axis of the cylinder is oriented upward when the sign `ε_{p+1}` of the centre is
`+` and downward when it is `-`. -/
theorem starCylinder_orient_axis (p : ℕ) (ε : Fin (p + 2) → ℤˣ) (I : Set ℝ) (t : ℝ) :
    (starCylinder p ε I).strat.orient ![0, 0, t] =
      ((ε ⟨p, by omega⟩ : ℤ) : ℝ) • ExteriorAlgebra.ι ℝ (Pi.single 2 1 : Fin 3 → ℝ) := by
  have h : Fin.init ![(0 : ℝ), 0, t] = 0 := by
    ext i
    fin_cases i <;> rfl
  show ExteriorAlgebra.map (StratifiedModel.snocZero 2) ((starDisc p ε).strat.orient
    (Fin.init ![(0 : ℝ), 0, t])) * ExteriorAlgebra.ι ℝ (Pi.single (Fin.last 2) 1) = _
  rw [h]
  simp [starDisc, Algebra.smul_def]

theorem snocZero_single (i : Fin 2) :
    StratifiedModel.snocZero 2 (Pi.single i (1 : ℝ)) = Pi.single i.castSucc 1 := by
  ext j
  fin_cases i <;> fin_cases j <;> simp [StratifiedModel.snocZero]

/-- Value. Without rays, the `3`-stratum of the cylinder carries the orientation of the plane
followed by the upward direction when the sign `ε_{p+2}` is `+`, and the opposite one when it
is `-`. -/
theorem starCylinder_zero_orient (ε : Fin (0 + 2) → ℤˣ) (I : Set ℝ) {y : Fin 3 → ℝ}
    (hy : ¬ (y 0 = 0 ∧ y 1 = 0)) :
    (starCylinder 0 ε I).strat.orient y = ((ε 1 : ℤ) : ℝ) •
      (ExteriorAlgebra.ι ℝ (Pi.single 0 1 : Fin 3 → ℝ) * ExteriorAlgebra.ι ℝ (Pi.single 1 1) *
        ExteriorAlgebra.ι ℝ (Pi.single 2 1)) := by
  have h : Fin.init y ≠ 0 := fun h => hy ⟨congrFun h 0, congrFun h 1⟩
  show ExteriorAlgebra.map (StratifiedModel.snocZero 2) ((starDisc 0 ε).strat.orient
    (Fin.init y)) * ExteriorAlgebra.ι ℝ (Pi.single (Fin.last 2) 1) = _
  have e : (starDisc 0 ε).strat.orient (Fin.init y) = ((ε 1 : ℤ) : ℝ) •
      (ExteriorAlgebra.ι ℝ (Pi.single 0 1 : Fin 2 → ℝ) * ExteriorAlgebra.ι ℝ (Pi.single 1 1)) := by
    simp [starDisc, h]
  rw [e, map_smul, map_mul, ExteriorAlgebra.map_apply_ι, ExteriorAlgebra.map_apply_ι,
    snocZero_single, snocZero_single, smul_mul_assoc]
  rfl

/-- Value. Over the ray of the disc with one ray, the sheet carries the outward radial direction
followed by the upward direction when the sign `ε_1` of the ray is `+`, and the opposite
orientation when it is `-`. -/
theorem starCylinder_one_orient_sheet (ε : Fin (1 + 2) → ℤˣ) (I : Set ℝ) {r : ℝ} (hr : 0 < r)
    (t : ℝ) :
    (starCylinder 1 ε I).strat.orient ![r, 0, t] = ((ε 0 : ℤ) : ℝ) •
      (ExteriorAlgebra.ι ℝ (![r, 0, 0] : Fin 3 → ℝ) * ExteriorAlgebra.ι ℝ (Pi.single 2 1)) := by
  have h : Fin.init ![r, 0, t] = ![r, 0] := by
    ext i
    fin_cases i <;> rfl
  have h0 : (![r, 0] : Fin 2 → ℝ) ≠ 0 := fun e => hr.ne' (congrFun e 0)
  have hray : ∃ α : Fin 1, (![r, 0] : Fin 2 → ℝ) ∈ {y : Fin 2 → ℝ | ∃ r : ℝ, 0 < r ∧
      y = r • ![Real.cos (2 * Real.pi * α / (1 : ℕ)), Real.sin (2 * Real.pi * α / (1 : ℕ))]} :=
    ⟨0, r, hr, by ext i; fin_cases i <;> simp⟩
  have e : (starDisc 1 ε).strat.orient ![r, 0] =
      ((ε 0 : ℤ) : ℝ) • ExteriorAlgebra.ι ℝ (![r, 0] : Fin 2 → ℝ) := by
    simp only [starDisc]
    rw [if_neg h0, dif_pos hray]
    rw [Subsingleton.elim hray.choose 0]
    rfl
  have e' : StratifiedModel.snocZero 2 ![r, 0] = ![r, 0, 0] := by
    ext j
    fin_cases j <;> simp [StratifiedModel.snocZero]
  show ExteriorAlgebra.map (StratifiedModel.snocZero 2) ((starDisc 1 ε).strat.orient
    (Fin.init ![r, 0, t])) * ExteriorAlgebra.ι ℝ (Pi.single (Fin.last 2) 1) = _
  rw [h, e, map_smul, ExteriorAlgebra.map_apply_ι, e', smul_mul_assoc]
  rfl

/-- The rays at the angles `2πα/p`, `α = 0, …, p - 1`, are disjoint. -/
theorem ray_index_unique {p : ℕ} {α β : Fin p} {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (h : r • ![Real.cos (2 * Real.pi * α / p), Real.sin (2 * Real.pi * α / p)] =
      s • ![Real.cos (2 * Real.pi * β / p), Real.sin (2 * Real.pi * β / p)]) : α = β := by
  have h0 : r * Real.cos (2 * Real.pi * α / p) = s * Real.cos (2 * Real.pi * β / p) := by
    simpa using congrFun h 0
  have h1 : r * Real.sin (2 * Real.pi * α / p) = s * Real.sin (2 * Real.pi * β / p) := by
    simpa using congrFun h 1
  have ea := Real.cos_sq_add_sin_sq (2 * Real.pi * α / p)
  have eb := Real.cos_sq_add_sin_sq (2 * Real.pi * β / p)
  have hsq : r ^ 2 = s ^ 2 := by
    calc r ^ 2 = (r * Real.cos (2 * Real.pi * α / p)) ^ 2 +
          (r * Real.sin (2 * Real.pi * α / p)) ^ 2 := by
            rw [mul_pow, mul_pow, ← mul_add, ea, mul_one]
      _ = s ^ 2 := by rw [h0, h1, mul_pow, mul_pow, ← mul_add, eb, mul_one]
  have hrs : r = s := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with e | e
    · exact e
    · linarith
  subst hrs
  have hang : ((2 * Real.pi * α / p : ℝ) : Real.Angle) = ((2 * Real.pi * β / p : ℝ) : Real.Angle) :=
    Real.Angle.cos_sin_inj (by simpa using mul_left_cancel₀ hr.ne' h0)
      (by simpa using mul_left_cancel₀ hr.ne' h1)
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hang
  have hp : (0 : ℝ) < p := by exact_mod_cast α.pos
  have hk' : (α : ℝ) - β = k * p := by
    have hpi := Real.pi_pos
    field_simp at hk
    linarith
  have hk'' : ((α : ℕ) : ℤ) - ((β : ℕ) : ℤ) = k * p := by exact_mod_cast hk'
  have hα := α.isLt
  have hβ := β.isLt
  have hk0 : k = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : k * (p : ℤ) ≤ -1 * p := mul_le_mul_of_nonneg_right (by omega) (by omega)
      omega
    · have : 1 * (p : ℤ) ≤ k * p := mul_le_mul_of_nonneg_right (by omega) (by omega)
      omega
  rw [hk0, zero_mul] at hk''
  exact Fin.ext (by omega)

/-- Value. The `1`-stratum of the star-like disc is the union of its `p` rays, at the angles
`2πα/p` for `α = 0, …, p - 1`. -/
theorem starDisc_label_fst_eq_one_iff (p : ℕ) (ε : Fin (p + 2) → ℤˣ) (y : Fin 2 → ℝ) :
    ((starDisc p ε).strat.label y).1 = 1 ↔ ∃ α : Fin p, ∃ r : ℝ, 0 < r ∧
      y = r • ![Real.cos (2 * Real.pi * α / p), Real.sin (2 * Real.pi * α / p)] := by
  simp only [starDisc]
  split_ifs with h1 h2
  · simp only [false_iff, not_exists, not_and]
    intro α r hr e
    have e0 : r * Real.cos (2 * Real.pi * α / p) = 0 := by
      simpa [h1] using (congrFun e 0).symm
    have e1 : r * Real.sin (2 * Real.pi * α / p) = 0 := by
      simpa [h1] using (congrFun e 1).symm
    have ea := Real.cos_sq_add_sin_sq (2 * Real.pi * α / p)
    rw [(mul_eq_zero.1 e0).resolve_left hr.ne', (mul_eq_zero.1 e1).resolve_left hr.ne'] at ea
    norm_num at ea
  · simpa using h2
  · simp only [OfNat.ofNat_ne_one, false_iff]
    exact h2

/-- Value. The ray at the angle `2πα/p` carries the outward radial direction when its sign
`ε_{α+1}` (`ε α`) is `+`, and the inward one when it is `-`: the first ray is the positive first
axis and the rays are counted anticlockwise. -/
theorem starDisc_orient_ray (p : ℕ) (ε : Fin (p + 2) → ℤˣ) (α : Fin p) {r : ℝ} (hr : 0 < r) :
    (starDisc p ε).strat.orient
        (r • ![Real.cos (2 * Real.pi * α / p), Real.sin (2 * Real.pi * α / p)]) =
      ((ε α.castSucc.castSucc : ℤ) : ℝ) • ExteriorAlgebra.ι ℝ
        (r • ![Real.cos (2 * Real.pi * α / p), Real.sin (2 * Real.pi * α / p)]) := by
  set y : Fin 2 → ℝ := r • ![Real.cos (2 * Real.pi * α / p), Real.sin (2 * Real.pi * α / p)]
    with hy
  have hray : ∃ β : Fin p, y ∈ {y : Fin 2 → ℝ | ∃ r : ℝ, 0 < r ∧
      y = r • ![Real.cos (2 * Real.pi * β / p), Real.sin (2 * Real.pi * β / p)]} :=
    ⟨α, r, hr, rfl⟩
  have h0 : y ≠ 0 := by
    intro e
    have h1 := (starDisc_label_fst_eq_one_iff p ε y).2 ⟨α, r, hr, rfl⟩
    rw [e] at h1
    simp [starDisc] at h1
  obtain ⟨s, hs, hsy⟩ := hray.choose_spec
  have hc : hray.choose = α := (ray_index_unique hr hs (hy ▸ hsy)).symm
  simp only [starDisc]
  rw [if_neg h0, dif_pos hray, hc]

/-- Value. With two rays, the second ray is the negative first axis: it carries the sign `ε_2`
(`ε 1`). -/
theorem starDisc_two_orient_ray_neg (ε : Fin (2 + 2) → ℤˣ) {r : ℝ} (hr : 0 < r) :
    (starDisc 2 ε).strat.orient ![-r, 0] =
      ((ε 1 : ℤ) : ℝ) • ExteriorAlgebra.ι ℝ (![-r, 0] : Fin 2 → ℝ) := by
  have h := starDisc_orient_ray 2 ε 1 hr
  have e : 2 * Real.pi * ((1 : Fin 2) : ℕ) / ((2 : ℕ) : ℝ) = Real.pi := by
    simp
  have e' : r • ![(-1 : ℝ), 0] = ![-r, 0] := by
    ext i
    fin_cases i <;> simp
  rw [e, Real.cos_pi, Real.sin_pi, e'] at h
  exact h

/-- Value. With three rays, the second ray is at the angle `2π/3` and the third at `4π/3`: the
rays are counted anticlockwise. -/
theorem starDisc_three_orient_ray (ε : Fin (3 + 2) → ℤˣ) {r : ℝ} (hr : 0 < r) :
    (starDisc 3 ε).strat.orient ![-(r / 2), r * (√3 / 2)] =
        ((ε 1 : ℤ) : ℝ) • ExteriorAlgebra.ι ℝ (![-(r / 2), r * (√3 / 2)] : Fin 2 → ℝ) ∧
      (starDisc 3 ε).strat.orient ![-(r / 2), -(r * (√3 / 2))] =
        ((ε 2 : ℤ) : ℝ) • ExteriorAlgebra.ι ℝ (![-(r / 2), -(r * (√3 / 2))] : Fin 2 → ℝ) := by
  have h1 := starDisc_orient_ray 3 ε 1 hr
  have h2 := starDisc_orient_ray 3 ε 2 hr
  have e1 : 2 * Real.pi * ((1 : Fin 3) : ℕ) / ((3 : ℕ) : ℝ) = Real.pi - Real.pi / 3 := by
    simp
    ring
  have e2 : 2 * Real.pi * ((2 : Fin 3) : ℕ) / ((3 : ℕ) : ℝ) = Real.pi / 3 + Real.pi := by
    simp
    ring
  have v1 : r • ![-(1 / 2 : ℝ), √3 / 2] = ![-(r / 2), r * (√3 / 2)] := by
    ext i
    fin_cases i
    · simp
      ring
    · simp
  have v2 : r • ![-(1 / 2 : ℝ), -(√3 / 2)] = ![-(r / 2), -(r * (√3 / 2))] := by
    ext i
    fin_cases i
    · simp
      ring
    · simp
  rw [e1, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three, v1]
    at h1
  rw [e2, Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_three, Real.sin_pi_div_three, v2]
    at h2
  exact ⟨h1, h2⟩

/-- Value. The `2`-strata of the cylinder are the sheets over the rays of the star-like disc, at
the angles `2πα/p` for `α = 0, …, p - 1`. -/
theorem starCylinder_label_fst_eq_two_iff (p : ℕ) (ε : Fin (p + 2) → ℤˣ) (I : Set ℝ)
    (y : Fin 3 → ℝ) :
    ((starCylinder p ε I).strat.label y).1 = 2 ↔ ∃ α : Fin p, ∃ r : ℝ, 0 < r ∧
      y 0 = r * Real.cos (2 * Real.pi * α / p) ∧ y 1 = r * Real.sin (2 * Real.pi * α / p) := by
  have e : ((starDisc p ε).strat.label ![y 0, y 1]).1 + 1 = 2 ↔
      ((starDisc p ε).strat.label ![y 0, y 1]).1 = 1 := by
    omega
  rw [starCylinder_label_fst, e, starDisc_label_fst_eq_one_iff]
  refine exists_congr fun α => exists_congr fun r => and_congr_right fun _ => ?_
  constructor
  · intro e
    exact ⟨by simpa using congrFun e 0, by simpa using congrFun e 1⟩
  · rintro ⟨e0, e1⟩
    ext i
    fin_cases i <;> simp [e0, e1]

/-- Value. Over the ray at the angle `2πα/p` the sheet carries the outward radial direction
followed by the upward direction when the sign `ε_{α+1}` (`ε α`) of the ray is `+`, and the
opposite orientation when it is `-`. -/
theorem starCylinder_orient_sheet (p : ℕ) (ε : Fin (p + 2) → ℤˣ) (I : Set ℝ) (α : Fin p) {r : ℝ}
    (hr : 0 < r) (t : ℝ) :
    (starCylinder p ε I).strat.orient
        ![r * Real.cos (2 * Real.pi * α / p), r * Real.sin (2 * Real.pi * α / p), t] =
      ((ε α.castSucc.castSucc : ℤ) : ℝ) • (ExteriorAlgebra.ι ℝ
        (![r * Real.cos (2 * Real.pi * α / p), r * Real.sin (2 * Real.pi * α / p), 0] :
          Fin 3 → ℝ) * ExteriorAlgebra.ι ℝ (Pi.single 2 1)) := by
  have h : Fin.init ![r * Real.cos (2 * Real.pi * α / p), r * Real.sin (2 * Real.pi * α / p), t] =
      r • ![Real.cos (2 * Real.pi * α / p), Real.sin (2 * Real.pi * α / p)] := by
    ext i
    fin_cases i <;> simp [Fin.init]
  have e' : StratifiedModel.snocZero 2
      (r • ![Real.cos (2 * Real.pi * α / p), Real.sin (2 * Real.pi * α / p)]) =
      ![r * Real.cos (2 * Real.pi * α / p), r * Real.sin (2 * Real.pi * α / p), 0] := by
    ext j
    fin_cases j <;> simp [StratifiedModel.snocZero]
  show ExteriorAlgebra.map (StratifiedModel.snocZero 2) ((starDisc p ε).strat.orient
    (Fin.init ![r * Real.cos (2 * Real.pi * α / p), r * Real.sin (2 * Real.pi * α / p), t])) *
      ExteriorAlgebra.ι ℝ (Pi.single (Fin.last 2) 1) = _
  rw [h, starDisc_orient_ray p ε α hr, map_smul, ExteriorAlgebra.map_apply_ι, e', smul_mul_assoc]
  rfl

/-- Value. With two rays, the sheet over the positive first axis carries the sign `ε_1` (`ε 0`)
and the sheet over the negative first axis the sign `ε_2` (`ε 1`). -/
theorem starCylinder_two_orient_sheet (ε : Fin (2 + 2) → ℤˣ) (I : Set ℝ) {r : ℝ} (hr : 0 < r)
    (t : ℝ) :
    (starCylinder 2 ε I).strat.orient ![r, 0, t] = ((ε 0 : ℤ) : ℝ) •
        (ExteriorAlgebra.ι ℝ (![r, 0, 0] : Fin 3 → ℝ) * ExteriorAlgebra.ι ℝ (Pi.single 2 1)) ∧
      (starCylinder 2 ε I).strat.orient ![-r, 0, t] = ((ε 1 : ℤ) : ℝ) •
        (ExteriorAlgebra.ι ℝ (![-r, 0, 0] : Fin 3 → ℝ) * ExteriorAlgebra.ι ℝ (Pi.single 2 1)) := by
  have h0 := starCylinder_orient_sheet 2 ε I 0 hr t
  have h1 := starCylinder_orient_sheet 2 ε I 1 hr t
  have e0 : 2 * Real.pi * ((0 : Fin 2) : ℕ) / ((2 : ℕ) : ℝ) = 0 := by
    simp
  have e1 : 2 * Real.pi * ((1 : Fin 2) : ℕ) / ((2 : ℕ) : ℝ) = Real.pi := by
    simp
  rw [e0, Real.cos_zero, Real.sin_zero, mul_one, mul_zero] at h0
  rw [e1, Real.cos_pi, Real.sin_pi, mul_neg_one, mul_zero] at h1
  exact ⟨h0, h1⟩

/-- Value. With three rays, the sheet over the ray at the angle `2π/3` carries the sign `ε_2`
(`ε 1`) and the sheet over the ray at the angle `4π/3` the sign `ε_3` (`ε 2`). -/
theorem starCylinder_three_orient_sheet (ε : Fin (3 + 2) → ℤˣ) (I : Set ℝ) {r : ℝ} (hr : 0 < r)
    (t : ℝ) :
    (starCylinder 3 ε I).strat.orient ![r * -(1 / 2), r * (√3 / 2), t] = ((ε 1 : ℤ) : ℝ) •
        (ExteriorAlgebra.ι ℝ (![r * -(1 / 2), r * (√3 / 2), 0] : Fin 3 → ℝ) *
          ExteriorAlgebra.ι ℝ (Pi.single 2 1)) ∧
      (starCylinder 3 ε I).strat.orient ![r * -(1 / 2), r * -(√3 / 2), t] = ((ε 2 : ℤ) : ℝ) •
        (ExteriorAlgebra.ι ℝ (![r * -(1 / 2), r * -(√3 / 2), 0] : Fin 3 → ℝ) *
          ExteriorAlgebra.ι ℝ (Pi.single 2 1)) := by
  have h1 := starCylinder_orient_sheet 3 ε I 1 hr t
  have h2 := starCylinder_orient_sheet 3 ε I 2 hr t
  have e1 : 2 * Real.pi * ((1 : Fin 3) : ℕ) / ((3 : ℕ) : ℝ) = Real.pi - Real.pi / 3 := by
    simp
    ring
  have e2 : 2 * Real.pi * ((2 : Fin 3) : ℕ) / ((3 : ℕ) : ℝ) = Real.pi / 3 + Real.pi := by
    simp
    ring
  rw [e1, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three] at h1
  rw [e2, Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_three, Real.sin_pi_div_three] at h2
  exact ⟨h1, h2⟩

end StarCylinderSanity

/-!
# Tests for filtrations with oriented strata

An orientation of a `0`-stratum is a sign for every point, and morphisms preserve the signs.
-/

namespace OrientedStrataSanity

open Set Topology Manifold
open scoped Manifold ContDiff

variable {H : ℕ → Type} [∀ j, TopologicalSpace (H j)]
  {I : ∀ j, ModelWithCorners ℝ (EuclideanSpace ℝ (Fin j)) (H j)} {X : Type*} [TopologicalSpace X]
  {m : ℕ}

/-- Example. The points of the `0`-stratum carry signs: with all of them reversed, and the rest as
before, the strata are others, and the identity is no morphism to them. -/
theorem exists_reversed_points (S : OrientedStrata I X m) (hS : (S.stratum 0).Nonempty) :
    ∃ S' : OrientedStrata I X m, S'.toFiltration = S.toFiltration ∧
      ¬ ∃ f : S.Hom S', f.toFun = id := by
  refine ⟨{ S with
    orientation := fun | 0 => (S.orientation 0).neg | j + 1 => S.orientation (j + 1) }, rfl, ?_⟩
  rintro ⟨f, hf⟩
  obtain ⟨x, hx⟩ := hS
  let b (y : S.stratum (0 : ℕ)) : Module.Basis (Fin 0) ℝ (TangentSpace (I 0) y) :=
    haveI : Subsingleton (EuclideanSpace ℝ (Fin 0)) := inferInstance
    Module.Basis.empty (EuclideanSpace ℝ (Fin 0))
  have key (y z : S.stratum (0 : ℕ)) (h : z = y) : ¬ ((b y).orientation =
      (S.orientation 0).toFun y ↔ (b z).orientation = -(S.orientation 0).toFun z) := fun h' => by
    subst h
    have hz : (b z).orientation = (S.orientation 0).toFun z :=
      ((b z).orientation_eq_or_eq_neg _).elim Eq.symm fun h => h'.2
        ((congrArg Neg.neg h).trans (neg_neg (b z).orientation)).symm
    exact Module.Ray.ne_neg_self _ (hz.symm.trans (h'.1 hz))
  exact key ⟨x, hx⟩ _ (Subtype.ext (congrFun hf x))
    (f.isPreservedBy 0 ⟨x, hx⟩ (b _) (b _) fun i => i.elim0)

end OrientedStrataSanity

/-!
# Tests for the morphisms of stratified manifolds

A morphism is smooth on each stratum and keeps its orientation. The first tests are the example
that the source gives right after its definition: from the two-sphere with one stratum, the map to
one point `p` of the open stratum of any other stratified manifold is a morphism, so a stratum may
be flattened. The others say what is excluded: the identity is no morphism once the orientation of
one stratum is reversed, and a morphism of manifolds with boundary keeps the boundary.
-/

namespace ComplementaryLemmas.StratifiedMorphismSanity

open Set Topology Manifold TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

section

variable {H : ℕ → Type} [∀ j, TopologicalSpace (H j)]
  {I : ∀ j, ModelWithCorners ℝ (EuclideanSpace ℝ (Fin j)) (H j)} {X X' : Type*} {m m' : ℕ}

/-- In a filtered space all of which is the `m`-stratum, the other strata are empty. -/
theorem stratum_eq_empty {F : Filtration X m} (hF : ∀ x, x ∈ F.stratum m) {j : ℤ} (hj : j ≠ m) :
    F.stratum j = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx => ?_
  rcases lt_or_gt_of_ne hj with h | h
  · exact (hF x).2 (F.monotone (by omega) hx.1)
  · exact hx.2 (F.monotone (by omega) (hF x).1)

variable [TopologicalSpace X] [TopologicalSpace X']

/-- Example. If all of `Σ` is one open stratum of positive dimension, the map that sends all of `Σ`
to one point `p` of the open stratum of `Σ'` is a morphism: where a differential is not invertible,
no orientations are compared. -/
theorem exists_hom_const {S : OrientedStrata I X m} {S' : OrientedStrata I X' m'} (hm : 0 < m)
    (hS : ∀ x, x ∈ S.stratum m) {p : X'} (hp : p ∈ S'.stratum m) :
    ∃ f : S.Hom S', f.toFun = fun _ => p := by
  have he {j : ℕ} (hj : j ≠ m) : IsEmpty (S.stratum j) :=
    isEmpty_coe_sort.2 (stratum_eq_empty hS (by exact_mod_cast hj))
  have hmaps (j : ℕ) : MapsTo (fun _ : X => p) (S.stratum j) (S'.stratum j) := fun x hx => by
    by_cases hj : j = m
    · exact hj ▸ hp
    · exact ((he hj).false ⟨x, hx⟩).elim
  have hc (j : ℕ) (hj : j = m) : (hmaps j).restrict = fun _ => ⟨p, hj ▸ hp⟩ := rfl
  refine ⟨⟨fun _ => p, continuous_const, hmaps, fun j => ?_, fun j x b b' hb => ?_⟩, rfl⟩
  · by_cases hj : j = m
    · rw [hc j hj]
      exact contMDiff_const
    · exact fun x => ((he hj).false x).elim
  · by_cases hj : j = m
    · refine absurd ((hb ⟨0, hj ▸ hm⟩).trans ?_) (b'.ne_zero _)
      have h0 : mfderiv (I j) (I j) (hmaps j).restrict x = 0 := by
        rw [hc j hj]
        exact mfderiv_const
      exact congrArg (fun L : EuclideanSpace ℝ (Fin j) →L[ℝ] EuclideanSpace ℝ (Fin j) =>
        L (b ⟨0, hj ▸ hm⟩)) h0
    · exact ((he hj).false x).elim

/-- Non-example. With the orientation of one non-empty stratum reversed, the strata are others: the
identity, whose differentials are invertible, is no morphism to them. -/
theorem not_hom_id_reversed (S : OrientedStrata I X m) {j : ℕ} (hj : (S.stratum j).Nonempty) :
    ¬ ∃ f : S.Hom { S with
      orientation := fun k => if k = j then (S.orientation k).neg else S.orientation k },
      f.toFun = id := by
  rintro ⟨⟨f, hc, hm, hs, hp⟩, rfl⟩
  obtain ⟨x, hx⟩ := hj
  obtain ⟨U, hU, v, -, s, h⟩ := (S.orientation j).exists_frame ⟨x, hx⟩
  obtain ⟨b, -, -⟩ := h _ (mem_of_mem_nhds hU)
  have h1 := hp j ⟨x, hx⟩ b b fun i => by
    have : mfderiv (I j) (I j) (hm j).restrict ⟨x, hx⟩ = ContinuousLinearMap.id ℝ _ := mfderiv_id
    exact (congrArg (fun L : EuclideanSpace ℝ (Fin j) →L[ℝ] EuclideanSpace ℝ (Fin j) => L (b i))
      this).symm
  simp only [if_true] at h1
  rcases b.orientation_eq_or_eq_neg ((S.orientation j).toFun ⟨x, hx⟩) with h2 | h2
  · exact Module.Ray.ne_neg_self _ (h2.trans (h1.1 h2.symm))
  · exact Module.Ray.ne_neg_self _
      ((h1.2 ((neg_neg b.orientation).symm.trans (congrArg Neg.neg h2.symm))).trans h2)

end

section Boundary

variable {n n' : ℕ} {M M' : Type*} [TopologicalSpace M] [ChartedSpace (HalfSpaceModel n) M]
  [TopologicalSpace M'] [ChartedSpace (HalfSpaceModel n') M']
  {S : StratifiedManifoldWithBoundary n M} {S' : StratifiedManifoldWithBoundary n' M'}

/-- Property. A morphism of stratified manifolds with boundary sends `∂M` into `∂M'`. -/
theorem mapsTo_boundary (f : S.Hom S') :
    MapsTo f.toFun ((halfSpaceModel n).boundary M) ((halfSpaceModel n').boundary M') :=
  fun y hy => f.boundaryHom_apply ⟨y, hy⟩ ▸ (f.boundaryHom.toFun ⟨y, hy⟩).2

/-- Example. If `M` is one open stratum of positive dimension and has no boundary, as an open
half-line, the map that sends all of `M` to one point of the open stratum of `M'` is a morphism. -/
theorem exists_hom_const_of_boundary_eq_empty (hn : 0 < n) (hS : ∀ x, x ∈ S.stratum n)
    (hM : (halfSpaceModel n).boundary M = ∅) {p : M'} (hp : p ∈ S'.stratum n) :
    ∃ f : S.Hom S', f.toFun = fun _ => p := by
  have he : IsEmpty ((halfSpaceModel n).boundary M) := isEmpty_coe_sort.2 hM
  obtain ⟨f, hf⟩ := exists_hom_const (S := S.toOrientedStrata) (S' := S'.toOrientedStrata) hn hS hp
  exact ⟨⟨f, ⟨he.elim, continuous_of_const fun x => he.elim x, fun j x => he.elim x,
    fun j x => he.elim x.1, fun j x => he.elim x.1⟩, he.elim⟩, hf⟩

/-- Non-example. If `M` has a boundary, the map to a point of the interior of `M'` is no morphism
of manifolds with boundary. -/
theorem not_hom_const_of_mem_interior (hM : ((halfSpaceModel n).boundary M).Nonempty) {p : M'}
    (hp : p ∈ (halfSpaceModel n').interior M') : ¬ ∃ f : S.Hom S', f.toFun = fun _ => p := by
  rintro ⟨f, hf⟩
  obtain ⟨y, hy⟩ := hM
  have := mapsTo_boundary f hy
  rw [hf] at this
  exact (halfSpaceModel n').disjoint_interior_boundary.le_bot ⟨hp, this⟩

end Boundary

/-- The two-sphere. -/
abbrev S2 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- The filtration `F_2 = S² ⊇ ∅` of the two-sphere. -/
def sphereFiltration : Filtration S2 2 where
  set j := if j < 2 then ∅ else univ
  monotone a b hab := by
    dsimp only
    split_ifs <;> first | exact empty_subset _ | exact subset_univ _ | exact subset_rfl | omega
  set_neg_one := if_pos (by norm_num)
  set_top := if_neg (by norm_num)

theorem mem_sphereFiltration (x : S2) {j : ℤ} : x ∈ sphereFiltration.stratum j ↔ j = 2 := by
  simp only [Filtration.stratum, sphereFiltration]
  split_ifs <;> simp <;> omega

/-- The open stratum of the two-sphere. -/
def sphereOpen : Opens S2 := ⟨sphereFiltration.stratum (2 : ℕ), by
  rw [show sphereFiltration.stratum (2 : ℕ) = univ from
    eq_univ_of_forall fun x => (mem_sphereFiltration x).2 rfl]
  exact isOpen_univ⟩

theorem isEmpty_sphereFiltration {j : ℕ} (hj : j ≠ 2) : IsEmpty (sphereFiltration.stratum j) :=
  ⟨fun x => hj (by exact_mod_cast (mem_sphereFiltration x.1).1 x.2)⟩

/-- The charts of the strata of the two-sphere. -/
@[instance_reducible]
def sphereCharts : ∀ j : ℕ, ChartedSpace (EuclideanSpace ℝ (Fin j)) (sphereFiltration.stratum j)
  | 0 => haveI := isEmpty_sphereFiltration (j := 0) (by omega); ChartedSpace.empty _ _
  | 1 => haveI := isEmpty_sphereFiltration (j := 1) (by omega); ChartedSpace.empty _ _
  | 2 => inferInstanceAs (ChartedSpace (EuclideanSpace ℝ (Fin 2)) sphereOpen)
  | j + 3 => haveI := isEmpty_sphereFiltration (j := j + 3) (by omega); ChartedSpace.empty _ _

theorem sphereIsManifold : ∀ j : ℕ, letI := sphereCharts j
    IsManifold (𝓡 j) ∞ (sphereFiltration.stratum j)
  | 0 => letI := sphereCharts 0; haveI := isEmpty_sphereFiltration (j := 0) (by omega)
    IsManifold.empty ∞
  | 1 => letI := sphereCharts 1; haveI := isEmpty_sphereFiltration (j := 1) (by omega)
    IsManifold.empty ∞
  | 2 => inferInstanceAs (IsManifold (𝓡 2) ∞ sphereOpen)
  | j + 3 => letI := sphereCharts (j + 3); haveI := isEmpty_sphereFiltration (j := j + 3) (by omega)
    IsManifold.empty ∞

/-- The sphere oriented as the boundary of the ball. -/
def sphereOrientation : ∀ j : ℕ, letI := sphereCharts j; haveI := sphereIsManifold j
    TangentOrientation (𝓡 j) (sphereFiltration.stratum j) j
  | 0 => letI := sphereCharts 0; haveI := sphereIsManifold 0
    haveI := isEmpty_sphereFiltration (j := 0) (by omega)
    ⟨fun x => isEmptyElim x, fun x => isEmptyElim x⟩
  | 1 => letI := sphereCharts 1; haveI := sphereIsManifold 1
    haveI := isEmpty_sphereFiltration (j := 1) (by omega)
    ⟨fun x => isEmptyElim x, fun x => isEmptyElim x⟩
  | 2 => letI := sphereCharts 2; haveI := sphereIsManifold 2
    (QT.Witnesses.Topology.ThreeManifold.NonSemisimple.DecoratedSurface.sphereOrientation.pullback
      (isLocalDiffeomorph_subtype_val sphereOpen) : TangentOrientation (𝓡 2) sphereOpen 2)
  | j + 3 => letI := sphereCharts (j + 3); haveI := sphereIsManifold (j + 3)
    haveI := isEmpty_sphereFiltration (j := j + 3) (by omega)
    ⟨fun x => isEmptyElim x, fun x => isEmptyElim x⟩

/-- The two-sphere with one stratum. -/
def sphereStrata :
    OrientedStrata (H := fun j => EuclideanSpace ℝ (Fin j)) (fun j => 𝓡 j) S2 2 where
  toFiltration := sphereFiltration
  chartedSpace := sphereCharts
  isManifold := sphereIsManifold
  orientation := sphereOrientation

/-- Example (CMS, p. 8). For every stratified manifold `Σ'` and every point `p` of its `2`-stratum,
the map from the two-sphere with one stratum to `p` is a morphism. -/
theorem exists_hom_sphere_const {X' : Type*} [TopologicalSpace X'] {m' : ℕ}
    {S' : OrientedStrata (H := fun j => EuclideanSpace ℝ (Fin j)) (fun j => 𝓡 j) X' m'} {p : X'}
    (hp : p ∈ S'.stratum 2) : ∃ f : sphereStrata.Hom S', f.toFun = fun _ => p :=
  exists_hom_const two_pos (fun x => (mem_sphereFiltration x).2 rfl) hp

end

end ComplementaryLemmas.StratifiedMorphismSanity

/-!
# Examples of stratified manifolds

The real line with the origin as a point defect is a stratified manifold, and the closed half-line
with one stratum is a stratified manifold with boundary. The strata of the boundary of `M` are the
parts of the strata of `M` on the boundary, one dimension lower, so no stratum of dimension `0`
reaches the boundary.
-/

namespace ComplementaryLemmas.StratifiedExampleSanity

open Set Topology Manifold TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

section OneChart

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M]

/-- With one chart for all points, a basis `B` of the model orients `M` by the constant frame. -/
def constOrientation [ChartedSpace H M] [IsManifold I 1 M]
    (hc : ∀ x y : M, chartAt H x = chartAt H y) {m : ℕ} (B : Module.Basis (Fin m) ℝ E) :
    TangentOrientation I M m where
  toFun _ := B.orientation
  exists_frame _ := ⟨univ, Filter.univ_mem, fun i x => ⟨x, B i⟩, fun i => by
    refine (continuous_iff_continuousAt.2 fun x₀ => (FiberBundle.continuousAt_totalSpace E _).2
      ⟨continuousAt_id, (continuousAt_const (y := B i)).congr
        (Filter.Eventually.of_forall fun x => ?_)⟩).continuousOn
    show B i = fderivWithin ℝ ((chartAt H x₀).extend I ∘ ((chartAt H x).extend I).symm) (range I)
      ((chartAt H x).extend I x) (B i)
    rw [hc x₀ x]
    exact (tangentCoordChange_self (I := I) (mem_extChartAt_source x)).symm,
    true, fun _ _ => ⟨B, fun _ => ⟨rfl, rfl⟩, iff_of_true rfl rfl⟩⟩

/-- An open embedding into the model makes `M` a manifold with one chart. -/
theorem isManifold_singleton [Nonempty M] {f : M → H} (hf : IsOpenEmbedding f) :
    letI := hf.singletonChartedSpace; IsManifold I ∞ M :=
  letI := hf.singletonChartedSpace
  haveI := hf.singleton_hasGroupoid (contDiffGroupoid ∞ I)
  IsManifold.mk' I ∞ M

end OneChart

/-- The chart of a one-point space on `ℝ⁰`. -/
theorem isOpenEmbedding_unique (A : Type*) [TopologicalSpace A] [Unique A] :
    IsOpenEmbedding (fun _ : A => (0 : EuclideanSpace ℝ (Fin 0))) :=
  letI : Unique (EuclideanSpace ℝ (Fin 0)) := ⟨⟨0⟩, fun _ => Subsingleton.elim _ _⟩
  (Homeomorph.homeomorphOfUnique A (EuclideanSpace ℝ (Fin 0))).isOpenEmbedding

/-- The filtration sets `F_0 = {0} ⊆ F_1 = ℝ`. -/
def lineSet (j : ℤ) : Set ℝ := if j < 0 then ∅ else if j = 0 then {0} else univ

/-- The filtration `∅ ⊆ {0} ⊆ ℝ` of the real line. -/
def lineFiltration : Filtration ℝ 1 where
  set := lineSet
  monotone a b hab := by
    simp only [lineSet]
    split_ifs <;> first | exact empty_subset _ | exact subset_univ _ | exact subset_rfl |
      (exfalso; omega)
  set_neg_one := by simp [lineSet]
  set_top := by simp [lineSet]

theorem lineFiltration_stratum (j : ℤ) :
    lineFiltration.stratum j = if j = 0 then {0} else if j = 1 then {0}ᶜ else ∅ := by
  simp only [Filtration.stratum, lineFiltration, lineSet]
  split_ifs <;> first | omega | simp [compl_eq_univ_sdiff]

theorem lineFiltration_stratum_zero : lineFiltration.stratum ((0 : ℕ) : ℤ) = {0} := by
  rw [lineFiltration_stratum]; simp

theorem lineFiltration_stratum_one : lineFiltration.stratum ((1 : ℕ) : ℤ) = {0}ᶜ := by
  rw [lineFiltration_stratum]; simp

theorem lineFiltration_stratum_add_two (j : ℕ) :
    lineFiltration.stratum ((j + 2 : ℕ) : ℤ) = ∅ := by
  rw [lineFiltration_stratum]; simp only [if_neg (by omega : ((j + 2 : ℕ) : ℤ) ≠ 0),
    if_neg (by omega : ((j + 2 : ℕ) : ℤ) ≠ 1)]

local instance : Unique (lineFiltration.stratum ((0 : ℕ) : ℤ)) where
  default := ⟨0, by rw [lineFiltration_stratum_zero]; rfl⟩
  uniq x := Subtype.ext ((Set.ext_iff.1 lineFiltration_stratum_zero x.1).1 x.2)

local instance (j : ℕ) : IsEmpty (lineFiltration.stratum ((j + 2 : ℕ) : ℤ)) :=
  ⟨fun x => (Set.ext_iff.1 (lineFiltration_stratum_add_two j) x.1).1 x.2⟩

local instance : Nonempty (lineFiltration.stratum ((1 : ℕ) : ℤ)) :=
  ⟨⟨1, by rw [lineFiltration_stratum_one]; exact one_ne_zero⟩⟩

/-- `ℝ ≃ₜ ℝ¹`. -/
def toE1 : ℝ ≃ₜ EuclideanSpace ℝ (Fin 1) :=
  ((ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.trans
    (EuclideanSpace.equiv (Fin 1) ℝ).symm).toHomeomorph

theorem isOpenEmbedding_lineOne :
    IsOpenEmbedding (fun x : lineFiltration.stratum ((1 : ℕ) : ℤ) => toE1 x.1) :=
  toE1.isOpenEmbedding.comp (IsOpen.isOpenEmbedding_subtypeVal (by
    rw [lineFiltration_stratum_one]; exact isOpen_compl_singleton))

/-- The charts of the strata: one global chart each. -/
@[instance_reducible]
def lineCharts : ∀ j : ℕ, ChartedSpace (EuclideanSpace ℝ (Fin j)) (lineFiltration.stratum j)
  | 0 => (isOpenEmbedding_unique _).singletonChartedSpace
  | 1 => isOpenEmbedding_lineOne.singletonChartedSpace
  | _ + 2 => ChartedSpace.empty _ _

theorem lineIsManifold : ∀ j : ℕ, letI := lineCharts j
    IsManifold (𝓡 j) ∞ (lineFiltration.stratum j)
  | 0 => isManifold_singleton (isOpenEmbedding_unique _)
  | 1 => isManifold_singleton isOpenEmbedding_lineOne
  | j + 2 => letI := lineCharts (j + 2); IsManifold.empty ∞

/-- The origin oriented `+`, the two half-lines oriented as `ℝ`. -/
def lineOrientation : ∀ j : ℕ, letI := lineCharts j; haveI := lineIsManifold j
    TangentOrientation (𝓡 j) (lineFiltration.stratum j) j
  | 0 => letI := lineCharts 0; haveI := lineIsManifold 0
    constOrientation (fun _ _ => rfl) (Module.Basis.empty _)
  | 1 => letI := lineCharts 1; haveI := lineIsManifold 1
    constOrientation (fun _ _ => rfl) (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis
  | j + 2 => letI := lineCharts (j + 2); haveI := lineIsManifold (j + 2)
    ⟨fun x => isEmptyElim x, fun x => isEmptyElim x⟩

theorem connectedComponentIn_compl_zero_of_pos {x : ℝ} (hx : 0 < x) :
    connectedComponentIn ({0}ᶜ : Set ℝ) x = Ioi 0 := by
  refine Subset.antisymm (fun y hy => ?_) (isPreconnected_Ioi.subset_connectedComponentIn hx
    fun z (hz : 0 < z) => hz.ne')
  by_contra hy0
  have hc := isPreconnected_iff_ordConnected.1 (isPreconnected_connectedComponentIn
    (F := ({0}ᶜ : Set ℝ)) (x := x))
  have h0 : (0 : ℝ) ∈ connectedComponentIn ({0}ᶜ : Set ℝ) x :=
    hc.out hy (mem_connectedComponentIn (by simpa using hx.ne')) ⟨not_lt.1 hy0, hx.le⟩
  exact connectedComponentIn_subset _ _ h0 rfl

theorem connectedComponentIn_compl_zero_of_neg {x : ℝ} (hx : x < 0) :
    connectedComponentIn ({0}ᶜ : Set ℝ) x = Iio 0 := by
  refine Subset.antisymm (fun y hy => ?_) (isPreconnected_Iio.subset_connectedComponentIn hx
    fun z (hz : z < 0) => hz.ne)
  by_contra hy0
  have hc := isPreconnected_iff_ordConnected.1 (isPreconnected_connectedComponentIn
    (F := ({0}ᶜ : Set ℝ)) (x := x))
  have h0 : (0 : ℝ) ∈ connectedComponentIn ({0}ᶜ : Set ℝ) x :=
    hc.out (mem_connectedComponentIn (by simpa using hx.ne)) hy ⟨hx.le, not_lt.1 hy0⟩
  exact connectedComponentIn_subset _ _ h0 rfl

theorem lineFiltration_strata_subset :
    lineFiltration.strata ⊆ {{0}, Ioi 0, Iio 0} := by
  rintro S ⟨j, x, hx, rfl⟩
  rw [lineFiltration_stratum] at hx ⊢
  split_ifs at hx ⊢ with h0 h1
  · rw [mem_singleton_iff.1 hx]
    refine Or.inl (Subset.antisymm (connectedComponentIn_subset _ _) ?_)
    exact singleton_subset_iff.2 (mem_connectedComponentIn rfl)
  · rcases lt_or_gt_of_ne (show x ≠ 0 from hx) with h | h
    · exact Or.inr (Or.inr (connectedComponentIn_compl_zero_of_neg h))
    · exact Or.inr (Or.inl (connectedComponentIn_compl_zero_of_pos h))
  · exact absurd hx (notMem_empty x)

theorem lineFiltration_isFrontierFinite : lineFiltration.IsFrontierFinite := by
  refine ⟨fun S hS T hT hne => ?_, ((Set.finite_singleton _).insert _ |>.insert _).subset
    lineFiltration_strata_subset⟩
  obtain ⟨y, hyS, hyT⟩ := hne
  have hS' := lineFiltration_strata_subset hS
  have hT' := lineFiltration_strata_subset hT
  simp only [mem_insert_iff, mem_singleton_iff] at hS' hT'
  rcases hS' with rfl | rfl | rfl <;> rcases hT' with rfl | rfl | rfl <;>
    simp only [closure_singleton, closure_Ioi, closure_Iio, mem_singleton_iff, mem_Ioi,
      mem_Iio, mem_Ici, mem_Iic] at hyS hyT ⊢ <;>
    first
    | exact subset_rfl
    | (intro z hz; simp only [mem_singleton_iff, mem_Ioi, mem_Iio, mem_Ici, mem_Iic] at hz ⊢;
        linarith)

/-- `ℝ` as a topological `1`-manifold (the chart `ℝ ≃ₜ ℝ¹`). -/
@[instance_reducible]
def lineChartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin 1)) ℝ :=
  toE1.isOpenEmbedding.singletonChartedSpace

attribute [local instance] lineChartedSpace

/-- The real line with the origin as a point defect: the strata are the origin, with the sign `+`,
and the two open half-lines, oriented as the line. -/
def lineStratified : StratifiedManifold 1 ℝ where
  toFiltration := lineFiltration
  chartedSpace := lineCharts
  isManifold := lineIsManifold
  orientation := lineOrientation
  isFrontierFinite := lineFiltration_isFrontierFinite

/-- Example. The strata of the real line with a point defect are the origin and its complement. -/
theorem lineStratified_stratum :
    lineStratified.stratum 0 = {0} ∧ lineStratified.stratum 1 = {0}ᶜ :=
  ⟨lineFiltration_stratum_zero, lineFiltration_stratum_one⟩

/-- The half-line charted on its own model `HalfSpaceModel 1`. -/
@[instance_reducible]
def halfLineChartedSpace : ChartedSpace (HalfSpaceModel 1) (EuclideanHalfSpace 1) :=
  chartedSpaceSelf (EuclideanHalfSpace 1)

attribute [local instance] halfLineChartedSpace

/-- The origin of the half-line. -/
def hlZero : EuclideanHalfSpace 1 := ⟨0, le_rfl⟩

/-- The point `1` of the half-line. -/
def hlOne : EuclideanHalfSpace 1 := ⟨EuclideanSpace.single 0 1, by simp⟩

theorem hl_mem_interior (x : EuclideanHalfSpace 1) :
    x ∈ (halfSpaceModel 1).interior (EuclideanHalfSpace 1) ↔ 0 < x.val 0 := by
  show (𝓡∂ 1) x ∈ interior (range (𝓡∂ 1)) ↔ _
  rw [interior_range_modelWithCornersEuclideanHalfSpace]
  rfl

theorem hl_mem_boundary (x : EuclideanHalfSpace 1) :
    x ∈ (halfSpaceModel 1).boundary (EuclideanHalfSpace 1) ↔ x = hlZero := by
  rw [← ModelWithCorners.compl_interior, mem_compl_iff, hl_mem_interior]
  refine ⟨fun h => Subtype.ext ?_, fun h => h ▸ lt_irrefl 0⟩
  have h0 : x.val 0 = 0 := le_antisymm (not_lt.1 h) x.2
  ext i
  fin_cases i
  exact h0

local instance : Unique ((halfSpaceModel 1).boundary (EuclideanHalfSpace 1)) where
  default := ⟨hlZero, (hl_mem_boundary _).2 rfl⟩
  uniq x := Subtype.ext ((hl_mem_boundary _).1 x.2)

/-- The filtration sets `F_0 = ∅ ⊆ F_1 = [0, ∞)`. -/
def hlSet (j : ℤ) : Set (EuclideanHalfSpace 1) := if j < 1 then ∅ else univ

/-- The trivial filtration of the half-line: a single `1`-stratum. -/
def hlFiltration : Filtration (EuclideanHalfSpace 1) 1 where
  set := hlSet
  monotone a b hab := by
    simp only [hlSet]
    split_ifs <;> first | exact empty_subset _ | exact subset_univ _ | exact subset_rfl |
      (exfalso; omega)
  set_neg_one := by simp [hlSet]
  set_top := by simp [hlSet]

theorem hlFiltration_stratum (j : ℤ) : hlFiltration.stratum j = if j = 1 then univ else ∅ := by
  simp only [Filtration.stratum, hlFiltration, hlSet]
  split_ifs <;> first | omega | simp

theorem mem_hlFiltration_stratum_one (x : EuclideanHalfSpace 1) :
    x ∈ hlFiltration.stratum ((1 : ℕ) : ℤ) := by
  rw [hlFiltration_stratum]; simp

local instance : IsEmpty (hlFiltration.stratum ((0 : ℕ) : ℤ)) :=
  ⟨fun x => by simpa using (Set.ext_iff.1 (hlFiltration_stratum _) x.1).1 x.2⟩

local instance (j : ℕ) : IsEmpty (hlFiltration.stratum ((j + 2 : ℕ) : ℤ)) :=
  ⟨fun x => by
    have := (Set.ext_iff.1 (hlFiltration_stratum _) x.1).1 x.2
    rw [if_neg (by omega)] at this
    exact this⟩

local instance : Nonempty (hlFiltration.stratum ((1 : ℕ) : ℤ)) :=
  ⟨⟨hlZero, mem_hlFiltration_stratum_one _⟩⟩

theorem isOpenEmbedding_hlOne :
    IsOpenEmbedding (fun x : hlFiltration.stratum ((1 : ℕ) : ℤ) => (x.1 : HalfSpaceModel 1)) :=
  IsOpen.isOpenEmbedding_subtypeVal (by rw [hlFiltration_stratum]; simp)

/-- The charts of the strata: the `1`-stratum charted by its inclusion. -/
@[instance_reducible]
def hlCharts : ∀ j : ℕ, ChartedSpace (HalfSpaceModel j) (hlFiltration.stratum j)
  | 0 => ChartedSpace.empty _ _
  | 1 => isOpenEmbedding_hlOne.singletonChartedSpace
  | _ + 2 => ChartedSpace.empty _ _

theorem hlIsManifold : ∀ j : ℕ, letI := hlCharts j
    IsManifold (halfSpaceModel j) ∞ (hlFiltration.stratum j)
  | 0 => letI := hlCharts 0; IsManifold.empty ∞
  | 1 => isManifold_singleton (I := halfSpaceModel 1) isOpenEmbedding_hlOne
  | j + 2 => letI := hlCharts (j + 2); IsManifold.empty ∞

/-- The half-line oriented as `ℝ`. -/
def hlOrientation : ∀ j : ℕ, letI := hlCharts j; haveI := hlIsManifold j
    TangentOrientation (halfSpaceModel j) (hlFiltration.stratum j) j
  | 0 => letI := hlCharts 0; haveI := hlIsManifold 0
    ⟨fun x => isEmptyElim x, fun x => isEmptyElim x⟩
  | 1 => letI := hlCharts 1; haveI := hlIsManifold 1
    constOrientation (fun _ _ => rfl) (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis
  | j + 2 => letI := hlCharts (j + 2); haveI := hlIsManifold (j + 2)
    ⟨fun x => isEmptyElim x, fun x => isEmptyElim x⟩

/-- The boundary point's filtration: `∂M ∩ F_{j+1}`. -/
def bdFiltration : Filtration ((halfSpaceModel 1).boundary (EuclideanHalfSpace 1)) (1 - 1) where
  set j := Subtype.val ⁻¹' hlSet (j + 1)
  monotone a b hab := preimage_mono (hlFiltration.monotone (by omega : a + 1 ≤ b + 1))
  set_neg_one := by simp [hlSet]
  set_top := by simp [hlSet]

theorem bdFiltration_stratum (j : ℤ) : bdFiltration.stratum j = if j = 0 then univ else ∅ := by
  simp only [Filtration.stratum, bdFiltration, hlSet]
  split_ifs <;> first | omega | simp

local instance : Unique (bdFiltration.stratum ((0 : ℕ) : ℤ)) where
  default := ⟨default, by rw [bdFiltration_stratum]; simp⟩
  uniq _ := Subtype.ext (Subsingleton.elim _ _)

local instance (j : ℕ) : IsEmpty (bdFiltration.stratum ((j + 1 : ℕ) : ℤ)) :=
  ⟨fun x => by
    have := (Set.ext_iff.1 (bdFiltration_stratum _) x.1).1 x.2
    rw [if_neg (by omega)] at this
    exact this⟩

/-- The charts of the boundary's strata. -/
@[instance_reducible]
def bdCharts : ∀ j : ℕ, ChartedSpace (EuclideanSpace ℝ (Fin j)) (bdFiltration.stratum j)
  | 0 => (isOpenEmbedding_unique _).singletonChartedSpace
  | _ + 1 => ChartedSpace.empty _ _

theorem bdIsManifold : ∀ j : ℕ, letI := bdCharts j
    IsManifold (𝓡 j) ∞ (bdFiltration.stratum j)
  | 0 => isManifold_singleton (isOpenEmbedding_unique _)
  | j + 1 => letI := bdCharts (j + 1); IsManifold.empty ∞

/-- The boundary point, with the sign `-`. -/
def bdOrientation : ∀ j : ℕ, letI := bdCharts j; haveI := bdIsManifold j
    TangentOrientation (𝓡 j) (bdFiltration.stratum j) j
  | 0 => letI := bdCharts 0; haveI := bdIsManifold 0
    (constOrientation (fun _ _ => rfl) (Module.Basis.empty _)).neg
  | j + 1 => letI := bdCharts (j + 1); haveI := bdIsManifold (j + 1)
    ⟨fun x => isEmptyElim x, fun x => isEmptyElim x⟩

/-- The stratified boundary `∂[0, ∞) = -{0}`. -/
def bdStrata : OrientedStrata (H := fun j => EuclideanSpace ℝ (Fin j)) (fun j => 𝓡 j)
    ((halfSpaceModel 1).boundary (EuclideanHalfSpace 1)) (1 - 1) where
  toFiltration := bdFiltration
  chartedSpace := bdCharts
  isManifold := bdIsManifold
  orientation := bdOrientation

theorem hl_meets_interior : ∀ S ∈ hlFiltration.strata,
    (S ∩ (halfSpaceModel 1).interior (EuclideanHalfSpace 1)).Nonempty := by
  rintro S ⟨j, x, hx, rfl⟩
  rw [hlFiltration_stratum] at hx ⊢
  split_ifs at hx ⊢
  · rw [connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ, univ_inter]
    exact ⟨hlOne, (hl_mem_interior _).2 (by simp [hlOne])⟩
  · exact absurd hx (notMem_empty x)

theorem hl_interior_preconnected :
    PreconnectedSpace ((halfSpaceModel 1).interior (EuclideanHalfSpace 1)) := by
  rw [← isPreconnected_iff_preconnectedSpace]
  refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
  have : Subtype.val '' (halfSpaceModel 1).interior (EuclideanHalfSpace 1) =
      {y : EuclideanSpace ℝ (Fin 1) | 0 < y 0} := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (hl_mem_interior x).1 hx
    · intro hy
      exact ⟨⟨y, le_of_lt hy⟩, (hl_mem_interior _).2 hy, rfl⟩
  exact this ▸ (convex_halfSpace_gt (f := fun y : EuclideanSpace ℝ (Fin 1) => y 0)
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0).isPreconnected

theorem hl_interior_isFrontierFinite :
    (hlFiltration.restrict ((halfSpaceModel 1).interior (EuclideanHalfSpace 1))).IsFrontierFinite :=
  by
  have := hl_interior_preconnected
  have hsub : (hlFiltration.restrict
      ((halfSpaceModel 1).interior (EuclideanHalfSpace 1))).strata ⊆ {univ} := by
    rintro S ⟨j, x, hx, rfl⟩
    have hst : (hlFiltration.restrict
        ((halfSpaceModel 1).interior (EuclideanHalfSpace 1))).stratum j =
        Subtype.val ⁻¹' hlFiltration.stratum j := rfl
    rw [hst, hlFiltration_stratum] at hx ⊢
    split_ifs at hx ⊢
    · rw [preimage_univ, connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]
      rfl
    · simp at hx
  refine ⟨fun S hS T hT _ => ?_, (finite_singleton _).subset hsub⟩
  rw [mem_singleton_iff.1 (hsub hS), mem_singleton_iff.1 (hsub hT), closure_univ]

/-- The closed half-line with one stratum, oriented as the line. Its boundary is the point `0` with
the sign `-`. -/
def halfLine : StratifiedManifoldWithBoundary 1 (EuclideanHalfSpace 1) where
  toFiltration := hlFiltration
  chartedSpace := hlCharts
  isManifold := hlIsManifold
  orientation := hlOrientation
  boundary_stratum j := by
    rcases j with _ | _ | j
    · ext x
      exact ⟨fun ⟨p, _, _⟩ => isEmptyElim p, fun ⟨h, _⟩ =>
        isEmptyElim (⟨x, h⟩ : hlFiltration.stratum ((0 : ℕ) : ℤ))⟩
    · ext x
      exact ⟨fun ⟨p, hp, hpx⟩ => hpx ▸ ⟨p.2, hp⟩, fun ⟨h, hb⟩ => ⟨⟨x, h⟩, hb, rfl⟩⟩
    · ext x
      exact ⟨fun ⟨p, _, _⟩ => isEmptyElim p, fun ⟨h, _⟩ =>
        isEmptyElim (⟨x, h⟩ : hlFiltration.stratum ((j + 2 : ℕ) : ℤ))⟩
  meets_interior := hl_meets_interior
  interior_isFrontierFinite := hl_interior_isFrontierFinite
  boundaryCharts := (isOpenEmbedding_unique _).singletonChartedSpace
  boundary := bdStrata
  boundary_isFrontierFinite :=
    ⟨fun _ _ _ _ ⟨x, _, hxT⟩ y _ => Subsingleton.elim x y ▸ hxT, Set.toFinite _⟩
  boundary_set _ := rfl
  boundary_incl j := by
    rcases j with _ | j
    · let _ : ChartedSpace (HalfSpaceModel (0 + 1)) (hlFiltration.stratum ((0 + 1 : ℕ) : ℤ)) :=
        hlCharts 1
      have _ : IsManifold (halfSpaceModel (0 + 1)) ∞ (hlFiltration.stratum ((0 + 1 : ℕ) : ℤ)) :=
        hlIsManifold 1
      let _ : ChartedSpace (EuclideanSpace ℝ (Fin 0)) (bdStrata.stratum ((0 : ℕ) : ℤ)) := bdCharts 0
      have _ : IsManifold (𝓡 0) ∞ (bdStrata.stratum ((0 : ℕ) : ℤ)) := bdIsManifold 0
      have _ : Subsingleton (bdStrata.stratum ((0 : ℕ) : ℤ)) :=
        inferInstanceAs (Subsingleton (bdFiltration.stratum ((0 : ℕ) : ℤ)))
      let ι : bdStrata.stratum ((0 : ℕ) : ℤ) → hlFiltration.stratum ((0 + 1 : ℕ) : ℤ) :=
        fun y => ⟨y.1.1, mem_hlFiltration_stratum_one _⟩
      have hι : ∀ y, (ι y).1 = hlZero := fun y => (hl_mem_boundary _).1 y.1.2
      refine ⟨ι, fun _ => rfl, ⟨⟨EuclideanSpace ℝ (Fin 1), inferInstance, inferInstance,
        fun y => ?_⟩, IsEmbedding.of_subsingleton _⟩, ?_⟩
      · refine IsImmersionAtOfComplement.mk_of_charts
          (ContinuousLinearEquiv.uniqueProd (R := ℝ) (N := EuclideanSpace ℝ (Fin 0))
            (M := EuclideanSpace ℝ (Fin 1)))
          (chartAt (EuclideanSpace ℝ (Fin 0)) y) (chartAt (HalfSpaceModel (0 + 1)) (ι y))
          (mem_chart_source _ _) (mem_chart_source _ _) (IsManifold.chart_mem_maximalAtlas _)
          (IsManifold.chart_mem_maximalAtlas _) (fun z _ => by
            obtain rfl := Subsingleton.elim y z
            exact mem_chart_source (HalfSpaceModel (0 + 1)) (ι y)) ?_
        intro u _
        simp only [Function.comp_apply]
        rw [Subsingleton.elim (((chartAt (EuclideanSpace ℝ (Fin 0)) y).extend (𝓡 0)).symm u) y]
        show ((ι y).1 : EuclideanHalfSpace 1).val = _
        rw [hι]
        simp [hlZero]
      · intro y c e _ hneg
        have : Subsingleton (TangentSpace (𝓡 0) y) :=
          inferInstanceAs (Subsingleton (EuclideanSpace ℝ (Fin 0)))
        rw [Module.Basis.orientation_isEmpty e]
        have h2 : (bdStrata.orientation 0).toFun y = -positiveOrientation :=
          congrArg (fun o => -o)
            (Module.Basis.orientation_isEmpty (Module.Basis.empty (TangentSpace (𝓡 0) y)))
        refine iff_of_false (fun h => ?_) (fun h => Module.Ray.ne_neg_self _ (h.trans h2))
        have hpos := ((EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.orientation_eq_iff_det_pos
          c).1 h.symm
        simp [Module.Basis.det_apply, Matrix.det_unique, Module.Basis.toMatrix_apply] at hpos
        exact absurd hneg (not_lt.2 hpos.le)
    · have _ : IsEmpty (bdStrata.stratum ((j + 1 : ℕ) : ℤ)) :=
        inferInstanceAs (IsEmpty (bdFiltration.stratum ((j + 1 : ℕ) : ℤ)))
      let _ : ChartedSpace (HalfSpaceModel (j + 1 + 1))
          (hlFiltration.stratum ((j + 1 + 1 : ℕ) : ℤ)) := hlCharts (j + 2)
      exact ⟨fun y => isEmptyElim y, fun y => isEmptyElim y,
        ⟨⟨ℝ, inferInstance, inferInstance, fun y => isEmptyElim y⟩, IsEmbedding.of_subsingleton _⟩,
        fun y => isEmptyElim y⟩

/-- Example. The closed half-line with one stratum is a stratified manifold with boundary, and its
boundary is not empty. -/
theorem exists_halfLine : ∃ S : StratifiedManifoldWithBoundary 1 (HalfSpaceModel 1),
    (∀ x, x ∈ S.stratum 1) ∧ (S.boundary.stratum 0).Nonempty :=
  ⟨halfLine, mem_hlFiltration_stratum_one, by
    change (bdFiltration.stratum 0).Nonempty
    rw [bdFiltration_stratum]
    exact ⟨default, mem_univ _⟩⟩

section Boundary

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (HalfSpaceModel n) M]
  (S : StratifiedManifoldWithBoundary n M)

/-- Property. The `j`-stratum of `∂M` is the part of the `(j+1)`-stratum of `M` on `∂M`. -/
theorem image_boundary_stratum (j : ℤ) : Subtype.val '' S.boundary.stratum j =
    S.stratum (j + 1) ∩ (halfSpaceModel n).boundary M := by
  have : S.boundary.stratum j = Subtype.val ⁻¹' S.stratum (j + 1) := by
    simp only [Filtration.stratum, S.boundary_set, sub_add_cancel, add_sub_cancel_right,
      preimage_sdiff]
  rw [this, Subtype.image_preimage_coe, inter_comm]

/-- Property. A point defect does not lie on the boundary. -/
theorem disjoint_stratum_zero_boundary :
    Disjoint (S.stratum 0) ((halfSpaceModel n).boundary M) := by
  have : (halfSpaceModel 0).Boundaryless := inferInstanceAs (𝓡 0).Boundaryless
  have := S.boundary_stratum 0
  rw [ModelWithCorners.Boundaryless.boundary_eq_empty, image_empty] at this
  exact disjoint_iff_inter_eq_empty.2 this.symm

end Boundary

end

end ComplementaryLemmas.StratifiedExampleSanity
