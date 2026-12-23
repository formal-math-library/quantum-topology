/-
Intervals of the line that stay inside their translates along a linear motion of the line.
-/
import Canon.FactorizationHomology.IntervalAlgebra
import Canon.Lemmas.FactorizationHomology.IntervalComponents
import Mathlib.Topology.Order.IntermediateValue

/-!
# The common part of a moving disc-like set

An increasing continuous map `g` of the line is joined to the identity by the increasing maps
`linearPath g s : x ↦ (1 - s) * x + s * g x`, `0 ≤ s ≤ 1`.  For a closed interval `J = [a, b]` of
parameters the common part `motionCore g a b U` of the images of a disc-like set `U` is the
disjoint union of the common parts of the images of its components, so it is disc-like with as
many components as `U` as soon as none of these is empty, which holds for all short enough
intervals of parameters.

## Main definitions

* `FactorizationHomology.IntervalOp.linearPath`
* `FactorizationHomology.IntervalOp.motionCore`
* `FactorizationHomology.IntervalOp.IsSteady`

## Main results

* `FactorizationHomology.IntervalOp.isDiscLike_motionCore`
* `FactorizationHomology.IntervalOp.isIsotopyEquivalence_motionCore`
* `FactorizationHomology.IntervalOp.exists_isSteady`
-/

open Set Filter Topology

namespace FactorizationHomology.IntervalOp

/-- The linear motion from the identity of the line to `g`. -/
def linearPath (g : ℝ → ℝ) (s x : ℝ) : ℝ :=
  (1 - s) * x + s * g x

theorem linearPath_zero (g : ℝ → ℝ) : linearPath g 0 = id :=
  funext fun x => by simp [linearPath]

theorem linearPath_one (g : ℝ → ℝ) : linearPath g 1 = g :=
  funext fun x => by simp [linearPath]

/-- The common part of the images of `U` at the times in `[a, b]`. -/
def motionCore (g : ℝ → ℝ) (a b : ℝ) (U : Set ℝ) : Set ℝ :=
  {x | ∀ s ∈ Icc a b, x ∈ linearPath g s '' U}

theorem motionCore_mono {g : ℝ → ℝ} {a b a' b' : ℝ} {U U' : Set ℝ} (ha : a ≤ a') (hb : b' ≤ b)
    (hU : U ⊆ U') : motionCore g a b U ⊆ motionCore g a' b' U' :=
  fun _ hx s hs => image_mono hU (hx s ⟨ha.trans hs.1, hs.2.trans hb⟩)

theorem motionCore_self (g : ℝ → ℝ) (s : ℝ) (U : Set ℝ) :
    motionCore g s s U = linearPath g s '' U := by
  ext x
  exact ⟨fun h => h s ⟨le_rfl, le_rfl⟩, fun h t ht => by rwa [le_antisymm ht.2 ht.1]⟩

/-- The set `U` is steady on `[a, b]`: the common part of the images of each of its components
at the times in this interval is not empty. -/
def IsSteady (g : ℝ → ℝ) (a b : ℝ) (U : Set ℝ) : Prop :=
  ∀ y ∈ U, (motionCore g a b (connectedComponentIn U y)).Nonempty

theorem IsSteady.mono {g : ℝ → ℝ} {a b a' b' : ℝ} {U : Set ℝ} (h : IsSteady g a b U)
    (ha : a ≤ a') (hb : b' ≤ b) : IsSteady g a' b' U :=
  fun y hy => (h y hy).mono (motionCore_mono ha hb subset_rfl)

theorem isSteady_self (g : ℝ → ℝ) (s : ℝ) (U : Set ℝ) : IsSteady g s s U := fun y hy =>
  ⟨linearPath g s y, by rw [motionCore_self]; exact ⟨y, mem_connectedComponentIn hy, rfl⟩⟩

variable {g : ℝ → ℝ} (hg : Continuous g) (hm : StrictMono g)

include hm in
theorem strictMono_linearPath {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    StrictMono (linearPath g s) := by
  intro x y hxy
  have h := hm hxy
  rcases hs.1.eq_or_lt with rfl | h0
  · simpa [linearPath] using hxy
  · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hxy.le (by linarith [hs.2]))
      (mul_lt_mul_of_pos_left h h0)

include hg in
theorem continuous_linearPath : Continuous fun p : ℝ × ℝ => linearPath g p.1 p.2 := by
  unfold linearPath
  fun_prop

include hg hm in
/-- A point in the image of an open set at one time lies in its image at all near times, and so
does every near point. -/
theorem eventually_mem_image {U : Set ℝ} (hU : IsOpen U) {s x : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hx : x ∈ linearPath g s '' U) :
    ∀ᶠ p in 𝓝 (s, x), p.2 ∈ linearPath g p.1 '' U := by
  obtain ⟨y, hy, rfl⟩ := hx
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU y hy
  have hc := continuous_linearPath hg
  have hlt : linearPath g s (y - ε / 2) < linearPath g s y :=
    strictMono_linearPath hm hs (by linarith)
  have hgt : linearPath g s y < linearPath g s (y + ε / 2) :=
    strictMono_linearPath hm hs (by linarith)
  have h₁ : ∀ᶠ p : ℝ × ℝ in 𝓝 (s, linearPath g s y), linearPath g p.1 (y - ε / 2) < p.2 :=
    (show Continuous fun p : ℝ × ℝ => linearPath g p.1 (y - ε / 2) from
      hc.comp (continuous_fst.prodMk continuous_const)).continuousAt.eventually_lt
        continuous_snd.continuousAt hlt
  have h₂ : ∀ᶠ p : ℝ × ℝ in 𝓝 (s, linearPath g s y), p.2 < linearPath g p.1 (y + ε / 2) :=
    continuous_snd.continuousAt.eventually_lt (show Continuous fun p : ℝ × ℝ =>
      linearPath g p.1 (y + ε / 2) from
        hc.comp (continuous_fst.prodMk continuous_const)).continuousAt hgt
  filter_upwards [h₁, h₂] with p hp₁ hp₂
  obtain ⟨z, hz, hzp⟩ := intermediate_value_Icc (show y - ε / 2 ≤ y + ε / 2 by linarith)
    ((show Continuous fun z => linearPath g p.1 z from
      hc.comp (continuous_const.prodMk continuous_id)).continuousOn) ⟨hp₁.le, hp₂.le⟩
  refine ⟨z, hball ?_, hzp⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [hz.1, hz.2]

include hg hm in
theorem isOpen_motionCore {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) {U : Set ℝ} (hU : IsOpen U) :
    IsOpen (motionCore g a b U) := by
  refine isOpen_iff_mem_nhds.2 fun x hx => ?_
  exact (isCompact_Icc (a := a) (b := b)).eventually_forall_of_forall_eventually
    (P := fun x' s => x' ∈ linearPath g s '' U) fun s hs =>
      (continuous_swap.tendsto (x, s)).eventually
        (eventually_mem_image hg hm hU ⟨ha.trans hs.1, hs.2.trans hb⟩ (hx s hs))

include hg in
/-- The common part of the images of an interval is an interval. -/
theorem ordConnected_motionCore {a b : ℝ} {U : Set ℝ}
    (hU : U.OrdConnected) : (motionCore g a b U).OrdConnected := by
  refine ⟨fun x hx x' hx' z hz s hs => ?_⟩
  have h : OrdConnected (linearPath g s '' U) :=
    (hU.isPreconnected.image _ ((continuous_linearPath hg).comp
      (continuous_const.prodMk continuous_id)).continuousOn).ordConnected
  exact h.out (hx s hs) (hx' s hs) hz

theorem IsBasic.isOpen {I : Set ℝ} (h : IsBasic univ I) : IsOpen I :=
  (isBasic_univ_iff.1 h).2.2

theorem IsBasic.ordConnected {J I : Set ℝ} (h : IsBasic J I) : I.OrdConnected :=
  h.2.2.1

/-- The components of a disjoint union of intervals are the intervals. -/
theorem connectedComponentIn_iUnion {k : ℕ} {I : Fin k → Set ℝ} (hI : ∀ i, IsBasic univ (I i))
    (hd : Pairwise (Function.onFun Disjoint I)) {i : Fin k} {y : ℝ} (hy : y ∈ I i) :
    connectedComponentIn (⋃ i, I i) y = I i := by
  refine subset_antisymm ?_
    ((hI i).ordConnected.isPreconnected.subset_connectedComponentIn hy (subset_iUnion I i))
  exact subset_of_isPreconnected_of_subset_iUnion (fun j => (hI j).2.2.2.1) hd
    isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _)
    (mem_connectedComponentIn (mem_iUnion.2 ⟨i, hy⟩)) hy

include hg hm in
/-- The common part of the images of a disjoint union of intervals is the union of those of the
intervals. -/
theorem motionCore_iUnion {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) {k : ℕ}
    {I : Fin k → Set ℝ} (hI : ∀ i, IsBasic univ (I i))
    (hd : Pairwise (Function.onFun Disjoint I)) :
    motionCore g a b (⋃ i, I i) = ⋃ i, motionCore g a b (I i) := by
  refine subset_antisymm (fun x hx => ?_) (iUnion_subset fun i =>
    motionCore_mono le_rfl le_rfl (subset_iUnion I i))
  have hmem : ∀ s ∈ Icc a b, s ∈ Icc (0 : ℝ) 1 := fun s hs => ⟨ha.trans hs.1, hs.2.trans hb⟩
  let P : Fin k → Set ℝ := fun i => {s | s ∈ Icc a b ∧ x ∈ linearPath g s '' I i}
  have hopen : ∀ i, ∀ s ∈ P i, ∀ᶠ s' in 𝓝 s, s' ∈ Icc a b → s' ∈ P i := fun i s hs => by
    have h := ((continuous_id.prodMk continuous_const).tendsto s).eventually
      (eventually_mem_image hg hm (hI i).isOpen (hmem s hs.1) hs.2)
    exact h.mono fun s' h' hs' => ⟨hs', h'⟩
  have hcov : ∀ s ∈ Icc a b, ∃ i, s ∈ P i := fun s hs => by
    obtain ⟨y, hy, hyx⟩ := hx s hs
    obtain ⟨i, hi⟩ := mem_iUnion.1 hy
    exact ⟨i, hs, y, hi, hyx⟩
  have huniq : ∀ s i i', s ∈ P i → s ∈ P i' → i = i' := fun s i i' h h' => by
    obtain ⟨y, hy, hyx⟩ := h.2
    obtain ⟨y', hy', hyx'⟩ := h'.2
    obtain rfl := (strictMono_linearPath hm (hmem s h.1)).injective (hyx.trans hyx'.symm)
    exact hd.eq (Set.not_disjoint_iff.2 ⟨y, hy, hy'⟩)
  have : Nonempty (Fin k) := ⟨(hcov a (left_mem_Icc.2 hab)).choose⟩
  choose! c hc using hcov
  have hconst : ∀ s ∈ Icc a b, c s = c a := fun s hs =>
    isPreconnected_Icc.constant (Y := Fin k) (fun s' hs' => by
      refine ContinuousWithinAt.congr_of_eventuallyEq (f := fun _ => c s') continuousWithinAt_const
        ?_ rfl
      filter_upwards [self_mem_nhdsWithin,
        eventually_nhdsWithin_of_eventually_nhds (hopen (c s') s' (hc s' hs'))] with t ht ht'
      exact huniq t _ _ (hc t ht) (ht' ht)) hs (left_mem_Icc.2 hab)
  exact mem_iUnion.2 ⟨c a, fun s hs => hconst s hs ▸ (hc s hs).2⟩

include hg hm in
/-- The common part of the images of a basic interval is a basic interval if it is not empty. -/
theorem isBasic_motionCore {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) {I : Set ℝ} (hI : IsBasic univ I)
    (hne : (motionCore g a b I).Nonempty) : IsBasic univ (motionCore g a b I) :=
  isBasic_univ_iff.2 ⟨hne, ordConnected_motionCore hg hI.ordConnected,
    isOpen_motionCore hg hm ha hb hI.isOpen⟩

theorem pairwise_disjoint_motionCore {a b : ℝ} (hab : a ≤ b) {k : ℕ} {I : Fin k → Set ℝ}
    (hinj : Function.Injective (linearPath g a)) (hd : Pairwise (Function.onFun Disjoint I)) :
    Pairwise (Function.onFun Disjoint fun i => motionCore g a b (I i)) := fun _ _ hij =>
  ((disjoint_image_iff hinj).2 (hd hij)).mono (fun _ hx => hx a ⟨le_rfl, hab⟩)
    fun _ hx => hx a ⟨le_rfl, hab⟩

include hg hm in
theorem isDiscLike_motionCore {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) {U : Set ℝ}
    (hU : IsDiscLike univ U) (hs : IsSteady g a b U) : IsDiscLike univ (motionCore g a b U) := by
  obtain ⟨k, I, hI, hd, rfl⟩ := hU
  refine ⟨k, fun i => motionCore g a b (I i), fun i => isBasic_motionCore hg hm ha hb (hI i) ?_,
    pairwise_disjoint_motionCore hab (strictMono_linearPath hm ⟨ha, hab.trans hb⟩).injective hd,
    motionCore_iUnion hg hm ha hb hab hI hd⟩
  obtain ⟨y, hy⟩ := (hI i).2.1
  simpa only [connectedComponentIn_iUnion hI hd hy] using hs y (mem_iUnion.2 ⟨i, hy⟩)

include hg hm in
/-- For a steady set, shrinking the interval of parameters gives an isotopy equivalence. -/
theorem isIsotopyEquivalence_motionCore {a b a' b' : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (haa : a ≤ a')
    (hab' : a' ≤ b') (hbb : b' ≤ b) {U : Set ℝ} (hU : IsDiscLike univ U)
    (hs : IsSteady g a b U) :
    IsIsotopyEquivalence univ (motionCore g a b U) (motionCore g a' b' U) := by
  have hab : a ≤ b := haa.trans (hab'.trans hbb)
  have ha' : 0 ≤ a' := ha.trans haa
  have hb' : b' ≤ 1 := hbb.trans hb
  obtain ⟨k, I, hI, hd, rfl⟩ := hU
  have hne : ∀ i, (motionCore g a b (I i)).Nonempty := fun i => by
    obtain ⟨y, hy⟩ := (hI i).2.1
    simpa only [connectedComponentIn_iUnion hI hd hy] using hs y (mem_iUnion.2 ⟨i, hy⟩)
  refine ⟨k, fun i => motionCore g a b (I i), fun i => motionCore g a' b' (I i), fun i =>
    ⟨isBasic_motionCore hg hm ha hb (hI i) (hne i),
      isBasic_motionCore hg hm ha' hb' (hI i) ((hne i).mono (motionCore_mono haa hbb subset_rfl)),
      motionCore_mono haa hbb subset_rfl, fun x _ hx => ?_⟩,
    pairwise_disjoint_motionCore hab' (strictMono_linearPath hm ⟨ha', hab'.trans hb'⟩).injective
      hd,
    motionCore_iUnion hg hm ha hb hab hI hd, motionCore_iUnion hg hm ha' hb' hab' hI hd⟩
  rcases hx with hx | hx
  · linarith [hx.2 (mem_univ (x - 1))]
  · linarith [hx.2 (mem_univ (x + 1))]

include hg hm in
/-- Disc-like sets are steady on all short intervals around a time. -/
theorem exists_isSteady {U : Set ℝ} (hU : IsDiscLike univ U) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ ε > 0, ∀ a b, s - ε < a → b < s + ε → IsSteady g a b U := by
  obtain ⟨k, I, hI, hd, rfl⟩ := hU
  choose y hy using fun i => (hI i).2.1
  have h : ∀ᶠ t in 𝓝 s, ∀ i, linearPath g s (y i) ∈ linearPath g t '' I i :=
    eventually_all.2 fun i => ((continuous_id.prodMk continuous_const).tendsto s).eventually
      (eventually_mem_image hg hm (hI i).isOpen hs ⟨y i, hy i, rfl⟩)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 h
  refine ⟨ε, hε, fun a b ha hb z hz => ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 hz
  rw [connectedComponentIn_iUnion hI hd hi]
  refine ⟨linearPath g s (y i), fun t ht => hball ?_ i⟩
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [ht.1, ht.2]

end FactorizationHomology.IntervalOp
