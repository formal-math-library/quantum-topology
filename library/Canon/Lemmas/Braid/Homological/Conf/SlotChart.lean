import Canon.Lemmas.SingularHomology.ZeroSetClass
import Canon.Lemmas.Topology.LogCover
import Canon.Lemmas.Topology.UnorderedConfiguration

/-!
# Intersection classes from slots

A datum of slots consists of `n` pairwise disjoint open subsets of a space `M`, a coordinate on
each of them whose zero set is closed in `M`, and branches of logarithms of functions `g a` on the
configurations with one point in each slot.  It gives a chart of the covering space
`LogCover.Total g` of the configuration space: the sheet of the branches over those configurations
with the `n` coordinates.  Its zero set is the lift of the product of the `n` zero sets, and its
class is the intersection number with that lifted product.

## Main definitions and results

* `Braid.SlotData g`: the datum; `Braid.SlotData.chart`: its chart.
* `Braid.SlotData.localClass_eq_of_mul_pos`: two coordinates with the same sign outside closed sets
  inside the slots give the same class.
* `Braid.SlotData.localClass_eq_of_slot_subset`: shrinking the slots changes nothing.
* `Braid.SlotData.localClass_comp_map`: pull back along a self-map of the covering space.
* `Braid.SlotData.localClass_split`: a slot that falls into two open pieces splits the class.
-/

open CategoryTheory Set Topology AlgebraicTopology UnorderedConfigurationSpace

namespace Braid

variable {M : Type} [TopologicalSpace M] {n : ℕ} {κ : Type}
  {g : κ → UnorderedConfigurationSpace (Fin n) M → ℂ}

/-- Slots with coordinates, and branches of the logarithms of `g` on the configurations with one
point in each slot. -/
structure SlotData (g : κ → UnorderedConfigurationSpace (Fin n) M → ℂ) where
  /-- The slots. -/
  slot : Fin n → Set M
  /-- The slots are open. -/
  isOpen_slot : ∀ i, IsOpen (slot i)
  /-- The slots are pairwise disjoint. -/
  disjoint_slot : Pairwise (Function.onFun Disjoint slot)
  /-- The coordinate on each slot. -/
  coord : ∀ i, C(slot i, ℝ)
  /-- The zero set of each coordinate is closed in the whole space. -/
  isClosed_zero : ∀ i, IsClosed (Subtype.val '' (coord i ⁻¹' {0}))
  /-- The branches of the logarithms. -/
  branch : κ → C(slots slot, ℂ)
  /-- They are logarithms. -/
  exp_branch : ∀ a c, Complex.exp (branch a c) = g a c

namespace SlotData

variable [Finite κ] (D : SlotData g)

/-- The configurations with one point in each slot. -/
abbrev Conf : Set (UnorderedConfigurationSpace (Fin n) M) :=
  slots D.slot

/-- The sheet of the branches. -/
noncomputable def sheet : C(D.Conf, LogCover.Total g) :=
  LogCover.logSection D.branch D.exp_branch

omit [Finite κ] in
omit [Finite κ] in
/-- A point of the sheet projects into the configurations with one point in each slot. -/
theorem proj_mem {y : LogCover.Total g} (hy : y ∈ range D.sheet) :
    LogCover.proj y ∈ D.Conf := by
  obtain ⟨c, rfl⟩ := hy
  exact c.2

omit [Finite κ] in
omit [Finite κ] in
/-- The vector of the coordinates. -/
noncomputable def coordVec : C(D.Conf, Fin n → ℝ) :=
  slotCoord D.disjoint_slot D.isOpen_slot D.coord

omit [Finite κ] in
/-- The coordinates of a configuration given by a tuple in the slots. -/
theorem coordVec_mk (w : TopCat.configurationSpace (Fin n) M) (hw : ∀ i, w.1 i ∈ D.slot i)
    (i : Fin n) : D.coordVec ⟨UnorderedConfigurationSpace.mk w, mem_image_of_mem _ hw⟩ i = D.coord
        i ⟨w.1 i, hw i⟩ :=
  slotCoord_mk D.disjoint_slot D.isOpen_slot D.coord w hw i

/-- The chart of the datum on the covering space. -/
noncomputable def chart : ZeroSetChart (LogCover.Total g) (Fin n → ℝ) where
  nhd := range D.sheet
  isOpen_nhd := LogCover.isOpen_range_logSection (isOpen_slots D.isOpen_slot) _ _
  toMap := ⟨fun y => D.coordVec ⟨LogCover.proj y.1, D.proj_mem y.2⟩,
    D.coordVec.continuous.comp
      (Continuous.subtype_mk (LogCover.continuous_proj.comp continuous_subtype_val) _)⟩
  isClosed_zeroSet := by
    have h : IsClosed (D.sheet '' (D.coordVec ⁻¹' {0})) := by
      refine LogCover.isClosed_image_logSection (isOpen_slots D.isOpen_slot) D.branch
        D.exp_branch ?_
      rw [coordVec, image_zero_slotCoord]
      exact isClosed_slots D.isClosed_zero
    convert h using 1
    ext y
    constructor
    · rintro ⟨⟨_, c, rfl⟩, hy, rfl⟩
      exact ⟨c, hy, rfl⟩
    · rintro ⟨c, hc, rfl⟩
      exact ⟨⟨D.sheet c, c, rfl⟩, hc, rfl⟩

/-- The map of the chart at a point of the sheet above a tuple in the slots. -/
theorem chart_toMap_apply (w : TopCat.configurationSpace (Fin n) M)
    (hw : ∀ i, w.1 i ∈ D.slot i) (i : Fin n) :
    D.chart.toMap ⟨D.sheet ⟨UnorderedConfigurationSpace.mk w, mem_image_of_mem _ hw⟩,
        mem_range_self _⟩ i =
      D.coord i ⟨w.1 i, hw i⟩ :=
  D.coordVec_mk w hw i

/-- The zero set of the chart: the points of the sheet above tuples of zeros. -/
theorem mem_zeroSet_chart {y : LogCover.Total g} :
    y ∈ D.chart.zeroSet ↔ ∃ (w : TopCat.configurationSpace (Fin n) M)
      (hw : ∀ i, w.1 i ∈ D.slot i),
      (∀ i, D.coord i ⟨w.1 i, hw i⟩ = 0) ∧ D.sheet ⟨UnorderedConfigurationSpace.mk w,
          mem_image_of_mem _ hw⟩ = y := by
  constructor
  · rintro ⟨⟨_, ⟨_, w, hw, rfl⟩, rfl⟩, h0, rfl⟩
    exact ⟨w, hw, fun i => (D.chart_toMap_apply w hw i).symm.trans (congrFun h0 i), rfl⟩
  · rintro ⟨w, hw, h0, rfl⟩
    exact ⟨⟨_, mem_range_self _⟩, funext fun i => (D.chart_toMap_apply w hw i).trans (h0 i), rfl⟩

variable (R : Type) [CommRing R]

/-- **Comparison of coordinates.**  Two data with the same slots and branches have the same class
if on each slot the coordinates have the same strict sign outside a subset of the slot that is
closed in the space. -/
theorem localClass_eq_of_mul_pos (D' : SlotData g) (hs : D'.slot = D.slot)
    (hb : ∀ a c (h : c ∈ D.Conf) (h' : c ∈ D'.Conf), D'.branch a ⟨c, h'⟩ = D.branch a ⟨c, h⟩)
    (K : Fin n → Set M) (hK : ∀ i, IsClosed (K i)) (hKU : ∀ i, K i ⊆ D.slot i)
    (hsign : ∀ i z (h : z ∈ D.slot i) (h' : z ∈ D'.slot i), z ∉ K i →
      0 < D.coord i ⟨z, h⟩ * D'.coord i ⟨z, h'⟩) (k : ℕ) :
    D'.chart.localClass R k = D.chart.localClass R k := by
  obtain ⟨slot', ho', hd', coord', hz', branch', hexp'⟩ := D'
  dsimp only at hs
  subst hs
  have hsheet : (⟨D.slot, ho', hd', coord', hz', branch', hexp'⟩ : SlotData g).sheet =
      D.sheet := by
    refine ContinuousMap.ext fun c => LogCover.ext rfl fun a => ?_
    exact hb a c.1 c.2 c.2
  have hU : D.chart.nhd =
      (⟨D.slot, ho', hd', coord', hz', branch', hexp'⟩ : SlotData g).chart.nhd :=
    (congrArg (fun s : C(D.Conf, LogCover.Total g) => range s) hsheet).symm
  refine (ZeroSetChart.localClass_eq_of_segment R D.chart _ hU
    (K := D.sheet '' ((↑) ⁻¹' slots K)) ?_ ?_ ?_ k).symm
  · refine LogCover.isClosed_image_logSection (isOpen_slots D.isOpen_slot) D.branch
      D.exp_branch ?_
    rw [Subtype.image_preimage_coe, inter_eq_right.2 (slots_mono hKU)]
    exact isClosed_slots hK
  · exact image_subset_range _ _
  · rintro _ ⟨⟨_, w, hw, rfl⟩, rfl⟩ hK' s hs' h0
    obtain ⟨i, hi⟩ : ∃ i, w.1 i ∉ K i := by
      by_contra h
      push Not at h
      exact hK' (mem_image_of_mem _ (mem_image_of_mem _ h))
    have h1 := hsign i (w.1 i) (hw i) (hw i) hi
    have h2 := congrFun h0 i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h2
    rw [D.chart_toMap_apply w hw i] at h2
    have h3 : (⟨D.slot, ho', hd', coord', hz', branch', hexp'⟩ : SlotData g).chart.toMap
        ⟨D.sheet ⟨UnorderedConfigurationSpace.mk w, mem_image_of_mem _ hw⟩, hU ▸ mem_range_self _⟩
            i =
        coord' i ⟨w.1 i, hw i⟩ :=
      slotCoord_mk hd' ho' coord' w hw i
    rw [h3] at h2
    dsimp only at h1
    have hxy := congrArg (· * D.coord i ⟨w.1 i, hw i⟩) h2
    simp only [zero_mul, add_mul] at hxy
    have hp : 0 < D.coord i ⟨w.1 i, hw i⟩ * D.coord i ⟨w.1 i, hw i⟩ :=
      mul_self_pos.2 (left_ne_zero_of_mul h1.ne')
    rcases eq_or_lt_of_le hs'.1 with hs0 | hs0
    · subst hs0
      nlinarith
    · nlinarith [mul_nonneg (sub_nonneg.2 hs'.2) hp.le, mul_pos hs0 h1]

/-- **Pull back.**  If a self-map `F` of the covering space carries the sheet of `D'` into the
sheet of `D`, pulls its coordinates back to those of `D'`, and the lifted zero set of `D` comes
from the sheet of `D'`, then the class of `D'` is the class of `D` after `F`. -/
theorem localClass_comp_map (D' : SlotData g) (F : C(LogCover.Total g, LogCover.Total g))
    (hmap : ∀ (w : TopCat.configurationSpace (Fin n) M) (hw : ∀ i, w.1 i ∈ D'.slot i),
      ∃ (w' : TopCat.configurationSpace (Fin n) M) (hw' : ∀ i, w'.1 i ∈ D.slot i),
        F (D'.sheet ⟨UnorderedConfigurationSpace.mk w, mem_image_of_mem _ hw⟩) = D.sheet
            ⟨UnorderedConfigurationSpace.mk w', mem_image_of_mem _ hw'⟩ ∧
          ∀ i, D'.coord i ⟨w.1 i, hw i⟩ = D.coord i ⟨w'.1 i, hw' i⟩)
    (hZ : F ⁻¹' D.chart.zeroSet ⊆ range D'.sheet) (k : ℕ) :
    HomologicalComplex.homologyMap (singularChainMap R F) k ≫ D.chart.localClass R k =
      D'.chart.localClass R k := by
  have hU : MapsTo F D'.chart.nhd D.chart.nhd := by
    rintro _ ⟨⟨_, w, hw, rfl⟩, rfl⟩
    obtain ⟨w', hw', he, -⟩ := hmap w hw
    exact ⟨_, he.symm⟩
  refine D.chart.localClass_comp_map R D'.chart F hU ?_ hZ k
  rintro ⟨_, ⟨_, w, hw, rfl⟩, rfl⟩
  obtain ⟨w', hw', he, hc⟩ := hmap w hw
  funext i
  rw [D'.chart_toMap_apply w hw i, hc i, ← D.chart_toMap_apply w' hw' i]
  exact congrArg (fun y => D.chart.toMap y i) (Subtype.ext he.symm)

/-- Data whose slots lie in those of `D`, with the restricted coordinates and branches, have the
same class if the slots still contain the zero sets. -/
theorem localClass_eq_of_slot_subset (D' : SlotData g) (hs : ∀ i, D'.slot i ⊆ D.slot i)
    (hc : ∀ i z (h : z ∈ D'.slot i), D'.coord i ⟨z, h⟩ = D.coord i ⟨z, hs i h⟩)
    (hb : ∀ a c (h : c ∈ D'.Conf), D'.branch a ⟨c, h⟩ = D.branch a ⟨c, slots_mono hs h⟩)
    (hZ : ∀ i z (h : z ∈ D.slot i), D.coord i ⟨z, h⟩ = 0 → z ∈ D'.slot i) (k : ℕ) :
    D'.chart.localClass R k = D.chart.localClass R k := by
  have hsheet : ∀ c : D'.Conf, D'.sheet c = D.sheet ⟨c, slots_mono hs c.2⟩ := fun c =>
    LogCover.ext rfl fun a => hb a c.1 c.2
  have h := D.localClass_comp_map R D' (ContinuousMap.id _)
    (fun w hw => ⟨w, fun i => hs i (hw i), hsheet _, fun i => hc i _ (hw i)⟩)
    (fun y hy => ?_) k
  · rwa [singularChainMap_id, HomologicalComplex.homologyMap_id, Category.id_comp,
      eq_comm] at h
  · obtain ⟨w, hw, h0, rfl⟩ := D.mem_zeroSet_chart.1 hy
    exact ⟨⟨UnorderedConfigurationSpace.mk w, mem_image_of_mem _ fun i => hZ i _ (hw i) (h0 i)⟩,
        hsheet _⟩

/-- **Splitting a slot.**  If the slot `j` of `D` is the disjoint union of the slots `j` of `A`
and `B`, which otherwise are data obtained from `D` by restriction, the class of `D` is the sum
of their classes. -/
theorem localClass_split (A B : SlotData g) (j : Fin n)
    (hA : ∀ i, A.slot i ⊆ D.slot i) (hB : ∀ i, B.slot i ⊆ D.slot i)
    (hoA : ∀ i, i ≠ j → A.slot i = D.slot i) (hoB : ∀ i, i ≠ j → B.slot i = D.slot i)
    (hu : D.slot j ⊆ A.slot j ∪ B.slot j) (hd : Disjoint (A.slot j) (B.slot j))
    (hcA : ∀ i z (h : z ∈ A.slot i), A.coord i ⟨z, h⟩ = D.coord i ⟨z, hA i h⟩)
    (hcB : ∀ i z (h : z ∈ B.slot i), B.coord i ⟨z, h⟩ = D.coord i ⟨z, hB i h⟩)
    (hbA : ∀ a c (h : c ∈ A.Conf), A.branch a ⟨c, h⟩ = D.branch a ⟨c, slots_mono hA h⟩)
    (hbB : ∀ a c (h : c ∈ B.Conf), B.branch a ⟨c, h⟩ = D.branch a ⟨c, slots_mono hB h⟩)
    (k : ℕ) :
    D.chart.localClass R k = A.chart.localClass R k + B.chart.localClass R k := by
  have sA : ∀ c : A.Conf, A.sheet c = D.sheet ⟨c, slots_mono hA c.2⟩ := fun c =>
    LogCover.ext rfl fun a => hbA a c.1 c.2
  have sB : ∀ c : B.Conf, B.sheet c = D.sheet ⟨c, slots_mono hB c.2⟩ := fun c =>
    LogCover.ext rfl fun a => hbB a c.1 c.2
  let d : Bool → ZeroSetChart (LogCover.Total g) (Fin n → ℝ) :=
    fun b => bif b then A.chart else B.chart
  rw [D.chart.localClass_eq_sum R d ?_ ?_ ?_ ?_ k, Fintype.sum_bool]
  · rfl
  · rintro (_ | _) _ ⟨c, rfl⟩
    · exact ⟨_, (sB c).symm⟩
    · exact ⟨_, (sA c).symm⟩
  · rintro (_ | _) ⟨_, ⟨_, w, hw, rfl⟩, rfl⟩ <;> funext i
    · refine (B.chart_toMap_apply w hw i).trans ((hcB i _ (hw i)).trans ?_)
      rw [← D.chart_toMap_apply w fun i => hB i (hw i)]
      exact congrArg (fun y => D.chart.toMap y i) (Subtype.ext (sB ⟨UnorderedConfigurationSpace.mk
          w, mem_image_of_mem _ hw⟩).symm)
    · refine (A.chart_toMap_apply w hw i).trans ((hcA i _ (hw i)).trans ?_)
      rw [← D.chart_toMap_apply w fun i => hA i (hw i)]
      exact congrArg (fun y => D.chart.toMap y i) (Subtype.ext (sA ⟨UnorderedConfigurationSpace.mk
          w, mem_image_of_mem _ hw⟩).symm)
  · have key : Disjoint (range A.sheet) (range B.sheet) := by
      rw [disjoint_left]
      rintro _ ⟨⟨_, w, hw, rfl⟩, rfl⟩ ⟨⟨_, w', hw', rfl⟩, he⟩
      have hww : w' = w := eq_of_mk_eq D.disjoint_slot (fun i => hB i (hw' i))
        (fun i => hA i (hw i)) (congrArg LogCover.proj he)
      subst hww
      exact disjoint_left.1 hd (hw j) (hw' j)
    rintro (_ | _) (_ | _) hne <;> first | exact absurd rfl hne | exact key | exact key.symm
  · rintro _ ⟨⟨_, w, hw, rfl⟩, rfl⟩
    rcases hu (hw j) with h | h
    · have hw' : ∀ i, w.1 i ∈ A.slot i := fun i => by
        by_cases hi : i = j
        · exact hi ▸ h
        · exact (hoA i hi) ▸ hw i
      exact mem_iUnion.2 ⟨true, ⟨⟨UnorderedConfigurationSpace.mk w, mem_image_of_mem _ hw'⟩, sA _⟩⟩
    · have hw' : ∀ i, w.1 i ∈ B.slot i := fun i => by
        by_cases hi : i = j
        · exact hi ▸ h
        · exact (hoB i hi) ▸ hw i
      exact mem_iUnion.2 ⟨false, ⟨⟨UnorderedConfigurationSpace.mk w, mem_image_of_mem _ hw'⟩, sB _⟩⟩

end SlotData

end Braid
