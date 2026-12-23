/-
The connected slices of the sheet model.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.Proofs.SheetKilling
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The complements of slab and column in the sheet model

The pushes carry the plane less the centres of some holes onto the ellipse less those holes, so
this is path connected; with them the shelf, the thick sheet and the complement of the placed
slab are seen to be path connected.

## Main results

* `FarFloer.HaydenSundberg.SheetData.IsGood.isPathConnected_shelf`,
  `FarFloer.HaydenSundberg.SheetData.IsGood.isPathConnected_thickSheet`;
* `FarFloer.HaydenSundberg.IsSheetPlacement.isPathConnected_compl_slab`.
-/

open Set Filter Metric Knot
open scoped Topology

noncomputable section

namespace FarFloer.HaydenSundberg

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- **The first point of a path in a closed set**: a path either avoids a closed set or joins its
start outside the set to a point of the set in the closure of the outside. -/
theorem joinedIn_or_exists_first {X : Type*} [TopologicalSpace X] {C : Set X} (hC : IsClosed C)
    {a b : X} (γ : Path a b) :
    JoinedIn Cᶜ a b ∨ ∃ c ∈ C, c ∈ closure (insert a Cᶜ) ∧ JoinedIn (insert c Cᶜ) a c := by
  let f := γ.extend
  by_cases hT : (Icc (0 : ℝ) 1 ∩ f ⁻¹' C).Nonempty
  swap
  · exact Or.inl ⟨γ, fun t ht => hT ⟨t, t.2, by simpa [f] using ht⟩⟩
  have hTc : IsClosed (Icc (0 : ℝ) 1 ∩ f ⁻¹' C) :=
    isClosed_Icc.inter (hC.preimage γ.continuous_extend)
  set s := sInf (Icc (0 : ℝ) 1 ∩ f ⁻¹' C)
  have hbdd : BddBelow (Icc (0 : ℝ) 1 ∩ f ⁻¹' C) := ⟨0, fun t ht => ht.1.1⟩
  obtain ⟨hs01, hsC⟩ := hTc.csInf_mem hT hbdd
  have hbelow : MapsTo f (Ico 0 s) Cᶜ := fun t ht hC' =>
    (csInf_le hbdd ⟨⟨ht.1, ht.2.le.trans hs01.2⟩, hC'⟩).not_gt ht.2
  refine Or.inr ⟨f s, hsC, ?_, ?_⟩
  · rcases hs01.1.eq_or_lt with h | h
    · exact subset_closure (Or.inl ((congrArg f h.symm).trans γ.extend_zero))
    · refine closure_mono (subset_insert a Cᶜ) (map_mem_closure γ.continuous_extend ?_ hbelow)
      rw [closure_Ico h.ne]
      exact right_mem_Icc.2 h.le
  · refine JoinedIn.ofLine (f := fun t => f (t * s))
      (γ.continuous_extend.comp (continuous_id.mul continuous_const)).continuousOn
      (by simp [f]) (by simp) (image_subset_iff.2 fun t ht => ?_)
    rcases (mul_le_of_le_one_left hs01.1 ht.2).eq_or_lt with h | h
    · exact Or.inl (congrArg f h)
    · exact Or.inr (hbelow ⟨mul_nonneg ht.1 hs01.1, h⟩)

namespace SheetData

variable (S : SheetData)

/-- The points to which pushes may move a point of the plane: no farther out and no deeper into
the holes. -/
def inward (v : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {w | S.outerQ w ≤ max 1 (S.outerQ v) ∧ ∀ j, min (S.holeQ j v) 4 ≤ S.holeQ j w}

variable {S}

/-- Moves inward compose. -/
theorem inward_subset {v w : ℝ × ℝ} (h : w ∈ S.inward v) : S.inward w ⊆ S.inward v :=
  fun _ hx => ⟨hx.1.trans (max_le (le_max_left _ _) h.1),
    fun j => (le_min (h.2 j) (min_le_right _ _)).trans (hx.2 j)⟩

/-- Moving inward keeps the thin domain. -/
theorem slabPlanar_le_of_inward {v w : ℝ × ℝ} (h : w ∈ S.inward v) :
    S.slabPlanar v ≤ S.slabPlanar w := by
  refine sub_le_sub ((hump_anti (by norm_num) h.1).trans' ?_) (Finset.sum_le_sum fun j _ => ?_)
  · rcases le_total 1 (S.outerQ v) with h1 | h1
    · rw [max_eq_right h1]
    · rw [max_eq_left h1, hump_eq_one (by norm_num) le_rfl]
      exact hump_le_one _ _ _
  · refine (hump_anti (by norm_num) (h.2 j)).trans ?_
    rcases le_total (S.holeQ j v) 4 with h4 | h4
    · rw [min_eq_left h4]
    · rw [min_eq_right h4, hump_eq_zero (by norm_num) le_rfl]
      exact hump_nonneg _ _ _

namespace IsGood

variable (H : S.IsGood)

include H in
/-- The distance from a centre vanishes only there. -/
theorem holeQ_pos_iff {i : Fin 4} {v : ℝ × ℝ} : 0 < S.holeQ i v ↔ v ≠ S.centre i := by
  obtain ⟨h₁, h₂⟩ := H.axes_pos i
  refine ⟨fun h he => by simp [he, holeQ] at h, fun h => ?_⟩
  refine lt_of_le_of_ne (S.holeQ_nonneg i v) fun h0 => h ?_
  have h00 := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h0.symm
  simp [h₁.ne', h₂.ne', sub_eq_zero] at h00
  exact Prod.ext h00.1 h00.2

include H in
/-- The push outside the ellipse moves inward. -/
theorem outerPush_mem_inward {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (v : ℝ × ℝ) :
    S.outerPush s v ∈ S.inward v := by
  refine ⟨?_, (H.outerPush_spec hs v).2.2.2.1⟩
  rw [outerPush, H.outerQ_outerScale]
  have h1 : 1 ≤ Real.sqrt (max 1 (S.outerQ v)) := Real.one_le_sqrt.2 (le_max_left _ _)
  have hle : s / Real.sqrt (max 1 (S.outerQ v)) ≤ s := div_le_self hs.1 h1
  have h0 : 0 ≤ s / Real.sqrt (max 1 (S.outerQ v)) := div_nonneg hs.1 (zero_le_one.trans h1)
  exact (mul_le_of_le_one_left (S.outerQ_nonneg v)
    (pow_le_one₀ (by linarith [hs.2]) (by linarith))).trans (le_max_right _ _)

include H in
/-- A push at a hole moves inward. -/
theorem holePush_mem_inward {i : Fin 4} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {v : ℝ × ℝ}
    (hv : 0 < S.holeQ i v) : S.holePush i s v ∈ S.inward v := by
  obtain ⟨hfix, -, -, hin, hmin, -⟩ := H.holePush_spec i hs hv
  refine ⟨?_, hmin⟩
  rcases le_or_gt (S.outerQ v) 1 with h | h
  · exact (hin h).trans (le_max_left _ _)
  · rw [hfix (H.le_holeQ_of_outside h.le i)]
    exact le_max_right _ _

include H in
/-- **The pushes at chosen holes**: they retract the plane less the centres onto the ellipse less
those holes, along paths inward. -/
theorem exists_pushes (l : List (Fin 4)) : ∃ F : ℝ × ℝ → ℝ × ℝ,
    ContinuousOn F {v | ∀ i ∈ l, 0 < S.holeQ i v} ∧
      (∀ v, S.outerQ v ≤ 1 → (∀ i ∈ l, 4 ≤ S.holeQ i v) → F v = v) ∧
      ∀ v, (∀ i ∈ l, 0 < S.holeQ i v) → S.outerQ (F v) ≤ 1 ∧ (∀ i ∈ l, 4 ≤ S.holeQ i (F v)) ∧
        JoinedIn (S.inward v) v (F v) := by
  induction l with
  | nil =>
    refine ⟨S.outerPush 1, (H.continuous_outerPush.comp
      (continuous_const.prodMk continuous_id)).continuousOn,
      fun v hv _ => (H.outerPush_spec (right_mem_Icc.2 zero_le_one) v).1 hv,
      fun v _ => ⟨(H.outerPush_spec (right_mem_Icc.2 zero_le_one) v).2.2.1, by simp, ?_⟩⟩
    exact JoinedIn.ofLine (f := fun s => S.outerPush s v)
      (H.continuous_outerPush.comp (continuous_id.prodMk continuous_const)).continuousOn
      (H.outerPush_spec (left_mem_Icc.2 zero_le_one) v).2.1 rfl
      (image_subset_iff.2 fun s hs => H.outerPush_mem_inward hs v)
  | cons i l ih =>
    obtain ⟨F, hF, hfix, hspec⟩ := ih
    have hpos : ∀ v, (∀ j ∈ i :: l, 0 < S.holeQ j v) → 0 < S.holeQ i (F v) := fun v hv =>
      (lt_min (hv i (List.mem_cons_self ..)) (by norm_num)).trans_le
        ((hspec v fun j hj => hv j (List.mem_cons_of_mem _ hj)).2.2.target_mem.2 i)
    refine ⟨fun v => S.holePush i 1 (F v), ?_, fun v hv hq => ?_, fun v hv => ?_⟩
    · exact (continuousOn_holePush i).comp (f := fun v => ((1 : ℝ), F v))
        (continuousOn_const.prodMk (hF.mono fun v hv j hj => hv j (List.mem_cons_of_mem _ hj)))
        hpos
    · have h4 := hq i (List.mem_cons_self ..)
      show S.holePush i 1 (F v) = v
      rw [hfix v hv fun j hj => hq j (List.mem_cons_of_mem _ hj)]
      exact (H.holePush_spec i (right_mem_Icc.2 zero_le_one) (by linarith)).1 h4
    · obtain ⟨ho, hq, hjoin⟩ := hspec v fun j hj => hv j (List.mem_cons_of_mem _ hj)
      obtain ⟨-, -, h4, hin, hmin, -⟩ :=
        H.holePush_spec i (right_mem_Icc.2 zero_le_one) (hpos v hv)
      refine ⟨hin ho, fun j hj => ?_, hjoin.trans ?_⟩
      · rcases List.mem_cons.1 hj with rfl | hj
        · exact h4
        · exact (le_min (hq j hj) le_rfl).trans (hmin j)
      · refine JoinedIn.mono (JoinedIn.ofLine (F := S.inward (F v))
          (f := fun s => S.holePush i s (F v)) ?_
          (H.holePush_spec i (left_mem_Icc.2 zero_le_one) (hpos v hv)).2.1 rfl
          (image_subset_iff.2 fun s hs => H.holePush_mem_inward hs (hpos v hv)))
          (inward_subset hjoin.target_mem)
        exact (continuousOn_holePush i).comp (f := fun s => (s, F v))
          (continuous_id.prodMk continuous_const).continuousOn fun _ _ => hpos v hv

include H in
/-- The ellipse less chosen holes is path connected. -/
theorem isPathConnected_ellipse (l : List (Fin 4)) :
    IsPathConnected {v | S.outerQ v ≤ 1 ∧ ∀ i ∈ l, 4 ≤ S.holeQ i v} := by
  obtain ⟨F, hF, hfix, hspec⟩ := H.exists_pushes l
  have hd : {v | ∀ i ∈ l, 0 < S.holeQ i v} = (S.centre '' {i | i ∈ l})ᶜ := by
    ext v
    simp only [mem_ofPred_eq, mem_compl_iff, mem_image, not_exists, not_and, H.holeQ_pos_iff,
      ne_eq, eq_comm (a := v)]
  have hpc : IsPathConnected {v | ∀ i ∈ l, 0 < S.holeQ i v} := hd ▸
    (((Set.toFinite {i | i ∈ l}).image _).countable.isPathConnected_compl_of_one_lt_rank
      (by rw [← Module.finrank_eq_rank, Module.finrank_prod, Module.finrank_self]; norm_num))
  convert hpc.image' hF using 1
  refine Subset.antisymm (fun v hv => ⟨v, fun i hi => by linarith [hv.2 i hi], hfix v hv.1 hv.2⟩) ?_
  rintro _ ⟨v, hv, rfl⟩
  exact ⟨(hspec v hv).1, (hspec v hv).2.1⟩

include H in
/-- **The shelf is path connected.** -/
theorem isPathConnected_shelf : IsPathConnected S.shelf := by
  convert (H.isPathConnected_ellipse [0, 1, 2, 3]).image
    (H.continuous_point' continuous_const continuous_id : Continuous fun v => S.point 1 v) using 1
  ext p
  constructor
  · exact fun ⟨hu, ho, hq⟩ => ⟨sheetPlane p, ⟨ho, fun i _ => hq i⟩,
      show S.point 1 (sheetPlane p) = p by rw [← hu, H.point_across]⟩
  · rintro ⟨v, ⟨ho, hq⟩, rfl⟩
    refine ⟨H.across_point 1 v, by rwa [sheetPlane_point], fun i => ?_⟩
    rw [sheetPlane_point]
    exact hq i (by fin_cases i <;> simp)

include H in
/-- **The thick sheet is path connected.** -/
theorem isPathConnected_thickSheet : IsPathConnected {p | 1 ≤ S.colFun p} := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hW := (H.isPathConnected_ellipse [0, 1]).image
    (H.continuous_point' continuous_const continuous_id : Continuous fun v => S.point 1 v)
  obtain ⟨a, ha⟩ := hW.nonempty
  have hsub : (fun v => S.point 1 v) '' {v | S.outerQ v ≤ 1 ∧ ∀ i ∈ ([0, 1] : List (Fin 4)),
      4 ≤ S.holeQ i v} ⊆ {p | 1 ≤ S.colFun p} := by
    rintro _ ⟨v, ⟨ho, hq⟩, rfl⟩
    refine H.one_le_colFun (by rw [H.across_point]; norm_num) ?_ ?_ ?_ <;> rw [sheetPlane_point]
    exacts [ho.trans (by norm_num), (hq 0 (by simp)).trans' (by norm_num),
      (hq 1 (by simp)).trans' (by norm_num)]
  refine ⟨a, hsub ha, fun {p} hp => ?_⟩
  have hv := H.colPlanar_pos hp
  obtain ⟨-, -, ⟨ho, q₀, q₁⟩, -, -⟩ := H.colPushes_spec h1 hv
  have hend : S.flatten S.colPushes 1 p = S.point 1 (S.colPushes 1 (sheetPlane p)) := by
    rw [flatten, sub_self, zero_mul, zero_add]
  have hc : ContinuousOn (fun s : ℝ => S.flatten S.colPushes s p) (Icc 0 1) :=
    ContinuousOn.comp (g := fun z : ℝ × E3 => S.flatten S.colPushes z.1 z.2)
      (f := fun s : ℝ => (s, p)) (H.continuousOn_flatten H.continuousOn_colPushes)
      (continuous_id.prodMk continuous_const).continuousOn fun s hs => ⟨hs, hp⟩
  have hline : JoinedIn {q | 1 ≤ S.colFun q} p (S.point 1 (S.colPushes 1 (sheetPlane p))) :=
    JoinedIn.ofLine hc
      (by rw [flatten, sub_zero, one_mul, add_zero, (H.colPushes_spec h0 hv).1, H.point_across])
      hend (image_subset_iff.2 fun s hs =>
        H.one_le_colFun_flatten hs hp (H.colPushes_spec hs hv).2.2.2.2)
  exact ((hW.joinedIn a ha _ ⟨_, ⟨ho, fun i hi => by fin_cases hi <;> assumption⟩, rfl⟩).mono
    hsub).trans hline.symm

end IsGood

end SheetData

section placement

variable {S : SheetData} (H : S.IsGood) {ι ι' : E3 → E3} (P : IsSheetPlacement S ι ι')

include H in
/-- A map that moves nothing outside the middle moves nothing at height one on either side, where
it is continuous. -/
theorem eq_self_of_still {f : E3 → E3} (hf : EqOn f id S.outerSet) {t : ℝ} (ht : 1 ≤ t ^ 2)
    {v : ℝ × ℝ} (hc : ContinuousAt f (S.point t v)) : f (S.point t v) = S.point t v := by
  have hl : Tendsto (fun s : ℝ => S.point (s * t) v) (𝓝[>] 1) (𝓝 (S.point t v)) := by
    have hcont : Continuous fun s : ℝ => S.point (s * t) v :=
      H.continuous_point' (continuous_id.mul continuous_const) continuous_const
    simpa using (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique (hc.tendsto.comp hl) (hl.congr' ?_)
  refine eventually_mem_nhdsWithin.mono fun s (hs : 1 < s) => (hf (Or.inl ?_)).symm
  show 1 < S.across (S.point (s * t) v) ^ 2
  rw [H.across_point, mul_pow]
  nlinarith [one_lt_pow₀ hs two_ne_zero]

include H in
/-- The slab at height one on either side. -/
theorem two_le_slabFun_point {t : ℝ} (ht : t ^ 2 ≤ 1) {v : ℝ × ℝ}
    (hv : 1/2 ≤ S.slabPlanar v) : 2 ≤ S.slabFun (S.point t v) := by
  rw [← not_lt, H.slabFun_point_lt, hump_eq_one (by norm_num) ht, mul_one, not_lt]
  exact hv

include H P in
/-- An image point off the slab is off the placed slab. -/
theorem notMem_slab_of_image {p : E3} (hp : p ∈ S.modelRegion) (h : 2 ≤ S.slabFun p) :
    ι p ∉ ι '' {q | S.slabFun q < 2} := by
  rintro ⟨q, hq, he⟩
  have hq' : S.slabFun q < 2 := hq
  rw [show p = q by rw [← (P.map p hp).1, ← he,
    (P.map q (H.mem_modelRegion_of_slabFun_lt (by linarith))).1]] at h
  linarith

include H P in
/-- A point off the slab and not next to the middle is off the placed slab. -/
theorem notMem_slab_of_outside {t : ℝ} (ht : 1 ≤ t ^ 2) {v : ℝ × ℝ}
    (h : 2 ≤ S.slabFun (S.point t v)) : S.point t v ∉ ι '' {q | S.slabFun q < 2} := by
  rintro ⟨q, hq, he⟩
  have hq' : S.slabFun q < 2 := hq
  have hR := H.mem_modelRegion_of_slabFun_lt (p := q) (by linarith)
  have hm := P.map' _ (he ▸ mem_image_of_mem ι hR)
  have := eq_self_of_still H P.still.2 ht hm.2.2.continuousAt
  rw [← he, (P.map q hR).1, he] at this
  rw [this] at hq'
  linarith

include H P in
/-- A placed segment across on which the slab is off. -/
theorem joinedIn_image_segment {a b : ℝ} {v : ℝ × ℝ} (hab : a ≤ b)
    (h : ∀ t ∈ Icc a b, S.slabFun (S.point t v) = 2) :
    JoinedIn (ι '' {q | S.slabFun q < 2})ᶜ (ι (S.point a v)) (ι (S.point b v)) := by
  have hR : ∀ t ∈ Icc a b, S.point t v ∈ S.modelRegion := fun t ht =>
    H.mem_modelRegion_of_slabFun_lt (by rw [h t ht]; norm_num)
  have hseg : ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) * a + s * b ∈ Icc a b := fun s hs =>
    ⟨by nlinarith [hs.1, hs.2], by nlinarith [hs.1, hs.2]⟩
  refine JoinedIn.ofLine (f := fun s => ι (S.point ((1 - s) * a + s * b) v)) ?_ (by simp) (by simp)
    (image_subset_iff.2 fun s hs =>
      notMem_slab_of_image H P (hR _ (hseg s hs)) (h _ (hseg s hs)).ge)
  intro s hs
  exact ((P.map _ (hR _ (hseg s hs))).2.continuousAt.comp
    (f := fun s => S.point ((1 - s) * a + s * b) v)
    (H.continuous_point' (by fun_prop) continuous_const).continuousAt).continuousWithinAt

include H P in
/-- Over a point of the thin domain's rim the two sides are joined off the placed slab. -/
theorem joinedIn_across {v : ℝ × ℝ} (hv : S.slabPlanar v = 1/2) {a b : ℝ} (ha : -1 ≤ a)
    (hab : a ≤ b) (hb : b ≤ 1) :
    JoinedIn (ι '' {q | S.slabFun q < 2})ᶜ (ι (S.point a v)) (ι (S.point b v)) := by
  refine joinedIn_image_segment H P hab fun t ht => ?_
  have hval : ∀ t : ℝ, S.slabFun (S.point t v) = 1/2 + 3 * (1/2 * hump 1 2 (t ^ 2)) := fun t => by
    simp only [SheetData.slabFun, sheetBump, Function.comp_apply, SheetData.sheetPlane_point,
      H.across_point, hv]
  rw [hval, hump_eq_one (by norm_num) (by nlinarith [ht.1, ht.2])]
  norm_num

include H P in
/-- **The complement of a placed slab is path connected.** -/
theorem IsSheetPlacement.isPathConnected_compl_slab :
    IsPathConnected (ι '' {q | S.slabFun q < 2})ᶜ := by
  set Z := (ι '' {q | S.slabFun q < 2})ᶜ with hZ
  obtain ⟨v₀, hv₀⟩ := (H.isPathConnected_ellipse [0, 1, 2, 3]).nonempty
  have hW : ∀ v ∈ {v | S.outerQ v ≤ 1 ∧ ∀ i ∈ ([0, 1, 2, 3] : List (Fin 4)), 4 ≤ S.holeQ i v},
      1/2 ≤ S.slabPlanar v := fun v hv => by
    rw [SheetData.slabPlanar, holed_eq_one (by norm_num) (fun _ => by norm_num) hv.1
      fun i => hv.2 i (by fin_cases i <;> simp)]
    norm_num
  have hside : ∀ {t : ℝ} {v : ℝ × ℝ}, t ^ 2 = 1 → 1/2 ≤ S.slabPlanar v → S.point t v ∈ Z :=
    fun {t v} ht hv => notMem_slab_of_outside H P ht.ge (two_le_slabFun_point H ht.le hv)
  -- over the thin domain the upper side is connected
  have htop : ∀ v, 1/2 ≤ S.slabPlanar v → JoinedIn Z (S.point 1 v) (S.point 1 v₀) := by
    intro v hv
    obtain ⟨-, hq⟩ := of_holed_pos (by norm_num : (1 : ℝ) < 2) (fun _ => by norm_num)
      H.inside H.apart (show 0 < S.slabPlanar v by linarith)
    obtain ⟨F, -, -, hspec⟩ := H.exists_pushes [0, 1, 2, 3]
    obtain ⟨ho, h4, hjoin⟩ := hspec v fun i _ => by linarith [show 3 < S.holeQ i v from hq i]
    have hc : Continuous fun w : ℝ × ℝ => S.point 1 w :=
      H.continuous_point' continuous_const continuous_id
    have h1 : (fun w => S.point 1 w) '' S.inward v ⊆ Z := image_subset_iff.2 fun w hw =>
      hside (one_pow 2) (hv.trans (SheetData.slabPlanar_le_of_inward hw))
    have h2 : (fun w => S.point 1 w) '' {w | S.outerQ w ≤ 1 ∧
        ∀ i ∈ ([0, 1, 2, 3] : List (Fin 4)), 4 ≤ S.holeQ i w} ⊆ Z :=
      image_subset_iff.2 fun w hw => hside (one_pow 2) (hW w hw)
    exact ((hjoin.map_continuousOn hc.continuousOn).mono h1).trans
      ((((H.isPathConnected_ellipse _).joinedIn _ ⟨ho, h4⟩ _ hv₀).map_continuousOn
        hc.continuousOn).mono h2)
  have hfix : ∀ {t : ℝ} {v : ℝ × ℝ}, 1 ≤ t ^ 2 → S.point t v ∈ S.modelRegion →
      ι (S.point t v) = S.point t v := fun ht hR =>
    eq_self_of_still H P.still.1 ht (P.map _ hR).2.continuousAt
  -- the lower side reaches the upper one over the rim
  have hbot : ∀ v, 1/2 ≤ S.slabPlanar v → JoinedIn Z (S.point (-1) v) (S.point 1 v₀) := by
    intro v hv
    have hc := H.contDiff_slabPlanar.continuous
    let w : ℝ × ℝ := (S.mid + 2 * S.len, 0)
    have hw : S.slabPlanar w ≤ 1/2 := by
      have h : hump 1 2 (S.outerQ w) = 0 := hump_eq_zero (by norm_num) (by
        have := H.len_pos.ne'
        have e : ((w.1 - S.mid) / S.len) ^ 2 = 4 := by
          simp [w]
          field_simp
          norm_num
        simp only [SheetData.outerQ, e]
        linarith [sq_nonneg ((w.2 - S.L w.1) / S.B w.1)])
      rw [SheetData.slabPlanar, holed, h]
      linarith [Finset.sum_nonneg (s := Finset.univ) fun (j : Fin 4) _ =>
        hump_nonneg 3 4 (S.holeQ j w)]
    rcases joinedIn_or_exists_first (isClosed_le hc continuous_const)
      (PathConnectedSpace.somePath v w) (C := {x | S.slabPlanar x ≤ 1/2}) with h | ⟨c, hc', hcl, hj⟩
    · exact absurd hw h.target_mem
    have hge : ∀ x ∈ insert v {x | S.slabPlanar x ≤ 1/2}ᶜ, 1/2 ≤ S.slabPlanar x := by
      rintro x (rfl | hx)
      exacts [hv, (not_le.1 fun h => hx h).le]
    have hc2 : S.slabPlanar c = 1/2 := le_antisymm hc'
      (closure_minimal hge (isClosed_le continuous_const hc) hcl)
    have hR : ∀ t : ℝ, t ^ 2 = 1 → S.point t c ∈ S.modelRegion := fun t ht =>
      H.mem_modelRegion_of_slabFun_lt (by
        simp only [SheetData.slabFun, sheetBump, Function.comp_apply, SheetData.sheetPlane_point,
          H.across_point, hc2, hump_eq_one (show (1 : ℝ) < 2 by norm_num) ht.le]
        norm_num)
    have hacross := joinedIn_across H P hc2 le_rfl (by norm_num) le_rfl
    rw [hfix (by norm_num) (hR _ (by norm_num)), hfix (by norm_num) (hR _ (by norm_num))] at hacross
    have hsub : (fun x => S.point (-1) x) '' insert c {x | S.slabPlanar x ≤ 1/2}ᶜ ⊆ Z :=
      image_subset_iff.2 fun x hx => hside (by norm_num) (by
        rcases hx with rfl | hx
        exacts [hc2.ge, (not_le.1 fun h => hx h).le])
    exact (((hj.map_continuousOn (H.continuous_point' continuous_const
        continuous_id : Continuous fun x => S.point (-1) x).continuousOn).mono hsub).trans
      hacross).trans (htop c hc2.ge)
  -- from the level of the placed slab to the sides
  have hlevel : ∀ p, S.slabFun p = 2 → JoinedIn Z (ι p) (S.point 1 v₀) := by
    intro p hp
    have hR := H.mem_modelRegion_of_slabFun_lt (p := p) (by rw [hp]; norm_num)
    obtain ⟨u, v, rfl⟩ : ∃ u v, S.point u v = p := ⟨_, _, H.point_across p⟩
    have hval : ∀ t, S.slabFun (S.point t v) =
        1/2 + 3 * (S.slabPlanar v * hump 1 2 (t ^ 2)) := fun t => by
      simp only [SheetData.slabFun, sheetBump, Function.comp_apply, SheetData.sheetPlane_point,
        H.across_point]
    rw [hval] at hp
    have hv : 1/2 ≤ S.slabPlanar v := by
      nlinarith [(H.slabPlanar_mem v).1, hump_le_one 1 2 (u ^ 2), hump_nonneg 1 2 (u ^ 2)]
    rcases le_or_gt (u ^ 2) 1 with hu | hu
    · rw [hump_eq_one (by norm_num) hu, mul_one] at hp
      have hv2 : S.slabPlanar v = 1/2 := by linarith
      have hu' := abs_le.1 ((sq_le_one_iff_abs_le_one _).1 hu)
      have hj := joinedIn_across H P hv2 hu'.1 hu'.2 le_rfl
      rw [hfix (t := 1) (by norm_num) (H.mem_modelRegion_of_slabFun_lt
        (by rw [hval, hump_eq_one (by norm_num) (by norm_num), hv2]; norm_num))] at hj
      exact hj.trans (htop v hv)
    have hseg : ∀ t : ℝ, 1 ≤ t ^ 2 → t ^ 2 ≤ u ^ 2 → S.point t v ∈ Z := fun t h1 h2 => by
      refine notMem_slab_of_outside H P h1 ?_
      rw [hval]
      nlinarith [hump_anti (show (1 : ℝ) < 2 by norm_num) h2, (H.slabPlanar_mem v).1]
    rw [hfix hu.le hR]
    have hline : ∀ t₁ : ℝ, (∀ s ∈ Icc (0 : ℝ) 1, 1 ≤ ((1 - s) * u + s * t₁) ^ 2 ∧
        ((1 - s) * u + s * t₁) ^ 2 ≤ u ^ 2) → JoinedIn Z (S.point u v) (S.point t₁ v) :=
      fun t₁ h => JoinedIn.ofLine (f := fun s => S.point ((1 - s) * u + s * t₁) v)
        (H.continuous_point' (by fun_prop) continuous_const).continuousOn (by simp) (by simp)
        (image_subset_iff.2 fun s hs => hseg _ (h s hs).1 (h s hs).2)
    rcases lt_or_ge 0 u with h0 | h0
    · refine (hline 1 fun s hs => ?_).trans (htop v hv)
      have h1 : 1 ≤ (1 - s) * u + s * 1 := by nlinarith [hs.1, hs.2]
      exact ⟨by nlinarith, pow_le_pow_left₀ (by linarith) (by nlinarith [hs.1, hs.2]) 2⟩
    · refine (hline (-1) fun s hs => ?_).trans (hbot v hv)
      have hu1 : u < -1 := by nlinarith
      have h1 : (1 - s) * u + s * (-1) ≤ -1 := by nlinarith [hs.1, hs.2]
      have h2 : u ≤ (1 - s) * u + s * (-1) := by nlinarith [hs.1, hs.2]
      exact ⟨by nlinarith, by nlinarith [mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h1)]⟩
  -- every point reaches the level or the upper side
  have hCc : IsClosed (ι '' {q | S.slabFun q ≤ 2}) := by
    have hR : {q | S.slabFun q ≤ 2} ⊆ S.modelRegion := fun q (hq : S.slabFun q ≤ 2) =>
      H.mem_modelRegion_of_slabFun_lt (by linarith)
    have hcl := isClosed_le H.contDiff_slabFun.continuous (continuous_const (y := (2 : ℝ)))
    obtain ⟨r, hr⟩ := H.isCompact_compl_outerSet.isBounded.subset_ball (0 : E3)
    have hout : ∀ q, r ≤ ‖q‖ → q ∈ S.outerSet := fun q hq => not_not.1 fun h => by
      linarith [mem_ball_zero_iff.1 (hr h)]
    have e : ι '' {q | S.slabFun q ≤ 2} =
        ι '' ({q | S.slabFun q ≤ 2} ∩ closedBall 0 r) ∪ {q | S.slabFun q ≤ 2 ∧ r ≤ ‖q‖} := by
      ext y
      constructor
      · rintro ⟨q, hq, rfl⟩
        rcases le_total ‖q‖ r with h | h
        · exact Or.inl ⟨q, ⟨hq, mem_closedBall_zero_iff.2 h⟩, rfl⟩
        · exact Or.inr (by rw [P.still.1 (hout q h)]; exact ⟨hq, h⟩)
      · rintro (⟨q, hq, rfl⟩ | ⟨hq, h⟩)
        exacts [mem_image_of_mem ι hq.1, ⟨y, hq, P.still.1 (hout y h)⟩]
    rw [e]
    exact (((isCompact_closedBall _ _).inter_left hcl).image_of_continuousOn fun q hq =>
      (P.map q (hR hq.1)).2.continuousAt.continuousWithinAt).isClosed.union
        (hcl.inter (isClosed_le continuous_const continuous_norm))
  have hVo : IsOpen (ι '' {q | S.slabFun q < 2}) := by
    have e : ι '' {q | S.slabFun q < 2} = ι '' S.modelRegion ∩ ι' ⁻¹' {q | S.slabFun q < 2} := by
      ext y
      constructor
      · rintro ⟨q, hq, rfl⟩
        have hq' : S.slabFun q < 2 := hq
        have hR := H.mem_modelRegion_of_slabFun_lt (p := q) (by linarith)
        exact ⟨mem_image_of_mem ι hR, show ι' (ι q) ∈ _ by rw [(P.map q hR).1]; exact hq⟩
      · rintro ⟨hy, hy'⟩
        exact ⟨ι' y, hy', (P.map' y hy).2.1⟩
    rw [e]
    exact ContinuousOn.isOpen_inter_preimage
      (fun y hy => (P.map' y hy).2.2.continuousAt.continuousWithinAt) P.isOpen
      (isOpen_lt H.contDiff_slabFun.continuous continuous_const)
  have hsub : (ι '' {q | S.slabFun q ≤ 2})ᶜ ⊆ Z :=
    compl_subset_compl.2 (image_mono fun q (hq : S.slabFun q < 2) => hq.le)
  have hv₀Z : S.point 1 v₀ ∈ Z := hside (one_pow 2) (hW v₀ hv₀)
  refine ⟨S.point 1 v₀, hv₀Z, fun {z} hz => JoinedIn.symm ?_⟩
  rcases joinedIn_or_exists_first hCc (PathConnectedSpace.somePath z (S.point 1 v₀)) with
    h | ⟨c, ⟨p, hp, rfl⟩, hcl, hj⟩
  · exact h.mono hsub
  have hcZ : ι p ∈ Z := closure_minimal (insert_subset hz hsub) hVo.isClosed_compl hcl
  have hp2 : S.slabFun p = 2 := le_antisymm hp (not_lt.1 fun h => hcZ ⟨p, h, rfl⟩)
  exact (hj.mono (insert_subset hcZ hsub)).trans (hlevel p hp2)

end placement

end FarFloer.HaydenSundberg

end
