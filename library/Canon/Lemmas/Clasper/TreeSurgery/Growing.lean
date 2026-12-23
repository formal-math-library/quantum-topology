/-
Surgery on a tree of places lowers by the number of its edges at free places less one.
-/
import Canon.Lemmas.Clasper.TreeSurgery.Branch
import Canon.Lemmas.Clasper.TreeSurgery.Lowering

/-!
# Surgery along a tree lowers

When two edges grow out of a free place, a crossing between the fingers of the two new edges is
pushed up or down out of the cylinder of that place, past its tube.  So the jump of the larger
tree is made of signed sums of the jump of the smaller one over unfoldings with one more double
point.

## Main results

* `Clasper.TreeSurgery.PlaceSystem.exists_lowers`: surgery on a tree of places with `m + 1` free
  places lowers by `m`.
-/

open Set Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Clasper.TreeSurgery

/-- The open set of a node in which crossings are pushed: over the open cylinders of the slots `0`
and `τ`, low enough, outside the tube of the slot `σ`. -/
def pushZone (σ τ : Fin 3) : Set (ℝ × ℂ) :=
  {q | |q.1| < 985 / 1000 ∧ ‖q.2 - 1‖ < 21 / 10 ∧ ‖slotDir (-τ) * q.2 - 1‖ < 21 / 10} \
    slotRot σ '' tubeRegion

/-- The zone is open. -/
theorem isOpen_pushZone (σ τ : Fin 3) : IsOpen (pushZone σ τ) := by
  refine IsOpen.sdiff ?_ (isCompact_tubeRegion.image ?_).isClosed
  · exact (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
      ((isOpen_lt (continuous_norm.comp (continuous_snd.sub continuous_const))
          continuous_const).inter
        (isOpen_lt (continuous_norm.comp ((continuous_const.mul continuous_snd).sub
            continuous_const))
          continuous_const))
  · exact (contDiff_slotRot σ).continuous

/-- The zone lies in the taller cylinder. -/
theorem pushZone_subset (σ τ : Fin 3) : pushZone σ τ ⊆ tallCylinder := fun _ hq =>
  ⟨hq.1.1.le.trans (by norm_num), hq.1.2.1.le⟩

/-- A point of the zone projects into both cylinders. -/
theorem pushZone_proj {σ τ : Fin 3} {q : ℝ × ℂ} (hq : q ∈ pushZone σ τ) :
    ((0 : ℝ), q.2) ∈ endCylinder ∧ ((0 : ℝ), (slotRot (-τ) q).2) ∈ endCylinder :=
  ⟨⟨by norm_num, hq.1.2.1.le⟩, ⟨by norm_num, hq.1.2.2.le⟩⟩

namespace PlaceSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [FiniteDimensional ℝ E] [CompleteSpace E]
  {o : Manifold.Orientation I M} {ι V : Type*} {S : PlaceSystem o ι V} {C : Set ι} {y₀ y₁ y₂ : ι}
  {a c : ℕ} {Pt : Fin a × Bool → M}

omit [T2Space M] [FiniteDimensional ℝ E] [CompleteSpace E] in
/-- The slots of two places of one constituent differ. -/
theorem slot_sub_ne {u v : ι} (h : S.con u = S.con v) (hne : u ≠ v) : S.slot u - S.slot v ≠ 0 :=
  fun e => hne (S.eq_of_slot u v h (sub_eq_zero.1 e))

omit [T2Space M] [FiniteDimensional ℝ E] [CompleteSpace E] in
/-- The pushing zone misses the avoided set of the old tree. -/
theorem IsBranch.disjoint_pushZone (h : S.IsBranch C y₀ y₁ y₂) :
    Disjoint (S.chart y₁ '' pushZone (S.slot y₀ - S.slot y₁) (S.slot y₂ - S.slot y₁))
      (S.forb C) := by
  rw [disjoint_left]
  rintro _ ⟨q, hq, rfl⟩ hm
  obtain ⟨w, hw, r, hr, he⟩ := mem_iUnion₂.1 hm
  obtain ⟨h0, hτ⟩ := pushZone_proj hq
  have hqd := tallCylinder_subset_diskLeafDomain (pushZone_subset _ _ hq)
  have hrd := endCylinder_subset_diskLeafDomain (S.forbAt_subset C w hr)
  by_cases hc : S.con w = S.con y₁
  · obtain rfl := h.free.2 w hw (hc.trans h.con₁)
    have e := (S.chart_eq_iff_of_con_eq hc.symm hqd hrd).1 he.symm
    rw [forbAt, if_pos h.free] at hr
    rcases hr with hl | ht
    · have h2 := re_slotRot_le_of_zone (slot_sub_ne hc.symm h.ne₁) h0
      rw [e, slotRot_add, sub_add_sub_cancel, sub_self, slotRot_zero] at h2
      linarith [re_of_mem_flip_endCylinder hl.2]
    · exact hq.2 ⟨r, ht, e.symm⟩
  · exact S.chart_ne_of_zone hc hqd hrd h0
      (slot_sub_ne (h.con₂.trans h.con₁.symm) h.ne₁₂.symm) hτ he.symm

omit [T2Space M] [FiniteDimensional ℝ E] [CompleteSpace E] in
/-- High in the pushing zone lies nothing of the region of the moves of the old tree. -/
theorem IsBranch.notMem_reg (h : S.IsBranch C y₀ y₁ y₂) {q : ℝ × ℂ}
    (hq : q ∈ pushZone (S.slot y₀ - S.slot y₁) (S.slot y₂ - S.slot y₁))
    (hhigh : 95 / 100 < |q.1|) : S.chart y₁ q ∉ S.reg C := by
  intro hm
  obtain ⟨w, hw, r, hr, he⟩ := mem_iUnion₂.1 hm
  obtain ⟨h0, hτ⟩ := pushZone_proj hq
  have hqd := tallCylinder_subset_diskLeafDomain (pushZone_subset _ _ hq)
  have hrd := tallCylinder_subset_diskLeafDomain (S.regAt_subset C w hr)
  by_cases hc : S.con w = S.con y₁
  · obtain rfl := h.free.2 w hw (hc.trans h.con₁)
    have e := (S.chart_eq_iff_of_con_eq hc.symm hqd hrd).1 he.symm
    rw [regAt, if_pos h.free] at hr
    have e1 : q.1 = r.1 := by rw [e]; rfl
    linarith [hr.1, e1 ▸ hhigh]
  · exact S.chart_ne_of_zone hc hqd hrd h0
      (slot_sub_ne (h.con₂.trans h.con₁.symm) h.ne₁₂.symm) hτ he.symm

omit [FiniteDimensional ℝ E] in
/-- **Pushing a crossing out of the branching place.** -/
theorem IsBranch.exists_push (h : S.IsBranch C y₀ y₁ y₂) {q : M}
    (hq₁ : q ∈ S.chart y₁ '' midCylinder) (hq₂ : q ∈ S.chart y₂ '' midCylinder)
    (hq : q ∉ S.forb C) :
    ∃ β ∈ 𝓝 q, IsClosed β ∧ ∃ ψ : SupportedIsotopy I M, Disjoint ψ.support (S.forb C) ∧
      Disjoint (ψ.toFun 1 '' β) (S.reg C) ∧
      MapsTo (ψ.toFun 1) (S.reg (S.grown C y₁ y₂))ᶜ (S.reg C)ᶜ := by
  obtain ⟨r, hr, rfl⟩ := hq₁
  obtain ⟨r₂, hr₂, he₂⟩ := hq₂
  set σ := S.slot y₀ - S.slot y₁
  set τ := S.slot y₂ - S.slot y₁
  have hmid : midCylinder ⊆ cylinder (925 / 1000) (2085 / 1000) := fun _ hx => ⟨hx.1.le, hx.2.le⟩
  have hmidd : midCylinder ⊆ diskLeafDomain :=
    hmid.trans (cylinder_subset_diskLeafDomain (by norm_num) (by norm_num))
  have e12 : r = slotRot τ r₂ :=
    (S.chart_eq_iff_of_con_eq (h.con₁.trans h.con₂.symm) (hmidd hr) (hmidd hr₂)).1 he₂.symm
  have hrT : r ∉ slotRot σ '' tubeRegion := by
    rintro ⟨t, ht, e⟩
    refine hq (mem_iUnion₂.2 ⟨y₀, h.free.1, t, S.tubeRegion_subset_forbAt C y₀ ht, ?_⟩)
    exact ((S.chart_eq_iff_of_con_eq h.con₁ (hmidd hr) (endCylinder_subset_diskLeafDomain
      (innerCylinder_subset (tubeRegion_subset_innerCylinder ht)))).2 e.symm).symm
  obtain ⟨s', hs', hseg⟩ := exists_vertical_free hrT (H := 97 / 100)
    (hr.1.le.trans (by norm_num))
  set K : Set (ℝ × ℂ) := (fun s : ℝ => (s, r.2)) '' uIcc r.1 s'
  have hK : IsCompact K := isCompact_uIcc.image (by fun_prop)
  have hr2 : ‖slotDir (-τ) * r.2 - 1‖ < 21 / 10 := by
    have e : slotRot (-τ) r = r₂ := by rw [e12, slotRot_add, neg_add_cancel, slotRot_zero]
    rw [show slotDir (-τ) * r.2 = r₂.2 from congrArg Prod.snd e]
    exact hr₂.2.trans (by norm_num)
  have hKZ : K ⊆ pushZone σ τ := by
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨⟨?_, hr.2.trans (by norm_num), hr2⟩, hseg s hs⟩
    have hb := abs_lt.1 hr.1
    have hb' := abs_le.1 hs'.le
    rw [abs_lt]
    rcases mem_uIcc.1 hs with h | h <;> constructor <;> linarith [h.1, h.2]
  obtain ⟨δ₀, hδ₀, hδsub⟩ := hK.exists_cthickening_subset_open (isOpen_pushZone σ τ) hKZ
  set δ := min δ₀ (1 / 200)
  have hδ : 0 < δ := lt_min hδ₀ (by norm_num)
  set w : ℝ × ℂ := (s' - r.1, 0)
  have hmove : ∀ v ∈ Icc (0 : ℝ) 1, ∀ x ∈ Metric.closedBall r δ,
      x + v • w ∈ pushZone σ τ := by
    intro v hv x hx
    refine hδsub (Metric.mem_cthickening_of_dist_le _ (r + v • w) _ _ ?_ ?_)
    · refine ⟨r.1 + v * (s' - r.1), ?_, by ext <;> simp [w]⟩
      rw [mem_uIcc]
      rcases le_total r.1 s' with hle | hle
      · exact Or.inl ⟨by nlinarith [hv.1, hv.2], by nlinarith [hv.1, hv.2]⟩
      · exact Or.inr ⟨by nlinarith [hv.1, hv.2], by nlinarith [hv.1, hv.2]⟩
    · rw [dist_add_right]
      exact (Metric.mem_closedBall.1 hx).trans (min_le_left _ _)
  obtain ⟨φ, hφV, -, -, hφ⟩ := SupportedIsotopy.exists_carry
    (κ := fun v x => x + v • w) (κ' := fun v x => x - v • w) (a := 0) (b := 1) (B := ∅)
    (by fun_prop) (by fun_prop) (fun v x => add_sub_cancel_right _ _)
    (fun v x => sub_add_cancel _ _) zero_le_one (isCompact_closedBall r δ) isClosed_empty
    (isOpen_pushZone σ τ) (fun _ _ _ _ => notMem_empty _) hmove
  have hdom : IsOpen diskLeafDomain :=
    isOpen_chartDomain (nl := 0) (nd := 1) (nn := 0) (Sum.inr (Sum.inl 0))
  have hball : Metric.closedBall r δ ⊆ diskLeafDomain := fun x hx =>
    tallCylinder_subset_diskLeafDomain (pushZone_subset σ τ
      (by simpa using hmove 0 ⟨le_rfl, zero_le_one⟩ x hx))
  have hsuppd : φ.support ⊆ diskLeafDomain :=
    (hφV.trans (pushZone_subset σ τ)).trans tallCylinder_subset_diskLeafDomain
  obtain ⟨ψ, hψs, hψ, -⟩ := φ.exists_push hdom
    (fun _ _ => BoundarylessManifold.isInteriorPoint) (S.contMDiffOn_chart y₁) (S.injOn_chart y₁)
    (fun x hx => Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt
      (S.preservesAt_chart y₁ x hx)) hsuppd
  have hψZ : ψ.support ⊆ S.chart y₁ '' pushZone σ τ := hψs ▸ image_mono hφV
  refine ⟨S.chart y₁ '' Metric.closedBall r δ, ?_,
    (S.isCompact_chart_image y₁ (isCompact_closedBall r δ) hball).isClosed, ψ,
    h.disjoint_pushZone.mono_left hψZ, ?_, fun p hp => ?_⟩
  · exact Filter.mem_of_superset ((S.isOpen_chart_image y₁ Metric.isOpen_ball
      (Metric.ball_subset_closedBall.trans hball)).mem_nhds
        (mem_image_of_mem _ (Metric.mem_ball_self hδ))) (image_mono Metric.ball_subset_closedBall)
  · rw [disjoint_left]
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    rw [hψ 1 x (hball hx)]
    have e := hφ x hx
    simp only [zero_smul, add_zero, one_smul] at e
    rw [e]
    refine h.notMem_reg (by simpa using hmove 1 ⟨zero_le_one, le_rfl⟩ x hx) ?_
    have h1 : |x.1 - r.1| ≤ δ := by
      have := Metric.mem_closedBall.1 hx
      rw [Prod.dist_eq, Real.dist_eq] at this
      exact (le_max_left _ _).trans this
    have h2 : (x + w).1 = s' + (x.1 - r.1) := by simp [w]; ring
    have h3 : δ ≤ 1 / 200 := min_le_right _ _
    rw [h2]
    have h4 := abs_sub_abs_le_abs_sub s' (-(x.1 - r.1))
    rw [sub_neg_eq_add, abs_neg, hs'] at h4
    linarith
  · have hps : p ∉ ψ.support := fun hs => hp (mem_iUnion₂.2 ⟨y₁, h.mem_grown.2.2.1, by
      rw [S.regAt_of_not_isFree h.not_isFree.2]
      exact image_mono (pushZone_subset σ τ) (hψZ hs)⟩)
    rw [ψ.fixed 1 p hps]
    exact fun hm => hp (S.reg_mono h.mem_grown.1 hm)

/-- **One step of growth.** -/
theorem IsBranch.lowers (h : S.IsBranch C y₀ y₁ y₂) (γ : Link I M Pt c) {m : ℕ}
    (hC : S.IsTreeSet C m) {ν : C → ℝ × ℂ → M} {f f₁ f₂ : M → M} {D : Set M}
    (hex : IsSupportedExchange o (fun z : C => S.tube z) ν f D) (hP : S.Lowers γ C m f)
    (hf₁ : S.IsEdgeMap y₁ f₁) (hf₂ : S.IsEdgeMap y₂ f₂) :
    S.Lowers γ (S.grown C y₁ y₂) (m + 1) (f ∘ (f₂ ∘ f₁)) := by
  classical
  set G := S.grown C y₁ y₂
  obtain ⟨k, kM, hk_dom, hks, hkM, hkB, hk0, hk1⟩ :=
    S.exists_edgeFinger y₁ (slot_sub_ne h.con₁.symm h.ne₁.symm)
  obtain ⟨-, g, -, -, -, hgB, hg0, hg1⟩ :=
    S.exists_edgeFinger y₂ (slot_sub_ne h.con₂.symm h.ne₂.symm)
  obtain ⟨-, kM', -, -, -, hk'B, hk'0, hk'1⟩ :=
    S.exists_edgeFinger y₁ (slot_sub_ne (h.con₂.trans h.con₁.symm) h.ne₁₂.symm)
  obtain ⟨-, g', -, -, -, hg'B, -, hg'1⟩ :=
    S.exists_edgeFinger y₂ (slot_sub_ne (h.con₁.trans h.con₂.symm) h.ne₁₂)
  have hAv₁ : Disjoint kM.support (S.forb C) := h.disjoint_inner hkB (hk0 y₀ h.con₁.symm rfl)
  have hAv₂ : Disjoint g.support (S.forb C) :=
    h.swap.disjoint_inner hgB (hg0 y₀ h.con₂.symm rfl)
  have hcores : S.forb C ⊇ GraphClasper.tubeCores fun z : C => S.tube z :=
    S.tubeCores_subset_forb C
  have hinv : ∀ ψ : SupportedIsotopy I M, Disjoint ψ.support (S.forb C) →
      ∀ X : CurveParam a c → M, (∀ x, X x ∉ S.forb C) →
        jump I Pt f (ψ.toFun 1 ∘ X) = jump I Pt f X :=
    fun ψ hψ X hX => jump_comp hex ψ (hψ.mono_right hcores) fun x hx => hX x (hcores hx)
  have hGG : ∀ {p : M}, p ∉ S.forb G → p ∉ S.forb (S.grown C y₂ y₁) := fun hp =>
    IsBranch.grown_comm S C y₁ y₂ ▸ hp
  have hCG : ∀ {p : M}, p ∉ S.forb G → p ∉ S.forb C := fun hp hm =>
    hp (S.forb_mono h.mem_grown.1 hm)
  have hk : ∀ {p : M}, p ∉ S.forb G → kM.toFun 1 p = f₁ p ∧ kM'.toFun 1 p = f₁ p := fun hp =>
    ⟨hk1 f₁ hf₁ _ (h.allowed hp).1 (h.allowed hp).2,
      hk'1 f₁ hf₁ _ (h.allowed hp).1 (h.allowed hp).2⟩
  have hg : ∀ {p : M}, p ∉ S.forb G → g.toFun 1 p = f₂ p ∧ g'.toFun 1 p = f₂ p := fun hp =>
    ⟨hg1 f₂ hf₂ _ (h.swap.allowed (hGG hp)).1 (h.swap.allowed (hGG hp)).2,
      hg'1 f₂ hf₂ _ (h.swap.allowed (hGG hp)).1 (h.swap.allowed (hGG hp)).2⟩
  have hs : ∀ {p : M}, p ∉ S.forb G → f₂ (f₁ p) = kM'.toFun 1 (g'.toFun 1 p) := by
    intro p hp
    obtain ⟨e1, e2⟩ := h.apply_apply hf₁ hf₂ hp
    rw [(hg hp).2]
    by_cases hz : p ∈ S.chart (S.partner y₂) '' endCylinder
    · rw [e1 hz]
      refine (kM'.fixed 1 _ fun hm => ?_).symm
      rcases h.swap.apply_mem hf₂ (hGG hp) with e | e | e
      · rw [e] at hm
        rcases hk'B hm with hm | hm
        · exact (h.allowed hp).1 (image_mono innerCylinder_subset hm)
        · exact disjoint_left.1 h.disjoint_edges (Or.inr (image_mono innerCylinder_subset hm))
            (Or.inr hz)
      · exact disjoint_left.1 (hk'0 y₂ (h.con₂.trans h.con₁.symm) rfl) hm e
      · rcases hk'B hm with hm' | hm'
        · obtain ⟨-, q, hq, he⟩ : f₂ p ∈ S.chart y₁ '' endCylinder ∧
              f₂ p ∈ S.chart (S.partner y₂) '' endCylinder :=
            ⟨image_mono innerCylinder_subset hm', e⟩
          have hcon : S.con y₁ ≠ S.con (S.partner y₂) := fun ee =>
            S.con_partner_ne y₂ (ee.symm.trans (h.con₁.trans h.con₂.symm))
          refine disjoint_left.1 (S.disjoint_endCylinder hcon fun ee => h.ne₁₂ ?_)
            (image_mono innerCylinder_subset hm') ⟨q, hq, he⟩
          rw [← S.partner_partner y₁, ← ee, S.partner_partner]
        · exact disjoint_left.1 h.disjoint_edges (Or.inr (image_mono innerCylinder_subset hm'))
            (Or.inr e)
    · rw [e2 hz, h.swap.apply_eq_self hf₂ (hGG hp) hz, (hk hp).2]
  have hclass : ∀ X : CurveParam a c → M, (∀ y, X y ∉ S.forb G) →
      jump I Pt (f ∘ (f₂ ∘ f₁)) X = jump I Pt f ((f₂ ∘ f₁) ∘ X) := by
    intro X hX
    have e : (f₂ ∘ f₁) ∘ X = kM'.toFun 1 ∘ (g'.toFun 1 ∘ X) := funext fun y => hs (hX y)
    have e2 : classOfCurves I Pt ((f₂ ∘ f₁) ∘ X) = classOfCurves I Pt X := by
      rw [e, classOfCurves_comp, classOfCurves_comp]
    simp only [jump, comp_assoc] at e2 ⊢
    rw [e2]
  have hzero : ∀ X : CurveParam a c → M, (∀ y, X y ∉ S.forb G) →
      ∀ ψ : SupportedIsotopy I M, Disjoint ψ.support (S.forb C) →
        jump I Pt f (ψ.toFun 1 ∘ X) = 0 := fun X hX ψ hψ => by
    rw [hinv ψ hψ X fun y => hCG (hX y)]
    exact hP.eq_zero X y₀ h.free (fun y => hCG (hX y)) fun y => h.allowed₀ (hX y)
  refine ⟨fun X x hx hX hXx => ?_, fun j F A B hF hhom hFG hst => ?_⟩
  · rw [hclass X hX]
    rcases h.isFree_cases hx with rfl | rfl | ⟨hx₀, hxC⟩
    · rw [show (f₂ ∘ f₁) ∘ X = g.toFun 1 ∘ X from funext fun y => by
        simp only [comp_apply, h.apply_eq_self hf₁ (hX y) (hXx y), (hg (hX y)).1]]
      exact hzero X hX g hAv₂
    · rw [show (f₂ ∘ f₁) ∘ X = kM.toFun 1 ∘ X from funext fun y => by
        simp only [comp_apply, (h.apply_apply hf₁ hf₂ (hX y)).2 (hXx y), (hk (hX y)).1]]
      exact hzero X hX kM hAv₁
    · have key : ∀ y, (f₂ ∘ f₁) (X y) ∉ S.forb C ∪ S.chart x '' endCylinder := by
        intro y
        have hold : X y ∉ S.forb C ∪ S.chart x '' endCylinder := fun hm =>
          hm.elim (hCG (hX y)) (hXx y)
        obtain ⟨e1, e2⟩ := h.apply_apply hf₁ hf₂ (hX y)
        simp only [comp_apply]
        by_cases hz : X y ∈ S.chart (S.partner y₂) '' endCylinder
        · rw [e1 hz]
          rcases h.swap.apply_mem hf₂ (hGG (hX y)) with e | e
          · rwa [e]
          · exact disjoint_left.1 (h.swap.disjoint_new hxC.1 hx₀) e
        · rw [e2 hz]
          rcases h.apply_mem hf₁ (hX y) with e | e
          · rwa [e]
          · exact disjoint_left.1 (h.disjoint_new hxC.1 hx₀) e
      exact hP.eq_zero _ x hxC (fun y hm => key y (Or.inl hm)) fun y hm => key y (Or.inr hm)
  -- the crossing
  obtain ⟨hsm, hinj, hspec⟩ := S.edgeChart_spec y₁
  have hfin := hC.finite
  have hGfin : G.Finite :=
    hfin.union (((finite_singleton _).insert _).insert _ |>.insert _)
  have : LocallyCompactSpace H := I.isClosedEmbedding.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  set O : Set M :=
    (S.chart y₁ '' midCylinder ∩ S.chart y₂ '' midCylinder) \ S.forb C
  have hmid : midCylinder ⊆ cylinder (925 / 1000) (2085 / 1000) := fun _ hx => ⟨hx.1.le, hx.2.le⟩
  have hmidd : midCylinder ⊆ diskLeafDomain :=
    hmid.trans (cylinder_subset_diskLeafDomain (by norm_num) (by norm_num))
  have hO : IsOpen O := ((S.isOpen_chart_image y₁ isOpen_mid_openEnd.1 hmidd).inter
    (S.isOpen_chart_image y₂ isOpen_mid_openEnd.1 hmidd)).sdiff (S.isCompact_forb hfin).isClosed
  have hK₀ : kM.support ∩ g.support ⊆ O := fun p hp =>
    ⟨(h.inter_subset ⟨hkB hp.1, hgB hp.2⟩).imp (fun hh => image_mono mid_subset.1 hh)
      (fun hh => image_mono mid_subset.1 hh), disjoint_left.1 hAv₁ hp.1⟩
  obtain ⟨L, hL, hKL, hLO⟩ :=
    exists_compact_between (kM.isCompact_support.inter g.isCompact_support) hO hK₀
  have hclP : closure (interior L) ⊆ L := closure_minimal interior_subset hL.isClosed
  have hUR : S.chart y₂ '' endCylinder ∪ S.chart (S.partner y₂) '' endCylinder ⊆ S.reg G :=
    union_subset (fun p hp => mem_iUnion₂.2 ⟨y₂, Or.inr (Or.inr (Or.inr (Or.inl rfl))),
        image_mono (S.endCylinder_subset_regAt G y₂) hp⟩)
      fun p hp => mem_iUnion₂.2 ⟨_, Or.inr (Or.inr (Or.inr (Or.inr rfl))),
        image_mono (S.endCylinder_subset_regAt G _) hp⟩
  let d : CrossingData o :=
    { chart := S.edgeChart y₁, Q := edgeDomain, isOpen_Q := isOpen_edgeDomain,
      contMDiffOn_chart := hsm, injOn_chart := hinj, chart_spec := hspec,
      k := k, kM := kM, support_k := hk_dom, support_kM := hks, kM_chart := hkM,
      U := S.chart y₂ '' endCylinder ∪ S.chart (S.partner y₂) '' endCylinder,
      isClosed_U := (S.isCompact_chart_endCylinder y₂).isClosed.union
        (S.isCompact_chart_endCylinder _).isClosed,
      g := g,
      support_g := hgB.trans (union_subset
        (((image_mono (mid_subset.1.trans (hmid.trans mid_subset.2.1))).trans
          (S.chart_openEnd_subset_interior y₂)).trans (interior_mono subset_union_left))
        (((image_mono (mid_subset.1.trans (hmid.trans mid_subset.2.1))).trans
          (S.chart_openEnd_subset_interior _)).trans (interior_mono subset_union_right))),
      Forb := S.forb G, Av := S.forb C, isClosed_Av := (S.isCompact_forb hfin).isClosed,
      Av_subset := S.forb_mono h.mem_grown.1,
      P := interior L, isOpen_P := isOpen_interior,
      isCompact_closure_P := hL.of_isClosed_subset isClosed_closure hclP,
      closure_P_subset := (hclP.trans hLO).trans fun p hp => ⟨by
          obtain ⟨r, hr, rfl⟩ := hp.1.1
          exact ⟨r, Or.inl (hmidd hr), S.edgeChart_of_mem y₁ (hmidd hr)⟩,
        interior_mono subset_union_left (S.chart_openEnd_subset_interior y₂
          (image_mono (hmid.trans mid_subset.2.1) hp.1.2))⟩,
      disjoint_P := disjoint_left.2 fun p hp => (hLO (hclP hp)).2,
      disjoint_kM := hAv₁, disjoint_g := hAv₂,
      mem_P := fun p hpU hp hm => hKL ⟨hm, by
        by_contra hn
        have e : g.toFun 1 p = p := g.fixed 1 p fun hh => hn (g.mapsTo_support 1 hh)
        rw [e] at hm
        rcases hpU with hp₂ | hz
        · exact (h.swap.allowed (hGG hp)).1 hp₂
        · rcases hkB hm with hm | hm
          · exact (h.allowed hp).1 (image_mono innerCylinder_subset hm)
          · exact disjoint_left.1 h.disjoint_edges
              (Or.inr (image_mono innerCylinder_subset hm)) (Or.inr hz)⟩,
      R := S.reg G, isClosed_R := (S.isCompact_reg hGfin).isClosed, U_subset := hUR,
      kM_subset := hkB.trans (union_subset
        (fun p hp => mem_iUnion₂.2 ⟨y₁, h.mem_grown.2.2.1,
          image_mono (innerCylinder_subset.trans (S.endCylinder_subset_regAt G y₁)) hp⟩)
        fun p hp => mem_iUnion₂.2 ⟨_, h.mem_grown.2.2.2,
          image_mono (innerCylinder_subset.trans (S.endCylinder_subset_regAt G _)) hp⟩),
      R' := S.reg C,
      push := fun q hq => by
        have hqO := hLO (interior_subset hq)
        exact h.exists_push hqO.1.1 hqO.1.2 hqO.2 }
  have hinU : ∀ {p : M}, p ∉ S.forb G → p ∈ d.U →
      f₂ (f₁ p) = g.toFun 1 p := fun hp hU => by
    have hz : _ ∈ S.chart (S.partner y₂) '' endCylinder :=
      hU.resolve_left (h.swap.allowed (hGG hp)).1
    rw [(h.apply_apply hf₁ hf₂ hp).1 hz, (hg hp).1]
  have hnotU : ∀ {p : M}, p ∉ S.forb G → p ∉ d.U →
      f₂ (f₁ p) = kM.toFun 1 p := fun hp hU => by
    rw [(h.apply_apply hf₁ hf₂ hp).2 fun hz => hU (Or.inr hz), (hk hp).1]
  have key := d.sub_mem (h := jump I Pt f) hinv hFG hF hst
    (fun y y' hy hy' he => by
      rw [← hnotU (hFG 0 y) hy, ← hinU (hFG 0 y') hy', hs (hFG 0 y), hs (hFG 0 y')] at he
      exact hy (LeftInverse.injective (g'.left_inv 1)
        (LeftInverse.injective (kM'.left_inv 1) he) ▸ hy'))
    hhom (Gen := Link.vassilievFiltration o γ (j + (m + 1)))
    fun F' A' B' hF' hhom' hF'C hst' => by
      have := hP.mem (j + 1) F' A' B' hF' hhom' hF'C hst'
      rwa [show j + 1 + m = j + (m + 1) by omega] at this
  have hgsum : (cornerSum (jump I Pt f) fun u => g.toFun 1 ∘ F u) = 0 :=
    Finset.sum_eq_zero fun ε _ => by
      show cornerSign ε • jump I Pt f (g.toFun 1 ∘ F (corner ε)) = 0
      rw [hzero _ (hFG _) g hAv₂, smul_zero]
  rw [hgsum, sub_zero] at key
  refine (congrArg (· ∈ Link.vassilievFiltration o γ (j + (m + 1))) ?_).mp key
  refine Finset.sum_congr rfl fun ε _ => congrArg _ ?_
  rw [hclass _ (hFG _)]
  refine congrArg _ (funext fun y => ?_)
  simp only [comp_apply]
  by_cases hU : F (corner ε) y ∈ d.U
  · rw [d.moved_of_mem hU, hinU (hFG _ y) hU]
  · rw [d.moved_of_notMem hU, hnotU (hFG _ y) hU]

/-- **Surgery on a tree of places with `m + 1` free places lowers by `m`.** -/
theorem exists_lowers (γ : Link I M Pt c) {C : Set ι} {m : ℕ} (hC : S.IsTreeSet C m) :
    ∃ (ν : C → ℝ × ℂ → M) (f : M → M) (D : Set M),
      IsSupportedExchange o (fun z : C => S.tube z) ν f D ∧ D ⊆ S.nhd ∧ S.Lowers γ C m f :=
  S.exists_exchange_induction (fun hex hf => S.lowers_edge γ hex hf)
    (fun hC hy₀ h₁ h₂ h₀₁ h₀₂ h₁₂ hf₁ hf₂ hex hP he₁ he₂ =>
      (IsBranch.lowers ⟨hy₀, h₁, h₂, h₀₁, h₀₂, h₁₂, hf₁, hf₂⟩ γ hC hex hP he₁ he₂)) hC

end PlaceSystem

end Clasper.TreeSurgery
