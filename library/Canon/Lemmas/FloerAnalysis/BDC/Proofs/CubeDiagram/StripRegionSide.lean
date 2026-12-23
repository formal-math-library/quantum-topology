/-
The square across a side of the square at a crossing.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.StripRegionSheets

/-!
# The square across a side

The square across a side of the square at a crossing is a region of the surface over the equator
off the circles: its two halves, above and below the over strand, are joined along that strand by
a lift, which changes its sheet there.

## Main results

* `FloerAnalysis.BDC.StripLayout.sideSet_subset_off`,
  `FloerAnalysis.BDC.StripLayout.isPreconnected_sideSet`,
  `FloerAnalysis.BDC.StripLayout.exists_isOpen_sideSet`,
  `FloerAnalysis.BDC.StripLayout.closure_sideSet_inter_subset`: the region.
-/

open Set Metric Topology Bornology Manifold BranchedCover BranchedCover.BridgeModel Manifold3

noncomputable section

namespace FloerAnalysis.BDC.StripLayout

open StripModel

variable {g : ℕ} {X : Type} (L : StripLayout g X) {Y : Type*} [TopologicalSpace Y]
  {π : Y → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {s : Fin 2 → C(L.data.upperOff, Y)}
  (hs : ∀ i x, π (s i x) = (x : sphere _ _)) (hne : ∀ x, s 0 x ≠ s 1 x)
  (hall : ∀ y, ∀ hy : π y ∈ L.data.upperOff, ∃ i, s i ⟨π y, hy⟩ = y) {x : X}

include hs in
theorem exists_mem_of_mem_sideSet {y : Y} (hy : y ∈ L.sideSet π s x) :
    ∃ z ∈ coreBox, 0 < z.re ∧ π y = L.stripPoint x z ∧
      (z ∈ eastHigh ∨ (z ∈ eastLow (L.turn x) (L.num x) ∧
        y = L.onSheet s (parity (L.num x + 1)) x z) ∨ (z.im = 0 ∧ z.re < 2)) := by
  rcases hy with (hy | hy) | ⟨⟨z, ⟨h0, h1, h2⟩, e⟩, -⟩
  · obtain ⟨z, hz, -, e, -⟩ := L.exists_mem_of_mem_liftSet hs eastHigh_subset_coreBox hy
    exact ⟨z, eastHigh_subset_coreBox hz, hz.1, e, Or.inl hz⟩
  · obtain ⟨z, hz, -, e, e'⟩ := L.exists_mem_of_mem_liftSet hs eastLow_subset_coreBox hy
    exact ⟨z, eastLow_subset_coreBox hz, hz.1, e, Or.inr (Or.inl ⟨hz, e'⟩)⟩
  · refine ⟨z, ⟨⟨by linarith, by linarith⟩, by rw [h0]; norm_num, by rw [h0]; norm_num⟩, h1,
      e.symm, Or.inr (Or.inr ⟨h0, h2⟩)⟩

variable {root : X} {α β : Fin g → Circle → Y} (hc : L.IsStripCircles π root s α β)

include hs hne hc in
/-- **The square across a side misses the circles.** -/
theorem sideSet_subset_off : L.sideSet π s x ⊆
    π ⁻¹' equator \ ((⋃ a, range (α a)) ∪ ⋃ a, range (β a)) := fun y hy => by
  obtain ⟨z, hz, hre, hπz, h⟩ := L.exists_mem_of_mem_sideSet hs hy
  refine ⟨show π y ∈ equator from hπz ▸ L.stripPoint_mem_equator x z,
    L.notMem_circles hc hz hπz hre.ne' (fun h0 => ?_) (fun hr he => ?_) fun hr => ?_⟩
  · rcases h with h | ⟨h, -⟩ | h
    · linarith [(mem_eastHigh.1 h).2.1]
    · linarith [(mem_eastLow.1 h).2.2]
    · exact h.2
  · rcases h with h | ⟨-, h⟩ | ⟨h0, h2⟩
    · exact absurd h.2.2 hr.2
    · exact absurd (he.symm.trans h) (L.onSheet_ne hne (L.mem_offSet_of_upperRim hr) (L.num x))
    · exact absurd (mem_upperInside_east.2
        ⟨⟨by linarith, by linarith⟩, by rw [h0]; norm_num, by rw [h0]; norm_num⟩) hr.2
  · rcases h with h | ⟨h, -⟩ | ⟨h0, h2⟩
    · obtain ⟨⟨-, h2⟩, h3, h4⟩ := mem_eastHigh.1 h
      have hd : z ∈ upperDisc (L.turn x) (.east : UpperRole (L.num x)) :=
        mem_upperDisc_east.2 ⟨⟨by linarith, h2.le⟩, by linarith, h4.le⟩
      exact absurd (upperDisc_subset_inside (r := .east) (r' := .north) (by simp) (by simp)
        (by simp [rank]) hd) hr.2
    · exact absurd h.2.2 hr.2
    · obtain ⟨e1, e2⟩ := bend_of_le (y := z.im) (by rw [h0]; norm_num)
      exact absurd (mem_upperInside_north.2 ⟨⟨by linarith, by linarith⟩,
        by rw [h0]; norm_num, by rw [h0]; norm_num⟩) hr.2

variable [T2Space Y] (hπ : IsDoubleBranchedCover π L.data.carrier)

include hs hne hall hπ in
/-- The joint of the two halves is one lift along the over strand. -/
theorem exists_sideJoint (x : X) : ∃ σ : ℂ → Y, ContinuousOn σ stubBox ∧
    (∀ z ∈ stubBox, π (σ z) = L.stripPoint x z) ∧
    (∀ z ∈ stubBox, 0 < z.im → σ z = L.onSheet s (parity (L.num x)) x z) ∧
    (∀ z ∈ stubBox, z.im < 0 → σ z = L.onSheet s (parity (L.num x + 1)) x z) ∧
    (∀ y, y ∈ closure (L.liftSet s (parity (L.num x)) x eastHigh) → ∀ z ∈ stubBox,
      π y = L.stripPoint x z → y = σ z) ∧
    (∀ y, y ∈ closure (L.liftSet s (parity (L.num x + 1)) x (eastLow (L.turn x) (L.num x))) →
      ∀ z ∈ stubBox, π y = L.stripPoint x z → y = σ z) ∧
    ∃ V, IsOpen V ∧ σ '' (stubBox ∩ {z | 0 < z.re}) = V ∩ π ⁻¹' equator := by
  obtain ⟨σ, τ, hσ, hτ, hσp, hτp, hne', hall', hup, hlow⟩ := L.exists_eastLift hs hne hall hπ x
  have hcont := continuous_of_isDoubleBranchedCover hπ
  have hopen : IsOpen stubBox := isOpen_Ioo.reProdIm isOpen_Ioo
  refine ⟨σ, hσ, hσp, hup, hlow, fun y hy z hz hyz => ?_, fun y hy z hz hyz => ?_, ?_⟩
  · rw [liftSet, L.diff_upperSet_eq eastHigh_subset_coreBox] at hy
    exact L.lift_eq_of_mem_closure hcont hopen hσ hτp hne' hall'
      (fun a ha => L.pi_onSheet hs _ ha.2) (fun a ha ha' => (hup a ha' ha.1.2.1).symm) hy hyz hz
  · rw [liftSet, L.diff_upperSet_eq eastLow_subset_coreBox] at hy
    exact L.lift_eq_of_mem_closure hcont hopen hσ hτp hne' hall'
      (fun a ha => L.pi_onSheet hs _ ha.2) (fun a ha ha' => (hlow a ha' ha.1.2.1).symm) hy hyz hz
  · exact L.isOpen_lift_image hcont (hopen.inter (isOpen_lt continuous_const Complex.continuous_re))
      (hτ.mono inter_subset_left) (fun z hz => hσp z hz.1) (fun z hz => hne' z hz.1)
      fun z hz => hall' z hz.1

include hs hne hall hπ in
/-- The joint lies in the square across the side and in the closure of both halves. -/
theorem sideJoint_mem (x : X) : ∃ σ : ℂ → Y,
    (∀ z ∈ stubBox ∩ {z | 0 < z.re}, π (σ z) = L.stripPoint x z ∧ σ z ∈ L.sideSet π s x) ∧
    (∀ z ∈ stubBox ∩ {z | 0 < z.re}, z.im = 0 →
      σ z ∈ closure (L.liftSet s (parity (L.num x)) x eastHigh) ∧
        σ z ∈ closure (L.liftSet s (parity (L.num x + 1)) x (eastLow (L.turn x) (L.num x)))) ∧
    (∀ y z, z.im = 0 → z.re ∈ Ioo 0 2 → π y = L.stripPoint x z →
      (y ∈ closure (L.liftSet s (parity (L.num x)) x eastHigh) ∨
        y ∈ closure (L.liftSet s (parity (L.num x + 1)) x (eastLow (L.turn x) (L.num x)))) →
      y = σ z) ∧
    ∃ V, IsOpen V ∧ σ '' (stubBox ∩ {z | 0 < z.re}) = V ∩ π ⁻¹' equator := by
  obtain ⟨σ, hσ, hσp, hup, hlow, hclu, hcll, hV⟩ := L.exists_sideJoint hs hne hall hπ x
  set R : Set ℂ := stubBox ∩ {z | 0 < z.re}
  have hhigh : ∀ z ∈ R, 0 < z.im →
      σ z ∈ L.liftSet s (parity (L.num x)) x eastHigh := fun z ⟨hz, hz0⟩ hi => by
    have hm : z ∈ eastHigh := mem_eastHigh.2 ⟨⟨hz0, by linarith [hz.1.2]⟩, hi, hz.2.2⟩
    exact ⟨z, ⟨hm, L.notMem_upperSet_of_offSet (stubBox_subset_coreBox hz)
      (L.mem_offSet_of_coreBox (stubBox_subset_coreBox hz) fun h => absurd h hi.ne')⟩,
      (hup z hz hi).symm⟩
  have hlo : ∀ z ∈ R, z.im < 0 →
      σ z ∈ L.liftSet s (parity (L.num x + 1)) x (eastLow (L.turn x) (L.num x)) :=
    fun z ⟨hz, hz0⟩ hi => by
    have hm : z ∈ eastLow (L.turn x) (L.num x) :=
      mem_eastLow.2 ⟨⟨hz0, by linarith [hz.1.2]⟩, by linarith [hz.2.1], hi⟩
    exact ⟨z, ⟨hm, L.notMem_upperSet_of_offSet (stubBox_subset_coreBox hz)
      (L.mem_offSet_of_coreBox (stubBox_subset_coreBox hz) fun h => absurd h hi.ne)⟩,
      (hlow z hz hi).symm⟩
  have haxis : ∀ z ∈ R, z.im = 0 →
      σ z ∈ closure (L.liftSet s (parity (L.num x)) x eastHigh) ∧
        σ z ∈ closure (L.liftSet s (parity (L.num x + 1)) x (eastLow (L.turn x) (L.num x))) := by
    intro z hz h0
    have hR : IsOpen R := (isOpen_Ioo.reProdIm isOpen_Ioo).inter
      (isOpen_lt continuous_const Complex.continuous_re)
    have hside : ∀ S : Set ℂ, z ∈ closure S → z ∈ closure (R ∩ S) := fun S hS =>
      mem_closure_iff.2 fun o ho hzo => by
        obtain ⟨w, hw, hwS⟩ := mem_closure_iff.1 hS (o ∩ R) (ho.inter hR) ⟨hzo, hz⟩
        exact ⟨w, hw.1, hw.2, hwS⟩
    have hsc : ∀ S : Set ℂ, z ∈ closure (R ∩ S) → σ z ∈ closure (σ '' (R ∩ S)) := fun S hS =>
      ((hσ z hz.1).mono (inter_subset_left.trans inter_subset_left)).mem_closure_image hS
    have hu : z ∈ closure {w : ℂ | 0 < w.im} := by
      rw [Complex.closure_setOfPred_lt_im]
      exact h0.ge
    have hl : z ∈ closure {w : ℂ | w.im < 0} := by
      rw [Complex.closure_setOfPred_im_lt]
      exact h0.le
    refine ⟨closure_mono ?_ (hsc _ (hside _ hu)), closure_mono ?_ (hsc _ (hside _ hl))⟩
    · rintro _ ⟨w, ⟨hwR, hwi⟩, rfl⟩
      exact hhigh w hwR hwi
    · rintro _ ⟨w, ⟨hwR, hwi⟩, rfl⟩
      exact hlo w hwR hwi
  refine ⟨σ, fun z hz => ⟨hσp z hz.1, ?_⟩, haxis, fun y z h0 hz hπy hy => ?_, hV⟩
  · rcases lt_trichotomy z.im 0 with h | h | h
    · exact Or.inl (Or.inr (hlo z hz h))
    · exact Or.inr ⟨⟨z, ⟨h, hz.2, hz.1.1.2⟩, (hσp z hz.1).symm⟩, (haxis z hz h).1⟩
    · exact Or.inl (Or.inl (hhigh z hz h))
  · have hzb : z ∈ stubBox :=
      ⟨⟨by linarith [hz.1], hz.2⟩, by rw [h0]; norm_num, by rw [h0]; norm_num⟩
    exact hy.elim (fun h => hclu y h z hzb hπy) fun h => hcll y h z hzb hπy

include hs hne hall hπ in
/-- **The square across a side is open in the surface over the equator.** -/
theorem exists_isOpen_sideSet (x : X) :
    ∃ V, IsOpen V ∧ L.sideSet π s x = V ∩ π ⁻¹' equator := by
  obtain ⟨σ, hmem, -, huniq, V, hV, hVe⟩ := L.sideJoint_mem hs hne hall hπ x
  have hcont := continuous_of_isDoubleBranchedCover hπ
  obtain ⟨V₁, hV₁, hV₁e⟩ := L.isOpen_liftSet hs hne hall hcont (x := x) eastHigh_subset_coreBox
    (by rw [eastHigh_eq]; exact isOpen_Ioo.reProdIm isOpen_Ioo) (L.num x)
  obtain ⟨V₂, hV₂, hV₂e⟩ := L.isOpen_liftSet hs hne hall hcont (x := x)
    (eastLow_subset_coreBox (e := L.turn x) (n := L.num x))
    (by rw [eastLow_eq]; exact isOpen_Ioo.reProdIm isOpen_Ioo) (L.num x + 1)
  refine ⟨V₁ ∪ V₂ ∪ V, (hV₁.union hV₂).union hV, ?_⟩
  rw [union_inter_distrib_right, union_inter_distrib_right, ← hV₁e, ← hV₂e, ← hVe]
  refine Subset.antisymm ?_ (union_subset subset_union_left
    (image_subset_iff.2 fun z hz => (hmem z hz).2))
  rintro y (hy | ⟨⟨z, ⟨h0, hz⟩, e⟩, hy⟩)
  · exact Or.inl hy
  · exact Or.inr ⟨z, ⟨⟨⟨by linarith [hz.1], hz.2⟩, by rw [h0]; norm_num, by rw [h0]; norm_num⟩,
      hz.1⟩, (huniq y z h0 hz e.symm (Or.inl hy)).symm⟩

include hs hne hall hπ in
/-- **The square across a side is connected.** -/
theorem isPreconnected_sideSet (x : X) : IsPreconnected (L.sideSet π s x) := by
  obtain ⟨σ, hmem, haxis, huniq, -⟩ := L.sideJoint_mem hs hne hall hπ x
  set A := L.liftSet s (parity (L.num x)) x eastHigh with hA
  set B := L.liftSet s (parity (L.num x + 1)) x (eastLow (L.turn x) (L.num x)) with hB
  set C := π ⁻¹' (L.stripPoint x '' {z | z.im = 0 ∧ z.re ∈ Ioo 0 2}) ∩ closure A with hC
  have hz₁ : (⟨1, 0⟩ : ℂ) ∈ stubBox ∩ {z | 0 < z.re} :=
    ⟨⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩, by norm_num⟩
  have hy₁ : σ ⟨1, 0⟩ ∈ C :=
    ⟨⟨_, ⟨rfl, by norm_num⟩, (hmem _ hz₁).1.symm⟩, (haxis _ hz₁ rfl).1⟩
  have hCB : C ⊆ closure B := by
    rintro y ⟨⟨z, ⟨h0, hz⟩, e⟩, hy⟩
    rw [huniq y z h0 hz e.symm (Or.inl hy)]
    exact (haxis z ⟨⟨⟨by linarith [hz.1], hz.2⟩, by rw [h0]; norm_num, by rw [h0]; norm_num⟩,
      hz.1⟩ h0).2
  have hpre : ∀ (i : Fin 2) (S : Set ℂ), Convex ℝ S → S ⊆ coreBox → (∀ z ∈ S, z.im ≠ 0) →
      IsPreconnected (L.liftSet s i x S) := fun i S hS hSb hSi => by
    have hoff : S ⊆ L.offSet x := fun z hz =>
      L.mem_offSet_of_coreBox (hSb hz) fun h => absurd h (hSi z hz)
    rw [liftSet, L.diff_upperSet_eq hSb, inter_eq_left.2 hoff]
    exact hS.isPreconnected.image _ ((L.continuousOn_onSheet_offSet i).mono hoff)
  have hAp : IsPreconnected A := by
    refine hpre _ _ ?_ eastHigh_subset_coreBox fun z hz => (mem_eastHigh.1 hz).2.1.ne'
    rw [eastHigh_eq]
    exact ((convex_Ioo _ _).linear_preimage Complex.reLm).inter
      ((convex_Ioo _ _).linear_preimage Complex.imLm)
  have hBp : IsPreconnected B := by
    refine hpre _ _ ?_ eastLow_subset_coreBox fun z hz => (mem_eastLow.1 hz).2.2.ne
    rw [eastLow_eq]
    exact ((convex_Ioo _ _).linear_preimage Complex.reLm).inter
      ((convex_Ioo _ _).linear_preimage Complex.imLm)
  have h₁ : IsPreconnected (A ∪ C) := hAp.subset_closure subset_union_left
    (union_subset subset_closure fun y hy => hy.2)
  have h₂ : IsPreconnected (B ∪ C) := hBp.subset_closure subset_union_left
    (union_subset subset_closure hCB)
  rw [show L.sideSet π s x = (A ∪ C) ∪ (B ∪ C) by
    show A ∪ B ∪ C = _
    ext y
    simp only [mem_union]
    tauto]
  exact IsPreconnected.union _ (Or.inr hy₁) (Or.inr hy₁) h₁ h₂

include hs hne hall hc hπ in
/-- **The square across a side is closed off the circles.** -/
theorem closure_sideSet_inter_subset :
    closure (L.sideSet π s x) ∩ (π ⁻¹' equator \ ((⋃ a, range (α a)) ∪ ⋃ a, range (β a))) ⊆
      L.sideSet π s x := by
  rintro y ⟨hy, -, hoff⟩
  obtain ⟨σ, hmem, -, huniq, -⟩ := L.sideJoint_mem hs hne hall hπ x
  have hcont := continuous_of_isDoubleBranchedCover hπ
  have hcirc : ∀ {r : LowerRole (L.num x)} {z}, (r = .cross ∨ r = .leg 0) →
      π y = L.stripPoint x z → z ∈ lowerArc (L.turn x) r → False := fun hr e hz =>
    hoff (L.mem_circles_of_lowerArc hc hr e hz)
  have hjoint : ∀ z : ℂ, z.im = 0 → z.re ∈ Ioo 0 2 → π y = L.stripPoint x z →
      (y ∈ closure (L.liftSet s (parity (L.num x)) x eastHigh) ∨
        y ∈ closure (L.liftSet s (parity (L.num x + 1)) x (eastLow (L.turn x) (L.num x)))) →
      y ∈ L.sideSet π s x := fun z h0 hz e h => by
    rw [huniq y z h0 hz e h]
    exact (hmem z ⟨⟨⟨by linarith [hz.1], hz.2⟩, by rw [h0]; norm_num, by rw [h0]; norm_num⟩,
      hz.1⟩).2
  have hsub : L.sideSet π s x ⊆ closure (L.liftSet s (parity (L.num x)) x eastHigh) ∪
      closure (L.liftSet s (parity (L.num x + 1)) x (eastLow (L.turn x) (L.num x))) :=
    union_subset (union_subset_union subset_closure subset_closure)
      fun w hw => Or.inl hw.2
  rcases closure_minimal hsub (isClosed_closure.union isClosed_closure) hy with h | h
  · obtain ⟨z, hz, hπz⟩ := L.exists_mem_closure_of_mem_closure hcont
      (isBounded_coreBox.subset eastHigh_subset_coreBox)
      (P := L.liftSet s (parity (L.num x)) x eastHigh) (fun p hp => by
        obtain ⟨a, ha, -, e, -⟩ := L.exists_mem_of_mem_liftSet hs eastHigh_subset_coreBox hp
        exact ⟨a, ha, e⟩) h
    have hsheet := fun hzo => L.eq_onSheet_of_mem_closure hs hne hall hcont
      eastHigh_subset_coreBox h hπz hzo
    rcases closure_eastHigh_cases (e := L.turn x) (n := L.num x) hz with
      h' | h' | h' | ⟨h0, h'⟩ | h'
    · have hb := eastHigh_subset_coreBox h'
      have hzo := L.mem_offSet_of_coreBox (x := x) hb fun e => absurd e h'.2.1.ne'
      exact Or.inl (Or.inl ⟨z, ⟨h', L.notMem_upperSet_of_offSet hb hzo⟩, (hsheet hzo).symm⟩)
    · exact absurd h' (hcirc (Or.inl rfl) hπz)
    · exact absurd (L.mem_circles_of_upperRim hc (by simp) hπz h'
        (hsheet (L.mem_offSet_of_upperRim h'))) hoff
    · exact hjoint z h0 h' hπz (Or.inl h)
    · exact absurd h' (hcirc (Or.inr rfl) hπz)
  · obtain ⟨z, hz, hπz⟩ := L.exists_mem_closure_of_mem_closure hcont
      (isBounded_coreBox.subset eastLow_subset_coreBox)
      (P := L.liftSet s (parity (L.num x + 1)) x (eastLow (L.turn x) (L.num x))) (fun p hp => by
        obtain ⟨a, ha, -, e, -⟩ := L.exists_mem_of_mem_liftSet hs eastLow_subset_coreBox hp
        exact ⟨a, ha, e⟩) h
    have hsheet := fun hzo => L.eq_onSheet_of_mem_closure hs hne hall hcont
      eastLow_subset_coreBox h hπz hzo
    rcases closure_eastLow_cases (e := L.turn x) (n := L.num x) hz with
      h' | h' | h' | ⟨h0, h'⟩ | h'
    · have hb := eastLow_subset_coreBox h'
      have hzo := L.mem_offSet_of_coreBox (x := x) hb fun e => absurd e h'.2.1.ne
      exact Or.inl (Or.inr ⟨z, ⟨h', L.notMem_upperSet_of_offSet hb hzo⟩, (hsheet hzo).symm⟩)
    · exact absurd h' (hcirc (Or.inl rfl) hπz)
    · exact absurd (L.mem_circles_of_upperRim hc (by simp) hπz h'
        (hsheet (L.mem_offSet_of_upperRim h'))) hoff
    · exact hjoint z h0 h' hπz (Or.inr h)
    · exact absurd h' (hcirc (Or.inr rfl) hπz)

end FloerAnalysis.BDC.StripLayout

end
