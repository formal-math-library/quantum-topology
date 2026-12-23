import Canon.CobordismProgram.Chains.Proofs.Slots
import Canon.CobordismProgram.Wall.Proofs.Planar.SlabTame
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.FibrewiseCalculus
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.Occupancy
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.LocallyConstant.Basic

/-!
# The chain of a rising height over a box

A function on a box of times and parameters whose zeros rise in the last time, lie over no cut of
the first time and move along the levels is the height of one sheet with a rising wall.  Over
each parameter the slabs of the zeros between the levels at the centres of the intervals of the
last time, read between the centres of the intervals of the first one, form a chain.  It does not
depend on the parameter and is natural in the multi-index.

## Main definitions

* `CobordismProgram.Walls.Planar.IsSheetHeight I F`: the heights of sheets with rising walls.
* `CobordismProgram.Walls.Planar.readHeight`: the chain of a height at a parameter.

## Main results

* `CobordismProgram.Walls.Planar.IsSheetHeight.readHeight_eq`: constancy in the parameter.
* `CobordismProgram.Walls.Planar.IsSheetHeight.readHeight_pull`: naturality.
-/

open CategoryTheory Simplicial Opposite Set Filter Canon Canon.Bordism Topology
open CobordismLow.DimensionOne.Lists
open CobordismProgram.Chains (Walks Chain levels)
open scoped ContDiff

noncomputable section

namespace CobordismProgram.Walls.Planar

variable {n l : ℕ}

/-- A centre lies inside the span of the intervals. -/
theorem mid_mem_span (J : IntervalFamily n l) (j : Fin (n + 1)) (s : TopologicalSimplex l) :
    J.mid j s ∈ Ioo (J.lo 0 s) (J.hi (Fin.last _) s) :=
  ⟨(J.monotone_lo s (Fin.zero_le j)).trans_lt (J.mid_mem_Ioo j s).1,
    (J.mid_mem_Ioo j s).2.trans_le (J.monotone_hi s (Fin.le_last j))⟩

/-- The derivative along one time. -/
def timeSlope (i : Fin 2) (F : (Fin 2 → ℝ) × TopologicalSimplex l → ℝ)
    (q : (Fin 2 → ℝ) × TopologicalSimplex l) : ℝ :=
  fibreDeriv F q (Pi.single i 1)

/-- Along a segment in one time a function smooth along the times has that derivative. -/
theorem hasDerivAt_timeSlope {F : (Fin 2 → ℝ) × TopologicalSimplex l → ℝ}
    {U : Set ((Fin 2 → ℝ) × TopologicalSimplex l)} (hF : IsSmoothAlongFibres F U) (i : Fin 2)
    {t : Fin 2 → ℝ} {s : TopologicalSimplex l} (ht : (t, s) ∈ U) :
    HasDerivAt (fun c ↦ F (Function.update t i c, s)) (timeSlope i F (t, s)) (t i) := by
  have h₁ : HasFDerivAt (fun e ↦ F (e, s)) (fibreDeriv F (t, s)) (Function.update t i (t i)) := by
    rw [Function.update_eq_self]
    exact hF.hasFDerivAt ht
  exact h₁.comp_hasDerivAt (t i) (_root_.hasDerivAt_update t i (t i))

variable {q q' : (Fin 2 → SimplexCategory)ᵒᵖ} {a b : SimplexCategory}

/-- **Heights of sheets with rising walls**: the zeros rise in the last time, avoid the cuts of
the first and move along the levels inside those of the last. -/
structure IsSheetHeight (I : IntervalGrid (fun i ↦ (q.unop i).len) l)
    (F : (Fin 2 → ℝ) × TopologicalSimplex l → ℝ) : Prop where
  /-- Smooth along the times over the box. -/
  smooth : IsSmoothAlongFibres F I.box
  /-- At its zeros the function increases in the last time. -/
  rises : ∀ z ∈ I.box, F z = 0 → 0 < timeSlope 1 F z
  /-- No zero lies over a cut of the first time. -/
  cut₀ : ∀ z ∈ I.box, ∀ i, z.1 0 ∈ Icc ((I 0).lo i z.2) ((I 0).hi i z.2) → F z ≠ 0
  /-- Inside a cut of the last time the zeros are graphs over it. -/
  cut₁ : ∀ z ∈ I.box, ∀ j, z.1 1 ∈ Icc ((I 1).lo j z.2) ((I 1).hi j z.2) → F z = 0 →
    timeSlope 0 F z ≠ 0

variable (I : IntervalGrid (fun i ↦ (q.unop i).len) l)
  (F : (Fin 2 → ℝ) × TopologicalSimplex l → ℝ)

/-- The place at a time on a level, the levels numbered from the top. -/
def levelPoint (x : ℝ × TopologicalSimplex l) (j : Fin ((q.unop 1).len + 1)) :
    (Fin 2 → ℝ) × TopologicalSimplex l :=
  (![x.1, IntervalFamily.mid (I 1) j.rev x.2], x.2)

/-- The values on the levels. -/
def levelValues (x : ℝ × TopologicalSimplex l) (j : Fin ((q.unop 1).len + 1)) : ℝ :=
  F (levelPoint I x j)

/-- The slopes along the levels. -/
def levelSlopes (x : ℝ × TopologicalSimplex l) (j : Fin ((q.unop 1).len + 1)) : ℝ :=
  timeSlope 0 F (levelPoint I x j)

/-- The first times inside the box. -/
def timeSpan : Set (ℝ × TopologicalSimplex l) :=
  {x | x.1 ∈ Ioo ((I 0).lo 0 x.2) ((I 0).hi (Fin.last _) x.2)}

/-- The places on the levels are in the box. -/
theorem levelPoint_mem {x : ℝ × TopologicalSimplex l} (hx : x ∈ timeSpan I)
    (j : Fin ((q.unop 1).len + 1)) : levelPoint I x j ∈ I.box :=
  Fin.forall_fin_two.2 ⟨hx, mid_mem_span (I 1) j.rev x.2⟩

/-- Between two centres of the first direction times are inside the box. -/
theorem mem_timeSpan {s : TopologicalSimplex l} {i i' : Fin ((q.unop 0).len + 1)} {t : ℝ}
    (ht : t ∈ Icc (IntervalFamily.mid (I 0) i s) (IntervalFamily.mid (I 0) i' s)) :
    (t, s) ∈ timeSpan I :=
  ⟨(mid_mem_span (I 0) i s).1.trans_le ht.1, ht.2.trans_lt (mid_mem_span (I 0) i' s).2⟩

/-- The side of the wall on which a cut of the first time lies. -/
def sideAt (i : Fin ((q.unop 0).len + 1)) (s : TopologicalSimplex l) : Walks (q.unop 1).len :=
  ⟨decide (0 < levelValues I F (IntervalFamily.mid (I 0) i s, s) 0)⟩

variable {I F}

namespace IsSheetHeight

/-- Along a segment inside the box in the last time the height has the derivative. -/
theorem hasDerivAt_update (h : IsSheetHeight I F) (i : Fin 2) {t : Fin 2 → ℝ}
    {s : TopologicalSimplex l} (ht : (t, s) ∈ I.box) :
    HasDerivAt (fun c ↦ F (Function.update t i c, s)) (timeSlope i F (t, s)) (t i) :=
  hasDerivAt_timeSlope h.smooth i ht

variable (h : IsSheetHeight I F)

include h in
/-- Above a zero or a positive value, in the last time, the height is positive. -/
theorem pos_of_lt {t c c' : ℝ} {s : TopologicalSimplex l} (hcc : c < c')
    (hbox : ∀ x ∈ Icc c c', (![t, x], s) ∈ I.box) (hc : 0 ≤ F (![t, c], s)) :
    0 < F (![t, c'], s) := by
  have hd : ∀ x ∈ Icc c c', HasDerivAt (fun y ↦ F (![t, y], s)) (timeSlope 1 F (![t, x], s)) x :=
    fun x hx ↦ by
      have e : ∀ y : ℝ, Function.update ![t, x] 1 y = ![t, y] := fun y ↦
        funext (Fin.forall_fin_two.2 ⟨by simp, by simp⟩)
      simpa [e] using h.hasDerivAt_update 1 (hbox x hx)
  have key : ∀ x ∈ Icc c c', 0 < F (![t, x], s) → 0 < F (![t, c'], s) := fun x hx hpos ↦
    pos_of_forall_zero_deriv_pos hx.2 (fun y hy ↦ hd y ⟨hx.1.trans hy.1, hy.2⟩)
      (fun y hy e ↦ h.rises _ (hbox y ⟨hx.1.trans hy.1, hy.2⟩) e) hpos
  rcases hc.eq_or_lt with e | e
  · have hs : ∀ᶠ x in 𝓝[>] c, 0 < slope (fun y ↦ F (![t, y], s)) c x :=
      ((hd c (left_mem_Icc.2 hcc.le)).tendsto_slope.mono_left
        (nhdsWithin_mono _ fun x hx ↦ ne_of_gt hx)).eventually
          (eventually_gt_nhds (h.rises _ (hbox c (left_mem_Icc.2 hcc.le)) e.symm))
    obtain ⟨x, hsx, hxc, hxc'⟩ := (hs.and (Ioo_mem_nhdsGT hcc)).exists
    refine key x ⟨hxc.le, hxc'.le⟩ ?_
    rw [slope_def_field, ← e, sub_zero] at hsx
    exact (div_pos_iff_of_pos_right (sub_pos.2 hxc)).1 hsx
  · exact key c (left_mem_Icc.2 hcc.le) e

include h in
/-- A level with a value not negative has all higher levels positive. -/
theorem levelValues_pos {x : ℝ × TopologicalSimplex l} (hx : x ∈ timeSpan I)
    {i j : Fin ((q.unop 1).len + 1)} (hlt : IntervalFamily.mid (I 1) j.rev x.2 < IntervalFamily.mid
      (I 1) i.rev x.2)
    (hj : 0 ≤ levelValues I F x j) : 0 < levelValues I F x i :=
  h.pos_of_lt hlt (fun _ hc ↦ Fin.forall_fin_two.2 ⟨hx,
    (mid_mem_span (I 1) j.rev x.2).1.trans_le hc.1,
    hc.2.trans_lt (mid_mem_span (I 1) i.rev x.2).2⟩) hj

include h in
/-- **The values on the levels form a slab curve.** -/
theorem isSlabCurve : IsSlabCurve (timeSpan I) (levelValues I F) (levelSlopes I F) where
  isOpen := (isOpen_lt (((I 0).continuous_lo 0).comp continuous_snd) continuous_fst).inter
    (isOpen_lt continuous_fst (((I 0).continuous_hi _).comp continuous_snd))
  continuousOn := by
    refine continuousOn_pi.2 fun j ↦ h.smooth.continuousOn.comp ?_ fun x hx ↦ levelPoint_mem I hx j
    refine Continuous.continuousOn (.prodMk (continuous_pi (Fin.forall_fin_two.2 ?_))
        continuous_snd)
    exact ⟨continuous_fst, (IntervalFamily.continuous_mid (I 1) j.rev).comp continuous_snd⟩
  continuousOn_deriv := by
    refine continuousOn_pi.2 fun j ↦ ((h.smooth.fibreDeriv I.isOpen_box).continuousOn.clm_apply
      continuousOn_const).comp ?_ fun x hx ↦ levelPoint_mem I hx j
    refine Continuous.continuousOn (.prodMk (continuous_pi (Fin.forall_fin_two.2 ?_))
        continuous_snd)
    exact ⟨continuous_fst, (IntervalFamily.continuous_mid (I 1) j.rev).comp continuous_snd⟩
  hasDerivAt x hx j := by
    have e : ∀ y : ℝ, Function.update ![x.1, IntervalFamily.mid (I 1) j.rev x.2] 0 y =
        ![y, IntervalFamily.mid (I 1) j.rev x.2] := fun y ↦ funext (Fin.forall_fin_two.2
          ⟨by simp, by simp⟩)
    simpa [levelValues, levelSlopes, levelPoint, e] using
      h.hasDerivAt_update 0 (levelPoint_mem I hx j)
  lower x hx i j hij hj := by
    rcases (IntervalFamily.monotone_mid (I 1) x.2 (Fin.rev_le_rev.2 hij)).lt_or_eq with hlt | heq
    · exact h.levelValues_pos hx hlt hj.le
    · have : levelPoint I x i = levelPoint I x j := by
        simp only [levelPoint]
        rw [show IntervalFamily.mid (I 1) i.rev x.2 = IntervalFamily.mid (I 1) j.rev x.2
            from heq.symm]
      simpa [levelValues, this] using hj
  transverse x hx := by
    by_cases hz : ∃ j, levelValues I F x j = 0
    · obtain ⟨j, hj⟩ := hz
      refine ⟨levelSlopes I F x j, fun i hi ↦ ?_⟩
      have heq : IntervalFamily.mid (I 1) i.rev x.2 = IntervalFamily.mid (I 1) j.rev x.2 := by
        rcases lt_trichotomy (IntervalFamily.mid (I 1) i.rev x.2) (IntervalFamily.mid (I 1) j.rev
            x.2) with e | e | e
        · exact absurd hj (h.levelValues_pos hx e hi.ge).ne'
        · exact e
        · exact absurd hi (h.levelValues_pos hx e hj.ge).ne'
      have : levelPoint I x i = levelPoint I x j := by simp only [levelPoint, heq]
      rw [show levelSlopes I F x i = levelSlopes I F x j from congrArg (timeSlope 0 F) this]
      exact mul_self_pos.2
        (h.cut₁ _ (levelPoint_mem I hx j) j.rev (Ioo_subset_Icc_self (IntervalFamily.mid_mem_Ioo
          (I 1) j.rev x.2)) hj)
    · exact ⟨1, fun j hj ↦ absurd ⟨j, hj⟩ hz⟩

include h in
/-- Over a cut of the first time no level meets the wall. -/
theorem isOffLevels_centre (i : Fin ((q.unop 0).len + 1)) (s : TopologicalSimplex l) :
    IsOffLevels (levelValues I F) (IntervalFamily.mid (I 0) i s, s) := fun j ↦
  h.cut₀ _ (levelPoint_mem I (mem_timeSpan I (left_mem_Icc.2 le_rfl)) j) i
    (Ioo_subset_Icc_self (IntervalFamily.mid_mem_Ioo (I 0) i s))

include h in
/-- Over a cut of the first time all levels are on one side. -/
theorem pos_iff_pos_centre (i : Fin ((q.unop 0).len + 1)) (s : TopologicalSimplex l)
    (j j' : Fin ((q.unop 1).len + 1)) :
    0 < levelValues I F (IntervalFamily.mid (I 0) i s, s) j →
      0 < levelValues I F (IntervalFamily.mid (I 0) i s, s) j' := by
  intro hj
  set t := IntervalFamily.mid (I 0) i s
  have hx : (t, s) ∈ timeSpan I := mem_timeSpan I (left_mem_Icc.2 le_rfl)
  set c := IntervalFamily.mid (I 1) j.rev s
  set c' := IntervalFamily.mid (I 1) j'.rev s
  have hbox : ∀ x ∈ uIcc c c', (![t, x], s) ∈ I.box := fun x hx' ↦ Fin.forall_fin_two.2 ⟨hx,
    ordConnected_Ioo.uIcc_subset (mid_mem_span (I 1) j.rev s)
      (mid_mem_span (I 1) j'.rev s) hx'⟩
  have hcont : ContinuousOn (fun x ↦ F (![t, x], s)) (uIcc c c') :=
    h.smooth.continuousOn.comp
      (Continuous.continuousOn (.prodMk (continuous_pi (Fin.forall_fin_two.2
        ⟨continuous_const, continuous_id⟩)) continuous_const)) hbox
  by_contra hj'
  obtain ⟨x, hx', hx0⟩ := intermediate_value_uIcc hcont
    (show (0 : ℝ) ∈ uIcc (F (![t, c], s)) (F (![t, c'], s)) from
      mem_uIcc.2 (Or.inr ⟨not_lt.1 hj', hj.le⟩))
  exact h.cut₀ _ (hbox x hx') i (Ioo_subset_Icc_self (IntervalFamily.mid_mem_Ioo (I 0) i s)) hx0

include h in
/-- The slab over a cut of the first time is the outer one of its side. -/
theorem slabAt_centre (i : Fin ((q.unop 0).len + 1)) (s : TopologicalSimplex l) :
    slabAt (levelValues I F) s (IntervalFamily.mid (I 0) i s) = (sideAt I F i s).slab := by
  unfold slabAt positiveCount Walks.slab sideAt
  by_cases h0 : 0 < levelValues I F (IntervalFamily.mid (I 0) i s, s) 0
  · rw [Finset.filter_true_of_mem fun j _ ↦ h.pos_iff_pos_centre i s 0 j h0]
    simp [h0]
  · rw [Finset.filter_false_of_mem fun j _ hj ↦ h0 (h.pos_iff_pos_centre i s j 0 hj)]
    simp [h0]

include h in
/-- Between two cuts of the first time the slabs are read. -/
theorem isReadable_centre (s : TopologicalSimplex l) {i i' : Fin ((q.unop 0).len + 1)}
    (hii : i ≤ i') :
    IsReadable (slabAt (levelValues I F) s) (IntervalFamily.mid (I 0) i s) (IntervalFamily.mid
      (I 0) i' s) :=
  h.isSlabCurve.isReadable (IntervalFamily.monotone_mid (I 0) s hii) (fun _ ht ↦ mem_timeSpan I ht)
    (h.isOffLevels_centre i s) (h.isOffLevels_centre i' s)

end IsSheetHeight

open IsSheetHeight in
/-- **The chain of a height at a parameter.** -/
def readHeight (h : IsSheetHeight I F) (s : TopologicalSimplex l) : Chain q where
  obj i := sideAt I F i s
  map {i j} u := ⟨readBetween _ (slabAt (levelValues I F) s) (IntervalFamily.mid (I 0) i s)
    (IntervalFamily.mid (I 0) j s),
    by
      rw [← h.slabAt_centre i s, ← h.slabAt_centre j s]
      exact walk_readBetween (slabAt_le _ s) (h.isReadable_centre s u.le)⟩
  map_id i := Walks.hom_ext (readBetween_self (slabAt_le _ s) _)
  map_comp {i j j'} u v := Walks.hom_ext
    (readBetween_append (slabAt_le _ s) (h.isReadable_centre s u.le) (h.isReadable_centre s v.le))

namespace IsSheetHeight

variable (h : IsSheetHeight I F)

/-- The crossings of a part of the chain of a height. -/
@[simp]
theorem val_map_readHeight (s : TopologicalSimplex l) {i j : Fin ((q.unop 0).len + 1)}
    (u : i ⟶ j) : ((readHeight h s).map u).1 =
      readBetween _ (slabAt (levelValues I F) s) (IntervalFamily.mid (I 0) i s) (IntervalFamily.mid
        (I 0) j s) :=
  rfl

/-- **The chain of a height does not depend on the parameter.** -/
theorem readHeight_eq (s s' : TopologicalSimplex l) : readHeight h s = readHeight h s' := by
  have : PreconnectedSpace (TopologicalSimplex l) :=
    Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin (l + 1))).isPreconnected
  suffices hloc : IsLocallyConstant (readHeight h) from hloc.apply_eq_of_preconnectedSpace s s'
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun s₀ ↦ ?_
  have hside : ∀ᶠ s in 𝓝 s₀, (0 < levelValues I F (IntervalFamily.mid (I 0) 0 s, s) 0 ↔
      0 < levelValues I F (IntervalFamily.mid (I 0) 0 s₀, s₀) 0) := by
    have hc : ContinuousAt (fun s ↦ levelValues I F (IntervalFamily.mid (I 0) 0 s, s) 0) s₀ :=
      ContinuousAt.comp (x := s₀) (f := fun s ↦ (IntervalFamily.mid (I 0) 0 s, s))
        ((continuous_apply (0 : Fin ((q.unop 1).len + 1))).continuousAt.comp
          (h.isSlabCurve.continuousOn.continuousAt (h.isSlabCurve.isOpen.mem_nhds
            (mem_timeSpan I (left_mem_Icc.2 le_rfl)))))
        ((IntervalFamily.continuous_mid (I 0) 0).prodMk continuous_id).continuousAt
    rcases (h.isOffLevels_centre 0 s₀ 0).lt_or_gt with e | e
    · exact (hc.eventually (eventually_lt_nhds e)).mono fun _ hs ↦
        iff_of_false hs.not_gt e.not_gt
    · exact (hc.eventually (eventually_gt_nhds e)).mono fun _ hs ↦ iff_of_true hs e
  have hread : ∀ᶠ s in 𝓝 s₀, ∀ i,
      readBetween _ (slabAt (levelValues I F) s) (IntervalFamily.mid (I 0) 0 s)
        (IntervalFamily.mid (I 0) i s) =
        readBetween _ (slabAt (levelValues I F) s₀) (IntervalFamily.mid (I 0) 0 s₀)
          (IntervalFamily.mid (I 0) i s₀) :=
    eventually_all.2 fun i ↦ h.isSlabCurve.eventually_readBetween_eq
      (IntervalFamily.continuous_mid (I 0) 0).continuousAt (IntervalFamily.continuous_mid
        (I 0) i).continuousAt
      (fun s ↦ IntervalFamily.monotone_mid (I 0) s (Fin.zero_le i)) (fun _ ht ↦ mem_timeSpan I ht)
      (h.isOffLevels_centre 0 s₀) (h.isOffLevels_centre i s₀)
  filter_upwards [hside, hread] with s hs hr
  exact CobordismProgram.Chains.Chain.ext_of_val
    (show decide _ = decide _ by simp only [hs]) hr

end IsSheetHeight

/-- The height pulled back along maps of levels and parameters. -/
theorem IsSheetHeight.pull {I : IntervalGrid (fun i ↦ (q.unop i).len) b.len}
    {F : (Fin 2 → ℝ) × TopologicalSimplex b.len → ℝ} (h : IsSheetHeight I F) (g : q ⟶ q')
    (f : a ⟶ b) :
    IsSheetHeight (I.reindex (fun i ↦ (g.unop i).toOrderHom) f)
      fun z ↦ F (z.1, TopologicalSimplex.map f z.2) where
  smooth := (h.smooth.pullback (TopologicalSimplex.map f).continuous).mono fun _ hz ↦
    I.mapsTo_box_reindex _ f hz
  rises _ hz := h.rises _ (I.mapsTo_box_reindex _ f hz)
  cut₀ _ hz _ hi := h.cut₀ _ (I.mapsTo_box_reindex _ f hz) _ hi
  cut₁ _ hz _ hj := h.cut₁ _ (I.mapsTo_box_reindex _ f hz) _ hj

/-- **The chain of a pulled back height is the image of the chain.** -/
theorem IsSheetHeight.readHeight_pull {I : IntervalGrid (fun i ↦ (q.unop i).len) b.len}
    {F : (Fin 2 → ℝ) × TopologicalSimplex b.len → ℝ} (h : IsSheetHeight I F) (g : q ⟶ q')
    (f : a ⟶ b) (s : TopologicalSimplex a.len) :
    readHeight (h.pull g f) s = (readHeight h (TopologicalSimplex.map f s)).pull g := by
  set s' := TopologicalSimplex.map f s
  set F' : (Fin 2 → ℝ) × TopologicalSimplex a.len → ℝ :=
    fun z ↦ F (z.1, TopologicalSimplex.map f z.2)
  set I' := I.reindex (fun i ↦ (g.unop i).toOrderHom) f
  have hv : ∀ t, levelValues I' F' (t, s) =
      levelValues I F (t, s') ∘ levels (g.unop 1) := fun t ↦ funext fun j ↦ by
    simp [levelValues, levelPoint, I', F', IntervalGrid.reindex, IntervalFamily.reindex,
        IntervalFamily.mid,
      levels, s']
  have hc : ∀ i, IntervalFamily.mid (I' 0) i s = IntervalFamily.mid (I 0)
      ((g.unop 0).toOrderHom i) s' :=
    fun i ↦ rfl
  have hslab : ∀ t, (t, s') ∈ timeSpan I → slabAt (levelValues I' F') s t =
      slabMap (levels (g.unop 1)) (slabAt (levelValues I F) s' t) := fun t ht ↦ by
    rw [slabAt, hv, positiveCount_comp (h.isSlabCurve.lower _ ht), slabAt]
  refine CobordismProgram.Chains.Chain.ext_of_val ?_ fun i ↦ ?_
  · change decide _ = decide _
    rw [decide_eq_decide, hc, hv]
    exact ⟨h.pos_iff_pos_centre _ _ _ 0, h.pos_iff_pos_centre _ _ 0 _⟩
  · change readBetween _ _ _ _ = pullSeq (levels (g.unop 1)) (readBetween _ _ _ _)
    have hle : (g.unop 0).toOrderHom 0 ≤ (g.unop 0).toOrderHom i :=
      (g.unop 0).toOrderHom.monotone (Fin.zero_le i)
    obtain ⟨P, hP, hPb, hPa⟩ := h.isReadable_centre s' hle
    rw [hc, hc]
    erw [pullSeq_readBetween (slabAt_le _ s') _ ⟨P, hP, hPb, hPa⟩]
    have hmem : ∀ t ∈ Icc (IntervalFamily.mid (I 0) ((g.unop 0).toOrderHom 0) s')
        (IntervalFamily.mid (I 0) ((g.unop 0).toOrderHom i) s'), slabAt (levelValues I' F') s t =
        (slabMap (levels (g.unop 1)) ∘ slabAt (levelValues I F) s') t :=
      fun t ht ↦ hslab t (mem_timeSpan I ht)
    exact (readBetween_congr (fun _ ↦ slabMap_le _ _) (slabAt_le _ s) (fun t ht ↦ (hmem t ht).symm)
      ⟨P, hP.comp (slabMap_mono _), hPb, hPa⟩).symm

end CobordismProgram.Walls.Planar
