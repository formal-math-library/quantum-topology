import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Figure.Basic
import Canon.Lemmas.Jordan.Arc
import Canon.Lemmas.Topology.InvarianceOfDomainPlane

/-!
# The ends of the bands on the circles of the nodes

The end segment of a band is an arc on the circle of its node.  A node and the start of a band
that ends on it together form a strip around the inner points of the segment.

## Main definitions and results

* `Canon.ShadowRow.RibbonFigure.endPoint`: a point of an end segment in the chart of its node;
* `Canon.ShadowRow.RibbonFigure.turnNodes`: some nodes reparametrised by the conjugation;
* `Canon.ShadowRow.RibbonFigure.endStrip`: the strip across an end segment, injective and
  continuous on an open square.
-/

open Set Metric Function
open scoped ComplexConjugate

noncomputable section

namespace Canon.ShadowRow

/-- The transverse parameter of an end, seen so that all ends of a band leave the node the same
way round. -/
def endSign (b : Bool) (a : ℝ) : ℝ := cond b (-a) a

theorem endSign_mem {b : Bool} {a : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1) :
    endSign b a ∈ Icc (-1 : ℝ) 1 := by
  cases b <;> simp only [endSign, cond, mem_Icc] at * <;> constructor <;> linarith [ha.1, ha.2]

@[simp]
theorem endSign_endSign (b : Bool) (a : ℝ) : endSign b (endSign b a) = a := by
  cases b <;> simp [endSign]

@[simp]
theorem endSign_zero (b : Bool) : endSign b 0 = 0 := by cases b <;> simp [endSign]

theorem continuous_endSign (b : Bool) : Continuous (endSign b) := by
  cases b
  · exact continuous_id
  · exact continuous_neg

theorem end_mem_bandDomain {b : Bool} {a : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1) :
    ((endTime b, a) : ℝ × ℝ) ∈ bandDomain :=
  ⟨endTime_mem b, ha⟩

theorem bandFlip_end (s : Bool) (b : Bool) (a : ℝ) :
    bandFlip s (endTime b, a) = (endTime b, cond s (-a) a) := rfl

/-- The conjugation, or nothing. -/
def conjIf (s : Bool) (z : ℂ) : ℂ := cond s (conj z) z

theorem continuous_conjIf (s : Bool) : Continuous (conjIf s) := by
  cases s
  · exact continuous_id
  · exact Complex.continuous_conj

@[simp]
theorem conjIf_conjIf (s : Bool) (z : ℂ) : conjIf s (conjIf s z) = z := by
  cases s <;> simp [conjIf]

@[simp]
theorem norm_conjIf (s : Bool) (z : ℂ) : ‖conjIf s z‖ = ‖z‖ := by
  cases s <;> simp [conjIf]

theorem conjIf_mem_closedBall {s : Bool} {z : ℂ} :
    conjIf s z ∈ closedBall (0 : ℂ) 1 ↔ z ∈ closedBall (0 : ℂ) 1 := by
  simp

theorem conjIf_mem_sphere {s : Bool} {z : ℂ} :
    conjIf s z ∈ sphere (0 : ℂ) 1 ↔ z ∈ sphere (0 : ℂ) 1 := by
  simp

namespace RibbonFigure

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {N B : Type*}
  (F : RibbonFigure X N B)

/-- A point of an end segment of a band in the chart of the node there. -/
def endPoint (e : B) (b : Bool) (a : ℝ) : ℂ :=
  invFunOn (F.node (F.ends e b)) (closedBall 0 1) (F.band e (endTime b, a))

variable {F} {e : B} {b : Bool} {a : ℝ}

theorem endPoint_spec (F : RibbonFigure X N B) (e : B) (b : Bool) (ha : a ∈ Icc (-1 : ℝ) 1) :
    F.endPoint e b a ∈ sphere (0 : ℂ) 1 ∧
      F.node (F.ends e b) (F.endPoint e b a) = F.band e (endTime b, a) := by
  obtain ⟨z, hz, hze⟩ := F.band_end e b a ha
  have : F.endPoint e b a = z := by
    rw [endPoint, ← hze]
    exact (F.injOn_node _).leftInvOn_invFunOn (sphere_subset_closedBall hz)
  rw [this]
  exact ⟨hz, hze⟩

theorem endPoint_mem (F : RibbonFigure X N B) (e : B) (b : Bool) (ha : a ∈ Icc (-1 : ℝ) 1) :
    F.endPoint e b a ∈ sphere (0 : ℂ) 1 :=
  (F.endPoint_spec e b ha).1

theorem node_endPoint (F : RibbonFigure X N B) (e : B) (b : Bool) (ha : a ∈ Icc (-1 : ℝ) 1) :
    F.node (F.ends e b) (F.endPoint e b a) = F.band e (endTime b, a) :=
  (F.endPoint_spec e b ha).2

theorem endPoint_eq {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1)
    (h : F.node (F.ends e b) z = F.band e (endTime b, a)) : F.endPoint e b a = z := by
  rw [endPoint, ← h]
  exact (F.injOn_node _).leftInvOn_invFunOn hz

theorem continuousOn_endPoint [T2Space X] (F : RibbonFigure X N B) (e : B) (b : Bool) :
    ContinuousOn (F.endPoint e b) (Icc (-1) 1) := by
  refine (Jordan.continuousOn_invFunOn (isCompact_closedBall _ _) (F.continuousOn_node _)
    (F.injOn_node _)).comp ((F.continuousOn_band e).comp (by fun_prop)
      fun a ha => end_mem_bandDomain ha) fun a ha => ?_
  obtain ⟨z, hz, hze⟩ := F.band_end e b a ha
  exact ⟨z, sphere_subset_closedBall hz, hze⟩

/-- End segments at one node are disjoint and injectively parametrised. -/
theorem endPoint_inj {f : B} {c : Bool} {a' : ℝ} (hn : F.ends e b = F.ends f c)
    (ha : a ∈ Icc (-1 : ℝ) 1) (ha' : a' ∈ Icc (-1 : ℝ) 1)
    (h : F.endPoint e b a = F.endPoint f c a') : e = f ∧ b = c ∧ a = a' := by
  have h1 : F.band e (endTime b, a) = F.band f (endTime c, a') := by
    rw [← F.node_endPoint e b ha, ← F.node_endPoint f c ha', hn, h]
  have hef : e = f := by
    by_contra hne
    exact disjoint_left.1 (F.disjoint_band hne) ⟨_, end_mem_bandDomain ha, rfl⟩
      ⟨_, end_mem_bandDomain ha', h1.symm⟩
  subst hef
  have h2 := F.injOn_band e (end_mem_bandDomain ha) (end_mem_bandDomain ha') h1
  refine ⟨rfl, ?_, congrArg Prod.snd h2⟩
  have := congrArg Prod.fst h2
  cases b <;> cases c <;> simp [endTime] at this ⊢

theorem injOn_endPoint (F : RibbonFigure X N B) (e : B) (b : Bool) :
    InjOn (F.endPoint e b) (Icc (-1) 1) := fun _ ha _ ha' h => (endPoint_inj rfl ha ha' h).2.2

theorem map_endPoint {g : X → Y} (hc : ContinuousOn g F.support) (hi : InjOn g F.support)
    (ha : a ∈ Icc (-1 : ℝ) 1) : (F.map g hc hi).endPoint e b a = F.endPoint e b a :=
  endPoint_eq (sphere_subset_closedBall (F.endPoint_mem e b ha))
    (congrArg g (F.node_endPoint e b ha))

theorem flip_endPoint (σ : B → Bool) :
    (F.flip σ).endPoint e b a = F.endPoint e b (cond (σ e) (-a) a) := rfl

theorem part_endPoint {Q : Set N} {P : Set B} (h : ∀ e ∈ P, ∀ b, F.ends e b ∈ Q) (e : P) :
    (F.part Q P h).endPoint e b a = F.endPoint e b a := rfl

/-- The figure with the nodes marked by `τ` reparametrised by the conjugation. -/
@[simps]
def turnNodes (F : RibbonFigure X N B) (τ : N → Bool) : RibbonFigure X N B where
  node n := F.node n ∘ conjIf (τ n)
  band := F.band
  ends := F.ends
  continuousOn_node n := (F.continuousOn_node n).comp (continuous_conjIf _).continuousOn
    fun _ hz => conjIf_mem_closedBall.2 hz
  injOn_node n z hz w hw h := by
    simpa using congrArg (conjIf (τ n))
      (F.injOn_node n (conjIf_mem_closedBall.2 hz) (conjIf_mem_closedBall.2 hw) h)
  continuousOn_band := F.continuousOn_band
  injOn_band := F.injOn_band
  disjoint_node m n h := (F.disjoint_node h).mono
    (by rw [image_comp]; exact image_mono (image_subset_iff.2 fun _ => conjIf_mem_closedBall.2))
    (by rw [image_comp]; exact image_mono (image_subset_iff.2 fun _ => conjIf_mem_closedBall.2))
  disjoint_band := F.disjoint_band
  band_end e b a ha := by
    obtain ⟨z, hz, hze⟩ := F.band_end e b a ha
    exact ⟨conjIf (τ (F.ends e b)) z, conjIf_mem_sphere.2 hz, by simpa using hze⟩
  band_node e n x hx hm := by
    obtain ⟨z, hz, hze⟩ := hm
    exact F.band_node e n x hx ⟨_, conjIf_mem_closedBall.2 hz, hze⟩

theorem turnNodes_endPoint {τ : N → Bool} (ha : a ∈ Icc (-1 : ℝ) 1) :
    (F.turnNodes τ).endPoint e b a = conjIf (τ (F.ends e b)) (F.endPoint e b a) :=
  endPoint_eq (conjIf_mem_closedBall.2 (sphere_subset_closedBall (F.endPoint_mem e b ha)))
    (by simpa using F.node_endPoint e b ha)

/-! ### The strip across an end segment -/

/-- The open square that parametrises the strip. -/
def stripDomain : Set ℂ := {z | z.re ∈ Ioo (-1 : ℝ) 1 ∧ z.im ∈ Ioo (-1 : ℝ) 1}

theorem isOpen_stripDomain : IsOpen stripDomain :=
  (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im)

theorem convex_stripDomain : Convex ℝ stripDomain :=
  ((convex_Ioo _ _).linear_preimage Complex.reLm).inter
    ((convex_Ioo _ _).linear_preimage Complex.imLm)

/-- The parameters of the band side of the strip. -/
def stripBand (b : Bool) (z : ℂ) : ℝ × ℝ := (endTime b + endSign b z.re, endSign b z.im)

theorem stripBand_mem {b : Bool} {z : ℂ} (hz : z ∈ stripDomain) (h0 : 0 ≤ z.re) :
    stripBand b z ∈ bandDomain := by
  refine ⟨?_, endSign_mem ⟨hz.2.1.le, hz.2.2.le⟩⟩
  have := hz.1.2
  cases b <;> simp [stripBand, endTime, endSign] <;> constructor <;> linarith

/-- The strip across an end: the node on one side, the band on the other. -/
def endStrip (F : RibbonFigure X N B) (e : B) (b : Bool) (z : ℂ) : X :=
  if z.re ≤ 0 then F.node (F.ends e b) ((1 + z.re : ℝ) * F.endPoint e b (endSign b z.im))
  else F.band e (stripBand b z)

theorem stripBand_of_re_eq_zero {b : Bool} {z : ℂ} (h : z.re = 0) :
    stripBand b z = (endTime b, endSign b z.im) := by
  simp [stripBand, h]

theorem norm_strip_radius {z : ℂ} (hz : z ∈ stripDomain) (ha : a ∈ Icc (-1 : ℝ) 1)
    (F : RibbonFigure X N B) (e : B) (b : Bool) :
    ‖((1 + z.re : ℝ) : ℂ) * F.endPoint e b a‖ = 1 + z.re := by
  rw [norm_mul, mem_sphere_zero_iff_norm.1 (F.endPoint_mem e b ha), mul_one, Complex.norm_real,
    Real.norm_of_nonneg (by linarith [hz.1.1])]

theorem strip_radius_mem {z : ℂ} (hz : z ∈ stripDomain) (h0 : z.re ≤ 0)
    (F : RibbonFigure X N B) (e : B) (b : Bool) :
    ((1 + z.re : ℝ) : ℂ) * F.endPoint e b (endSign b z.im) ∈ closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall_zero_iff,
    norm_strip_radius hz (endSign_mem ⟨hz.2.1.le, hz.2.2.le⟩) F e b]
  linarith

theorem continuousOn_endStrip [T2Space X] (F : RibbonFigure X N B) (e : B) (b : Bool) :
    ContinuousOn (F.endStrip e b) stripDomain := by
  have hcl₁ : closure {z : ℂ | z.re ≤ 0} = {z : ℂ | z.re ≤ 0} :=
    (isClosed_le Complex.continuous_re continuous_const).closure_eq
  have hfr : ∀ z ∈ frontier {z : ℂ | z.re ≤ 0}, z.re = 0 := fun z hz =>
    frontier_le_subset_eq Complex.continuous_re continuous_const hz
  refine ContinuousOn.if (fun z hz => ?_) ?_ ?_
  · have h0 := hfr z hz.2
    rw [stripBand_of_re_eq_zero h0, h0, ← F.node_endPoint e b
      (endSign_mem ⟨hz.1.2.1.le, hz.1.2.2.le⟩)]
    simp
  · rw [hcl₁]
    refine (F.continuousOn_node _).comp ?_ fun z hz => strip_radius_mem hz.1 hz.2 F e b
    exact ((Complex.continuous_ofReal.comp
      (continuous_const.add Complex.continuous_re)).continuousOn).mul
      ((F.continuousOn_endPoint e b).comp
        ((continuous_endSign b).comp Complex.continuous_im).continuousOn
          fun z hz => endSign_mem ⟨hz.1.2.1.le, hz.1.2.2.le⟩)
  · refine (F.continuousOn_band e).comp ?_ fun z hz => stripBand_mem hz.1 ?_
    · exact ((continuous_const.add ((continuous_endSign b).comp Complex.continuous_re)).prodMk
        ((continuous_endSign b).comp Complex.continuous_im)).continuousOn
    · have h := hz.2
      have hsub : closure {z : ℂ | ¬z.re ≤ 0} ⊆ {z | 0 ≤ z.re} :=
        closure_minimal (fun w hw => (not_le.1 hw).le)
          (isClosed_le continuous_const Complex.continuous_re)
      exact hsub h

theorem injOn_endStrip (F : RibbonFigure X N B) (e : B) (b : Bool) :
    InjOn (F.endStrip e b) stripDomain := by
  intro z hz w hw h
  have key : ∀ {z w : ℂ}, z ∈ stripDomain → w ∈ stripDomain → z.re ≤ 0 → ¬w.re ≤ 0 →
      F.endStrip e b z ≠ F.endStrip e b w := by
    intro z w hz hw h0 h0' he
    rw [endStrip, endStrip, if_pos h0, if_neg h0'] at he
    obtain ⟨c, hc, -⟩ := F.band_node e (F.ends e b) _ (stripBand_mem hw (not_le.1 h0').le)
      ⟨_, strip_radius_mem hz h0 F e b, he⟩
    have h1 := hw.1.2
    push Not at h0'
    cases b <;> cases c <;> simp [stripBand, endTime, endSign] at hc <;> linarith
  by_cases h0 : z.re ≤ 0 <;> by_cases h0' : w.re ≤ 0
  · rw [endStrip, endStrip, if_pos h0, if_pos h0'] at h
    have hh := F.injOn_node _ (strip_radius_mem hz h0 F e b) (strip_radius_mem hw h0' F e b) h
    have ha := endSign_mem (b := b) ⟨hz.2.1.le, hz.2.2.le⟩
    have ha' := endSign_mem (b := b) ⟨hw.2.1.le, hw.2.2.le⟩
    have hre : 1 + z.re = 1 + w.re := by
      rw [← norm_strip_radius hz ha F e b, ← norm_strip_radius hw ha' F e b, hh]
    rw [hre, mul_right_inj' (by exact_mod_cast (by linarith [hw.1.1] : (1 + w.re : ℝ) ≠ 0))] at hh
    refine Complex.ext (by linarith) ?_
    simpa using congrArg (endSign b) (F.injOn_endPoint e b ha ha' hh)
  · exact absurd h (key hz hw h0 h0')
  · exact absurd h.symm (key hw hz h0' h0)
  · rw [endStrip, endStrip, if_neg h0, if_neg h0'] at h
    have hh := F.injOn_band e (stripBand_mem hz (not_le.1 h0).le)
      (stripBand_mem hw (not_le.1 h0').le) h
    simp only [stripBand, Prod.mk.injEq, add_right_inj] at hh
    exact Complex.ext (by simpa using congrArg (endSign b) hh.1)
      (by simpa using congrArg (endSign b) hh.2)

/-- In the plane every inner point of an end segment has a neighbourhood in the node and the
inside of the band. -/
theorem exists_nhds_end {F : RibbonFigure ℂ N B} (e : B) (b : Bool)
    (ha : a ∈ Ioo (-1 : ℝ) 1) :
    F.node (F.ends e b) '' closedBall 0 1 ∪ F.band e '' (Ioo 0 1 ×ˢ Ioo (-1) 1) ∈
      nhds (F.band e (endTime b, a)) := by
  set z : ℂ := ⟨0, endSign b a⟩
  have hz : z ∈ stripDomain := by
    refine ⟨⟨neg_one_lt_zero, one_pos⟩, ?_⟩
    cases b <;> simp only [z, endSign, cond, mem_Ioo] at * <;> constructor <;>
      linarith [ha.1, ha.2]
  have hopen := Complex.isOpen_image_of_continuousOn_of_injOn isOpen_stripDomain
    (F.continuousOn_endStrip e b) (F.injOn_endStrip e b)
  have hval : F.endStrip e b z = F.band e (endTime b, a) := by
    rw [endStrip, if_pos le_rfl]
    simp [z, F.node_endPoint e b (Ioo_subset_Icc_self ha)]
  refine Filter.mem_of_superset (hopen.mem_nhds ⟨z, hz, hval⟩) ?_
  rintro _ ⟨w, hw, rfl⟩
  by_cases h0 : w.re ≤ 0
  · rw [endStrip, if_pos h0]
    exact .inl ⟨_, strip_radius_mem hw h0 F e b, rfl⟩
  · rw [endStrip, if_neg h0]
    refine .inr ⟨_, ?_, rfl⟩
    push Not at h0
    have h1 := hw.1.2
    have h2 := hw.2.1
    have h3 := hw.2.2
    cases b <;> simp [stripBand, endTime, endSign] <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

end RibbonFigure

end Canon.ShadowRow

end
