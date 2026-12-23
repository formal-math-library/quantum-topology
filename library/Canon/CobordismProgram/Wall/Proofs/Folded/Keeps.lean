import Canon.CobordismProgram.Wall.Proofs.Collar.Germ
import Canon.CobordismProgram.Wall.Proofs.Folded.Filtration
import Canon.CobordismProgram.Wall.Proofs.Folded.Straighten

/-!
# What straightening keeps

Straightening and shearing of frames keep a wall with all the data on it, keep a standard collar,
and at the end of the flattening they make one.  The points of the wall come from themselves, and
the frame of the wall, made from the vectors moved along the last one into the wall, is the same.

## Main definitions

* `CobordismProgram.Folded.sheared x r`: the family with sheared frames.

## Main results

* `CobordismProgram.Folded.isAdmissible_straighten`, `isAdmissible_sheared`: the wall and its data.
* `CobordismProgram.Folded.hasCollar_straighten`, `hasCollar_sheared`: the collar.
-/

open CategoryTheory Set Filter Canon Canon.Bordism
open CobordismGeneral (labelType CriticalData IsFrameChart IsOpenCondition criticalData)
open CobordismLow (Opens.value)
open CobordismProgram.Excision (IsAdmissible)
open CobordismProgram.Collar (HasCollar collarShear tendsto_collarShear)
open scoped Topology unitInterval

noncomputable section

namespace CobordismProgram.Folded

variable {n m : ℕ} {k : Fin (n + 1) → ℕ} {δ : ℝ} {b : SimplexCategory} {L : Type}
  [TopologicalSpace L]

/-- The family with the frames sheared towards the wall by the amounts `r`. -/
def sheared (x : StructuredFamily (fieldStructure (labelType (n + 1) L)) m k b)
    (r : C(TopologicalSimplex b.len, I)) :
    StructuredFamily (fieldStructure (labelType (n + 1) L)) m k b :=
  ⟨x.family, ({
    value := fun p ↦ (Fold.shearFrame (r p.1.2 : ℝ) (Opens.value x p).1, (Opens.value x p).2)
    continuous_value := by
      have hv := (x.str : TangentField (labelType (n + 1) L) x.family.total).continuous_value
      exact (Fold.continuous_shearFrame.comp ((r.continuous.comp
        (continuous_snd.comp continuous_subtype_val)).prodMk (continuous_fst.comp hv))).prodMk
          (continuous_snd.comp hv)
    isAdmissible := fun p ↦ Fold.isAdmissible_shearFrame _
      ((x.str : TangentField (labelType (n + 1) L) x.family.total).isAdmissible p) } :
    TangentField (labelType (n + 1) L) x.family.total)⟩

variable {x : StructuredFamily (fieldStructure (labelType (n + 1) L)) m k b}

/-- Points of the wall come from themselves. -/
theorem source_of_eq_zero {l : ℕ} (r : C(TopologicalSimplex l, I))
    {p : Point (n + 1) l} (h : p.1.1 0 = 0) : source δ r p = p := by
  have hp : raiseProfile δ 0 = 0 := by simp [raiseProfile]
  refine Prod.ext (Prod.ext (funext fun j ↦ ?_) ?_) rfl
  · rcases eq_or_ne j 0 with rfl | hj <;>
      simp [source, Fold.positionPoint, flatChange, lower, *]
  · simp [source, Fold.positionPoint, lower, h, hp]

/-- Lowering moves no point of the wall. -/
theorem lower_of_eq_zero {l : ℕ} (r : C(TopologicalSimplex l, I)) {p : Point (n + 1) l}
    (h : p.1.1 0 = 0) : lower δ r p = p := by
  simp [lower, h, raiseProfile]

/-- The rise moves no vector at a point of the wall. -/
theorem raiseTangent_of_eq_zero (hδ : 0 < δ) {l : ℕ} (r : C(TopologicalSimplex l, I))
    {p : Point (n + 1) l} (h : p.1.1 0 = 0) (v : Ambient (n + 1)) :
    raiseTangent hδ r p v = v := by
  have h0 : deriv (raiseProfile δ) 0 = 0 := IsLocalMin.deriv_eq_zero
    (Eventually.of_forall fun z ↦ le_trans (by simp [raiseProfile]) (raiseProfile_nonneg δ z))
  simp [raiseTangent, tangentMap_raiseMove, h, h0]

/-- The rate at a point of the wall. -/
theorem rateAt_of_eq_zero {l : ℕ} (r : C(TopologicalSimplex l, I)) {p : Point (n + 1) l}
    (h : p.1.1 0 = 0) : rateAt r p = 1 - (r p.2 : ℝ) := by
  rw [rateAt, h, deriv_flatten_of_abs_lt _ (by norm_num)]

/-- A point of the wall of the straightened family is one of the family, with the frame pulled
back and the same label. -/
theorem value_straighten_of_eq_zero (h : IsStraightenable x δ)
    (r : C(TopologicalSimplex b.len, I)) (p : (straighten h r).family.total)
    (hp : p.1.1.1 0 = 0) : ∃ hx : p.1 ∈ x.family.total, Opens.value (straighten h r) p =
      (Fold.foldFrame (1 - (r p.1.2 : ℝ)) (Opens.value x ⟨p.1, hx⟩).1,
        (Opens.value x ⟨p.1, hx⟩).2) := by
  have hs : source δ r p.1 = p.1 := source_of_eq_zero r hp
  have hx : p.1 ∈ x.family.total := hs ▸ (sourcePoint h r p).2
  have hpt : sourcePoint h r p = ⟨p.1, hx⟩ := Subtype.ext hs
  refine ⟨hx, Prod.ext (funext fun i ↦ ?_) (congrArg (fun q ↦ (Opens.value x q).2) hpt)⟩
  change raiseTangent h.pos r (lower δ r p.1)
    (Fold.foldFrame (rateAt r p.1) (Opens.value x (sourcePoint h r p)).1 i) = _
  rw [raiseTangent_of_eq_zero h.pos r (by simp [lower, hp]), rateAt_of_eq_zero r hp, hpt]

/-- Near a point of the wall of the straightened family the wall is that of the family. -/
theorem eventually_mem_straighten_iff (h : IsStraightenable x δ)
    (r : C(TopologicalSimplex b.len, I)) (p : (straighten h r).family.total) :
    ∀ᶠ q in 𝓝 p.1, q.1.1 0 = 0 →
      (q ∈ (straighten h r).family.total ↔ q ∈ x.family.total) := by
  have hp := (total_straightFamily h r).subset p.2
  filter_upwards [((halved x.family.intervals).isOpen_box.preimage
    continuous_timeParam).mem_nhds hp.1] with q hq h0
  rw [show (straighten h r).family.total = _ from total_straightFamily h r]
  exact ⟨fun hm ↦ source_of_eq_zero r h0 ▸ hm.2,
    fun hm ↦ ⟨hq, (source_of_eq_zero r h0).symm ▸ hm⟩⟩

section Frames

variable {c : ℝ} {e : Fin (n + 1) → Ambient (n + 1)}

/-- The height of the last pulled back vector is that of the last vector. -/
theorem height_foldFrame_last :
    Fold.height (Fold.foldFrame c e (Fin.last n)) = Fold.height (e (Fin.last n)) := by
  simp [Fold.height, Fold.foldFrame, Fold.heightUnit]
  ring

/-- The height of another pulled back vector. -/
theorem height_foldFrame_castSucc (h : 0 < Fold.height (e (Fin.last n))) (i : Fin n) :
    Fold.height (Fold.foldFrame c e i.castSucc) =
      Fold.height (e i.castSucc) * c / Fold.foldWeight c e := by
  have hw := (Fold.foldWeight_pos (c := c) (Or.inr h)).ne'
  have hc : Fold.crossing e = Fold.height (e (Fin.last n)) := max_eq_left h.le
  simp [Fold.height, Fold.foldFrame, Fold.heightUnit, (Fin.castSucc_lt_last i).ne,
    Fold.foldShear] at hc ⊢
  rw [hc]
  field_simp
  rw [Fold.foldWeight, hc]
  ring

/-- Tangent vectors are kept by shears. -/
theorem shearFrame_castSucc_of_height_eq_zero {i : Fin n}
    (h : Fold.height (e i.castSucc) = 0) (s : ℝ) :
    Fold.shearFrame s e i.castSucc = e i.castSucc := by
  simp [Fold.shearFrame, (Fin.castSucc_lt_last i).ne, Fold.foldShear, h]

/-- The pulled back frame moved into the wall is the frame moved into the wall. -/
theorem foldFrame_sub_smul_last (h : 0 < Fold.height (e (Fin.last n))) (i : Fin n) :
    Fold.foldFrame c e i.castSucc -
        (Fold.height (Fold.foldFrame c e i.castSucc) / Fold.height (e (Fin.last n))) •
          Fold.foldFrame c e (Fin.last n) =
      e i.castSucc - (Fold.height (e i.castSucc) / Fold.height (e (Fin.last n))) •
        e (Fin.last n) := by
  have hw := (Fold.foldWeight_pos (c := c) (Or.inr h)).ne'
  have hc : Fold.crossing e = Fold.height (e (Fin.last n)) := max_eq_left h.le
  rw [height_foldFrame_castSucc h]
  simp only [Fold.foldFrame, (Fin.castSucc_lt_last i).ne, if_false, if_true, Fold.foldShear, hc]
  have hW : Fold.foldWeight c e = Fold.height (e (Fin.last n)) ^ 2 + c ^ 2 := by
    rw [Fold.foldWeight, hc]
  match_scalars <;> field_simp <;> rw [hW] <;> ring

/-- A sheared frame moved into the wall is the frame moved into the wall. -/
theorem shearFrame_sub_smul_last (h : Fold.height (e (Fin.last n)) ≠ 0) (s : ℝ) (i : Fin n) :
    Fold.shearFrame s e i.castSucc -
        (Fold.height (Fold.shearFrame s e i.castSucc) / Fold.height (e (Fin.last n))) •
          Fold.shearFrame s e (Fin.last n) =
      e i.castSucc - (Fold.height (e i.castSucc) / Fold.height (e (Fin.last n))) •
        e (Fin.last n) := by
  simp only [Fold.shearFrame, (Fin.castSucc_lt_last i).ne, if_false, if_true, Fold.height,
    Prod.fst_sub, Prod.smul_fst, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
  match_scalars
  · ring
  · field_simp
    ring

end Frames

/-- **A standard collar is kept, and the end of the flattening has one.** -/
theorem hasCollar_straighten (h : IsStraightenable x δ) (r : C(TopologicalSimplex b.len, I))
    (hor : (∀ s, r s = 1) ∨ HasCollar x) : HasCollar (straighten h r) where
  frame_tangent p hp i := by
    obtain ⟨hx, hv⟩ := value_straighten_of_eq_zero h r p hp
    rw [hv]
    show Fold.height (Fold.foldFrame _ _ i.castSucc) = 0
    rw [height_foldFrame_castSucc (h.inward ⟨p.1, hx⟩ hp)]
    rcases hor with hr | hC
    · simp [hr]
    · simp [Fold.height, hC.frame_tangent ⟨p.1, hx⟩ hp i]
  frame_normal p hp := by
    obtain ⟨hx, hv⟩ := value_straighten_of_eq_zero h r p hp
    refine ⟨_, h.inward ⟨p.1, hx⟩ hp, ?_⟩
    rw [hv]
    show Fold.foldFrame _ _ (Fin.last n) = _
    rcases hor with hr | hC
    · simp [Fold.foldFrame, hr, Fold.heightUnit, ← Pi.single_smul]
    · obtain ⟨c, -, hc⟩ := hC.frame_normal ⟨p.1, hx⟩ hp
      rw [Fold.foldFrame, if_pos rfl, hc]
      simp [Fold.height, Fold.heightUnit, ← Pi.single_smul, ← Pi.single_add]
      ring_nf
  product p hp := by
    have hs : source δ r p.1 = p.1 := source_of_eq_zero r hp
    have hx : p.1 ∈ x.family.total := hs ▸ (sourcePoint h r p).2
    have hpb := ((total_straightFamily h r).subset p.2).1
    have hbox := ((halved x.family.intervals).isOpen_box.preimage continuous_timeParam).mem_nhds hpb
    have hsmall : ∀ᶠ z : Point (n + 1) b.len in 𝓝 p.1, |z.1.1 0| ≤ δ := by
      have hc : Continuous fun z : Point (n + 1) b.len ↦ |z.1.1 0| := by fun_prop
      exact (hc.continuousAt.eventually_lt_const (by simp [hp, h.pos])).mono fun _ ↦ le_of_lt
    have hkey : ∀ z : Point (n + 1) b.len, |z.1.1 0| ≤ δ →
        ((collarShear n (source δ r z).1, (source δ r z).2) : Point (n + 1) b.len) =
          (collarShear n z.1, z.2) := fun z hz0 ↦ by
      refine Prod.ext (Prod.ext (funext fun j ↦ ?_) (funext fun i ↦ ?_)) rfl
      · rcases eq_or_ne j 0 with rfl | hj <;>
          simp [collarShear, source, Fold.positionPoint, flatChange, lower, *]
      · have := flatten_sq_add_raise (r z.2 : ℝ) h.pos h.le_one hz0
        rcases eq_or_ne i (Fin.last n) with rfl | hi
        · simp [collarShear, source, Fold.positionPoint, flatChange, lower]
          linarith
        · simp [collarShear, source, Fold.positionPoint, flatChange, lower, hi]
    have hiff : ∀ᶠ z in 𝓝 p.1, source δ r z ∈ x.family.total ↔
        ((collarShear n z.1, z.2) : Point (n + 1) b.len) ∈ x.family.total := by
      rcases hor with hr | hC
      · filter_upwards [hsmall] with z hz0
        have h0 : (source δ r z).1.1 0 = 0 := by
          simp [source, Fold.positionPoint, flatChange, lower, hr,
            flatten_of_abs_le (r := (1 : ℝ)) (hz0.trans (h.le_one.trans one_le_two))]
        rw [← hkey z hz0, Collar.collarShear_of_eq_zero n h0]
      · have ht : Tendsto (source δ r) (𝓝 p.1) (𝓝 p.1) := by
          simpa [hs] using (continuous_source δ r).tendsto p.1
        filter_upwards [ht.eventually (hC.product ⟨p.1, hx⟩ hp), hsmall] with z hz hz0
        exact hz.trans (by rw [hkey z hz0])
    filter_upwards [hbox, (tendsto_collarShear n hp).eventually_mem hbox, hiff] with z hz hz' hz1
    have hsrc : source δ r ((collarShear n z.1, z.2) : Point (n + 1) b.len) =
        (collarShear n z.1, z.2) := source_of_eq_zero r (by simp [collarShear])
    have hmem : ∀ q, q ∈ (straighten h r).family.total ↔
        q ∈ straightSet δ r x.family.intervals x.family.total :=
      Set.ext_iff.1 (total_straightFamily h r)
    rw [hmem, hmem]
    simp only [straightSet, mem_ofPred_eq, hsrc]
    exact ⟨fun hm ↦ ⟨hz', hz1.1 hm.2⟩, fun hm ↦ ⟨hz, hz1.2 hm.2⟩⟩

/-- A collar is kept by shears. -/
theorem hasCollar_sheared (hC : HasCollar x) (r : C(TopologicalSimplex b.len, I)) :
    HasCollar (sheared x r) where
  frame_tangent p hp i := by
    show (Fold.shearFrame _ _ i.castSucc).1 0 = 0
    rw [shearFrame_castSucc_of_height_eq_zero (hC.frame_tangent p hp i)]
    exact hC.frame_tangent p hp i
  frame_normal p hp := by
    obtain ⟨c, hc, hv⟩ := hC.frame_normal p hp
    exact ⟨c, hc, by
      show Fold.shearFrame _ _ (Fin.last n) = _
      rw [Fold.shearFrame, if_pos rfl]
      exact hv⟩
  product := hC.product

/-- **Straightening keeps the wall.** -/
theorem isAdmissible_straighten (h : IsStraightenable x δ) (r : C(TopologicalSimplex b.len, I))
    (hx : IsAdmissible (labelledWallSide n L) x) :
    IsAdmissible (labelledWallSide n L) (straighten h r) := by
  refine ⟨fun p hp ↦ ?_, fun i j p hij hp c w ↦ ?_⟩
  · obtain ⟨hx', hv⟩ := value_straighten_of_eq_zero h r p hp
    rw [hv]
    change 0 < Fold.height (Fold.foldFrame _ _ (Fin.last n))
    rw [height_foldFrame_last]
    exact h.inward ⟨p.1, hx'⟩ hp
  · have hs : source δ r p.1 = p.1 := source_of_eq_zero r hp
    have hx' : p.1 ∈ x.family.total := hs ▸ (sourcePoint h r p).2
    have hin : p.1.1.2 i ∈ Icc ((x.family.intervals i).lo j p.1.2)
        ((x.family.intervals i).hi j p.1.2) := by
      obtain ⟨h₁, h₂⟩ := h.margins i j p.1.2
      have h₃ : (halved x.family.intervals i).lo j p.1.2 ≤ p.1.1.2 i := hij.1
      have h₄ : p.1.1.2 i ≤ (halved x.family.intervals i).hi j p.1.2 := hij.2
      constructor <;> linarith [sq_nonneg δ]
    set t := 1 - (r p.1.2 : ℝ)
    obtain ⟨v, hv, hv0, hvt⟩ := hx.2 i j ⟨p.1, hx'⟩ hin hp (t * c) w
    obtain ⟨_, _, _, htan⟩ := exists_chart_straightSet x.family.isBordismFamily_total h.pos
      (isPositionChange_flatten x.family h.transverse r)
    rw [show verticalTangent (straighten h r).family.total p.1 = _ from
      (congrArg (fun M ↦ verticalTangent M p.1) (total_straightFamily h r)).trans
        (htan p.1 ((total_straightFamily h r).subset p.2))]
    refine ⟨(Function.update v.1 0 c, v.2), ⟨(Function.update v.1 0 c, v.2), ?_,
      raiseTangent_of_eq_zero h.pos r (by simp [lower, hp]) _⟩, by simp, hvt⟩
    rw [lower_of_eq_zero r hp]
    show Fold.positionLinear (n + 1) (Fold.positionRate (flatChange r) p.1) _ ∈
      verticalTangent x.family.total (Fold.positionPoint (flatChange r) p.1)
    rw [show Fold.positionPoint (flatChange r) p.1 = p.1 by
        simpa [source, lower_of_eq_zero (δ := δ) r hp] using hs,
      show Fold.positionRate (flatChange r) p.1 = t from rateAt_of_eq_zero r hp,
      show Fold.positionLinear (n + 1) t (Function.update v.1 0 c, v.2) = v from
        Prod.ext (funext fun l ↦ by
          rcases eq_or_ne l 0 with rfl | hl <;> simp [Fold.positionLinear_apply, *]) rfl]
    exact hv

/-- **Shearing keeps the wall.** -/
theorem isAdmissible_sheared (hx : IsAdmissible (labelledWallSide n L) x)
    (r : C(TopologicalSimplex b.len, I)) :
    IsAdmissible (labelledWallSide n L) (sheared x r) :=
  ⟨fun p hp ↦ by
    show 0 < (Fold.shearFrame _ _ (Fin.last n)).1 0
    rw [Fold.shearFrame, if_pos rfl]
    exact hx.1 p hp, hx.2⟩

section Data

variable {L' : Type} [TopologicalSpace L'] {w : L' → L} {hw : Continuous w}
  {Q : CriticalData (n + 1) L → Prop} {k' : Fin (n + 2) → ℕ}
  {z : StructuredFamily (fieldStructure (labelType (n + 2) L')) m k' b}

/-- Straightening keeps the data of the wall. -/
theorem isAdmissible_wallData_straighten {hQ : IsOpenCondition Q} (h : IsStraightenable z δ)
    (r : C(TopologicalSimplex b.len, I)) (hz : IsAdmissible (wallLabelSide hw hQ) z) :
    IsAdmissible (wallLabelSide hw hQ) (straighten h r) := by
  have hwall := isAdmissible_straighten h r (isAdmissible_labelledWallSide hz)
  refine ⟨fun p hp ↦ ⟨hwall.1 p hp, fun c hc hcrit ↦ ?_⟩, hwall.2⟩
  obtain ⟨hx, hv⟩ := value_straighten_of_eq_zero h r p hp
  obtain ⟨hpos, hall⟩ := hz.1 ⟨p.1, hx⟩ hp
  rw [hv] at hc ⊢
  have hframe : wallFrame (Fold.foldFrame (1 - (r p.1.2 : ℝ)) (Opens.value z ⟨p.1, hx⟩).1) =
      wallFrame (Opens.value z ⟨p.1, hx⟩).1 := funext fun i ↦
    congrArg (wallPlace (n + 1)) (by
      have := foldFrame_sub_smul_last (c := 1 - (r p.1.2 : ℝ)) hpos i
      have hl : (Fold.foldFrame (1 - (r p.1.2 : ℝ)) (Opens.value z ⟨p.1, hx⟩).1
          (Fin.last (n + 1))).1 0 = ((Opens.value z ⟨p.1, hx⟩).1 (Fin.last (n + 1))).1 0 :=
        height_foldFrame_last
      rw [hl]
      exact this)
  simp only [hframe] at hc
  refine hall c { hc with eventually_mem := ?_ } hcrit
  have ht : Tendsto (fun ξ ↦ ((wallLift (n + 1) (c ξ), p.1.2) : Point (n + 2) b.len)) (𝓝 0)
      (𝓝 p.1) := by
    have := (((wallLift (n + 1)).continuous.continuousAt.comp hc.continuousAt).prodMk
      (continuousAt_const (y := p.1.2))).tendsto
    simpa [Function.comp_def, hc.apply_zero, wallLift_wallPlace hp] using this
  filter_upwards [hc.eventually_mem, ht.eventually (eventually_mem_straighten_iff h r p)]
    with ξ hξ hiff
  exact (hiff (fst_wallLift_zero _)).1 hξ

/-- Shearing keeps the data of the wall. -/
theorem isAdmissible_wallData_sheared {hQ : IsOpenCondition Q}
    (hz : IsAdmissible (wallLabelSide hw hQ) z) (r : C(TopologicalSimplex b.len, I)) :
    IsAdmissible (wallLabelSide hw hQ) (sheared z r) := by
  have hwall := isAdmissible_sheared (isAdmissible_labelledWallSide hz) r
  refine ⟨fun p hp ↦ ⟨hwall.1 p hp, fun c hc hcrit ↦ ?_⟩, hwall.2⟩
  obtain ⟨hpos, hall⟩ := hz.1 p hp
  have hframe : wallFrame (Fold.shearFrame (r p.1.2 : ℝ) (Opens.value z p).1) =
      wallFrame (Opens.value z p).1 := funext fun i ↦
    congrArg (wallPlace (n + 1)) (by
      have := shearFrame_sub_smul_last hpos.ne' (r p.1.2 : ℝ) i
      have hlast : (Fold.shearFrame (r p.1.2 : ℝ) (Opens.value z p).1
          (Fin.last (n + 1))).1 0 = ((Opens.value z p).1 (Fin.last (n + 1))).1 0 := by
        rw [Fold.shearFrame, if_pos rfl]
      rw [hlast]
      exact this)
  refine hall c ?_ hcrit
  rw [← hframe]
  exact hc

end Data

end CobordismProgram.Folded
