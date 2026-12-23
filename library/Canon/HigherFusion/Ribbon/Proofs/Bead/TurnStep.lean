import Canon.HigherFusion.Ribbon.Proofs.Bead.BeadPoints
import Canon.HigherFusion.Ribbon.Proofs.Bead.CentredBumps
import Canon.HigherFusion.Ribbon.Proofs.Bead.TurnLabels
import Canon.HigherFusion.Ribbon.Proofs.BeadMotions

/-!
# A short turn at all beads

Over compact parameters a family with beads whose upward vectors vary little over the first `θ` of
the paths at the beads has a move, fixing the beads and supported near them, after which the paths
at the beads are shifted by `a θ` at time `a`.  The heads of the labels near the beads are first
turned back, and small linear moves around the beads turn them forward.

## Main definitions

* `HigherFusion.Bead.beadCentres hb s`: the times of the beads.
* `HigherFusion.Bead.beadWeight δ hb s e`: how near a point is to the beads.
* `HigherFusion.Bead.stepMap θ μ a e`: the linear map at a bead.

## Main results

* `HigherFusion.Bead.exists_stepRadius`: the radius of the supports.
* `HigherFusion.Bead.exists_turnStep`: the short turn.
-/

open Set Filter Canon.Bordism HigherBord HigherTangle
open CobordismLow (totalSet)
open CobordismLow.Generic (Move)
open TangleGeneral.Continuous
open TangleGeneral.Labels (PathSpace)
open scoped Topology ContDiff unitInterval RealInnerProductSpace

noncomputable section

namespace HigherFusion.Bead

variable {S : Type} [TopologicalSpace S] {K : Fin (2 + 1) → ℕ} {c : ℕ} {P : Type}
  [TopologicalSpace P] [T2Space P] {v : P → TangMember (beadPlane S) K}

/-- The vectors of the times of the beads of a member. -/
def beadCentres (hb : IsBeadFamily c v) (s : P) : Finset TimeSpace :=
  (finite_setOf_isBead hb s).toFinset.image (toEuclid (2 + 1))

/-- They are those of the beads. -/
theorem mem_beadCentres {hb : IsBeadFamily c v} {s : P} {b : TimeSpace} :
    b ∈ beadCentres hb s ↔ ∃ e, IsBead c (v s) e ∧ toEuclid (2 + 1) e = b := by
  simp [beadCentres]

omit [T2Space P] in
/-- Beads are determined by their times. -/
theorem IsBead.eq_of_toEuclid_eq (hb : IsBeadFamily c v) {s : P}
    {e e' : Canon.Bordism.Ambient (2 + 1)} (h : IsBead c (v s) e) (h' : IsBead c (v s) e')
    (he : toEuclid (2 + 1) e = toEuclid (2 + 1) e') : e = e' := by
  obtain ⟨z, hz, -⟩ := h
  obtain ⟨z', hz', -⟩ := h'
  rw [← ofEuclid_toEuclid (hb.isTangFamily.fst_eq_zero s e (hb.isTangFamily.mem_union hz)), he,
    ofEuclid_toEuclid (hb.isTangFamily.fst_eq_zero s e' (hb.isTangFamily.mem_union hz'))]

/-- A sum over the centres is one over sections of the beads. -/
theorem sum_beadCentres (hb : IsBeadFamily c v) {M : Type*} [AddCommMonoid M] (F : TimeSpace → M)
    {s : P} {ι : Type*} [Fintype ι] {B : ι → Canon.Bordism.Ambient (2 + 1)}
    (hinj : Function.Injective B) (hB : {e | IsBead c (v s) e} = range B) :
    ∑ b ∈ beadCentres hb s, F b = ∑ k, F (toEuclid (2 + 1) (B k)) := by
  classical
  have he : (finite_setOf_isBead hb s).toFinset = Finset.univ.image B := by
    ext e
    simp [Set.ext_iff.1 hB e]
  rw [beadCentres, he, Finset.image_image]
  exact Finset.sum_image fun k _ k' _ h ↦ hinj (IsBead.eq_of_toEuclid_eq hb
    ((Set.ext_iff.1 hB _).2 ⟨k, rfl⟩) ((Set.ext_iff.1 hB _).2 ⟨k', rfl⟩) h)

/-- How near a point is to the beads of a member. -/
def beadWeight (δ : ℝ) (hb : IsBeadFamily c v) (s : P) (e : Canon.Bordism.Ambient (2 + 1)) : I :=
  projIcc 0 1 zero_le_one
    (∑ b ∈ beadCentres hb s, bumpWeight δ b (toEuclid (2 + 1) e))

/-- The linear map at a bead at time `a`. -/
def stepMap (θ : I) (μ : TangMember (beadPlane S) K) (a : ℝ)
    (e : Canon.Bordism.Ambient (2 + 1)) : TimeSpace →L[ℝ] TimeSpace :=
  (μ.label e).elim 0 fun z ↦ (turnTo (upwardUnit z) (upwardUnit
    (shiftLabel (θ * projIcc 0 1 zero_le_one a) z))).toContinuousLinearEquiv.toContinuousLinearMap
      - 1

/-- The radius of a step: within twice it around the beads there are no intervals and no other
beads, and within it the heads may be turned. -/
structure IsStepRadius (c : ℕ) (δ : ℝ) (θ : I) (v : P → TangMember (beadPlane S) K) : Prop where
  pos : 0 < δ
  lt_of_mem : ∀ s e, IsBead c (v s) e →
    ∀ i j, ∀ x ∈ Icc ((v s).base.lo i j) ((v s).base.hi i j), 2 * δ < |x - e.2 i|
  lt_of_bead : ∀ s e, IsBead c (v s) e → ∀ e', IsBead c (v s) e' → e' ≠ e →
    2 * δ < ‖toEuclid (2 + 1) e' - toEuclid (2 + 1) e‖
  canTurn : ∀ s e, IsBead c (v s) e → ∀ e' z, (v s).label e' = some z →
    ‖toEuclid (2 + 1) e' - toEuclid (2 + 1) e‖ ≤ δ → CanTurn θ z

/-- **Over compact parameters there is a radius.** -/
theorem exists_stepRadius [CompactSpace P] (hb : IsBeadFamily c v) {θ : I}
    (hθ : ∀ s e z, (v s).label e = some z → IsMiddle c z.1.1.2 → CanTurn θ z) :
    ∃ δ, IsStepRadius c δ θ v := by
  have hv := hb.isTangFamily
  obtain ⟨lab, hlabc, hlab⟩ := hv.exists_label
  obtain ⟨G, hG⟩ := hv.isMemberFamily
  suffices h : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ s e, IsBead c (v s) e →
      (∀ i j, ∀ x ∈ Icc ((v s).base.lo i j) ((v s).base.hi i j), 2 * δ < |x - e.2 i|) ∧
      (∀ e', IsBead c (v s) e' → e' ≠ e →
        2 * δ < ‖toEuclid (2 + 1) e' - toEuclid (2 + 1) e‖) ∧
      ∀ e' z, (v s).label e' = some z →
        ‖toEuclid (2 + 1) e' - toEuclid (2 + 1) e‖ ≤ δ → CanTurn θ z by
    obtain ⟨δ, hδ, hpos⟩ := (h.and self_mem_nhdsWithin).exists
    exact ⟨δ, hpos, fun s e he ↦ (hδ s e he).1, fun s e he ↦ (hδ s e he).2.1,
      fun s e he ↦ (hδ s e he).2.2⟩
  refine eventually_forall_beads hb fun s₀ e₀ he₀ ↦ ?_
  obtain ⟨z₀, hz₀, hm₀⟩ := he₀
  have he₀0 : e₀.1 = 0 := hv.fst_eq_zero s₀ e₀ (hv.mem_union hz₀)
  have hδ0 : Tendsto (fun q : ℝ × P × Canon.Bordism.Ambient (2 + 1) ↦ q.1)
      (𝓝[>] 0 ×ˢ 𝓝 (s₀, e₀)) (𝓝 0) :=
    tendsto_fst.mono_right nhdsWithin_le_nhds
  have hto : Tendsto (fun q : ℝ × P × Canon.Bordism.Ambient (2 + 1) ↦ q.2)
      (𝓝[>] 0 ×ˢ 𝓝 (s₀, e₀)) (𝓝 (s₀, e₀)) := tendsto_snd
  -- the intervals
  have havoid : ∀ i j, ∀ᶠ q in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 (s₀, e₀),
      ∀ x ∈ Icc ((v q.2.1).base.lo i j) ((v q.2.1).base.hi i j), 2 * q.1 < |x - q.2.2.2 i| := by
    intro i j
    let g : P × Canon.Bordism.Ambient (2 + 1) → ℝ := fun p ↦
      max (G.grid.lo i j p.1 - p.2.2 i) (p.2.2 i - G.grid.hi i j p.1)
    have hgc : Continuous g := by
      have h₁ := (G.grid.lo i j).continuous
      have h₂ := (G.grid.hi i j).continuous
      fun_prop
    have hlo : ∀ s, G.grid.lo i j s = (v s).base.lo i j := fun s ↦
      congrFun (congrFun (congrArg (·.lo) (congrFun hG s)) i) j
    have hhi : ∀ s, G.grid.hi i j s = (v s).base.hi i j := fun s ↦
      congrFun (congrFun (congrArg (·.hi) (congrFun hG s)) i) j
    have hpos : 2 * (0 : ℝ) < g (s₀, e₀) := by
      rw [mul_zero]
      refine lt_of_not_ge fun hle ↦ hb.avoidsIntervals s₀ e₀ z₀ hz₀ hm₀ i j ?_
      obtain ⟨h₁, h₂⟩ := max_le_iff.1 hle
      rw [← hlo, ← hhi]
      exact ⟨sub_nonpos.1 h₁, sub_nonpos.1 h₂⟩
    filter_upwards [(hδ0.const_mul 2).eventually_lt ((hgc.tendsto _).comp hto) hpos] with q hq x hx
    refine hq.trans_le (max_le ?_ ?_)
    · rw [hlo]
      exact (sub_le_sub_right hx.1 _).trans (le_abs_self _)
    · rw [hhi, abs_sub_comm]
      exact (sub_le_sub_left hx.2 _).trans (le_abs_self _)
  -- one bead near each bead
  obtain ⟨U, W, b, hU, hsU, hW, heW, -, -, -, huniq⟩ := exists_beadSection hv hb.passingUp hz₀ hm₀
    (isUpwardVector_upwardUnit z₀) (innerSL ℝ (upwardUnit z₀)) (by
      rw [innerSL_apply_apply, real_inner_self_eq_norm_sq, norm_upwardUnit]
      norm_num)
  -- labels near a bead may be turned
  let A : Set (totalSet fun s ↦ (v s).base) := {x | CanTurn θ (lab x)}
  have hA : IsOpen A := by
    refine isOpen_iff_mem_nhds.2 fun x hx ↦ ?_
    have hc : Continuous fun p : (totalSet fun s ↦ (v s).base) × I ↦
        upwardUnit (lab p.1) + upwardUnit (shiftLabel p.2 (lab p.1)) :=
      (upwardUnit.continuous.comp (hlabc.comp continuous_fst)).add (upwardUnit.continuous.comp
        (continuous_shiftLabel.comp (continuous_snd.prodMk (hlabc.comp continuous_fst))))
    exact ((isClosed_Iic (a := θ)).isCompact.eventually_forall_of_forall_eventually
      (P := fun y r ↦ upwardUnit (lab y) + upwardUnit (shiftLabel r (lab y)) ≠ 0)
      fun r hr ↦ hc.continuousAt.eventually_ne (hx r hr)).mono fun y hy ↦ hy
  obtain ⟨A', hA', hAA'⟩ := isOpen_induced_iff.1 hA
  have hmemA : (e₀, s₀) ∈ A' := by
    have h : (⟨(e₀, s₀), hv.mem_union hz₀⟩ : totalSet fun s ↦ (v s).base) ∈ A := by
      change CanTurn θ (lab _)
      rw [← Option.some_injective _ (hz₀.symm.trans (hlab ⟨(e₀, s₀), hv.mem_union hz₀⟩).1)]
      exact hθ s₀ e₀ z₀ hz₀ hm₀
    rwa [← hAA'] at h
  obtain ⟨N₁, hN₁, N₂, hN₂, hNA⟩ := mem_nhds_prod_iff.1 (hA'.mem_nhds hmemA)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (((ofEuclid (2 + 1)).continuous.tendsto
    (toEuclid (2 + 1) e₀)).eventually (show N₁ ∩ W ∈ 𝓝 (ofEuclid (2 + 1) (toEuclid (2 + 1) e₀)) by
      rw [ofEuclid_toEuclid he₀0]
      exact inter_mem hN₁ (hW.mem_nhds heW)))
  have hnear : ∀ᶠ q in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 (s₀, e₀), q.2.1 ∈ U ∩ N₂ ∧ 0 < q.1 ∧
      ‖toEuclid (2 + 1) q.2.2 - toEuclid (2 + 1) e₀‖ + 2 * q.1 < r := by
    refine ((continuous_fst.tendsto (s₀, e₀)).comp hto |>.eventually
      (inter_mem (hU.mem_nhds hsU) hN₂)).and ((tendsto_fst.eventually self_mem_nhdsWithin).and ?_)
    have hc : Continuous fun p : P × Canon.Bordism.Ambient (2 + 1) ↦
        ‖toEuclid (2 + 1) p.2 - toEuclid (2 + 1) e₀‖ :=
      continuous_norm.comp (show Continuous fun p : P × Canon.Bordism.Ambient (2 + 1) ↦
        toEuclid (2 + 1) p.2 - toEuclid (2 + 1) e₀ by fun_prop)
    exact (((hc.tendsto (s₀, e₀)).comp hto).add (hδ0.const_mul 2)).eventually_lt
      (g := fun _ ↦ r) tendsto_const_nhds (by simpa using hr)
  filter_upwards [eventually_all.2 fun i ↦ eventually_all.2 (havoid i), hnear]
    with q hq ⟨⟨hqU, hqN⟩, hqpos, hqr⟩ hbead
  have hin : ∀ e', e' ∈ (v q.2.1).base.union →
      ‖toEuclid (2 + 1) e' - toEuclid (2 + 1) q.2.2‖ ≤ 2 * q.1 → e' ∈ N₁ ∩ W := fun e' he' hd ↦ by
    have h : ofEuclid (2 + 1) (toEuclid (2 + 1) e') ∈ N₁ ∩ W := hball (by
      rw [Metric.mem_ball, dist_eq_norm]
      refine lt_of_le_of_lt (norm_sub_le_norm_sub_add_norm_sub _ (toEuclid (2 + 1) q.2.2) _) ?_
      linarith)
    rwa [ofEuclid_toEuclid (hv.fst_eq_zero _ _ he')] at h
  refine ⟨hq, fun e' he' hne ↦ not_le.1 fun hle ↦ hne ?_, fun e' z hz hle ↦ ?_⟩
  · obtain ⟨z, hz, hm⟩ := hbead
    obtain ⟨z', hz', hm'⟩ := he'
    rw [(huniq _ hqU e' (hin e' (hv.mem_union hz') hle).2 z' hz').1 hm',
      (huniq _ hqU _ (hin _ (hv.mem_union hz) (by simpa using hqpos.le)).2 z hz).1 hm]
  · have h : (⟨(e', q.2.1), hv.mem_union hz⟩ : totalSet fun s ↦ (v s).base) ∈ A := by
      rw [← hAA']
      exact hNA (mk_mem_prod (hin e' (hv.mem_union hz) (by linarith)).1 hqN)
    rw [Option.some_injective _ (hz.symm.trans (hlab ⟨(e', q.2.1), hv.mem_union hz⟩).1)]
    exact h

/-- The change of the times at a parameter and a time: the linear maps cut off around the
beads. -/
def stepChange (δ : ℝ) (θ : I) (hb : IsBeadFamily c v)
    (q : ((Fin 0 → ℝ) × (Fin (2 + 1) → ℝ)) × ((P × I) × ℝ)) :
    (Fin 0 → ℝ) × (Fin (2 + 1) → ℝ) :=
  (euclid 0 (2 + 1)).symm (bumpSum δ (beadCentres hb q.2.1.1)
    (fun b ↦ stepMap θ (v q.2.1.1) q.2.2 (ofEuclid (2 + 1) b)) (euclid 0 (2 + 1) q.1))

/-- The change is smooth along the fibres. -/
theorem isSmoothAlongFibres_stepChange {θ : I} (δ : ℝ) (hb : IsBeadFamily c v)
    (hθ : ∀ s e z, (v s).label e = some z → IsMiddle c z.1.1.2 → CanTurn θ z) :
    IsSmoothAlongFibres (stepChange δ θ hb) univ := by
  classical
  refine isSmoothAlongFibres_of_forall_exists_subtype fun p₀ ↦ ?_
  obtain ⟨U, B, hU, hsU, hBc, -, hBU⟩ := exists_beadSections hb p₀.1.1
  have : Fintype {e // IsBead c (v p₀.1.1) e} :=
    (finite_setOf_isBead hb p₀.1.1).fintype
  refine ⟨{p | p.1.1 ∈ U}, hU.preimage (continuous_fst.comp continuous_fst), hsU, ?_⟩
  let U' : Set ((P × I) × ℝ) := {p | p.1.1 ∈ U}
  let ec := euclid 0 (2 + 1)
  let g : ((Fin 0 → ℝ) × (Fin (2 + 1) → ℝ)) ×
      ({e // IsBead c (v p₀.1.1) e} → TimeSpace × (TimeSpace →L[ℝ] TimeSpace)) →
        (Fin 0 → ℝ) × (Fin (2 + 1) → ℝ) :=
    fun x ↦ ec.symm (∑ k, (x.2 k).2 (bumpWeight δ (x.2 k).1 (ec x.1) • (ec x.1 - (x.2 k).1)))
  have hg : ContDiff ℝ ∞ g := by
    refine ec.symm.contDiff.comp (ContDiff.sum fun k _ ↦ ?_)
    have hk := (contDiff_apply ℝ (TimeSpace × (TimeSpace →L[ℝ] TimeSpace)) k).comp
      (contDiff_snd (𝕜 := ℝ) (E := (Fin 0 → ℝ) × (Fin (2 + 1) → ℝ)) (n := ∞))
    have hx := ec.contDiff.comp (contDiff_fst (𝕜 := ℝ) (n := ∞) (E := (Fin 0 → ℝ) ×
      (Fin (2 + 1) → ℝ)) (F := {e // IsBead c (v p₀.1.1) e} →
        TimeSpace × (TimeSpace →L[ℝ] TimeSpace)))
    exact (contDiff_snd.comp hk).clm_apply
      (((contDiff_bumpWeight δ).comp ((contDiff_fst.comp hk).prodMk hx)).smul
        (hx.sub (contDiff_fst.comp hk)))
  have hbead : ∀ (p : U') k, IsBead c (v p.1.1.1) (B k p.1.1.1) := fun p k ↦
    (Set.ext_iff.1 (hBU _ p.2).2 _).2 ⟨k, rfl⟩
  have hmem : ∀ (p : U') k, B k p.1.1.1 ∈ (v p.1.1.1).base.union := fun p k ↦ by
    obtain ⟨z, hz, -⟩ := hbead p k
    exact hb.isTangFamily.mem_union hz
  obtain ⟨lab, hlabc, hlab⟩ := hb.isTangFamily.exists_label
  let φ : U' → {e // IsBead c (v p₀.1.1) e} → TimeSpace × (TimeSpace →L[ℝ] TimeSpace) := fun p k ↦
    (toEuclid (2 + 1) (B k p.1.1.1), stepMap θ (v p.1.1.1) p.1.2 (B k p.1.1.1))
  have hφ : Continuous φ := continuous_pi fun k ↦ by
    have hs : Continuous fun p : U' ↦ p.1.1.1 :=
      continuous_fst.comp (continuous_fst.comp continuous_subtype_val)
    have hB : Continuous fun p : U' ↦ B k p.1.1.1 :=
      (hBc k).comp_continuous hs fun p ↦ p.2
    refine ((toEuclid (2 + 1)).continuous.comp hB).prodMk ?_
    let z : U' → PathSpace (beadPlane S) := fun p ↦ lab ⟨(B k p.1.1.1, p.1.1.1), hmem p k⟩
    have hz : Continuous z := hlabc.comp ((hB.prodMk hs).subtype_mk _)
    have hr : Continuous fun p : U' ↦ θ * projIcc (0 : ℝ) 1 zero_le_one p.1.2 :=
      continuous_const.mul (continuous_projIcc.comp (continuous_snd.comp continuous_subtype_val))
    refine ((continuous_turnTo (upwardUnit.continuous.comp hz) (upwardUnit.continuous.comp
      (continuous_shiftLabel.comp (hr.prodMk hz))) (fun p ↦ upwardUnit_ne_zero _) fun p ↦ ?_).sub
        (continuous_const (y := (1 : TimeSpace →L[ℝ] TimeSpace)))).congr fun p ↦ ?_
    · obtain ⟨z', hz', hm⟩ := hbead p k
      obtain rfl : z' = z p := Option.some_injective _
        (hz'.symm.trans (hlab ⟨(B k p.1.1.1, p.1.1.1), hmem p k⟩).1)
      exact hθ _ _ _ hz' hm _ unitInterval.mul_le_left
    · rw [stepMap, (hlab ⟨(B k p.1.1.1, p.1.1.1), hmem p k⟩).1]
      rfl
  refine (HigherBord.isSmoothAlongFibres_of_contDiff_prod hg hφ).congr isOpen_univ fun q _ ↦ ?_
  change ec.symm (bumpSum δ (beadCentres hb q.2.1.1.1) _ (ec q.1)) = g (q.1, φ q.2)
  refine congrArg ec.symm ((sum_beadCentres hb _ (hBU _ q.2.2).1 (hBU _ q.2.2).2).trans
    (Finset.sum_congr rfl fun k _ ↦ ?_))
  simp only [φ, ofEuclid_toEuclid (hb.isTangFamily.fst_eq_zero _ _ (hmem q.2 k))]

/-- The nearness to the beads is continuous. -/
theorem continuous_beadWeight (δ : ℝ) (hb : IsBeadFamily c v) :
    Continuous fun q : Canon.Bordism.Ambient (2 + 1) × P ↦ beadWeight δ hb q.2 q.1 := by
  classical
  refine continuous_projIcc.comp (continuous_iff_continuousAt.2 fun q₀ ↦ ?_)
  obtain ⟨U, B, hU, hsU, hBc, -, hBU⟩ := exists_beadSections hb q₀.2
  have : Fintype {e // IsBead c (v q₀.2) e} := (finite_setOf_isBead hb q₀.2).fintype
  have hUo : Prod.snd ⁻¹' U ∈ 𝓝 q₀ :=
    (hU.preimage continuous_snd).mem_nhds (show q₀ ∈ Prod.snd ⁻¹' U from hsU)
  refine ContinuousAt.congr (f := fun q ↦ ∑ k, bumpWeight δ (toEuclid (2 + 1) (B k q.2))
    (toEuclid (2 + 1) q.1)) ?_ (eventually_of_mem hUo fun q hq ↦
      (sum_beadCentres hb (fun b ↦ bumpWeight δ b (toEuclid (2 + 1) q.1)) (hBU _ hq).1
        (hBU _ hq).2).symm)
  refine tendsto_finsetSum _ fun k _ ↦ ?_
  have hB : ContinuousAt (fun q : Canon.Bordism.Ambient (2 + 1) × P ↦ B k q.2) q₀ :=
    ((hBc k).continuousAt (hU.mem_nhds hsU)).comp continuous_snd.continuousAt
  have hE : ∀ e, ContinuousAt (toEuclid (2 + 1)) e := fun e ↦
    (toEuclid (2 + 1)).continuous.continuousAt
  have hp : ContinuousAt (fun q : Canon.Bordism.Ambient (2 + 1) × P ↦
      (toEuclid (2 + 1) (B k q.2), toEuclid (2 + 1) q.1)) q₀ :=
    ((hE _).comp hB).prodMk ((hE _).comp continuous_fst.continuousAt)
  have hc : Continuous fun p : TimeSpace × TimeSpace ↦ bumpWeight δ p.1 p.2 :=
    (contDiff_bumpWeight (E := TimeSpace) δ).continuous
  have h := (hc.tendsto _).comp hp
  simpa only [Function.comp_def] using h

/-- The centres are separated. -/
theorem IsStepRadius.isSeparated {δ : ℝ} {θ : I} (h : IsStepRadius c δ θ v)
    (hb : IsBeadFamily c v) (s : P) : IsSeparated δ (beadCentres hb s) := fun b hbm b' hbm' hne ↦ by
  obtain ⟨e, he, rfl⟩ := mem_beadCentres.1 hbm
  obtain ⟨e', he', rfl⟩ := mem_beadCentres.1 hbm'
  exact h.lt_of_bead s e' he' e he fun h ↦ hne (congrArg _ h)

/-- The lengths of the turned heads at a parameter and a time. -/
def stepLength (δ : ℝ) (θ : I) (hb : IsBeadFamily c v) (p : P × I)
    (e : Canon.Bordism.Ambient (2 + 1)) : I :=
  θ * p.2 * beadWeight δ hb p.1 e

/-- The family with the heads turned near the beads. -/
theorem IsStepRadius.isTangFamily_turned {δ : ℝ} {θ : I} (h : IsStepRadius c δ θ v)
    (hb : IsBeadFamily c v) :
    IsTangFamily fun p : P × I ↦ turnLabels (stepLength δ θ hb p) (v p.1) := by
  refine isTangFamily_turnLabels (hb.isTangFamily.comp ⟨Prod.fst, continuous_fst⟩)
    (stepLength δ θ hb) ?_ fun p e z hz ↦ ?_
  · have hw := continuous_beadWeight δ hb
    have he : Continuous fun x : totalSet fun p : P × I ↦ (v p.1).base ↦ (x.1.1, x.1.2.1) := by
      fun_prop
    have ha : Continuous fun x : totalSet fun p : P × I ↦ (v p.1).base ↦ x.1.2.2 := by fun_prop
    have hwe := hw.comp he
    simp only [Function.comp_def] at hwe
    simp only [stepLength]
    exact (continuous_const.mul ha).mul hwe
  by_cases hn : ∃ b ∈ beadCentres hb p.1, ‖toEuclid (2 + 1) e - b‖ ≤ δ
  · obtain ⟨b, hbm, hle⟩ := hn
    obtain ⟨e₀, he₀, rfl⟩ := mem_beadCentres.1 hbm
    exact (h.canTurn p.1 e₀ he₀ e z hz hle).mono
      (unitInterval.mul_le_left.trans unitInterval.mul_le_left)
  have hsum : ∑ b ∈ beadCentres hb p.1, bumpWeight δ b (toEuclid (2 + 1) e) = 0 :=
    Finset.sum_eq_zero fun b hbm ↦
      bumpWeight_eq_zero h.pos (not_le.1 fun hle ↦ hn ⟨b, hbm, hle⟩).le
  have h0 : stepLength δ θ hb p e = 0 := by
    simp only [stepLength, beadWeight, hsum, projIcc_left]
    exact mul_zero _
  rw [h0]
  exact canTurn_zero z

/-- The maps at the beads are small when the turns are. -/
theorem norm_stepMap_le {θ : I} {η : ℝ} (hb : IsBeadFamily c v)
    (hη : ∀ s e z, (v s).label e = some z → IsMiddle c z.1.1.2 → ∀ r ≤ θ,
      ‖(turnTo (upwardUnit z)
        (upwardUnit (shiftLabel r z))).toContinuousLinearEquiv.toContinuousLinearMap - 1‖ ≤ η)
    (s : P) (a : ℝ) (b : TimeSpace)
    (hbm : b ∈ beadCentres hb s) : ‖stepMap θ (v s) a (ofEuclid (2 + 1) b)‖ ≤ η := by
  obtain ⟨e, ⟨z, hz, hm⟩, rfl⟩ := mem_beadCentres.1 hbm
  rw [ofEuclid_toEuclid (hb.isTangFamily.fst_eq_zero s e (hb.isTangFamily.mem_union hz)),
    stepMap, hz]
  exact hη s e z hz hm _ unitInterval.mul_le_left

/-- At time zero nothing changes. -/
theorem stepChange_zero (δ : ℝ) (θ : I) (hb : IsBeadFamily c v)
    (x : (Fin 0 → ℝ) × (Fin (2 + 1) → ℝ)) (p : P × I) : stepChange δ θ hb (x, (p, 0)) = 0 := by
  refine (congrArg _ (Finset.sum_eq_zero fun b hbm ↦ ?_)).trans (map_zero _)
  obtain ⟨e, ⟨z, hz, hm⟩, rfl⟩ := mem_beadCentres.1 hbm
  dsimp only
  rw [ofEuclid_toEuclid (hb.isTangFamily.fst_eq_zero _ e (hb.isTangFamily.mem_union hz)), stepMap,
    hz]
  simp only [Option.elim_some, projIcc_left, sub_apply, one_apply_eq_self]
  rw [sub_eq_zero]
  change turnTo _ (upwardUnit (shiftLabel (θ * (0 : I)) z)) _ = _
  rw [mul_zero, shiftLabel_zero, turnTo_self]

omit [T2Space P] in
/-- Small maps at separated centres give changes contracting by one half. -/
theorem exists_contracting_radius : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ {δ : ℝ}, 0 < δ →
    ∀ {B : Finset TimeSpace}, IsSeparated δ B → ∀ {A : TimeSpace → TimeSpace →L[ℝ] TimeSpace},
      (∀ b ∈ B, ‖A b‖ ≤ η) → ∀ x x' : (Fin 0 → ℝ) × (Fin (2 + 1) → ℝ),
        ‖(euclid 0 (2 + 1)).symm (bumpSum δ B A (euclid 0 (2 + 1) x)) -
          (euclid 0 (2 + 1)).symm (bumpSum δ B A (euclid 0 (2 + 1) x'))‖ ≤
            1 / 2 * ‖x - x'‖ := by
  obtain ⟨L, hL, hlip⟩ := exists_bumpSum_lipschitz (E := TimeSpace)
  let ec := euclid 0 (2 + 1)
  let D : ℝ := L * (‖ec.symm.toContinuousLinearMap‖ * ‖ec.toContinuousLinearMap‖)
  have hD : 0 ≤ D := mul_nonneg hL (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hη : 0 < 1 / (2 * (D + 1)) := by positivity
  refine ⟨1 / (2 * (D + 1)), hη, (div_le_one (by positivity)).2 (by linarith),
    fun {δ} hδ {B} hB {A} hA x x' ↦ ?_⟩
  rw [← map_sub]
  refine (ec.symm.toContinuousLinearMap.le_opNorm _).trans ?_
  refine (mul_le_mul_of_nonneg_left (hlip hδ hη.le hB hA _ _) (norm_nonneg _)).trans ?_
  rw [← map_sub]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (ec.toContinuousLinearMap.le_opNorm _) (mul_nonneg hL hη.le)) (norm_nonneg _)).trans ?_
  refine le_of_eq_of_le (show _ = D * (1 / (2 * (D + 1))) * ‖x - x'‖ by simp only [D]; ring)
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [mul_one_div, div_le_div_iff₀ (by positivity) two_pos]
  linarith

omit [T2Space P] in
/-- The times within twice the radius of a bead avoid the intervals and lie between the outer
ones. -/
theorem IsStepRadius.not_mem_interval {δ : ℝ} {θ : I} (h : IsStepRadius c δ θ v)
    (hb : IsBeadFamily c v) (s : P) {x : (Fin 0 → ℝ) × (Fin (2 + 1) → ℝ)}
    {e : Canon.Bordism.Ambient (2 + 1)} (he : IsBead c (v s) e)
    (hle : ‖euclid 0 (2 + 1) x - toEuclid (2 + 1) e‖ ≤ 2 * δ) :
    (∀ i j, x.2 i ∉ Icc ((v s).base.lo i j) ((v s).base.hi i j)) ∧
      ∀ i, x.2 i ∈ Icc ((v s).base.hi i 0) ((v s).base.lo i (Fin.last (K i))) := by
  have hcoord : ∀ i, |x.2 i - e.2 i| ≤ 2 * δ := fun i ↦ by
    refine le_trans ?_ hle
    rw [← Real.norm_eq_abs]
    exact (congrArg _ (show x.2 i - e.2 i =
      (euclid 0 (2 + 1) x - toEuclid (2 + 1) e) (.inr i) from rfl)).trans_le
        (PiLp.norm_apply_le _ _)
  refine ⟨fun i j hx ↦ (h.lt_of_mem s e he i j _ hx).not_ge (hcoord i), fun i ↦ ?_⟩
  obtain ⟨G, hG⟩ := hb.isTangFamily.isMemberFamily
  have hlo : ∀ j, G.grid.lo i j s = (v s).base.lo i j := fun j ↦
    congrFun (congrFun (congrArg (·.lo) (congrFun hG s)) i) j
  have hhi : ∀ j, G.grid.hi i j s = (v s).base.hi i j := fun j ↦
    congrFun (congrFun (congrArg (·.hi) (congrFun hG s)) i) j
  have hlt : ∀ j, (v s).base.lo i j < (v s).base.hi i j := fun j ↦ by
    rw [← hlo, ← hhi]
    exact G.grid.lo_lt_hi i j s
  have h₁ := h.lt_of_mem s e he i 0 _ (right_mem_Icc.2 (hlt 0).le)
  have h₂ := h.lt_of_mem s e he i (Fin.last _) _ (left_mem_Icc.2 (hlt _).le)
  obtain ⟨hb₁, hb₂⟩ := he.between hb i
  rw [abs_of_neg (sub_neg.2 hb₁)] at h₁
  rw [abs_of_pos (sub_pos.2 hb₂)] at h₂
  obtain ⟨hc₁, hc₂⟩ := abs_le.1 (hcoord i)
  constructor <;> linarith

/-- The moved family with turned heads is a family over the same intervals. -/
theorem IsStepRadius.isParamFamilyIn {δ η : ℝ} {θ : I} (h : IsStepRadius c δ θ v)
    (hb : IsBeadFamily c v) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hmap : ∀ s a, ∀ b ∈ beadCentres hb s, ‖stepMap θ (v s) a (ofEuclid (2 + 1) b)‖ ≤ η)
    (F : Move (2 + 1) 0 ((P × I) × ℝ)) (hFc : F.change = stepChange δ θ hb)
    (G : ParamFamily 1 (2 + 1) 1 K (P × I))
    (hG : G.member = fun p ↦ (turnLabels (stepLength δ θ hb p) (v p.1)).base) :
    IsParamFamilyIn 1 0 (G.grid.pull (ContinuousMap.fst : C((P × I) × ℝ, P × I)))
      (F.apply '' (Prod.map id Prod.fst ⁻¹' G.part 0)) := by
  have hM := (isParamFamilyIn_part G hG (h.isTangFamily_turned hb)).pull
    (ContinuousMap.fst : C((P × I) × ℝ, P × I))
  have hlo : ∀ p i j, G.grid.lo i j p = (v p.1).base.lo i j := fun p i j ↦
    congrFun (congrFun (congrArg (·.lo) (congrFun hG p)) i) j
  have hhi : ∀ p i j, G.grid.hi i j p = (v p.1).base.hi i j := fun p i j ↦
    congrFun (congrFun (congrArg (·.hi) (congrFun hG p)) i) j
  let G' := G.grid.pull (ContinuousMap.fst : C((P × I) × ℝ, P × I))
  let T : Set ((Fin (2 + 1) → ℝ) × ((P × I) × ℝ)) :=
    {q | ∀ i, q.1 i ∈ Icc (G'.hi i 0 q.2) (G'.lo i (Fin.last (K i)) q.2)}
  have hT : IsClosed T := by
    simp only [T, Set.ofPred_forall]
    exact isClosed_iInter fun i ↦
      (isClosed_le ((G'.hi i 0).continuous.comp continuous_snd)
        ((continuous_apply i).comp continuous_fst)).inter
      (isClosed_le ((continuous_apply i).comp continuous_fst)
        ((G'.lo i _).continuous.comp continuous_snd))
  have hTbox : T ⊆ G'.box := fun q hq i ↦
    ⟨(G'.lo_lt_hi i 0 q.2).trans_le (hq i).1, (hq i).2.trans_lt (G'.lo_lt_hi i _ q.2)⟩
  have hzero : ∀ q : ((Fin 0 → ℝ) × (Fin (2 + 1) → ℝ)) × ((P × I) × ℝ),
      (∀ b ∈ beadCentres hb q.2.1.1, δ ≤ ‖euclid 0 (2 + 1) q.1 - b‖) → F.change q = 0 :=
    fun q hq ↦ by
      rw [hFc]
      exact (congrArg _ (bumpSum_eq_zero h.pos hq _)).trans (map_zero _)
  refine isParamFamilyIn_image_move hM F hT hTbox (fun q hq ↦ hzero q fun b hbm ↦ ?_)
    fun q hq i j hij ↦ ?_
  · obtain ⟨e, he, rfl⟩ := mem_beadCentres.1 hbm
    refine not_lt.1 fun hlt ↦ hq fun i ↦ ?_
    change q.1.2 i ∈ Icc (G.grid.hi i 0 q.2.1) (G.grid.lo i _ q.2.1)
    rw [hlo, hhi]
    exact (h.not_mem_interval hb q.2.1.1 he (hlt.le.trans (by linarith [h.pos]))).2 i
  set x := projLinear (2 + 1) 0 q.1
  by_cases hnear : ∃ b ∈ beadCentres hb q.2.1.1, ‖euclid 0 (2 + 1) x - b‖ ≤ δ
  · obtain ⟨b, hbm, hle⟩ := hnear
    obtain ⟨e, he, rfl⟩ := mem_beadCentres.1 hbm
    rw [F.time_apply] at hij
    change q.1.2 i + _ ∈ Icc (G.grid.lo i j q.2.1) (G.grid.hi i j q.2.1) at hij
    rw [hlo, hhi] at hij
    refine absurd hij ((h.not_mem_interval hb q.2.1.1 (x := x + F.change (x, q.2)) he ?_).1 i j)
    have hs : ‖euclid 0 (2 + 1) (F.change (x, q.2))‖ ≤ δ := by
      rw [hFc, stepChange, ContinuousLinearEquiv.apply_symm_apply]
      exact (norm_bumpSum_le h.pos hη0 (h.isSeparated hb _) (hmap q.2.1.1 q.2.2) _).trans
        (mul_le_of_le_one_left h.pos.le hη1)
    rw [map_add, add_sub_right_comm]
    exact (norm_add_le _ _).trans (le_of_le_of_eq (add_le_add hle hs) (two_mul δ).symm)
  have hz : (fun y ↦ F.change (y, q.2)) =ᶠ[𝓝 x] fun _ ↦ 0 := by
    refine (((beadCentres hb q.2.1.1).eventually_all.2 fun b hbm ↦ ?_ : ∀ᶠ y in 𝓝 x,
      ∀ b ∈ beadCentres hb q.2.1.1, δ < ‖euclid 0 (2 + 1) y - b‖).mono
        fun y hy ↦ hzero (y, q.2) fun b hbm ↦ (hy b hbm).le)
    exact continuousAt_const.eventually_lt (continuous_norm.comp (show Continuous fun y ↦
      euclid 0 (2 + 1) y - b by fun_prop)).continuousAt
      (not_le.1 fun hle ↦ hnear ⟨b, hbm, hle⟩)
  have h0 : F.change (x, q.2) = 0 := hz.self_of_nhds
  have hd : fibreDeriv F.change (x, q.2) = 0 := by
    change fderiv ℝ (fun y ↦ F.change (y, q.2)) x = 0
    rw [hz.fderiv_eq]
    exact fderiv_const_apply 0
  rw [F.time_apply] at hij
  obtain ⟨hx₁, hx₂⟩ : q.1.2 i ∈ Icc (G'.lo i j q.2) (G'.hi i j q.2) := by simpa [x, h0] using hij
  intro w
  obtain ⟨u, hu, huw⟩ := hM.submersive q hq i j ⟨hx₁, hx₂⟩ w
  refine ⟨F.tangentMap q u, Submodule.mem_map_of_mem hu, fun j' hj' ↦ ?_⟩
  rw [← huw j' hj']
  simp [Move.tangentMap, x] at hd ⊢
  simp [hd]

/-- **The beads stay, with shifted paths.** -/
theorem IsStepRadius.label_moved {δ : ℝ} {θ : I} (h : IsStepRadius c δ θ v)
    (hb : IsBeadFamily c v) (F : Move (2 + 1) 0 ((P × I) × ℝ))
    (hFc : F.change = stepChange δ θ hb) (hF : ∀ x p, F.change (x, (p, 0)) = 0) {p : P × I}
    {e : Canon.Bordism.Ambient (2 + 1)} {z : PathSpace (beadPlane S)}
    (hz : (movedMember F hF (p, (p.2 : ℝ))
      (turnLabels (stepLength δ θ hb p) (v p.1))).label e = some z)
    (hm : IsMiddle c z.1.1.2) :
    ∃ z₀, (v p.1).label e = some z₀ ∧ IsMiddle c z₀.1.1.2 ∧ z = shiftLabel (θ * p.2) z₀ := by
  have hv := hb.isTangFamily
  let ec := euclid 0 (2 + 1)
  obtain ⟨z₁, hz₁, rfl⟩ := Option.map_eq_some_iff.1 hz
  obtain ⟨z₀, hz₀, rfl⟩ := Option.map_eq_some_iff.1 hz₁
  change IsMiddle c (turnLabel _ z₀).1.1.2 at hm
  rw [turnLabel_fst] at hm
  set e₀ := unmovedPoint F (p, (p.2 : ℝ)) e with he₀
  have hbead : toEuclid (2 + 1) e₀ ∈ beadCentres hb p.1 :=
    mem_beadCentres.2 ⟨e₀, ⟨z₀, hz₀, hm⟩, rfl⟩
  have hfix : movedPoint F (p, (p.2 : ℝ)) e₀ = e₀ := by
    have h0 : F.change (projLinear (2 + 1) 0 e₀, (p, (p.2 : ℝ))) = 0 := by
      rw [hFc]
      exact (congrArg ec.symm (bumpSum_centre h.pos (h.isSeparated hb p.1) hbead _)).trans
        (map_zero _)
    simp [movedPoint, Move.apply, h0]
  have heq : e₀ = e := by rw [← hfix, he₀, movedPoint_unmovedPoint]
  refine ⟨z₀, heq ▸ hz₀, hm, ?_⟩
  have hone : beadWeight δ hb p.1 e₀ = 1 := by
    rw [beadWeight, Finset.sum_eq_single (toEuclid (2 + 1) e₀) (fun b hbm hne ↦
      bumpWeight_eq_zero h.pos (not_lt.1 fun hlt ↦ hne ((h.isSeparated hb p.1).eq hbm hbead hlt.le
        (by simpa using h.pos.le)))) fun h' ↦ absurd hbead h',
      (eventually_bumpWeight_eq_one δ _).self_of_nhds, projIcc_right]
    rfl
  have hk : stepLength δ θ hb p e₀ = θ * p.2 := by simp only [stepLength, hone, mul_one]
  have hturn : CanTurn (θ * p.2) z₀ :=
    (h.canTurn p.1 e₀ ⟨z₀, hz₀, hm⟩ e₀ z₀ hz₀ (by simpa using h.pos.le)).mono
      unitInterval.mul_le_left
  have hl : turnLabel (stepLength δ θ hb p e₀) z₀ = headTurn (θ * p.2) z₀ hturn := by
    rw [hk, turnLabel, dif_pos hturn]
  refine (congrArg (pushLabel _ _ _) hl).trans (pushLabel_headTurn _ _ hturn _ _ _ fun τ u ↦ ?_)
  set a : ℝ := (1 - (τ : ℝ)) • (p.2 : ℝ) with ha
  have hev : (fun y ↦ F.change (y, (p, a))) =ᶠ[𝓝 (projLinear (2 + 1) 0 e₀)]
      fun y ↦ ec.symm (stepMap θ (v p.1) a e₀ (ec y - toEuclid (2 + 1) e₀)) := by
    filter_upwards [ec.continuous.continuousAt.eventually
      (bumpSum_eq_near h.pos (h.isSeparated hb p.1) hbead
        fun b ↦ stepMap θ (v p.1) a (ofEuclid (2 + 1) b))] with y hy
    rw [hFc]
    refine congrArg ec.symm (hy.trans ?_)
    rw [ofEuclid_toEuclid (hv.fst_eq_zero _ e₀ (hv.mem_union hz₀))]
  have hfd : HasFDerivAt (fun y ↦ F.change (y, (p, a)))
      (ec.symm.toContinuousLinearMap.comp
        ((stepMap θ (v p.1) a e₀).comp ec.toContinuousLinearMap))
      (projLinear (2 + 1) 0 e₀) :=
    ((ec.symm.toContinuousLinearMap.hasFDerivAt.comp _
      ((ContinuousLinearMap.hasFDerivAt _).comp _ (ec.hasFDerivAt.sub_const _)))
        ).congr_of_eventuallyEq hev
  change toEuclid (2 + 1) (F.tangentMap (e₀, (p, a)) (ofEuclid (2 + 1) u)) = _
  have hof : projLinear (2 + 1) 0 (ofEuclid (2 + 1) u) = ec.symm u := projLinear_inclLinear _
  rw [Move.tangentMap, fibreDeriv, hfd.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearEquiv.coe_coe, hof, ContinuousLinearEquiv.apply_symm_apply, map_add,
    toEuclid_ofEuclid]
  change u + toEuclid (2 + 1) (ofEuclid (2 + 1) _) = _
  rw [toEuclid_ofEuclid, stepMap, hz₀]
  simp only [Option.elim_some, sub_apply, one_apply_eq_self, add_sub_cancel]
  have ht : projIcc (0 : ℝ) 1 zero_le_one a = p.2 * unitInterval.symm τ := by
    refine Subtype.ext ?_
    rw [coe_projIcc, ha, smul_eq_mul, Set.Icc.coe_mul, unitInterval.coe_symm_eq, mul_comm,
      max_eq_right, min_eq_right]
    · exact mul_le_one₀ p.2.2.2 (sub_nonneg.2 τ.2.2) (by linarith [τ.2.1])
    · exact le_min zero_le_one (mul_nonneg p.2.2.1 (sub_nonneg.2 τ.2.2))
  rw [ht, headVector, mul_assoc]
  rfl

omit [T2Space P] in
/-- **A short turn at all beads.** There is a radius such that a family over compact parameters
whose upward vectors vary less over the first `θ` of the paths at the beads moves, fixing the
beads, so that at time `a` the paths at the beads are shifted by `θ a`. -/
theorem exists_turnStep : ∃ ρ : ℝ, 0 < ρ ∧ ∀ {K : Fin (2 + 1) → ℕ} {c : ℕ} {P : Type}
    [TopologicalSpace P] [CompactSpace P] [T2Space P] {v : P → TangMember (beadPlane S) K},
    IsBeadFamily c v → ∀ θ : I, (∀ s e z, (v s).label e = some z → IsMiddle c z.1.1.2 →
      ∀ r ≤ θ, ‖upwardUnit (shiftLabel r z) - upwardUnit z‖ < ρ) →
    ∃ w : P × I → TangMember (beadPlane S) K, IsBeadFamily c w ∧ (∀ s, w (s, 0) = v s) ∧
      ∀ s a e z, (w (s, a)).label e = some z → IsMiddle c z.1.1.2 →
        ∃ z₀, (v s).label e = some z₀ ∧ IsMiddle c z₀.1.1.2 ∧ z = shiftLabel (θ * a) z₀ := by
  obtain ⟨η, hη, hη1, hcontr⟩ := exists_contracting_radius
  obtain ⟨ρ, hρ, hρ1, hturn⟩ := exists_turn_radius hη
  refine ⟨ρ, hρ, fun {K c P} _ _ _ {v} hb θ hθ ↦ ?_⟩
  have hcan : ∀ s e z, (v s).label e = some z → IsMiddle c z.1.1.2 → CanTurn θ z :=
    fun s e z hz hm ↦ canTurn_of_near fun r hr ↦ (hθ s e z hz hm r hr).trans_le hρ1
  obtain ⟨δ, h⟩ := exists_stepRadius hb hcan
  have hmap := norm_stepMap_le (θ := θ) hb fun s e z hz hm r hr ↦
    hturn _ _ (norm_upwardUnit _) (norm_upwardUnit _) (hθ s e z hz hm r hr)
  let F : Move (2 + 1) 0 ((P × I) × ℝ) := Move.ofContracting (stepChange δ θ hb)
    (isSmoothAlongFibres_stepChange δ hb hcan)
    (fun q x x' ↦ hcontr h.pos (h.isSeparated hb q.1.1) (hmap q.1.1 q.2) x x')
    ⟨_, fun q ↦ ((euclid 0 (2 + 1)).symm.toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left
        (norm_bumpSum_le h.pos hη.le (h.isSeparated hb _) (hmap q.2.1.1 q.2.2) _) (norm_nonneg _))⟩
  have hF : ∀ x p, F.change (x, (p, 0)) = 0 := stepChange_zero δ θ hb
  have hv₁ := h.isTangFamily_turned hb
  obtain ⟨G, hG⟩ := hv₁.isMemberFamily
  have hw := (isTangFamily_movedMember F hF G hG hv₁
    (h.isParamFamilyIn hb hη.le hη1 hmap F rfl G hG)).comp
    (⟨fun p ↦ (p, (p.2 : ℝ)), continuous_id.prodMk (continuous_subtype_val.comp continuous_snd)⟩ :
      C(P × I, (P × I) × ℝ))
  refine ⟨_, isBeadFamily_of_avoidsIntervals hw (fun p ↦ IsPassingUp.moved
    (fun p : P × I ↦ (hb.passingUp p.1).turnLabels (stepLength δ θ hb p)) hv₁ F hF
    (p, (p.2 : ℝ))) fun p e z hz hm ↦ ?_, fun s ↦ ?_,
    fun s a e z hz hm ↦ h.label_moved hb F rfl hF hz hm⟩
  · obtain ⟨z₀, hz₀, hm₀, -⟩ := h.label_moved hb F rfl hF hz hm
    exact hb.avoidsIntervals p.1 e z₀ hz₀ hm₀
  · refine (movedMember_zero F hF _ _).trans (TangMember.ext rfl (funext fun e ↦ ?_))
    change ((v s).label e).map (turnLabel (θ * (0 : I) * _)) = (v s).label e
    rw [mul_zero, zero_mul, show (turnLabel (0 : I) : PathSpace (beadPlane S) → _) = id from
      funext turnLabel_zero, Option.map_id_fun]
    rfl

end HigherFusion.Bead

end
