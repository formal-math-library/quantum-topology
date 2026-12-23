import Canon.HigherFusion.Ribbon.Proofs.BeadCrossing
import Canon.Bridge.Proofs.HigherBord.Families.Tangent
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.GraphSubmanifold
import Canon.TangleGeneral.Continuous.Proofs.MovedMember
import Mathlib.Topology.Order.IntermediateValue

/-!
# Moving beads

In a family of tangles whose heights pass the middles upwards the beads move continuously and
none is born or lost: near a bead the family is a family of graphs over any linear form of the
times that is positive on an upward vector, on which the height passes its middle once.  So the
beads on a compact piece of a member are finitely many.

## Main results

* `HigherFusion.Bead.exists_beadSection`: the moving bead.
* `HigherFusion.Bead.finite_beads`: finiteness over compact sets.
-/

open Set Filter Canon.Bordism HigherBord
open CobordismLow (totalSet)
open TangleGeneral TangleGeneral.Continuous
open TangleGeneral.Labels (PathSpace)
open scoped Topology unitInterval RealInnerProductSpace

noncomputable section

namespace HigherFusion.Bead

/-- A function which passes a value upwards wherever it takes it takes it at most once on an
interval. -/
theorem eq_of_passing {f : ℝ → ℝ} {y a b : ℝ} (hf : ContinuousOn f (Icc a b))
    (hcr : ∀ t ∈ Icc a b, f t = y →
      ∀ᶠ t' in 𝓝 t, t' ∈ Icc a b → (t < t' → y < f t') ∧ (t' < t → f t' < y))
    {t₁ t₂ : ℝ} (h₁ : t₁ ∈ Icc a b) (h₂ : t₂ ∈ Icc a b) (e₁ : f t₁ = y) (e₂ : f t₂ = y) :
    t₁ = t₂ := by
  by_contra hne
  wlog hlt : t₁ < t₂ generalizing t₁ t₂
  · exact this h₂ h₁ e₂ e₁ (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (hcr t₁ h₁ e₁)
  set c := min t₂ (t₁ + ε / 2)
  have hc₁ : t₁ < c := lt_min hlt (by linarith)
  have hc₂ : c ≤ t₂ := min_le_left _ _
  have hc : y < f c := (hball (by
    rw [Real.dist_eq, abs_of_pos (sub_pos.2 hc₁)]
    linarith [min_le_right t₂ (t₁ + ε / 2)]) ⟨h₁.1.trans hc₁.le, hc₂.trans h₂.2⟩).1 hc₁
  have hsub : Icc c t₂ ⊆ Icc a b := fun t ht ↦ ⟨(h₁.1.trans hc₁.le).trans ht.1, ht.2.trans h₂.2⟩
  let Z : Set ℝ := {t ∈ Icc c t₂ | f t ≤ y}
  have hZne : Z.Nonempty := ⟨t₂, right_mem_Icc.2 hc₂, e₂.le⟩
  have hZc : IsClosed Z := (hf.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hZb : BddBelow Z := ⟨c, fun t ht ↦ ht.1.1⟩
  obtain ⟨hzI, hzy⟩ := hZc.csInf_mem hZne hZb
  set z := sInf Z
  have hzc : c < z := lt_of_le_of_ne hzI.1 fun e ↦ (hzy.trans_lt hc).ne (e ▸ rfl)
  have hnot : ∀ t ∈ Ico c z, y < f t := fun t ht ↦ not_le.1 fun h ↦
    not_le.2 ht.2 (csInf_le hZb ⟨⟨ht.1, ht.2.le.trans hzI.2⟩, h⟩)
  have hzy' : f z = y := by
    refine le_antisymm hzy ?_
    have : (𝓝[Ico c z] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
      rw [closure_Ico hzc.ne]; exact right_mem_Icc.2 hzc.le)
    exact ge_of_tendsto ((hf z (hsub hzI)).mono fun t ht ↦
      hsub ⟨ht.1, ht.2.le.trans hzI.2⟩)
      (eventually_nhdsWithin_of_forall fun t ht ↦ (hnot t ht).le)
  obtain ⟨ε', hε', hball'⟩ := Metric.eventually_nhds_iff.1 (hcr z (hsub hzI) hzy')
  set d := max c (z - ε' / 2)
  have hd₁ : d < z := max_lt hzc (by linarith)
  have hd₂ : c ≤ d := le_max_left _ _
  refine (hnot d ⟨hd₂, hd₁⟩).not_gt ((hball' ?_ (hsub ⟨hd₂, hd₁.le.trans hzI.2⟩)).2 hd₁)
  rw [Real.dist_eq, abs_of_neg (sub_neg.2 hd₁)]
  linarith [le_max_right c (z - ε' / 2)]

/-- Middles less than one apart are equal. -/
theorem IsMiddle.eq_of_abs_sub_lt {c : ℕ} {x y : ℝ} (hx : IsMiddle c x) (hy : IsMiddle c y)
    (h : |x - y| < 1) : x = y := by
  obtain ⟨i, -, rfl⟩ := hx
  obtain ⟨j, -, rfl⟩ := hy
  obtain ⟨h₁, h₂⟩ := abs_lt.1 h
  have h₁' : (j : ℝ) < ((i + 1 : ℕ) : ℝ) := by push_cast; linarith
  have h₂' : (i : ℝ) < ((j + 1 : ℕ) : ℝ) := by push_cast; linarith
  rw [show i = j by have := Nat.cast_lt.1 h₁'; have := Nat.cast_lt.1 h₂'; omega]

variable {S : Type} [TopologicalSpace S] {K : Fin (2 + 1) → ℕ} {c : ℕ} {P : Type}
  [TopologicalSpace P] {v : P → TangMember (beadPlane S) K}

/-- **Families of graphs over a form.** Near a labelled point at which a form of the times is
positive on an upward vector a family of tangles consists of the values of one continuous
function of the values of the form and the parameter. -/
theorem exists_formGraph (hv : IsTangFamily v) {s₀ : P} {e₀ : Canon.Bordism.Ambient (2 + 1)}
    {z₀ : PathSpace (beadPlane S)} (hz₀ : (v s₀).label e₀ = some z₀) {w₀ : TimeSpace}
    (hw₀ : IsUpwardVector z₀.1.2 w₀) (φ : TimeSpace →L[ℝ] ℝ) (hφ : φ w₀ ≠ 0) :
    ∃ (O : Set (ℝ × P)) (W : Set (Canon.Bordism.Ambient (2 + 1) × P))
      (sec : ℝ × P → Canon.Bordism.Ambient (2 + 1)),
      IsOpen O ∧ IsOpen W ∧ (e₀, s₀) ∈ W ∧ ContinuousOn sec O ∧
      (∀ q ∈ O, sec q ∈ (v q.2).base.union ∧ φ (toEuclid (2 + 1) (sec q)) = q.1) ∧
      ∀ q ∈ W, q.1 ∈ (v q.2).base.union →
        (φ (toEuclid (2 + 1) q.1), q.2) ∈ O ∧ sec (φ (toEuclid (2 + 1) q.1), q.2) = q.1 := by
  obtain ⟨lab, -, hlab⟩ := hv.exists_label
  obtain ⟨G, hG⟩ := hv.isMemberFamily
  have hM := isParamFamilyIn_part G hG hv
  have hpart : ∀ (e : Canon.Bordism.Ambient (2 + 1)) (s : P),
      (e, s) ∈ G.part 0 ↔ e ∈ (v s).base.union := fun e s ↦
    Set.ext_iff.1 (fibre_part_eq_union G hG s) e
  have he₀ : e₀ ∈ (v s₀).base.union := hv.mem_union hz₀
  obtain ⟨hlab₀, hadm⟩ := hlab ⟨(e₀, s₀), he₀⟩
  obtain rfl := Option.some_injective _ (hz₀.symm.trans hlab₀)
  let E := (Fin 0 → ℝ) × (Fin (2 + 1) → ℝ)
  let M : Set (E × P) := paramIncl 0 ⁻¹' G.part 0
  let q₀ : E × P := (projLinear (2 + 1) 0 e₀, s₀)
  have hq₀ : paramIncl 0 q₀ = (e₀, s₀) :=
    paramIncl_projLinear (p := (e₀, s₀)) (hM.eq_zero _ ((hpart _ _).2 he₀))
  have hq₀M : q₀ ∈ M := by
    show paramIncl 0 q₀ ∈ G.part 0
    rw [hq₀]
    exact (hpart _ _).2 he₀
  let τ : E →L[ℝ] ℝ := φ.comp (euclid 0 (2 + 1)).toContinuousLinearMap
  obtain ⟨u, hu, huw⟩ := hadm.start_apply_eq_zero.1 hw₀.ne_zero.2
  have hu' : u ∈ paramTangent (G.part 0) (e₀, s₀) := by
    rwa [paramTangent, fibre_part_eq_union G hG s₀]
  rw [← hq₀, paramTangent_paramIncl hM.eq_zero] at hu'
  obtain ⟨u', hu', rfl⟩ := hu'
  have hτu : τ u' = φ w₀ := by
    rw [← huw]
    change φ (euclid 0 (2 + 1) u') =
      φ (euclid 0 (2 + 1) (projLinear (2 + 1) 0 (inclLinear (2 + 1) 0 u')))
    rw [projLinear_inclLinear]
  obtain ⟨T, pr, O, W, sec, hT, hpr, hprτ, hO, hW, hpW, hsec, hval, huniq⟩ :=
    hM.isFibrewiseSubmanifold.exists_graph_preserving hq₀M τ ⟨u', hu', hτu ▸ hφ⟩
  -- the form is a coordinate of the line
  set a := τ (pr u' : E) with ha_def
  have ha : a ≠ 0 := by rw [ha_def, hprτ, hτu]; exact hφ
  let L : ℝ → T := fun t ↦ (t / a) • pr u'
  have hL : Continuous L := (continuous_id.div_const a).smul continuous_const
  have hτL : ∀ t, τ (L t : E) = t := fun t ↦ by
    simp only [L, Submodule.coe_smul, map_smul, smul_eq_mul]
    exact div_mul_cancel₀ t ha
  have hLτ : ∀ y : T, L (τ (y : E)) = y := fun y ↦ by
    obtain ⟨b, rfl⟩ := exists_smul_eq_of_finrank_eq_one hT
      (show pr u' ≠ 0 from fun h ↦ ha (by simp [a, h])) y
    simp only [L, Submodule.coe_smul, map_smul, smul_eq_mul]
    rw [mul_div_assoc, div_self ha, mul_one]
  have hLpr : ∀ e : E, L (τ e) = pr e := fun e ↦ by rw [← hprτ e, hLτ]
  let π₀ : Canon.Bordism.Ambient (2 + 1) × P → E × P :=
    fun q ↦ (projLinear (2 + 1) 0 q.1, q.2)
  have hπ₀ : Continuous π₀ :=
    ((projLinear (2 + 1) 0).continuous.comp continuous_fst).prodMk continuous_snd
  refine ⟨{q | (L q.1, q.2) ∈ O}, π₀ ⁻¹' W, fun q ↦ inclLinear (2 + 1) 0 (sec (L q.1, q.2)),
    hO.preimage ((hL.comp continuous_fst).prodMk continuous_snd), hW.preimage hπ₀, hpW,
    (inclLinear (2 + 1) 0).continuous.comp_continuousOn (hsec.continuousOn.comp
      ((hL.comp continuous_fst).prodMk continuous_snd).continuousOn fun q hq ↦ hq),
    fun q hq ↦ ⟨?_, ?_⟩, fun q hq hqM ↦ ?_⟩
  · have h := (hval _ hq).1
    change paramIncl 0 (sec (L q.1, q.2), q.2) ∈ G.part 0 at h
    rw [paramIncl_eq] at h
    exact (hpart _ _).1 h
  · change φ (euclid 0 (2 + 1)
      (projLinear (2 + 1) 0 (inclLinear (2 + 1) 0 (sec (L q.1, q.2))))) = q.1
    rw [projLinear_inclLinear]
    change τ (sec (L q.1, q.2)) = q.1
    rw [← hprτ, (hval _ hq).2, hτL]
  · have hincl : paramIncl 0 (π₀ q) = q :=
      paramIncl_projLinear (hM.eq_zero q ((hpart _ _).2 hqM))
    obtain ⟨h₁, h₂⟩ := huniq (π₀ q) hq (show paramIncl 0 (π₀ q) ∈ G.part 0 by
      rw [hincl]; exact (hpart _ _).2 hqM)
    have hh : L (φ (toEuclid (2 + 1) q.1)) = pr (π₀ q).1 := hLpr (π₀ q).1
    refine ⟨show (L (φ (toEuclid (2 + 1) q.1)), q.2) ∈ O by rw [hh]; exact h₁, ?_⟩
    change inclLinear (2 + 1) 0 (sec (L (φ (toEuclid (2 + 1) q.1)), q.2)) = q.1
    rw [hh, show sec (pr (π₀ q).1, q.2) = (π₀ q).1 from h₂]
    exact (congrArg Prod.fst ((paramIncl_eq _).symm.trans hincl) :)

/-- **The moving bead.** Near a bead there is, over the nearby parameters, exactly one bead, which
moves continuously; the height is on the two sides of its middle as a form positive on an upward
vector is on the two sides of its value at the bead. -/
theorem exists_beadSection (hv : IsTangFamily v) (hp : ∀ s, IsPassingUp c (v s)) {s₀ : P}
    {e₀ : Canon.Bordism.Ambient (2 + 1)} {z₀ : PathSpace (beadPlane S)}
    (hz₀ : (v s₀).label e₀ = some z₀) (hm : IsMiddle c z₀.1.1.2) {w₀ : TimeSpace}
    (hw₀ : IsUpwardVector z₀.1.2 w₀) (φ : TimeSpace →L[ℝ] ℝ) (hφ : 0 < φ w₀) :
    ∃ (U : Set P) (W : Set (Canon.Bordism.Ambient (2 + 1)))
      (b : P → Canon.Bordism.Ambient (2 + 1)),
      IsOpen U ∧ s₀ ∈ U ∧ IsOpen W ∧ e₀ ∈ W ∧ b s₀ = e₀ ∧ ContinuousOn b U ∧
      (∀ s ∈ U, b s ∈ W ∧ ∃ z, (v s).label (b s) = some z ∧ z.1.1.2 = z₀.1.1.2) ∧
      ∀ s ∈ U, ∀ e ∈ W, ∀ z, (v s).label e = some z →
        (IsMiddle c z.1.1.2 → e = b s) ∧
          (z.1.1.2 < z₀.1.1.2 ↔ φ (toEuclid (2 + 1) e) < φ (toEuclid (2 + 1) (b s))) ∧
          (z₀.1.1.2 < z.1.1.2 ↔ φ (toEuclid (2 + 1) (b s)) < φ (toEuclid (2 + 1) e)) := by
  set y := z₀.1.1.2
  obtain ⟨lab, hlabc, hlab⟩ := hv.exists_label
  have he₀ : e₀ ∈ (v s₀).base.union := hv.mem_union hz₀
  obtain ⟨O, W, sec, hO, hW, hpW, hsec, hval, huniq⟩ := exists_formGraph hv hz₀ hw₀ φ hφ.ne'
  obtain ⟨ht₀, hsec₀⟩ := huniq (e₀, s₀) hpW he₀
  set t₀ := φ (toEuclid (2 + 1) e₀)
  -- the label along the graphs
  classical
  let gl : ℝ × P → PathSpace (beadPlane S) := fun q ↦
    if h : sec q ∈ (v q.2).base.union then lab ⟨(sec q, q.2), h⟩ else z₀
  have hgl : ContinuousOn gl O := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hc : Continuous fun q : O ↦ lab ⟨(sec q.1, q.1.2), (hval q.1 q.2).1⟩ :=
      hlabc.comp (((continuousOn_iff_continuous_domRestrict.1 hsec).prodMk
        (continuous_snd.comp continuous_subtype_val)).subtype_mk _)
    refine hc.congr fun q ↦ ?_
    simp only [Set.domRestrict_apply, gl, dif_pos (hval q.1 q.2).1]
  have hlab' : ∀ q ∈ O, (v q.2).label (sec q) = some (gl q) := fun q hq ↦ by
    simp only [gl, dif_pos (hval q hq).1]
    exact (hlab ⟨(sec q, q.2), (hval q hq).1⟩).1
  let g : ℝ × P → ℝ := fun q ↦ (gl q).1.1.2
  have hh : Continuous fun z : PathSpace (beadPlane S) ↦ z.1.1.2 :=
    continuous_snd.comp (continuous_fst.comp continuous_subtype_val)
  have hg : ContinuousOn g O := hh.comp_continuousOn hgl
  have hgl₀ : gl (t₀, s₀) = z₀ := Option.some_injective _ <| by
    rw [← hlab' _ ht₀, hsec₀]
    exact hz₀
  have hg₀ : g (t₀, s₀) = y := by
    change (gl (t₀, s₀)).1.1.2 = y
    rw [hgl₀]
  -- upward vectors near the bead
  let N : Set (PathSpace (beadPlane S)) :=
    {z | IsUpwardVector z.1.2 (w₀ - (z.1.2 0).1 w₀) ∧ 0 < φ (w₀ - (z.1.2 0).1 w₀)}
  have hN : N ∈ 𝓝 z₀ := by
    have hc : Continuous fun z : PathSpace (beadPlane S) ↦ φ (w₀ - (z.1.2 0).1 w₀) :=
      φ.continuous.comp (continuous_const.sub ((continuous_subtype_val.comp
        ((continuous_eval_const (0 : I)).comp
          (continuous_snd.comp continuous_subtype_val))).clm_apply continuous_const))
    refine hw₀.eventually_near.and (continuousAt_const.eventually_lt hc.continuousAt ?_)
    rwa [hw₀.ne_zero.2, sub_zero]
  have hcr : ∀ q ∈ O, gl q ∈ N → g q = y → ∀ᶠ t in 𝓝 q.1, (t, q.2) ∈ O ∧
      (q.1 < t → y < g (t, q.2)) ∧ (t < q.1 → g (t, q.2) < y) := by
    intro q hq ⟨hup, hpos⟩ hgq
    have hc := IsPassingUp.eventually_of_pos hp hv (hlab' q hq)
      (show IsMiddle c (g q) by rw [hgq]; exact hm) hup hpos
    rw [(hval q hq).2] at hc
    have hcont : ContinuousAt (fun t ↦ sec (t, q.2)) q.1 :=
      ContinuousAt.comp (g := sec) (hsec.continuousAt (hO.mem_nhds hq))
        (continuous_id.prodMk continuous_const).continuousAt
    have hto : ∀ᶠ t in 𝓝 q.1, (t, q.2) ∈ O :=
      ((continuous_id.prodMk continuous_const).continuousAt (x := q.1)).eventually
        (hO.mem_nhds hq)
    have hin : Tendsto (fun t ↦ sec (t, q.2)) (𝓝 q.1) (𝓝[(v q.2).base.union] (sec q)) :=
      tendsto_nhdsWithin_iff.2 ⟨hcont, hto.mono fun t ht ↦ (hval _ ht).1⟩
    filter_upwards [hin.eventually hc, hto] with t ht htO
    obtain ⟨hl, hr⟩ := ht _ (hlab' (t, q.2) htO)
    rw [(hval (t, q.2) htO).2] at hl hr
    exact ⟨htO, fun h ↦ by rw [← hgq]; exact hr h, fun h ↦ by rw [← hgq]; exact hl h⟩
  -- a small box around the bead
  have hnear : ∀ᶠ q in 𝓝 (t₀, s₀), q ∈ O ∧ gl q ∈ N ∧ |g q - y| < 1 := by
    refine Filter.Eventually.and (hO.mem_nhds ht₀) (Filter.Eventually.and ?_ ?_)
    · exact (hgl.continuousAt (hO.mem_nhds ht₀)).preimage_mem_nhds (hgl₀.symm ▸ hN)
    · have h := (hg.continuousAt (hO.mem_nhds ht₀)).eventually (Metric.ball_mem_nhds _ one_pos)
      filter_upwards [h] with q hq
      rwa [hg₀, Real.dist_eq] at hq
  obtain ⟨J, hJ, U₀, hU₀, hJU⟩ := mem_nhds_prod_iff.1 hnear
  have hgl₀N : gl (t₀, s₀) ∈ N := hgl₀.symm ▸ mem_of_mem_nhds hN
  obtain ⟨δ, hδ, hδ'⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (inter_mem hJ (show {t | (t₀ < t → y < g (t, s₀)) ∧ (t < t₀ → g (t, s₀) < y)} ∈ 𝓝 t₀ from
      (hcr _ ht₀ hgl₀N hg₀).mono fun t ht ↦ ht.2))
  rw [Real.closedBall_eq_Icc] at hδ'
  have hl : t₀ - δ ∈ Icc (t₀ - δ) (t₀ + δ) := left_mem_Icc.2 (by linarith)
  have hr : t₀ + δ ∈ Icc (t₀ - δ) (t₀ + δ) := right_mem_Icc.2 (by linarith)
  have hin : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), ∀ s ∈ U₀,
      (t, s) ∈ O ∧ gl (t, s) ∈ N ∧ |g (t, s) - y| < 1 :=
    fun t ht s hs ↦ hJU (mk_mem_prod (hδ' ht).1 hs)
  have hs₀ : s₀ ∈ U₀ := mem_of_mem_nhds hU₀
  have hends : ∀ᶠ s in 𝓝 s₀, s ∈ U₀ ∧ g (t₀ - δ, s) < y ∧ y < g (t₀ + δ, s) := by
    refine Filter.Eventually.and hU₀ (Filter.Eventually.and ?_ ?_)
    · exact ((ContinuousAt.comp (g := g) (hg.continuousAt (hO.mem_nhds (hin _ hl _ hs₀).1))
        (continuous_const.prodMk continuous_id).continuousAt)).eventually_lt continuousAt_const
          ((hδ' hl).2.2 (by linarith))
    · exact continuousAt_const.eventually_lt ((ContinuousAt.comp (g := g)
        (hg.continuousAt (hO.mem_nhds (hin _ hr _ hs₀).1))
        (continuous_const.prodMk continuous_id).continuousAt)) ((hδ' hr).2.1 (by linarith))
  obtain ⟨U, hUsub, hU, hsU⟩ := _root_.mem_nhds_iff.1 hends
  have hgs : ∀ s ∈ U, ContinuousOn (fun t ↦ g (t, s)) (Icc (t₀ - δ) (t₀ + δ)) := fun s hs ↦
    hg.comp (continuous_id.prodMk continuous_const).continuousOn
      fun t ht ↦ (hin t ht s (hUsub hs).1).1
  have honce : ∀ s ∈ U, ∀ t₁ ∈ Icc (t₀ - δ) (t₀ + δ), ∀ t₂ ∈ Icc (t₀ - δ) (t₀ + δ),
      g (t₁, s) = y → g (t₂, s) = y → t₁ = t₂ := fun s hs t₁ h₁ t₂ h₂ e₁ e₂ ↦
    eq_of_passing (hgs s hs) (fun t ht hgt ↦
      (hcr (t, s) (hin t ht s (hUsub hs).1).1 (hin t ht s (hUsub hs).1).2.1 hgt).mono
        fun t' h' _ ↦ h'.2) h₁ h₂ e₁ e₂
  have hzero : ∀ s ∈ U, ∃ t ∈ Ioo (t₀ - δ) (t₀ + δ), g (t, s) = y := fun s hs ↦
    intermediate_value_Ioo (by linarith) (hgs s hs) ⟨(hUsub hs).2.1, (hUsub hs).2.2⟩
  choose! β hβ hgβ using hzero
  have hlow : ∀ s ∈ U, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), (g (t, s) < y ↔ t < β s) := by
    intro s hs t ht
    have hβI := Ioo_subset_Icc_self (hβ s hs)
    constructor
    · intro hlt
      by_contra hle
      obtain ⟨t', ht', he⟩ := intermediate_value_Icc ht.2 ((hgs s hs).mono
        fun u hu ↦ ⟨ht.1.trans hu.1, hu.2⟩) ⟨hlt.le, (hUsub hs).2.2.le⟩
      obtain rfl := honce s hs t' ⟨ht.1.trans ht'.1, ht'.2⟩ (β s) hβI he (hgβ s hs)
      obtain rfl : t = β s := le_antisymm ht'.1 (not_lt.1 hle)
      exact hlt.ne (hgβ s hs)
    · intro hlt
      refine lt_of_le_of_ne (not_lt.1 fun hgt ↦ ?_) fun he ↦
        hlt.ne (honce s hs t ht (β s) hβI he (hgβ s hs))
      obtain ⟨t', ht', he⟩ := intermediate_value_Icc ht.1 ((hgs s hs).mono
        fun u hu ↦ ⟨hu.1, hu.2.trans ht.2⟩) ⟨(hUsub hs).2.1.le, hgt.le⟩
      exact (ht'.2.trans_lt hlt).ne
        (honce s hs t' ⟨ht'.1, ht'.2.trans ht.2⟩ (β s) hβI he (hgβ s hs))
  have hhigh : ∀ s ∈ U, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), (y < g (t, s) ↔ β s < t) := by
    intro s hs t ht
    refine ⟨fun h ↦ not_le.1 fun hle ↦ ?_, fun h ↦ not_le.1 fun hle ↦ ?_⟩
    · rcases hle.lt_or_eq with hlt | rfl
      · exact h.not_gt ((hlow s hs t ht).2 hlt)
      · exact h.ne (hgβ s hs).symm
    · rcases hle.lt_or_eq with hlt | heq
      · exact h.not_gt ((hlow s hs t ht).1 hlt)
      · exact h.ne (honce s hs (β s) (Ioo_subset_Icc_self (hβ s hs)) t ht (hgβ s hs) heq)
  have hβ₀ : β s₀ = t₀ := honce s₀ hsU _ (Ioo_subset_Icc_self (hβ s₀ hsU)) t₀
    ⟨by linarith, by linarith⟩ (hgβ s₀ hsU) hg₀
  have hβc : ContinuousOn β U := by
    intro s hs
    refine Metric.continuousWithinAt_iff'.2 fun ε hε ↦ ?_
    obtain ⟨hβl, hβr⟩ := hβ s hs
    set a := max (t₀ - δ) (β s - ε / 2)
    set e := min (t₀ + δ) (β s + ε / 2)
    have ha : a < β s := max_lt hβl (by linarith)
    have he : β s < e := lt_min hβr (by linarith)
    have haI : a ∈ Icc (t₀ - δ) (t₀ + δ) := ⟨le_max_left _ _, ha.le.trans hβr.le⟩
    have heI : e ∈ Icc (t₀ - δ) (t₀ + δ) := ⟨hβl.le.trans he.le, min_le_left _ _⟩
    have hga : g (a, s) < y := (hlow s hs a haI).2 ha
    have hge : y < g (e, s) := (hhigh s hs e heI).2 he
    have hat : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ),
        ContinuousWithinAt (fun s' ↦ g (t, s')) U s := fun t ht ↦
      (ContinuousAt.comp (g := g) (hg.continuousAt (hO.mem_nhds (hin _ ht _ (hUsub hs).1).1))
        (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
    filter_upwards [(hat a haI).eventually_lt continuousWithinAt_const hga,
      continuousWithinAt_const.eventually_lt (hat e heI) hge, self_mem_nhdsWithin]
      with s' ha' he' hs'
    have h₁ : a < β s' := (hlow s' hs' a haI).1 ha'
    have h₂ : β s' < e := (hhigh s' hs' e heI).1 he'
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [le_max_right (t₀ - δ) (β s - ε / 2),
      min_le_right (t₀ + δ) (β s + ε / 2)]
  -- the box in the ambient space
  obtain ⟨V₁, hV₁, U₁, hU₁, hVU⟩ := mem_nhds_prod_iff.1 (hW.mem_nhds hpW)
  obtain ⟨V, hVsub, hV, heV⟩ := _root_.mem_nhds_iff.1 (inter_mem hV₁
    ((φ.continuous.comp (toEuclid (2 + 1)).continuous).continuousAt.preimage_mem_nhds
      (Ioo_mem_nhds (show t₀ - δ < t₀ by linarith) (show t₀ < t₀ + δ by linarith))))
  let b : P → Canon.Bordism.Ambient (2 + 1) := fun s ↦ sec (β s, s)
  have hβO : ∀ s ∈ U, (β s, s) ∈ O := fun s hs ↦
    (hin _ (Ioo_subset_Icc_self (hβ s hs)) s (hUsub hs).1).1
  have hbc : ContinuousOn b U := hsec.comp (hβc.prodMk continuousOn_id) hβO
  have hb₀ : b s₀ = e₀ := by simp only [b, hβ₀]; exact hsec₀
  have hbV : ∀ᶠ s in 𝓝 s₀, b s ∈ V :=
    (hbc.continuousAt (hU.mem_nhds hsU)).eventually (hV.mem_nhds (hb₀.symm ▸ heV))
  obtain ⟨U', hU'sub, hU', hsU'⟩ := _root_.mem_nhds_iff.1
    (inter_mem (inter_mem (hU.mem_nhds hsU) hU₁) hbV)
  refine ⟨U', V, b, hU', hsU', hV, heV, hb₀, hbc.mono fun s hs ↦ (hU'sub hs).1.1,
    fun s hs ↦ ⟨(hU'sub hs).2, ?_⟩, fun s hs e he z hz ↦ ?_⟩
  · exact ⟨_, hlab' (β s, s) (hβO s (hU'sub hs).1.1), hgβ s (hU'sub hs).1.1⟩
  · obtain ⟨⟨hsU'', hsU₁⟩, -⟩ := hU'sub hs
    obtain ⟨heV₁, het⟩ := hVsub he
    obtain ⟨hqO, hsece⟩ := huniq (e, s) (hVU (mk_mem_prod heV₁ hsU₁)) (hv.mem_union hz)
    have heI : φ (toEuclid (2 + 1) e) ∈ Icc (t₀ - δ) (t₀ + δ) := Ioo_subset_Icc_self het
    have hge : z.1.1.2 = g (φ (toEuclid (2 + 1) e), s) := by
      have h := hlab' _ hqO
      rw [hsece] at h
      obtain rfl := Option.some_injective _ (hz.symm.trans h)
      rfl
    have htb : φ (toEuclid (2 + 1) (b s)) = β s := (hval _ (hβO s hsU'')).2
    refine ⟨fun hzB ↦ ?_, ?_, ?_⟩
    · have h1 : g (φ (toEuclid (2 + 1) e), s) = y := by
        rw [← hge]
        exact hzB.eq_of_abs_sub_lt hm (hge ▸ (hin _ heI s (hUsub hsU'').1).2.2)
      have h2 := honce s hsU'' _ heI (β s) (Ioo_subset_Icc_self (hβ s hsU'')) h1 (hgβ s hsU'')
      change e = sec (β s, s)
      rw [← h2]
      exact hsece.symm
    · rw [hge, htb]
      exact hlow s hsU'' _ heI
    · rw [hge, htb]
      exact hhigh s hsU'' _ heI

/-- A compact piece of a member carries finitely many beads. -/
theorem finite_beads (hv : IsTangFamily v) (hp : ∀ s, IsPassingUp c (v s)) (s : P)
    {T : Set (Canon.Bordism.Ambient (2 + 1))} (hT : IsCompact T)
    (hTu : T ⊆ (v s).base.union) :
    ({e | e ∈ T ∧ ∃ z, (v s).label e = some z ∧ IsMiddle c z.1.1.2} :
      Set (Canon.Bordism.Ambient (2 + 1))).Finite := by
  obtain ⟨lab, hlabc, hlab⟩ := hv.exists_label
  set B := ({e | e ∈ T ∧ ∃ z, (v s).label e = some z ∧ IsMiddle c z.1.1.2} :
    Set (Canon.Bordism.Ambient (2 + 1)))
  have hm := isClosed_setOf_isMiddle c
  have hB : IsCompact B := by
    have : CompactSpace T := isCompact_iff_compactSpace.1 hT
    have hf : Continuous fun e : T ↦ (lab ⟨(e.1, s), hTu e.2⟩).1.1.2 :=
      (continuous_snd.comp (continuous_fst.comp continuous_subtype_val)).comp
        (hlabc.comp ((continuous_subtype_val.prodMk continuous_const).subtype_mk _))
    convert (hm.preimage hf).isCompact.image continuous_subtype_val using 1
    ext e
    constructor
    · rintro ⟨he, z, hz, hzm⟩
      obtain rfl := Option.some_injective _ (hz.symm.trans (hlab ⟨(e, s), hTu he⟩).1)
      exact ⟨⟨e, he⟩, hzm, rfl⟩
    · rintro ⟨⟨e', he⟩, he', rfl⟩
      exact ⟨he, _, (hlab ⟨(e', s), hTu he⟩).1, he'⟩
  have hsep : ∀ e ∈ B, ∃ W ∈ 𝓝 e, W ∩ B ⊆ {e} := by
    rintro e ⟨-, z, hz, hzm⟩
    obtain ⟨w, hw⟩ := exists_isUpwardVector z
    obtain ⟨U, W, b, -, hsU, hW, heW, -, -, -, huniq⟩ := exists_beadSection hv hp hz hzm hw
      (innerSL ℝ w) (by
        rw [innerSL_apply_apply, real_inner_self_eq_norm_sq]
        exact pow_pos (norm_pos_iff.2 hw.ne_zero.1) 2)
    refine ⟨W, hW.mem_nhds heW, fun e' ⟨he', _, z', hz', hzm'⟩ ↦ ?_⟩
    exact ((huniq s hsU e' he' z' hz').1 hzm').trans ((huniq s hsU e heW z hz).1 hzm).symm
  choose! W hW hWB using hsep
  obtain ⟨F, hFB, hF⟩ := hB.elim_nhds_subcover W hW
  exact F.finite_toSet.subset fun e he ↦ by
    obtain ⟨x, hxF, hex⟩ := mem_iUnion₂.1 (hF he)
    rwa [hWB x (hFB x hxF) ⟨hex, he⟩]

end HigherFusion.Bead

end
