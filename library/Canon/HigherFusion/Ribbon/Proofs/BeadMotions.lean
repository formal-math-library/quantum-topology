import Canon.HigherFusion.Ribbon.Proofs.BeadConditions
import Canon.HigherFusion.Ribbon.Proofs.BeadFamilies
import Canon.TangleGeneral.Labels.Proofs.Thinning
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Families with beads move to thin position

Moves of the times keep the passing upwards, as the upward vectors follow them, and small moves
over a compact part of the boxes keep the beads upright and out of the intervals.  A thin member
stays thin with the circles, as they add finitely many times.  So families of tangles upright at
their beads move to thin position, and those without beads with those upright everywhere include
locally in all of them.

## Main results

* `HigherFusion.Bead.IsPassingUp.moved`: moves keep the passing upwards.
* `HigherFusion.Bead.hasThinningMotions_uprightBeadModel`: the motions.
* `HigherFusion.Bead.isLocal_union_unbeadedSub_uprightSub`: the locality.
-/

open CategoryTheory Simplicial Opposite Set Filter Canon.Bordism HigherBord
open TangleGeneral TangleGeneral.Continuous TangleGeneral.Excision
open TangleGeneral.Excision.CutModel
open TangleGeneral.Labels (PathSpace labelModel)
open TangleGeneral.Local (Sub IsLocal)
open CobordismLow (totalSet)
open CobordismLow.Generic (Move)
open scoped Topology unitInterval RealInnerProductSpace

noncomputable section

namespace HigherFusion.Bead

variable {S : Type} [TopologicalSpace S] {K : Fin (2 + 1) → ℕ} {c : ℕ}
  {Q C : Type} [TopologicalSpace Q] [NormedAddCommGroup C] [NormedSpace ℝ C]
  {v : Q → TangMember (beadPlane S) K}

/-- **Moves keep the passing upwards.** -/
theorem IsPassingUp.moved (hp : ∀ s, IsPassingUp c (v s)) (hv : IsTangFamily v)
    (F : Move (2 + 1) 0 (Q × C)) (hF : ∀ x s, F.change (x, (s, 0)) = 0) (p : Q × C) :
    IsPassingUp c (movedMember F hF p (v p.1)) := by
  intro e z hz hm w' hw'
  set e₀ := unmovedPoint F p e with he₀
  obtain ⟨z₀, hz₀, rfl⟩ := Option.map_eq_some_iff.1 hz
  obtain ⟨w, hw⟩ := exists_isUpwardVector z₀
  let q₀ : ((Fin 0 → ℝ) × (Fin (2 + 1) → ℝ)) × (Q × C) := (projLinear (2 + 1) 0 e₀, p)
  let ec := euclid 0 (2 + 1)
  let L : TimeSpace →L[ℝ] TimeSpace := ec.toContinuousLinearMap.comp
    ((ContinuousLinearMap.id ℝ _ + fibreDeriv F.change q₀).comp ec.symm.toContinuousLinearMap)
  let f : TimeSpace → TimeSpace := fun x ↦ ec (F.chartMap (ec.symm x, p))
  have hf : HasFDerivAt f L (toEuclid (2 + 1) e₀) := by
    have hx : ec.symm (toEuclid (2 + 1) e₀) = projLinear (2 + 1) 0 e₀ :=
      ec.symm_apply_apply _
    refine ec.hasFDerivAt.comp _ (HasFDerivAt.comp _ (g := fun y ↦ F.chartMap (y, p)) ?_
      ec.symm.hasFDerivAt)
    rw [hx]
    exact F.hasFDerivAt_chartMap q₀
  have hfe : ∀ e', f (toEuclid (2 + 1) e') = toEuclid (2 + 1) (movedPoint F p e') := fun e' ↦ by
    change ec (F.chartMap (ec.symm (ec (projLinear (2 + 1) 0 e')), p)) =
      ec (projLinear (2 + 1) 0 (F.apply (e', p)).1)
    rw [ec.symm_apply_apply, F.projLinear_apply]
  have hL : L w = pushMaps F p e₀ 0 w := by
    have hof : projLinear (2 + 1) 0 (ofEuclid (2 + 1) w) = ec.symm w :=
      projLinear_inclLinear _
    change L w = toEuclid (2 + 1) (F.tangentMap (e₀, (p.1, (1 - ((0 : I) : ℝ)) • p.2))
      (ofEuclid (2 + 1) w))
    rw [Icc.coe_zero, sub_zero, one_smul]
    change ec (ec.symm w + fibreDeriv F.change q₀ (ec.symm w)) = ec (projLinear (2 + 1) 0
      (ofEuclid (2 + 1) w + inclLinear (2 + 1) 0 (fibreDeriv F.change q₀
        (projLinear (2 + 1) 0 (ofEuclid (2 + 1) w)))))
    rw [map_add (projLinear (2 + 1) 0), projLinear_inclLinear, hof]
  have hpos : 0 < ((innerSL ℝ w').comp L) w * (innerSL ℝ w) w := by
    refine mul_pos ?_ ?_
    · rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply, hL, real_inner_comm]
      exact (hw.push (pushMaps_one F hF p e₀)).inner_pos hw'
    · rw [innerSL_apply_apply, real_inner_self_eq_norm_sq]
      exact pow_pos (norm_pos_iff.2 hw.ne_zero.1) 2
  have hev := (hp p.1 e₀ z₀ hz₀ hm w hw).and (eventually_mul_pos hv hz₀ hw
    ((innerSL ℝ w').hasFDerivAt.comp _ hf) (innerSL ℝ w).hasFDerivAt hpos)
  have hun : Tendsto (unmovedPoint F p) (𝓝[(movedMember F hF p (v p.1)).base.union] e)
      (𝓝[(v p.1).base.union] e₀) := by
    refine (continuous_fst.comp (F.homeo.symm.continuous.comp
      (continuous_id.prodMk continuous_const))).continuousWithinAt.tendsto_nhdsWithin
        fun e' he' ↦ ?_
    rw [union_movedMember] at he'
    obtain ⟨e₁, he₁, rfl⟩ := he'
    change unmovedPoint F p (movedPoint F p e₁) ∈ _
    rwa [unmovedPoint_movedPoint]
  filter_upwards [hun.eventually hev] with e' ⟨hold, hsign⟩ z' hz'
  obtain ⟨z₁, hz₁, rfl⟩ := Option.map_eq_some_iff.1 hz'
  have hd1 : (innerSL ℝ w') (f (toEuclid (2 + 1) (unmovedPoint F p e'))) -
      (innerSL ℝ w') (f (toEuclid (2 + 1) e₀)) =
        ⟪toEuclid (2 + 1) (e' - e), w'⟫ := by
    rw [hfe, hfe, he₀, movedPoint_unmovedPoint, movedPoint_unmovedPoint, ← map_sub, ← map_sub,
      innerSL_apply_apply, real_inner_comm]
  have hd2 : (innerSL ℝ w) (toEuclid (2 + 1) (unmovedPoint F p e')) -
      (innerSL ℝ w) (toEuclid (2 + 1) e₀) =
        ⟪toEuclid (2 + 1) (unmovedPoint F p e' - e₀), w⟫ := by
    rw [← map_sub, ← map_sub, innerSL_apply_apply, real_inner_comm]
  simp only [Function.comp_apply] at hsign
  rw [hd1, hd2] at hsign
  have hne : ⟪toEuclid (2 + 1) (e' - e), w'⟫ ≠ 0 → unmovedPoint F p e' ≠ e₀ := fun h heq ↦ h (by
    have he : e' = e := by
      rw [← movedPoint_unmovedPoint F p e', heq, he₀, movedPoint_unmovedPoint]
    rw [he, sub_self, map_zero, inner_zero_left])
  exact ⟨fun h ↦ (hold z₁ hz₁).1 (neg_of_mul_pos_right (hsign (hne h.ne)) h.le),
    fun h ↦ (hold z₁ hz₁).2 (pos_of_mul_pos_right (hsign (hne h.ne')) h.le)⟩

/-- The parameters of points of a family with upright labels form an open set. -/
theorem isOpen_setOf_isUpright_label {P B : Type} [TopologicalSpace P] [TopologicalSpace B]
    {w : P → TangMember (beadPlane S) K} (hw : IsTangFamily w)
    {e : B → Canon.Bordism.Ambient (2 + 1)} {q : B → P} (he : Continuous e) (hq : Continuous q)
    (hmem : ∀ b, e b ∈ (w (q b)).base.union) :
    IsOpen ({b | ∀ z, (w (q b)).label (e b) = some z → IsUpright z} : Set B) := by
  obtain ⟨lab, hlabc, hlab⟩ := hw.exists_label
  let g : B → PathSpace (beadPlane S) := fun b ↦ lab ⟨(e b, q b), hmem b⟩
  have hg : Continuous g := hlabc.comp ((he.prodMk hq).subtype_mk _)
  convert isOpen_setOf_isUpright.preimage hg using 1
  ext b
  refine ⟨fun h ↦ h _ (hlab ⟨(e b, q b), hmem b⟩).1, fun h z hz ↦ ?_⟩
  obtain rfl := Option.some_injective _ ((hlab ⟨(e b, q b), hmem b⟩).1.symm.trans hz)
  exact h

variable {T : Set ((Fin (2 + 1) → ℝ) × Q)}

/-- Off the support of a move nothing moves. -/
theorem label_movedMember_of_notMem (F : Move (2 + 1) 0 (Q × C))
    (hF : ∀ x s, F.change (x, (s, 0)) = 0) (hT : IsClosed T)
    (hsupp : ∀ x s a, (x.2, s) ∉ T → F.change (x, (s, a)) = 0) {p : Q × C}
    {e : Canon.Bordism.Ambient (2 + 1)} (he : ((unmovedPoint F p e).2, p.1) ∉ T)
    (μ : TangMember (beadPlane S) K) :
    unmovedPoint F p e = e ∧ (movedMember F hF p μ).label e = μ.label e := by
  set e₀ := unmovedPoint F p e with he₀
  have hz : ∀ a, ∀ᶠ y in 𝓝 (projLinear (2 + 1) 0 e₀), F.change (y, (p.1, a)) = 0 := fun a ↦
    ((hT.isOpen_compl.preimage (continuous_snd.prodMk continuous_const)).eventually_mem
      (x := projLinear (2 + 1) 0 e₀) he).mono fun y hy ↦ hsupp y p.1 a hy
  have he' : movedPoint F p e₀ = e₀ := by
    have h0 : F.change (projLinear (2 + 1) 0 e₀, p) = 0 := (hz p.2).self_of_nhds
    simp [movedPoint, Move.apply, h0]
  have heq : e₀ = e := by rw [← he', he₀, movedPoint_unmovedPoint]
  refine ⟨heq, ?_⟩
  change (μ.label e₀).map _ = μ.label e
  conv_rhs => rw [← heq]
  cases μ.label e₀ with
  | none => rfl
  | some z =>
    refine congrArg some (pushLabel_of_fixed (fun τ ↦ ContinuousLinearMap.ext fun u ↦ ?_) z)
    change toEuclid (2 + 1) (F.tangentMap (e₀, (p.1, (1 - (τ : ℝ)) • p.2)) (ofEuclid (2 + 1) u))
      = u
    have hd : fibreDeriv F.change
        (projLinear (2 + 1) 0 e₀, (p.1, (1 - (τ : ℝ)) • p.2)) = 0 := by
      change fderiv ℝ (fun y ↦ F.change (y, (p.1, (1 - (τ : ℝ)) • p.2))) _ = 0
      rw [Filter.EventuallyEq.fderiv_eq (hz _)]
      exact fderiv_const_apply 0
    simp [Move.tangentMap, hd, toEuclid_ofEuclid]

variable [T2Space Q]

/-- **Small moves keep the beads upright and out of the intervals.** -/
theorem exists_keep_beads (hb : IsBeadFamily c v) (hu : ∀ s, IsUprightAtBeads c (v s))
    (F : Move (2 + 1) 0 (Q × C)) (hF : ∀ x s, F.change (x, (s, 0)) = 0)
    (G : ParamFamily 1 (2 + 1) 1 K Q) (hG : G.member = fun s ↦ (v s).base)
    (hfam : IsParamFamilyIn 1 0 (G.grid.pull ContinuousMap.fst)
      (F.apply '' (Prod.map id Prod.fst ⁻¹' G.part 0)))
    (hT : IsCompact T) (hTbox : T ⊆ G.grid.box)
    (hsupp : ∀ x s a, (x.2, s) ∉ T → F.change (x, (s, a)) = 0) :
    ∃ ε > 0, ∀ (s : Q) (a : C), ‖a‖ < ε →
      IsUprightAtBeads c (movedMember F hF (s, a) (v s)) ∧
        AvoidsIntervals c (movedMember F hF (s, a) (v s)) := by
  have hv := hb.isTangFamily
  have hM := isParamFamilyIn_part G hG hv
  obtain ⟨lab, hlabc, hlab⟩ := hv.exists_label
  obtain ⟨lab', hlabc', hlab'⟩ :=
    (isTangFamily_movedMember F hF G hG hv hfam).exists_label
  have hpart : ∀ (e : Canon.Bordism.Ambient (2 + 1)) (s : Q),
      (e, s) ∈ G.part 0 ↔ e ∈ (v s).base.union := fun e s ↦
    Set.ext_iff.1 (fibre_part_eq_union G hG s) e
  let M := G.part 0 ∩ paramTime ⁻¹' T
  have : CompactSpace M := isCompact_iff_compactSpace.1 (hM.proper hT hTbox)
  let lM : M → PathSpace (beadPlane S) := fun q ↦ lab ⟨q.1, (hpart _ _).1 q.2.1⟩
  have hlM : Continuous lM := hlabc.comp (continuous_subtype_val.subtype_mk _)
  let B : Set M := (fun q ↦ (lM q).1.1.2) ⁻¹' {x | IsMiddle c x}
  have : CompactSpace B := isCompact_iff_compactSpace.1 <| IsClosed.isCompact <|
    (isClosed_setOf_isMiddle c).preimage
      ((continuous_snd.comp (continuous_fst.comp continuous_subtype_val)).comp hlM)
  -- the moved beads
  let mq : C × B → Q × C := fun x ↦ (x.2.1.1.2, x.1)
  let me : C × B → Canon.Bordism.Ambient (2 + 1) := fun x ↦ movedPoint F (mq x) x.2.1.1.1
  have hmq : Continuous mq := by fun_prop
  have hme : Continuous me := by
    refine continuous_fst.comp (F.homeo.continuous.comp ?_)
    fun_prop
  have hmem : ∀ x : C × B, me x ∈ (movedMember F hF (mq x) (v (mq x).1)).base.union := fun x ↦ by
    rw [union_movedMember]
    exact mem_image_of_mem _ ((hpart _ _).1 x.2.1.2.1)
  let O : Set (C × B) :=
    {x | ∀ z, (movedMember F hF (mq x) (v (mq x).1)).label (me x) = some z → IsUpright z} ∩
      ⋂ i, ⋂ j, {x | (me x).2 i ∈ Icc (G.grid.lo i j (mq x).1) (G.grid.hi i j (mq x).1)}ᶜ
  have hO : IsOpen O := by
    refine (isOpen_setOf_isUpright_label (isTangFamily_movedMember F hF G hG hv hfam)
      hme hmq hmem).inter
        (isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦ ?_)
    have hs : Continuous fun x : C × B ↦ (mq x).1 := continuous_fst.comp hmq
    have ht : Continuous fun x : C × B ↦ (me x).2 i :=
      (continuous_apply i).comp (continuous_snd.comp hme)
    exact ((isClosed_le ((G.grid.lo i j).continuous.comp hs) ht).inter
      (isClosed_le ht ((G.grid.hi i j).continuous.comp hs))).isOpen_compl
  have h0 : ∀ b : B, ((0 : C), b) ∈ O := fun b ↦ by
    obtain ⟨⟨⟨e, s⟩, hes, hesT⟩, hbm⟩ := b
    have hz : (v s).label e = some (lM ⟨(e, s), hes, hesT⟩) :=
      (hlab ⟨(e, s), (hpart _ _).1 hes⟩).1
    have he : movedPoint F (s, 0) e = e := by simp [movedPoint, Move.apply, hF]
    refine ⟨fun z h ↦ ?_, mem_iInter.2 fun i ↦ mem_iInter.2 fun j ↦ ?_⟩
    · change (movedMember F hF (s, 0) (v s)).label (movedPoint F (s, 0) e) = some z at h
      rw [movedMember_zero, he] at h
      rw [← Option.some_injective _ (hz.symm.trans h)]
      exact hu s e _ hz hbm
    · change (movedPoint F (s, 0) e).2 i ∉ Icc (G.grid.lo i j s) (G.grid.hi i j s)
      have hlohi : G.member s = (v s).base := congrFun hG s
      rw [he]
      have hav := hb.avoidsIntervals s e _ hz hbm i j
      rw [← hlohi] at hav
      exact hav
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
    (isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (0 : C))
      (P := fun a (b : B) ↦ (a, b) ∈ O) fun b _ ↦ hO.mem_nhds (h0 b))
  refine ⟨ε, hε, fun s a ha ↦ ?_⟩
  have key : ∀ e z, (movedMember F hF (s, a) (v s)).label e = some z → IsMiddle c z.1.1.2 →
      IsUpright z ∧ ∀ i j, e.2 i ∉ Icc ((v s).base.lo i j) ((v s).base.hi i j) := by
    intro e z hz hm
    by_cases hin : ((unmovedPoint F (s, a) e).2, s) ∈ T
    · obtain ⟨z₀, hz₀, rfl⟩ := Option.map_eq_some_iff.1 hz
      have hq : (unmovedPoint F (s, a) e, s) ∈ M := ⟨(hpart _ _).2 (hv.mem_union hz₀), hin⟩
      have hlq : lM ⟨_, hq⟩ = z₀ := Option.some_injective _
        ((hlab ⟨(unmovedPoint F (s, a) e, s), hv.mem_union hz₀⟩).1.symm.trans hz₀)
      let b : B := ⟨⟨_, hq⟩, by change IsMiddle c (lM _).1.1.2; rw [hlq]; exact hm⟩
      obtain ⟨hup, hav⟩ : (a, b) ∈ O := hball (by simpa [dist_eq_norm] using ha) b (mem_univ _)
      refine ⟨hup _ ?_, fun i j ↦ ?_⟩
      · change (movedMember F hF (s, a) (v s)).label
          (movedPoint F (s, a) (unmovedPoint F (s, a) e)) = some _
        rw [movedPoint_unmovedPoint]
        exact hz
      have hav' : (movedPoint F (s, a) (unmovedPoint F (s, a) e)).2 i ∉
          Icc (G.grid.lo i j s) (G.grid.hi i j s) := mem_iInter.1 (mem_iInter.1 hav i) j
      rw [movedPoint_unmovedPoint] at hav'
      have hlohi : G.member s = (v s).base := congrFun hG s
      rw [← hlohi]
      exact hav'
    · obtain ⟨-, hlab₀⟩ :=
        label_movedMember_of_notMem F hF hT.isClosed hsupp (p := (s, a)) hin (v s)
      rw [hlab₀] at hz
      exact ⟨hu s e z hz hm, hb.avoidsIntervals s e z hz hm⟩
  exact ⟨fun e z hz hm ↦ (key e z hz hm).1, fun e z hz hm ↦ (key e z hz hm).2⟩

/-- A member which is thin as a tangle is thin with its circles. -/
theorem isThinWindow_of_label {d : (Fin (2 + 1) → SimplexCategory)ᵒᵖ}
    (v : ((uprightBeadModel S c).diagram.obj d) _⦋0⦌)
    (h : IsThinWindow (M := labelModel (beadPlane S)) (L := op ⦋0⦌) ⟨v.1, v.2.1.isTangFamily⟩
      (stdSimplex.vertex 0) (halfLo v) (halfHi v)) :
    IsThinWindow (L := op ⦋0⦌) v (stdSimplex.vertex 0) (halfLo v) (halfHi v) := by
  intro i y
  let v' : ((labelModel (beadPlane S)).diagram.obj d) _⦋0⦌ := ⟨v.1, v.2.1.isTangFamily⟩
  set s₀ : Canon.TopologicalSimplex (⦋0⦌ : SimplexCategory).len := stdSimplex.vertex 0
  set W := pointsOver (L := op ⦋0⦌) v' s₀ (halfLo v) (halfHi v)
  have hW : IsCompact W := isCompact_pointsOver_half v'
  have hsub : W ⊆ (v.1 s₀).base.union := fun e he ↦ mem_iUnion.2 ⟨0, he.1⟩
  have hfin : ((fun e : Canon.Bordism.Ambient (2 + 1) ↦ e.2 i) ''
      ({e | e ∈ W ∧ ∃ z, (v.1 s₀).label e = some z ∧ IsMiddle c z.1.1.2} :
        Set (Canon.Bordism.Ambient (2 + 1)))).Finite :=
    (finite_beads v.2.1.isTangFamily v.2.1.passingUp s₀ hW hsub).image _
  refine subset_empty_iff.1 ((interior_mono (t := (fun e : Canon.Bordism.Ambient (2 + 1) ↦ e.2 i) ''
    ({e | e ∈ W ∧ ∃ z, (v.1 s₀).label e = some z ∧ IsMiddle c z.1.1.2} :
      Set (Canon.Bordism.Ambient (2 + 1))) ∪ (fun e : Canon.Bordism.Ambient (2 + 1) ↦ e.2 i) ''
    ({e | e ∈ W ∧ (∀ j, i < j → e.2 j = y j) ∧ ¬SurjectsOntoTimesFrom (Submodule.span ℝ
      (tangentConeAt ℝ ((v.1 s₀).base.part 0) e)) i} :
      Set (Canon.Bordism.Ambient (2 + 1)))) ?_).trans ?_)
  · rintro _ ⟨e, ⟨⟨he | ⟨hc, z, hz, hm⟩, hwin⟩, hline, hcrit⟩, rfl⟩
    · refine Or.inr ⟨e, ⟨⟨he, hwin⟩, hline, fun hs ↦ hcrit fun w ↦ ?_⟩, rfl⟩
      obtain ⟨u, hu, huw⟩ := hs w
      exact ⟨u, Submodule.span_mono (tangentConeAt_mono fun x hx ↦ Or.inl hx) hu, huw⟩
    · refine Or.inl ⟨((0 : ℕ → ℝ), e.2), ⟨⟨?_, hwin⟩, z, hz, hm⟩, rfl⟩
      have := v.2.1.isTangFamily.mem_union hz
      rwa [Labels.union_eq_part] at this
  · exact (interior_union_isClosed_of_interior_empty hfin.isClosed (h i y)).trans_le
      (interior_eq_empty_iff_dense_compl.2 (hfin.countable.dense_compl ℝ)).le

/-- **Families upright at their beads move to thin position.** -/
theorem hasThinningMotions_uprightBeadModel (S : Type) [TopologicalSpace S] (c : ℕ) :
    HasThinningMotions (uprightBeadModel S c) := by
  intro d l x R hopen hthin hbd
  let x' : ((labelModel (beadPlane S)).diagram.obj d) _⦋l⦌ := ⟨x.1, x.2.1.isTangFamily⟩
  let P : TangMember (beadPlane S) (fun i ↦ (d.unop i).len) → Prop := fun μ ↦
    IsPassingUp c μ ∧ IsUprightAtBeads c μ ∧ AvoidsIntervals c μ
  have hfam : ∀ {a : ℕ} (y : ((labelModel (beadPlane S)).diagram.obj d) _⦋a⦌),
      (∀ t, P (y.1 t)) → (uprightBeadModel S c).IsFamily y.1 := fun y hy ↦
    ⟨isBeadFamily_of_avoidsIntervals y.2 (fun t ↦ (hy t).1) fun t ↦ (hy t).2.2,
      fun t ↦ (hy t).2.1⟩
  let R' : ((labelModel (beadPlane S)).diagram.obj d) _⦋0⦌ → Prop := fun w ↦
    ∃ h : (uprightBeadModel S c).IsFamily w.1, R ⟨w.1, h⟩
  obtain ⟨Φ, hnat, hzero, hP, hone, hbdy⟩ := Labels.exists_thinning_motion x' P
    (fun {L} F hF G hG hfam' T hT hTbox hsupp ↦ by
      obtain ⟨ε, hε, hkeep⟩ := exists_keep_beads x.2.1 x.2.2 F hF G hG hfam' hT hTbox hsupp
      exact ⟨ε, hε, fun s a ha ↦ ⟨IsPassingUp.moved x.2.1.passingUp x.2.1.isTangFamily F hF (s, a),
        hkeep s a ha⟩⟩)
    R'
    (fun y hy ↦ by
      have h := hopen (⟨y.1, hfam y hy⟩ : ((uprightBeadModel S c).diagram.obj d) _⦋_⦌)
      convert h using 1
      exact Set.ext fun s ↦ ⟨fun ⟨_, hR⟩ ↦ hR, fun hR ↦ ⟨_, hR⟩⟩)
    (fun w hw hwthin ↦ ⟨hfam w hw, hthin _ (isThinWindow_of_label _ hwthin)⟩)
    (fun s hs ↦ ⟨_, hbd s hs⟩)
  refine ⟨fun w ↦ ⟨(Φ w).1, hfam _ (hP w)⟩, fun u w ↦ Subtype.ext ?_, fun u ↦ Subtype.ext ?_,
    fun s ↦ ?_, fun t s hs ↦ Subtype.ext ?_⟩
  · exact (congrArg Subtype.val (hnat u w) :)
  · exact (congrArg Subtype.val (hzero u) :)
  · obtain ⟨_, hR⟩ := hone s
    exact hR
  · exact (congrArg Subtype.val (hbdy t s hs) :)

/-- **No beads or upright, locally**: the families without beads and those with upright labels
together include locally in all families upright at their beads. -/
theorem isLocal_union_unbeadedSub_uprightSub (S : Type) [TopologicalSpace S] (c : ℕ) :
    IsLocal (Sub.union (unbeadedSub S c) (uprightSub S c)).ι :=
  isLocal_union_unbeadedSub_uprightSub_of_motions (hasThinningMotions_uprightBeadModel S c)

end HigherFusion.Bead

end
