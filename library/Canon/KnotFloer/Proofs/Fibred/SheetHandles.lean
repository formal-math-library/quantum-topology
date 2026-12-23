/-
The strips about the arcs out of the saddles of a sheet flow as handles of the open sheet.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.SaddlePattern.Reverse
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.SaddlePattern.StripFamily
import Canon.KnotFloer.Proofs.Fibred.SheetEntryGerm
import Canon.Lemmas.FloerApplications.FibredDetection.CocycleBasis

/-!
# The handles of an open sheet

The arcs out of the saddles of a sheet flow end on the rim where `0 < s`.  Strips about them are
disjoint open simply connected handles of the open sheet; each meets the basin of the entry in
its two halves.

## Main results

* `FarFloer.FibredDetection.flow_axis`
* `FarFloer.FibredDetection.exists_eq_axis_of_mem_stableIn`
* `FarFloer.FibredDetection.exists_isHandleCover_entryBasin`
-/

noncomputable section

open Set Filter Topology Canon Canon.Sutured Canon.Sutured.SheetFlow
open scoped Manifold ContDiff

namespace FarFloer.FibredDetection

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N} {P : Piece N} {s : N → ℝ}
  {φ : N → ℂ} {θ : ℝ → N → N} {G : SheetFlow o P.height s φ} {z : Fin G.size} {a b : ℝ}
  {Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) N}

/-- The flow on the arcs into a saddle, read in a chart along them. -/
theorem flow_axis [T2Space N] (hΦ : G.IsBranchChart z a b Φ) (hθ : IsFlowOf θ G.field) {v : ℝ}
    (hv : v ∈ Icc b a) {t : ℝ} (ht : 0 ≤ t) :
    θ t (Φ (point 0 v 0)) = Φ (point 0 (v * Real.exp (-t)) 0) := by
  have hmem : ∀ t ≥ (0 : ℝ), point 0 (v * Real.exp (-t)) 0 ∈ Φ.source := fun t ht => by
    refine hΦ.segment_subset _ ?_
    have h1 := Real.exp_pos (-t)
    have h2 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    constructor <;> rcases le_total 0 v with h | h <;> nlinarith [hv.1, hv.2, hΦ.pos, hΦ.neg]
  have hγ : IsMIntegralCurveOn (I := 𝓡 3) (fun r => Φ (point 0 (v * Real.exp (-r)) 0))
      (fun y => G.field y) (Ici 0) := fun r hr => by
    have hd : HasDerivAt (fun r => point 0 (v * Real.exp (-r)) 0)
        (point 0 (-(v * Real.exp (-r))) 0) r := by
      have hpi : HasDerivAt (fun r => ![(0 : ℝ), v * Real.exp (-r), 0])
          ![0, -(v * Real.exp (-r)), 0] r := hasDerivAt_pi.2 fun i => by
        fin_cases i
        · exact hasDerivAt_const r (0 : ℝ)
        · exact ((hasDerivAt_neg r).exp.const_mul v).congr_deriv (by simp)
        · exact hasDerivAt_const r (0 : ℝ)
      exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.hasFDerivAt.comp_hasDerivAt r hpi
    refine HasMFDerivAt.hasMFDerivWithinAt ((((hΦ.contMDiffOn.contMDiffAt
      (Φ.open_source.mem_nhds (hmem r hr))).mdifferentiableAt (by simp)).hasMFDerivAt.comp r
        hd.hasFDerivAt.hasMFDerivAt).congr_mfderiv (ContinuousLinearMap.ext fun c : ℝ => ?_))
    show mfderiv (𝓡 3) (𝓡 3) Φ (point 0 (v * Real.exp (-r)) 0)
      (c • point 0 (-(v * Real.exp (-r))) 0) = c • G.field _
    rw [← hΦ.field_eq _ (hmem r hr) rfl]
    exact map_smul _ c _
  have h := eq_flow_Ici G.contMDiff_field hθ hγ ht
  simpa using h.symm

/-- An end of the arcs is a foot. -/
theorem isFoot_end [T2Space N] (hΦ : G.IsBranchChart z a b Φ) (hθ : IsFlowOf θ G.field) {v : ℝ}
    (hv : v = a ∨ v = b) : G.IsFoot θ z (Φ (point 0 v 0)) := by
  obtain ⟨h0, h1, hsv⟩ := hΦ.ends v hv
  have hab := hΦ.neg.trans hΦ.pos
  have hvab : v ∈ Icc b a := by
    rcases hv with rfl | rfl
    exacts [⟨hab.le, le_rfl⟩, ⟨le_rfl, hab.le⟩]
  refine ⟨⟨h0, h1⟩, hsv, fun t ht => ?_, hΦ.tendsto_flow hθ hvab⟩
  rw [flow_axis hΦ hθ hvab ht.le]
  refine hΦ.height_pos _ ?_
  have h2 := Real.exp_pos (-t)
  have h3 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 ht)
  rcases hv with rfl | rfl <;> constructor <;> nlinarith [hΦ.pos, hΦ.neg]

variable [T2Space N] [CompactSpace N]

/-- **The set into a saddle is the two arcs of its chart.** -/
theorem exists_eq_axis_of_mem_stableIn (hΦ : G.IsBranchChart z a b Φ) (hφ : P.IsSheet φ)
    (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s) (hθ : IsFlowOf θ G.field) {x : N}
    (hx : x ∈ openSheet P φ) (hxz : x ∈ stableIn P.height G.field (G.saddle z)) :
    ∃ v ∈ Ioo b a, x = Φ (point 0 v 0) := by
  by_cases hxs : x = G.saddle z
  · exact ⟨0, ⟨hΦ.neg, hΦ.pos⟩, hxs.trans hΦ.map_zero.symm⟩
  have hno : ∀ z', x ∉ unstableIn P.height G.field (G.saddle z') := fun z' hu => by
    have hq := G.no_connection z' z x ⟨hu, hxz⟩ hx.2
    have hlim := ((mem_stableIn_iff G.contMDiff_field hθ).1 hxz).2
    have hfix := fun t =>
      hθ.eq_self_of_field_eq_zero G.contMDiff_field (G.saddle_mem z').2.2 t
    rw [← hq] at hfix
    simp only [hfix] at hlim
    exact hxs (tendsto_nhds_unique tendsto_const_nhds hlim)
  obtain ⟨T, hT, h0, h1, hsT, hafter⟩ := G.exists_rim_backward hφ hs hθ hx.1 hx.2 hno
  have hin : ∀ u ∈ Ioc 0 (-T), 0 < P.height (θ u (θ T x)) := fun u hu => by
    rw [← hθ.map_add]
    exact hafter _ ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hback : θ (-T) (θ T x) = x := by rw [← hθ.map_add, neg_add_cancel, hθ.map_zero]
  have hfoot : G.IsFoot θ z (θ T x) :=
    (G.flow_mem_stableIn_iff hθ ⟨h0, h1⟩ hsT (neg_pos.2 hT) hin z).1 (by rwa [hback])
  have hab := hΦ.neg.trans hΦ.pos
  have hne : Φ (point 0 a 0) ≠ Φ (point 0 b 0) := fun h => hab.ne'
    (congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1)
      (Φ.injOn (hΦ.segment_subset a ⟨hab.le, le_rfl⟩) (hΦ.segment_subset b ⟨le_rfl, hab.le⟩) h))
  obtain ⟨ka, hka⟩ := (isFoot_end hΦ hθ (Or.inl rfl)).exists_side G hφ hθ
  obtain ⟨kb, hkb⟩ := (isFoot_end hΦ hθ (Or.inr rfl)).exists_side G hφ hθ
  obtain ⟨k, hk⟩ := hfoot.exists_side G hφ hθ
  have hkne : ka ≠ kb := fun h => hne (IsFootAt.eq G hφ hθ hka (h ▸ hkb))
  obtain ⟨v, hv, hvq⟩ : ∃ v, (v = a ∨ v = b) ∧ θ T x = Φ (point 0 v 0) := by
    by_cases h : k = ka
    · exact ⟨a, Or.inl rfl, IsFootAt.eq G hφ hθ hk (h ▸ hka)⟩
    · have : k = kb := by revert h hkne; cases k <;> cases ka <;> cases kb <;> simp
      exact ⟨b, Or.inr rfl, IsFootAt.eq G hφ hθ hk (this ▸ hkb)⟩
  have hvab : v ∈ Icc b a := by
    rcases hv with rfl | rfl
    exacts [⟨hab.le, le_rfl⟩, ⟨le_rfl, hab.le⟩]
  refine ⟨v * Real.exp T, ?_, ?_⟩
  · have h2 := Real.exp_pos T
    have h3 : Real.exp T < 1 := Real.exp_lt_one_iff.2 hT
    rcases hv with rfl | rfl <;> constructor <;> nlinarith [hΦ.pos, hΦ.neg]
  · conv_lhs => rw [← hback, hvq, flow_axis hΦ hθ hvab (neg_nonneg.2 hT.le), neg_neg]

section Strip

variable {σ δ : ℝ} {top bot : ℝ → ℝ}

/-- A box in the coordinates of a strip over an interval of the first one. -/
def handleBox (a b σ δ l r : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 0 ∈ Ioo l r ∧ p 1 ∈ Ioo (b - 2 * δ) (a + 2 * δ) ∧ p 2 ∈ Ioo (-σ) σ}

/-- A box is open. -/
theorem isOpen_handleBox (a b σ δ l r : ℝ) : IsOpen (handleBox a b σ δ l r) :=
  (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 0)).inter
    ((isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 1)).inter
      (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 2)))

variable (S : G.IsStrip z a b Φ σ δ top bot) {l r : ℝ}
include S

omit [T2Space N] [CompactSpace N] in
/-- The boxes are covered by the coordinates. -/
theorem handleBox_subset (hl : -σ ≤ l) (hr : r ≤ σ) : handleBox a b σ δ l r ⊆ Φ.source := by
  intro p hp
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩⟩ := hp
  have hσ := S.width_pos
  exact S.box_subset ⟨abs_le.2 ⟨by linarith, by linarith⟩, h3.le, h4.le,
    abs_le.2 ⟨by linarith, by linarith⟩⟩

omit [T2Space N] [CompactSpace N] in
/-- The open sheet in a box is the plane between the graphs. -/
theorem mem_openSheet_handleBox (hl : -σ ≤ l) (hr : r ≤ σ) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ handleBox a b σ δ l r) :
    Φ p ∈ openSheet P φ ↔ p 2 = 0 ∧ p 1 ∈ Ioo (bot (p 0)) (top (p 0)) := by
  have hu : |p 0| ≤ σ := abs_le.2 ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
  have hpsrc := handleBox_subset S hl hr hp
  have hh := (S.height_iff (p 0) (p 1) hu hp.2.1.1.le hp.2.1.2.le).1
  constructor
  · rintro ⟨hpos, hone⟩
    have hz := (S.sheet_iff p hpsrc hpos.le).1 hone
    rw [← point_eta p, hz] at hpos
    exact ⟨hz, hh.1 hpos⟩
  · rintro ⟨hz, hv⟩
    have hpos : 0 < P.height (Φ p) := by
      rw [← point_eta p, hz]
      exact hh.2 hv
    exact ⟨hpos, (S.sheet_iff p hpsrc hpos.le).2 hz⟩

omit [T2Space N] [CompactSpace N] in
/-- **A box meets the open sheet in a simply connected set.** -/
theorem simplyConnected_handleBox (hl : -σ ≤ l) (hlr : l < r) (hr : r ≤ σ) :
    SimplyConnectedSpace ↥(Subtype.val ⁻¹' (Φ '' handleBox a b σ δ l r) :
      Set (openSheet P φ)) := by
  set T : Set (openSheet P φ) := Subtype.val ⁻¹' (Φ '' handleBox a b σ δ l r)
  set C : Set (ℝ × ℝ) := Ioo l r ×ˢ Ioo (0 : ℝ) 1
  have habs : ∀ u ∈ Ioo l r, |u| ≤ σ := fun u hu =>
    abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hgraph : ∀ u ∈ Ioo l r, b - δ < bot u ∧ bot u < top u ∧ top u < a + δ := fun u hu => by
    obtain ⟨-, -, hta, hbb⟩ := S.graph u (habs u hu)
    obtain ⟨hm0, hm1, hm2⟩ := S.margin
    refine ⟨by linarith [(abs_lt.1 hbb).1], ?_, by linarith [(abs_lt.1 hta).2]⟩
    linarith [(abs_lt.1 hta).1, (abs_lt.1 hbb).2, S.pos, S.neg]
  have hcont : ∀ {g : ℝ → ℝ}, g = top ∨ g = bot → ContinuousOn g (Ioo l r) := by
    intro g hg u hu
    obtain ⟨ht, hb, -⟩ := S.graph u (habs u hu)
    rcases hg with rfl | rfl
    exacts [ht.continuousAt.continuousWithinAt, hb.continuousAt.continuousWithinAt]
  let lift : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun c =>
    point c.1 (bot c.1 + c.2 * (top c.1 - bot c.1)) 0
  have hlift : ∀ c ∈ C, lift c ∈ handleBox a b σ δ l r ∧
      lift c 1 ∈ Ioo (bot c.1) (top c.1) := fun c hc => by
    obtain ⟨h1, h2, h3⟩ := hgraph c.1 hc.1
    have hm := S.margin.1
    have hv : bot c.1 + c.2 * (top c.1 - bot c.1) ∈ Ioo (bot c.1) (top c.1) :=
      ⟨by nlinarith [hc.2.1], by nlinarith [hc.2.2]⟩
    simp only [lift]
    refine ⟨⟨by simpa using hc.1, ⟨?_, ?_⟩, by simpa using S.width_pos⟩, by simpa using hv⟩ <;>
      simp only [point_one] <;> linarith [hv.1, hv.2]
  have hliftS : ∀ c ∈ C, Φ (lift c) ∈ openSheet P φ := fun c hc =>
    (mem_openSheet_handleBox S hl hr (hlift c hc).1).2
      ⟨by simp [lift], by simpa [lift] using (hlift c hc).2⟩
  let f : C → T := fun c => ⟨⟨Φ (lift c), hliftS c c.2⟩, lift c, (hlift c c.2).1, rfl⟩
  have hf : Continuous f := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    refine (Φ.continuousOn.mono (handleBox_subset S hl hr)).comp_continuous ?_
      fun c => (hlift c c.2).1
    have hb : Continuous fun c : C => bot c.1.1 :=
      (hcont (Or.inr rfl)).comp_continuous (by fun_prop) fun c => c.2.1
    have ht : Continuous fun c : C => top c.1.1 :=
      (hcont (Or.inl rfl)).comp_continuous (by fun_prop) fun c => c.2.1
    exact (contDiff_point (n := ∞) contDiff_fst (contDiff_fst.comp contDiff_snd)
      (contDiff_snd.comp contDiff_snd)).continuous.comp
        ((by fun_prop : Continuous fun c : C => c.1.1).prodMk
          ((hb.add ((by fun_prop : Continuous fun c : C => c.1.2).mul (ht.sub hb))).prodMk
            (continuous_const (y := (0 : ℝ)))))
  have hcoord : ∀ x : T, Φ.symm (x : N) ∈ handleBox a b σ δ l r ∧
      Φ.symm (x : N) 2 = 0 ∧ Φ.symm (x : N) 1 ∈
        Ioo (bot (Φ.symm (x : N) 0)) (top (Φ.symm (x : N) 0)) := by
    intro x
    obtain ⟨p, hp, hpx⟩ := x.2
    rw [← hpx, Φ.left_inv (handleBox_subset S hl hr hp)]
    exact ⟨hp, (mem_openSheet_handleBox S hl hr hp).1 (hpx ▸ x.1.2)⟩
  let g : T → C := fun x => ⟨(Φ.symm (x : N) 0, (Φ.symm (x : N) 1 - bot (Φ.symm (x : N) 0)) /
      (top (Φ.symm (x : N) 0) - bot (Φ.symm (x : N) 0))), (hcoord x).1.1, by
    obtain ⟨hb, -, h1, h2⟩ := hcoord x
    have hd := sub_pos.2 (hgraph _ hb.1).2.1
    exact ⟨div_pos (sub_pos.2 h1) hd, (div_lt_one hd).2 (by linarith)⟩⟩
  have hgc : Continuous g := by
    have he : Continuous fun x : T => Φ.symm (x : N) :=
      Φ.symm.continuousOn.comp_continuous
        (continuous_subtype_val.comp continuous_subtype_val) fun x => by
          obtain ⟨p, hp, hpx⟩ := x.2
          exact hpx ▸ Φ.map_source (handleBox_subset S hl hr hp)
    have h0 : Continuous fun x : T => Φ.symm (x : N) 0 := (PiLp.continuous_apply 2 _ 0).comp he
    have h1 : Continuous fun x : T => Φ.symm (x : N) 1 := (PiLp.continuous_apply 2 _ 1).comp he
    have hb : Continuous fun x : T => bot (Φ.symm (x : N) 0) :=
      (hcont (Or.inr rfl)).comp_continuous h0 fun x => (hcoord x).1.1
    have ht : Continuous fun x : T => top (Φ.symm (x : N) 0) :=
      (hcont (Or.inl rfl)).comp_continuous h0 fun x => (hcoord x).1.1
    exact (h0.prodMk ((h1.sub hb).div (ht.sub hb)
      fun x => (sub_pos.2 (hgraph _ (hcoord x).1.1).2.1).ne')).subtype_mk _
  let e : C ≃ₜ T :=
    { toFun := f
      invFun := g
      left_inv := fun c => by
        have hd := (sub_pos.2 (hgraph _ c.2.1).2.1).ne'
        refine Subtype.ext ?_
        show (Φ.symm (Φ (lift c)) 0, _) = (c : ℝ × ℝ)
        simp only [f, Φ.left_inv (handleBox_subset S hl hr (hlift c c.2).1)]
        simp [lift, hd]
      right_inv := fun x => by
        obtain ⟨hb, hz, -⟩ := hcoord x
        have hd := (sub_pos.2 (hgraph _ hb.1).2.1).ne'
        refine Subtype.ext (Subtype.ext ?_)
        show Φ (lift (g x)) = (x : N)
        have hp : lift (g x) = Φ.symm (x : N) := by
          simp only [lift, g]
          rw [div_mul_cancel₀ _ hd, add_sub_cancel, ← hz, point_eta]
        obtain ⟨p, hp', hpx⟩ := x.2
        rw [hp, Φ.right_inv (hpx ▸ Φ.map_source (handleBox_subset S hl hr hp'))]
      continuous_toFun := hf
      continuous_invFun := hgc }
  have : ContractibleSpace C := ((convex_Ioo l r).prod (convex_Ioo 0 1)).contractibleSpace
    ⟨((l + r) / 2, 1 / 2), ⟨by linarith, by linarith⟩, by norm_num, by norm_num⟩
  have : ContractibleSpace T := e.symm.contractibleSpace
  infer_instance

end Strip

variable (hφ : P.IsSheet φ) (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s) (hθ : IsFlowOf θ G.field)
include hφ hs hθ

/-- **The handles of the open sheet**, one at each saddle. -/
theorem exists_isHandleCover_entryBasin :
    ∃ (O : Fin G.size → Set (openSheet P φ)) (side : Fin G.size → Bool → Set (openSheet P φ)),
      IsHandleCover (Subtype.val ⁻¹' entryBasin P φ θ) O side := by
  let R := G.reverse (hs.mdifferentiable (by simp))
  obtain ⟨F⟩ := exists_stripFamily R hφ hs.neg hθ.reverse
  let box : Fin G.size → ℝ → ℝ → Set (EuclideanSpace ℝ (Fin 3)) := fun z l r =>
    handleBox (F.strip z).first (F.strip z).second (F.strip z).width (F.strip z).margin l r
  let O : Fin G.size → Set (openSheet P φ) := fun z =>
    Subtype.val ⁻¹' ((F.strip z).chart '' box z (-(F.strip z).width) (F.strip z).width)
  let side : Fin G.size → Bool → Set (openSheet P φ) := fun z k =>
    Subtype.val ⁻¹' ((F.strip z).chart ''
      if k then box z 0 (F.strip z).width else box z (-(F.strip z).width) 0)
  have hw : ∀ z, 0 < (F.strip z).width := fun z => (F.isStrip z).width_pos
  have hsub : ∀ z l r, -(F.strip z).width ≤ l → r ≤ (F.strip z).width →
      box z l r ⊆ (F.strip z).chart.source := fun z l r hl hr =>
    handleBox_subset (F.isStrip z) hl hr
  have hreg : ∀ z l r, -(F.strip z).width ≤ l → r ≤ (F.strip z).width →
      (F.strip z).chart '' box z l r ⊆ (F.strip z).region := fun z l r hl hr =>
    image_mono fun p hp => by
      obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩⟩ := hp
      exact ⟨abs_le.2 ⟨by linarith [hw z], by linarith [hw z]⟩, h3.le, h4.le,
        abs_le.2 ⟨by linarith [hw z], by linarith [hw z]⟩⟩
  have hax : ∀ z, ∀ v ∈ Ioo (F.strip z).second (F.strip z).first,
      point 0 v 0 ∈ box z (-(F.strip z).width) (F.strip z).width := fun z v hv => by
    have := (F.isStrip z).margin.1
    exact ⟨by simpa using hw z, ⟨by simp only [point_one]; linarith [hv.1],
      by simp only [point_one]; linarith [hv.2]⟩, by simpa using hw z⟩
  -- the arcs out of the saddles
  have harc : ∀ {x}, x ∈ openSheet P φ → ∀ z, x ∈ unstableIn P.height G.field (G.saddle z) →
      ∃ v ∈ Ioo (F.strip z).second (F.strip z).first,
        x = (F.strip z).chart (point 0 v 0) := fun {x} hx z hz =>
    exists_eq_axis_of_mem_stableIn (F.isStrip z).toIsBranchChart hφ hs.neg hθ.reverse hx (by
      show x ∈ stableIn P.height (fun y => -G.field y) (G.saddle z)
      rw [stableIn_neg]
      exact hz)
  have hone : ∀ z, ∀ v ∈ Ioo (F.strip z).second (F.strip z).first,
      (F.strip z).chart (point 0 v 0) ∉ entryBasin P φ θ := fun z v hv hmem => by
    refine ((mem_entryBasin_iff hφ hs hθ).1 hmem).2 z ?_
    have hS := (F.isStrip z).toIsBranchChart
    have hst : (F.strip z).chart (point 0 v 0) ∈ stableIn P.height R.field (R.saddle z) := by
      refine (mem_stableIn_iff R.contMDiff_field hθ.reverse).2 ⟨fun t ht => ?_,
        hS.tendsto_flow hθ.reverse (Ioo_subset_Icc_self hv)⟩
      rw [flow_axis hS hθ.reverse (Ioo_subset_Icc_self hv) ht]
      refine hS.height_pos _ ?_
      have h2 := Real.exp_pos (-t)
      have h3 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      constructor <;> rcases le_total 0 v with h | h <;> nlinarith [hv.1, hv.2, hS.pos, hS.neg]
    have hst' : (F.strip z).chart (point 0 v 0) ∈
        stableIn P.height (fun y => -G.field y) (G.saddle z) := hst
    rwa [stableIn_neg] at hst'
  -- the two halves are in the basin
  have hside : ∀ z (p : EuclideanSpace ℝ (Fin 3)),
      p ∈ box z (-(F.strip z).width) (F.strip z).width → p 0 ≠ 0 →
      (F.strip z).chart p ∈ openSheet P φ → (F.strip z).chart p ∈ entryBasin P φ θ := by
    intro z p hp hp0 hmem
    refine (mem_entryBasin_iff hφ hs hθ).2 ⟨hmem, fun z' hz' => ?_⟩
    obtain ⟨v, hv, hpv⟩ := harc hmem z' hz'
    by_cases hzz : z' = z
    · subst hzz
      have := (F.strip z').chart.injOn (hsub z' _ _ le_rfl le_rfl hp)
        (hsub z' _ _ le_rfl le_rfl (hax z' v hv)) hpv
      exact hp0 (by rw [this]; simp)
    · exact Set.disjoint_left.1 (F.disjoint hzz) (hreg z' _ _ le_rfl le_rfl ⟨_, hax z' v hv, rfl⟩)
        (hpv ▸ hreg z _ _ le_rfl le_rfl ⟨p, hp, rfl⟩)
  refine ⟨O, side, ?_, fun z => ?_, fun z k => ?_, fun x => ?_, fun z z' hne => ?_, fun z => ?_,
    fun z => ?_, fun z => ?_, fun z k => ?_⟩
  · refine isOpen_induced_iff.2
      ⟨⋃ t ∈ Iio (0 : ℝ), {y | P.height (θ t y) < 0}, isOpen_biUnion fun t _ => isOpen_lt
        (P.isCompactSide.contMDiff.continuous.comp
          (hθ.continuous.comp (continuous_const.prodMk continuous_id))) continuous_const, ?_⟩
    ext x
    simp [entryBasin]
  · exact ((F.strip z).chart.isOpen_image_of_subset_source (isOpen_handleBox ..)
      (hsub z _ _ le_rfl le_rfl)).preimage continuous_subtype_val
  · cases k <;>
      exact ((F.strip z).chart.isOpen_image_of_subset_source (isOpen_handleBox ..)
        (hsub z _ _ (by linarith [hw z]) (by linarith [hw z]))).preimage continuous_subtype_val
  · by_cases hx : (x : N) ∈ entryBasin P φ θ
    · exact Or.inl hx
    · simp only [mem_entryBasin_iff hφ hs hθ, x.2, true_and, not_forall, not_not] at hx
      obtain ⟨z, hz⟩ := hx
      obtain ⟨v, hv, hxv⟩ := harc x.2 z hz
      exact Or.inr ⟨z, _, hax z v hv, hxv.symm⟩
  · exact Set.disjoint_left.2 fun x hx hx' => Set.disjoint_left.1 (F.disjoint hne)
      (hreg z _ _ le_rfl le_rfl hx) (hreg z' _ _ le_rfl le_rfl hx')
  · refine Set.disjoint_left.2 fun x ⟨p, hp, hpx⟩ ⟨q, hq, hqx⟩ => ?_
    change p ∈ box z 0 _ at hp
    change q ∈ box z _ 0 at hq
    have := (F.strip z).chart.injOn (hsub z _ _ (by linarith [hw z]) le_rfl hp)
      (hsub z _ _ le_rfl (hw z).le hq) (hpx.trans hqx.symm)
    linarith [hp.1.1, this ▸ hq.1.2]
  · ext x
    constructor
    · rintro ⟨⟨p, hp, hpx⟩, hxV⟩
      obtain ⟨hz0, hv⟩ := (mem_openSheet_handleBox (F.isStrip z) le_rfl le_rfl hp).1
        (by rw [hpx]; exact x.2)
      rcases lt_trichotomy (p 0) 0 with h | h | h
      · exact Or.inr ⟨p, ⟨⟨hp.1.1, h⟩, hp.2⟩, hpx⟩
      · refine absurd hxV ?_
        show ¬(x : N) ∈ entryBasin P φ θ
        rw [h, (F.isStrip z).graph_zero.1, (F.isStrip z).graph_zero.2] at hv
        rw [← hpx, show p = point 0 (p 1) 0 by conv_lhs => rw [← point_eta p, h, hz0]]
        exact hone z _ hv
      · exact Or.inl ⟨p, ⟨⟨h, hp.1.2⟩, hp.2⟩, hpx⟩
    · rintro (⟨p, hp, hpx⟩ | ⟨p, hp, hpx⟩)
      · change p ∈ box z 0 _ at hp
        have hp' : p ∈ box z (-(F.strip z).width) (F.strip z).width :=
          ⟨⟨by linarith [hp.1.1, hw z], hp.1.2⟩, hp.2⟩
        refine ⟨⟨p, hp', hpx⟩, ?_⟩
        show (x : N) ∈ entryBasin P φ θ
        exact hpx ▸ hside z p hp' hp.1.1.ne' (hpx ▸ x.2)
      · change p ∈ box z _ 0 at hp
        have hp' : p ∈ box z (-(F.strip z).width) (F.strip z).width :=
          ⟨⟨hp.1.1, by linarith [hp.1.2, hw z]⟩, hp.2⟩
        refine ⟨⟨p, hp', hpx⟩, ?_⟩
        show (x : N) ∈ entryBasin P φ θ
        exact hpx ▸ hside z p hp' hp.1.2.ne (hpx ▸ x.2)
  · exact simplyConnected_handleBox (F.isStrip z) le_rfl (by linarith [hw z]) le_rfl
  · cases k
    · exact simplyConnected_handleBox (F.isStrip z) le_rfl (by linarith [hw z]) (hw z).le
    · exact simplyConnected_handleBox (F.isStrip z) (by linarith [hw z]) (hw z) le_rfl

end FarFloer.FibredDetection

end
