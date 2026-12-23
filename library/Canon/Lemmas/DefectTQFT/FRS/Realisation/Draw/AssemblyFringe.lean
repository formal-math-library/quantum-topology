/-
The contents of discs joined along segments, in the fringe.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Cube.DiscPart
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Draw.AssemblyRibbons
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Draw.Ring

/-!
# Joined contents in the fringe

The segments stay away from the enlarged fixed part and its fringe.  In the fringe the old
network is thin, so neither network has a coupon there, and the joined network has there the
points of the old one, run through in the same way.

## Main results

* `DefectTQFT.FRS.IsFringe.exists_notMem_trace`: no square fits into the old network in the
  fringe.
* `DefectTQFT.FRS.Assembly.agreeOn_fringe`, `DefectTQFT.FRS.Assembly.isSpliceable`: the joined
  network fits to the old one.
-/

open CategoryTheory MonoidalCategory Set Metric Filter RibbonGraphB
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

/-- No continuous function of two real variables is injective on an open set. -/
theorem not_injOn_of_isOpen_prod {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hne : U.Nonempty)
    {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f U) : ¬ InjOn f U := fun hinj => by
  obtain ⟨⟨x, y⟩, hxy⟩ := hne
  obtain ⟨δ, hδ, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hxy)
  rw [← closedBall_prod_same, Real.closedBall_eq_Icc, Real.closedBall_eq_Icc] at hsub
  have hrow : ∀ a ∈ Icc (x - δ) (x + δ), (a, y) ∈ U := fun a ha =>
    hsub ⟨ha, by linarith, by linarith⟩
  set h : ℝ → ℝ := fun a => f (a, y) with hh
  have hc : ContinuousOn h (Icc (x - δ) (x + δ)) :=
    hf.comp (by fun_prop) hrow
  have hi : InjOn h (Icc (x - δ) (x + δ)) := fun a ha b hb e =>
    congrArg Prod.fst (hinj (hrow a ha) (hrow b hb) e)
  have hx : x ∈ Icc (x - δ) (x + δ) := ⟨by linarith, by linarith⟩
  have hl : x - δ ∈ Icc (x - δ) (x + δ) := left_mem_Icc.2 (by linarith)
  have hr : x + δ ∈ Icc (x - δ) (x + δ) := right_mem_Icc.2 (by linarith)
  have hnhds : uIcc (h (x - δ)) (h (x + δ)) ∈ 𝓝 (h x) := by
    rcases hc.strictMonoOn_of_injOn_Icc' (by linarith) hi with hm | hm
    · have h1 := hm hl hx (by linarith)
      have h2 := hm hx hr (by linarith)
      rw [uIcc_of_le (h1.trans h2).le]
      exact Icc_mem_nhds h1 h2
    · have h1 := hm hl hx (by linarith)
      have h2 := hm hx hr (by linarith)
      rw [uIcc_of_ge (h2.trans h1).le]
      exact Icc_mem_nhds h2 h1
  have hcol : ContinuousAt (fun b => f (x, b)) y :=
    (hf.continuousAt (hU.mem_nhds hxy)).comp (x := y) (Continuous.continuousAt (by fun_prop))
  obtain ⟨b, hb, hyb⟩ := (((hcol.eventually_mem hnhds).filter_mono nhdsWithin_le_nhds).and
    (Ioc_mem_nhdsGT (show y < y + δ by linarith))).exists
  obtain ⟨a, ha, he⟩ := intermediate_value_uIcc
    (hc.mono (uIcc_of_le (show x - δ ≤ x + δ by linarith)).subset) hb
  rw [uIcc_of_le (show x - δ ≤ x + δ by linarith)] at ha
  have hbU : (x, b) ∈ U := hsub ⟨hx, by linarith [hyb.1], hyb.2⟩
  exact hyb.1.ne (congrArg Prod.snd (hinj (hrow a ha) hbU he))

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}
  {P : Model D} {G V E : Set X.carrier} {disc : X.carrier → Net.Disc X.carrier}
  {n : X.carrier → ℕ} {θ : ∀ q, Fin (n q) → ℝ → ℝ} {t : X.Bulk → ℝ → ℝ} {ε : ℝ}
  {K₁ : Network X}

/-- **No square fits into the network in the fringe.** -/
theorem IsFringe.exists_notMem_trace {K : Network X} (hf : IsFringe P K ε)
    {g : ℝ × ℝ → X.carrier} (hg : ContinuousOn g unitSquare) (hinj : InjOn g unitSquare)
    {q : ℝ × ℝ} (hq : q ∈ unitSquare) (hqF : g q ∈ P.fringe ε) :
    ∃ z ∈ unitSquare, g z ∈ P.fringe ε ∧ g z ∉ K.trace := by
  by_contra hall
  push Not at hall
  set B : Set (ℝ × ℝ) := Ioo 0 1 ×ˢ Ioo 0 1 with hB
  have hBo : IsOpen B := isOpen_Ioo.prod isOpen_Ioo
  have hBs : B ⊆ unitSquare := prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hgB : ContinuousOn g B := hg.mono hBs
  have hpre : ∀ {O : Set X.carrier}, IsOpen O → IsOpen (B ∩ g ⁻¹' O) := fun hO =>
    hgB.isOpen_inter_preimage hBo hO
  obtain ⟨z₀, hz₀, hz₀F⟩ : (B ∩ g ⁻¹' P.fringe ε).Nonempty := by
    obtain ⟨T, hT, hTeq⟩ := continuousOn_iff'.1 hg _ (P.isOpen_fringe ε)
    have hcl : q ∈ closure B := by
      rw [hB, closure_prod_eq, closure_Ioo zero_ne_one]
      exact hq
    obtain ⟨z, hz, hzB⟩ := mem_closure_iff.1 hcl T hT ((Set.ext_iff.1 hTeq q).1 ⟨hqF, hq⟩).1
    exact ⟨z, hzB, ((Set.ext_iff.1 hTeq z).2 ⟨hz, hBs hzB⟩).1⟩
  rcases hz₀F with hband | hring
  · -- the band: the points lie over one insertion, told apart by their depths
    obtain ⟨b₀, hb₀⟩ := hf.band _ (hall z₀ (hBs hz₀) (Or.inl hband)) hband.1.le hband.2.le
    set O : Set X.carrier := {x | 1 / 2 < P.depth x} ∩ {x | P.depth x < 1 / 2 + 2 * ε}
    have hO : IsOpen O := (isOpen_lt continuous_const P.continuous_depth).inter
      (isOpen_lt P.continuous_depth continuous_const)
    have hcont : ContinuousOn (fun z => P.proj (g z)) (B ∩ g ⁻¹' O) := fun z hz =>
      (P.continuousAt_proj (hz.2.2.le.trans hf.small.le)).comp_continuousWithinAt
        ((hgB z hz.1).mono inter_subset_left)
    set U := (B ∩ g ⁻¹' O) ∩ (fun z => P.proj (g z)) ⁻¹' (X.bdryPt '' {b₀}ᶜ)ᶜ
    have hUo : IsOpen U := hcont.isOpen_inter_preimage (hpre hO)
      ((Set.toFinite _).image _).isClosed.isOpen_compl
    have hz₀U : z₀ ∈ U := ⟨⟨hz₀, hband⟩, fun ⟨b, hb, e⟩ =>
      hb (X.bdryPt_injective (e.trans hb₀))⟩
    have hproj : ∀ z ∈ U, P.proj (g z) = X.bdryPt b₀ := fun z hz => by
      obtain ⟨b, hb⟩ := hf.band _ (hall z (hBs hz.1.1) (Or.inl hz.1.2)) hz.1.2.1.le hz.1.2.2.le
      by_cases hbb : b = b₀
      · exact hbb ▸ hb
      · exact absurd ⟨b, hbb, hb.symm⟩ hz.2
    refine not_injOn_of_isOpen_prod hUo ⟨z₀, hz₀U⟩ (f := fun z => P.depth (g z))
      (P.continuous_depth.comp_continuousOn (hgB.mono fun z hz => hz.1.1)) fun z hz z' hz' e => ?_
    refine hinj (hBs hz.1.1) (hBs hz'.1.1) (P.isCollar.2.2.2.2.injOn ?_ ?_ ?_)
    · exact hz.1.2.2.le.trans hf.small.le
    · exact hz'.1.2.2.le.trans hf.small.le
    · exact Prod.ext ((hproj z hz).trans (hproj z' hz').symm) e
  · -- a ring: the points lie on one graph, told apart by their radii
    obtain ⟨b, hb⟩ := mem_iUnion.1 hring
    set S : Set ℝ := Ioo (P.zone b).radius ((P.zone b).radius + 2 * ε)
    have hsub : P.ring b S ⊆
        P.ring b (Icc (P.zone b).radius ((P.zone b).radius + 2 * ε)) :=
      P.ring_mono Ioo_subset_Icc_self
    have hmem : ∀ z ∈ B ∩ g ⁻¹' P.ring b S, g z ∈ K.trace := fun z hz =>
      hall z (hBs hz.1) (Or.inr (mem_iUnion.2 ⟨b, hz.2⟩))
    rcases hf.exit b with hd | ⟨φ, -, -, -, heq, -⟩
    · exact hd.notMem_of_mem_left (hmem z₀ ⟨hz₀, hb⟩) (hsub hb)
    · refine not_injOn_of_isOpen_prod (hpre (P.isOpen_ring isOpen_Ioo)) ⟨z₀, hz₀, hb⟩
        (f := fun z => dist ((P.zone b).coord (g z)) (P.zone b).centre)
        ((((continuous_id.dist continuous_const).comp_continuousOn
          ((P.zone b).chart.continuousOn_extend)).comp (hgB.mono inter_subset_left)
            fun z hz => by
              rw [(P.zone b).chart.extend_source]
              exact hz.2.1))
        fun z hz z' hz' e => hinj (hBs hz.1) (hBs hz'.1) ?_
      have hpt : ∀ z ∈ B ∩ g ⁻¹' P.ring b S, g z = (P.zone b).coord.symm (Net.polar
          (P.zone b).centre (dist ((P.zone b).coord (g z)) (P.zone b).centre)
          (φ (dist ((P.zone b).coord (g z)) (P.zone b).centre))) := fun z hz => by
        have hm : g z ∈ K.trace ∩
            P.ring b (Icc (P.zone b).radius ((P.zone b).radius + 2 * ε)) :=
          ⟨hmem z hz, hsub hz.2⟩
        rw [heq] at hm
        obtain ⟨ρ, hρ, he⟩ := hm
        have hρ0 : 0 ≤ ρ := (P.zone b).radius_pos.le.trans hρ.1
        have hd : dist ((P.zone b).coord (g z)) (P.zone b).centre = ρ := by
          rw [← he, (P.zone b).coord.right_inv (hf.target b (mem_closedBall.2
            (by rw [Net.dist_polar, abs_of_nonneg hρ0]; exact hρ.2))),
            Net.dist_polar, abs_of_nonneg hρ0]
        rw [hd]
        exact he.symm
      have e' : dist ((P.zone b).coord (g z)) (P.zone b).centre =
          dist ((P.zone b).coord (g z')) (P.zone b).centre := e
      rw [hpt z hz, hpt z' hz', e']

namespace Assembly

variable (S : Assembly P G V E disc n θ t ε K₁)
include S

/-- The enlarged fixed part with the fringe. -/
theorem inside_union_fringe_subset :
    P.inside ε ∪ P.fringe ε ⊆ {x | P.depth x < 1 / 2 + 2 * ε} ∪
      ⋃ b, P.ring b (Iic ((P.zone b).radius + 2 * ε)) := by
  have hε := S.fringe.pos
  rintro x (((h : P.depth x < _) | h) | (h | h))
  · exact Or.inl (show P.depth x < _ by linarith)
  · obtain ⟨b, hb⟩ := mem_iUnion.1 h
    exact Or.inr (mem_iUnion.2 ⟨b, P.ring_mono (Iio_subset_Iic_self.trans
      (Iic_subset_Iic.2 (by linarith))) hb⟩)
  · exact Or.inl h.2
  · obtain ⟨b, hb⟩ := mem_iUnion.1 h
    exact Or.inr (mem_iUnion.2 ⟨b, P.ring_mono (fun _ h => h.2.le) hb⟩)

/-- **The segments are away from the rings and deeper than the band.** -/
theorem push_seg_notMem (σ : Fin S.count) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    P.push (S.γ σ s) ∉ {x | P.depth x < 1 / 2 + 2 * ε} ∪
      ⋃ b, P.ring b (Iic ((P.zone b).radius + 2 * ε)) := by
  rintro (h | h)
  · linarith [show P.depth _ < _ from h, P.one_le_depth_push (S.γ σ s), S.fringe.small]
  · obtain ⟨b, hb⟩ := mem_iUnion.1 h
    have hx := P.injective_push (S.rest b _ hb)
    rw [hx] at hb
    obtain ⟨-, j, -, ρ, hρ, he, -⟩ := S.seg_tail (i := ⟨X.bulkPt b, S.bulkPt_mem b⟩) hs
      ((disc _).openPart_subset_carrier (S.ring_subset_openPart b hb))
    have hlt := (S.content ⟨X.bulkPt b, S.bulkPt_mem b⟩).ring_lt b rfl j
    have hd := (S.star _ (S.bulkPt_mem b)).dist_rayCurve (j := j)
      (ρ := ρ) ⟨((S.content _).a_mem j).1.le.trans hρ.1, hρ.2⟩
    rw [← he, S.coord_bulk b, (S.zone b).2.1] at hd
    linarith [show dist _ _ ≤ _ from hb.2, hρ.1]

/-- A segment avoids the closure of the enlarged fixed part. -/
theorem push_seg_notMem_closure (σ : Fin S.count) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    P.push (S.γ σ s) ∉ closure (P.inside ε) := fun h => by
  have hε := S.fringe.pos
  refine S.push_seg_notMem σ hs ?_
  rcases P.closure_inside_subset (fun b =>
    (closedBall_subset_closedBall (by linarith)).trans (S.fringe.target b)) h with h | h
  · exact Or.inl (show P.depth _ < _ by linarith [show P.depth _ ≤ _ from h])
  · obtain ⟨b, hb⟩ := mem_iUnion.1 h
    exact Or.inr (mem_iUnion.2 ⟨b, P.ring_mono (Iic_subset_Iic.2 (by linarith)) hb⟩)

/-- The points of the fringe are in the collar ring. -/
theorem fringe_subset_collarRing : P.fringe ε ⊆ P.collarRing ε := fun x hx => by
  refine ⟨Or.inr hx, ?_, fun hz => ?_⟩
  · rcases hx with h | h
    · exact h.1.le
    · obtain ⟨b, hb⟩ := mem_iUnion.1 h
      linarith [show 1 < P.depth x from (S.fringe.deep b (P.ring_mono (fun _ h => h.2.le) hb)).1]
  · obtain ⟨b', hb'⟩ := mem_iUnion.1 hz
    rcases hx with h | h
    · linarith [h.2, S.fringe.small,
        P.one_lt_depth_of_mem_zone ((P.zone b').openPart_subset_carrier hb')]
    · obtain ⟨b, hb⟩ := mem_iUnion.1 h
      rcases eq_or_ne b' b with rfl | hne
      · exact not_lt.2 (show dist _ _ < _ from hb'.2).le hb.2.1
      · exact (S.fringe.apart b' b hne).notMem_of_mem_left
          ⟨hb'.1, show dist _ _ ≤ _ by linarith [mem_ball.1 hb'.2, S.fringe.pos]⟩
          (P.ring_mono (fun _ h => h.2.le) hb)

/-- The old network lies over the discs in the collar ring. -/
theorem mem_reach_of_mem_trace {x : X.carrier} (hx : x ∈ P.collarRing ε) (hK : x ∈ K₁.trace) :
    ∃ i : ↥(V ∪ E), x ∈ P.reach (disc i.1).carrier := by
  rcases S.inside_union_fringe_subset hx.1 with (h : P.depth x < _) | h
  · obtain ⟨b, hb⟩ := S.fringe.band x hK hx.2.1 h.le
    refine ⟨⟨_, S.bdryPt_mem b⟩, Or.inr ⟨hx.2.1, h.trans S.fringe.small, ?_⟩⟩
    rw [hb]
    exact (disc _).openPart_subset_carrier (S.mem_openPart (S.bdryPt_mem b))
  · obtain ⟨b, hb⟩ := mem_iUnion.1 h
    exact ⟨⟨_, S.bulkPt_mem b⟩, Or.inl ⟨x,
      (disc _).openPart_subset_carrier (S.ring_subset_openPart b hb), S.rest b x hb⟩⟩

/-- **In the collar ring the joined network has the points of the old one.** -/
theorem mem_trace_iff {x : X.carrier} (hx : x ∈ P.collarRing ε) :
    x ∈ S.network.trace ↔ x ∈ K₁.trace := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [S.trace_eq_union] at h
    rcases h with h | h
    · obtain ⟨i, h⟩ := mem_iUnion.1 h
      exact ((S.content i).fringe_eq x hx (P.reach_mono (disc i.1).openPart_subset_carrier
        ((S.content i).image_subset h).1)).1 h
    · obtain ⟨σ, s, hs, rfl⟩ := mem_iUnion.1 h
      exact absurd (S.inside_union_fringe_subset hx.1) (S.push_seg_notMem σ hs)
  · obtain ⟨i, hi⟩ := S.mem_reach_of_mem_trace hx h
    exact S.image_subset_trace i (((S.content i).fringe_eq x hx hi).2 h)

/-- A square meets the fringe only if it leaves the old network there. -/
theorem plaque_notMem_fringe {N : Network X}
    (hN : ∀ x ∈ P.fringe ε, x ∈ N.trace → x ∈ K₁.trace) (c : Fin N.graph.coupons) {q : ℝ × ℝ}
    (hq : q ∈ unitSquare) : N.plaque c q ∉ P.fringe ε := fun hF => by
  obtain ⟨z, hz, hzF, hzK⟩ := S.fringe.exists_notMem_trace (N.plaque_contMDiffOn c).continuousOn
    (fun a ha b hb e => (N.plaque_injective c c a ha b hb e).2) hq hF
  exact hzK (hN _ hzF (Or.inl (mem_iUnion.2 ⟨c, z, hz, rfl⟩)))

/-- Over the fringe each ribbon point of the joined network is one of the old one. -/
theorem sameAt_of_mem_fringe (r : Fin S.network.graph.ribbons) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hF : (S.network.strand r s).1 ∈ P.fringe ε) :
    ∃ r₁, ∃ s₁ ∈ Icc (0 : ℝ) 1, S.network.colouring.ribbon r = K₁.colouring.ribbon r₁ ∧
      SameAt (S.network.strand r) (S.network.framing r) s (K₁.strand r₁) (K₁.framing r₁) s₁ := by
  rcases S.ribbon_cases r with ⟨i, r₀, rfl⟩ | ⟨σ, rfl⟩
  · have hfun : S.network.strand (S.innerRibbon i r₀) =
        fun u => ((S.content i).part.core r₀ u, (0 : ℝ)) := funext (S.strand_innerRibbon i r₀)
    rw [hfun] at hF ⊢
    obtain ⟨r₁, s₁, hs₁, hcol, hsame⟩ := (S.content i).fringe_same r₀ s hs hF
    exact ⟨r₁, s₁, hs₁, (S.colour_innerRibbon i r₀).trans hcol, hsame⟩
  · rw [S.strand_segRibbon] at hF
    exact absurd (S.inside_union_fringe_subset (Or.inr hF)) (S.push_seg_notMem σ hs)

/-- **The joined network agrees with the old one over the fringe.** -/
theorem agreeOn_fringe : Network.AgreeOn D.height S.network K₁ (P.fringe ε) := by
  refine ⟨Set.ext fun z => ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨⟨r, τ, hτ, ht, a, ha, b, hb, c, rfl⟩, hin⟩
    obtain ⟨r₁, s₁, hs₁, hcol, hsame⟩ := S.sameAt_of_mem_fringe r hτ hin
    exact ⟨Network.mem_strandFigure_of_sameAt hs₁ hsame hcol ht ha hb, hin⟩
  · rintro ⟨⟨r₁, s₁, hs₁, ht, a, ha, b, hb, c, rfl⟩, hin⟩
    have hK : (K₁.strand r₁ s₁).1 ∈ S.network.trace :=
      (S.mem_trace_iff (S.fringe_subset_collarRing hin)).2
        (Or.inr (mem_iUnion.2 ⟨r₁, mem_image_of_mem _ hs₁⟩))
    rcases hK with h | h
    · obtain ⟨c', q, hq, e⟩ := mem_iUnion.1 h
      exact absurd (e ▸ hin : S.network.plaque c' q ∈ P.fringe ε) (S.plaque_notMem_fringe
        (fun x hx => (S.mem_trace_iff (S.fringe_subset_collarRing hx)).1) c' hq)
    · obtain ⟨r, τ, hτ, e⟩ := mem_iUnion.1 h
      replace e : (S.network.strand r τ).1 = (K₁.strand r₁ s₁).1 := e
      obtain ⟨r₁', s₁', hs₁', hcol, hsame⟩ := S.sameAt_of_mem_fringe r hτ (by rw [e]; exact hin)
      have hsnd := (S.fringe.spliceable.band r₁ s₁ hs₁ hin).1
      obtain ⟨rfl, rfl⟩ := K₁.strand_injective r₁' r₁ s₁' hs₁' s₁ hs₁ (hsame.1.symm.trans
        (Prod.ext e ((S.strand_snd r τ).trans hsnd.symm)))
      exact ⟨Network.mem_strandFigure_of_sameAt hτ hsame.symm hcol.symm ht ha hb, hin⟩
  · have hempty : ∀ {N : Network X}, (∀ x ∈ P.fringe ε, x ∈ N.trace → x ∈ K₁.trace) →
        {w ∈ N.couponFigure | ∃ q, (w.1 q).1 ∈ P.fringe ε} = ∅ := fun {N} hN => by
      refine eq_empty_of_forall_notMem ?_
      rintro w ⟨hw, q, hq⟩
      obtain ⟨c, hc⟩ := N.exists_plaque_of_mem_couponFigure hw
      obtain ⟨q', hq', e⟩ := hc q
      rw [e] at hq
      exact S.plaque_notMem_fringe hN c hq' hq
    rw [hempty fun x hx => (S.mem_trace_iff (S.fringe_subset_collarRing hx)).1,
      hempty fun _ _ h => h]

/-- **The joined network can be spliced along the enlarged fixed part.** -/
theorem isSpliceable : S.network.IsSpliceable (P.inside ε) (P.fringe ε) where
  coupon c := by
    obtain ⟨i, c, rfl⟩ := S.coupon_cases c
    rw [S.plaque_partCoupon]
    exact Or.inr ((S.content i).coupon c).1
  ends r := by
    rcases S.ribbon_cases r with ⟨i, r₀, rfl⟩ | ⟨σ, rfl⟩
    · rw [S.strand_innerRibbon, S.strand_innerRibbon]
      exact ((S.content i).inner_times r₀).2.2
    · rw [S.strand_segRibbon, S.strand_segRibbon]
      exact ⟨fun h => S.push_seg_notMem_closure σ (left_mem_Icc.2 zero_le_one)
        (frontier_subset_closure h), fun h => S.push_seg_notMem_closure σ
          (right_mem_Icc.2 zero_le_one) (frontier_subset_closure h)⟩
  interval r := by
    rcases S.ribbon_cases r with ⟨i, r₀, rfl⟩ | ⟨σ, rfl⟩
    · simp only [Network.outsideTimes, S.strand_innerRibbon]
      exact ((S.content i).inner_times r₀).1
    · rw [show S.network.outsideTimes (P.inside ε) (S.segRibbon σ) = Icc 0 1 from
        Set.ext fun s => ⟨fun h => h.1, fun h => ⟨h, fun hin => S.push_seg_notMem_closure σ h
          (subset_closure (by rwa [S.strand_segRibbon] at hin))⟩⟩]
      exact ordConnected_Icc
  nontrivial r _ := by
    rcases S.ribbon_cases r with ⟨i, r₀, rfl⟩ | ⟨σ, rfl⟩
    · simp only [Network.outsideTimes, S.strand_innerRibbon]
      exact ((S.content i).inner_times r₀).2.1
    · rw [show S.network.outsideTimes (P.inside ε) (S.segRibbon σ) = Icc 0 1 from
        Set.ext fun s => ⟨fun h => h.1, fun h => ⟨h, fun hin => S.push_seg_notMem_closure σ h
          (subset_closure (by rwa [S.strand_segRibbon] at hin))⟩⟩]
      exact ⟨0, left_mem_Icc.2 zero_le_one, 1, right_mem_Icc.2 zero_le_one, zero_ne_one⟩
  band r s _ _ := ⟨S.strand_snd r s, S.framing_eq r s⟩

end Assembly

end DefectTQFT.FRS

end
