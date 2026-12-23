/-
A piece of a diagram between two heights as a front picture.
-/
import Canon.Lemmas.DefectTQFT.FRS.Slicing.PieceNetwork
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.Branches
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.RunValue

/-!
# Pieces as front pictures

A piece of a diagram consists of its points between two heights, stretched.  Its arcs are those
of the diagram, and when the diagram is seen from the front between the heights and all its points
there lie on arcs that reach the two heights or a coupon, the piece is a front picture.  The rest
of the diagram may be anything.

## Main results

* `DefectTQFT.FrobeniusNetwork.IsPiece.annular_eq_false_of_arcs`: such a piece has no closed
  ribbon.
* `DefectTQFT.FrobeniusNetwork.IsPiece.exists_arc`, `exists_branch`: arcs and branches.
* `DefectTQFT.FrobeniusNetwork.IsPiece.isFrontPicture`, `isFramedToViewer`: the picture.
* `FieldTheoryResults.Orbifold.planarValue_piece_of_hasSlabValue`: its value.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonGraphB.Diagram
open scoped ContDiff Topology

universe v u

noncomputable section

namespace DefectTQFT.FrobeniusNetwork

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {X Y A B : Boundary C} {T : Diagram X Y} {E : Diagram A B} {a b : ℝ}

/-- The velocity of a stretched curve. -/
theorem hasDerivAt_scaleHeight_strand (r : Fin E.graph.ribbons) (s : ℝ) :
    HasDerivAt (fun s => scaleHeight a b (E.strand r s))
      (slabDeriv a b (deriv (E.strand r) s)) s := by
  have hd := ((E.strand_contDiff r).differentiable (by simp) s).hasDerivAt
  have h1 := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt s hd
  have h2 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt s hd
  have h3 := ((((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt s hd).sub_const
      a).div_const (b - a)
  refine (h1.prodMk (h2.prodMk h3)).congr_deriv ?_
  simp [slabDeriv_apply, div_eq_inv_mul]

/-- **An arc between the heights goes into one ribbon of the piece.** -/
theorem IsPiece.exists_ribbon_of_arc (h : IsPiece T E a b) (r' : Fin E.graph.ribbons) {K : Set ℝ}
    (hK : _root_.IsPreconnected K) (hne : K.Nonempty) (hK01 : K ⊆ Icc 0 1)
    (hKab : ∀ s ∈ K, (E.strand r' s).2.2 ∈ Icc a b) :
    ∃ r, ∀ s ∈ K, scaleHeight a b (E.strand r' s) ∈ T.strand r '' Icc 0 1 := by
  obtain ⟨s₀, hs₀⟩ := hne
  obtain ⟨r, u, hu, e, -⟩ := h.exists_of_point r' (hK01 hs₀) (hKab s₀ hs₀)
  refine ⟨r, fun s hs => ?_⟩
  set P := (fun s => scaleHeight a b (E.strand r' s)) '' K
  have hP : _root_.IsPreconnected P := hK.image _
    (continuous_iff_continuousAt.2 fun s =>
      (hasDerivAt_scaleHeight_strand r' s).continuousAt).continuousOn
  have hclosed : ∀ ρ, IsClosed (T.strand ρ '' Icc 0 1) := fun ρ =>
    (isCompact_Icc.image (T.strand_contDiff ρ).continuous).isClosed
  set Q := ⋃ ρ ∈ {ρ | ρ ≠ r}, T.strand ρ '' Icc (0 : ℝ) 1
  have hcover : P ⊆ T.strand r '' Icc 0 1 ∪ Q := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨ρ, v, hv, e', -⟩ := h.exists_of_point r' (hK01 ht) (hKab t ht)
    rcases eq_or_ne ρ r with rfl | hρ
    · exact Or.inl ⟨v, hv, e'⟩
    · exact Or.inr (mem_biUnion (show ρ ∈ {ρ | ρ ≠ r} from hρ) ⟨v, hv, e'⟩)
  by_contra hns
  obtain ⟨p, -, ⟨v, hv, rfl⟩, hp⟩ := isPreconnected_closed_iff.1 hP _ Q (hclosed r)
    ((toFinite _).isClosed_biUnion fun ρ _ => hclosed ρ) hcover
    ⟨_, mem_image_of_mem _ hs₀, u, hu, e⟩
    ⟨_, mem_image_of_mem _ hs, (hcover (mem_image_of_mem _ hs)).resolve_left hns⟩
  obtain ⟨ρ, hρ, w, hw, ew⟩ := mem_iUnion₂.1 hp
  exact hρ (T.strand_injective ρ r w v hw hv ew).1

/-- **A piece whose points lie on arcs to its ends or to coupons has no closed ribbon.** -/
theorem IsPiece.annular_eq_false_of_arcs (h : IsPiece T E a b) (hab : a < b)
    (harc : ∀ r', ∀ s' ∈ Icc (0 : ℝ) 1, (E.strand r' s').2.2 ∈ Icc a b →
      ∃ t ∈ Icc (0 : ℝ) 1, (∀ u ∈ uIcc s' t, (E.strand r' u).2.2 ∈ Icc a b) ∧
        ((E.strand r' t).2.2 = a ∨ (E.strand r' t).2.2 = b ∨
          ∃ c, ∃ q ∈ unitSquare, E.plaque c q = E.strand r' t))
    (r : Fin T.graph.ribbons) : T.graph.annular r = false := by
  by_contra hr
  obtain ⟨r', s', hs', hmem, e, -⟩ := h.exists_point r (left_mem_Icc.2 zero_le_one)
  obtain ⟨t, ht, hab', hend⟩ := harc r' s' hs' hmem
  obtain ⟨ρ, hρ⟩ := h.exists_ribbon_of_arc r' (K := uIcc s' t) isPreconnected_uIcc nonempty_uIcc
    (uIcc_subset_Icc hs' ht) hab'
  obtain ⟨v, hv, ev⟩ := hρ s' left_mem_uIcc
  obtain rfl := (T.strand_injective ρ r v 0 hv (left_mem_Icc.2 zero_le_one) (ev.trans e.symm)).1
  obtain ⟨u, hu, eu⟩ := hρ t right_mem_uIcc
  rcases hend with hz | hz | ⟨c', q, hq, hc'⟩
  rotate_right
  · obtain ⟨c, hc, -⟩ := h.exists_of_coupon c' hq (hc' ▸ hab' t right_mem_uIcc)
    obtain ⟨e', top, hl, -⟩ := T.strand_plaque ρ c u q hu hq (by rw [eu, hc q hq, hc'])
    exact T.graph.annular_not_leg ρ e' c top (by simpa using hr) hl
  all_goals
    have hin := T.strand_mem_openCube ρ u hu fun e' he => absurd he.1 (by simpa using hr)
    have hh : (T.strand ρ u).2.2 = ((E.strand r' t).2.2 - a) / (b - a) := by rw [eu]; rfl
    rw [hz] at hh
    have h01 := hin.2
    simp [hh, (sub_pos.2 hab).ne'] at h01

/-- **An arc between the heights is an arc of the piece**, run smoothly with speed of one sign,
with the colour and direction of the ribbon. -/
theorem IsPiece.exists_arc (h : IsPiece T E a b) (hann : ∀ r, T.graph.annular r = false)
    (r' : Fin E.graph.ribbons) {s₀ s₁ : ℝ} (hs : s₀ ≤ s₁) (hsub : Icc s₀ s₁ ⊆ Icc (0 : ℝ) 1)
    (hmem : ∀ s ∈ Icc s₀ s₁, (E.strand r' s).2.2 ∈ Icc a b) :
    ∃ ρ, ∃ τ : ℝ → ℝ, ContDiff ℝ ∞ τ ∧ T.colouring.ribbon ρ = E.colouring.ribbon r' ∧
      ∀ s ∈ Icc s₀ s₁, τ s ∈ Icc (0 : ℝ) 1 ∧
        T.strand ρ (τ s) = scaleHeight a b (E.strand r' s) ∧
        deriv τ s • deriv (T.strand ρ) (τ s) = slabDeriv a b (deriv (E.strand r') s) ∧
        0 < outward (T.graph.dir ρ) * outward (E.graph.dir r') * deriv τ s := by
  obtain ⟨ρ, hρ⟩ := h.exists_ribbon_of_arc r' (K := Icc s₀ s₁) isPreconnected_Icc (nonempty_Icc.2 hs) hsub hmem
  have hinj : InjOn (T.strand ρ) (Icc 0 1) := fun u hu w hw e => by
    rcases (T.strand_injective ρ ρ u w hu hw e).2 with e' | ⟨e', -⟩
    · exact e'
    · simp [hann] at e'
  obtain ⟨σ, hσ, hσγ⟩ := ArcInverse.exists_contDiff_leftInverse (T.strand_contDiff ρ) hinj
    fun t ht => by simpa using (T.framing_independent ρ t ht).ne_zero 0
  have hsc : ContDiff ℝ ∞ fun s => scaleHeight a b (E.strand r' s) :=
    (E.strand_contDiff r').fst.prodMk ((E.strand_contDiff r').snd.fst.prodMk
      (((E.strand_contDiff r').snd.snd.sub contDiff_const).div_const _))
  refine ⟨ρ, fun s => σ (scaleHeight a b (E.strand r' s)), hσ.comp hsc, ?_, fun s hs' => ?_⟩
  · obtain ⟨r₁, u₁, hu₁, e₁, hc, -⟩ := h.exists_of_point r' (hsub (left_mem_Icc.2 hs))
      (hmem _ (left_mem_Icc.2 hs))
    obtain ⟨w, hw, ew⟩ := hρ s₀ (left_mem_Icc.2 hs)
    obtain rfl := (T.strand_injective ρ r₁ w u₁ hw hu₁ (ew.trans e₁.symm)).1
    exact hc
  obtain ⟨r, u, hu, e, -, x, hx, hv⟩ := h.exists_of_point r' (hsub hs') (hmem s hs')
  obtain ⟨w, hw, ew⟩ := hρ s hs'
  obtain rfl := (T.strand_injective ρ r w u hw hu (ew.trans e.symm)).1
  have hτ : σ (scaleHeight a b (E.strand r' s)) = u := by rw [← e, hσγ u hu]
  set k := outward (T.graph.dir ρ) * outward (E.graph.dir r') / x
  have ho : ∀ d, outward d * outward d = 1 := fun d => by cases d <;> simp [outward]
  have hS : slabDeriv a b (deriv (E.strand r') s) = k • deriv (T.strand ρ) u := by
    have h1 := congrArg ((x * outward (E.graph.dir r'))⁻¹ • ·) hv
    simp only [smul_smul] at h1
    rw [inv_mul_cancel₀ (mul_ne_zero hx.ne' (outward_ne_zero _)), one_smul] at h1
    rw [← h1]
    congr 1
    simp only [k]
    cases T.graph.dir ρ <;> cases E.graph.dir r' <;> simp [outward] <;> ring
  have hd : deriv (fun s => σ (scaleHeight a b (E.strand r' s))) s = k := by
    refine (((hσ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_scaleHeight_strand (a := a) (b := b) r' s))).deriv.trans ?_
    rw [hS, ← e, map_smul, RibbonGraphB.fderiv_apply_deriv_of_leftInverse (T.strand_contDiff ρ) hσ
      hσγ hu, smul_eq_mul, mul_one]
  simp only [hτ, hd]
  refine ⟨hu, e, hS.symm, ?_⟩
  rw [show outward (T.graph.dir ρ) * outward (E.graph.dir r') * k =
    (outward (T.graph.dir ρ) * outward (T.graph.dir ρ)) *
      (outward (E.graph.dir r') * outward (E.graph.dir r')) / x by simp only [k]; ring, ho, ho]
  positivity

/-- **A branch between the heights is a branch of the piece**, with its letter and its points. -/
theorem IsPiece.exists_branch (h : IsPiece T E a b) (hab : a < b)
    (hann : ∀ r, T.graph.annular r = false) (β : Branch E) (hlo : a ≤ β.bottom)
    (hhi : β.top ≤ b) :
    ∃ β' : Branch T, ∃ τ : ℝ → ℝ, ContinuousOn τ (Icc β.start β.stop) ∧
      τ '' Icc β.start β.stop = Icc β'.start β'.stop ∧
      (∀ s ∈ Icc β.start β.stop,
        T.strand β'.ribbon (τ s) = scaleHeight a b (E.strand β.ribbon s)) ∧
      β'.letter = β.letter ∧
      β'.bottom = (β.bottom - a) / (b - a) ∧ β'.top = (β.top - a) / (b - a) := by
  obtain ⟨ρ, τ, hτ, hcol, hpt⟩ := h.exists_arc hann β.ribbon β.start_lt_stop.le β.subset
    fun s hs => ⟨hlo.trans (β.height_mem hs).1, (β.height_mem hs).2.trans hhi⟩
  obtain ⟨inc, hdir⟩ : ∃ inc, inc = (T.graph.dir ρ == E.graph.dir β.ribbon) := ⟨_, rfl⟩
  have hinc : outward inc = outward (T.graph.dir ρ) * outward (E.graph.dir β.ribbon) := by
    rw [hdir]
    cases T.graph.dir ρ <;> cases E.graph.dir β.ribbon <;> simp [outward]
  have hmono : StrictMonoOn (fun s => outward inc * τ s) (Icc β.start β.stop) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (continuous_const.mul hτ.continuous).continuousOn fun s hs => ?_
    rw [interior_Icc] at hs
    rw [((hτ.differentiable (by simp) s).hasDerivAt.const_mul _).deriv, hinc]
    exact (hpt s (Ioo_subset_Icc_self hs)).2.2.2
  have himg : τ '' Icc β.start β.stop =
      Icc (if inc then τ β.start else τ β.stop) (if inc then τ β.stop else τ β.start) := by
    have hm := hmono.monotoneOn
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨s, hs, rfl⟩
      have h₀ := hm (left_mem_Icc.2 β.start_lt_stop.le) hs hs.1
      have h₁ := hm hs (right_mem_Icc.2 β.start_lt_stop.le) hs.2
      cases inc <;> simp [outward] at h₀ h₁ ⊢ <;> exact ⟨by linarith, by linarith⟩
    · cases inc <;> simp
      · exact intermediate_value_Icc' β.start_lt_stop.le hτ.continuous.continuousOn
      · exact intermediate_value_Icc β.start_lt_stop.le hτ.continuous.continuousOn
  have hlt : (if inc then τ β.start else τ β.stop) < (if inc then τ β.stop else τ β.start) := by
    have h₀ := hmono (left_mem_Icc.2 β.start_lt_stop.le) (right_mem_Icc.2 β.start_lt_stop.le)
      β.start_lt_stop
    cases inc <;> simp [outward] at h₀ ⊢ <;> linarith
  refine ⟨{ ribbon := ρ
            start := if inc then τ β.start else τ β.stop
            stop := if inc then τ β.stop else τ β.start
            start_lt_stop := hlt
            subset := himg ▸ image_subset_iff.2 fun s hs => (hpt s hs).1
            up := β.up == inc
            height_deriv := fun t ht => ?_ }, τ, hτ.continuous.continuousOn, himg,
    fun s hs => (hpt s hs).2.1, ?_, ?_, ?_⟩
  · obtain ⟨s, hs, rfl⟩ : t ∈ τ '' Icc β.start β.stop := himg ▸ Ioo_subset_Icc_self ht
    have hs' : s ∈ Ioo β.start β.stop := by
      refine ⟨lt_of_le_of_ne hs.1 fun e => ?_, lt_of_le_of_ne hs.2 fun e => ?_⟩ <;>
      · subst e
        cases inc <;> simp at ht
    have hz := congrArg (fun v : ℝ × ℝ × ℝ => v.2.2) (hpt s hs).2.2.1
    simp only [Prod.smul_snd, smul_eq_mul, slabDeriv_apply] at hz
    have hp := mul_pos (mul_pos (inv_pos.2 (sub_pos.2 hab)) (β.height_deriv s hs'))
      (inv_pos.2 (hinc ▸ (hpt s hs).2.2.2))
    have ho : outward (β.up == inc) = outward β.up * outward inc := by
      cases β.up <;> cases inc <;> simp [outward]
    rw [ho]
    have hne : deriv τ s ≠ 0 := fun e => by
      simpa [e] using (hpt s hs).2.2.2
    refine lt_of_lt_of_eq hp ?_
    rw [show (deriv (T.strand ρ) (τ s)).2.2 =
      (b - a)⁻¹ * (deriv (E.strand β.ribbon) s).2.2 * (deriv τ s)⁻¹ by
        rw [← hz, mul_comm (deriv τ s), mul_inv_cancel_right₀ hne], mul_inv,
      show (outward inc)⁻¹ = outward inc by cases inc <;> simp [outward]]
    ring
  · refine Prod.ext hcol ?_
    show (if (β.up == inc) = true then T.graph.dir ρ else !T.graph.dir ρ) =
      if β.up = true then E.graph.dir β.ribbon else !E.graph.dir β.ribbon
    rw [hdir]
    cases β.up <;> cases T.graph.dir ρ <;> cases E.graph.dir β.ribbon <;> simp
  all_goals
    have hend : ∀ s ∈ Icc β.start β.stop,
        (T.strand ρ (τ s)).2.2 = (β.height s - a) / (b - a) := fun s hs => by
      rw [(hpt s hs).2.1]
      rfl
    simp only [Branch.bottom, Branch.top, Branch.height]
    cases inc <;> cases β.up <;>
      simp [hend β.start (left_mem_Icc.2 β.start_lt_stop.le),
        hend β.stop (right_mem_Icc.2 β.start_lt_stop.le), Branch.height]

/-- **The piece is a front picture** when the diagram is one between the heights. -/
theorem IsPiece.isFrontPicture (h : IsPiece T E a b) (hab : a < b)
    (hann : ∀ r, T.graph.annular r = false)
    (hup : ∀ c, (∃ q ∈ unitSquare, (E.plaque c q).2.2 ∈ Icc a b) →
      ∃ l r lo hi : ℝ, l < r ∧ lo < hi ∧
        ∀ q ∈ unitSquare, E.plaque c q = (1 / 2, l + (r - l) * q.1, lo + (hi - lo) * q.2))
    (himm : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (E.strand r s).2.2 ∈ Icc a b →
      (deriv (E.strand r) s).2 ≠ 0)
    (havoid : ∀ r c, ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ unitSquare, (E.strand r s).2.2 ∈ Icc a b →
      (E.strand r s).2 = (E.plaque c q).2 →
        ∃ e top, (r, e) ∈ E.graph.legs c top ∧ s = level e ∧ q.2 = level top) :
    T.IsFrontPicture where
  annular := hann
  upright c := by
    obtain ⟨c', hmeet, hp, -⟩ := h.exists_coupon c
    obtain ⟨l, r, lo, hi, hlr, hlh, hrect⟩ := hup c' hmeet
    refine ⟨l, r, (lo - a) / (b - a), (hi - a) / (b - a), hlr,
      div_lt_div_of_pos_right (by linarith) (sub_pos.2 hab), fun q hq => ?_⟩
    rw [hp q hq, hrect q hq]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    simp only [scaleHeight]
    ring
  immersed r s hs h0 := by
    obtain ⟨r', s', hs', hmem, -, -, ⟨x, hx, hv⟩, -⟩ := h.exists_point r hs
    refine himm r' s' hs' hmem ?_
    have hz := congrArg Prod.snd hv
    simp only [Prod.smul_snd, h0, smul_zero, slabDeriv_apply] at hz
    have hk : x * outward (E.graph.dir r') ≠ 0 := mul_ne_zero hx.ne' (outward_ne_zero _)
    obtain ⟨hz₁, hz₂⟩ := Prod.ext_iff.1 ((smul_eq_zero.1 hz.symm).resolve_left hk)
    exact Prod.ext hz₁ ((mul_eq_zero.1 hz₂).resolve_left (inv_ne_zero (sub_pos.2 hab).ne'))
  avoids r c s hs q hq he := by
    obtain ⟨r', s', hs', hmem, e, -⟩ := h.exists_point r hs
    obtain ⟨c', hmeet, hp, -⟩ := h.exists_coupon c
    rw [e, hp q hq] at he
    have he' : (E.strand r' s').2 = (E.plaque c' q).2 := scaleTrace_injective hab he
    refine T.strand_plaque r c s q hs hq ?_
    obtain ⟨d, top, hl, rfl, -⟩ := havoid r' c' s' hs' q hq hmem he'
    obtain ⟨l, rt, lo, hi, -, -, hrect⟩ := hup c' hmeet
    obtain ⟨xs, -, hxs, hF⟩ := E.legs_attached c' top
    obtain ⟨⟨i, hi'⟩, hb⟩ := List.mem_iff_get.1 hl
    obtain ⟨hpt, -⟩ := (List.forall₂_iff_get.1 hF).2 i hi' ((List.forall₂_iff_get.1 hF).1 ▸ hi')
    rw [hb] at hpt
    rw [e, hp q hq]
    refine congrArg (scaleHeight a b) (Prod.ext ?_ he')
    rw [hpt, hrect q hq, hrect _ ⟨Ioo_subset_Icc_self (hxs _ (List.get_mem _ _)),
      by cases top <;> simp [level]⟩]

/-- **The piece is framed to the viewer** when the diagram is between the heights. -/
theorem IsPiece.isFramedToViewer (h : IsPiece T E a b) (hab : a < b)
    (hview : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (E.strand r s).2.2 ∈ Icc a b →
      (E.framing r s).2.1 * (deriv (E.strand r) s).2.2 =
          (E.framing r s).2.2 * (deriv (E.strand r) s).2.1 →
        0 < viewerPart (deriv (E.strand r) s) (E.framing r s)) :
    T.IsFramedToViewer := fun r s hs hline => by
  obtain ⟨r', s', hs', hmem, -, -, ⟨x, hx, hv⟩, y, hy, w, hf⟩ := h.exists_point r hs
  set V := deriv (E.strand r') s'
  set F := E.framing r' s'
  set k := outward (T.graph.dir r) * (x * outward (E.graph.dir r'))
  have ho : outward (T.graph.dir r) * outward (T.graph.dir r) = 1 := by
    cases T.graph.dir r <;> simp [outward]
  have hk : k ≠ 0 := mul_ne_zero (outward_ne_zero _) (mul_ne_zero hx.ne' (outward_ne_zero _))
  have hv' : deriv (T.strand r) s = k • slabDeriv a b V := by
    have := congrArg (outward (T.graph.dir r) • ·) hv
    simpa [smul_smul, ho, k] using this
  have hba : (0 : ℝ) < (b - a)⁻¹ := inv_pos.2 (sub_pos.2 hab)
  rw [hv', hf] at hline ⊢
  simp only [slabDeriv_apply, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul] at hline
  have hcol : F.2.1 * V.2.2 = F.2.2 * V.2.1 := by
    have : (k * y * (b - a)⁻¹) * (F.2.1 * V.2.2 - F.2.2 * V.2.1) = 0 := by linear_combination hline
    have h0 := (mul_eq_zero.1 this).resolve_left
      (mul_ne_zero (mul_ne_zero hk hy.ne') hba.ne')
    linarith
  have hpos : 0 < viewerPart V F := hview r' s' hs' hmem hcol
  simp only [viewerPart, slabDeriv_apply, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul] at hpos ⊢
  set c := (b - a)⁻¹
  have hQ : 0 < V.2.1 ^ 2 + V.2.2 ^ 2 := by
    by_contra hn
    have h1 : V.2.1 = 0 := by nlinarith [sq_nonneg V.2.1, sq_nonneg V.2.2]
    have h2 : V.2.2 = 0 := by nlinarith [sq_nonneg V.2.1, sq_nonneg V.2.2]
    simp [h1, h2] at hpos
  have hQ' : 0 < V.2.1 ^ 2 + c ^ 2 * V.2.2 ^ 2 := by
    rcases eq_or_ne V.2.1 0 with h1 | h1
    · have h2 : V.2.2 ≠ 0 := fun h2 => by simp [h1, h2] at hQ
      positivity
    · positivity
  refine pos_of_mul_pos_left (b := V.2.1 ^ 2 + V.2.2 ^ 2) ?_ hQ.le
  have := mul_pos (mul_pos (mul_pos hy (sq_pos_of_ne_zero hk)) hQ') hpos
  refine lt_of_lt_of_eq this ?_
  linear_combination -(y * k ^ 2 * V.1 * V.2.1 * V.2.2 * (c ^ 2 - 1)) * hcol

end DefectTQFT.FrobeniusNetwork

namespace FieldTheoryResults.Orbifold

open Autonomous
open TangleB.RibbonCat (signedObj)
open DefectTQFT.FrobeniusNetwork

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  [BraidedCategory V] [Preadditive V] [MonoidalPreadditive V] {θ : 𝟭 V ≅ 𝟭 V}
  {hθ : TensorCat.IsRibbon θ} {X Y A B : Boundary V} {T : Diagram X Y} {E : Diagram A B}
  {a b : ℝ} {W : Finset (ℝ × ℝ)} {L : Set ℝ}

open Classical in
/-- **The value of a piece that is a front picture**, with the windows, the levels and the
conditions stated in the heights of the diagram. -/
theorem planarValue_piece_of_hasSlabValue (h : IsPiece T E a b) (hab : a < b)
    (hT : T.IsFrontPicture) (hX : X.IsCentred) (hY : Y.IsCentred) (hfront : T.IsFramedToViewer)
    (hdouble : ∀ r r', ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
      (E.strand r s).2.2 ∈ Icc a b → (E.strand r s).2 = (E.strand r' s').2 → (r, s) ≠ (r', s') →
        ∃ w ∈ W, (E.strand r s).2.2 ∈ Ioo w.1 w.2)
    (hL : L.Finite) (hLab : L ⊆ Ioo a b) (hLW : ∀ z ∈ L, ∀ w ∈ W, z ∉ Icc w.1 w.2)
    (hreg : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (E.strand r s).2.2 ∈ L → (deriv (E.strand r) s).2.2 ≠ 0)
    (hcoupon : ∀ c, ∀ q ∈ unitSquare, (E.plaque c q).2.2 ∉ L) {P Q : T.Row}
    (hP : P.height = 0) (hQ : Q.height = 1)
    {f : listObj signedObj P.word ⟶ listObj signedObj Q.word}
    (hf : HasSlabValue hθ T (W.image fun w => ((w.1 - a) / (b - a), (w.2 - a) / (b - a)))
      ((fun z => (z - a) / (b - a)) '' L) P Q f)
    (e : X.colWord = P.word) (e' : Q.word = Y.colWord) :
    planarValue hθ T hX hY = (castIso signedObj e).hom ≫ f ≫ (castIso signedObj e').hom := by
  have hd := sub_pos.2 hab
  have hz : ∀ {z z' : ℝ}, (z - a) / (b - a) = (z' - a) / (b - a) → z = z' := fun h => by
    simpa [div_left_inj' hd.ne'] using h
  refine planarValue_eq_of_hasSlabValue hT hX hY hfront (fun r r' s hs s' hs' e₂ hne => ?_)
    (hL.image _) ?_ ?_ ?_ ?_ hP hQ hf e e'
  · obtain ⟨p, t, ht, hm, ep, -⟩ := h.exists_point r hs
    obtain ⟨p', t', ht', -, ep', -⟩ := h.exists_point r' hs'
    rw [ep, ep'] at e₂
    obtain ⟨w, hw, h₁, h₂⟩ := hdouble p p' t ht t' ht' hm
      (scaleTrace_injective hab e₂) fun e₀ => hne (by
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj e₀
        obtain ⟨rfl, rfl | ⟨hc, -⟩⟩ := T.strand_injective r r' s s' hs hs' (ep.trans ep'.symm)
        · rfl
        · simp [hT.annular] at hc)
    refine ⟨_, Finset.mem_image_of_mem _ hw, ?_⟩
    rw [ep]
    exact ⟨div_lt_div_of_pos_right (by linarith) hd, div_lt_div_of_pos_right (by linarith) hd⟩
  · rintro _ ⟨z, hz', rfl⟩
    obtain ⟨h₁, h₂⟩ := hLab hz'
    exact ⟨div_pos (by linarith) hd, (div_lt_one hd).2 (by linarith)⟩
  · rintro _ ⟨z, hz', rfl⟩ w hw ⟨h₁, h₂⟩
    obtain ⟨w₀, hw₀, rfl⟩ := Finset.mem_image.1 hw
    rw [div_le_div_iff_of_pos_right hd] at h₁ h₂
    exact hLW z hz' w₀ hw₀ ⟨by linarith, by linarith⟩
  · rintro r s hs ⟨z, hz', ez⟩ h0
    obtain ⟨r', s', hs', -, er, h0'⟩ := h.exists_horizontal hab r hs h0
    rw [er] at ez
    exact hreg r' s' hs' (hz ez ▸ hz') h0'
  · rintro c q hq ⟨z, hz', ez⟩
    obtain ⟨c', -, hp, -⟩ := h.exists_coupon c
    rw [hp q hq] at ez
    exact hcoupon c' q hq (hz ez ▸ hz')

end FieldTheoryResults.Orbifold

end
