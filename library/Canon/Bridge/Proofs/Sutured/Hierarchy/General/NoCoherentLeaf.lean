import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Base.EdgeTopology
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Normal.BandedRim
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.Leaf

/-!
# A banded sheet has no coherent leaf

A leaf is coherent when the sheet is seen along all of its rim from the side that the part of the
edge it lies in prescribes. In the band about any suture a banded map climbs with the suture
function, so such a leaf cannot come down to a point of least suture function there. Hence it stays
off the bands, where a banded map has nothing left to clear.

No tautness, simple connectedness or filled suture is used.

## Main definitions

* `Canon.Sutured.Piece.HasNoCoherentLeaf`

## Main results

* `Canon.Sutured.Piece.IsBanded.hasNoCoherentLeaf`
-/

noncomputable section

open Set Metric Function Filter Topology
open scoped Manifold ContDiff Real

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- No leaf of either part of the edge meets all of its rim from the coherent side. -/
def HasNoCoherentLeaf (P : Piece N) (φ : N → ℂ) : Prop :=
  ∀ a : ℝ, a = 1 ∨ a = -1 → ∀ L, P.IsLeaf φ L → (∀ y ∈ L, 0 ≤ a * P.sign y) →
    ¬ ∀ p ∈ P.rim φ ∩ closure L, ∀ᶠ y in 𝓝[L] p, a * (φ y).im < 0

variable [T2Space N] [IsManifold (𝓡 3) ∞ N]
  {P : Piece N} {δ : ℝ} {o : N → ℝ} {e : N × ℝ → N} {φ : N → ℂ}

/-- A banded sheet has no coherent leaf. -/
theorem IsBanded.hasNoCoherentLeaf (h : P.IsBanded δ o e φ) (hφ : P.IsSheet φ) :
    P.HasNoCoherentLeaf φ := by
  intro a ha L hL hside hco
  have hδ := h.pos
  obtain ⟨x₀, hcomp, hdisj, hne⟩ := hL
  set R := {y | y ∈ P.edge ∧ 0 ≤ a * P.sign y}
  have hLR : L ⊆ R := by
    rcases hcomp with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;>
      exact fun y hy => ⟨(connectedComponentIn_subset _ _ hy).1.1, hside y hy⟩
  have hRc : closure L ⊆ R := closure_minimal hLR
    ((isClosed_eq P.continuous_height continuous_const).inter
      (isClosed_le continuous_const (continuous_const.mul P.continuous_sign)))
  have hpos : ∀ y ∈ closure L, 0 < a * P.sign y := fun y hy => (hRc hy).2.lt_of_ne fun h0 =>
    disjoint_left.1 hdisj hy ⟨(hRc hy).1, (mul_eq_zero.1 h0.symm).resolve_left
      (by rcases ha with rfl | rfl <;> norm_num)⟩
  have habs : ∀ y ∈ closure L, |P.sign y| = a * P.sign y := fun y hy => by
    rcases ha with rfl | rfl
    · rw [one_mul, abs_of_pos (by linarith [hpos y hy])]
    · rw [neg_one_mul, abs_of_neg (by linarith [hpos y hy])]
  obtain ⟨hx₀, hLe⟩ : x₀ ∈ R \ P.rim φ ∧ L = connectedComponentIn (R \ P.rim φ) x₀ := by
    rcases hcomp with ⟨hx, hL'⟩ | ⟨hx, hL'⟩
    all_goals
      have hxL : x₀ ∈ L := hL' ▸ mem_connectedComponentIn hx
      have hxs := hpos x₀ (subset_closure hxL)
      have hx2 := hx.1.2
      rcases ha with rfl | rfl
    · rw [show R = P.rPlus by simp [R, rPlus, edge]]
      exact ⟨hx, hL'⟩
    · linarith
    · linarith
    · rw [show R = P.rMinus by simp [R, rMinus, edge]]
      exact ⟨hx, hL'⟩
  have hLsub : L ⊆ R \ P.rim φ := hLe ▸ connectedComponentIn_subset _ _
  have hgrow : ∀ {S : Set N}, IsPreconnected S → ∀ {z}, z ∈ S → z ∈ L → S ⊆ R \ P.rim φ → S ⊆ L :=
    fun {S} hS {z} hzS hzL hSR => by
      rw [hLe, connectedComponentIn_eq (hLe ▸ hzL : z ∈ connectedComponentIn (R \ P.rim φ) x₀)]
      exact hS.subset_connectedComponentIn hzS hSR
  -- off the rim the leaf is closed, and it is open in the edge
  have hclosed : ∀ q ∈ closure L, q ∉ P.rim φ → q ∈ L := fun q hq hqr => by
    have hx₀L : x₀ ∈ L := hLe ▸ mem_connectedComponentIn hx₀
    exact hgrow ((hLe ▸ isPreconnected_connectedComponentIn : IsPreconnected L).subset_closure
      (subset_insert _ _) (insert_subset hq subset_closure)) (mem_insert_of_mem _ hx₀L) hx₀L
      (insert_subset ⟨hRc hq, hqr⟩ hLsub) (mem_insert _ _)
  have hopen : ∀ q ∈ L, ∀ᶠ y in 𝓝[P.edge] q, y ∈ L := fun q hq => by
    have := P.hasPlaneCharts_edge.locallyPathConnectedSpace
    set q' : P.edge := ⟨q, (hLsub hq).1.1⟩
    set F : Set P.edge := Subtype.val ⁻¹' (R \ P.rim φ)
    have hF : F ∈ 𝓝 q' := by
      refine mem_of_superset ((((isOpen_lt continuous_const (continuous_const.mul
        P.continuous_sign)).inter (isOpen_compl_singleton.preimage hφ.contMDiff.continuous)
          ).preimage continuous_subtype_val).mem_nhds
            ⟨hpos q (subset_closure hq), fun h1 => (hLsub hq).2 ⟨q'.2, h1⟩⟩) ?_
      exact fun y hy => ⟨⟨y.2, le_of_lt hy.1⟩, fun hr => hy.2 hr.2⟩
    have hsub : Subtype.val '' connectedComponentIn F q' ⊆ L :=
      hgrow (isPreconnected_connectedComponentIn.image _ continuous_subtype_val.continuousOn)
        ⟨q', mem_connectedComponentIn (mem_of_mem_nhds hF), rfl⟩ hq
        (image_subset_iff.2 (connectedComponentIn_subset _ _))
    refine mem_of_superset ?_ hsub
    rw [show 𝓝[P.edge] q = map Subtype.val (𝓝 q') from (map_nhds_subtype_val q').symm]
    exact image_mem_map (connectedComponentIn_mem_nhds hF)
  -- the leaf stays off the bands
  have hfar : ∀ y ∈ closure L, δ / 2 < |P.sign y| := by
    intro y hy
    by_contra! hys
    set B := {z | z ∈ P.edge ∧ |P.sign z| ≤ δ}
    have hB : IsCompact B :=
      P.isCompact_edge.inter_right (isClosed_le P.continuous_sign.abs continuous_const)
    obtain ⟨q, ⟨hqL, hqB⟩, hmin⟩ := (hB.inter_left isClosed_closure).exists_isMinOn
      (f := fun z => a * P.sign z) ⟨y, hy, (hRc hy).1, by linarith⟩
      (continuous_const.mul P.continuous_sign).continuousOn
    have hmin : ∀ z ∈ closure L, z ∈ B → a * P.sign q ≤ a * P.sign z := fun z hz hzB =>
      isMinOn_iff.1 hmin z ⟨hz, hzB⟩
    obtain ⟨w, hw, hqe⟩ := h.chart.exists_eq hqB.1 hqB.2
    set t₀ := P.sign q
    have ht₀ : |t₀| < δ := by
      have := hmin y hy ⟨(hRc hy).1, by linarith⟩
      rw [← habs q hqL, ← habs y hy] at this
      linarith
    have hI : Icc (-δ) δ ∈ 𝓝 t₀ := Icc_mem_nhds (abs_lt.1 ht₀).1 (abs_lt.1 ht₀).2
    have hm0 : 0 < a * t₀ := hpos q hqL
    obtain ⟨v, hv, hvL⟩ : ∃ v ∈ P.sutures, e (v, t₀) ∈ L := by
      by_cases hqr : q ∈ P.rim φ
      swap
      · exact ⟨w, hw, hqe ▸ hclosed q hqL hqr⟩
      obtain ⟨U, hUc, hUm, -, -, -, -, hUe⟩ := h.band w hw
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem hI
        ((hUc.continuousAt hI).preimage_mem_nhds (Metric.ball_mem_nhds (U t₀)
          (show (0 : ℝ) < 1 / 4 by norm_num))))
      have hnb := h.chart.image_mem_nhdsWithin_edge hw ht₀ (Metric.ball_mem_nhds t₀ hr)
      rw [← hqe] at hnb
      have : (𝓝[L] q).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hqL
      obtain ⟨z, hzL, hzS, hzim⟩ := ((eventually_mem_nhdsWithin (a := q) (s := L)).and
        ((show ∀ᶠ z in 𝓝[L] q,
          z ∈ e '' connectedComponentIn P.sutures w ×ˢ (Metric.ball t₀ r ∩ Icc (-δ) δ) from
          nhdsWithin_mono q (fun z hz => (hLsub hz).1.1) hnb).and (hco q ⟨hqr, hqL⟩))).exists
      obtain ⟨⟨v, t⟩, ⟨hvw, htball, htI⟩, rfl⟩ := hzS
      have hv := connectedComponentIn_subset _ _ hvw
      have hst : P.sign (e (v, t)) = t := h.chart.sign v hv t htI
      have hle : a * t₀ ≤ a * t := by
        have := hmin _ (subset_closure hzL) ⟨h.chart.mem_edge hv htI, by
          rw [hst]; exact abs_le.2 htI⟩
        rwa [hst] at this
      have hseg : uIcc t₀ t ⊆ Metric.ball t₀ r :=
        (convex_ball t₀ r).ordConnected.uIcc_subset (Metric.mem_ball_self hr) htball
      have hsegI : uIcc t₀ t ⊆ Icc (-δ) δ := fun u hu => (hball (hseg hu)).1
      refine ⟨v, hv, hgrow (h.chart.isPreconnected_image (singleton_subset_iff.2 hv) hsegI
        isPreconnected_singleton isPreconnected_uIcc)
        (mem_image_of_mem e (mk_mem_prod rfl right_mem_uIcc)) hzL ?_
        (mem_image_of_mem e (mk_mem_prod rfl left_mem_uIcc))⟩
      rintro _ ⟨⟨v', u⟩, ⟨hv', hu⟩, rfl⟩
      obtain rfl : v' = v := hv'
      have hbetween : a * t₀ ≤ a * u ∧ a * u ≤ a * t := by
        rcases ha with rfl | rfl
        · rw [uIcc_of_le (by linarith)] at hu
          constructor <;> linarith [hu.1, hu.2]
        · rw [uIcc_of_ge (by linarith)] at hu
          constructor <;> linarith [hu.1, hu.2]
      refine ⟨⟨h.chart.mem_edge hv (hsegI hu), ?_⟩, fun hru => ?_⟩
      · rw [h.chart.sign _ hv u (hsegI hu)]
        linarith
      have hφz : φ (e (v', t)) = (Circle.exp (2 * π * (U t - U u)) : ℂ) := by
        have h1 := hru.2
        rw [hUe v' hvw u (hsegI hu)] at h1
        rw [hUe v' hvw t htI, show 2 * π * U t = 2 * π * U u + 2 * π * (U t - U u) by ring,
          Circle.exp_add, Circle.coe_mul, ← mul_assoc, h1, one_mul]
      rw [hφz, Circle.coe_exp, Complex.exp_ofReal_mul_I_im] at hzim
      have hd : |U t - U u| ≤ 1 / 2 := by
        have hd1 : |U t - U t₀| < 1 / 4 := (hball htball).2
        have hd2 : |U u - U t₀| < 1 / 4 := (hball (hseg hu)).2
        linarith [abs_sub_le (U t) (U t₀) (U u), abs_sub_comm (U t₀) (U u)]
      have hπ := Real.pi_pos
      rcases ha with rfl | rfl
      · have h0 : 0 ≤ U t - U u := sub_nonneg.2 (hUm (hsegI hu) htI (by linarith [hbetween.2]))
        linarith [Real.sin_nonneg_of_nonneg_of_le_pi (by positivity : 0 ≤ 2 * π * (U t - U u))
          (by nlinarith [abs_le.1 hd])]
      · have h0 : U t - U u ≤ 0 := sub_nonpos.2 (hUm htI (hsegI hu) (by linarith [hbetween.2]))
        linarith [Real.sin_nonpos_of_nonpos_of_neg_pi_le
          (mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 2 * π) h0)
          (by nlinarith [abs_le.1 hd])]
    -- below that point on its fibre there are points of the leaf with smaller suture function
    have hfib : Tendsto (fun u => e (v, u)) (𝓝 t₀) (𝓝[P.edge] e (v, t₀)) :=
      tendsto_nhdsWithin_iff.2 ⟨((h.chart.continuousOn.comp
          (continuousOn_const.prodMk continuousOn_id) fun u hu => mk_mem_prod hv hu).continuousAt
            hI).tendsto,
        eventually_of_mem hI fun u hu => h.chart.mem_edge hv hu⟩
    have hdown : Tendsto (fun η => t₀ - a * η) (𝓝[>] 0) (𝓝 t₀) := by
      have : Continuous fun η => t₀ - a * η := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨η, hηL, hηI, hη⟩ := ((hdown.eventually (hfib.eventually (hopen _ hvL))).and
      ((hdown.eventually_mem hI).and self_mem_nhdsWithin)).exists
    have := hmin _ (subset_closure hηL) ⟨h.chart.mem_edge hv hηI, by
      rw [h.chart.sign v hv _ hηI]; exact abs_le.2 hηI⟩
    rw [h.chart.sign v hv _ hηI] at this
    rcases ha with rfl | rfl <;> linarith
  -- so it is a part that the banded map has cleared
  set X := {y | y ∈ P.edge ∧ δ / 4 ≤ |P.sign y|}
  have hLX : L ⊆ X := fun y hy =>
    ⟨(hLsub hy).1.1, by linarith [hfar y (subset_closure hy)]⟩
  have hF : closure L \ L = P.rim φ ∩ closure L := Set.ext fun y =>
    ⟨fun hy => ⟨by_contra fun hr => hy.2 (hclosed y hy.1 hr), hy.1⟩,
      fun hy => ⟨hy.2, fun hyL => (hLsub hyL).2 hy.1⟩⟩
  refine h.cleared L hLX (-a) (fun x hx => nhdsWithin_mono x (fun y hy => hy.1) (hopen x hx))
    (hF ▸ hne.imp fun y hy => ⟨hy.2, hy.1⟩) (fun x hx => hfar x hx.1) fun x hx => ?_
  rw [hF] at hx
  refine ⟨hx.1.2, ?_⟩
  obtain ⟨W, hW, hxW, hWR, -, hhalf⟩ := hφ.exists_halves hx.1
    ((isOpen_lt continuous_const (continuous_const.mul P.continuous_sign)).mem_nhds
      (hpos x hx.2))
  obtain ⟨O, hO, hxO, hOim⟩ := eventually_nhdsWithin_iff.1 (hco x hx) |>.exists_mem.imp
    fun O hO => (⟨hO.1, mem_of_mem_nhds hO.1, hO.2⟩ :
      O ∈ 𝓝 x ∧ x ∈ O ∧ ∀ y ∈ O, y ∈ L → a * (φ y).im < 0)
  obtain ⟨u, ⟨huW, huO⟩, huL⟩ := mem_closure_iff_nhds.1 hx.2 _ (inter_mem (hW.mem_nhds hxW) hO)
  set S := {y | y ∈ W ∧ y ∈ P.edge ∧ 0 < -a * (φ y).im}
  have hSL : S ⊆ L := by
    refine hgrow (hhalf (-a) (by rcases ha with rfl | rfl <;> norm_num)).1
      ⟨huW, (hLsub huL).1.1, by linarith [hOim u huO huL]⟩ huL fun y hy => ?_
    refine ⟨⟨hy.2.1, le_of_lt (hWR hy.1)⟩, fun hr => ?_⟩
    have h1 := hy.2.2
    rw [hr.2, Complex.one_im, mul_zero] at h1
    exact h1.false
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (inter_mem (hW.mem_nhds hxW) hO)]
    with y hyX hy
  exact ⟨fun hyL => by linarith [hOim y hy.2 hyL], fun hy' => hSL ⟨hy.1, hyX.1, hy'⟩⟩

end Canon.Sutured.Piece

end
