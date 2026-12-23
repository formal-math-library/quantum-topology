/-
Planar networks whose rectangles have disjoint height spans.
-/
import Canon.Lemmas.DefectTQFT.FRS.Slicing.Morse
import Canon.Lemmas.RibbonGraph.Surface.BoxSqueeze

/-!
# Separating the rectangles

Each rectangle of a planar network in general position is squeezed vertically, inside a small
rectangle around it, onto a thin one at a chosen height. So the height spans of the rectangles
become disjoint and free of horizontal points, while no horizontal point is made or moved.

## Main definitions

* `RibbonGraphB.PlanarCurves.span`: the heights of a rectangle.
* `RibbonGraphB.PlanarCurves.IsSeparated`: the conditions.

## Main results

* `DefectTQFT.FrobeniusNetwork.exists_isSeparated`: they can be met.
-/

universe v u

open CategoryTheory MonoidalCategory Set RibbonGraphB Filter
open scoped ContDiff Topology

noncomputable section

namespace RibbonGraphB

/-- How far a point is outside the rectangle `[l, r] × [b, t]` enlarged by `δ`. -/
def boxExcess (l r b t δ : ℝ) (p : ℝ × ℝ) : ℝ :=
  max (max (l - δ - p.1) (p.1 - r - δ)) (max (b - δ - p.2) (p.2 - t - δ))

theorem boxExcess_nonpos_iff {l r b t δ : ℝ} {p : ℝ × ℝ} :
    boxExcess l r b t δ p ≤ 0 ↔ p ∈ Icc (l - δ) (r + δ) ×ˢ Icc (b - δ) (t + δ) := by
  simp only [boxExcess, max_le_iff, mem_prod, mem_Icc]
  constructor <;> rintro ⟨⟨h1, h2⟩, h3, h4⟩ <;> exact ⟨⟨by linarith, by linarith⟩, by linarith,
    by linarith⟩

@[fun_prop]
theorem continuous_boxExcess (l r b t : ℝ) :
    Continuous fun x : ℝ × ℝ × ℝ => boxExcess l r b t x.1 x.2 := by
  unfold boxExcess
  fun_prop

/-- A compact set outside a rectangle misses the slightly enlarged ones. -/
theorem eventually_notMem_box {K : Set (ℝ × ℝ)} (hK : IsCompact K) {l r b t : ℝ}
    (hd : ∀ p ∈ K, p ∉ Icc l r ×ˢ Icc b t) :
    ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ p ∈ K, p ∉ Icc (l - δ) (r + δ) ×ˢ Icc (b - δ) (t + δ) := by
  refine hK.eventually_forall_of_forall_eventually fun p hp => ?_
  have h : 0 < boxExcess l r b t 0 p := not_le.1 fun h => hd p hp (by
    simpa using boxExcess_nonpos_iff.1 h)
  filter_upwards [(continuous_boxExcess l r b t).continuousAt.eventually (lt_mem_nhds
    (show 0 < boxExcess l r b t ((0 : ℝ), p).1 ((0 : ℝ), p).2 from h))] with z hz hm
  exact (boxExcess_nonpos_iff.2 hm).not_gt hz

/-- The plateau is zero outside the open widened interval. -/
theorem plateau_eq_zero_of_notMem {δ a b x : ℝ} (hδ : 0 < δ) (hx : x ∉ Ioo (a - δ) (b + δ)) :
    plateau δ a b x = 0 :=
  plateau_eq_zero hδ ((not_and_or.1 hx).imp not_lt.1 not_lt.1)

/-- A decreasing affine displacement that changes sign on the plateau, cut off by it, stretches by
more than its slope. -/
theorem slope_le_deriv_mul_plateau {δ a b k C x : ℝ} (hδ : 0 < δ) (hk : k ≤ 0)
    (ha : 0 < C + k * (a - a)) (hb : C + k * (b - a) < 0) :
    k ≤ deriv (fun x => (C + k * (x - a)) * plateau δ a b x) x := by
  have hlin : HasDerivAt (fun x => C + k * (x - a)) k x := by
    simpa using (((hasDerivAt_id x).sub_const a).const_mul k).const_add C
  rw [(hlin.fun_mul ((contDiff_plateau δ a b).differentiable (by simp) x).hasDerivAt).deriv]
  have hC : 0 < C := by simpa using ha
  have hk' : k < 0 := by
    rcases hk.eq_or_lt with rfl | h
    · linarith [zero_mul (b - a)]
    · exact h
  have hc : C + k * (x - a) = k * (x - (a - C / k)) := by
    linear_combination -(mul_div_cancel₀ C hk'.ne)
  have hac : a ≤ a - C / k := by linarith [div_neg_of_pos_of_neg hC hk']
  have hcb : a - C / k ≤ b := by
    nlinarith [mul_div_cancel₀ C hk'.ne]
  have h0 := plateau_nonneg δ a b x
  have h1 := plateau_le_one δ a b x
  have hkey : 0 ≤ (C + k * (x - a)) * deriv (plateau δ a b) x := by
    rw [hc, mul_assoc]
    exact mul_nonneg_of_nonpos_of_nonpos hk (sub_mul_deriv_plateau_nonpos hδ hac hcb)
  nlinarith

/-- Finitely many infinite sets of numbers have distinct representatives. -/
theorem exists_injective_mem : ∀ {n : ℕ} (S : Fin n → Set ℝ), (∀ i, (S i).Infinite) →
    ∃ m : Fin n → ℝ, Function.Injective m ∧ ∀ i, m i ∈ S i
  | 0, _, _ => ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | n + 1, S, hS => by
    obtain ⟨m, hm, hmem⟩ := exists_injective_mem (fun i => S i.succ) fun i => hS i.succ
    obtain ⟨x, hx, hxm⟩ := (hS 0).exists_notMem_finset (Finset.univ.image m)
    refine ⟨Fin.cons x m, Fin.cons_injective_iff.2 ⟨?_, hm⟩, Fin.cases hx fun i => ?_⟩
    · rintro ⟨i, rfl⟩
      exact hxm (Finset.mem_image_of_mem m (Finset.mem_univ i))
    · simpa using hmem i

namespace PlanarCurves

variable {G : RibbonGraphB}

/-- The heights of a rectangle. -/
def span (P : PlanarCurves G) (c : Fin G.coupons) : Set ℝ :=
  Icc (P.low c) (P.low c + P.high c)

/-- General position: nondegenerate horizontal points at distinct heights, outside the disjoint
spans of the rectangles. -/
structure IsSeparated (P : PlanarCurves G) : Prop where
  isMorse : P.IsMorse
  injOn : InjOn (fun x => P.height x.1 x.2) P.horizontals
  notMem_span : ∀ x ∈ P.horizontals, ∀ c, P.height x.1 x.2 ∉ P.span c
  disjoint_span : ∀ c c', c ≠ c' → Disjoint (P.span c) (P.span c')

end PlanarCurves

end RibbonGraphB

namespace DefectTQFT.FrobeniusNetwork

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {X Y : Boundary C} {hθ : TensorCat.IsRibbon θ} {hX : X.IsCentred} {hY : Y.IsCentred}
  {D : Diagram X Y} {P : PlanarCurves D.graph}

/-- **Rectangles with disjoint spans.** -/
theorem exists_isSeparated (h₀ : IsRedrawing hθ hX hY D P) :
    ∃ P', IsRedrawing hθ hX hY D P' ∧ P.IsVerticalMove P' ∧ P'.IsSeparated := by
  classical
  obtain ⟨Q, hQ, hPQ, hm, hinj⟩ := exists_isMorse h₀
  have hG := hQ.isGood
  choose l r hlr hsq using hQ.square_eq
  have hfin := hG.finite_horizontals hm
  set V := (fun x => Q.height x.1 x.2) '' Q.horizontals
  have hVfin : V.Finite := hfin.image _
  have hrect : ∀ c, Icc (l c) (r c) ×ˢ Icc (Q.low c) (Q.low c + Q.high c) =
      Q.square c '' unitSquare := by
    intro c
    have hh := hG.high_pos c
    have hw := sub_pos.2 (hlr c)
    refine Subset.antisymm (fun p hp => ?_) (image_subset_iff.2 fun q hq => ?_)
    · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
      refine ⟨((p.1 - l c) / (r c - l c), (p.2 - Q.low c) / Q.high c),
        ⟨⟨div_nonneg (by linarith) hw.le, (div_le_one hw).2 (by linarith)⟩,
          div_nonneg (by linarith) hh.le, (div_le_one hh).2 (by linarith)⟩, ?_⟩
      rw [hsq]
      refine Prod.ext ?_ ?_ <;> field_simp <;> ring
    · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hq
      simp only [mem_preimage, hsq, mem_prod, mem_Icc]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith
  have hclosed : ∀ c, IsCompact (Q.square c '' unitSquare) := fun c => by
    rw [← hrect]
    exact isCompact_Icc.prod isCompact_Icc
  -- the size of the enlarged rectangles
  have hsmall : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ c,
      (0 < l c - δ ∧ r c + δ < 1 ∧ 0 < Q.low c - δ ∧ Q.low c + Q.high c + δ < 1) ∧
      (∀ d, d ≠ c → ∀ p ∈ Icc (l d - δ) (r d + δ) ×ˢ Icc (Q.low d - δ) (Q.low d + Q.high d + δ),
        p ∉ Icc (l c - δ) (r c + δ) ×ˢ Icc (Q.low c - δ) (Q.low c + Q.high c + δ)) ∧
      ∀ i, ∀ s ∈ Icc (0 : ℝ) 1,
        Q.curve i s ∈ Icc (l c - δ) (r c + δ) ×ˢ Icc (Q.low c - δ) (Q.low c + Q.high c + δ) →
          (Q.curve i s).1 ∈ Ioo (l c) (r c) ∧ deriv (Q.height i) s ≠ 0 := by
    refine eventually_all.2 fun c => ?_
    have hin : ∀ q ∈ unitSquare, Q.square c q ∈ openSquare := hG.square_mem c
    obtain ⟨h00, h00'⟩ := hin (0, 0) (by simp [unitSquare])
    obtain ⟨h11, h11'⟩ := hin (1, 1) (by simp [unitSquare])
    simp only [hsq, mul_zero, add_zero, mul_one, add_sub_cancel, mem_Ioo] at h00 h00' h11 h11'
    refine (Eventually.and ?_ ?_).and ((eventually_all.2 fun d => ?_).and
      (eventually_all.2 fun i => ?_))
    · exact (continuous_const.sub continuous_id).continuousAt.eventually
        (lt_mem_nhds (show 0 < l c - 0 by linarith))
    · refine (((continuous_const (y := r c)).add continuous_id).continuousAt.eventually
        (gt_mem_nhds (show r c + 0 < 1 by linarith))).and
        ((((continuous_const (y := Q.low c)).sub continuous_id).continuousAt.eventually
        (lt_mem_nhds (show 0 < Q.low c - 0 by linarith))).and
        (((continuous_const (y := Q.low c + Q.high c)).add continuous_id).continuousAt.eventually
        (gt_mem_nhds (show Q.low c + Q.high c + 0 < 1 by linarith))))
    · refine eventually_imp_distrib_left.2 fun hd => ?_
      obtain ⟨ρ, hρ, hdisj⟩ := (disjoint_left.2 fun p hp hp' => by
        obtain ⟨q, hq, e⟩ := hp
        obtain ⟨q', hq', e'⟩ := hp'
        exact hd (hG.square_injective d c q hq q' hq' (e.trans e'.symm)) :
        Disjoint (Q.square d '' unitSquare) (Q.square c '' unitSquare)).exists_cthickenings
          (hclosed d) (hclosed c).isClosed
      have hnear : ∀ δ ∈ Icc (0 : ℝ) ρ, ∀ c,
          Icc (l c - δ) (r c + δ) ×ˢ Icc (Q.low c - δ) (Q.low c + Q.high c + δ) ⊆
            Metric.cthickening ρ (Q.square c '' unitSquare) := by
        intro δ hδ c p hp
        obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
        have hh := hG.high_pos c
        refine Metric.mem_cthickening_of_dist_le p
          (max (l c) (min p.1 (r c)), max (Q.low c) (min p.2 (Q.low c + Q.high c))) _ _ ?_ ?_
        · rw [← hrect]
          exact ⟨⟨le_max_left _ _, max_le (hlr c).le (min_le_right _ _)⟩, le_max_left _ _,
            max_le (by linarith) (min_le_right _ _)⟩
        · have := hδ.2
          have := hlr c
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
          refine max_le ?_ ?_ <;> rw [abs_le] <;>
            constructor <;> simp only [max_def, min_def] <;> split_ifs <;> linarith
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hρ] with δ hδ p hp hp'
      have hb : |δ| < ρ := by simpa using hδ
      rcases le_or_gt 0 δ with h0 | h0
      · exact disjoint_left.1 hdisj (hnear δ ⟨h0, (abs_lt.1 hb).2.le⟩ d hp)
          (hnear δ ⟨h0, (abs_lt.1 hb).2.le⟩ c hp')
      · refine disjoint_left.1 hdisj (hnear 0 ⟨le_rfl, hρ.le⟩ d (a := p) ?_)
          (hnear 0 ⟨le_rfl, hρ.le⟩ c (a := p) ?_)
        · exact ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, by linarith [hp.2.1],
            by linarith [hp.2.2]⟩
        · exact ⟨⟨by linarith [hp'.1.1], by linarith [hp'.1.2]⟩, by linarith [hp'.2.1],
            by linarith [hp'.2.2]⟩
    · have hK : IsCompact (Q.curve i '' (Icc 0 1 ∩
          ({s | (Q.curve i s).1 ∈ Ioo (l c) (r c)} ∩ {s | deriv (Q.height i) s ≠ 0})ᶜ)) :=
        (isCompact_Icc.inter_right
          (((isOpen_Ioo.preimage (hG.contDiff i).continuous.fst).inter
            (isOpen_ne.preimage ((hG.contDiff_height i).continuous_deriv (by simp)))
            ).isClosed_compl)).image (hG.contDiff i).continuous
      have hout : ∀ p ∈ Q.curve i '' (Icc 0 1 ∩
          ({s | (Q.curve i s).1 ∈ Ioo (l c) (r c)} ∩ {s | deriv (Q.height i) s ≠ 0})ᶜ),
          p ∉ Icc (l c) (r c) ×ˢ Icc (Q.low c) (Q.low c + Q.high c) := by
        rintro _ ⟨s, ⟨hs, hbad⟩, rfl⟩ hp
        rw [hrect] at hp
        obtain ⟨q, hq, e⟩ := hp
        obtain ⟨ee, top, hleg, rfl, -⟩ := hG.avoids i c s hs q hq e.symm
        refine hbad ⟨?_, hG.deriv_height_level_ne i ee⟩
        obtain ⟨xs, -, hx01, h3⟩ := hG.attached c top
        obtain ⟨j, hj⟩ := List.mem_iff_get.1 hleg
        have h4 := List.forall₂_iff_get.1 h3
        have h5 := (h4.2 j.1 j.2 (h4.1 ▸ j.2)).1
        simp only [Fin.eta, hj] at h5
        obtain ⟨h6, h7⟩ := hx01 _ (List.get_mem xs ⟨j.1, h4.1 ▸ j.2⟩)
        rw [mem_ofPred_eq, h5, hsq]
        constructor <;> nlinarith [hlr c]
      filter_upwards [eventually_notMem_box hK hout] with δ hδ s hs hp
      by_contra hbad
      exact hδ _ (mem_image_of_mem _ ⟨hs, fun hh => hbad ⟨hh.1, hh.2⟩⟩) hp
  obtain ⟨δ, hδ, hbox⟩ :=
    ((eventually_mem_nhdsWithin : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Ioi (0 : ℝ)).and
      (hsmall.filter_mono nhdsWithin_le_nhds)).exists
  -- the new heights and the new thickness
  obtain ⟨m, hmi, hmem⟩ := exists_injective_mem
    (fun c => Ioo (Q.low c) (Q.low c + Q.high c) \ V)
    fun c => (Ioo_infinite (by linarith [hG.high_pos c])).sdiff hVfin
  have heps : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ c, (Q.low c < m c - ε ∧ m c + ε < Q.low c + Q.high c) ∧
      (∀ v ∈ V, v ∉ Icc (m c - ε) (m c + ε)) ∧ ∀ d, d ≠ c → ε + ε < |m c - m d| := by
    refine eventually_all.2 fun c => Eventually.and (Eventually.and ?_ ?_) (Eventually.and ?_ ?_)
    · exact (continuous_const.sub continuous_id).continuousAt.eventually
        (lt_mem_nhds (show Q.low c < m c - 0 by simpa using (hmem c).1.1))
    · exact (continuous_const.add continuous_id).continuousAt.eventually
        (gt_mem_nhds (show m c + 0 < Q.low c + Q.high c by simpa using (hmem c).1.2))
    · refine (eventually_all_finite hVfin).2 fun v hv => ?_
      have hne : 0 < |v - m c| := abs_pos.2 (sub_ne_zero.2 fun e => (hmem c).2 (e ▸ hv))
      filter_upwards [gt_mem_nhds hne] with ε hε hv'
      have : |v - m c| ≤ ε := abs_le.2 ⟨by linarith [hv'.1], by linarith [hv'.2]⟩
      linarith
    · refine eventually_all.2 fun d => eventually_imp_distrib_left.2 fun hd => ?_
      exact (continuous_id.add continuous_id).continuousAt.eventually
        (gt_mem_nhds (show (0 : ℝ) + 0 < |m c - m d| by
          simpa using sub_ne_zero.2 fun e => hd (hmi e).symm))
  obtain ⟨ε, hε, hthin⟩ :=
    ((eventually_mem_nhdsWithin : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Ioi (0 : ℝ)).and
      (heps.filter_mono nhdsWithin_le_nhds)).exists
  -- the displacement
  set k : Fin D.graph.coupons → ℝ := fun c => 2 * ε / Q.high c - 1 with hk
  set φ : Fin D.graph.coupons → ℝ → ℝ := fun c x =>
    (m c - ε - Q.low c + k c * (x - Q.low c)) *
      plateau δ (Q.low c) (Q.low c + Q.high c) x with hφ
  have hkh : ∀ c, k c * Q.high c = 2 * ε - Q.high c := fun c => by
    rw [hk]
    field_simp [(hG.high_pos c).ne']
  have hk0 : ∀ c, k c ≤ 0 ∧ -1 < k c := fun c => by
    have h1 := (hthin c).1
    have hh := hG.high_pos c
    constructor
    · rw [hk, sub_nonpos, div_le_one hh]
      linarith [h1.1, h1.2]
    · rw [hk, lt_sub_iff_add_lt, neg_add_cancel]
      exact div_pos (by linarith [show (0 : ℝ) < ε from hε]) hh
  have hφd : ∀ c x, -1 < deriv (φ c) x := fun c x => by
    refine (hk0 c).2.trans_le (slope_le_deriv_mul_plateau (x := x) hδ
      (hk0 c).1 ?_ ?_)
    · linarith [(hthin c).1.1, sub_self (Q.low c), mul_zero (k c)]
    · rw [add_sub_cancel_left, hkh]
      linarith [(hthin c).1.2]
  have hφc : ∀ c, ContDiff ℝ ∞ (φ c) := fun c =>
    (contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const))).mul
      (contDiff_plateau _ _ _)
  set γ : ℝ × ℝ → ℝ := fun p => ∑ c, plateau δ (l c) (r c) p.1 * φ c p.2 with hγdef
  have hγ : ContDiff ℝ ∞ γ := ContDiff.sum fun c _ =>
    ((contDiff_plateau _ _ _).comp contDiff_fst).mul ((hφc c).comp contDiff_snd)
  have hzero : ∀ c p, p ∉ Icc (l c - δ) (r c + δ) ×ˢ
      Icc (Q.low c - δ) (Q.low c + Q.high c + δ) →
      plateau δ (l c) (r c) p.1 * φ c p.2 = 0 := by
    intro c p hp
    rcases not_and_or.1 hp with h' | h'
    · rw [plateau_eq_zero_of_notMem hδ fun h => h' (Ioo_subset_Icc_self h), zero_mul]
    · simp only [hφ, plateau_eq_zero_of_notMem hδ fun h => h' (Ioo_subset_Icc_self h), mul_zero]
  have hone : ∀ c p, p ∈ Icc (l c - δ) (r c + δ) ×ˢ
      Icc (Q.low c - δ) (Q.low c + Q.high c + δ) →
      γ p = plateau δ (l c) (r c) p.1 * φ c p.2 := fun c p hp =>
    Finset.sum_eq_single c (fun d _ hd => hzero d p fun hp' => (hbox c).2.1 d hd p hp' hp) (by simp)
  have hclosedbox : IsClosed (⋃ c, Icc (l c - δ) (r c + δ) ×ˢ
      Icc (Q.low c - δ) (Q.low c + Q.high c + δ)) :=
    isClosed_iUnion_of_finite fun c => isClosed_Icc.prod isClosed_Icc
  have hsupp : Function.support γ ⊆ ⋃ c, Icc (l c - δ) (r c + δ) ×ˢ
      Icc (Q.low c - δ) (Q.low c + Q.high c + δ) := fun p hp => by
    by_contra hnot
    exact hp (Finset.sum_eq_zero fun c _ => hzero c p fun h => hnot (mem_iUnion.2 ⟨c, h⟩))
  have hts : tsupport γ ⊆ openSquare := (closure_minimal hsupp hclosedbox).trans
    (iUnion_subset fun c p hp => ⟨⟨(hbox c).1.1.trans_le hp.1.1,
      hp.1.2.trans_lt (hbox c).1.2.1⟩, (hbox c).1.2.2.1.trans_le hp.2.1,
      hp.2.2.trans_lt (hbox c).1.2.2.2⟩)
  have hc : HasCompactSupport γ := (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
    (isClosed_tsupport _) (hts.trans (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))
  have hpos : ∀ p, 0 < 1 + fderiv ℝ γ p (0, 1) := by
    intro p
    have h1 : HasDerivAt (fun t => γ (p.1, t))
        (∑ c, plateau δ (l c) (r c) p.1 * deriv (φ c) p.2) p.2 :=
      HasDerivAt.fun_sum fun c _ =>
        (((hφc c).differentiable (by simp) p.2).hasDerivAt.const_mul (plateau δ (l c) (r c) p.1))
    have h2 : HasDerivAt (fun t => γ (p.1, t)) (fderiv ℝ γ p (0, 1)) p.2 :=
      (show HasFDerivAt γ (fderiv ℝ γ p) (p.1, p.2) from
        (hγ.differentiable (by simp) p).hasFDerivAt).comp_hasDerivAt p.2
          ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2))
    rw [h2.unique h1]
    by_cases hp : ∃ c, p ∈ Icc (l c - δ) (r c + δ) ×ˢ Icc (Q.low c - δ) (Q.low c + Q.high c + δ)
    · obtain ⟨c, hc⟩ := hp
      rw [Finset.sum_eq_single c _ (by simp)]
      · have e0 := plateau_nonneg δ (l c) (r c) p.1
        have e1 := plateau_le_one δ (l c) (r c) p.1
        exact PlanarCurves.pos_add_mul one_pos (by linarith [hφd c p.2]) ⟨e0, e1⟩
      intro d _ hd
      have hout : p ∉ Icc (l d - δ) (r d + δ) ×ˢ Icc (Q.low d - δ) (Q.low d + Q.high d + δ) :=
        fun h' => (hbox c).2.1 d hd p h' hc
      rcases not_and_or.1 hout with h' | h'
      · rw [plateau_eq_zero_of_notMem hδ fun h => h' (Ioo_subset_Icc_self h), zero_mul]
      · have e : φ d =ᶠ[𝓝 p.2] fun _ => 0 := by
          filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds h'] with x hx
          simp only [hφ, plateau_eq_zero_of_notMem hδ fun h => hx (Ioo_subset_Icc_self h), mul_zero]
        rw [e.deriv_eq, deriv_const, mul_zero]
    · push Not at hp
      rw [Finset.sum_eq_zero]
      · norm_num
      intro d _
      rcases not_and_or.1 (hp d) with h' | h'
      · rw [plateau_eq_zero_of_notMem hδ fun h => h' (Ioo_subset_Icc_self h), zero_mul]
      · have e : φ d =ᶠ[𝓝 p.2] fun _ => 0 := by
          filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds h'] with x hx
          simp only [hφ, plateau_eq_zero_of_notMem hδ fun h => hx (Ioo_subset_Icc_self h), mul_zero]
        rw [e.deriv_eq, deriv_const, mul_zero]
  have hsqγ : ∀ c, ∀ q ∈ unitSquare, γ (Q.square c q) =
      m c - ε - Q.low c + (2 * ε - Q.high c) * q.2 := by
    intro c q hq
    have hmemR : Q.square c q ∈ Icc (l c) (r c) ×ˢ Icc (Q.low c) (Q.low c + Q.high c) := by
      rw [hrect]
      exact mem_image_of_mem _ hq
    rw [hone c _ ⟨⟨by linarith [hmemR.1.1, show (0 : ℝ) < δ from hδ],
      by linarith [hmemR.1.2, show (0 : ℝ) < δ from hδ]⟩,
      by linarith [hmemR.2.1, show (0 : ℝ) < δ from hδ],
      by linarith [hmemR.2.2, show (0 : ℝ) < δ from hδ]⟩, plateau_eq_one hδ hmemR.1.1 hmemR.1.2, one_mul]
    simp only [hφ, plateau_eq_one hδ hmemR.2.1 hmemR.2.2, mul_one]
    rw [hsq]
    linear_combination q.2 * hkh c
  have hpush : Q.IsPush fun p => (0, γ p) :=
    { contDiff := contDiff_const.prodMk hγ
      tsupport_subset := (show tsupport (fun p => ((0 : ℝ), γ p)) ⊆ tsupport γ from
        closure_mono fun p hp hγp => hp (by simp [hγp])).trans hts
      bijective := fun u hu => (vertical_push hγ hc hpos u hu).1
      regular := fun u hu => (vertical_push hγ hc hpos u hu).2
      square := fun c q hq => by
        simp only [hsqγ c q hq, hsqγ c (0, 0) (by simp [unitSquare]),
          hsqγ c (0, 1) (by simp [unitSquare])]
        exact Prod.ext rfl (by ring)
      high_pos := fun c => by
        simp only [hsqγ c (0, 0) (by simp [unitSquare]), hsqγ c (0, 1) (by simp [unitSquare])]
        linarith [show (0 : ℝ) < ε from hε] }
  -- the height changes with a positive factor
  have hfac : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1,
      (∃ κ > (0 : ℝ), deriv ((Q.push fun p => (0, γ p)).height i) s = κ * deriv (Q.height i) s) ∧
      (deriv ((Q.push fun p => (0, γ p)).height i) s = 0 →
        (Q.push fun p => (0, γ p)).height i =ᶠ[𝓝 s] Q.height i) := by
    intro i s hs
    by_cases hp : ∃ c, Q.curve i s ∈
        Icc (l c - δ) (r c + δ) ×ˢ Icc (Q.low c - δ) (Q.low c + Q.high c + δ)
    · obtain ⟨c, hc'⟩ := hp
      obtain ⟨hy, hne⟩ := (hbox c).2.2 i s hs hc'
      have hev : (Q.push fun p => (0, γ p)).height i =ᶠ[𝓝 s]
          fun u => Q.height i u + φ c (Q.height i u) := by
        have hstrip : ∀ᶠ u in 𝓝 s, (Q.curve i u).1 ∈ Ioo (l c) (r c) ∧ ∀ d, d ≠ c →
            Q.curve i u ∉ Icc (l d - δ) (r d + δ) ×ˢ
              Icc (Q.low d - δ) (Q.low d + Q.high d + δ) :=
          (((hG.contDiff i).continuous.fst.continuousAt).eventually
            (isOpen_Ioo.mem_nhds hy)).and (eventually_all.2 fun d => eventually_imp_distrib_left.2
              fun hd => (hG.contDiff i).continuous.continuousAt.eventually
                ((isClosed_Icc.prod isClosed_Icc).isOpen_compl.mem_nhds
                  fun h' => (hbox c).2.1 d hd _ h' hc'))
        filter_upwards [hstrip] with u hu
        rw [PlanarCurves.height_push]
        show Q.height i u + γ (Q.curve i u) = _
        rw [show γ (Q.curve i u) = plateau δ (l c) (r c) (Q.curve i u).1 * φ c (Q.curve i u).2 from
          Finset.sum_eq_single c (fun d _ hd => hzero d _ (hu.2 d hd)) (by simp),
          plateau_eq_one hδ hu.1.1.le hu.1.2.le, one_mul]
        rfl
      have hd := ((hG.contDiff_height i).differentiable (by simp) s).hasDerivAt
      have hd2 : HasDerivAt (fun u => Q.height i u + φ c (Q.height i u))
          (deriv (Q.height i) s + deriv (φ c) (Q.height i s) * deriv (Q.height i) s) s :=
        hd.add (((hφc c).differentiable (by simp) _).hasDerivAt.comp s hd)
      have hκ : 0 < 1 + deriv (φ c) (Q.height i s) := by linarith [hφd c (Q.height i s)]
      refine ⟨⟨_, hκ, by rw [hev.deriv_eq, hd2.deriv]; ring⟩, fun hs0 => absurd ?_ hne⟩
      rw [hev.deriv_eq, hd2.deriv] at hs0
      exact (mul_eq_zero.1 (show (1 + deriv (φ c) (Q.height i s)) * deriv (Q.height i) s = 0 by
        linarith)).resolve_left hκ.ne'
    · have hev : (Q.push fun p => (0, γ p)).height i =ᶠ[𝓝 s] Q.height i := by
        filter_upwards [(hG.contDiff i).continuous.continuousAt.eventually
          (hclosedbox.isOpen_compl.mem_nhds fun h => hp (mem_iUnion.1 h))] with u hu
        rw [PlanarCurves.height_push]
        show Q.height i u + γ (Q.curve i u) = _
        rw [Function.notMem_support.1 fun h => hu (hsupp h), add_zero]
      exact ⟨⟨1, one_pos, by rw [hev.deriv_eq, one_mul]⟩, fun _ => hev⟩
  -- horizontal points are kept
  have hkeep : ∀ x ∈ (Q.push fun p => (0, γ p)).horizontals, x ∈ Q.horizontals ∧
      (Q.push fun p => (0, γ p)).height x.1 =ᶠ[𝓝 x.2] Q.height x.1 := fun x hx =>
    have hev := (hfac x.1 x.2 hx.1).2 hx.2
    ⟨⟨hx.1, hev.deriv_eq.symm.trans hx.2⟩, hev⟩
  have hmove : Q.IsVerticalMove (Q.push fun p => (0, γ p)) :=
    PlanarCurves.isVerticalMove_push Q γ
      (fun p hp => image_eq_zero_of_notMem_tsupport fun hm => hp (hts hm)) fun i hi s hs => by
      obtain ⟨κ, hκ, e⟩ := (hfac i s hs).1
      rw [e]
      exact mul_pos hκ (hi s hs)
  have hspan : ∀ c, (Q.push fun p => (0, γ p)).span c = Icc (m c - ε) (m c + ε) := by
    intro c
    simp only [PlanarCurves.span, PlanarCurves.push, hsqγ c (0, 0) (by simp [unitSquare]),
      hsqγ c (0, 1) (by simp [unitSquare])]
    congr 1 <;> ring
  refine ⟨_, hQ.push hpush, hPQ.trans hmove, fun x hx => ?_, fun x hx y hy hxy => ?_, fun x hx c => ?_,
    fun c c' hcc => ?_⟩
  · obtain ⟨hx', hev⟩ := hkeep x hx
    rw [hev.deriv.deriv_eq]
    exact hm x hx'
  · obtain ⟨hx', hex⟩ := hkeep x hx
    obtain ⟨hy', hey⟩ := hkeep y hy
    exact hinj hx' hy' (hex.eq_of_nhds.symm.trans (hxy.trans hey.eq_of_nhds))
  · obtain ⟨hx', hev⟩ := hkeep x hx
    rw [hspan, hev.eq_of_nhds]
    exact (hthin c).2.1 _ (mem_image_of_mem _ hx')
  · rw [hspan, hspan]
    refine disjoint_left.2 fun v hv hv' => ?_
    have h1 := (hthin c).2.2 c' (Ne.symm hcc)
    have h2 : |m c - m c'| ≤ ε + ε :=
      abs_le.2 ⟨by linarith [hv.1, hv.2, hv'.1, hv'.2], by linarith [hv.1, hv.2, hv'.1, hv'.2]⟩
    linarith

end DefectTQFT.FrobeniusNetwork

end
