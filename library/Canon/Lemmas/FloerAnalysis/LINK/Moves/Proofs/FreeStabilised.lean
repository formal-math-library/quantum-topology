/-
Free stabilisations of placed links.
-/
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Axes
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.FingeredLink
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.StraightPoint

/-!
# Free stabilisations of placed links

The free stabilisation of a placed numbered diagram in a small disc at a further point is placed
on the same surface for an isotopic link, which is bent by a finger across the disc.

## Main results

* `FloerAnalysis.Link.LinkPointed.IsFingered.isPlacedFor`: the diagram of a finger.
* `FloerAnalysis.Link.LinkPointed.IsPlacedFor.exists_freeStabilised_mapDiffeo`,
  `FloerAnalysis.Link.LinkPointed.IsPlacedFor.exists_freeStabilised`: free stabilisations.
-/

open Set Filter Function Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link.LinkPointed

open Canon MOV Finger

variable {M : Canon.ClosedOrientedManifold 3} {r k : ℕ} {P : LinkPointed k}
  {L : Knot.Link (𝓡 3) M.carrier r} {comp : Fin k → Fin r} {U : Set M.carrier}
  {e : P.D.Surface → M.carrier} {i : Fin k}

namespace IsFingered

variable {L' : Knot.Link (𝓡 3) M.carrier r} {ψ : ℂ → P.D.Surface} {O : Set ℂ} {R : ℝ} {h : ℂ → ℂ}
  {q : ℂ × ℝ → M.carrier} {g : ℝ → ℝ} {θ₀ a b : ℝ}

/-- A crossing off the box stays. -/
theorem eventually_eq (hf : P.IsFingered L L' comp U e i ψ R h q g θ₀ a b) {j : Fin r} {θ : ℝ}
    (hθ : L j θ ∉ q '' closedBall 0 50) :
    ∀ᶠ u in 𝓝[>] (0 : ℝ), L' j (θ + u) = L j (θ + u) ∧ L' j (θ - u) = L j (θ - u) := by
  have hK : IsClosed (q '' closedBall 0 50) := ((isCompact_closedBall _ _).image_of_continuousOn
    (hf.lower_box.box_continuousOn.mono (closedBall_subset_ball (by norm_num)))).isClosed
  have h1 : ∀ᶠ x in 𝓝 θ, L j x ∉ q '' closedBall 0 50 :=
    (L.contMDiff j).continuous.continuousAt.preimage_mem_nhds (hK.isOpen_compl.mem_nhds hθ)
  have hp : Tendsto (fun u : ℝ => θ + u) (𝓝[>] 0) (𝓝 θ) := by
    have := ((continuous_const (y := θ)).add continuous_id).tendsto (0 : ℝ)
    simp only [Pi.add_apply, id_eq, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hm : Tendsto (fun u : ℝ => θ - u) (𝓝[>] 0) (𝓝 θ) := by
    have := ((continuous_const (y := θ)).sub continuous_id).tendsto (0 : ℝ)
    simp only [Pi.sub_apply, id_eq, sub_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  filter_upwards [hp.eventually h1, hm.eventually h1] with u hu hu'
  exact ⟨hf.outside _ _ hu, hf.outside _ _ hu'⟩

/-- **The diagram of a finger.**  The free stabilisation in the disc of a finger is placed for
the bent link. -/
theorem isPlacedFor (hf : P.IsFingered L L' comp U e i ψ R h q g θ₀ a b)
    (hψ : BP.IsFreeDisc P.D (range P.z) (P.z i) ψ O) :
    (P.freeStabilised i hψ).IsPlacedFor L' (Fin.snoc comp (comp i)) U e := by
  have h0 := Ioo_subset_Icc_self hf.mem_Ioo
  obtain ⟨hv1, hv0, hv2⟩ := hf.crossing_values
  obtain ⟨ρm, hρm, hgm⟩ : ∃ ρ ∈ Ioo a θ₀, g ρ = 1 := by
    obtain ⟨ρ, hρ, hg⟩ := hf.exists_mem_Ioo (v := 1) ⟨by norm_num, by norm_num⟩
    refine ⟨ρ, ⟨hρ.1, ?_⟩, hg⟩
    rw [← hf.lt_iff h0 (Ioo_subset_Icc_self hρ), hf.zero, hg]
    norm_num
  obtain ⟨ρp, hρp, hgp⟩ : ∃ ρ ∈ Ioo θ₀ b, g ρ = -1 := by
    obtain ⟨ρ, hρ, hg⟩ := hf.exists_mem_Ioo (v := -1) ⟨by norm_num, by norm_num⟩
    refine ⟨ρ, ⟨?_, hρ.2⟩, hg⟩
    rw [← hf.lt_iff (Ioo_subset_Icc_self hρ) h0, hf.zero, hg]
    norm_num
  have hm' : ρm ∈ Icc a b := ⟨hρm.1.le, hρm.2.le.trans h0.2⟩
  have hp' : ρp ∈ Icc a b := ⟨h0.1.trans hρp.1.le, hρp.2.le⟩
  -- the circles
  have hneg : (fun w => ψ (-w)) '' closedBall 0 R = ψ '' closedBall 0 R := by
    rw [show (fun w => ψ (-w)) = ψ ∘ Neg.neg from rfl, image_comp, Set.image_neg_eq_neg,
      neg_closedBall, neg_zero]
  have hnegb : (fun w => ψ (-w)) '' ball 0 R = ψ '' ball 0 R := by
    rw [show (fun w => ψ (-w)) = ψ ∘ Neg.neg from rfl, image_comp, Set.image_neg_eq_neg, neg_ball,
      neg_zero]
  have hqneg : (fun p => q (-p)) '' closedBall 0 50 = q '' closedBall 0 50 := by
    rw [show (fun p => q (-p)) = q ∘ Neg.neg from rfl, image_comp, Set.image_neg_eq_neg,
      neg_closedBall, neg_zero]
  have hdl : Disjoint (ψ '' closedBall 0 R) (⋃ l, range (P.D.lower l)) :=
    hf.free.mono_right fun _ hx => .inl (.inl (.inl hx))
  have hdu : Disjoint (ψ '' closedBall 0 R) (⋃ l, range (P.D.upper l)) :=
    hf.free.mono_right fun _ hx => .inl (.inl (.inr hx))
  have hlower : (⋃ l, range ((P.freeStabilised i hψ).D.lower l)) =
      (⋃ l, range (P.D.lower l)) ∪ ψ '' sphere (-(1 / 2) : ℂ) 1 := by
    rw [BP.PairData.iUnion_range_cons, union_comm, ← BP.range_discCircle]
    rfl
  have hupper : (⋃ l, range ((P.freeStabilised i hψ).D.upper l)) =
      (⋃ l, range (P.D.upper l)) ∪ (fun w => ψ (-w)) '' sphere (-(1 / 2) : ℂ) 1 := by
    have he : (fun w => ψ (-w)) '' sphere (-(1 / 2) : ℂ) 1 = ψ '' sphere (1 / 2 : ℂ) 1 := by
      rw [show (fun w => ψ (-w)) = ψ ∘ Neg.neg from rfl, image_comp, Set.image_neg_eq_neg,
        neg_sphere, neg_neg]
    rw [he, BP.PairData.iUnion_range_cons, union_comm, ← BP.range_discCircle]
    rfl
  -- the numbered points
  have hQw : ∀ j, (P.freeStabilised i hψ).w (Fin.castSucc j) = P.w j := fun j => by simp
  have hQz : ∀ j, j ≠ i → (P.freeStabilised i hψ).z (Fin.castSucc j) = P.z j := fun j hj => by
    simp [hj]
  have hQzi : (P.freeStabilised i hψ).z (Fin.castSucc i) = ψ 1 := by simp
  have hQzl : (P.freeStabilised i hψ).z (Fin.last k) = ψ (-1) := by simp
  have hout : ∀ {x : P.D.Surface}, x ∈ range P.w ∪ range P.z → x ≠ P.z i →
      e x ∉ q '' closedBall 0 50 := fun hx hne h' =>
    hf.mark_notMem_box hx hne (image_mono (closedBall_subset_ball (by norm_num)) h')
  have hcomp : ∀ j, (Fin.snoc comp (comp i) : Fin (k + 1) → Fin r) (Fin.castSucc j) = comp j :=
    fun j => by simp
  have hcompl : (Fin.snoc comp (comp i) : Fin (k + 1) → Fin r) (Fin.last k) = comp i := by simp
  have hLc : ∀ {x : ℝ}, x ∈ Icc a b → L' (comp i) x = q (curve (g x)) := fun hx => hf.bent _ hx
  refine
    { isEmbedding := hf.placed.isEmbedding
      contMDiff := hf.placed.contMDiff
      injective_mfderiv := hf.placed.injective_mfderiv
      range_eq := hf.placed.range_eq
      oriented := hf.placed.oriented
      lower_null := ?_
      upper_null := ?_
      isSide := hf.placed.isSide
      crossesOut := ?_
      crossesIn := ?_
      inter_eq := ?_
      z_injective := ?_
      lower_arc := ?_
      upper_arc := ?_ }
  · refine Fin.cases ?_ fun l => ?_
    · exact hf.lower_box.exists_cap
    · obtain ⟨F, hF, hFl⟩ := hf.placed.lower_null l
      exact hf.lower_box.exists_disc hF hFl
        (hdl.mono_right (subset_iUnion (fun l => range (P.D.lower l)) l))
  · refine Fin.cases ?_ fun l => ?_
    · obtain ⟨F, hF, hFu⟩ := hf.upper_box.exists_cap
      refine ⟨F.comp ⟨fun ζ => ⟨-(ζ : ℂ), by
        rw [mem_closedBall_zero_iff, norm_neg]
        exact mem_closedBall_zero_iff.1 ζ.2⟩, by fun_prop⟩,
        range_subset_iff.2 fun ζ => hF (mem_range_self _), fun ζ u hu => ?_⟩
      show F ⟨-(ζ : ℂ), _⟩ = e (BP.discCircle ψ (1 / 2) u)
      rw [hFu _ ⟨-(u : ℂ), by simp [Submonoid.unitSphere, Circle.norm_coe]⟩ (by simp [hu])]
      simp [BP.discCircle, add_comm]
    · obtain ⟨F, hF, hFl⟩ := hf.placed.upper_null l
      exact hf.upper_box.exists_disc hF hFl
        ((hneg.symm ▸ hdu).mono_right (subset_iUnion (fun l => range (P.D.upper l)) l))
  · refine Fin.lastCases ?_ fun j => ?_
    · -- the new basepoint
      rw [hcompl]
      refine ⟨θ₀, by rw [Knot.Link.toCircle_exp, hLc h0, hf.zero, hv0]; simp, ?_⟩
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hρp.1), Ioo_mem_nhdsGT (sub_pos.2 hρm.2)] with u hu hu'
      simp only [Knot.Link.toCircle_exp]
      exact ⟨(hf.hasShadow_shortUpper hdu hρp hgp).1 _ ⟨by linarith [hu.1], by linarith [hu.2]⟩,
        (hf.hasShadow_shortLower hdl hρm hgm).1 _ ⟨by linarith [hu'.2], by linarith [hu'.1]⟩⟩
    · rw [hcomp, hQw]
      obtain ⟨θ, hθ, hev⟩ := hf.placed.crossesOut j
      rw [Knot.Link.toCircle_exp] at hθ
      have hne := hout (.inl (mem_range_self j)) (hf.placed.w_ne_z j i)
      refine ⟨θ, by rw [Knot.Link.toCircle_exp, hf.outside _ _ (hθ ▸ hne), hθ], ?_⟩
      filter_upwards [hev, hf.eventually_eq (hθ ▸ hne)] with u hu hu'
      simp only [Knot.Link.toCircle_exp] at hu ⊢
      rw [hu'.1, hu'.2]
      exact hu
  · refine Fin.lastCases ?_ fun j => ?_
    · -- the new further points
      rw [hcompl, hQzl]
      refine ⟨ρm, by rw [Knot.Link.toCircle_exp, hLc hm', hgm, hv2], ?_⟩
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hρm.2), Ioo_mem_nhdsGT (sub_pos.2 hρm.1)] with u hu hu'
      simp only [Knot.Link.toCircle_exp]
      refine ⟨(hf.hasShadow_shortLower hdl hρm hgm).1 _
        ⟨by linarith [hu.1], by linarith [hu.2]⟩, ?_⟩
      have hx : ρm - u ∈ Icc a b := ⟨by linarith [hu'.2], by linarith [hu'.1, hm'.2]⟩
      rw [hLc hx, (hf.side _).2]
      exact fun h3 => (height_pos_of_one_lt
        (hgm ▸ (hf.lt_iff hm' hx).2 (by linarith [hu'.1]))).not_ge h3
    · rw [hcomp]
      by_cases hj : j = i
      · subst hj
        rw [hQzi]
        refine ⟨ρp, by rw [Knot.Link.toCircle_exp, hLc hp', hgp, hv1], ?_⟩
        filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hρp.1), Ioo_mem_nhdsGT (sub_pos.2 hρp.2)] with u hu hu'
        simp only [Knot.Link.toCircle_exp]
        refine ⟨?_, (hf.hasShadow_shortUpper hdu hρp hgp).1 _
          ⟨by linarith [hu.2], by linarith [hu.1]⟩⟩
        have hx : ρp + u ∈ Icc a b := ⟨by linarith [hu'.1, hp'.1], by linarith [hu'.2]⟩
        rw [hLc hx, (hf.side _).1]
        exact height_neg_iff.2 (.inl (hgp ▸ (hf.lt_iff hx hp').2 (by linarith [hu'.1])))
      · rw [hQz j hj]
        obtain ⟨θ, hθ, hev⟩ := hf.placed.crossesIn j
        rw [Knot.Link.toCircle_exp] at hθ
        have hne := hout (.inr (mem_range_self j)) fun he => hj (hf.placed.z_injective he)
        refine ⟨θ, by rw [Knot.Link.toCircle_exp, hf.outside _ _ (hθ ▸ hne), hθ], ?_⟩
        filter_upwards [hev, hf.eventually_eq (hθ ▸ hne)] with u hu hu'
        simp only [Knot.Link.toCircle_exp] at hu ⊢
        rw [hu'.1, hu'.2]
        exact hu
  · -- the marks
    have hfr : ∀ v : P.D.Surface, e v ∈ frontier U :=
      fun v => hf.placed.range_eq.le (mem_range_self v)
    have hnew : ∀ {x : ℝ}, x ∈ Icc a b → q (curve (g x)) ∈ L'.carrier := fun {x} hx =>
      mem_iUnion.2 ⟨comp i, x, hLc hx⟩
    ext y
    constructor
    · rintro ⟨hy, hyU⟩
      obtain ⟨v, rfl⟩ := hf.placed.range_eq.ge hyU
      refine mem_image_of_mem e ?_
      by_cases hb : e v ∈ q '' closedBall 0 50
      · obtain ⟨p, hp, hpv⟩ := hb
        have hp'' : p ∈ ball (0 : ℂ × ℝ) 61 := closedBall_subset_ball (by norm_num) hp
        have h2 := hf.lower_box.box_range p hp'' ⟨v, hpv.symm⟩
        obtain ⟨t, rfl⟩ := (hf.lower_box.box_snd p hp'').1 (hpv ▸ hy)
        rcases height_eq_zero_iff.1 h2 with rfl | rfl | rfl
        · rw [hv1] at hpv
          exact .inr ⟨Fin.castSucc i, hQzi.trans (hf.placed.isEmbedding.injective hpv)⟩
        · rw [hv0] at hpv
          exact .inl ⟨Fin.last k, by simpa using hf.placed.isEmbedding.injective hpv⟩
        · rw [hv2] at hpv
          exact .inr ⟨Fin.last k, hQzl.trans (hf.placed.isEmbedding.injective hpv)⟩
      · have hv : e v ∈ e '' (range P.w ∪ range P.z) := by
          rw [← hf.placed.inter_eq]
          exact ⟨(hf.lower_box.outside _ hb).1 hy, hyU⟩
        rcases hf.placed.isEmbedding.injective.mem_set_image.1 hv with ⟨j, rfl⟩ | ⟨j, rfl⟩
        · exact .inl ⟨Fin.castSucc j, hQw j⟩
        · refine .inr ⟨Fin.castSucc j, hQz j fun hji => hb ?_⟩
          subst hji
          refine ⟨((0 : ℂ), (0 : ℝ)), by simp, ?_⟩
          rw [← hf.zero, ← hf.axis θ₀ h0, hf.crossing]
    · rintro ⟨v, hv, rfl⟩
      refine ⟨?_, hfr v⟩
      have hold : ∀ {x : P.D.Surface}, x ∈ range P.w ∪ range P.z → x ≠ P.z i →
          e x ∈ L'.carrier := fun {x} hx hne =>
        (hf.lower_box.outside _ (hout hx hne)).2
          (hf.placed.inter_eq.ge (mem_image_of_mem e hx)).1
      rcases hv with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · refine Fin.lastCases ?_ (fun j => ?_) j
        · rw [show (P.freeStabilised i hψ).w (Fin.last k) = ψ 0 by simp, ← hv0, ← hf.zero]
          exact hnew h0
        · rw [hQw]
          exact hold (.inl (mem_range_self j)) (hf.placed.w_ne_z j i)
      · refine Fin.lastCases ?_ (fun j => ?_) j
        · rw [hQzl, ← hv2, ← hgm]
          exact hnew hm'
        · by_cases hj : j = i
          · subst hj
            rw [hQzi, ← hv1, ← hgp]
            exact hnew hp'
          · rw [hQz j hj]
            exact hold (.inr (mem_range_self j)) fun he => hj (hf.placed.z_injective he)
  · -- the further points are distinct
    have hmem : ∀ {w : ℂ}, ‖w‖ ≤ 2 → ∀ j, ψ w = P.z j → j = i := fun {w} hw j he =>
      hf.placed.z_injective (hf.eq_of_mem_disc (.inr (mem_range_self j))
        ⟨w, mem_closedBall_zero_iff.2 (hw.trans hf.lower_box.two_lt.le), he⟩)
    have hne : ψ 1 ≠ ψ (-1) := fun he => by
      have := hψ.isDisc.injOn (hψ.subset (by simp)) (hψ.subset (by simp)) he
      norm_num at this
    refine Fin.snoc_injective_iff.2 ⟨fun x y hxy => ?_, ?_⟩
    · by_cases hx : x = i <;> by_cases hy : y = i
      · rw [hx, hy]
      · subst hx
        simp only [update_self, update_of_ne hy] at hxy
        exact (hy (hmem (by simp) y hxy)).elim
      · subst hy
        simp only [update_self, update_of_ne hx] at hxy
        exact (hx (hmem (by simp) x hxy.symm)).elim
      · simp only [update_of_ne hx, update_of_ne hy] at hxy
        exact hf.placed.z_injective hxy
    · rintro ⟨x, hx⟩
      by_cases hxi : x = i
      · subst hxi
        rw [update_self] at hx
        exact hne hx
      · rw [update_of_ne hxi] at hx
        exact hxi (hmem (by simp) x hx.symm)
  · refine Fin.lastCases ?_ fun j => ?_
    · -- the short lower arc
      rw [hcompl, hQzl]
      obtain ⟨hin, hS⟩ := hf.hasShadow_shortLower hdl hρm hgm
      refine ⟨ρm, θ₀, hρm.2, by rw [Knot.Link.toCircle_exp, hLc hm', hgm, hv2],
        by rw [Knot.Link.toCircle_exp, hLc h0, hf.zero, hv0]; simp,
        fun s hs => by rw [Knot.Link.toCircle_exp]; exact hin s hs, ?_⟩
      rw [hlower]
      exact hS
    · rw [hcomp, hQw, hlower]
      obtain ⟨θ, θ', hlt, hz, hw, hin, hS⟩ := hf.placed.lower_arc j
      simp only [Knot.Link.toCircle_exp] at hz hw hin
      by_cases hj : j = i
      · subst hj
        rw [hQzi]
        obtain ⟨-, n, hn⟩ := L.injective (hz.trans hf.crossing.symm)
        obtain rfl : θ = θ₀ + n * (2 * Real.pi) := by linarith
        obtain ⟨hlt', hw', hz', hin', hS'⟩ := hf.hasShadow_longLower hdl hρp hgp hlt hw hin hS
        exact ⟨_, θ', hlt', by rw [Knot.Link.toCircle_exp, hz'], by rw [Knot.Link.toCircle_exp, hw'],
          fun s hs => by rw [Knot.Link.toCircle_exp]; exact hin' s hs, hS'⟩
      · rw [hQz j hj]
        have hno : ∀ x ∈ Icc θ θ', L (comp j) x ∉ q '' closedBall 0 50 :=
          fun x hx hm => hj (hf.lower_arc_mem hz hw hin hx hm).1
        have hne : P.z j ≠ P.z i := fun he => hj (hf.placed.z_injective he)
        refine ⟨θ, θ', hlt, by rw [Knot.Link.toCircle_exp, hf.outside _ _ (hno θ ⟨le_rfl, hlt.le⟩), hz],
          by rw [Knot.Link.toCircle_exp, hf.outside _ _ (hno θ' ⟨hlt.le, le_rfl⟩), hw],
          fun s hs => by
            rw [Knot.Link.toCircle_exp, hf.outside _ _ (hno s (Ioo_subset_Icc_self hs))]
            exact hin s hs, ?_⟩
        exact hf.hasShadow_kept hf.lower_box rfl rfl hdl hlt
          (hf.placed.lt_add_period hz hw (hf.placed.w_ne_z j j).symm fun s hs ⟨v, hv⟩ =>
            (hf.placed.range_eq.le (mem_range_self v)).2
              (interior_maximal Subset.rfl hf.placed.isOpen (hv ▸ hin s hs)))
          hz hw (.inr (mem_range_self j)) (.inl (mem_range_self j)) hne
          (hf.placed.w_ne_z j i) hS hno
  · refine Fin.lastCases ?_ fun j => ?_
    · -- the short upper arc
      rw [hcompl, hupper]
      obtain ⟨hin, hS⟩ := hf.hasShadow_shortUpper hdu hρp hgp
      exact ⟨θ₀, ρp, hρp.1, ⟨ψ 1, ⟨Fin.castSucc i, hQzi⟩,
          by rw [Knot.Link.toCircle_exp, hLc hp', hgp, hv1]⟩,
        by rw [Knot.Link.toCircle_exp, hLc h0, hf.zero, hv0]; simp,
        fun s hs => by rw [Knot.Link.toCircle_exp]; exact hin s hs, hS⟩
    · rw [hcomp, hQw, hupper]
      obtain ⟨θ, θ', hlt, ⟨v, ⟨m, rfl⟩, hv⟩, hw, hin, hS⟩ := hf.placed.upper_arc j
      simp only [Knot.Link.toCircle_exp] at hw hin hv
      by_cases hm : m = i
      · subst hm
        obtain ⟨hj, n, hn⟩ := L.injective (hv.symm.trans hf.crossing.symm)
        obtain rfl : θ' = θ₀ + n * (2 * Real.pi) := by linarith
        obtain ⟨hlt', hw', hz', hin', hS'⟩ := hf.hasShadow_longUpper hdu hj hρm hgm hlt hw hin hS
        exact ⟨θ, _, hlt', ⟨ψ (-1), ⟨Fin.last k, hQzl⟩, by rw [Knot.Link.toCircle_exp, hz']⟩,
          by rw [Knot.Link.toCircle_exp, hw'],
          fun s hs => by rw [Knot.Link.toCircle_exp]; exact hin' s hs, hS'⟩
      · have hne : P.z m ≠ P.z i := fun he => hm (hf.placed.z_injective he)
        have hno : ∀ x ∈ Icc θ θ', L (comp j) x ∉ q '' closedBall 0 50 :=
          fun x hx hm' => hne (hf.upper_arc_mem (mem_range_self m) hw hv.symm hin hx hm').1
        refine ⟨θ, θ', hlt, ⟨P.z m, ⟨Fin.castSucc m, hQz m hm⟩,
            by rw [Knot.Link.toCircle_exp, hf.outside _ _ (hno θ' ⟨hlt.le, le_rfl⟩), hv]⟩,
          by rw [Knot.Link.toCircle_exp, hf.outside _ _ (hno θ ⟨le_rfl, hlt.le⟩), hw],
          fun s hs => by
            rw [Knot.Link.toCircle_exp, hf.outside _ _ (hno s (Ioo_subset_Icc_self hs))]
            exact hin s hs, ?_⟩
        exact hf.hasShadow_kept hf.upper_box hqneg hnegb (hneg.symm ▸ hdu) hlt
          (hf.placed.lt_add_period hw hv.symm (hf.placed.w_ne_z j m) fun s hs ⟨x, hx⟩ =>
            hin s hs (hx ▸ frontier_subset_closure (hf.placed.range_eq.le (mem_range_self x))))
          hw hv.symm (.inl (mem_range_self j)) (.inr (mem_range_self m)) (hf.placed.w_ne_z j i) hne
          hS hno

end IsFingered

/-- **Free stabilisations keep diagrams placed.**  In every small free disc at a further point of a
placed numbered diagram the free stabilisation is placed, on the same surface, for the image of the
link under a diffeomorphism isotopic to the identity. -/
theorem IsPlacedFor.exists_freeStabilised_mapDiffeo (hP : P.IsPlacedFor L comp U e) (i : Fin k) :
    ∃ W ∈ 𝓝 (P.z i), ∀ (ψ : ℂ → P.D.Surface) (O : Set ℂ)
      (hψ : BP.IsFreeDisc P.D (range P.z) (P.z i) ψ O), ψ '' closedBall (0 : ℂ) 2 ⊆ W →
        ∃ Φ : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier,
          IsOrientationPreserving M.orientation M.orientation Φ ∧ L.IsotopicB (L.mapDiffeo Φ) ∧
            (P.freeStabilised i hψ).IsPlacedFor (L.mapDiffeo Φ) (Fin.snoc comp (comp i)) U e := by
  have := hP.isEmbedding.t2Space
  obtain ⟨C, L₁, θ₀, a, b, η, τ, W, hC, hCi, hC0, hCU, hcl, ⟨φ, hφ, hφ0, rfl⟩, hP₁, hθ₀, hab, hτ0,
    hη, hηa, hηb, hτc, hanti, hτ, hWo, hzW, hW⟩ := hP.exists_straightened_at i
  refine ⟨W, hWo.mem_nhds hzW, fun ψ O hψ hψW => ?_⟩
  have hV : IsOpen (O ∩ ψ ⁻¹' (W ∩ (BP.obstacles P.D (range P.z) (P.z i))ᶜ)) :=
    hψ.isDisc.contMDiffOn.continuousOn.isOpen_inter_preimage hψ.isDisc.isOpen
      (hWo.inter hψ.isClosed_obstacles.isOpen_compl)
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_closedBall (0 : ℂ) 2).exists_cthickening_subset_open hV
    fun v hv => ⟨hψ.subset hv, hψW (mem_image_of_mem ψ hv), hψ.notMem hv⟩
  rw [cthickening_closedBall hδ.le zero_le_two] at hsub
  obtain ⟨q, h, g, L', ⟨φ', hφ', hφ0', rfl⟩, hlo, hup, hga, hgc, hg0, hgl, hgr, haxis, hbent,
    hout, hside, hsnd⟩ := exists_finger hC hCi hC0 hCU hcl hP.contMDiff.continuous hP.range_eq
      hP.isOpen hη hτ hanti hτc hηa hηb hW hψ.isDisc (R := 2 + δ) (by linarith)
      (fun v hv => (hsub (by rwa [add_comm])).1)
      (by rintro _ ⟨v, hv, rfl⟩; exact (hsub (by rwa [add_comm])).2.1) hψ.centre
  refine ⟨(φ 1).trans (φ' 1), (isOrientationPreserving_of_family hφ' hφ0').comp
    (isOrientationPreserving_of_family hφ hφ0) ((φ' 1).contMDiff.mdifferentiable (by simp))
      ((φ 1).contMDiff.mdifferentiable (by simp)), (isotopicB_mapDiffeo_of_family L hφ hφ0).trans
        (isotopicB_mapDiffeo_of_family _ hφ' hφ0'), IsFingered.isPlacedFor (R := 2 + δ) (h := h)
          (q := q) (g := g) (θ₀ := θ₀) (a := a) (b := b) ⟨hP₁, hlo, hup, hψ.centre, ?_, hθ₀, hab,
            hga, hgc, hg0 θ₀ hτ0, hgl, hgr, haxis, hbent, hout, hside, hsnd⟩ hψ⟩
  rw [disjoint_left]
  rintro _ ⟨v, hv, rfl⟩
  exact (hsub (by rwa [add_comm])).2.2

/-- Free stabilisations keep diagrams placed, for isotopic links. -/
theorem IsPlacedFor.exists_freeStabilised (hP : P.IsPlacedFor L comp U e) (i : Fin k) :
    ∃ W ∈ 𝓝 (P.z i), ∀ (ψ : ℂ → P.D.Surface) (O : Set ℂ)
      (hψ : BP.IsFreeDisc P.D (range P.z) (P.z i) ψ O), ψ '' closedBall (0 : ℂ) 2 ⊆ W →
        ∃ L', L.IsotopicB L' ∧
          (P.freeStabilised i hψ).IsPlacedFor L' (Fin.snoc comp (comp i)) U e :=
  let ⟨W, hW, h⟩ := hP.exists_freeStabilised_mapDiffeo i
  ⟨W, hW, fun ψ O hψ hψW => let ⟨_, _, h⟩ := h ψ O hψ hψW; ⟨_, h⟩⟩

end FloerAnalysis.Link.LinkPointed

end
