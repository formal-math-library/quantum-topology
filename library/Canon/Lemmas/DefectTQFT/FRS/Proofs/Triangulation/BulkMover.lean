/-
The fields of bulk insertions are moved to their insertions.
-/
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.FieldShadow
import Canon.Lemmas.DefectTQFT.FRS.Proofs.Triangulation.FieldArc
import Canon.Lemmas.DefectTQFT.FRS.Triangulation.Basic
import Canon.Lemmas.DefectTQFT.FRS.Triangulation.DiscMove
import Mathlib.Topology.Algebra.Field

/-!
# Moving shrunk fields to the insertions

The coupon of the field of a bulk insertion stands beside the insertion, in the chart of its
vertical ribbons.  When it has been shrunk to a point, a motion of the world sheet inside this chart
carries the point to the insertion, and the ribbons of `A` at the coupon onto the arc germ.

## Main results

* `DefectTQFT.FRS.Network.exists_bulkMover`: the motion.
-/

open CategoryTheory Set Filter Function
open RibbonGraphB (level unitSquare)
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {N : Network X}

namespace Network

/-- The ribbons of `A` at the field of a bulk insertion. -/
theorem IsAssembled.exists_fieldRibbons (hA : N.IsAssembled) {b : X.Bulk}
    {c : Fin N.graph.coupons} (hc : N.kind c = .bulkField b) :
    ∃ m t, (m, true) ∈ N.graph.legs c false ∧ (t, false) ∈ N.graph.legs c true ∧ N.IsPlanar m ∧
      N.IsPlanar t ∧ (∀ r, N.EndsAtBulk b r → r = m) ∧
      ∀ r, (r, false) ∈ N.graph.legs c true → r = t := by
  obtain ⟨u, m, v, t, hbot, htop⟩ := bulkField_legs hc (hA.1 c)
  have hm : (N.graph.legs c false)[1]? = some (m, true) := by simp [hbot]
  refine ⟨m, t, by simp [hbot], by simp [htop], ?_, ?_, ?_, fun r hr => by simpa [htop] using hr⟩
  · rintro p above ⟨c', -, hl⟩
    have h := (eq_of_bulk_leg hl hm).2
    cases above <;> simp at h
  · intro p above hv
    have hfree : ¬ N.graph.IsFree (t, false) := fun hf => hf.2 c true (by simp [htop])
    exact hfree ((hA.2.2.2.2.2 t false).2 ⟨rfl, Or.inl ⟨p, above, hv⟩⟩)
  · rintro r ⟨c', hc', hl⟩
    obtain rfl : c' = c := (hA.2.1 b).unique hc' hc
    simpa using Option.some_injective _ (hl.symm.trans hm)

/-- **Shrunk fields are moved to their insertions.**  The map `S` shrinks the coupons of the bulk
fields to points: in the coordinates `G b` around such a coupon it multiplies points by a factor
which vanishes on the coupon and increases outside.  A motion `M` carries these points to the
insertions and the ribbons of `A` at them onto arcs of the germs, those at the top ahead. -/
theorem exists_bulkMover {height : X.carrier → ℝ} (hA : N.IsAssembled) (hP : N.IsPlacedIn height)
    {c : X.Bulk → Fin N.graph.coupons} (hc : ∀ b, N.kind (c b) = .bulkField b)
    {O : X.Bulk → Set (ℝ × ℝ)} {G : X.Bulk → ℝ × ℝ → X.carrier}
    (hG : ∀ b, N.IsCouponParam (c b) (1 / 2) (O b) (G b)) {R : X.Bulk → ℝ} {w : X.Bulk → ℝ → ℝ}
    (hR : ∀ b, 1 < R b) (hw : ∀ b, ContinuousOn (w b) (Icc 1 (R b))) (hw1 : ∀ b, w b 1 = 1)
    (hwa : ∀ b, StrictAntiOn (w b) (Icc 1 (R b))) {S : X.carrier → X.carrier}
    (hS : ∀ b z, ‖z‖ ≤ R b → S (G b z) = G b ((1 - w b ‖z‖) • z)) :
    ∃ M : ℝ → X.carrier → X.carrier, Continuous (uncurry M) ∧ (∀ s, Bijective (M s)) ∧
      (∀ x, M 0 x = x) ∧ (∀ s, ∀ x ∈ (𝓡∂ 2).boundary X.carrier, M s x = x) ∧
      (∀ b, M 1 (G b 0) = X.bulkPt b) ∧
      (∀ b, ∃ U : Set X.carrier, IsOpen U ∧ Nonempty (U ≃ₜ ℝ × ℝ) ∧
        U ∩ range X.bulkPt = {X.bulkPt b} ∧
        (∀ above r, N.IsVertical b above r → ∀ s ∈ Icc (0 : ℝ) 1, (N.strand r s).1 ∈ U) ∧
        N.plaque (c b) '' unitSquare ⊆ U ∧ ∀ s, MapsTo (M s) U U) ∧
      ∀ b r r', N.EndsAtBulk b r → (r', false) ∈ N.graph.legs (c b) true → ∃ f, IsBulkArc b f ∧
        (∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ s ∈ Ico (0 : ℝ) (1 / 2), M 1 (S (N.strand r' s).1) = f t) ∧
        ∀ᶠ t in 𝓝[<] (0 : ℝ), ∃ s ∈ Ioc (1 / 2 : ℝ) 1, M 1 (S (N.strand r s).1) = f t := by
  obtain ⟨-, -, -, Φ, Q, hdisj, hΦ⟩ := id hP
  choose hQo hQ hinj hsm hint hpos hbulk hvec hpl hcol using hΦ
  have hslice : ∀ r, N.IsPlanar r → ∀ s ∈ Icc (0 : ℝ) 1, (N.strand r s).2 = 0 :=
    fun r hr => (hP.1 r hr).1
  -- discs in the charts
  choose e he heQ using fun b => exists_rect_subset (by norm_num) (by norm_num) (hQo b) (hQ b)
  have he4 : ∀ b, 0 < 4 + 2 * e b := fun b => by linarith [he b]
  have he2 : ∀ b, 0 < 2 + 2 * e b := fun b => by linarith [he b]
  let F : X.Bulk → ℝ × ℝ ≃ₜ ℝ × ℝ := fun b =>
    (affineHomeomorph _ (-e b) (he4 b).ne').prodCongr (affineHomeomorph _ (-e b) (he2 b).ne')
  have hFQ : ∀ b, MapsTo (F b) (Icc 0 1 ×ˢ Icc 0 1) (Q b) := fun b q hq => heQ b <| by
    have h4 := he4 b
    have h2 := he2 b
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · show 0 - e b ≤ (4 + 2 * e b) * q.1 + -e b
      nlinarith [hq.1.1]
    · show (4 + 2 * e b) * q.1 + -e b ≤ 4 + e b
      nlinarith [hq.1.2]
    · show 0 - e b ≤ (2 + 2 * e b) * q.2 + -e b
      nlinarith [hq.2.1]
    · show (2 + 2 * e b) * q.2 + -e b ≤ 2 + e b
      nlinarith [hq.2.2]
  have hFO : ∀ b, ∀ q ∈ Icc (0 : ℝ) 4 ×ˢ Icc (0 : ℝ) 2,
      (F b).symm q ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := fun b q hq => by
    have h := he b
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · show 0 < (q.1 - -e b) / (4 + 2 * e b)
      exact div_pos (by linarith [hq.1.1]) (he4 b)
    · show (q.1 - -e b) / (4 + 2 * e b) < 1
      rw [div_lt_one (he4 b)]
      linarith [hq.1.2]
    · show 0 < (q.2 - -e b) / (2 + 2 * e b)
      exact div_pos (by linarith [hq.2.1]) (he2 b)
    · show (q.2 - -e b) / (2 + 2 * e b) < 1
      rw [div_lt_one (he2 b)]
      linarith [hq.2.2]
  have hIO : Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ⊆ Icc 0 1 ×ˢ Icc 0 1 :=
    prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  let Ψ : X.Bulk → ℝ × ℝ → X.carrier := fun b => Φ b ∘ F b
  have hΨs : ∀ b q, Ψ b ((F b).symm q) = Φ b q := fun b q =>
    congrArg (Φ b) ((F b).apply_symm_apply q)
  have hΨ : ∀ b, ContinuousOn (Ψ b) (Icc 0 1 ×ˢ Icc 0 1) := fun b =>
    (hsm b).continuousOn.comp (F b).continuous.continuousOn (hFQ b)
  have hΨi : ∀ b, InjOn (Ψ b) (Icc 0 1 ×ˢ Icc 0 1) := fun b =>
    (hinj b).comp (F b).injective.injOn (hFQ b)
  have hΨQ : ∀ b, Ψ b '' (Icc 0 1 ×ˢ Icc 0 1) ⊆ Φ b '' Q b := fun b => by
    rintro _ ⟨q, hq, rfl⟩
    exact mem_image_of_mem _ (hFQ b hq)
  have hΨo : ∀ b, IsOpen (Ψ b '' (Ioo 0 1 ×ˢ Ioo 0 1)) := fun b => by
    have hW : F b '' (Ioo 0 1 ×ˢ Ioo 0 1) ⊆ Q b := ((hFQ b).mono_left hIO).image_subset
    rw [image_comp]
    exact (Clasper.SupportedIsotopy.isOpen_image_of_bijective_mfderiv (I := 𝓡∂ 2)
      ((F b).isOpenMap _ (isOpen_Ioo.prod isOpen_Ioo))
      (fun x _ => BoundarylessManifold.isInteriorPoint) ((hsm b).mono hW)
      fun x hx => bijective_of_isPositivePair (hpos b x (hW hx))).1
  -- the ribbons at the shrunk coupons
  choose m t hm ht hmp htp hmu htu using fun b => hA.exists_fieldRibbons (hc b)
  choose δ hδ γ hγ hγ0 hγm hγ1 hγt hγb using fun b => (hG b).exists_arc (hm b) (ht b)
    (hslice _ (hmp b)) (hslice _ (htp b)) (hR b) (hw b) (hw1 b) (hwa b) (hS b)
  let D : ℝ × ℝ → ℝ × ℝ := fun z => (2 * z.1 + 2, z.2 / 2 + 3 / 2)
  have hD : ∀ z, ‖z‖ ≤ 1 → D z ∈ Icc (0 : ℝ) 4 ×ˢ Icc (0 : ℝ) 2 ∧ ∀ b, G b z = Φ b (D z) := by
    intro z hz
    obtain ⟨h1, h2⟩ := max_le_iff.1 hz
    obtain ⟨h3, h4⟩ := abs_le.1 (Real.norm_eq_abs z.1 ▸ h1)
    obtain ⟨h5, h6⟩ := abs_le.1 (Real.norm_eq_abs z.2 ▸ h2)
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, fun b => ?_⟩
    · show 0 ≤ 2 * z.1 + 2
      linarith
    · show 2 * z.1 + 2 ≤ 4
      linarith
    · show 0 ≤ z.2 / 2 + 3 / 2
      linarith
    · show z.2 / 2 + 3 / 2 ≤ 2
      linarith
    · have hq : (((z.1 + 1) / 2, (z.2 + 1) / 2) : ℝ × ℝ) ∈ unitSquare :=
        ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
      have h7 := (hG b).apply _ hq
      have h8 : centredCoord (1 / 2) ((z.1 + 1) / 2, (z.2 + 1) / 2) = z := by
        refine Prod.ext ?_ ?_
        · show ((z.1 + 1) / 2 - 1 / 2) / ((z.1 + 1) / 2 + 1 / 2 - 2 * (1 / 2) * ((z.1 + 1) / 2)) =
            z.1
          ring
        · show 2 * ((z.2 + 1) / 2) - 1 = z.2
          ring
      rw [h8, hpl b (c b) (hc b) _ hq] at h7
      rw [h7]
      congr 1
      exact Prod.ext (by ring) (by ring)
  have hγS : ∀ b, StrictMonoOn (fun u => ((F b).symm (D (γ b u))).2) (Icc (-δ b) (δ b)) :=
      fun b u hu u' hu' h => by
    have h1 : (γ b u).2 < (γ b u').2 := hγm b hu hu' h
    show ((γ b u).2 / 2 + 3 / 2 - -e b) / (2 + 2 * e b) <
      ((γ b u').2 / 2 + 3 / 2 - -e b) / (2 + 2 * e b)
    exact div_lt_div_of_pos_right (by linarith) (he2 b)
  have hγI : ∀ b, ∀ u ∈ Icc (-δ b) (δ b),
      (F b).symm (D (γ b u)) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 :=
    fun b u hu => hFO b _ (hD _ (hγ1 b u hu)).1
  have h0 : ∀ b, (0 : ℝ) ∈ Icc (-δ b) (δ b) := fun b => ⟨by linarith [hδ b], (hδ b).le⟩
  have hγc : ∀ b, ContinuousOn (fun u => (F b).symm (D (γ b u))) (Icc (-δ b) (δ b)) := fun b =>
    (F b).symm.continuous.comp_continuousOn
      ((by fun_prop : Continuous D).comp_continuousOn (hγ b))
  obtain ⟨M, hMc, hMb, hM0, hMU, hMO, hMκ⟩ := exists_discMove hΨ hΨi
    (fun b b' hb => (hdisj b b' hb).mono (hΨQ b) (hΨQ b')) hΨo (fun _ => isCompact_Icc) hγc hγI
    (fun b => (hγS b).injOn) h0 (p := fun b => (F b).symm (0, 0))
    fun b => hFO b _ ⟨⟨le_rfl, by norm_num⟩, le_rfl, by norm_num⟩
  choose κ hκm hκc hκ0 hκ using hMκ
  -- the heights on the vertical axis of the chart
  let τ : X.Bulk → ℝ → ℝ := fun b u => (2 + 2 * e b) * κ b ((F b).symm (D (γ b u))).2 + -e b
  have hτ0 : ∀ b, τ b 0 = 0 := fun b => by
    show (2 + 2 * e b) * κ b ((F b).symm (D (γ b 0))).2 + -e b = 0
    rw [hκ0 b]
    show (2 + 2 * e b) * ((0 - -e b) / (2 + 2 * e b)) + -e b = 0
    rw [mul_div_cancel₀ _ (he2 b).ne']
    ring
  have hτm : ∀ b, StrictMonoOn (τ b) (Icc (-δ b) (δ b)) := fun b u hu u' hu' h => by
    have h1 := hκm b (hIO (hγI b u hu)).2 (hIO (hγI b u' hu')).2 (hγS b hu hu' h)
    have h2 := mul_lt_mul_of_pos_left h1 (he2 b)
    show (2 + 2 * e b) * _ + -e b < (2 + 2 * e b) * _ + -e b
    linarith
  have hτc : ∀ b, ContinuousOn (τ b) (Icc (-δ b) (δ b)) := fun b =>
    (((hκc b).comp (continuous_snd.comp_continuousOn (hγc b)) fun u hu =>
      (hIO (hγI b u hu)).2).const_smul (2 + 2 * e b)).add continuousOn_const
  have hτ : ∀ b, ∀ u ∈ Icc (-δ b) (δ b), M 1 (G b (γ b u)) = Φ b (0, τ b u) := fun b u hu => by
    rw [(hD _ (hγ1 b u hu)).2 b, ← hΨs b, hκ b u hu]
    show Φ b (F b _) = _
    congr 1
    refine Prod.ext ?_ rfl
    show (4 + 2 * e b) * ((0 - -e b) / (4 + 2 * e b)) + -e b = 0
    rw [mul_div_cancel₀ _ (he4 b).ne']
    ring
  have hU : ∀ b, ∀ q ∈ Icc (0 : ℝ) 4 ×ˢ Icc (0 : ℝ) 2, Φ b q ∈ Ψ b '' (Ioo 0 1 ×ˢ Ioo 0 1) :=
    fun b q hq => ⟨_, hFO b q hq, hΨs b q⟩
  have h00 : ((0, 0) : ℝ × ℝ) ∈ Icc (0 : ℝ) 4 ×ˢ Icc (0 : ℝ) 2 :=
    ⟨⟨le_rfl, by norm_num⟩, le_rfl, by norm_num⟩
  refine ⟨M, hMc, hMb, hM0, fun s x hx => hMO s x fun b hb => ?_, fun b => ?_, fun b =>
    ⟨_, hΨo b, nonempty_homeomorph_disc (hΨ b) (hΨi b), ?_, fun above r hr s hs => ?_, ?_,
      fun s => hMU b s⟩, fun b r r' hr hr' => ⟨fun s => Φ b (0, s), ⟨?_, hbulk b, ?_⟩, ?_, ?_⟩⟩
  · obtain ⟨q, hq, rfl⟩ := hΨQ b (image_mono hIO hb)
    exact (𝓡∂ 2).disjoint_interior_boundary.le_bot ⟨hint b hq, hx⟩
  · rw [← hγ0 b, hτ b 0 (h0 b), hτ0, hbulk]
  · refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨hbulk b ▸ hU b _ h00, mem_range_self b⟩)
    rintro _ ⟨hx, b', rfl⟩
    by_contra hb
    have hb' : b ≠ b' := fun h => hb (h ▸ rfl)
    exact (hdisj b b' hb').le_bot ⟨hΨQ b (image_mono hIO hx), (0, 0), hQ b' h00, hbulk b'⟩
  · obtain ⟨g, hg, hg0, hg1, hgf, -⟩ := hcol b above r hr
    have h1 := hg ⟨le_rfl, zero_le_one⟩ hs hs.1
    have h2 := hg hs ⟨zero_le_one, le_rfl⟩ hs.2
    rw [hg0] at h1
    rw [hg1] at h2
    rw [hgf s hs]
    refine hU b _ ⟨?_, h1, h2.trans one_le_two⟩
    cases above
    · exact ⟨by simpa using h1, by simp; linarith⟩
    · exact ⟨by simpa using h1, by simp; linarith⟩
  · rintro _ ⟨q, hq, rfl⟩
    rw [hpl b _ (hc b) q hq]
    exact hU b _ ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, by linarith [hq.2.1],
      by linarith [hq.2.2]⟩
  · exact ContMDiffAt.comp (g := Φ b) (f := fun s : ℝ => ((0, s) : ℝ × ℝ)) 0
      ((hsm b).contMDiffAt ((hQo b).mem_nhds (hQ b h00)))
      (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffAt
  · obtain ⟨a, ha, hav⟩ := hvec b
    refine ⟨a, ha, hav ▸ ?_⟩
    have hι : HasFDerivAt (fun s : ℝ => ((0, s) : ℝ × ℝ)) (ContinuousLinearMap.inr ℝ ℝ ℝ) 0 :=
      (ContinuousLinearMap.inr ℝ ℝ ℝ).hasFDerivAt
    have h1 := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ)) (I'' := 𝓡∂ 2) (g := Φ b)
      (f := fun s : ℝ => ((0, s) : ℝ × ℝ)) 0
      (((hsm b).contMDiffAt ((hQo b).mem_nhds (hQ b h00))).mdifferentiableAt (by simp))
      hι.differentiableAt.mdifferentiableAt
    rw [mfderiv_eq_fderiv, hι.fderiv] at h1
    exact DFunLike.congr_fun h1 (1 : ℝ)
  · have h1 : 0 < τ b (δ b) := by
      have := hτm b (h0 b) (right_mem_Icc.2 (by linarith [hδ b])) (hδ b)
      rwa [hτ0] at this
    filter_upwards [Ioo_mem_nhdsGT h1] with x hx
    obtain ⟨u, hu, rfl⟩ := intermediate_value_Icc (hδ b).le
      ((hτc b).mono (Icc_subset_Icc_left (h0 b).1)) ⟨(hτ0 b).trans_le hx.1.le, hx.2.le⟩
    obtain ⟨s, hs, hse⟩ := hγt b u hu
    exact ⟨s, hs, by rw [htu b r' hr', hse, hτ b u ⟨(h0 b).1.trans hu.1, hu.2⟩]⟩
  · have h1 : τ b (-δ b) < 0 := by
      have := hτm b (left_mem_Icc.2 (by linarith [hδ b])) (h0 b) (by linarith [hδ b])
      rwa [hτ0] at this
    filter_upwards [Ioo_mem_nhdsLT h1] with x hx
    obtain ⟨u, hu, rfl⟩ := intermediate_value_Icc (h0 b).1
      ((hτc b).mono (Icc_subset_Icc_right (h0 b).2)) ⟨hx.1.le, hx.2.le.trans_eq (hτ0 b).symm⟩
    obtain ⟨s, hs, hse⟩ := hγb b u hu
    exact ⟨s, hs, by rw [hmu b r hr, hse, hτ b u ⟨hu.1, hu.2.trans (h0 b).2⟩]⟩

end Network

end DefectTQFT.FRS

end
