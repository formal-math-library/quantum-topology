/-
Combinations of test tangles which kill turnbacks.
-/
import Canon.Bridge.Proofs.BHMV.ExtendedValue
import Canon.Bridge.Proofs.GilmerMasbaum.IsolatedPiece
import Canon.Bridge.Proofs.GilmerMasbaum.PointTests
import Canon.Bridge.Proofs.GilmerMasbaum.TurnbackBands
import Canon.Bridge.Proofs.GilmerMasbaum.TurnbackChart
import Canon.Lemmas.Skein.Relative.Subbands

/-!
# Test combinations killed by turnbacks

Test tangles which differ inside one box next to two neighbouring strands of a banded point, as
flat tangles there, give glued values with a filling that turns back between the two strands
which satisfy the relations of the diagrams of the box composed with the cap.  So a combination
of the tests whose diagrams the cap kills is zero on every such filling.

## Main results

* `WRT.TurnbackBox.sum_testValue_eq_zero`.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace WRT

open BordismB CategoryTheory
open Canon (PlanarMatching)
open Canon.PlanarMatching (capAt)
open Canon.TL (diagram)
open Canon.Skein.BoxAlgebra (flatPt)
open Canon.Skein.LineKink (Space)
open Canon.Skein (axisAffine vertical)
open PointFilling (Test flatRectangle)
open _root_.Skein (coreLines cableStrand cableCentre endGerm productEnd bandSet arcSet)
open _root_.Skein.KRel (coreDom)

variable {S : ExtendedSurface} {P : BandedPoints S} {i₀ : Fin P.count}
  {k k' : Fin (P.colour i₀)}
variable {E' : {E' : ExtendedSurface // IsEmpty E'.surface.carrier}}
  {N : ExtendedBordismB S E'.1} {ι : Type*} {s : Finset ι}
  {K : ι → {K : Set N.toBordismB.carrier // P.IsTangle N.toBordismB.inCollar K}}
  {m n : ℕ} {D : ι → PlanarMatching m (n + 2)} {c : ι → ℕ} {i : Fin (n + 1)}

/-- **Turnbacks kill.**  If the test tangles differ inside a box next to the strands `k`, `k'` of
the point `i₀` and the cap kills the combination of their diagrams, then every filling which
turns back between the two strands kills the combination of their glued values, each divided by
the loop values of its own circles. -/
theorem TurnbackBox.sum_testValue_eq_zero {p : ℕ} {A : ℂˣ} (hp : 3 ≤ p)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) {δ : ℂ}
    (hδA : δ = -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) (hδ : δ ≠ 0) (hk : (k : ℕ) + 1 = k')
    (B : TurnbackBox P N.toBordismB i₀ k k' s (fun j => (K j).1) D c i) (a : ι → ℂ)
    (hrel : (∑ j ∈ s, a j • diagram δ (D j)) ≫ diagram δ (capAt i) = 0)
    (F : PointFilling P) {ρ : ℝ} (hρ : 0 < ρ)
    (hconn : IsConnected (F.2.2.1 ∩
      F.flatRectangle i₀ (cableStrand _ k (-1)) (cableStrand _ k' 1) ρ))
    (hU : ∃ U, IsOpen U ∧ F.2.2.1 ∩ U = F.2.2.1 ∩
      F.flatRectangle i₀ (cableStrand _ k (-1)) (cableStrand _ k' 1) ρ) :
    ∑ j ∈ s, a j * (δ ^ c j)⁻¹ * PointFilling.testValue p A (⟨E', N, K j⟩ : Test P) F = 0 := by
  classical
  by_cases hgl : ∃ (X : ExtendedBordismB F.1.1 E'.1) (j₁ : F.2.1.toBordismB.carrier →
      X.toBordismB.carrier) (j₂ : N.toBordismB.carrier → X.toBordismB.carrier),
      F.2.1.IsGluing N X j₁ j₂
  swap
  · refine Finset.sum_eq_zero fun j _ => ?_
    rw [PointFilling.testValue_eq_zero (t := (⟨E', N, K j⟩ : Test P)), mul_zero]
    rintro ⟨z, X, LX, j₁, j₂, hX, -⟩
    exact hgl ⟨X, j₁, j₂, hX⟩
  obtain ⟨X, j₁, j₂, hX⟩ := hgl
  have hg := hX.1
  have := F.1.2
  have := E'.2
  have hηi : ∀ l l', ∀ t ∈ Icc (-1 : ℝ) 1, ∀ t' ∈ Icc (-1 : ℝ) 1,
      P.cable l t = P.cable l' t' → l = l' ∧ t = t' := fun _ _ _ ht _ ht' =>
    BandedPoints.cable_eq_cable ht ht'
  -- the first link
  obtain ⟨⟨-, n₁, m₁, b₁, a₀, hp₀, hL₀⟩, εF, hεF, hprodF⟩ := F.2.2.2
  obtain ⟨a₁, δ₁, hδ₁, hδ₁', hp₁, hset₁, hend₁, hprod₁'⟩ := hp₀.exists_productEnds
    (isCollarMap_outCollar (W := F.2.1.toBordismB)) P.contMDiffOn_cable
    P.mfderivWithin_cable_ne_zero hηi hεF (hL₀ ▸ hprodF) B.κ_pos
  have hL : bandSet b₁ ∪ arcSet a₁ = F.2.2.1 := by rw [hset₁]; exact hL₀.symm
  -- the isolated arc
  set r₀ := cableStrand _ k (-1) with hr₀
  set r₁ := cableStrand _ k' 1 with hr₁
  set C : Set F.2.1.toBordismB.carrier := F.2.2.1 ∩ F.flatRectangle i₀ r₀ r₁ ρ
  obtain ⟨hcm, hcm'⟩ := P.cableCentre_mem hk
  have hr01 : r₀ ≤ r₁ := hcm.1.trans hcm.2
  have hIcc : Icc r₀ r₁ ⊆ Icc (-1 : ℝ) 1 := Icc_subset_Icc
    (Skein.cableStrand_mem_Icc k (by norm_num)).1 (Skein.cableStrand_mem_Icc k' (by norm_num)).2
  have hRc : IsCompact (F.flatRectangle i₀ r₀ r₁ ρ) :=
    (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
      (F.2.1.toBordismB.isOpenEmbedding_outCollar.continuous.comp_continuousOn
        ((Manifold.continuous_halfLineMk.comp continuous_fst).continuousOn.prodMk
          ((P.contMDiffOn_interval i₀).continuousOn.comp continuous_snd.continuousOn
            fun q hq => hIcc hq.2)))
  have hLc : IsCompact F.2.2.1 := hL ▸ hp₁.isCompact_union
  have hCclosed : IsClosed C := hLc.isClosed.inter hRc.isClosed
  have hcentre : ∀ l, P.IsCapped i₀ k k' l →
      ∃ r e, endGerm (a₁ r) e (0, 0) = F.2.1.toBordismB.outCollar
          (Manifold.halfLineMk 0, P.cable l 0) ∧ endGerm (a₁ r) e (0, 0) ∈ C := by
    intro l hl
    obtain ⟨r, e, hr⟩ := hp₁.exists_end_centre l
    refine ⟨r, e, hr, ?_, ?_⟩
    · rw [← hL]
      cases e
      · exact .inr ⟨r, 0, 0, le_rfl, zero_le_one, by norm_num, by simp [endGerm]⟩
      · exact .inr ⟨r, 1, 0, zero_le_one, le_rfl, by norm_num, by simp [endGerm]⟩
    · rw [hr]
      rcases hl with rfl | rfl
      · exact ⟨(0, cableCentre _ k), ⟨⟨le_rfl, hρ.le⟩, hcm⟩, by
          rw [P.cable_finSigma]; simp [cableStrand]⟩
      · exact ⟨(0, cableCentre _ k'), ⟨⟨le_rfl, hρ.le⟩, hcm'⟩, by
          rw [P.cable_finSigma]; simp [cableStrand]⟩
  obtain ⟨r, e, -, hre⟩ := hcentre _ (.inl rfl)
  obtain ⟨hsub, hothers⟩ := hp₁.isolated_arc hconn.2 hCclosed (hL.symm ▸ inter_subset_left)
    (hL.symm ▸ hU) hre
  let M : Set F.2.1.toBordismB.carrier := (fun σ => a₁ r (σ, 0)) '' Icc 0 1
  have hM₀ : M ⊆ coreLines b₁ a₁ := fun x hx => mem_iUnion.2 ⟨.inr r, hx⟩
  have hMC : M ⊆ C := by
    rintro _ ⟨σ, hσ, rfl⟩
    exact hsub _ ⟨hσ, by norm_num⟩
  have hM₁ : ∀ q ∈ coreLines b₁ a₁, q ∈ C → q ∈ M := by
    intro q hq hqC
    obtain ⟨y, σ, hσ, rfl⟩ := mem_iUnion.1 hq
    by_cases hy : y = .inr r
    · subst hy; exact ⟨σ, hσ, rfl⟩
    · exact absurd hqC (hothers y hy σ hσ 0 (by norm_num))
  -- the window
  set lo := min (B.α * r₀ + B.β) (B.α * r₁ + B.β)
  set hi := max (B.α * r₀ + B.β) (B.α * r₁ + B.β)
  have hlohi : ∀ x, x ∈ Icc lo hi ↔ ∃ q ∈ Icc r₀ r₁, B.α * q + B.β = x := by
    intro x
    constructor
    · intro hx
      refine ⟨(x - B.β) / B.α, ?_, by field_simp [B.α_ne_zero]; ring⟩
      rcases lt_or_gt_of_ne B.α_ne_zero with hα | hα
      · have e1 : lo = B.α * r₁ + B.β := min_eq_right (by nlinarith)
        have e2 : hi = B.α * r₀ + B.β := max_eq_left (by nlinarith)
        rw [e1, e2] at hx
        constructor
        · rw [le_div_iff_of_neg hα]; linarith [hx.2]
        · rw [div_le_iff_of_neg hα]; linarith [hx.1]
      · have e1 : lo = B.α * r₀ + B.β := min_eq_left (by nlinarith)
        have e2 : hi = B.α * r₁ + B.β := max_eq_right (by nlinarith)
        rw [e1, e2] at hx
        constructor
        · rw [le_div_iff₀ hα]; linarith [hx.1]
        · rw [div_le_iff₀ hα]; linarith [hx.2]
    · rintro ⟨q, hq, rfl⟩
      rcases le_total 0 B.α with hα | hα
      · exact ⟨(min_le_left _ _).trans (by nlinarith [hq.1]),
          le_max_of_le_right (by nlinarith [hq.2])⟩
      · exact ⟨(min_le_right _ _).trans (by nlinarith [hq.2]),
          le_max_of_le_left (by nlinarith [hq.1])⟩
  have hlo : B.u < lo := lt_min (B.line _ ⟨le_rfl, hr01⟩).2.1 (B.line _ ⟨hr01, le_rfl⟩).2.1
  have hhi : hi < B.v := max_lt (B.line _ ⟨le_rfl, hr01⟩).2.2 (B.line _ ⟨hr01, le_rfl⟩).2.2
  have hrect : ∀ q : ℝ × ℝ, q.2 ∈ Icc r₀ r₁ →
      F.2.1.toBordismB.outCollar (Manifold.halfLineMk q.1, P.interval i₀ q.2) =
        F.2.1.toBordismB.outCollar (Manifold.halfLineMk q.1, B.χ !₂[B.α * q.2 + B.β, 0]) :=
    fun q hq => by rw [(B.line _ hq).1]
  have hCeq : C = F.2.2.1 ∩ (fun q : ℝ × ℝ => F.2.1.toBordismB.outCollar
      (Manifold.halfLineMk q.1, B.χ !₂[q.2, 0])) '' (Icc 0 ρ ×ˢ Icc lo hi) := by
    refine congrArg (F.2.2.1 ∩ ·) (Subset.antisymm ?_ ?_)
    · rintro _ ⟨q, ⟨hq1, hq2⟩, rfl⟩
      exact ⟨(q.1, B.α * q.2 + B.β), ⟨hq1, (hlohi _).2 ⟨_, hq2, rfl⟩⟩, (hrect q hq2).symm⟩
    · rintro _ ⟨q, ⟨hq1, hq2⟩, rfl⟩
      obtain ⟨t, ht, e⟩ := (hlohi _).1 hq2
      refine ⟨(q.1, t), ⟨hq1, ht⟩, ?_⟩
      dsimp only
      rw [← e]
      exact hrect (q.1, t) ht
  obtain ⟨φo, Q, h₀, hφo, ⟨hh0, hh1⟩, hQ1, hQm, hlow, hhigh, hsurj, hoff, hmeet⟩ :=
    exists_turnbackChart hg B.chart B.chart_injective hlo ((min_le_left _ _).trans
      (le_max_left _ _)) hhi B.depth_pos B.contMDiffOn B.injOn B.interior_point B.positive B.window
      hρ hLc hCeq hU
  -- the coordinates in the gluing
  let φ : Space → X.toBordismB.carrier := φo
  have hφl : IsLocalDiffeomorph (𝓡 3) (𝓡∂ (2 + 1)) ∞ φ := fun q =>
    (show IsLocalDiffeomorphAt (𝓡 3) (Canon.collarModel 2) ∞ φo q from
      Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
        BoundarylessManifold.isInteriorPoint (.of_forall fun r => hφo.2.1 r)
        (hφo.bijective_mfderiv q)).comp _ _
      (X.toBordismB.toOtherDiffeomorph.symm.isLocalDiffeomorph (φo q))
  have hch : IsSeamChart j₁ j₂ B.χ B.ψ B.u B.v φ Q h₀ :=
    ⟨hg, B.interior_point, hφo.1.injective, hφl.contMDiff, hh0, hh1, hQ1, fun x => (hQm x).1,
      hlow, hhigh⟩
  have hsurj2 : ∀ x ∈ Icc lo hi, ∀ σ, 1 ≤ σ → σ ≤ 2 + ρ → ∃ y, Q x y = σ := fun x hx σ h1 h2 =>
    hsurj x hx σ ⟨by linarith, h2⟩ h1
  have hflatC : ∀ q ∈ C, ∃ w : ℝ × ℝ, w.1 ∈ Ioo B.u B.v ∧ φ (flatPt w) = j₁ q := by
    intro q hq
    rw [hCeq] at hq
    obtain ⟨-, ⟨σ, x⟩, ⟨hσ, hx⟩, rfl⟩ := hq
    obtain ⟨y, hy⟩ := hsurj2 x hx (2 + σ) (by linarith [hσ.1]) (by linarith [hσ.2])
    refine ⟨(x, y), ⟨hlo.trans_le hx.1, hx.2.trans_lt hhi⟩, ?_⟩
    rw [hch.high_flat (w := (x, y)) (by linarith [hσ.1]), hy]
    simp
  have hinC : ∀ q ∈ F.2.2.1, j₁ q ∈ range φ → q ∈ C := fun q hq hr => by
    obtain ⟨q', hq', he⟩ := hmeet.subset ⟨mem_image_of_mem j₁ hq, hr⟩
    exact hg.injective_left he ▸ hq'
  have hcore₁ : coreLines b₁ a₁ ⊆ F.2.2.1 := by
    rw [← hL]
    refine iUnion_subset ?_
    rintro (l | l) _ ⟨σ, hσ, rfl⟩
    exacts [.inl ⟨l, σ, 0, by norm_num, rfl⟩, .inr ⟨l, σ, 0, hσ.1, hσ.2, by norm_num, rfl⟩]
  obtain ⟨Y, T', hY, hT', hT'1, hpic⟩ := B.exists_picture hk hch hφo.1.isEmbedding
    (fun x hx => by
      refine hsurj2 x ?_ 2 (by norm_num) (by linarith)
      have hm := B.window_ends.subset (show x ∈ ({B.x i.castSucc, B.x i.succ} : Set ℝ) from hx)
      rcases hm with rfl | rfl
      exacts [(hlohi _).2 ⟨_, hcm, rfl⟩, (hlohi _).2 ⟨_, hcm', rfl⟩])
    (fun x hx y => hoff x hx y) (isCompact_Icc.image_of_continuousOn
      ((hp₁.2.2.1 r).continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        fun σ hσ => ⟨hσ, by norm_num⟩))
    (isPreconnected_Icc.image _ ((hp₁.2.2.1 r).continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn fun σ hσ => ⟨hσ, by norm_num⟩))
    hM₀ (fun q hq hr => hM₁ q hq (hinC q (hcore₁ hq) hr)) (fun q hq => hflatC q (hMC hq))
    (fun l hl => by
      obtain ⟨r', e', hr', hC'⟩ := hcentre l hl
      rw [← hr']
      exact hM₁ _ (endGerm_mem_coreLines b₁ a₁ r' e') hC')
  -- the depth
  obtain ⟨δs, hδs, hδs'⟩ := exists_between (show (0 : ℝ) < min (min δ₁ B.δ₂)
    (min (1 / 4) (min (ρ / B.κ) (min (B.depth / B.κ) (1 / B.κ)))) from
      lt_min (lt_min hδ₁ B.δ₂_pos) (lt_min (by norm_num) (lt_min (div_pos hρ B.κ_pos)
        (lt_min (div_pos B.depth_pos B.κ_pos) (one_div_pos.2 B.κ_pos)))))
  simp only [lt_min_iff, lt_div_iff₀ B.κ_pos] at hδs'
  obtain ⟨⟨hs₁, hs₂⟩, hs₄, hsρ, hsd, hs1⟩ := hδs'
  have hprod₁ : ∀ j e l, (∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a₁ j) e (0, t) =
      F.2.1.toBordismB.outCollar (Manifold.halfLineMk 0, P.cable l t)) →
      ∀ σ ∈ Icc (0 : ℝ) δs, ∀ t ∈ Icc (-1 : ℝ) 1,
        endGerm (a₁ j) e (σ, t) = productEnd F.2.1.toBordismB.outCollar (P.cable l) B.κ (σ, t) :=
    fun j e l h σ hσ => hprod₁' j e l (fun t ht => (hend₁ j e t ht).symm.trans (h t ht)) σ
      ⟨hσ.1, hσ.2.trans hs₁.le⟩
  -- the glued bands
  obtain ⟨W', hW'φ, hunion⟩ := B.exists_bands hg hch.injective hp₁ (δs := δs) fun j hj =>
    B.seamFieldData hk hch hφl hp₁ hprod₁ hδs hs₂ hs₄ (by linarith) (by linarith) (ρ := ρ)
      (by linarith)
      (fun y => by
        by_cases hy : y = .inr r
        · subst hy
          refine .inl fun σ hσ => ?_
          filter_upwards [(isOpen_interior.prod isOpen_Ioo).mem_nhds
            (show ((σ, 0) : ℝ × ℝ) ∈ interior (coreDom (.inr r : Fin n₁ ⊕ Fin m₁)) ×ˢ
              Ioo (-1 : ℝ) 1 from ⟨hσ, by norm_num⟩)] with q hq
          obtain ⟨w, -, hw⟩ := hflatC _ (hsub q ⟨interior_subset (s := Icc (0 : ℝ) 1) hq.1,
            Ioo_subset_Icc_self hq.2⟩)
          exact ⟨flatPt w, (IsSeamChart.flatPt_apply _).2.2, hw⟩
        · refine .inr fun σ hσ hr => hothers y hy σ (interior_subset hσ) 0 (by norm_num) ?_
          exact hinC _ (hcore₁ (mem_iUnion.2 ⟨y, σ, interior_subset hσ, rfl⟩)) hr)
      (fun t ht σ h1 h2 => hsurj2 _ ((hlohi _).2 ⟨t, ht, rfl⟩) σ h1 h2)
      (fun q hq hr => by
        obtain ⟨-, p, hp, hpq⟩ := hinC q (hL ▸ hq) hr
        exact ⟨p, hp.2, hpq⟩) hj
  choose nn c' hb' hc' using hunion
  let LX : ι → _root_.Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier := fun j =>
    ⟨bandSet (c' j), nn j, c' j, hb' j, rfl⟩
  choose z hz using fun j => exists_isExtendedValue p A X (LX j)
  have hval : ∀ j ∈ s, PointFilling.testValue p A (⟨E', N, K j⟩ : Test P) F = z j := fun j hj =>
    PointFilling.testValue_eq hp hA ⟨X, LX j, j₁, j₂, hX, hL ▸ (hc' j hj).1, hz j⟩
  -- the relation
  have hpos : ∀ l, (0 : ℝ) < (![1, (Y + 1) / 2, 1] : Fin 3 → ℝ) l := fun l => by
    fin_cases l <;> simp
    linarith
  have hφ' := hφo.comp_axisAffine hpos !₂[0, (Y - 1) / 2, 0]
  have hrange : range (φo ∘ axisAffine ![1, (Y + 1) / 2, 1] !₂[0, (Y - 1) / 2, 0]) = range φo := by
    refine (Function.Surjective.range_comp ?_ φo)
    intro q
    refine ⟨WithLp.toLp 2 fun l => (q l - (!₂[0, (Y - 1) / 2, 0] : Space) l) /
      (![1, (Y + 1) / 2, 1] : Fin 3 → ℝ) l, ?_⟩
    ext l
    simp [axisAffine, mul_div_cancel₀ _ (hpos l).ne']
  have hrel' : ∑ j ∈ s, (a j * δ ^ PlanarMatching.loopCount (D j) (capAt i)) •
      diagram δ ((D j).comp (capAt i)) = 0 := by
    rw [Preadditive.sum_comp] at hrel
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) hrel
    rw [Linear.smul_comp, Canon.TL.diagram_comp, smul_smul]
  have hsum := sum_mul_value_eq_zero (X := X) hp hA hδA hδ s
    (fun j => a j * δ ^ PlanarMatching.loopCount (D j) (capAt i))
    (z := z) (K := LX) (fun j _ => hz j) (b := c') (fun j _ => hb' j) (fun j _ => rfl)
    hφ'
    (W := W') (fun j hj => (hc' j hj).2.1)
    (fun w => by
      let A' : Space → Space := axisAffine ![1, (Y + 1) / 2, 1] !₂[0, (Y - 1) / 2, 0]
      let g := X.toBordismB.toOtherDiffeomorph
      have hd : HasFDerivAt A' (Canon.Skein.axisScale ![1, (Y + 1) / 2, 1]) (flatPt w) :=
        (Canon.Skein.axisScale _).hasFDerivAt.add_const _
      have hvv : Canon.Skein.axisScale ![1, (Y + 1) / 2, 1] vertical = vertical := by
        ext l
        fin_cases l <;> simp [vertical]
      show W' (φ (A' (flatPt w))) = _
      rw [hW'φ]
      have h1 : mfderiv (𝓡 3) (Canon.collarModel 2) (φo ∘ A') (flatPt w) vertical =
          mfderiv (𝓡 3) (Canon.collarModel 2) φo (A' (flatPt w)) vertical := by
        rw [mfderiv_comp _ ((hφo.2.1 _).mdifferentiableAt (by simp))
          hd.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, hd.fderiv]
        exact congrArg _ hvv
      have h2 : mfderiv (𝓡 3) (Canon.collarModel 2) (g ∘ φ) (A' (flatPt w)) vertical =
          mfderiv (𝓡∂ (2 + 1)) (Canon.collarModel 2) g (φ (A' (flatPt w)))
            (mfderiv (𝓡 3) (𝓡∂ (2 + 1)) φ (A' (flatPt w)) vertical) := by
        rw [mfderiv_comp _ ((g.contMDiff _).mdifferentiableAt (by simp))
          ((hφl.contMDiff _).mdifferentiableAt (by simp))]
        rfl
      exact (h2.symm.trans h1.symm))
    B.abs_x₀ (fun l => B.abs_x _) B.x₀_injective
    (Canon.Skein.BoxAlgebra.injective_besideCap B.x_injective)
    (fun j => (D j).comp (capAt i)) hT' hT'1
    (fun j hj => by
      refine (congrArg (fun t => Canon.Skein.BoxAlgebra.coreSet (c' j) ∩ t) hrange).trans ?_
      rw [(hc' j hj).2.2]
      exact hpic j hj)
    (fun j hj j' hj' => by
      refine (congrArg (fun t => Canon.Skein.BoxAlgebra.coreSet (c' j) \ t) hrange).trans
        (Eq.trans ?_ (congrArg (fun t => Canon.Skein.BoxAlgebra.coreSet (c' j') \ t) hrange).symm)
      rw [(hc' j hj).2.2, (hc' j' hj').2.2]
      have hmv : ∀ j ∈ s, ∀ j' ∈ s, ∀ v ∈ coreLines (B.b j) (B.a j), j₂ v ∉ range φo →
          v ∈ coreLines (B.b j') (B.a j') := by
        intro j hj j' hj' v hv hr
        by_cases hm : v ∈ B.ψ '' {q | q 1 < 2}
        · obtain ⟨w, ⟨hw, hw2⟩, rfl⟩ := (B.flat j hj).subset ⟨hv, hm⟩
          rcases hw with hw | hw
          · exfalso
            obtain ⟨Kp, O, hT, hK, hO, -⟩ := (B.tangle j hj).exists_pieces
            have hw1 : w.2 ≤ 1 := by
              rw [hT] at hw
              rcases hw with hw | hw <;> obtain ⟨o, ho⟩ := mem_iUnion.1 hw
              exacts [((hK o).2.2.2.2 w ho).1.2, ((hO o).2.2 w ho).2.le]
            have hQ := hch.stretch_eq w.1 w.2 hw1
            refine hr ⟨flatPt w, (hch.low_flat (by rw [hQ]; linarith)).trans ?_⟩
            rw [hQ]
            rfl
          · exact ((B.flat j' hj').superset ⟨w, ⟨.inr hw, hw2⟩, rfl⟩).1
        · exact ((B.agree j hj j' hj').subset ⟨hv, hm⟩).1
      ext x
      constructor <;> rintro ⟨⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩, hr⟩
      exacts [⟨.inl ⟨q, hq, rfl⟩, hr⟩, ⟨.inr ⟨q, hmv j hj j' hj' q hq hr, rfl⟩, hr⟩,
        ⟨.inl ⟨q, hq, rfl⟩, hr⟩, ⟨.inr ⟨q, hmv j' hj' j hj q hq hr, rfl⟩, hr⟩])
    hrel'
  refine Eq.trans (Finset.sum_congr rfl fun j hj => ?_) hsum
  rw [hval j hj, add_zero, pow_add]
  field_simp

end WRT

end
