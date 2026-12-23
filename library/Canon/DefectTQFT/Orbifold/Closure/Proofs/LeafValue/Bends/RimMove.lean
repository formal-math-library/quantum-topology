/-
The move at a rim with its differential across the segment.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Bends.RimReading
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Bends.RimTurn
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.LayerMoves

/-!
# The differential of the move at a rim

The turn at a rim keeps the vectors along the plane on the two halves of the segment, and in both
straight readings a vector along the face is in that plane.  So all along the segment the move
sends a vector along the face to its shifted weights.

## Main definitions

* `FurtherProofs.Orbifold.IsRimTransversal`: the vectors along the face at a point of the segment.

## Main results

* `FurtherProofs.Orbifold.exists_shearRimMove`: the move with this differential.
-/

open Set Filter Function Topology DefectTQFT
open DefectTQFT.TetraSystem (faceDiffeo)
open FieldTheoryResults.Orbifold
open scoped Manifold ContDiff unitInterval
open Canon.StandardSurface (lift plane)
open Canon.RegularFunction (incl)
open Port (IsRegularAt)

noncomputable section

namespace FurtherProofs.Orbifold

variable {g : ℕ} {δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)} {h : 1 + g ≤ g + 2}
  {K : ℝ × ℝ × ℝ → ℂ}
  {T : TetraSystem (BordismB.cylinder (atomSurface g).surface).carrier
    ((𝓡∂ (2 + 1)).boundary (BordismB.cylinder (atomSurface g).surface).carrier)}

/-- **Across the segment at a rim.**  Near `p` the map `Θ` after the sewing is in the chart of the
rim a map through `z` that at `p` sends a vector along the face to the shifted weights at the
corners `i` off the edge and the pole and at the fresh one. -/
def IsRimTransversal (a b : Fin T.card × Fin 4) (x : RegionIndex g) (l : Fin 3) (after : Bool)
    (Δ : ℝ × ℝ → ℝ × ℝ)
    (Θ : (BordismB.cylinder (atomSurface g).surface).carrier ≃ₜ
      (BordismB.cylinder (atomSurface g).surface).carrier)
    (p z : ℝ × ℝ × ℝ) : Prop :=
  ∃ (Γ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (L : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ),
    Θ ∘ T.sew a b =ᶠ[𝓝 p] rimPlace (g := g) Δ ∘ Γ ∧ Γ p = z ∧ HasFDerivAt Γ L p ∧
      ∀ w : ℝ × ℝ × ℝ, w.2.2 = 0 → (L w).1 = 0 ∧ ∀ i, i ≠ l → i ≠ poleIdx (regionAbove x) →
        (L w).2.1 = DualModel.bary (faceDiffeo a.2 w)
            (liftPosition (poleIdx (regionAbove x)) i) - 1 / 3 ∧
          (L w).2.2 = 1 / 6 - DualModel.bary (faceDiffeo a.2 w)
            (freshPosition after (poleIdx (regionAbove x))) / 2

variable (hδ : IsRegionPattern g δ) (hK : IsRegionChart h δ K) {N : ℕ}
  (hN : ∀ x q, δ x q = referenceTriangle g N x q) {x : RegionIndex g} {l : Fin 3}
  (hx : regionAcross x l = none) (hl : l ≠ poleIdx (regionAbove x))
  {a b : Fin T.card × Fin 4} {after c : Bool}
  (ha : a.2 = liftPosition (poleIdx (regionAbove x)) l) (hb : b.2 = a.2)
  (haT : ∀ y, T.cell a.1 y =
    (doublePattern hδ hK).layerPoint after (doubleIndex g (x, c), poleIdx (regionAbove x)) y)
  (hbT : ∀ y, T.cell b.1 y =
    (doublePattern hδ hK).layerPoint after (doubleIndex g (x, !c), poleIdx (regionAbove x)) y)
include hN hx hl ha hb haT hbT

/-- **The move over a rim with its differential.**  The move of `exists_rimEdgeMove`, with the
segment in a narrower band of heights, the height changing little across against its change
along, and the vectors along the face sent to their shifted weights all along the segment. -/
theorem exists_shearRimMove (hab : T.mate a = some b) {O : Set (Fin T.card)}
    (hO : ∀ t ∈ O, ∃ x' after' c' k, ∀ y, T.cell t y =
      (doublePattern hδ hK).layerPoint after' (doubleIndex g (x', c'), k) y) :
    ∃ (Δ : ℝ × ℝ → ℝ × ℝ) (ρ κ : ℝ), 0 < ρ ∧ κ ≤ 2 ∧
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (rimPlace (g := g) Δ) 0 ∧
      (∀ᶠ s in 𝓝 (0 : ℝ), planeProfile g (Δ (0, s)) = 0) ∧
      (∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 0, ∃ q : stdSimplex ℝ (Fin 3),
        Δ (z.1 ^ 2, z.2.1) = referenceTriangle g N x q ∧ q l = z.1 ^ 2 ∧
          ∀ i, i ≠ l → i ≠ poleIdx (regionAbove x) → q i = 1 / 3 + z.2.1) ∧
      ∀ V ∈ 𝓝 (T.sew a b 0),
        ∃ (Θ : (BordismB.cylinder (atomSurface g).surface).carrier ≃ₜ
            (BordismB.cylinder (atomSurface g).surface).carrier)
          (C : Set (BordismB.cylinder (atomSurface g).surface).carrier)
          (G : (ContinuousMap.id _).Homotopy
            (Θ : C((BordismB.cylinder (atomSurface g).surface).carrier,
              (BordismB.cylinder (atomSurface g).surface).carrier)))
          (γ : ℝ → ℝ × ℝ × ℝ),
          IsCompact C ∧ C ⊆ V ∧
          (∀ t y, y ∉ C ∨ y ∈ (𝓡∂ (2 + 1)).boundary
              (BordismB.cylinder (atomSurface g).surface).carrier → G (t, y) = y) ∧
          (∀ y, (y ∉ C ∨ ∃ t ∈ O, y ∈ T.chart t '' DualModel.openTetrahedron) →
            IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ Θ y) ∧
          IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (Θ ∘ T.sew a b) 0 ∧
          γ 0 = 0 ∧ ∀ s ∈ Ioo (-ρ) ρ,
            Θ (T.sew a b (s • (0, 0, if c then -1 else 1))) = rimPlace Δ (γ s) ∧
              (|(γ s).2.2| < 1 / 24 ∧ ∀ᶠ z in 𝓝 (γ s), ∃ q : stdSimplex ℝ (Fin 3),
                Δ (z.1 ^ 2, z.2.1) = referenceTriangle g N x q ∧ q l = z.1 ^ 2 ∧
                  ∀ i, i ≠ l → i ≠ poleIdx (regionAbove x) → q i = 1 / 3 + z.2.1) ∧
              (∃ d v, 0 < d ∧ HasDerivAt γ (d, v) s ∧ ‖v‖ ≤ κ * d ∧ ∃ h > 0, HasDerivAt (fun s =>
                incl (BordismB.cylinderDiffeomorph (atomSurface g).surface
                  (rimPlace Δ (γ s))).2 2) h s ∧
                ∃ h₂, HasDerivAt (fun u => incl
                  (BordismB.cylinderDiffeomorph (atomSurface g).surface
                  (rimPlace Δ (γ s + (0, u, 0)))).2 2) h₂ 0 ∧ 4 * (κ + 1) * |h₂| * d ≤ h) ∧
              IsRimTransversal a b x l after Δ Θ (s • (0, 0, if c then -1 else 1)) (γ s) := by
  obtain ⟨Δ, φ, A, B, m, hc, hzero, hw₀, hA, hB, hAB, hφ, hp, hn, hsew, hroot, hstraight, hface,
    hA₀, hB₀⟩ :=
    exists_shearRimReading hδ hK hN hx hl ha hb (.of_forall haT) (.of_forall hbT)
  obtain ⟨W, hW, hchart⟩ := exists_chartMove hc
  obtain ⟨C, hC0, hC2, hsmooth⟩ := exists_shearRimSmoothing A B m hw₀ hA hB hAB
  have hgood : ∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 0, (|z.2.2| < 1 / 24 ∧ ∀ᶠ z' in 𝓝 z,
      ∃ q : stdSimplex ℝ (Fin 3), Δ (z'.1 ^ 2, z'.2.1) = referenceTriangle g N x q ∧
        q l = z'.1 ^ 2 ∧ ∀ i, i ≠ l → i ≠ poleIdx (regionAbove x) → q i = 1 / 3 + z'.2.1) ∧
      ∀ (γ : ℝ → ℝ × ℝ) (s d v : ℝ), γ s = (z.1, z.2.1) → 0 < d → |v| ≤ C * d →
        HasDerivAt γ (d, v) s → ∃ h > 0, HasDerivAt (rimHeight g Δ ∘ γ) h s ∧
          ∃ h₂, HasDerivAt (fun u => rimHeight g Δ (z.1, z.2.1 + u)) h₂ 0 ∧
            4 * (C + 1) * |h₂| * d ≤ h :=
    ((((continuous_abs.comp (continuous_snd.comp continuous_snd)).tendsto' (0 : ℝ × ℝ × ℝ) 0
      (by simp)).eventually (eventually_lt_nhds (by norm_num))).and hstraight.eventually_nhds).and
      (((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).tendsto' (0 : ℝ × ℝ × ℝ)
        (0 : ℝ × ℝ) rfl).eventually (eventually_height_across hc hroot hC0))
  set w₀ : ℝ × ℝ × ℝ := (0, 0, if c then -1 else 1)
  have hline : Tendsto (fun s : ℝ => s • w₀) (𝓝 0) (𝓝 0) :=
    (continuous_id.smul continuous_const).tendsto' 0 0 (zero_smul ℝ w₀)
  obtain ⟨ρ, hρ, hnear⟩ := Metric.eventually_nhds_iff.1
    ((((hline.eventually (hsew.and (hφ.eventually hW)).eventually_nhds).and
      ((hline.eventually hp.eventually_nhds).and (hline.eventually hn.eventually_nhds)))).and
      ((hline.eventually (hφ.eventually hgood)).and (((continuous_abs.comp continuous_fst).tendsto'
        (0 : ℝ × ℝ × ℝ) 0 (by simp)).comp (hφ.comp hline) |>.eventually
          (eventually_le_nhds one_pos))))
  refine ⟨Δ, ρ, C, hρ, (hC2 (1 / 3) ?_ ?_ (by rw [hA₀, hB₀])).trans (by norm_num), hc, hzero,
    hstraight, fun U hU => ?_⟩
  · rw [hA₀]; norm_num [Prod.norm_def]
  · rw [hB₀]; norm_num [Prod.norm_def]
  have hφ0 : φ 0 = 0 :=
    tendsto_nhds_unique (tendsto_pure_nhds φ 0) (hφ.mono_left (pure_le_nhds 0))
  have hD : IsClosed ((𝓡∂ (2 + 1)).boundary (BordismB.cylinder (atomSurface g).surface).carrier) :=
    ModelWithCorners.isClosed_boundary (n := ∞) (by simp)
  have hU' := inter_mem hU
    (hD.isOpen_compl.mem_nhds (TetraSystem.sew_notMem hab (Metric.mem_ball_self (by norm_num))))
  rw [hsew.self_of_nhds, comp_apply, hφ0] at hU'
  obtain ⟨r, hr, hCp, hCU, hmove⟩ := hchart _ hU'
  have hNbd : Metric.ball (0 : ℝ × ℝ × ℝ) r ∩
      {z | planeProfile g (Δ (0, z.2.1)) = 0} ∈ 𝓝 0 :=
    inter_mem (Metric.ball_mem_nhds 0 hr)
      (((continuous_fst.comp continuous_snd).tendsto' (0 : ℝ × ℝ × ℝ) 0 rfl).eventually hzero)
  obtain ⟨e, K₀, hK₀, hK₀U, hoff, hkeep₀, hreg, hspeed, hdiff, hlin⟩ :=
    hsmooth _ (inter_mem hNbd hgood)
  have hsub : K₀ ⊆ Metric.closedBall 0 r := fun z hz =>
    Metric.ball_subset_closedBall (hK₀U hz).1.1
  obtain ⟨Θ, G, hfix, hΘ, hout, hin⟩ := hmove e fun z hz => hoff z fun h => hz (hsub h)
  obtain ⟨L, hL⟩ := hlin φ hφ hp hn
  refine ⟨Θ, _, G, fun s => e (φ (s • w₀)), hCp, hCU.trans inter_subset_left,
    fun t y hy => hfix t y (hy.elim id fun hD h => (hCU h).2 hD), fun y hy => ?_, ?_,
    by simpa using hL.self_of_nhds, ?_⟩
  · by_cases hyC : y ∈ rimPlace (g := g) Δ '' Metric.closedBall 0 r
    · obtain ⟨z, hz, rfl⟩ := hyC
      refine hin z hz ?_
      by_cases hzK : z ∈ K₀
      · obtain ⟨t, ht, hyt⟩ := hy.resolve_left (fun h => h ⟨z, hz, rfl⟩)
        obtain ⟨x', after', c', k, hcell⟩ := hO t ht
        have hwall := planeProfile_ne_zero_of_mem_chart hδ hK hcell hyt
        have hne : z.1 ≠ 0 := fun h0 => hwall (by
          have hp : planeProfile g (Δ (z.1 ^ 2, z.2.1)) = 0 := by
            simpa [h0] using (hK₀U hzK).1.2
          simp only [rimPlace]
          rw [SurfacePattern.cylinderDiffeomorph_level]
          exact (congrArg (planeProfile g) (plane_sheet hp.ge)).trans hp)
        have hO : IsOpen {z : ℝ × ℝ × ℝ | z.1 ≠ 0} := isOpen_ne_fun continuous_fst continuous_const
        exact Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
          BoundarylessManifold.isInteriorPoint
          ((hO.eventually_mem hne).mono fun v hv => (hreg v hv).contDiffAt.contMDiffAt)
          (by rw [mfderiv_eq_fderiv]; exact (hreg z hne).bijective)
      · refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
          ((Diffeomorph.refl 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) ∞).isLocalDiffeomorph z) ?_
        filter_upwards [hK₀.isClosed.isOpen_compl.mem_nhds hzK] with v hv
        exact (hoff v hv).symm
    · exact hout y hyC
  · refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      ((L.toDiffeomorph.isLocalDiffeomorph 0).comp _ _
        (show IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (rimPlace (g := g) Δ) (L 0) by
          rw [map_zero]; exact hc)) ?_
    filter_upwards [hsew, hL, hφ.eventually hW] with w hw hw' hb
    show rimPlace Δ (L w) = Θ (T.sew a b w)
    rw [hw, comp_apply, hΘ _ hb, ← hw', comp_apply]
  -- the segment across the face
  set p := A w₀
  set q := B w₀
  have hp0 : 0 < p.1 := hA w₀ (hw₀ ▸ one_pos)
  have hq0 : 0 < q.1 := by simpa [q] using hB (-w₀) (by simp [hw₀])
  let Γ : ℝ → ℝ × ℝ := fun t =>
    if 0 ≤ t then (t * |t| / p.1) • p.2 else (t * |t| / q.1) • q.2
  have hΓp : ∀ t, 0 ≤ t → Γ t = (t * |t| / p.1) • p.2 := fun t ht => if_pos ht
  have hΓn : ∀ t, t ≤ 0 → Γ t = (t * |t| / q.1) • q.2 := fun t ht => by
    rcases ht.lt_or_eq with h | rfl
    · exact if_neg h.not_ge
    · simp [Γ]
  have hspeed := hspeed Γ hΓp hΓn
  have hdiff := hdiff Γ hΓp hΓn
  have hread : ∀ s ∈ Ioo (-ρ) ρ,
      Θ (T.sew a b (s • w₀)) = rimPlace Δ (e (φ (s • w₀))) ∧
        (φ (s • w₀)).2 = Γ (φ (s • w₀)).1 ∧
        (0 < s → (φ (s • w₀)).1 = √(s * p.1)) ∧
        (s < 0 → (φ (s • w₀)).1 = -√(-(s * q.1))) := fun s hs => by
    obtain ⟨⟨hsew', hsp', hsn'⟩, -⟩ := hnear (y := s) (by simpa [abs_lt] using hs)
    obtain ⟨hsw, hsW⟩ := hsew'.self_of_nhds
    have hsp := hsp'.self_of_nhds
    have hsn := hsn'.self_of_nhds
    refine ⟨by rw [hsw, comp_apply, hΘ _ hsW], ?_⟩
    set z := φ (s • w₀)
    rcases le_total 0 s with h | h
    · have e := hsp (by simpa [hw₀] using h)
      obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
      simp only [map_smul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at e₁ e₂
      have hz0 : 0 ≤ z.1 := by
        by_contra h'
        rw [abs_of_neg (not_le.1 h')] at e₁
        nlinarith [mul_nonneg h hp0.le]
      refine ⟨?_, fun _ => ?_, fun h' => absurd h h'.not_ge⟩
      · show z.2 = if 0 ≤ z.1 then _ else _
        rw [if_pos hz0, e₁, mul_div_assoc, div_self hp0.ne', mul_one]
        exact e₂
      · rw [← e₁, abs_of_nonneg hz0, Real.sqrt_mul_self hz0]
    · have e := hsn (by simpa [hw₀] using h)
      obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
      simp only [map_smul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at e₁ e₂
      have hz0 : z.1 ≤ 0 := by
        by_contra h'
        rw [abs_of_pos (not_le.1 h')] at e₁
        nlinarith [mul_nonpos_of_nonpos_of_nonneg h hq0.le]
      refine ⟨?_, fun h' => absurd h h'.not_ge, fun _ => ?_⟩
      · show z.2 = if 0 ≤ z.1 then _ else _
        rcases hz0.lt_or_eq with h' | h'
        · rw [if_neg h'.not_ge, e₁, mul_div_assoc, div_self hq0.ne', mul_one]
          exact e₂
        · have hs0 : s = 0 := by
            rw [h', zero_mul] at e₁
            exact (mul_eq_zero.1 e₁.symm).resolve_right hq0.ne'
          rw [e₂, hs0, h']
          simp
      · rw [← e₁, abs_of_nonpos hz0, show -(z.1 * -z.1) = (-z.1) * -z.1 by ring,
          Real.sqrt_mul_self (neg_nonneg.2 hz0), neg_neg]
  have hpos : ∀ s ∈ Ioo (-ρ) ρ, s ≠ 0 →
      ∃ d v, 0 < d ∧ HasDerivAt (fun s => e (φ (s • w₀))) (d, v) s ∧ ‖v‖ ≤ C * d :=
      fun s hs hs0 => by
    obtain ⟨τ, τ', hτpos, hτd, hτ0, hτ⟩ : ∃ (τ : ℝ → ℝ) (τ' : ℝ), 0 < τ' ∧ HasDerivAt τ τ' s ∧
        τ s ≠ 0 ∧ ∀ᶠ u in 𝓝 s, (φ (u • w₀)).1 = τ u := by
      rcases hs0.lt_or_gt with h | h
      · have hm : 0 < -(s * q.1) := by nlinarith
        refine ⟨fun u => -√(-(u * q.1)), _, ?_,
          (((hasDerivAt_id s).mul_const q.1).neg.sqrt hm.ne').neg,
          (neg_lt_zero.2 (Real.sqrt_pos.2 hm)).ne, ?_⟩
        · simp only [id_eq]
          rw [neg_pos]
          exact div_neg_of_neg_of_pos (by simpa using hq0) (by positivity)
        · filter_upwards [isOpen_Ioo.eventually_mem hs, eventually_lt_nhds h] with u hu hu0
          exact (hread u hu).2.2.2 hu0
      · have hm : 0 < s * p.1 := mul_pos h hp0
        refine ⟨fun u => √(u * p.1), _, ?_,
          ((hasDerivAt_id s).mul_const p.1).sqrt hm.ne', (Real.sqrt_pos.2 hm).ne', ?_⟩
        · simp only [id_eq, one_mul]
          positivity
        · filter_upwards [isOpen_Ioo.eventually_mem hs, eventually_gt_nhds h] with u hu hu0
          exact (hread u hu).2.2.1 hu0
    obtain ⟨d, v, hd, hder, hv⟩ := hspeed (τ s) hτ0
    refine ⟨d * τ', τ' • v, mul_pos hd hτpos,
      ((hder.scomp s hτd).congr_deriv
        (Prod.ext (mul_comm τ' d) rfl : τ' • (d, v) = (d * τ', τ' • v))).congr_of_eventuallyEq ?_,
      ?_⟩
    · filter_upwards [isOpen_Ioo.eventually_mem hs, hτ] with u hu hu'
      have hz : φ (u • w₀) = (τ u, Γ (τ u)) := Prod.ext hu' (hu' ▸ (hread u hu).2.1)
      simp [hz]
    · have h1 : |τ s| ≤ 1 := by
        rw [← hτ.self_of_nhds]
        exact (hnear (y := s) (by simpa [abs_lt] using hs)).2.2
      rw [max_eq_left h1, mul_one] at hv
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hτpos]
      calc τ' * ‖v‖ ≤ τ' * (C * d) := mul_le_mul_of_nonneg_left hv hτpos.le
        _ = _ := by ring
  have hkeep : ∀ s ∈ Ioo (-ρ) ρ, (e (φ (s • w₀)) : ℝ × ℝ × ℝ) ∈ _ := fun s hs => by
    show e (φ (s • w₀)) ∈ {z : ℝ × ℝ × ℝ | (|z.2.2| < 1 / 24 ∧ ∀ᶠ z' in 𝓝 z,
        ∃ q : stdSimplex ℝ (Fin 3), Δ (z'.1 ^ 2, z'.2.1) = referenceTriangle g N x q ∧
          q l = z'.1 ^ 2 ∧ ∀ i, i ≠ l → i ≠ poleIdx (regionAbove x) → q i = 1 / 3 + z'.2.1) ∧
        ∀ (γ : ℝ → ℝ × ℝ) (s d v : ℝ), γ s = (z.1, z.2.1) → 0 < d → |v| ≤ C * d →
          HasDerivAt γ (d, v) s → ∃ h > 0, HasDerivAt (rimHeight g Δ ∘ γ) h s ∧
            ∃ h₂, HasDerivAt (fun u => rimHeight g Δ (z.1, z.2.1 + u)) h₂ 0 ∧
              4 * (C + 1) * |h₂| * d ≤ h}
    -- the support is kept, so the segment stays where the foot is straight
    by_cases hz : φ (s • w₀) ∈ K₀
    · refine (hK₀U (?_ : e (φ (s • w₀)) ∈ K₀)).2
      exact of_not_not fun h => h ((e.injective (hoff _ h)).symm ▸ hz)
    · simp only [hoff _ hz]
      exact (hnear (y := s) (by simpa [abs_lt] using hs)).2.1
  -- the vectors along the face
  have htrans : ∀ s ∈ Ioo (-ρ) ρ, IsRimTransversal a b x l after Δ Θ (s • w₀)
      (e (φ (s • w₀))) := fun s hs => by
    obtain ⟨⟨hsew', hsp', hsn'⟩, -⟩ := hnear (y := s) (by simpa [abs_lt] using hs)
    have hmoved : Θ ∘ T.sew a b =ᶠ[𝓝 (s • w₀)] rimPlace (g := g) Δ ∘ (e ∘ φ) := by
      filter_upwards [hsew'] with w ⟨hw, hwW⟩
      simp only [comp_apply, hw, hΘ _ hwW]
    suffices key : ∃ L : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ, HasFDerivAt (e ∘ φ) L (s • w₀) ∧
        ∀ w, m w = 0 → (A w).1 = 0 → L w = A w by
      obtain ⟨L, hL', hLw⟩ := key
      refine ⟨e ∘ φ, L, hmoved, rfl, hL', fun w hw => ?_⟩
      obtain ⟨hm, hA₁, hweights⟩ := hface w hw
      rw [hLw w hm hA₁]
      exact ⟨hA₁, hweights⟩
    rcases ne_or_eq s 0 with hs0 | rfl
    · obtain ⟨τ, hτ0, hτ⟩ : ∃ τ, τ ≠ 0 ∧ φ (s • w₀) = (τ, Γ τ) := by
        refine ⟨_, ?_, Prod.ext rfl (hread s hs).2.1⟩
        rcases hs0.lt_or_gt with h | h
        · refine Eq.trans_ne ((hread s hs).2.2.2 h) ?_
          exact (neg_lt_zero.2 (Real.sqrt_pos.2 (by nlinarith))).ne
        · refine Eq.trans_ne ((hread s hs).2.2.1 h) ?_
          exact (Real.sqrt_pos.2 (mul_pos h hp0)).ne'
      obtain ⟨Le, hLe, hLe0⟩ := hdiff τ hτ0
      suffices key : ∃ Lφ : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ, HasFDerivAt φ Lφ (s • w₀) ∧
          ∀ w, m w = 0 → (A w).1 = 0 → Lφ w = (0, (A w).2) by
        obtain ⟨Lφ, hLφ, hLφ0⟩ := key
        refine ⟨Le.comp Lφ, HasFDerivAt.comp (s • w₀) (hτ.symm ▸ hLe) hLφ, fun w hw hw₁ => ?_⟩
        rw [ContinuousLinearMap.comp_apply, hLφ0 w hw hw₁, hLe0]
        exact Prod.ext hw₁.symm rfl
      rcases hs0.lt_or_gt with h | h
      · have hneg : m (s • w₀) < 0 := by simpa [hw₀] using h
        refine ⟨_, ((((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp
          (B : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ)).hasFDerivAt.neg.sqrt
            (neg_pos.2 (hB _ hneg)).ne').neg.prodMk ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
              (B : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ)).hasFDerivAt).congr_of_eventuallyEq ?_,
          fun w hw hw₁ => ?_⟩
        · filter_upwards [hsn', (m.continuous.tendsto _).eventually (eventually_lt_nhds hneg)]
            with w hw hm
          have h₁ := congrArg Prod.fst (hw hm.le)
          have hneg' := hB w hm
          have hz : (φ w).1 ≤ 0 := by
            by_contra h'
            rw [abs_of_pos (not_le.1 h')] at h₁
            nlinarith
          refine Prod.ext ?_ (congrArg Prod.snd (hw hm.le) :)
          show (φ w).1 = -√(-(B w).1)
          rw [← h₁, abs_of_nonpos hz, show -((φ w).1 * -(φ w).1) = -(φ w).1 * -(φ w).1 by ring,
            Real.sqrt_mul_self (neg_nonneg.2 hz), neg_neg]
        · rw [hAB w hw] at hw₁ ⊢
          simp [hw₁]
      · have hpos' : 0 < m (s • w₀) := by simpa [hw₀] using h
        refine ⟨_, ((((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp
          (A : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ)).hasFDerivAt.sqrt
            (hA _ hpos').ne').prodMk ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
              (A : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ)).hasFDerivAt).congr_of_eventuallyEq ?_,
          fun w hw hw₁ => ?_⟩
        · filter_upwards [hsp', (m.continuous.tendsto _).eventually (eventually_gt_nhds hpos')]
            with w hw hm
          have h₁ := congrArg Prod.fst (hw hm.le)
          have hpos'' := hA w hm
          have hz : 0 ≤ (φ w).1 := by
            by_contra h'
            rw [abs_of_neg (not_le.1 h')] at h₁
            nlinarith
          refine Prod.ext ?_ (congrArg Prod.snd (hw hm.le) :)
          show (φ w).1 = √((A w).1)
          rw [← h₁, abs_of_nonneg hz, Real.sqrt_mul_self hz]
        · simp [hw₁]
    · simp only [zero_smul]
      refine ⟨(L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ), L.hasFDerivAt.congr_of_eventuallyEq hL,
        fun w hw hw₁ => ?_⟩
      have hray : Tendsto (fun t : ℝ => t • w) (𝓝 0) (𝓝 0) :=
        (continuous_id.smul continuous_const).tendsto' 0 0 (zero_smul ℝ w)
      obtain ⟨t, ⟨hLt, hpt⟩, ht⟩ := ((eventually_nhdsWithin_of_eventually_nhds
        (hray.eventually (hL.and hp))).and self_mem_nhdsWithin :
          ∀ᶠ t in 𝓝[≠] (0 : ℝ), _).exists
      have hφt := hpt (by simp [hw])
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hφt
      simp only [map_smul, Prod.smul_fst, hw₁, smul_zero, mul_eq_zero, abs_eq_zero, or_self] at h₁
      have hφt' : φ (t • w) = A (t • w) := Prod.ext (by simp [h₁, hw₁]) h₂
      rw [comp_apply, hkeep₀ _ h₁, hφt', map_smul, map_smul] at hLt
      exact smul_right_injective _ ht hLt.symm
  suffices hspeed : ∀ s ∈ Ioo (-ρ) ρ,
      ∃ d v, 0 < d ∧ HasDerivAt (fun s => e (φ (s • w₀))) (d, v) s ∧ ‖v‖ ≤ C * d by
    intro s hs
    obtain ⟨d, v, hd, hder, hv⟩ := hspeed s hs
    refine ⟨(hread s hs).1, (hkeep s hs).1, ⟨d, v, hd, hder, hv, ?_⟩, htrans s hs⟩
    obtain ⟨h, hh, hroot, h₂, hacross, hle⟩ := (hkeep s hs).2
      (fun s => ((e (φ (s • w₀))).1, (e (φ (s • w₀))).2.1)) s d v.1 rfl hd
      ((norm_fst_le v).trans hv)
      (hder.fst.prodMk hder.snd.fst)
    have hheight : ∀ z, incl (BordismB.cylinderDiffeomorph (atomSurface g).surface
        (rimPlace Δ z)).2 2 = rimHeight g Δ (z.1, z.2.1) := fun z => by
      simp only [rimPlace, rimHeight]
      rw [SurfacePattern.cylinderDiffeomorph_level]
    refine ⟨h, hh, hroot.congr_of_eventuallyEq (.of_forall fun u => hheight _), h₂,
      hacross.congr_of_eventuallyEq (.of_forall fun u => ?_), hle⟩
    simp [hheight]
  intro s hs
  rcases ne_or_eq s 0 with hs0 | rfl
  · exact hpos s hs hs0
  -- at the face the move is linear
  have hev : (fun s : ℝ => e (φ (s • w₀))) =ᶠ[𝓝 0] fun s => s • L w₀ := by
    filter_upwards [hline.eventually hL] with u hu
    simp only [comp_apply] at hu
    simp [hu]
  obtain ⟨u, hu, hu0⟩ : ∃ u, (u ∈ Ioo (-ρ) ρ ∧ (fun s : ℝ => e (φ (s • w₀))) =ᶠ[𝓝 u]
      fun s => s • L w₀) ∧ u ≠ 0 :=
    (((eventually_nhdsWithin_of_eventually_nhds
      ((isOpen_Ioo.eventually_mem hs).and hev.eventuallyEq_nhds)).and
      self_mem_nhdsWithin : ∀ᶠ u in 𝓝[≠] (0 : ℝ), _)).exists
  obtain ⟨d, v, hd, hder, hv⟩ := hpos u hu.1 hu0
  have hd' : (d, v) = L w₀ := (hder.congr_of_eventuallyEq hu.2.symm).unique (by
    simpa using (hasDerivAt_id u).smul_const (L w₀))
  exact ⟨d, v, hd, ((by simpa using (hasDerivAt_id (0 : ℝ)).smul_const (L w₀) :
    HasDerivAt (fun s : ℝ => s • L w₀) (L w₀) 0).congr_deriv hd'.symm).congr_of_eventuallyEq
      hev, hv⟩

end FurtherProofs.Orbifold

end
