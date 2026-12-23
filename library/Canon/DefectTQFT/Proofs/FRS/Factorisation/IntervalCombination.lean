/-
The factorisation along an interval.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.IntervalFactorisation
import Canon.DefectTQFT.Proofs.FRS.Factorisation.IntervalNetworks.MatchedDouble
import Canon.DefectTQFT.Proofs.FRS.Factorisation.IntervalNetworks.Networks
import Canon.DefectTQFT.Proofs.FRS.Factorisation.IntervalSquash.ColumnJoin
import Canon.DefectTQFT.Proofs.FRS.Factorisation.IntervalSquash.Glued
import Canon.DefectTQFT.Proofs.FRS.Factorisation.IntervalSquash.Shown
import Canon.DefectTQFT.Proofs.FRS.Factorisation.StripMap
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Band.RestPatch
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CapQuotient.Exists
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Column.Edge
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.HandlePicture.Levelled

/-!
# Factorisation along an interval

The networks of the interval identity, the gluing of their fillings along the caps and the join of
the two caps to the turned picture of the edge give that the sum over the fields on the interval
of the glued values is a correlator of the uncut sheet.

## Main results

* `DefectTQFT.FRS.isCorrelator_sum_intervalGluing`: the factorisation along an interval.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj RibbonGraphB DGGPR BordismB Set Filter Function
open DefectTQFT.FlatDisc
open DefectTQFT.FrobeniusNetwork (coaction pairing)
open scoped Manifold ContDiff Topology

noncomputable section

universe v

namespace DefectTQFT.FRS

variable {k : Type v} [Field k] {C : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {A : C} [FrobeniusObj A] {X : WorldSheet k A}
  {f : ℝ × ℝ → X.carrier} {r₀ : ℝ} {M N : Mod C A}

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] in
/-- The curves of a good drawing between two pairs of strip ends stay in the unit square. -/
theorem _root_.RibbonGraphB.PlanarCurves.IsGood.curve_mem_unitSquare_stripEnds {G : RibbonGraphB}
    {col : G.Colouring C} {P₀ : PlanarCurves G} {M N : C}
    (hgood : P₀.IsGood col (stripEnds M N) (stripEnds M N)) (i : Fin G.ribbons) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : P₀.curve i s ∈ unitSquare := by
  by_cases h : ∀ e, G.IsFree (i, e) → s ≠ RibbonGraphB.level e
  · have h0 := hgood.mem i s hs h
    exact ⟨Ioo_subset_Icc_self h0.1, Ioo_subset_Icc_self h0.2⟩
  push Not at h
  obtain ⟨e, he, rfl⟩ := h
  obtain ⟨top, p, hp, -, -, hpt, -⟩ := hgood.free (i, e) he
  rw [hpt]
  have hp' : p ∈ (stripEnds M N).pts := by cases top <;> exact hp
  refine ⟨?_, by cases top <;> simp [RibbonGraphB.level]⟩
  rcases mem_stripEnds_iff.1 hp' with rfl | rfl <;> norm_num

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] in
/-- A good drawing with straight coupons stands upright in the middle slice. -/
theorem _root_.RibbonGraphB.PlanarCurves.IsGood.plaque_upright {G : RibbonGraphB}
    {col : G.Colouring C} {P₀ : PlanarCurves G} {M N : C}
    (hgood : P₀.IsGood col (stripEnds M N) (stripEnds M N))
    {T₁ : Diagram (stripEnds M N) (stripEnds M N)} (hT₁ : T₁.shape = P₀.shape col)
    (hacross : ∀ d, ∀ z ∈ unitSquare, fderiv ℝ (P₀.across d) z (0, 1) = 0)
    (d : Fin (T₁.ofShape _ hT₁).graph.coupons) (z : ℝ × ℝ) (hz : z ∈ unitSquare) :
    ((T₁.ofShape _ hT₁).plaque d z).1 = 1 / 2 ∧
      ∃ s : ℝ, 0 < s ∧ fderiv ℝ ((T₁.ofShape _ hT₁).plaque d) z (0, 1) = (0, 0, s) := by
  refine ⟨rfl, P₀.high d, hgood.high_pos d, ?_⟩
  have h1 := ((hgood.contDiff_across d).differentiable (by simp) z).hasFDerivAt
  have h2 : HasFDerivAt (fun x : ℝ × ℝ => P₀.low d + P₀.high d * x.2)
      (P₀.high d • ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
    (hasFDerivAt_snd.const_mul (P₀.high d)).const_add _
  rw [show (T₁.ofShape _ hT₁).plaque d = fun x => ((1 / 2 : ℝ), P₀.across d x,
    P₀.low d + P₀.high d * x.2) from rfl,
    ((hasFDerivAt_const (1 / 2 : ℝ) z).prodMk (h1.prodMk h2)).fderiv]
  simp [hacross d z hz]

omit [RigidCategory C] in
/-- The figure of a cut sheet without the stubs at the poles is its part off the half-discs
together with the pictures of the caps without the stubs. -/
theorem eq_rest_sup_caps {U U' : C} {ψ : boundaryFields k M N U} {ψ' : boundaryFields k N M U'}
    {Y : IntervalCut X f r₀ M N U U' ψ ψ'}
    {F : Set (Σ x : Y.sheet.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
        TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C) ×
      Set ((unitSquare → Y.sheet.carrier × ℝ) × Arrow C)}
    {L : Bool → Set ((ℝ × ℝ) × (ℝ × ℝ) × C)}
    {Q : Bool → Set ((unitSquare → ℝ × ℝ) × Arrow C)} {w t : ℝ}
    (hsY : ∀ b, IsShownOver (Y.capRegion w b) F (Y.cap b ∘ capPlanePoint b) (L b) (Q b))
    (ht : t ≤ 1) (hw : 0 ≤ w) :
    ({z ∈ F.1 | z.1 ∉ ⋃ b, (fun σ => (Y.cap b (0, side b * (1 - σ)), (0 : ℝ))) '' Ico 0 t},
        F.2) =
      figureOver (⋃ b, Y.capRegion w b)ᶜ F ⊔
        (⋃ b, {z ∈ planarRibbons (Y.cap b ∘ capPlanePoint b) (L b) | z.1 ∉ ⋃ b,
            (fun σ => (Y.cap b (0, side b * (1 - σ)), (0 : ℝ))) '' Ico 0 t},
          ⋃ b, planarCoupons (Y.cap b ∘ capPlanePoint b) (Q b)) := by
  have hin : ∀ z : Y.sheet.carrier × ℝ,
      z ∈ (⋃ b, (fun σ => (Y.cap b (0, side b * (1 - σ)), (0 : ℝ))) '' Ico 0 t) →
      z.1 ∈ ⋃ b, Y.capRegion w b := by
    intro z hz
    obtain ⟨b, σ, hσ, rfl⟩ := mem_iUnion.1 hz
    have h1 : σ ≤ 1 := hσ.2.le.trans ht
    refine mem_iUnion.2 ⟨b, (0, side b * (1 - σ)), ⟨?_, ?_⟩, rfl⟩
    · show (0 : ℝ) ^ 2 + (side b * (1 - σ)) ^ 2 ≤ 1
      rcases side_eq b with e' | e' <;> rw [e'] <;> nlinarith [hσ.1]
    · show -w ≤ side b * (side b * (1 - σ))
      rcases side_eq b with e' | e' <;> rw [e'] <;> nlinarith [hσ.1]
  conv_lhs => rw [eq_sup_of_shownOver hsY]
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) rfl
  · rintro ⟨hz | hz, hn⟩
    · exact Or.inl hz
    · obtain ⟨b, hb⟩ := mem_iUnion.1 hz
      exact Or.inr (mem_iUnion.2 ⟨b, hb, hn⟩)
  · rintro (hz | hz)
    · exact ⟨Or.inl hz, fun hn => hz.2 (hin _ hn)⟩
    · obtain ⟨b, hb, hn⟩ := mem_iUnion.1 hz
      exact ⟨Or.inr (mem_iUnion.2 ⟨b, hb⟩), hn⟩

/-- **The factorisation along an interval.** -/
theorem isCorrelator_sum_intervalGluing [IsAlgClosed k] {d : k} (Z : RTTheory k θ d)
    (hθ : TensorCat.IsModular k θ) (hd : d ^ 2 = TensorCat.premodularDim k θ)
    (hA : TensorCat.IsSpecialSymmetricFrobenius k θ A) (hμΔ : Δ[A] ≫ μ[A] = 𝟙 A)
    (hW : ∀ (W : WorldSheet k A) (Wd : Double W), ∃! x, IsCorrelator Z Wd x)
    {I : Type} [Fintype I] (U : I → C) (bar : I → I) (e : ∀ i, U i ≅ ((U (bar i))ᘁ : C))
    [∀ i, Simple (U i)] (huniq : ∀ S : C, Simple S → ∃! i, Nonempty (S ≅ U i))
    (hf : IsIntervalCollar X f r₀ M N) (Xd : Double X)
    {P : ∀ i, boundaryFields k M N (U i) →ₗ[k] boundaryFields k N M (U (bar i)) →ₗ[k] k}
    (hP : ∀ i, IsBoundaryPairing Z (e i) (P i))
    {G : ∀ i, boundaryFields k M N (U i) →ₗ[k] boundaryFields k N M (U (bar i)) →ₗ[k]
      Z.obj Xd.surface}
    (hG : ∀ i ψ ψ' w, w = G i ψ ψ' ↔ IsIntervalValue Z Xd f r₀ (e i) ψ ψ' w)
    {n : I → ℕ} (b : ∀ i, Module.Basis (Fin (n i)) k (boundaryFields k M N (U i)))
    (b' : ∀ i, Module.Basis (Fin (n i)) k (boundaryFields k N M (U (bar i))))
    (hb : ∀ i α β, P i (b i α) (b' i β) = (Pi.single α 1 : _ → k) β) :
    IsCorrelator Z Xd
      (∑ i, TensorCat.ribbonScalarDim k θ (U i) • ∑ α, G i (b i α) (b' i α)) := by
  have := hθ.1.1
  obtain ⟨w, c, Γ, r, q, P₀, cX, NX, gX, ⟨hc, hcr, hwr, hcw, hw⟩, hΓ, hdomB, hdom, hr, hq, hoff,
    ⟨hgood, hacross, hval⟩, hNX, hX, hmove, houtside, hsX, hY⟩ :=
    exists_intervalNetworks hθ.1.2 hf Xd
  set a : ℝ := 4 * w / (9 * c) with ha_def
  have ha : 3 / 2 ≤ a := by
    rw [ha_def, le_div_iff₀ (by positivity)]
    linarith
  have hw0 : 0 ≤ w := by linarith
  set B : Set X.carrier := f '' closedBand w
  set FX := (NX.strandFigure Xd.height, NX.couponFigure)
  have hB : ∀ p ∈ columnRect, Γ p ∈ B := fun p hp => by
    obtain ⟨h1, h2⟩ := hp
    have hz : |3 * (3 * c / 4) * (p.2 - 1 / 2)| ≤ w := by
      rw [abs_mul, abs_of_pos (by positivity)]
      nlinarith [abs_le.2 ⟨show -(3 / 2) ≤ p.2 - 1 / 2 by linarith [h2.1],
        show p.2 - 1 / 2 ≤ 3 / 2 by linarith [h2.2]⟩]
    refine ⟨_, ⟨?_, by rwa [abs_neg]⟩, (hΓ p).symm⟩
    show (8 / 5 * (p.1 - 1 / 2)) ^ 2 + (-(3 * (3 * c / 4) * (p.2 - 1 / 2))) ^ 2 ≤ 1
    nlinarith [h1.1, h1.2, abs_le.1 hz, hw]
  -- the embedded column
  obtain ⟨δ, hδ, hmap⟩ := exists_isSpaceMap_columnMap Xd Γ
  obtain ⟨U₀, -, hΦ⟩ := hmap δ (right_mem_Ioc.2 hδ)
  -- the drawing of the edge
  obtain ⟨T₁, hT₁⟩ := hgood.exists_diagram (isCentred_stripEnds M.X N.X)
    (isCentred_stripEnds M.X N.X)
  set col := edgeColouring (coaction A M.X) (coaction A N.X) (pairing A)
  set T₀ := T₁.ofShape _ hT₁ with hT₀
  have hshape : T₀.shape = P₀.shape col := by rw [hT₀, T₁.ofShape_eq, hT₁]
  have hcurve := fun i s (hs : s ∈ Icc (0 : ℝ) 1) => hgood.curve_mem_unitSquare_stripEnds i hs
  have hsplit := hsX.eq_bandRest_sup (G := T₀) (sq := P₀.square) (δ := δ) (fun _ _ _ => rfl)
    (strandFigure_of_shape (fun _ => rfl) hshape)
    (fun x hx => by
      obtain ⟨i, s, hs, α, -, rfl⟩ := mem_iUnion.1 hx
      exact hcurve i s hs) hδ ha
  obtain ⟨hR₁, hR₂⟩ := bandRest_notMem (δ := δ) (F := pushRead gX FX) hB hdomB
  -- one filling of the sheet
  obtain ⟨W, j, ρ₀, δ₀, hWj, had⟩ := exists_isAdaptedTo Xd cX
  obtain ⟨GX, hGX, hGX₂⟩ := (hX W j ρ₀ δ₀ hWj had).exists_graph hWj
  obtain ⟨jm, hjm, hread₀⟩ := hmove W j hWj
  refine isCorrelator_sum_intervalGluing_of_fillings hθ hd hA hμΔ U bar e huniq hW hP hG b b' hb
    hΦ hR₁ hR₂ (T₀ := T₀) (hgood.plaque_upright hT₁ hacross) (hval T₀ hshape)
    (W₀ := ⟨W, GX, 0⟩) ⟨rfl, j, NX, hWj, hNX, hGX, hGX₂⟩
    ⟨jm, hjm, ((hread₀ GX.figure).trans (congrArg (pushRead gX)
      (Prod.ext hGX hGX₂ : readFigure j GX.figure = FX))).trans hsplit⟩ fun i ψ ψ' => ?_
  obtain ⟨Y, hY⟩ := hY (U i) (U (bar i)) ψ ψ'
  obtain ⟨Q, hQs, -, hQ, hQb⟩ := Y.exists_restPatch hf
  obtain ⟨D', Pc, glue, hH, hF, hh, -⟩ := Y.exists_matched_handleData hf θ (e i) Xd Q hQs hQ hQb
  obtain ⟨cY, ν, NY, hν, hpole, hcc, hNY, hYfit, hsY, hrest⟩ := hY D' hh
    fun Q' hs' hq' hb' => hH.matches hF hf hh Q' hs' hq' hb'
  obtain ⟨S, κ, κ', m, hd', hlin⟩ := Y.exists_isSquashData hf Xd.isBoundaryDefining
    D'.isBoundaryDefining hc hcr
  have hbc : f '' closedBand c ⊆ B := image_mono fun p hp => ⟨hp.1, hp.2.trans (by linarith)⟩
  obtain ⟨W, j, GX', W', j', G', ρ, δ₁, ⟨hWj', -⟩, ⟨hW', hread⟩, hνρ, hδ₁, hvert, hmatch⟩ :=
    hd'.exists_carried_fillings hH (fun p hp => hoff p (hbc hp)) cX cY hν hpole hcc NX NY hX hYfit
  set g := (TensorCat.ribbonScalarDim k θ (U i))⁻¹ • (e i).inv
  obtain ⟨τ₀, hτ₀, hjoin⟩ := hd'.squashed_caps hθ.1.2 hlin hΓ hdom hcw hw hwr hr hq g
  set ν' := ν * ρ
  set R := 1 - r (Real.pi / 2) with hR_def
  have hR : 0 < R := by rw [hR_def]; linarith [(hr.mem (Real.pi / 2)).2]
  set δ' := min δ₁ (min (τ₀ * R / ν') (R / ν'))
  have hδ' : 0 < δ' := by positivity
  obtain ⟨N₀, hN₀⟩ := exists_isFoldedCobordism hF
  obtain ⟨GW, a', ha', s, hs, hs1, lam, hlam, haff, hvec, hfig⟩ :=
    hd'.exists_glued_filling hH Z hWj' hW' hνρ hδ'
      (fun σ hσ => hvert σ ⟨hσ.1, hσ.2.trans (min_le_left _ _)⟩)
      (fun p hp => (hmatch p hp).mono fun y hy s hs he σ hσ =>
        hy s hs he σ ⟨hσ.1, hσ.2.trans (min_le_left _ _)⟩) G' hN₀
  have hlam' : lam = 3 * c / 4 := by
    obtain ⟨x, hx, hlt, hS'⟩ : ∃ x ∈ Icc (0 : ℝ) 1, x < 1 ∧ S x = lam * (x - 1) := by
      obtain ⟨x, hx, hx'⟩ := ((haff.filter_mono nhdsWithin_le_nhds).and
        (Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num))).exists
      exact ⟨x, Ioo_subset_Icc_self hx', hx'.2, hx⟩
    exact mul_right_cancel₀ (sub_neg.2 hlt).ne (hS'.symm.trans (hlin x hx))
  set τ := ν' * s / R
  have hτ : τ ∈ Ioc 0 τ₀ := ⟨by have := hs.1; positivity, by
    rw [div_le_iff₀ hR, ← le_div_iff₀' hνρ]
    exact hs.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hτR : τ * R = ν' * s := div_mul_cancel₀ _ hR.ne'
  obtain ⟨T, hTup, hTval, hTfig⟩ := hjoin τ hτ a' ha'
  refine ⟨T, hTup, hTval, ⟨W, GW, 0⟩, rfl, ⟨j, hWj', ?_⟩, Y, D', Pc, glue, N₀,
    fillingVector Z.map Z.unit ⟨W', G', 0⟩, hH, hN₀,
    ⟨⟨W', G', 0⟩, ⟨rfl, j', NY, hW', hNY, congrArg Prod.fst hread, congrArg Prod.snd hread⟩, rfl⟩,
    hvec.symm⟩
  -- the figure
  have hstub : (⋃ b, (fun σ => (Y.cap b (0, side b * (1 - ν' * σ)), (0 : ℝ))) '' Ico 0 s) =
      ⋃ b, (fun σ => (Y.cap b (0, side b * (1 - σ)), (0 : ℝ))) '' Ico 0 (τ * R) := by
    refine iUnion_congr fun b => ?_
    rw [hτR, show Ico 0 (ν' * s) = (fun σ => ν' * σ) '' Ico 0 s by
      rw [Set.image_mul_left_Ico hνρ, mul_zero], image_image]
  set FY := (NY.strandFigure D'.height, NY.couponFigure)
  set g' := Y.squashRegion S κ κ' m
  have hFY := eq_rest_sup_caps hsY (t := τ * R) (by linarith [hτR]) hw0
  have hcoupon : {x : (unitSquare → X.carrier × ℝ) × Arrow C | x.2 = Arrow.mk g ∧
      IsSameCoupon (fun z : unitSquare => lensPoint (f ∘ flatCoord) κ
        (a' * ((z : ℝ × ℝ).1 - 1 / 2), 0,
          -(lam * ν' * (s * (2 * (z : ℝ × ℝ).2 - 1))))) x.1} =
      {x | x.2 = Arrow.mk g ∧ IsSameCoupon (fun z : unitSquare => lensPoint (f ∘ flatCoord) κ
        (a' * ((z : ℝ × ℝ).1 - 1 / 2), 0,
          -(3 * c / 4 * (τ * R * (2 * (z : ℝ × ℝ).2 - 1))))) x.1} := by
    rw [hτR, hlam']
    simp only [_root_.mul_assoc]
  rw [hfig, hread, hstub, hcoupon, hFY, pushRead_sup, sup_assoc, hTfig δ hδ, hrest,
    hd'.pushRead_rest hh hbc ?_ ?_, ← sup_assoc, ← houtside]
  · rfl
  · rintro z ⟨r', s', -, ht, α, -, β, -, γ', rfl⟩
    exact ht
  · intro x hx z
    obtain ⟨d, hd⟩ := Network.exists_plaque_of_mem_couponFigure hx
    obtain ⟨z', -, hz'⟩ := hd z
    rw [hz']

end DefectTQFT.FRS

end
