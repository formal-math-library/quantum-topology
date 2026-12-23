/-
Lemmas only: the value of the curves near the shifted conormal of a knot, for flat structures.
-/
import Canon.Lemmas.Algebra.LaurentSeriesSpecialize
import Canon.Lemmas.BareCurves.Brane.FlatOpen
import Canon.Lemmas.BareCurves.Brane.PathValue
import Canon.Lemmas.BareCurves.Path.FlatConfined
import Canon.Lemmas.BareCurves.Tube.Partitions
import Canon.Lemmas.BareCurves.Value.FormValue

/-!
# The value in the flat part

The curves at the start of the path of almost complex structures lie in the flat part of the
cotangent bundle.  Their boundary is a link in the ring, and their value is the sum of the coloured
invariants of the knot with the closed idempotents.

## Main results

* `BareCurves.value_flatPart`: the value of a curve.
* `BareCurves.IsTubePath.exists_isValue_flatPart`: the value of the curves.
-/

open AlgebraicTopology Homfly KnotContact Manifold Metric Set SkeinCount Topology
open scoped ContDiff LaurentSeries RealInnerProductSpace

noncomputable section

namespace BareCurves

variable {K K₁ : SpaceKnot} {b g φ : ℝ → ℝ} {N N' : ℝ → Space} {β r r₁ κ h₀ A s δ R : ℝ}
  {J : ℝ → EndoField Phase Phase} {V' : Set Phase} {ξ : Space → Space}
  {closes : C(Circle, OrientedFrameBundle (thickeningOrientation phaseRegion)) → Prop}
  {closes₁ : C(Circle, OrientedFrameBundle (thickeningOrientation Annulus.region)) → Prop}
  {j : SkeinCount.thickening Annulus.region → flatPart R h₀}
  {σ₀ σ' : SymplecticForm 𝓘(ℝ, Phase) (flatPart R h₀)}
  {hF : SkeinCount.thickening Annulus.region ≤ SkeinCount.thickening phaseRegion}

/-- **The value of a curve in the flat part** that bounds the link `D`. -/
theorem value_flatPart (h : IsConormalFrame K b g N N') (hκ : 0 < κ) (hh : 0 < h₀)
    (hJ : ∀ q, h₀ ≤ ‖q.2‖ → J 0 q = slopeStructure (κ * ‖q.2‖))
    (hψ : IsOpenPart closes₁ σ₀ (slopeField κ) j closes phase (J 0) (phaseBrane K b g N N')
      Subtype.val (includeSurface hF)) {S : ChainSystem phasePart J (phaseBrane K b g N N')}
    (hS : IsSheetSystem K b g N N' ξ r₁ S) {z : Scalarsˣ}
    (hz : (z : Scalars) = ↑rootVar - ↑rootVar⁻¹) {M P Φ} (hΦ : IsPhaseValue M P Φ)
    {u : BareMap (range j)} (hu : IsClean Phase u) (hu' : IsEdgeHolomorphic (slopeField κ) u.toFun)
    (hr : u ∈ BareMap.reduced (range j)) {D : ClosedLink Annulus.region}
    (hD : IsBoundaryLink j (fun _ => vertical) u.toFun D) :
    S.value ![rootVar ^ M, framingVar] z 1 Φ (0, hψ.push u) =
      (((rootVar ^ (M * sheetHits (U := SkeinCount.thickening (ball 0 (1 / 2))) (zeroSheet ξ)
          (zeroSheet (-ξ)) fun p => (u.toFun p : Phase)) : Scalarsˣ) : Scalars) *
        HahnSeries.single (-eulerCharacteristic u.carrier) (LaurentPolynomial.T
          (sheetHits (U := SkeinCount.thickening Annulus.region) (conormalSheet K b g N N' r₁ 0)
            (conormalSheet K b g N N' (-r₁) 0) fun p => (u.toFun p : Phase)))) • linkClass D := by
  have hi := isSmoothEmbedding_phaseBrane h
  obtain ⟨hS, hS'⟩ := hS
  -- the boundary link
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := D.2
  let L : ClosedLink phaseRegion :=
    ⟨D.1, h1, h2, h3, h4, h5, fun i t ht => hF (h6 i t ht), fun i t => hF (h7 i t), h8⟩
  have hL : IsBoundaryLink (phaseBrane K b g N N') (fun _ => vertical) (hψ.push u).toFun L := by
    obtain ⟨γ, h1, h2, h3, h4⟩ := hD
    refine ⟨γ, h1, h2, h3, fun i t => ?_⟩
    obtain ⟨m, hm, h5, h6⟩ := h4 i t
    exact ⟨includeSurface hF m, (hψ.comm m).symm.trans (congrArg Subtype.val hm), h5, h6⟩
  -- the direction of the chains
  have h9 (m : SkeinCount.thickening phaseRegion)
      (hm : phaseBrane K b g N N' m ∈ range (hψ.push u).toFun) :
      ∃ c : ℝ, 0 < c ∧ S.direction (0, 0) m = c • vertical := by
    obtain ⟨p, hp⟩ := hm
    obtain ⟨m, -, rfl⟩ := hψ.exists_eq _ _ hp
    have h1 : phasePart (includeSurface hF m).1 ≠ 0 := fun h1 => by
      have h2 : ‖shadow (m : EuclideanSpace ℝ (Fin 3))‖ < 3 / 4 := by
        by_contra h2
        exact one_ne_zero ((if_neg h2).symm.trans h1)
      linarith [(Annulus.mem_thickening_region.1 m.2).1]
    have h2 : h₀ < ‖(phaseBrane K b g N N' (includeSurface hF m)).2‖ := by
      rw [← hp]
      exact (u.toFun p).2.2
    have h3 := slopeStructure_vertical h (κ * ‖(phaseBrane K b g N N' (includeSurface hF m)).2‖) h1
      (hi.contMDiff.mdifferentiableAt (by simp))
    refine hS' 0 (includeSurface hF m) vertical 0 _
      (div_pos (h.shift_pos (torusCoord 0 (includeSurface hF m)).1).2
        (mul_pos hκ (hh.trans h2))) ?_
    simp only [Real.smoothTransition.zero, if_neg h1]
    rw [hJ _ h2.le]
    exact h3.trans (add_eq_left.2 (map_zero _)).symm
  obtain ⟨h10, h11⟩ := hS 0 (hψ.push u)
  rw [Real.smoothTransition.zero] at h11
  rw [S.value_eq eventually_phasePart_eq' hi (hz ▸ hΦ.isSkeinValue) (hψ.isClean_push hu)
    (hψ.isEdgeHolomorphic_comp hu') hr h9 hL, hΦ.apply_eq_linkClass (D := D) rfl,
    Fin.prod_univ_two, h10, h11, Units.val_mul, Units.val_mul, coe_zpow_eq_single hz]
  refine congrArg (· • linkClass D) ?_
  have h12 (n : ℤ) : ((framingVar ^ n : Scalarsˣ) : Scalars) =
      HahnSeries.single 0 (LaurentPolynomial.T n) := LaurentSeries.val_varUnit_zpow ℚ n
  rw [mul_left_comm]
  refine congrArg₂ (· * ·) (congrArg Units.val (zpow_mul ..).symm) ?_
  rw [Matrix.cons_val_one, Matrix.cons_val_fin_one, h12, HahnSeries.single_mul_single, add_zero,
    one_mul]
  rfl

/-- **The value of the curves in the flat part**, also for near forms: the sum over the partitions
`μ` of the coloured invariants `H μ` of the knot with the closed idempotents `W μ`, up to a power of
`z`. -/
theorem IsTubePath.exists_isValue_flatPart (hJ : IsTubePath K b g N N' φ K₁ β r κ h₀ A s δ J V')
    (h : IsConormalFrame K b g N N') (hφ : IsParameter K b φ K₁ β) (hξ : IsDualField K N N' ξ)
    (hκ : 0 < κ) (hh : 0 < h₀) (hR : r + 2 / κ ≤ R) (hcl : IsSpinTest closes)
    (hcl₁ : ∀ c, closes ((OrientedFrameBundle.pushMap (preserves_includeSurface hF).2
      ((preserves_includeSurface hF).1.of_le (by simp)) rfl).comp c) ↔ closes₁ c)
    {closes' : C(Circle, OrientedFrameBundle (thickeningOrientation tubeRegion)) → Prop}
    (hcl' : IsTubeTest K N N' b g φ K₁ β closes closes')
    {Ψ : YoungDiagram → YoungDiagram → ℚ⸨X⸩} (hΨ : IsTubeCount closes' Ψ)
    (hΨ' : ∀ μ : YoungDiagram, Ψ μ μ = 1 ∧
      ∀ ν : YoungDiagram, μ.card = ν.card → μ ≠ ν → Ψ μ ν = 0) :
    ∃ r₀ > 0, ∀ r₁ ∈ Ioo 0 r₀, ∀ {j : SkeinCount.thickening Annulus.region → flatPart R h₀}
      {σ₀ σ' : SymplecticForm 𝓘(ℝ, Phase) (flatPart R h₀)},
      (∀ m, (j m : Phase) = conormalPoint K b g N N' 0 0 0 (torusCoord 0 m)) →
      (∀ q (v w : Phase), σ₀.toFun q ![v, w] = phaseForm ![v, w]) →
      IsNearForm σ₀ (slopeField κ) σ' → σ'.IsLagrangianEmbedding (𝓡 3) j →
      ∀ {M : ℤ} {L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1},
      IsBackwards K N L → ∀ {W : YoungDiagram → CountSkein Annulus.region}
        {H : YoungDiagram → Scalars},
        (∀ μ, Annulus.IsIdempotentClosure 1 framingVar⁻¹ rootVar μ (W μ)) →
        (∀ μ, IsColouredInvariant (rootVar ^ M)⁻¹ rootVar L μ (H μ)) →
        ∀ k : ℕ, k * (2 * Real.pi * β) ≤ A → ∀ m : ℤ, ∃ n₀ : ℤ, ∀ n ≤ n₀,
          ∀ (V : Type) [AddCommGroup V] [Module ℚ V] (π : CountSkein Annulus.region →+ V),
          (∀ x ∈ orderSubgroup Annulus.region m, π x = 0) → ∃ f : BareMap (range j) → V,
            (∀ u, IsClean Phase u → IsEdgeHolomorphic (slopeField κ) u.toFun →
              u ∈ BareMap.reduced (range j) → ∀ D,
                IsBoundaryLink j (fun _ => vertical) u.toFun D → f u =
                  π ((((rootVar ^ (M * sheetHits (U := SkeinCount.thickening (ball 0 (1 / 2)))
                      (zeroSheet ξ) (zeroSheet (-ξ)) fun p => (u.toFun p : Phase)) : Scalarsˣ) :
                        Scalars) * HahnSeries.single (-eulerCharacteristic u.carrier)
                    (LaurentPolynomial.T (sheetHits (U := SkeinCount.thickening Annulus.region)
                      (conormalSheet K b g N N' r₁ 0) (conormalSheet K b g N N' (-r₁) 0)
                        fun p => (u.toFun p : Phase)))) • linkClass D)) ∧
            IsValue closes₁ (areaClass σ₀ (k * (2 * Real.pi * β))) n σ' (slopeField κ) f
              (π (∑ᶠ μ ∈ {μ : YoungDiagram | μ.card = k}, H μ • W μ)) := by
  have hz : ((isUnit_rootVar_sub_inv.unit : Scalarsˣ) : Scalars) = ↑rootVar - ↑rootVar⁻¹ := rfl
  obtain ⟨r₀, hr₀, h1⟩ := hJ.exists_isValue h hφ hξ hcl hcl' hΨ hz
  refine ⟨r₀, hr₀, fun r₁ hr₁ j σ₀ σ' hj hσ₀ hσ' hL' M L hL W H hW hH k hk m => ?_⟩
  obtain ⟨S, hS, h2⟩ := h1 r₁ hr₁
  obtain ⟨P, Φ, hΦ⟩ := exists_isPhaseValue M
  obtain ⟨T, hT, -⟩ := hH ⊥
  obtain ⟨c, h3⟩ := exists_sum_sub_mem_orderSubgroup hT hΨ' k M hW hH
  obtain ⟨G, hG⟩ := exists_isBraidValue hT M k
  obtain ⟨n₀, h4⟩ := h2 hΦ hT hL hG hk (m + c)
  refine ⟨min n₀ (1 - m), fun n hn V _ _ π hπ => ?_⟩
  have hπ' (x) (hx : x ∈ orderSubgroup Annulus.region (1 - n)) : π x = 0 :=
    hπ x (orderSubgroup_antitone _ (by have := hn.trans (min_le_right _ _); omega) hx)
  obtain ⟨w, hw, -, hw'⟩ := h4 n (hn.trans (min_le_left _ _)) V π hπ'
  -- the sum over the partitions
  have h5 := hπ _ (h3 m G hG w hw')
  rw [map_sub, sub_eq_zero, Finsupp.sum, map_sum] at h5
  rw [Finsupp.sum, Finset.sum_congr rfl fun p _ => ?_, h5] at hw
  swap
  · let : Module ℚ (CountSkein Annulus.region) :=
      .compHom _ ((HahnSeries.C : _ →+* Scalars).comp LaurentPolynomial.C)
    have h6 (x : CountSkein Annulus.region) :
      w p • x = (HahnSeries.C (LaurentPolynomial.C (w p)) : Scalars) • x := rfl
    rw [← map_rat_smul π, h6, smul_smul, ← mul_assoc, HahnSeries.C_apply,
      HahnSeries.single_mul_single, zero_add, mul_one]
  -- the flat part
  have hψ := isOpenPart_flatPart hh hF hj hσ₀ hJ.eq_slopeStructure hcl₁
  refine ⟨fun u => π (S.value ![rootVar ^ M, framingVar] _ 1 Φ (0, hψ.push u)),
    fun u hu hu' hr D hD => congrArg π
      (value_flatPart h hκ hh hJ.eq_slopeStructure hψ hS hz hΦ hu hu' hr hD), ?_⟩
  obtain ⟨K₀, hK₀, hK₀R, ε, hε, h6⟩ := hJ.exists_isConfined_flatPart hκ hh hR hk n
  have hp := (hJ.isAdmissiblePath h hcl).const 0
  have h7 : IsCurveValue (fun _ => J 0) (phaseBrane K b g N N') (thickeningOrientation phaseRegion)
      fun q => π (S.value ![rootVar ^ M, framingVar] isUnit_rootVar_sub_inv.unit 1 Φ (0, q.2)) :=
    (hΦ.isCurveValue h (S.comp (τ := fun _ => 0) contDiff_const) hz).map π
  have h8 (u : BareMap (range (phaseBrane K b g N N'))) (hu : eulerCharacteristic u.carrier < n) :
      π (S.value ![rootVar ^ M, framingVar] isUnit_rootVar_sub_inv.unit 1 Φ (0, u)) = 0 :=
    hπ' _ (orderSubgroup_antitone _ (show 1 - n ≤ -eulerCharacteristic u.carrier by omega)
      (hΦ.value_mem_orderSubgroup S hz (0, u)))
  have : Nonempty (SkeinCount.thickening phaseRegion) :=
    ⟨⟨discInverse 0, mem_thickening_phaseRegion.2 (.inl (norm_shadow_discInverse_lt 0))⟩⟩
  have : Nonempty (flatPart R h₀) := ⟨j (Classical.arbitrary _)⟩
  have hA (u v : BareMap (range (phaseBrane K b g N N')))
      (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Phase) ∞ u.toFun) (hv : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Phase) ∞ v.toFun)
      (A) (huA : HasClass _ u.toFun A) (hvA : HasClass _ v.toFun A) : area u phase = area v phase :=
    area_eq_of_hasClass isSmoothRetract_self isSmoothRetract_opens hp.isLagrangianEmbedding hu hv
      huA hvA
  have hK₀R' : K₀ ⊆ range (Subtype.val : flatPart R h₀ → Phase) := by rwa [Subtype.range_val]
  have h9 := IsValue.comp_push hp isSmoothRetract_self isSmoothRetract_opens hψ hK₀ hε h6 hK₀
    hK₀R' (fun u hu hn ha => (h6 u _ (fun p => isWithin_self (hJ.isTamed 0) ε _ _) hu hn
      ((exists_mem_areaClass_iff hA _ hu.1).2 ha)).1) h7 h8 hw
  -- the other form
  exact h9.of_isNearForm (hp.of_isOpenPart fun _ => hψ)
    (fun q v w => (hσ₀ q _ _).trans ((phaseForm_slopeStructure
      (mul_pos hκ (hh.trans q.2.2)).ne' v w).trans (hσ₀ q v w).symm)) hσ' hL'
    ((hψ.isOpenEmbedding.isInducing.isCompact_preimage_iff hK₀R').2 hK₀)
    (ε := min (ε / 4) (1 / 2)) (by positivity)
    (hψ.isConfined_preimage (hp.isSmoothFamily 0).isAlmostComplexStructure (hJ.isTamed 0) hε h6
      fun u hu => (hψ.exists_mem_areaClass_iff hA _ hu).1)
    (h7.comp_push fun _ => hψ) fun u hu => h8 (hψ.push u) hu

end BareCurves
