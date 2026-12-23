/-
Cutting the tubes out of the glued space and out of the four-torus.
-/
import Canon.Lemmas.CassonGordon.Signature.OpenPiece
import Canon.Lemmas.CassonGordon.Signature.TubeCut
import Canon.Lemmas.CassonGordon.Trefoil.CapGluing
import Canon.Lemmas.CassonGordon.Trefoil.GermLift
import Canon.Lemmas.CassonGordon.Trefoil.SignatureTorus

/-!
# The weighted signatures of the glued space off the zero tubes

Tubes `T² × D` about the zeros and the poles of the slope and about the centres of the caps
carry no weighted signature, and the glued space off the core of the caps is the four-torus off
the cores about the poles.  So off the zero tubes of the radius of the germs the glued space has
the weighted signatures of the four-torus.

## Main definitions

* `Knot.CassonGordon.Hex.pairHomeomorph`: the four-torus as a product of plane tori.
* `Knot.CassonGordon.Hex.zeroDisc`, `Knot.CassonGordon.Hex.poleDisc`,
  `Knot.CassonGordon.Hex.capDiscLift`: the discs of the three kinds of tubes.
* `Knot.CassonGordon.Hex.poleFree`: the part of the torus off the cores about the poles.
* `Knot.CassonGordon.Hex.closedChainOrientation`: an orientation of the glued space on chains.

## Main results

* `Knot.CassonGordon.Hex.signatureOn_weighted_offZeroTubes`.
-/

open Set Filter Function Topology Complex Metric AlgebraicTopology Pointwise
open scoped Real PeriodPair Manifold ContDiff
open Manifold (FlatTorus)
open Manifold.FlatTorus (proj)

noncomputable section

namespace Knot.CassonGordon.Hex

/-! ### Tubes in the torus -/

/-- The four-torus as the product of two plane tori. -/
def pairHomeomorph : FlatTorus 2 × FlatTorus 2 ≃ₜ FlatTorus 4 where
  toFun p := join₄ p.1 p.2
  invFun q := (fibre (d := 2) q, base q)
  left_inv p := Prod.ext (fibre_join₄ _ _) (base_join₄ _ _)
  right_inv q := join₄_fibre_base q
  continuous_toFun := continuous_pi fun i => by
    fin_cases i
    · exact ((continuous_apply (0 : Fin 2)).comp continuous_fst :
        Continuous fun p : FlatTorus 2 × FlatTorus 2 => p.1 0)
    · exact ((continuous_apply (1 : Fin 2)).comp continuous_fst :
        Continuous fun p : FlatTorus 2 × FlatTorus 2 => p.1 1)
    · exact ((continuous_apply (0 : Fin 2)).comp continuous_snd :
        Continuous fun p : FlatTorus 2 × FlatTorus 2 => p.2 0)
    · exact ((continuous_apply (1 : Fin 2)).comp continuous_snd :
        Continuous fun p : FlatTorus 2 × FlatTorus 2 => p.2 1)
  continuous_invFun := continuous_fibre.prodMk continuous_base

/-- Three disjoint open discs of the plane torus give a tube in the product. -/
theorem isOpenEmbedding_discTube {J : Type} [TopologicalSpace J] [DiscreteTopology J]
    {g : J → ball (0 : ℂ) 1 → FlatTorus 2} (hc : ∀ j, Continuous (g j))
    (ho : ∀ j, IsOpenMap (g j))
    (hinj : ∀ i j z w, g i z = g j w → i = j ∧ z = w) :
    IsOpenEmbedding fun x : (FlatTorus 2 × J) × ball (0 : ℂ) 1 => (x.1.1, g x.1.2 x.2) := by
  have hG : IsOpenEmbedding fun x : J × ball (0 : ℂ) 1 => g x.1 x.2 := by
    refine .of_continuous_injective_isOpenMap
      (continuous_prod_of_discrete_left.2 fun j => hc j)
      (fun a b h => Prod.ext (hinj _ _ _ _ h).1 (hinj _ _ _ _ h).2) fun U hU => ?_
    have h : (fun x : J × ball (0 : ℂ) 1 => g x.1 x.2) '' U =
        ⋃ j, g j '' {z | (j, z) ∈ U} := by
      ext p
      simp only [mem_image, mem_iUnion, Prod.exists, mem_ofPred_eq]
    rw [h]
    exact isOpen_iUnion fun j => ho j _ (hU.preimage (Continuous.prodMk_right j))
  exact (IsOpenEmbedding.id.prodMap hG).comp
    (Homeomorph.prodAssoc (FlatTorus 2) J (ball (0 : ℂ) 1)).isOpenEmbedding

/-- A map of the disc with a complex derivative nowhere zero is open into the plane torus. -/
theorem isOpenMap_classOf_comp {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (ball 0 1))
    (hd : ∀ z ∈ ball (0 : ℂ) 1, deriv f z ≠ 0) :
    IsOpenMap fun z : ball (0 : ℂ) 1 => classOf (f z) := by
  refine isOpenMap_classOf.comp (isOpenMap_iff_nhds_le.2 fun z => ?_)
  rw [← ((hf z z.2).hasStrictDerivAt).map_nhds_eq (hd z z.2),
    ← map_nhds_subtype_coe_eq_nhds z.2 (isOpen_ball.mem_nhds z.2), map_map]
  rfl

/-- A scaled section has no critical point. -/
theorem deriv_scaled_ne_zero {f F : ℂ → ℂ} {c r : ℝ} (hc : 0 < c) (hcr : c ≤ r)
    (hf : AnalyticOnNhd ℂ f (ball 0 r)) (hF : ∀ w ∈ ball (0 : ℂ) r, AnalyticAt ℂ F (f w))
    (hFf : ∀ w ∈ ball (0 : ℂ) r, F (f w) = w) :
    AnalyticOnNhd ℂ (fun z => f ((c : ℂ) * z)) (ball 0 1) ∧
      ∀ z ∈ ball (0 : ℂ) 1, deriv (fun z => f ((c : ℂ) * z)) z ≠ 0 := by
  have hmem : ∀ z ∈ ball (0 : ℂ) 1, (c : ℂ) * z ∈ ball (0 : ℂ) r := fun z hz => by
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hc]
    exact lt_of_lt_of_le (mul_lt_of_lt_one_right hc hz) hcr
  refine ⟨fun z hz => (hf _ (hmem z hz)).comp (analyticAt_const.mul analyticAt_id),
    fun z hz h => ?_⟩
  have h1 : HasDerivAt (fun z => f ((c : ℂ) * z)) 0 z :=
    h ▸ ((hf _ (hmem z hz)).comp (analyticAt_const.mul analyticAt_id)).differentiableAt.hasDerivAt
  have h2 : HasDerivAt (fun z => F (f ((c : ℂ) * z))) (deriv F (f (c * z)) * 0) z :=
    (hF _ (hmem z hz)).differentiableAt.hasDerivAt.comp z h1
  have h3 : HasDerivAt (fun z => F (f ((c : ℂ) * z))) (c : ℂ) z :=
    ((hasDerivAt_id z).const_mul (c : ℂ)).congr_of_eventuallyEq
      (Filter.mem_of_superset (isOpen_ball.mem_nhds hz) fun w hw => hFf _ (hmem w hw))
      |>.congr_deriv (mul_one _)
  exact ofReal_ne_zero.2 hc.ne' ((h3.unique h2).trans (mul_zero _))

/-! ### The zero tubes -/

theorem four_mul_germRadius_le : 4 * germRadius ≤ sections.r :=
  four_mul_germRadius_lt.le.trans capRadius_le

theorem norm_four_mul_lt (z : ball (0 : ℂ) 1) :
    ‖((4 * germRadius : ℝ) : ℂ) * z‖ < 4 * germRadius := by
  have h := germRadius_pos
  rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  exact mul_lt_of_lt_one_right (by positivity) (mem_ball_zero_iff.1 z.2)

/-- The discs about the zeros of the slope. -/
def zeroDisc (j : Fin 3) (z : ball (0 : ℂ) 1) : FlatTorus 2 :=
  classOf (sections.φ j (((4 * germRadius : ℝ) : ℂ) * z))

theorem slope_zeroDisc (j : Fin 3) (z : ball (0 : ℂ) 1) :
    slope (zeroDisc j z) = ((4 * germRadius : ℝ) : ℂ) * z := by
  rw [zeroDisc, slope_classOf]
  exact sections.ratio_φ j _
    (mem_ball_zero_iff.2 ((norm_four_mul_lt z).trans_le four_mul_germRadius_le))

theorem mem_slopeDomain_zeroDisc (j : Fin 3) (p : FlatTorus 2) (z : ball (0 : ℂ) 1) :
    join₄ p (zeroDisc j z) ∈ SlopeDomain := by
  rw [mem_slopeDomain, base_join₄, zeroDisc, classOf, proj_eq_zero_iff, wpd_proj,
    ContinuousLinearEquiv.apply_symm_apply]
  exact sections.φ_mem j _
    (mem_ball_zero_iff.2 ((norm_four_mul_lt z).trans_le four_mul_germRadius_le))

theorem exists_zeroTube : ∃ T : C((FlatTorus 2 × Fin 3) × ball (0 : ℂ) 1, SlopeDomain),
    IsOpenEmbedding T ∧
      (∀ x, ‖slope (base (T x : FlatTorus 4))‖ = 4 * germRadius * ‖(x.2 : ℂ)‖) ∧
      ∀ a : SlopeDomain, ‖slope (base (a : FlatTorus 4))‖ < 4 * germRadius → a ∈ range T := by
  have hε := germRadius_pos
  have hg : ∀ j, Continuous (zeroDisc j) ∧ IsOpenMap (zeroDisc j) := fun j => by
    obtain ⟨h1, h2⟩ := deriv_scaled_ne_zero (f := sections.φ j) (F := ratio)
      (c := 4 * germRadius) (by positivity) four_mul_germRadius_le (sections.analytic_φ j)
      (fun w hw => analyticAt_ratio (sections.φ_mem j w hw)) (sections.ratio_φ j)
    exact ⟨continuous_classOf.comp (continuousOn_iff_continuous_domRestrict.1 h1.continuousOn),
      isOpenMap_classOf_comp h1 h2⟩
  have hemb := pairHomeomorph.isOpenEmbedding.comp
    (isOpenEmbedding_discTube (fun j => (hg j).1) (fun j => (hg j).2) fun i j z w h => by
      have hs := congrArg slope h
      rw [slope_zeroDisc, slope_zeroDisc] at hs
      obtain rfl : z = w := Subtype.ext
        (mul_left_cancel₀ (ofReal_ne_zero.2 (by positivity : (4 * germRadius : ℝ) ≠ 0)) hs)
      exact ⟨four_mul_germRadius_injective (norm_four_mul_lt z).le h, rfl⟩)
  let T : C((FlatTorus 2 × Fin 3) × ball (0 : ℂ) 1, SlopeDomain) :=
    ⟨fun x => ⟨join₄ x.1.1 (zeroDisc x.1.2 x.2), mem_slopeDomain_zeroDisc _ _ _⟩,
      hemb.continuous.subtype_mk _⟩
  refine ⟨T, IsOpenEmbedding.of_comp _ SlopeDomain.isOpen.isOpenEmbedding_subtypeVal hemb,
    fun x => ?_, fun a ha => ?_⟩
  · show ‖slope (base (join₄ x.1.1 (zeroDisc x.1.2 x.2)))‖ = _
    rw [base_join₄, slope_zeroDisc, norm_mul, norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
  · set s := slope (base (a : FlatTorus 4))
    obtain ⟨j, hj⟩ : ∃ j, base (a : FlatTorus 4) = classOf (sections.φ j s) := by
      by_cases h0 : s = 0
      · simp only [h0, sections.φ_zero]
        show ∃ j, _ = fixedPoint j
        rw [fixedPoint_eq]
        by_cases hb : base (a : FlatTorus 4) = 0
        · exact ⟨0, hb⟩
        have hd := (mem_slopeDomain.1 a.2).resolve_left hb
        have hw : wp (base (a : FlatTorus 4)) = 0 := by
          by_contra hw
          exact slope_ne_zero_iff.2 ⟨hb, hw, hd⟩ h0
        rcases (wp_eq_zero_iff hb).1 hw with h | h
        exacts [⟨1, h⟩, ⟨2, h⟩]
      · exact sections.small _ h0 (ha.trans_le four_mul_germRadius_le)
    refine ⟨((fibre (d := 2) (a : FlatTorus 4), j),
      ⟨((4 * germRadius : ℝ) : ℂ)⁻¹ * s, mem_ball_zero_iff.2 ?_⟩), Subtype.ext ?_⟩
    · rw [norm_mul, norm_inv, norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
        inv_mul_lt_one₀ (by positivity)]
      exact ha
    · show join₄ _ (classOf (sections.φ j _)) = (a : FlatTorus 4)
      rw [mul_inv_cancel_left₀ (ofReal_ne_zero.2 (by positivity : (4 * germRadius : ℝ) ≠ 0)),
        ← hj, join₄_fibre_base]

/-! ### The pole tubes -/

/-- The part of the torus off the cores about the poles. -/
def poleFree : TopologicalSpace.Opens (FlatTorus 4) :=
  ⟨Subtype.val '' {a : SlopeDomain | ‖slope (base (a : FlatTorus 4))‖ < 4 / capRadius},
    SlopeDomain.isOpen.isOpenMap_subtype_val _
      (isOpen_lt contMDiff_slope_base.continuous.norm continuous_const)⟩

theorem mem_poleFree {q : FlatTorus 4} :
    q ∈ poleFree ↔ q ∈ SlopeDomain ∧ ‖slope (base q)‖ < 4 / capRadius :=
  ⟨by rintro ⟨a, ha, rfl⟩; exact ⟨a.2, ha⟩, fun h => ⟨⟨q, h.1⟩, h.2, rfl⟩⟩

theorem norm_capRadius_mul_lt (z : ball (0 : ℂ) 1) : ‖(capRadius : ℂ) * z‖ < capRadius := by
  rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos capRadius_pos]
  exact mul_lt_of_lt_one_right capRadius_pos (mem_ball_zero_iff.1 z.2)

/-- The discs about the poles of the slope. -/
def poleDisc (j : Fin 3) (z : ball (0 : ℂ) 1) : FlatTorus 2 :=
  turn^[(j : ℕ)] (classOf (sections.ψ (omega ^ (j : ℕ) * ((capRadius : ℂ) * z))))

theorem omega_pow_mul_mem (j : ℕ) (z : ball (0 : ℂ) 1) :
    omega ^ j * ((capRadius : ℂ) * z) ∈ ball (0 : ℂ) sections.r := by
  rw [mem_ball_zero_iff, norm_mul, norm_pow, norm_omega, one_pow, one_mul]
  exact (norm_capRadius_mul_lt z).trans_le capRadius_le

theorem slope_poleDisc (j : Fin 3) (z : ball (0 : ℂ) 1) :
    slope (poleDisc j z) = ((capRadius : ℂ) * z)⁻¹ := by
  rw [poleDisc, slope_turn_iterate, slope_classOf, sections.ratio_ψ _ (omega_pow_mul_mem _ z),
    mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ omega_ne_zero), one_mul]

theorem exists_poleTube : ∃ T : C((FlatTorus 2 × Fin 3) × ball (0 : ℂ) 1, FlatTorus 4),
    IsOpenEmbedding T ∧ (∀ x, (T x ∈ SlopeDomain ↔ (x.2 : ℂ) ≠ 0) ∧
      ‖slope (base (T x))‖ = (capRadius * ‖(x.2 : ℂ)‖)⁻¹) ∧
      ∀ q : FlatTorus 4, (q ∈ SlopeDomain → capRadius⁻¹ < ‖slope (base q)‖) → q ∈ range T := by
  have hR := capRadius_pos
  have hg : ∀ j, Continuous (poleDisc j) ∧ IsOpenMap (poleDisc j) := fun j => by
    have ht : IsOpenMap (turn^[(j : ℕ)]) := by
      induction (j : ℕ) with
      | zero => exact IsOpenMap.id
      | succ k ih =>
        rw [iterate_succ]
        refine ih.comp (fun s hs => ?_)
        rw [show turn '' s = (turn ∘ turn) ⁻¹' s from congrFun (image_eq_preimage_of_inverse
          (f := turn) (g := turn ∘ turn) (fun p => turn_turn_turn p) fun p => turn_turn_turn p) s]
        exact hs.preimage (continuous_turn.comp continuous_turn)
    let F : ℂ → ℂ := fun w => periods.derivWeierstrassP w / ℘[periods] w
    have hne : ∀ w ∈ ball (0 : ℂ) sections.r, ℘[periods] (sections.ψ w) ≠ 0 := fun w hw h => by
      have h0 := sections.ratio_ψ w hw
      rw [ratio, h, zero_div, eq_comm, inv_eq_zero] at h0
      rw [h0, sections.ψ_zero] at h
      exact analyticAt_invRatio.2.2.2 h
    have hFψ : ∀ w ∈ ball (0 : ℂ) sections.r, F (sections.ψ w) = w := fun w hw => by
      show periods.derivWeierstrassP _ / ℘[periods] _ = w
      rw [← inv_div]
      exact (congrArg (·⁻¹) (sections.ratio_ψ w hw)).trans (inv_inv w)
    obtain ⟨h1, h2⟩ := deriv_scaled_ne_zero (f := sections.ψ) (F := F)
      (c := capRadius) hR capRadius_le sections.analytic_ψ
      (fun w hw => (periods.analyticOnNhd_derivWeierstrassP _ (sections.ψ_notMem w hw)).div
        (periods.analyticOnNhd_weierstrassP _ (sections.ψ_notMem w hw)) (hne w hw))
      hFψ
    have hz : ∀ z : ball (0 : ℂ) 1, ∀ k : ℕ,
        omega ^ k * (z : ℂ) ∈ ball (0 : ℂ) 1 := fun z k => by
      rw [mem_ball_zero_iff, norm_mul, norm_pow, norm_omega, one_pow, one_mul]
      exact mem_ball_zero_iff.1 z.2
    let R : ball (0 : ℂ) 1 → ball (0 : ℂ) 1 := fun z => ⟨omega ^ (j : ℕ) * z, hz z _⟩
    have hRc : Continuous R := by fun_prop
    have hRo : IsOpenMap R := fun s hs => by
      refine isOpen_ball.isOpenEmbedding_subtypeVal.isOpen_iff_image_isOpen.2 ?_
      have h := (Homeomorph.mulLeft₀ (omega ^ (j : ℕ))
        (pow_ne_zero _ omega_ne_zero)).isOpenMap _
          (isOpen_ball.isOpenMap_subtype_val s hs)
      rwa [image_image] at h ⊢
    have heq : poleDisc j = turn^[(j : ℕ)] ∘
        (fun z : ball (0 : ℂ) 1 => classOf (sections.ψ ((capRadius : ℂ) * z))) ∘ R :=
      funext fun z => by simp only [poleDisc, R, comp_apply, mul_left_comm]
    rw [heq]
    exact ⟨(continuous_turn.iterate _).comp ((continuous_classOf.comp
        (continuousOn_iff_continuous_domRestrict.1 h1.continuousOn)).comp hRc),
      ht.comp ((isOpenMap_classOf_comp h1 h2).comp hRo)⟩
  have hinj : ∀ (i j : Fin 3) z w, poleDisc i z = poleDisc j w → i = j ∧ z = w := by
    intro i j z w h
    have hs := congrArg slope h
    rw [slope_poleDisc, slope_poleDisc, inv_inj] at hs
    obtain rfl : z = w := Subtype.ext (mul_left_cancel₀ (ofReal_ne_zero.2 hR.ne') hs)
    exact ⟨eq_of_poleSection_eq (i := (i : ZMod 3)) (j := (j : ZMod 3))
      (norm_capRadius_mul_lt z) h, rfl⟩
  have hemb := pairHomeomorph.isOpenEmbedding.comp
    (isOpenEmbedding_discTube (fun j => (hg j).1) (fun j => (hg j).2) hinj)
  refine ⟨⟨_, hemb.continuous⟩, hemb, fun x => ⟨?_, ?_⟩, fun q hq => ?_⟩
  · show join₄ x.1.1 (poleDisc x.1.2 x.2) ∈ SlopeDomain ↔ _
    rw [mem_slopeDomain, base_join₄]
    constructor
    · intro hD h0
      rw [poleDisc, h0, mul_zero, mul_zero, sections.ψ_zero, classOf_half] at hD
      have hw : ∀ k : ℕ, wpd (turn^[k] halfPoint) = 0 := fun k => by
        induction k with
        | zero => exact wpd_halfPoint
        | succ k ih => rw [iterate_succ_apply', wpd_turn, ih]
      rcases hD with hD | hD
      · exact halfPoint_ne_zero (turn_iterate_injective _
          (hD.trans (iterate_fixed turn_zero _).symm))
      · exact hD (hw _)
    · intro h0
      refine .inr (slope_ne_zero_iff.1 ?_).2.2
      rw [slope_poleDisc]
      exact inv_ne_zero (mul_ne_zero (ofReal_ne_zero.2 hR.ne') h0)
  · show ‖slope (base (join₄ x.1.1 (poleDisc x.1.2 x.2)))‖ = _
    rw [base_join₄, slope_poleDisc, norm_inv, norm_mul, norm_real, Real.norm_eq_abs,
      abs_of_pos hR]
  · obtain ⟨j, z, hb⟩ : ∃ (j : Fin 3) (z : ball (0 : ℂ) 1), poleDisc j z = base q := by
      by_cases hD : q ∈ SlopeDomain
      · have hs := hq hD
        have hpos : 0 < ‖slope (base q)‖ := (inv_pos.2 hR).trans hs
        obtain ⟨k, hk, hb⟩ := sections.large _ (norm_pos_iff.1 hpos)
          ((inv_anti₀ hR capRadius_le).trans_lt hs)
        refine ⟨⟨k, hk⟩, ⟨(capRadius : ℂ)⁻¹ * (slope (base q))⁻¹, mem_ball_zero_iff.2 ?_⟩, ?_⟩
        · rw [norm_mul, norm_inv, norm_inv, norm_real, Real.norm_eq_abs, abs_of_pos hR,
            inv_mul_lt_one₀ hR]
          exact inv_lt_of_inv_lt₀ hR hs
        · simp only [poleDisc]
          rw [mul_inv_cancel_left₀ (ofReal_ne_zero.2 hR.ne'), ← div_eq_mul_inv]
          exact hb.symm
      · rw [mem_slopeDomain, not_or, not_not] at hD
        have h0 : ∀ j : Fin 3, poleDisc j ⟨0, mem_ball_self one_pos⟩ = turn^[(j : ℕ)] halfPoint :=
          fun j => by simp only [poleDisc, mul_zero, sections.ψ_zero, classOf_half]
        rcases (wpd_eq_zero_iff hD.1).1 hD.2 with h | h | h
        exacts [⟨0, _, (h0 0).trans h.symm⟩, ⟨1, _, (h0 1).trans h.symm⟩,
          ⟨2, _, (h0 2).trans h.symm⟩]
    refine ⟨((fibre (d := 2) q, j), z), ?_⟩
    show join₄ _ (poleDisc j z) = q
    rw [hb, join₄_fibre_base]

/-! ### The tubes of the caps -/

/-- The lift of a point of a disc of a cap over the second pair. -/
def capDiscLift (j : Fin 3) (z : ℂ) : Plane :=
  !₂[((j : ℕ) : ℝ) / 3 + (z / 8).re, (z / 8).im]

theorem exists_capTube : ∃ T : C((FlatTorus 2 × Fin 3) × ball (0 : ℂ) 1, Cap),
    IsOpenEmbedding T ∧ (∀ x, capOffset (T x) = (x.2 : ℂ) / 8) ∧
      ∀ q : Cap, q ∈ range T := by
  have hoff : ∀ (j : Fin 3) (z : ball (0 : ℂ) 1) (v : Plane),
      offset ((j : ℕ) : ZMod 3) !₂[capDiscLift j z 0, capDiscLift j z 1, v 0, v 1] = (z : ℂ) / 8 :=
    fun j z v => Complex.ext (by simp [offset, capDiscLift, ZMod.val_natCast_of_lt j.2,
      -ZMod.natCast_val]) (by simp [offset, capDiscLift])
  have hlt : ∀ z : ball (0 : ℂ) 1, ‖(z : ℂ) / 8‖ < 1 / 8 := fun z => by
    have := mem_ball_zero_iff.1 z.2
    rw [norm_div, show ‖(8 : ℂ)‖ = 8 by norm_num]
    linarith
  have hj : ∀ (p : FlatTorus 2) (j : Fin 3) (z : ball (0 : ℂ) 1),
      ∃ x : EuclideanSpace ℝ (Fin 4), offset ((j : ℕ) : ZMod 3) x = (z : ℂ) / 8 ∧
        proj x = join₄ (proj (capDiscLift j z)) p := fun p j z => by
    obtain ⟨v, rfl⟩ := Manifold.FlatTorus.proj_surjective p
    exact ⟨_, hoff j z v, funext fun i => by fin_cases i <;> rfl⟩
  have hg : ∀ j : Fin 3, Continuous (fun z : ball (0 : ℂ) 1 => proj (capDiscLift j z)) ∧
      IsOpenMap fun z : ball (0 : ℂ) 1 => proj (capDiscLift j z) := fun j => by
    let c : ℝ := ((j : ℕ) : ℝ) / 3
    let e : ℂ ≃ₜ Plane :=
      { toFun := capDiscLift j
        invFun := fun v => ((8 * (v 0 - c) : ℝ) : ℂ) + ((8 * v 1 : ℝ) : ℂ) * I
        left_inv := fun z => Complex.ext (by simp [capDiscLift, c]; ring)
          (by simp [capDiscLift]; ring)
        right_inv := fun v => PiLp.ext fun i => by fin_cases i <;> simp [capDiscLift, c]
        continuous_toFun := by unfold capDiscLift; fun_prop
        continuous_invFun := by fun_prop }
    have he : (fun z : ball (0 : ℂ) 1 => proj (capDiscLift j z)) = proj ∘ e ∘ Subtype.val := rfl
    rw [he]
    exact ⟨Manifold.FlatTorus.continuous_proj.comp (e.continuous.comp continuous_subtype_val),
      (Manifold.FlatTorus.isOpenMap_proj).comp
        (e.isOpenMap.comp isOpen_ball.isOpenMap_subtype_val)⟩
  have hinj : ∀ (i j : Fin 3) (z w : ball (0 : ℂ) 1),
      proj (capDiscLift i z) = proj (capDiscLift j w) → i = j ∧ z = w := fun i j z w h => by
    obtain ⟨x, hx, hpx⟩ := hj 0 i z
    obtain ⟨y, hy, hpy⟩ := hj 0 j w
    obtain ⟨hij, he⟩ := offset_eq (hpx.trans ((congrArg (join₄ · 0) h).trans hpy.symm))
      (hx ▸ hlt z) (hy ▸ hlt w)
    rw [hx, hy, div_left_inj' (by norm_num : (8 : ℂ) ≠ 0)] at he
    exact ⟨Fin.ext (by
      have h3 := congrArg ZMod.val hij
      rwa [ZMod.val_natCast_of_lt i.2, ZMod.val_natCast_of_lt j.2] at h3), Subtype.ext he⟩
  have hemb := pairHomeomorph.isOpenEmbedding.comp ((Homeomorph.prodComm _ _).isOpenEmbedding.comp
    (isOpenEmbedding_discTube (fun j => (hg j).1) (fun j => (hg j).2) hinj))
  have hmem : ∀ x : (FlatTorus 2 × Fin 3) × ball (0 : ℂ) 1,
      join₄ (proj (capDiscLift x.1.2 x.2)) x.1.1 ∈ Cap := fun x => by
    obtain ⟨y, hy, hpy⟩ := hj x.1.1 x.1.2 x.2
    exact mem_cap.2 ⟨y, _, hy ▸ hlt x.2, hpy⟩
  let T : C((FlatTorus 2 × Fin 3) × ball (0 : ℂ) 1, Cap) :=
    ⟨fun x => ⟨join₄ (proj (capDiscLift x.1.2 x.2)) x.1.1, hmem x⟩, hemb.continuous.subtype_mk _⟩
  refine ⟨T, IsOpenEmbedding.of_comp _ Cap.isOpen.isOpenEmbedding_subtypeVal hemb,
    fun x => ?_, fun q => ?_⟩
  · obtain ⟨y, hy, hpy⟩ := hj x.1.1 x.1.2 x.2
    exact (capOffset_eq (q := T x) (hy ▸ hlt x.2) hpy).trans hy
  · obtain ⟨x, j, hjx, hx⟩ := mem_cap.1 q.2
    let v : Plane := !₂[x 2, x 3]
    refine ⟨((proj v, ⟨j.val, ZMod.val_lt j⟩),
      ⟨8 * offset j x, mem_ball_zero_iff.2 ?_⟩), Subtype.ext ?_⟩
    · rw [norm_mul, show ‖(8 : ℂ)‖ = 8 by norm_num]
      linarith
    · show join₄ (proj (capDiscLift ⟨j.val, _⟩ (8 * offset j x))) (proj v) = (q : FlatTorus 4)
      rw [← hx]
      funext i
      fin_cases i <;> simp [join₄, capDiscLift, offset, v, proj, -ZMod.natCast_val]

/-! ### The comparison -/

/-- An orientation of the glued space, on chains. -/
def closedChainOrientation (oX : Manifold.Orientation (𝓡 4) Closed)
    (z : singularChain Closed 4) (x : Closed) : Prop :=
  Manifold.IsLocalCycleAt oX z x

theorem isOrientation_closedChainOrientation (oX : Manifold.Orientation (𝓡 4) Closed) :
    IsOrientation (closedChainOrientation oX) :=
  Manifold.isOrientation_isLocalCycleAt oX (by simp) (by norm_num)
    fun x => BoundarylessManifold.isInteriorPoint (I := 𝓡 4) (x := x)

theorem mapsOrientation_smul_closed {oX : Manifold.Orientation (𝓡 4) Closed}
    (h : ∀ g : Multiplicative Deck, oX.Preserves oX (g • · : Closed → Closed))
    (g : Multiplicative Deck) :
    MapsOrientation ((Homeomorph.smul g : Closed ≃ₜ Closed) : C(Closed, Closed))
      (closedChainOrientation oX) (closedChainOrientation oX) :=
  fun z p hz => Manifold.IsLocalCycleAt.push (by simp) _
    (BoundarylessManifold.isInteriorPoint (I := 𝓡 4) (x := p))
    (BoundarylessManifold.isInteriorPoint (I := 𝓡 4))
    ((contMDiff_smul_closed g).mdifferentiableAt (by simp)) (h g p)
    (fun _ e => (Homeomorph.smul g).injective e) hz

theorem smul_image_inl (g : Multiplicative Deck) {P : SlopeDomain → Prop}
    (h : ∀ (g : Multiplicative Deck) a, P (g • a) ↔ P a) :
    g • capGluing.inl '' {a | P a} = capGluing.inl '' {a | P a} := by
  ext x
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨g • a, (h g a).2 ha, (smul_inl g a).symm⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨capGluing.inl (g⁻¹ • a), ⟨_, (h g⁻¹ a).2 ha, rfl⟩,
      (smul_inl g _).trans (congrArg _ (smul_inv_smul g a))⟩

theorem smul_image_inr (g : Multiplicative Deck) {P : Cap → Prop}
    (h : ∀ (g : Multiplicative Deck) a, P (g • a) ↔ P a) :
    g • capGluing.inr '' {a | P a} = capGluing.inr '' {a | P a} := by
  ext x
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨g • a, (h g a).2 ha, (smul_inr g a).symm⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨capGluing.inr (g⁻¹ • a), ⟨_, (h g⁻¹ a).2 ha, rfl⟩,
      (smul_inr g _).trans (congrArg _ (smul_inv_smul g a))⟩

theorem norm_slope_base_deck₄ (g : Deck) (q : FlatTorus 4) :
    ‖slope (base (deck₄ g q))‖ = ‖slope (base q)‖ := by
  rw [slope_base_deck₄, norm_mul, norm_pow, norm_omega, one_pow, one_mul]

theorem deck₄_mem_poleFree (g : Deck) {q : FlatTorus 4} (h : q ∈ poleFree) :
    deck₄ g q ∈ poleFree := by
  rw [mem_poleFree] at h ⊢
  exact ⟨deck₄_mem_slopeDomain g h.1, (norm_slope_base_deck₄ g q).trans_lt h.2⟩

theorem norm_slope_base_smul (g : Multiplicative Deck) (a : SlopeDomain) :
    ‖slope (base ((g • a : SlopeDomain) : FlatTorus 4))‖ =
      ‖slope (base (a : FlatTorus 4))‖ :=
  norm_slope_base_deck₄ g.toAdd a

theorem smul_poleFree (g : Multiplicative Deck) :
    g • (poleFree : Set (FlatTorus 4)) = poleFree := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact deck₄_mem_poleFree _ hp
  · intro hq
    exact ⟨g⁻¹ • q, deck₄_mem_poleFree _ hq, smul_inv_smul g q⟩

/-- The core of the caps is the complement of the torus off the pole cores. -/
theorem range_poleFree_inl :
    capGluing.inl '' {a | ‖slope (base (a : FlatTorus 4))‖ < 4 / capRadius} =
      (capGluing.inr '' {q | ‖capOffset q‖ ≤ 1 / 32})ᶜ := by
  have hR := capRadius_pos
  ext p
  obtain ⟨a | q, rfl⟩ := capGluing.surjective_proj p
  · show capGluing.inl a ∈ _ ↔ capGluing.inl a ∉ _
    rw [capGluing.inl_injective.mem_set_image]
    constructor
    · rintro ha ⟨q, hq, e⟩
      obtain ⟨hU, hσ⟩ := capGluing.inl_eq_inr_iff.1 e.symm
      have h := norm_capOffset_σ hU
      rw [hσ] at h
      have hle : ‖slope (base (a : FlatTorus 4))‖⁻¹ ≤ capRadius / 4 := by
        rw [← h]
        have hq' : ‖capOffset q‖ ≤ 1 / 32 := hq
        nlinarith
      rw [capGluing_U] at hU
      have hs : 0 < ‖slope (base (a : FlatTorus 4))‖ := (inv_pos.2 hR).trans hU
      exact (inv_le_inv₀ hs (div_pos four_pos hR)).1 (by rwa [inv_div]) |>.not_gt ha
    · intro ha
      by_contra hn
      have hn' : 4 / capRadius ≤ ‖slope (base (a : FlatTorus 4))‖ := not_lt.1 hn
      have hU : a ∈ capGluing.U := by
        rw [capGluing_U]
        refine lt_of_lt_of_le ?_ hn'
        rw [← one_div]
        gcongr
        norm_num
      refine ha ⟨capGluing.σ a, ?_, (capGluing.inl_eq_inr_iff.2 ⟨hU, rfl⟩).symm⟩
      have h := norm_capOffset_σ hU
      have h2 := inv_anti₀ (div_pos four_pos hR) hn'
      rw [← h, inv_div] at h2
      show ‖capOffset (capGluing.σ a)‖ ≤ 1 / 32
      nlinarith
  · show capGluing.inr q ∈ _ ↔ capGluing.inr q ∉ _
    rw [capGluing.inr_injective.mem_set_image]
    constructor
    · rintro ⟨a, ha, e⟩ hq
      obtain ⟨hU, hσ⟩ := capGluing.inl_eq_inr_iff.1 e
      have h := norm_capOffset_σ hU
      rw [hσ] at h
      have hle : ‖slope (base (a : FlatTorus 4))‖⁻¹ ≤ capRadius / 4 := by
        rw [← h]
        have hq' : ‖capOffset q‖ ≤ 1 / 32 := hq
        nlinarith
      rw [capGluing_U] at hU
      have hs : 0 < ‖slope (base (a : FlatTorus 4))‖ := (inv_pos.2 hR).trans hU
      exact (inv_le_inv₀ hs (div_pos four_pos hR)).1 (by rwa [inv_div]) |>.not_gt ha
    · intro hq
      have hq' : 1 / 32 < ‖capOffset q‖ := not_le.1 hq
      have hV : q ∈ capGluing.V :=
        mem_capGluing_V.2 (norm_pos_iff.1 (lt_trans (by norm_num) hq'))
      refine ⟨capGluing.τ q, ?_, capGluing.inl_eq_inr_iff.2
        ⟨capGluing.τ_mem q hV, capGluing.σ_τ q hV⟩⟩
      have h := norm_capOffset_σ (capGluing.τ_mem q hV)
      rw [capGluing.σ_τ q hV] at h
      show ‖slope (base (capGluing.τ q : FlatTorus 4))‖ < 4 / capRadius
      rw [← inv_inv ‖slope _‖, ← h, ← inv_div capRadius 4]
      exact inv_strictAnti₀ (by positivity) (by nlinarith)

/-- The torus off the cores about the poles, in the glued space and in the torus. -/
theorem signatureOn_weighted_poleFree {oX : Manifold.Orientation (𝓡 4) Closed}
    (hX : ((FlatTorus.orientation 4).restrictOpens SlopeDomain).Preserves oX capGluing.inl)
    (w : MonoidAlgebra ℚ (Multiplicative Deck)) :
    ((Oriented.selfPairing (isOrientation_closedChainOrientation oX) (k := 2) rfl).weighted
        (cohomologyRep (Multiplicative Deck) Closed 2) w).signatureOn (classesIn (capGluing.inl ''
          {a : SlopeDomain | ‖slope (base (a : FlatTorus 4))‖ < 4 / capRadius}) 2) =
      ((Oriented.selfPairing isOrientation_torusChainOrientation (k := 2) rfl).weighted
        (cohomologyRep (Multiplicative Deck) (FlatTorus 4) 2) w).signatureOn
        (classesIn (poleFree : Set (FlatTorus 4)) 2) := by
  classical
  let incl : poleFree → SlopeDomain := fun q => ⟨q, (mem_poleFree.1 q.2).1⟩
  have hincl : ContMDiff (𝓡 4) (𝓡 4) ∞ incl :=
    (ContMDiff.subtypeVal_comp_iff SlopeDomain _).1 contMDiff_subtype_val
  let ι : C(poleFree, Closed) :=
    ⟨capGluing.inl ∘ incl, capGluing.isOpenEmbedding_inl.continuous.comp hincl.continuous⟩
  let ι' : C(poleFree, FlatTorus 4) := ⟨Subtype.val, continuous_subtype_val⟩
  have hι : IsOpenEmbedding ι := capGluing.isOpenEmbedding_inl.comp
    (IsOpenEmbedding.of_comp incl SlopeDomain.isOpen.isOpenEmbedding_subtypeVal
      poleFree.isOpen.isOpenEmbedding_subtypeVal)
  have hι' : IsOpenEmbedding ι' := poleFree.isOpen.isOpenEmbedding_subtypeVal
  have hrange : range ι =
      capGluing.inl '' {a | ‖slope (base (a : FlatTorus 4))‖ < 4 / capRadius} := by
    refine (range_comp capGluing.inl incl).trans
      (congrArg (image capGluing.inl) (Set.ext fun a => ⟨?_, fun ha => ?_⟩))
    · rintro ⟨q, rfl⟩
      exact (mem_poleFree.1 q.2).2
    · exact ⟨⟨(a : FlatTorus 4), mem_poleFree.2 ⟨a.2, ha⟩⟩, rfl⟩
  have hrange' : range ι' = (poleFree : Set (FlatTorus 4)) := Subtype.range_coe
  let oY := (FlatTorus.orientation 4).restrictOpens poleFree
  have hOY : IsOrientation fun (z : singularChain poleFree 4) y => Manifold.IsLocalCycleAt oY z y :=
    Manifold.isOrientation_isLocalCycleAt oY (by simp) (by norm_num)
      fun x => BoundarylessManifold.isInteriorPoint (I := 𝓡 4) (x := x)
  have hor' : MapsOrientation ι' (fun z y => Manifold.IsLocalCycleAt oY z y)
      torusChainOrientation := fun z q hz =>
    hz.push (by simp) ι' (BoundarylessManifold.isInteriorPoint (I := 𝓡 4) (x := q))
      (BoundarylessManifold.isInteriorPoint (I := 𝓡 4))
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
      ((FlatTorus.orientation 4).restrictOpens_preserves poleFree q)
      fun _ h => Subtype.ext h
  have hor : MapsOrientation ι (fun z y => Manifold.IsLocalCycleAt oY z y)
      (closedChainOrientation oX) := fun z q hz => by
    have hdi := hincl.mdifferentiableAt (x := q) (n := ∞) (by simp)
    have hinl := (Manifold.OpenGluing.contMDiff_inl isSmooth_capGluing).mdifferentiableAt
      (x := incl q) (n := ∞) (by simp)
    refine hz.push (by simp) ι (BoundarylessManifold.isInteriorPoint (I := 𝓡 4) (x := q))
      (BoundarylessManifold.isInteriorPoint (I := 𝓡 4)) (hinl.comp q hdi)
      (Manifold.Orientation.PreservesAt.comp (f := incl) (hX _) ?_ hinl hdi)
      fun _ h => hι.injective h
    exact Manifold.Orientation.PreservesAt.of_comp_left (g := Subtype.val)
      ((FlatTorus.orientation 4).restrictOpens_preserves SlopeDomain _)
      ((FlatTorus.orientation 4).restrictOpens_preserves poleFree q)
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero) hdi
  have hinv : ∀ g : Multiplicative Deck, g • range ι = range ι := fun g => by
    rw [hrange]
    exact smul_image_inl g fun g a => by rw [norm_slope_base_smul]
  have hinv' : ∀ g : Multiplicative Deck, g • range ι' = range ι' := fun g => by
    rw [hrange']
    exact smul_poleFree g
  have e := Oriented.signatureOn_classesIn_eq_of_isOpenEmbedding (by norm_num) (k := 2) rfl
    even_two hOY (isOrientation_closedChainOrientation oX) isOrientation_torusChainOrientation
    hι hor hι' hor' hinv hinv' (fun g x _ x' _ h => ?_) w
  · rwa [hrange, hrange'] at e
  let σ : C(poleFree, poleFree) :=
    ⟨fun q => ⟨g⁻¹ • (q : FlatTorus 4), deck₄_mem_poleFree _ q.2⟩,
      ((continuous_const_smul g⁻¹).comp continuous_subtype_val).subtype_mk _⟩
  have hs : ((Homeomorph.smul g⁻¹ : Closed ≃ₜ Closed) : C(Closed, Closed)).comp ι = ι.comp σ :=
    ContinuousMap.ext fun q => smul_inl g⁻¹ _
  have hs' : ((Homeomorph.smul g⁻¹ : FlatTorus 4 ≃ₜ FlatTorus 4) :
      C(FlatTorus 4, FlatTorus 4)).comp ι' = ι'.comp σ := rfl
  show singularCohomologyB.map ℚ ℚ 2 ι (singularCohomologyB.map ℚ ℚ 2 _ x) =
    singularCohomologyB.map ℚ ℚ 2 ι' (singularCohomologyB.map ℚ ℚ 2 _ x')
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply (f := singularCohomologyB.map ℚ ℚ 2 ι'),
    ← singularCohomologyB.map_comp, ← singularCohomologyB.map_comp, hs, hs',
    singularCohomologyB.map_comp, singularCohomologyB.map_comp]
  exact congrArg (singularCohomologyB.map ℚ ℚ 2 σ) h

/-- The zero tubes in the glued space. -/
theorem exists_closedZeroTube : ∃ T : C((FlatTorus 2 × Fin 3) × ball (0 : ℂ) 1, Closed),
    IsOpenEmbedding T ∧
      T '' {x | ‖(x.2 : ℂ)‖ < 1 / 4} =
        capGluing.inl '' {a | ‖slope (base (a : FlatTorus 4))‖ < germRadius} ∧
      T '' {x | ‖(x.2 : ℂ)‖ ≤ 1 / 4} =
        capGluing.inl '' {a | ‖slope (base (a : FlatTorus 4))‖ ≤ germRadius} := by
  have hε := germRadius_pos
  obtain ⟨T, hT, hn, hr⟩ := exists_zeroTube
  refine ⟨⟨capGluing.inl ∘ T, capGluing.isOpenEmbedding_inl.continuous.comp T.continuous⟩,
    capGluing.isOpenEmbedding_inl.comp hT, ?_, ?_⟩ <;>
    refine (image_comp capGluing.inl T _).trans
      (congrArg (image capGluing.inl) (Set.ext fun a => ⟨?_, fun ha => ?_⟩))
  · rintro ⟨x, hx, rfl⟩
    show ‖slope (base (T x : FlatTorus 4))‖ < germRadius
    rw [hn]
    nlinarith [show ‖(x.2 : ℂ)‖ < 1 / 4 from hx]
  · have ha' : ‖slope (base (a : FlatTorus 4))‖ < germRadius := ha
    obtain ⟨x, rfl⟩ := hr a (by linarith)
    rw [hn] at ha'
    exact ⟨x, show ‖(x.2 : ℂ)‖ < 1 / 4 by nlinarith, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    show ‖slope (base (T x : FlatTorus 4))‖ ≤ germRadius
    rw [hn]
    nlinarith [show ‖(x.2 : ℂ)‖ ≤ 1 / 4 from hx]
  · have ha' : ‖slope (base (a : FlatTorus 4))‖ ≤ germRadius := ha
    obtain ⟨x, rfl⟩ := hr a (by linarith)
    rw [hn] at ha'
    exact ⟨x, show ‖(x.2 : ℂ)‖ ≤ 1 / 4 by nlinarith, rfl⟩

/-- The tubes of the caps in the glued space. -/
theorem exists_closedCapTube : ∃ T : C((FlatTorus 2 × Fin 3) × ball (0 : ℂ) 1, Closed),
    IsOpenEmbedding T ∧
      T '' {x | ‖(x.2 : ℂ)‖ < 1 / 4} = capGluing.inr '' {q | ‖capOffset q‖ < 1 / 32} ∧
      T '' {x | ‖(x.2 : ℂ)‖ ≤ 1 / 4} = capGluing.inr '' {q | ‖capOffset q‖ ≤ 1 / 32} := by
  obtain ⟨T, hT, ho, hr⟩ := exists_capTube
  have hn : ∀ x, ‖capOffset (T x)‖ = ‖(x.2 : ℂ)‖ / 8 := fun x => by
    rw [ho, norm_div, show ‖(8 : ℂ)‖ = 8 by norm_num]
  refine ⟨⟨capGluing.inr ∘ T, capGluing.isOpenEmbedding_inr.continuous.comp T.continuous⟩,
    capGluing.isOpenEmbedding_inr.comp hT, ?_, ?_⟩ <;>
    refine (image_comp capGluing.inr T _).trans
      (congrArg (image capGluing.inr) (Set.ext fun a => ⟨?_, fun ha => ?_⟩))
  · rintro ⟨x, hx, rfl⟩
    show ‖capOffset (T x)‖ < 1 / 32
    rw [hn]
    linarith [show ‖(x.2 : ℂ)‖ < 1 / 4 from hx]
  · obtain ⟨x, rfl⟩ := hr a
    have ha' : ‖capOffset (T x)‖ < 1 / 32 := ha
    rw [hn] at ha'
    exact ⟨x, show ‖(x.2 : ℂ)‖ < 1 / 4 by linarith, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    show ‖capOffset (T x)‖ ≤ 1 / 32
    rw [hn]
    linarith [show ‖(x.2 : ℂ)‖ ≤ 1 / 4 from hx]
  · obtain ⟨x, rfl⟩ := hr a
    have ha' : ‖capOffset (T x)‖ ≤ 1 / 32 := ha
    rw [hn] at ha'
    exact ⟨x, show ‖(x.2 : ℂ)‖ ≤ 1 / 4 by linarith, rfl⟩

/-- The torus off the cores about the poles carries the whole weighted signature. -/
theorem signatureOn_weighted_torus_poleFree {w : MonoidAlgebra ℚ (Multiplicative Deck)}
    (hu : IsUnit w) (hw : w.mapDomain (·⁻¹) = w) :
    ((Oriented.selfPairing isOrientation_torusChainOrientation (k := 2) rfl).weighted
        (cohomologyRep (Multiplicative Deck) (FlatTorus 4) 2) w).signatureOn ⊤ =
      ((Oriented.selfPairing isOrientation_torusChainOrientation (k := 2) rfl).weighted
        (cohomologyRep (Multiplicative Deck) (FlatTorus 4) 2) w).signatureOn
        (classesIn (poleFree : Set (FlatTorus 4)) 2) := by
  have hR := capRadius_pos
  obtain ⟨T, hT, hn, hr⟩ := exists_poleTube
  have hsmul : ∀ (P : ℝ → Prop) (g : Multiplicative Deck),
      g • {q : FlatTorus 4 | q ∈ SlopeDomain → P ‖slope (base q)‖} =
        {q | q ∈ SlopeDomain → P ‖slope (base q)‖} := fun P g => by
    have hsub : ∀ g : Multiplicative Deck, g • {q : FlatTorus 4 | q ∈ SlopeDomain →
        P ‖slope (base q)‖} ⊆ {q | q ∈ SlopeDomain → P ‖slope (base q)‖} := fun g => by
      rintro _ ⟨q, hq, rfl⟩ hD
      show P ‖slope (base (deck₄ g.toAdd q))‖
      rw [norm_slope_base_deck₄]
      refine hq ?_
      have h := deck₄_mem_slopeDomain (-g.toAdd) hD
      change deck₄ (-g.toAdd) (deck₄ g.toAdd q) ∈ SlopeDomain at h
      rwa [deck₄_deck₄, neg_add_cancel, deck₄_zero] at h
    refine (hsub g).antisymm fun q hq => ?_
    rw [mem_smul_set_iff_inv_smul_mem]
    exact hsub g⁻¹ (smul_mem_smul_set hq)
  have hinv : ∀ r > (0 : ℝ), ∀ t : ℝ, 0 ≤ t →
      ((4 / r < (r * t)⁻¹ ↔ 0 < t ∧ t < 1 / 4) ∧ (4 / r ≤ (r * t)⁻¹ ↔ 0 < t ∧ t ≤ 1 / 4)) := by
    intro r hr t ht
    rcases eq_or_lt_of_le ht with rfl | ht
    · simp [not_lt.2 (div_pos four_pos hr).le, not_le.2 (div_pos four_pos hr)]
    · rw [inv_eq_one_div, div_lt_div_iff₀ hr (by positivity), div_le_div_iff₀ hr (by positivity),
        and_iff_right ht, and_iff_right ht]
      constructor <;> constructor <;> intro h <;> nlinarith
  have key : ∀ (P : ℝ → Prop) (Q : ℝ → Prop), Q 0 → (∀ t, Q t → t ≤ 1 / 4) →
      (∀ t : ℝ, 0 < t → t < 1 → (P (capRadius * t)⁻¹ ↔ Q t)) →
      (∀ s, P s → capRadius⁻¹ < s) →
      T '' {x | Q ‖(x.2 : ℂ)‖} = {q | q ∈ SlopeDomain → P ‖slope (base q)‖} := by
    intro P Q hQ0 hQ hPQ hP
    refine Set.ext fun q => ⟨?_, fun hq => ?_⟩
    · rintro ⟨x, hx, rfl⟩ hD
      rw [(hn x).2]
      exact (hPQ _ (norm_pos_iff.2 ((hn x).1.1 hD))
        (mem_ball_zero_iff.1 x.2.2)).2 hx
    · obtain ⟨x, rfl⟩ := hr q fun hD => hP _ (hq hD)
      refine ⟨x, ?_, rfl⟩
      show Q ‖(x.2 : ℂ)‖
      by_cases h0 : (x.2 : ℂ) = 0
      · rwa [h0, norm_zero]
      · refine (hPQ _ (norm_pos_iff.2 h0) (mem_ball_zero_iff.1 x.2.2)).1 ?_
        rw [← (hn x).2]
        exact hq ((hn x).1.2 h0)
  have h4 : capRadius⁻¹ < 4 / capRadius := by
    rw [← one_div]
    gcongr
    norm_num
  have hlt : T '' {x | ‖(x.2 : ℂ)‖ < 1 / 4} =
      {q | q ∈ SlopeDomain → 4 / capRadius < ‖slope (base q)‖} :=
    key (4 / capRadius < ·) (· < 1 / 4) (by norm_num) (fun t h => h.le)
      (fun t ht _ => ((hinv _ hR t ht.le).1.trans (and_iff_right ht))) fun s hs => h4.trans hs
  have hle : T '' {x | ‖(x.2 : ℂ)‖ ≤ 1 / 4} =
      {q | q ∈ SlopeDomain → 4 / capRadius ≤ ‖slope (base q)‖} :=
    key (4 / capRadius ≤ ·) (· ≤ 1 / 4) (by norm_num) (fun t h => h)
      (fun t ht _ => ((hinv _ hR t ht.le).2.trans (and_iff_right ht))) fun s hs => h4.trans_le hs
  have e := Oriented.signatureOn_weighted_eq_of_tube isOrientation_torusChainOrientation
    mapsOrientation_smul_torus (by norm_num) (k := 2) rfl even_two hu hw hT
    (fun g => by rw [hlt]; exact hsmul (4 / capRadius < ·) g)
    (fun g => by rw [hle]; exact hsmul (4 / capRadius ≤ ·) g)
  have hc : (T '' {x | ‖(x.2 : ℂ)‖ ≤ 1 / 4})ᶜ = (poleFree : Set (FlatTorus 4)) := by
    ext q
    rw [hle]
    simp [mem_poleFree]
  rwa [hc] at e

/-- **Off the zero tubes of the radius of the germs** the glued space has the weighted
signatures of the four-torus. -/
theorem signatureOn_weighted_offZeroTubes {oX : Manifold.Orientation (𝓡 4) Closed}
    (hX : ((FlatTorus.orientation 4).restrictOpens SlopeDomain).Preserves oX capGluing.inl)
    (hgX : ∀ g : Multiplicative Deck, oX.Preserves oX (g • · : Closed → Closed))
    {w : MonoidAlgebra ℚ (Multiplicative Deck)} (hu : IsUnit w) (hw : w.mapDomain (·⁻¹) = w) :
    ((Oriented.selfPairing (isOrientation_closedChainOrientation oX) (k := 2) rfl).weighted
        (cohomologyRep (Multiplicative Deck) Closed 2) w).signatureOn
        (classesIn (capGluing.inl ''
          {a : SlopeDomain | ‖slope (base (a : FlatTorus 4))‖ ≤ germRadius})ᶜ 2) =
      ((Oriented.selfPairing isOrientation_torusChainOrientation (k := 2) rfl).weighted
        (cohomologyRep (Multiplicative Deck) (FlatTorus 4) 2) w).signatureOn ⊤ := by
  obtain ⟨T₀, hT₀, hzlt, hzle⟩ := exists_closedZeroTube
  obtain ⟨T₁, hT₁, hclt, hcle⟩ := exists_closedCapTube
  have e1 := Oriented.signatureOn_weighted_eq_of_tube (isOrientation_closedChainOrientation oX)
    (mapsOrientation_smul_closed hgX) (by norm_num) (k := 2) rfl even_two hu hw hT₀
    (fun g => by rw [hzlt]; exact smul_image_inl g fun g a => by rw [norm_slope_base_smul])
    (fun g => by rw [hzle]; exact smul_image_inl g fun g a => by rw [norm_slope_base_smul])
  have e2 := Oriented.signatureOn_weighted_eq_of_tube (isOrientation_closedChainOrientation oX)
    (mapsOrientation_smul_closed hgX) (by norm_num) (k := 2) rfl even_two hu hw hT₁
    (fun g => by rw [hclt]; exact smul_image_inr g fun g q => by rw [capOffset_smul])
    (fun g => by rw [hcle]; exact smul_image_inr g fun g q => by rw [capOffset_smul])
  rw [hzle] at e1
  rw [hcle, ← range_poleFree_inl] at e2
  rw [← e1, e2, signatureOn_weighted_poleFree hX w, signatureOn_weighted_torus_poleFree hu hw]

end Knot.CassonGordon.Hex

end
