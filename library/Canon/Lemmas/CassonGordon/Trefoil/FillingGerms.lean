/-
The three germs of the torus bundle at a level of the height.
-/
import Canon.Lemmas.CassonGordon.Trefoil.BundleOrientation
import Canon.Lemmas.CassonGordon.Trefoil.FillingSpace
import Canon.Lemmas.CassonGordon.Trefoil.GermLift

/-!
# The germs in the filling

The level set of the height on `Hex.FillingQuotient` at the height of the radius of the germs
consists of three copies of the torus bundle, one at each zero of the slope; the germs decrease
the height and, for a suitable sign of the orientation, preserve orientation.

## Main definitions

* `Knot.CassonGordon.Hex.upperToFilling`: the inclusion of the part of nonzero slope.
* `Knot.CassonGordon.Hex.fillingGerm`, `Knot.CassonGordon.Hex.germLevel`.

## Main results

* `Knot.CassonGordon.Hex.contMDiff_fillingGerm`, `Knot.CassonGordon.Hex.injective_fillingGerm`,
  `Knot.CassonGordon.Hex.range_fillingGerm`, `Knot.CassonGordon.Hex.hasDerivAt_height_fillingGerm`,
  `Knot.CassonGordon.Hex.isCompact_germLevel_le`: the hypotheses of a superlevel set bounded by
  copies.
* `Knot.CassonGordon.Hex.preservesAt_fillingGerm`: the orientations.
-/

open Set Filter Topology Complex Function Metric
open scoped Real Manifold ContDiff
open Manifold (FlatTorus)
open Manifold.FlatTorus (proj)

noncomputable section

namespace Knot.CassonGordon.Hex

/-- The point of the torus part under a point of the upper part. -/
def upperToDomain (a : Upper) : SlopeDomain := ⟨a, upper_le_slopeDomain a.2⟩

/-- **The upper part in the filling.** -/
def upperToFilling (a : Upper) : Filling :=
  ⟨capGluing.inl (upperToDomain a), inl_mem_filling.2 a.2⟩

theorem coe_upperToFilling (a : Upper) :
    (upperToFilling a : Closed) = capGluing.inl (upperToDomain a) := rfl

theorem upperToFilling_smul (g : Multiplicative Deck) (a : Upper) :
    upperToFilling (g • a) = g • upperToFilling a := rfl

theorem contMDiff_upperToDomain : ContMDiff (𝓡 4) (𝓡 4) ∞ upperToDomain :=
  (ContMDiff.subtypeVal_comp_iff SlopeDomain _).1 contMDiff_subtype_val

theorem contMDiff_upperToFilling : ContMDiff (𝓡 4) (𝓡 4) ∞ upperToFilling :=
  (ContMDiff.subtypeVal_comp_iff Filling _).1
    ((Manifold.OpenGluing.contMDiff_inl isSmooth_capGluing).comp contMDiff_upperToDomain)

/-- The upper part keeps its orientation in the filling. -/
theorem preserves_upperToFilling {oX : Manifold.Orientation (𝓡 4) Closed}
    (h : ((FlatTorus.orientation 4).restrictOpens SlopeDomain).Preserves oX capGluing.inl) :
    ((FlatTorus.orientation 4).restrictOpens Upper).Preserves (oX.restrictOpens Filling)
      upperToFilling := fun a => by
  have hv : ∀ {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
      [IsManifold (𝓡 4) ∞ M] (U : TopologicalSpace.Opens M) (x : U),
      MDifferentiableAt (𝓡 4) (𝓡 4) (Subtype.val : U → M) x := fun U x =>
    (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
  have hd := contMDiff_upperToDomain.mdifferentiableAt (x := a) (n := ∞) (by simp)
  have h1 : ((FlatTorus.orientation 4).restrictOpens Upper).PreservesAt
      ((FlatTorus.orientation 4).restrictOpens SlopeDomain) upperToDomain a :=
    Manifold.Orientation.PreservesAt.of_comp_left (g := Subtype.val)
      ((FlatTorus.orientation 4).restrictOpens_preserves SlopeDomain _)
      ((FlatTorus.orientation 4).restrictOpens_preserves Upper a) (hv _ _) hd
  exact Manifold.Orientation.PreservesAt.of_comp_left (g := Subtype.val)
    (oX.restrictOpens_preserves Filling _)
    (Manifold.Orientation.PreservesAt.comp (f := upperToDomain) (h _) h1
      ((Manifold.OpenGluing.contMDiff_inl isSmooth_capGluing).mdifferentiableAt (by simp)) hd)
    (hv _ _) (contMDiff_upperToFilling.mdifferentiableAt (by simp))

/-- A germ, into the upper part. -/
def germUpper (j : Fin 3) (p : ℝ × FlatTorus 3) : Upper :=
  ⟨germPoint j p, germPoint_mem_upper j p⟩

theorem contMDiff_germUpper (j : Fin 3) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ (germUpper j) :=
  (ContMDiff.subtypeVal_comp_iff Upper _).1 (contMDiff_germPoint j)

/-- A germ on the 3-torus, into the quotient. -/
def germToQuotient (j : Fin 3) (p : ℝ × FlatTorus 3) : FillingQuotient :=
  toFillingQuotient (upperToFilling (germUpper j p))

theorem contMDiff_germToQuotient (j : Fin 3) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ (germToQuotient j) :=
  isLocalDiffeomorph_toFillingQuotient.contMDiff.comp
    (contMDiff_upperToFilling.comp (contMDiff_germUpper j))

/-- **The germs.** -/
def fillingGerm (j : Fin 3) (p : ℝ × Bundle) : FillingQuotient :=
  Quotient.lift (fun q => germToQuotient j (p.1, q)) (fun q q' h => by
    obtain ⟨g, hg⟩ := h
    show germToQuotient j (p.1, q) = germToQuotient j (p.1, q')
    rw [← hg]
    refine toFillingQuotient_eq_iff.2 ⟨g, ?_⟩
    rw [← upperToFilling_smul]
    exact congrArg upperToFilling (Subtype.ext (germPoint_deck₃ j g.toAdd p.1 q').symm)) p.2

theorem fillingGerm_toBundle (j : Fin 3) (t : ℝ) (q : FlatTorus 3) :
    fillingGerm j (t, toBundle q) = germToQuotient j (t, q) := rfl

theorem contMDiff_fillingGerm (j : Fin 3) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ (fillingGerm j) := by
  rintro ⟨t, x⟩
  obtain ⟨q, rfl⟩ : ∃ q, toBundle q = x := Quotient.mk_surjective x
  exact Manifold.contMDiffAt_of_eventually_comp_eq (x := (t, q))
    (a := Prod.map (id : ℝ → ℝ) toBundle) (b := germToQuotient j)
    (IsLocalDiffeomorphAt.prodMap ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph t)
      (isLocalDiffeomorph_toBundle q))
    (contMDiff_germToQuotient j (t, q)) (Eventually.of_forall fun _ => rfl)

/-- The level of the germs. -/
def germLevel : ℝ := germRadius ^ 2 / (1 + germRadius ^ 2)

theorem germLevel_pos : 0 < germLevel := by
  have := germRadius_pos
  unfold germLevel
  positivity

theorem isCompact_germLevel_le : IsCompact {v | 0 ≤ heightQuotient v - germLevel} := by
  simp only [sub_nonneg]
  exact isCompact_height_ge germLevel_pos

theorem heightQuotient_fillingGerm (j : Fin 3) (t : ℝ) (x : Bundle) :
    heightQuotient (fillingGerm j (t, x)) = radial t ^ 2 / (1 + radial t ^ 2) := by
  obtain ⟨q, rfl⟩ : ∃ q, toBundle q = x := Quotient.mk_surjective x
  rw [fillingGerm_toBundle, germToQuotient, heightQuotient_mk, coe_upperToFilling, height_inl,
    slopeHeight]
  show ‖slope (base (germPoint j (t, q)))‖ ^ 2 / (1 + ‖slope (base (germPoint j (t, q)))‖ ^ 2) = _
  rw [slope_base_germPoint, norm_slopeArg]

/-- **The germs decrease the height.** -/
theorem hasDerivAt_height_fillingGerm (j : Fin 3) (x : Bundle) :
    ∃ d < 0, HasDerivAt (fun t => heightQuotient (fillingGerm j (t, x)) - germLevel) d 0 := by
  have hε := germRadius_pos
  simp only [heightQuotient_fillingGerm]
  have h2 := hasDerivAt_radial_zero.fun_pow 2
  have h := (h2.fun_div (h2.const_add 1) (by positivity)).sub_const germLevel
  refine ⟨_, ?_, h⟩
  rw [radial_zero, show (2 - 1 : ℕ) = 1 from rfl, pow_one]
  refine div_neg_of_neg_of_pos ?_ (by positivity)
  push_cast
  nlinarith [sq_nonneg germRadius]

/-- **The circle map on a germ**: three times the time. -/
theorem circlePhase_fillingGerm (j : Fin 3) (t : ℝ) (q : FlatTorus 3) :
    circlePhase (fillingGerm j (t, toBundle q)) = AddCircle.toCircle (q 2) ^ 3 := by
  rw [fillingGerm_toBundle, germToQuotient, circlePhase_mk, coe_upperToFilling, phaseMap_inl,
    slopePhase]
  show direction (slope (base (germPoint j (t, q)))) ^ 3 = _
  rw [slope_base_germPoint]
  congr 1
  refine Circle.ext ?_
  rw [coe_direction (mul_ne_zero (ofReal_ne_zero.2 (radial_pos _).ne') (Circle.coe_ne_zero _)),
    norm_slopeArg, mul_div_cancel_left₀ _ (ofReal_ne_zero.2 (radial_pos _).ne')]

/-- The caps lie above the level. -/
theorem germLevel_lt_height_inr (q : Cap) : germLevel < height (capGluing.inr q) := by
  have hε := germRadius_pos
  rw [height_inr, discHeight, germLevel, div_lt_div_iff₀ (by positivity) (by positivity)]
  have hq := norm_capOffset_lt q
  have h1 := capRadius_pos
  have h2 := capRadius_lt_one
  have h3 := two_mul_germRadius_lt
  set ρ := ‖capOffset q‖
  have hρ : 0 ≤ ρ := norm_nonneg _
  have h4 : germRadius * (8 * capRadius * ρ) < 1 := by
    have : 8 * capRadius * ρ ≤ 1 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this hε.le]
  nlinarith [mul_nonneg (mul_nonneg hε.le (mul_nonneg (by linarith : (0 : ℝ) ≤ 8 * capRadius) hρ))
    (sub_nonneg.2 h4.le)]

/-- The copies are disjoint and embedded. -/
theorem injective_fillingGerm :
    Injective fun p : Fin 3 × Bundle => fillingGerm p.1 (0, p.2) := by
  rintro ⟨i, x⟩ ⟨k, x'⟩ h
  obtain ⟨q, rfl⟩ : ∃ q, toBundle q = x := Quotient.mk_surjective x
  obtain ⟨q', rfl⟩ : ∃ q', toBundle q' = x' := Quotient.mk_surjective x'
  obtain ⟨g, hg⟩ := toFillingQuotient_eq_iff.1 h
  rw [← upperToFilling_smul] at hg
  have hg1 : deck₄ g.toAdd (germPoint k (0, q')) = germPoint i (0, q) :=
    congrArg (fun a : SlopeDomain => (a : FlatTorus 4))
      (capGluing.inl_injective (congrArg Subtype.val hg))
  rw [← germPoint_deck₃] at hg1
  have hs := congrArg (fun a => slope (base a)) hg1
  simp only [slope_base_germPoint] at hs
  have ht : (deck₃ g.toAdd q') 2 = q 2 := AddCircle.injective_toCircle one_ne_zero (Circle.ext
    (mul_left_cancel₀ (ofReal_ne_zero.2 (radial_pos _).ne') hs))
  have hb := congrArg base hg1
  simp only [germPoint, base_join₄, ht] at hb
  obtain rfl : k = i := germRadius_injective (by rw [norm_slopeArg, radial_zero]) hb
  have hf := congrArg (fibre (d := 2)) hg1
  simp only [germPoint, fibre_join₄] at hf
  refine Prod.ext rfl (toBundle_eq_iff.2 ⟨g.toAdd, ?_⟩)
  rw [← join₃_fibre (deck₃ g.toAdd q'), ← join₃_fibre q, hf, ht]

/-- **The level set.** -/
theorem range_fillingGerm :
    range (fun p : Fin 3 × Bundle => fillingGerm p.1 (0, p.2)) =
      {v | heightQuotient v - germLevel = 0} := by
  have hε := germRadius_pos
  refine Subset.antisymm ?_ fun v hv => ?_
  · rintro _ ⟨⟨j, x⟩, rfl⟩
    rw [mem_ofPred_eq, heightQuotient_fillingGerm, radial_zero, germLevel, sub_self]
  obtain ⟨⟨p, hp⟩, rfl⟩ := surjective_toFillingQuotient v
  rw [mem_ofPred_eq, heightQuotient_mk, sub_eq_zero] at hv
  have hmono : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a ^ 2 / (1 + a ^ 2) = b ^ 2 / (1 + b ^ 2) → a = b := by
    intro a b ha hb e
    rw [div_eq_div_iff (by positivity) (by positivity)] at e
    exact (pow_left_inj₀ ha hb two_ne_zero).1 (by linarith)
  obtain ⟨a | q, rfl⟩ := capGluing.surjective_proj p
  · set s := slope (base (a : FlatTorus 4))
    have hs : s ≠ 0 := inl_mem_filling.1 hp
    have hn : ‖s‖ = germRadius := hmono _ _ (norm_nonneg _) hε.le hv
    have hlt : ‖s‖ < sections.r := by
      have := two_mul_germRadius_lt
      have := capRadius_le
      linarith
    obtain ⟨j, hj⟩ := sections.small _ hs hlt
    let τ : ℝ := arg s / (2 * π)
    have hz : (radial 0 : ℂ) * (AddCircle.toCircle ((τ : ℝ) : AddCircle (1 : ℝ)) : ℂ) = s := by
      rw [← polar_eq_mul_toCircle, Manifold.polar, radial_zero, mul_div_cancel₀ _ (by positivity),
        ← hn]
      exact Complex.norm_mul_exp_arg_mul_I s
    refine ⟨(j, toBundle (join₃ (fibre (d := 2) (a : FlatTorus 4)) τ)), ?_⟩
    show fillingGerm j (0, toBundle _) = _
    rw [fillingGerm_toBundle]
    refine congrArg toFillingQuotient (Subtype.ext (congrArg capGluing.inl (Subtype.ext ?_)))
    show join₄ (fibre (d := 1) (join₃ (fibre (d := 2) (a : FlatTorus 4)) τ))
      (classOf (sections.φ j ((radial 0 : ℂ) * (AddCircle.toCircle
        ((τ : ℝ) : AddCircle (1 : ℝ)) : ℂ)))) = (a : FlatTorus 4)
    rw [fibre_join₃, hz, ← hj, join₄_fibre_base]
  · have hp' : height (capGluing.inr q) = germLevel := hv
    exact absurd hp' (germLevel_lt_height_inr q).ne'

/-- **Above the level**: off the closed zero tubes of the radius of the germs. -/
theorem germLevel_lt_height_iff (p : Closed) :
    germLevel < height p ↔ p ∉ capGluing.inl ''
      {a : SlopeDomain | ‖slope (base (a : FlatTorus 4))‖ ≤ germRadius} := by
  obtain ⟨a | q, rfl⟩ := capGluing.surjective_proj p
  · show germLevel < height (capGluing.inl a) ↔ capGluing.inl a ∉ _
    rw [height_inl, capGluing.inl_injective.mem_set_image, mem_ofPred_eq, not_le, germLevel,
      slopeHeight, div_lt_div_iff₀ (by positivity) (by positivity)]
    rw [show germRadius ^ 2 * (1 + ‖slope (base (a : FlatTorus 4))‖ ^ 2) <
      ‖slope (base (a : FlatTorus 4))‖ ^ 2 * (1 + germRadius ^ 2) ↔
      germRadius ^ 2 < ‖slope (base (a : FlatTorus 4))‖ ^ 2 from
        ⟨fun h => by linarith, fun h => by linarith⟩]
    exact pow_lt_pow_iff_left₀ germRadius_pos.le (norm_nonneg _) two_ne_zero
  · refine iff_of_true (germLevel_lt_height_inr q) ?_
    rintro ⟨a, ha, e⟩
    obtain ⟨hU, -⟩ := capGluing.inl_eq_inr_iff.1 e
    rw [capGluing_U] at hU
    have h1 : capRadius⁻¹ < germRadius := lt_of_lt_of_le hU ha
    have h2 := one_lt_inv₀ capRadius_pos |>.2 capRadius_lt_one
    have h3 := two_mul_germRadius_lt
    linarith [germRadius_pos, capRadius_lt_one]

/-- **The orientations of the germs**: the standard ones are reversed. -/
theorem preservesAt_fillingGerm {oX : Manifold.Orientation (𝓡 4) Closed}
    (hX : ((FlatTorus.orientation 4).restrictOpens SlopeDomain).Preserves oX capGluing.inl)
    {oV : Manifold.Orientation (𝓡 4) FillingQuotient}
    (hV : (oX.restrictOpens Filling).Preserves oV toFillingQuotient)
    {oN : Manifold.Orientation (𝓡 3) Bundle}
    (hN : (FlatTorus.orientation 3).Preserves oN toBundle) (j : Fin 3) (x : Bundle) :
    (Manifold.lineOrientation.prod oN).PreservesAt (-oV) (fillingGerm j) ((0 : ℝ), x) := by
  obtain ⟨q, rfl⟩ : ∃ q, toBundle q = x := Quotient.mk_surjective x
  have hd := (contMDiff_germUpper j).mdifferentiableAt (x := ((0 : ℝ), q)) (n := ∞) (by simp)
  have h1 : (Manifold.lineOrientation.prod (FlatTorus.orientation 3)).PreservesAt
      ((-FlatTorus.orientation 4).restrictOpens Upper) (germUpper j) ((0 : ℝ), q) :=
    Manifold.Orientation.PreservesAt.of_comp_left (g := Subtype.val)
      ((-FlatTorus.orientation 4).restrictOpens_preserves Upper _) (preservesAt_germPoint j q)
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero) hd
  have hstd : ((FlatTorus.orientation 4).restrictOpens Upper).PreservesAt oV
      (toFillingQuotient ∘ upperToFilling) (germUpper j ((0 : ℝ), q)) :=
    (hV _).comp (preserves_upperToFilling hX _)
      (isLocalDiffeomorph_toFillingQuotient.contMDiff.mdifferentiableAt (by simp))
      (contMDiff_upperToFilling.mdifferentiableAt (by simp))
  have h2 : (Manifold.lineOrientation.prod (FlatTorus.orientation 3)).PreservesAt (-oV)
      (germToQuotient j) ((0 : ℝ), q) :=
    Manifold.Orientation.PreservesAt.comp (f := germUpper j) hstd.neg_neg h1
      ((isLocalDiffeomorph_toFillingQuotient.contMDiff.comp
        contMDiff_upperToFilling).mdifferentiableAt (by simp)) hd
  exact Manifold.Orientation.PreservesAt.of_comp_right
    (j := Prod.map (id : ℝ → ℝ) toBundle) (w := ((0 : ℝ), q))
    ((Manifold.Orientation.preservesAt_id _ _).prodMap (hN q) mdifferentiableAt_id
      (contMDiff_toBundle.mdifferentiableAt (by simp)))
    h2 ((contMDiff_fillingGerm j).mdifferentiableAt (by simp))
    (mdifferentiableAt_id.prodMap (contMDiff_toBundle.mdifferentiableAt (by simp)))

end Knot.CassonGordon.Hex

end
