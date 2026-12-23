/-
Tests of Euler numbers of spanning surfaces.
-/
import Canon.Knot.SurfaceEulerNumber
import Canon.Lemmas.Knot.EulerNumberExamples
import Canon.Lemmas.Knot.GordonLitherland.EulerSum
import Canon.Lemmas.Knot.GordonLitherland.InwardPush
import Canon.Lemmas.Knot.PlaneDiscPush
import Canon.Lemmas.Knot.GordonLitherland.SectionExistence
import Canon.Lemmas.Knot.GordonLitherland.SectionLift
import Canon.Lemmas.GordonLitherland.Nudge
import Canon.Lemmas.GordonLitherland.SignatureGlue
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Knot.SeifertMatrixBand
import Canon.Lemmas.Surface.PlanarType

/-!
# Tests of Euler numbers

* The boundary Euler number is `0` and only `0` for the flat disc, `2` and only `2` for the band
  with half a twist, and `0` and only `0` for the band with one full twist, whose two edges each
  link their push-offs `-1` times and each other's `1` time.  It is minus the sum of the framings
  of the components less twice the total linking number, for every choice of inward field.
  Neither the link alone, nor the empty set, nor a disc in whose interior the knot lies has one.
* The local index of the field `(0, 0, y₀, y₁)` at the origin of the plane `y₂ = y₃ = 0` is `1`
  and only `1`, that of `(0, 0, y₀, -y₁)` is `-1`, and a degenerate zero has none.
* The flat disc pushed into the ball has Euler number `0` and no other, and every Euler number of
  a pushed-in band with half a twist is `2`: both definitions of the Euler number agree.  The
  3-sphere has none: a normal section would vanish along the whole link.  With the empty link, the plane with the field
  `(0, 0, y₀, -y₁)` has the index sum `-1` and, not being a pushed-in surface, no Euler number.
-/

namespace Knot

namespace SurfaceEulerNumberSanity

open scoped Manifold ContDiff Topology

/-- The flat disc spans the unknot. -/
theorem spans_planeDisc : Link.IsSpanningSurface unknot planeDisc :=
  ⟨isCompact_iff_compactSpace.2 planeDisc_isOfType.compactSpace,
    Link.component_inter_nonempty convex_planeDisc.isPreconnected
      (fun x hx => ⟨(mem_carrier_unknot_iff.1 hx).2, (mem_carrier_unknot_iff.1 hx).1.le⟩)
      ⟨_, unknot.apply_mem_carrier 0 0⟩,
    fun p hp => isSurfaceAt_planeDisc (by rwa [carrier_unknot] at hp), fun p hp => by
      rw [carrier_unknot] at hp ⊢
      exact isSurfaceWithEdgeAt_planeDisc hp⟩

/-- The band with half a twist spans its edge. -/
theorem spans_halfTwistBand : Link.IsSpanningSurface halfTwistKnot halfTwistBand := by
  refine ⟨isCompact_isConnected_halfTwistBand.1,
    Link.component_inter_nonempty
      isCompact_isConnected_halfTwistBand.2.isPreconnected ?_
      ⟨_, halfTwistKnot.apply_mem_carrier 0 0⟩, ?_, ?_⟩ <;>
    rw [carrier_halfTwistKnot]
  · exact fun p hp => hp.1
  · exact fun p hp => isSurfaceAt_halfTwistBand hp.1 fun he => hp.2 ⟨hp.1, he⟩
  · exact fun p hp => isSurfaceWithEdgeAt_halfTwistBand hp.1 hp.2

/-- The band with one full twist spans its two edges. -/
theorem spans_twistedBand : Link.IsSpanningSurface bandLink twistedBand := by
  refine GordonLitherland.isSpanningSurface_of_isOrientedSurface (ν := bandNormal) (by norm_num)
    ⟨⟨0, Surface.isOfType_cylinder.of_homeomorph bandHomeomorph.symm⟩, ?_, ?_,
      contDiff_bandNormal, fun p hp => norm_bandNormal hp,
      fun γ w hγ hw => twistedBand_velocity hγ hw⟩ <;> rw [carrier_bandLink]
  · exact fun p hp => isSurfaceAt_twistedBand hp.1 fun he => hp.2 ⟨hp.1, he⟩
  · exact fun p hp => isSurfaceWithEdgeAt_twistedBand hp.1 hp.2

/-- The boundary Euler number of the flat disc is zero, and no other number. -/
theorem isBoundaryEulerNumber_planeDisc_iff (e : ℤ) :
    Link.IsBoundaryEulerNumber unknot planeDisc e ↔ e = 0 := by
  constructor
  · rintro ⟨-, v, -, hv, he⟩
    obtain ⟨ε, h⟩ := he.exists
    rw [h, Fin.sum_univ_one, Fin.sum_univ_one, curveLinkingNumber_eq_zero_of_coplanar
      (fun t => rfl) fun t => by
        have h2 := (planeDisc_cone (hv 0 t).1).1
        simp [unknot_apply, unknotCurve, h2]]
    rfl
  · rintro rfl
    refine ⟨spans_planeDisc, fun _ t => -unknotCurve t, fun _ => ⟨contDiff_unknotCurve.neg,
      fun t => by simp only [periodic_unknotCurve t]⟩,
      fun j t => ⟨neg_unknotCurve_mem_cone t, fun c => neg_unknotCurve_ne_smul j t c⟩, ?_⟩
    filter_upwards with ε
    rw [Fin.sum_univ_one, Fin.sum_univ_one, curveLinkingNumber_eq_zero_of_coplanar (fun t => rfl)
      fun t => by simp [unknot_apply, unknotCurve]]
    rfl

/-- The boundary Euler number of the band with half a twist is two, and no other number. -/
theorem isBoundaryEulerNumber_halfTwistBand_iff (e : ℤ) :
    Link.IsBoundaryEulerNumber halfTwistKnot halfTwistBand e ↔ e = 2 := by
  constructor
  · rintro ⟨-, v, hv, hmem, he⟩
    obtain ⟨ε, h, h'⟩ := (he.and (eventually_curveLinkingNumber_halfTwistKnot (hv 0).1 (hv 0).2 0
      (fun t => (hmem 0 t).1) fun t => (hmem 0 t).2)).exists
    rw [h, Fin.sum_univ_one, Fin.sum_univ_one, h']
    rfl
  · rintro rfl
    refine ⟨spans_halfTwistBand, fun _ => halfTwistInward, fun _ => ⟨contDiff_halfTwistInward,
      periodic_halfTwistInward⟩, fun j t => ⟨halfTwistInward_mem j t, fun c =>
      halfTwistInward_ne_smul j t c⟩, ?_⟩
    filter_upwards [eventually_curveLinkingNumber_halfTwistKnot contDiff_halfTwistInward
      periodic_halfTwistInward 0 (halfTwistInward_mem 0) fun t c => halfTwistInward_ne_smul 0 t c]
      with ε h
    rw [Fin.sum_univ_one, Fin.sum_univ_one, h]
    rfl

/-- The boundary Euler number of the band with one full twist is zero: all four linking numbers of
the two edges and their push-offs count. -/
theorem isBoundaryEulerNumber_twistedBand :
    Link.IsBoundaryEulerNumber bandLink twistedBand 0 := by
  set P : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun s t => bandPoint (Real.cos t) (Real.sin t) s with hP
  set w : ℝ → EuclideanSpace ℝ (Fin 3) := fun t =>
    !₂[-(Real.sin t * Real.cos t), -(Real.sin t ^ 2), Real.cos t] with hw
  have hlin : ∀ s ε t, P s t + ε • w t = P (s + ε) t := fun s ε t => by
    ext j
    fin_cases j <;> simp [hP, hw, bandPoint] <;> ring
  have hL0 : ∀ t, bandLink 0 t = P (1 / 2) (-t) := fun t => by
    show bandPoint (Real.cos t) (-Real.sin t) (1 / 2) = _
    simp [hP]
  have hL1 : ∀ t, bandLink 1 t = P (-1 / 2) t := fun t => rfl
  have hwd : ContDiff ℝ ∞ w := by
    rw [contDiff_euclidean]
    intro j
    fin_cases j
    · exact (Real.contDiff_sin.mul Real.contDiff_cos).neg
    · exact (Real.contDiff_sin.pow 2).neg
    · exact Real.contDiff_cos
  have hwp : Function.Periodic w (2 * Real.pi) := fun t => by simp [hw]
  have hmem : ∀ s t, |s| ≤ 1 / 2 → P s t ∈ twistedBand := fun s t hs =>
    ⟨_, _, s, Real.cos_sq_add_sin_sq t, hs, rfl⟩
  have hd : ∀ s t, |s| ≤ 1 / 2 → fderiv ℝ bandEdge (P s t) (w t) = -2 * s := fun s t hs => by
    rw [hP, fderiv_bandEdge_bandPoint (Real.cos_sq_add_sin_sq t) hs]
    simp [hw]
    linear_combination 2 * (-s) * (-1) * (Real.sin t ^ 2 + 1) * Real.cos_sq_add_sin_sq t
  have hzero : ∀ i t, fderiv ℝ bandEdge (bandLink i t) (deriv (bandLink i) t) = 0 := fun i t => by
    have hm : bandLink i t ∈ {x | x ∈ twistedBand ∧ bandEdge x = 0} :=
      carrier_bandLink ▸ bandLink.apply_mem_carrier i t
    have hc := ((differentiableAt_bandEdge (mem_twistedBand_iff.1 hm.1).1).hasFDerivAt
      |>.comp_hasDerivAt t (((bandLink.contDiff i).differentiable (by simp) t).hasDerivAt))
    have hf : bandEdge ∘ (bandLink i) = fun _ => (0 : ℝ) := funext fun t =>
      (carrier_bandLink ▸ bandLink.apply_mem_carrier i t :
        bandLink i t ∈ {x | x ∈ twistedBand ∧ bandEdge x = 0}).2
    rw [hf] at hc
    exact hc.unique (hasDerivAt_const t 0)
  refine ⟨spans_twistedBand, ![fun t => -w (-t), w], fun j => ?_, fun j t => ⟨?_, fun c hc => ?_⟩, ?_⟩
  · fin_cases j
    · exact ⟨(hwd.comp contDiff_neg).neg, fun t => by
        show -w (-(t + 2 * Real.pi)) = -w (-t)
        rw [neg_add, ← sub_eq_add_neg, hwp.sub_eq]⟩
    · exact ⟨hwd, hwp⟩
  · refine mem_posTangentConeAt_of_frequently_mem (Filter.Eventually.frequently ?_)
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with ε hε
    fin_cases j
    · show bandLink 0 t + ε • -w (-t) ∈ twistedBand
      rw [hL0, smul_neg, ← neg_smul, hlin]
      exact hmem _ _ (abs_le.2 ⟨by linarith [hε.2], by linarith [hε.1]⟩)
    · show bandLink 1 t + ε • w t ∈ twistedBand
      rw [hL1, hlin]
      exact hmem _ _ (abs_le.2 ⟨by linarith [hε.1], by linarith [hε.2]⟩)
  · have h1 : fderiv ℝ bandEdge (bandLink j t) ((![fun t => -w (-t), w]) j t) = 1 := by
      fin_cases j
      · show fderiv ℝ bandEdge (bandLink 0 t) (-w (-t)) = 1
        rw [hL0, map_neg, hd _ _ (by norm_num)]
        norm_num
      · show fderiv ℝ bandEdge (bandLink 1 t) (w t) = 1
        rw [hL1, hd _ _ (by norm_num)]
        norm_num
    rw [hc, map_smul, hzero, smul_zero] at h1
    exact zero_ne_one h1
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with ε hε
    have hs : ∀ s, ContDiff ℝ 1 (P s) := fun s =>
      contDiff_bandPoint Real.contDiff_cos Real.contDiff_sin contDiff_const
    have hsn : ∀ s, ContDiff ℝ 1 fun t => P s (-t) := fun s => (hs s).comp contDiff_neg
    have hp : ∀ s, Function.Periodic (P s) (2 * Real.pi) := fun s t => by simp [hP]
    have hne : ∀ a b, a ≠ b → |a| ≤ 1 / 2 → |b| ≤ 1 / 2 → ∀ s t, P a s ≠ P b t :=
      fun a b h ha hb s t e => h (bandPoint_injective (Real.cos_sq_add_sin_sq s) ha
        (Real.cos_sq_add_sin_sq t) hb e).2.2
    have h11 : ∀ a b, a ≠ b → |a| ≤ 1 / 2 → |b| ≤ 1 / 2 →
        linkingIntegral (P a) (P b) = -(4 * Real.pi) ∧
        linkingIntegral (P a) (fun t => P b (-t)) = 4 * Real.pi ∧
        linkingIntegral (fun t => P a (-t)) (P b) = 4 * Real.pi ∧
        linkingIntegral (fun t => P a (-t)) (fun t => P b (-t)) = -(4 * Real.pi) := by
      intro a b h ha hb
      have k : linkingIntegral (fun t => P a (-t)) (P b) = 4 * Real.pi := by
        rw [linkingIntegral_symm (hsn a) (hs b) (fun s t => hne a b h ha hb _ _),
          linkingIntegral_comp_neg (hs b) (hs a) (hp a) (fun s t => (hne a b h ha hb t s).symm),
          linkingIntegral_bandPoint h.symm hb ha, neg_neg]
      refine ⟨linkingIntegral_bandPoint h ha hb, ?_, k, ?_⟩
      · rw [linkingIntegral_comp_neg (hs a) (hs b) (hp b) (hne a b h ha hb),
          linkingIntegral_bandPoint h ha hb, neg_neg]
      · rw [linkingIntegral_comp_neg (hsn a) (hs b) (hp b) (fun s t => hne a b h ha hb _ _), k]
    have e0 : (fun t => bandLink 0 t + ε • (![fun t => -w (-t), w]) 0 t) =
        fun t => P (1 / 2 + -ε) (-t) := funext fun t => by
      show bandLink 0 t + ε • -w (-t) = _
      rw [hL0, smul_neg, ← neg_smul, hlin]
    have e1 : (fun t => bandLink 1 t + ε • (![fun t => -w (-t), w]) 1 t) =
        P (-1 / 2 + ε) := funext fun t => by
      show bandLink 1 t + ε • w t = _
      rw [hL1, hlin]
    have ha0 : |1 / 2 + -ε| ≤ 1 / 2 := abs_le.2 ⟨by linarith [hε.2], by linarith [hε.1]⟩
    have ha1 : |-1 / 2 + ε| ≤ 1 / 2 := abs_le.2 ⟨by linarith [hε.1], by linarith [hε.2]⟩
    have q00 := (h11 (1 / 2) (1 / 2 + -ε) (by linarith [hε.1]) (by norm_num) ha0).2.2.2
    have q01 := (h11 (1 / 2) (-1 / 2 + ε) (by linarith [hε.2]) (by norm_num) ha1).2.2.1
    have q10 := (h11 (-1 / 2) (1 / 2 + -ε) (by linarith [hε.2]) (by norm_num) ha0).2.1
    have q11 := (h11 (-1 / 2) (-1 / 2 + ε) (by linarith [hε.1]) (by norm_num) ha1).1
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, e0, e1,
      show (bandLink 0 : ℝ → _) = fun t => P (1 / 2) (-t) from funext hL0,
      show (bandLink 1 : ℝ → _) = P (-1 / 2) from funext hL1,
      Link.curveLinkingNumber_eq_of_linkingIntegral_eq (m := -1) (q00.trans (by push_cast; ring)),
      Link.curveLinkingNumber_eq_of_linkingIntegral_eq (m := 1) (q01.trans (by push_cast; ring)),
      Link.curveLinkingNumber_eq_of_linkingIntegral_eq (m := 1) (q10.trans (by push_cast; ring)),
      Link.curveLinkingNumber_eq_of_linkingIntegral_eq (m := -1) (q11.trans (by push_cast; ring))]
    rfl

/-- The band with one full twist has no other boundary Euler number. -/
theorem isBoundaryEulerNumber_twistedBand_iff (e : ℤ) :
    Link.IsBoundaryEulerNumber bandLink twistedBand e ↔ e = 0 := by
  obtain ⟨e₀, -, hu⟩ := GordonLitherland.exists_isBoundaryEulerNumber spans_twistedBand
  exact ⟨fun h => (hu e h).trans (hu 0 isBoundaryEulerNumber_twistedBand).symm,
    fun h => h ▸ isBoundaryEulerNumber_twistedBand⟩

/-- The footnote's formula `-e (F, L) = -e (F) + 2 lk (L)`: whatever inward field is chosen, the
number is minus the sum of the framings `lk (Lᵢ, L̂ᵢ)` less twice the total linking number. -/
theorem eq_neg_sum_framings_sub_two_mul_totalLinkingNumber {n : ℕ}
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {F : Set (EuclideanSpace ℝ (Fin 3))} {e : ℤ}
    (he : L.IsBoundaryEulerNumber F e) {w : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hw : ∀ j, ContDiff ℝ ∞ (w j) ∧ Function.Periodic (w j) (2 * Real.pi))
    (hin : ∀ j t, w j t ∈ posTangentConeAt F (L j t) ∧ ∀ c : ℝ, w j t ≠ c • deriv (L j) t) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      e = -∑ i, curveLinkingNumber (L i) (fun t => L i t + ε • w i t) -
        2 * L.totalLinkingNumber := by
  classical
  obtain ⟨m, hm, -⟩ := he.1.exists_transferLinkingNumber
  have h2 := GordonLitherland.two_mul_boundaryEulerNumber he.1 hm he
  have hcross : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i j, i ≠ j →
      curveLinkingNumber (L i) (fun t => L j t + ε • w j t) = L.linkingNumber i j :=
    Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => by
      by_cases hij : i = j
      · exact Filter.Eventually.of_forall fun ε h => absurd hij h
      · refine ((GordonLitherland.eventually_curveLinkingNumber_push (L.contDiff i) (L.periodic i)
          (L.contDiff j) (L.periodic j) (hw j).1 (hw j).2
          fun s t => L.apply_ne_of_ne hij s t).filter_mono nhdsWithin_le_nhds).mono fun ε h _ => ?_
        rw [h.2, Link.linkingNumber, if_neg hij]
  filter_upwards [hcross, Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j =>
    he.1.eventually_transferLinkingNumber_eq (hm i j) hw hin] with ε hc hmε
  have hsplit : ∑ i, ∑ j, curveLinkingNumber (L i) (fun t => L j t + ε • w j t) =
      ∑ i, curveLinkingNumber (L i) (fun t => L i t + ε • w i t) + 2 * L.totalLinkingNumber := by
    have hp : ∀ i j, curveLinkingNumber (L i) (fun t => L j t + ε • w j t) =
        (if i = j then curveLinkingNumber (L i) (fun t => L i t + ε • w i t) else 0) +
          ((if i < j then L.linkingNumber i j else 0) +
            (if j < i then L.linkingNumber j i else 0)) := fun i j => by
      rcases lt_trichotomy i j with h | h | h
      · simp [h, h.ne, h.not_gt, hc i j h.ne]
      · subst h
        simp
      · simp [h, h.ne', h.not_gt, hc i j h.ne', L.linkingNumber_symm j i]
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hp i j]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [Finset.sum_comm (f := fun i j => if j < i then L.linkingNumber j i else 0)]
    simp only [Link.totalLinkingNumber]
    ring
  simp only [hmε, ← Finset.mul_sum, hsplit] at h2
  linarith

/-- A disc in whose interior the knot lies is not a spanning surface, and has no boundary Euler
number, although vectors into it that are not tangent to the knot exist. -/
theorem not_isBoundaryEulerNumber_discTwo (e : ℤ) :
    ¬ Link.IsBoundaryEulerNumber unknot
      {x : EuclideanSpace ℝ (Fin 3) | x 2 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ 4} e := by
  rintro ⟨hF, -⟩
  obtain ⟨φ, hφ, hpφ, hF', hC⟩ := hF.2.2.2 _ (unknot.apply_mem_carrier 0 0)
  obtain ⟨h1, h2⟩ := differentiableAt_of_mem_maximalAtlas hφ hpφ
  have hedge : φ (unknot 0 0) 1 = 0 :=
    (hC ▸ Set.mem_image_of_mem φ ⟨hpφ, unknot.apply_mem_carrier 0 0⟩ : φ (unknot 0 0) ∈
      φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ y 1 = 0}).2.2
  refine false_of_chart_coordPlane_halfPlane φ hpφ h1 h2 hedge 2 ?_
  filter_upwards [φ.open_source.mem_nhds hpφ,
    (isOpen_lt (f := fun y : EuclideanSpace ℝ (Fin 3) => y 0 ^ 2 + y 1 ^ 2) (g := fun _ => 4)
      (by fun_prop) continuous_const).mem_nhds
      (show unknot 0 0 ∈ _ by simp [unknot_apply, unknotCurve])]
    with y hy hy1 hy2
  exact (hF' ▸ Set.mem_image_of_mem φ ⟨hy, by simpa [unknot_apply, unknotCurve] using hy2,
    le_of_lt hy1⟩ : φ y ∈ φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ 0 ≤ y 1}).2

/-- The link alone has no boundary Euler number: all vectors of its cones are tangent to it. -/
theorem not_isBoundaryEulerNumber_carrier (e : ℤ) :
    ¬ Link.IsBoundaryEulerNumber unknot unknot.carrier e := by
  rintro ⟨-, v, -, hv, -⟩
  obtain ⟨hmem, hne⟩ := hv 0 0
  rw [carrier_unknot] at hmem
  have hx := fun i : Fin 3 => (EuclideanSpace.proj i :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt (x := unknotCurve 0)
  have hcone := posTangentConeAt_subset_tangentConeAt hmem
  rw [unknot_apply] at hcone
  have h2 := fderiv_eq_zero_of_mem_tangentConeAt (hx 2)
    (eventually_mem_nhdsWithin.mono fun x (hx : x ∈ planeCircle) => by
      show x 2 = unknotCurve 0 2
      rw [hx.2]; rfl) hcone
  have h1 := fderiv_eq_zero_of_mem_tangentConeAt (((hx 0).pow 2).add ((hx 1).pow 2))
    (eventually_mem_nhdsWithin.mono fun x (hx : x ∈ planeCircle) => by
      show x 0 ^ 2 + x 1 ^ 2 = unknotCurve 0 0 ^ 2 + unknotCurve 0 1 ^ 2
      rw [hx.1]; simp [unknotCurve]) hcone
  simp [unknotCurve] at h1 h2
  refine hne (v 0 0 1) ?_
  rw [deriv_unknot]
  ext j
  fin_cases j <;> simp [h1, h2]

/-- The empty set has no boundary Euler number. -/
theorem not_isBoundaryEulerNumber_empty (e : ℤ) :
    ¬ Link.IsBoundaryEulerNumber unknot ∅ e := by
  rintro ⟨-, v, -, hv, -⟩
  have h := posTangentConeAt_subset_tangentConeAt (hv 0 0).1
  simpa using mem_closure_of_nonempty_tangentConeAt ⟨_, h⟩

/-- At the origin of the plane `y₂ = y₃ = 0` the field `(0, 0, y₀, y₁)` has local index `1` and
no other, the field `(0, 0, y₀, -y₁)` has local index `-1` and no other, and the degenerate field
`(0, 0, y₀, 0)` has none. -/
theorem isLocalIndex_plane_iff (k : ℤ) :
    (Link.IsEulerNumber.IsLocalIndex {y : EuclideanSpace ℝ (Fin 4) | y 2 = 0 ∧ y 3 = 0}
        (fun y => !₂[0, 0, y 0, y 1]) 0 k ↔ k = 1) ∧
      (Link.IsEulerNumber.IsLocalIndex {y : EuclideanSpace ℝ (Fin 4) | y 2 = 0 ∧ y 3 = 0}
        (fun y => !₂[0, 0, y 0, -y 1]) 0 k ↔ k = -1) ∧
      ¬ Link.IsEulerNumber.IsLocalIndex {y : EuclideanSpace ℝ (Fin 4) | y 2 = 0 ∧ y 3 = 0}
        (fun y => !₂[0, 0, y 0, 0]) 0 k := by
  have e : ∀ γ δ : ℝ, (fun y : EuclideanSpace ℝ (Fin 4) =>
      (!₂[0, 0, γ * y 0, δ * y 1] : EuclideanSpace ℝ (Fin 4))) = planeNormalField γ δ :=
    fun γ δ => funext fun y => (planeNormalField_apply γ δ y).symm
  have e1 := e 1 1
  have e2 := e 1 (-1)
  have e3 := e 1 0
  simp only [one_mul, neg_one_mul, zero_mul] at e1 e2 e3
  set φ₀ : ℝ × ℝ → EuclideanSpace ℝ (Fin 4) := fun q => !₂[q.1, q.2, 0, 0] with hφ₀
  have hφd : ContDiff ℝ 1 φ₀ := by
    rw [contDiff_euclidean]
    intro j
    fin_cases j
    exacts [contDiff_fst, contDiff_snd, contDiff_const, contDiff_const]
  have hD : ∀ γ δ : ℝ, (Matrix.of ![(fderiv ℝ φ₀ 0 (1, 0)).ofLp, (fderiv ℝ φ₀ 0 (0, 1)).ofLp,
      (fderiv ℝ (planeNormalField γ δ ∘ φ₀) 0 (1, 0)).ofLp,
      (fderiv ℝ (planeNormalField γ δ ∘ φ₀) 0 (0, 1)).ofLp]).det = γ * δ := fun γ δ => by
    have hd := ((hφd.differentiable (by simp)) 0).hasFDerivAt
    have hv : ∀ v : ℝ × ℝ, fderiv ℝ φ₀ 0 v = φ₀ v := fun v => by
      ext j
      have h1 := (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).hasFDerivAt.comp 0 hd
      fin_cases j
      · exact DFunLike.congr_fun (h1.unique (hasFDerivAt_fst (p := (0 : ℝ × ℝ)))) v
      · exact DFunLike.congr_fun (h1.unique (hasFDerivAt_snd (p := (0 : ℝ × ℝ)))) v
      · exact DFunLike.congr_fun (h1.unique (hasFDerivAt_const (0 : ℝ) (0 : ℝ × ℝ))) v
      · exact DFunLike.congr_fun (h1.unique (hasFDerivAt_const (0 : ℝ) (0 : ℝ × ℝ))) v
    rw [((planeNormalField γ δ).hasFDerivAt.comp 0 hd).fderiv]
    simp only [ContinuousLinearMap.comp_apply, hv, planeNormalField_apply]
    show (Matrix.of ![![(1 : ℝ), 0, 0, 0], ![0, 1, 0, 0], ![0, 0, γ * 1, δ * 0],
      ![0, 0, γ * 0, δ * 1]]).det = γ * δ
    rw [det_planeFrame]
    ring
  have hex : ∀ γ δ : ℝ, ∀ k : ℤ, (0 < γ * δ ∧ k = 1) ∨ (γ * δ < 0 ∧ k = -1) →
      Link.IsEulerNumber.IsLocalIndex {y : EuclideanSpace ℝ (Fin 4) | y 2 = 0 ∧ y 3 = 0}
        (planeNormalField γ δ) 0 k := fun γ δ k hk => by
    refine ⟨φ₀, hφd.contDiffAt, ?_, Filter.Eventually.of_forall fun q => ⟨rfl, rfl⟩, ?_⟩
    · ext j
      fin_cases j <;> simp [hφ₀]
    · show (0 < _ ∧ k = 1) ∨ (_ < 0 ∧ k = -1)
      rw [hD]
      exact hk
  have huniq : ∀ γ δ : ℝ, ∀ k : ℤ,
      Link.IsEulerNumber.IsLocalIndex {y : EuclideanSpace ℝ (Fin 4) | y 2 = 0 ∧ y 3 = 0}
        (planeNormalField γ δ) 0 k → (0 < γ * δ ∧ k = 1) ∨ (γ * δ < 0 ∧ k = -1) := by
    rintro γ δ k ⟨φ, hφ, -, hmem, hk⟩
    obtain ⟨J, hJ⟩ := det_planeNormalField γ δ hφ hmem
    rcases hk with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> rw [hJ] at h
    · exact Or.inl ⟨pos_of_mul_pos_left h (sq_nonneg J), rfl⟩
    · exact Or.inr ⟨neg_of_mul_neg_left h (sq_nonneg J), rfl⟩
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩
  · rw [e1] at h
    rcases huniq 1 1 k h with ⟨-, r⟩ | ⟨r, -⟩
    · exact r
    · norm_num at r
  · rw [e1]
    exact hex 1 1 k (Or.inl ⟨by norm_num, h⟩)
  · rw [e2] at h
    rcases huniq 1 (-1) k h with ⟨r, -⟩ | ⟨-, r⟩
    · norm_num at r
    · exact r
  · rw [e2]
    exact hex 1 (-1) k (Or.inr ⟨by norm_num, h⟩)
  · rw [e3] at h
    rcases huniq 1 0 k h with ⟨r, -⟩ | ⟨r, -⟩ <;> norm_num at r

/-- The flat disc pushed into the ball has Euler number zero. -/
theorem isEulerNumber_pushed_planeDisc :
    Link.IsEulerNumber unknot ((fun x => ((1 + x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) / 2) •
      (stereoInv x : EuclideanSpace ℝ (Fin 4))) '' planeDisc) 0 := by
  have h2 : ∀ y ∈ (fun x : EuclideanSpace ℝ (Fin 3) => ((1 + x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) / 2) •
      (stereoInv x : EuclideanSpace ℝ (Fin 4))) '' planeDisc, y 2 = 0 := by
    rintro _ ⟨x, hx, rfl⟩
    simp [stereoInv_apply, hx.1]
  have hspan : Link.IsSpanningSurface unknot planeDisc :=
    ⟨isCompact_iff_compactSpace.2 planeDisc_isOfType.compactSpace,
      Link.component_inter_nonempty convex_planeDisc.isPreconnected
        (fun x hx => ⟨(mem_carrier_unknot_iff.1 hx).2, (mem_carrier_unknot_iff.1 hx).1.le⟩)
        ⟨_, unknot.apply_mem_carrier 0 0⟩,
      fun p hp => isSurfaceAt_planeDisc (by rwa [carrier_unknot] at hp), fun p hp => by
        rw [carrier_unknot] at hp ⊢
        exact isSurfaceWithEdgeAt_planeDisc hp⟩
  refine ⟨⟨planeDisc, hspan, discDepth, contDiff_discDepth, fun p => discDepth_eq_zero,
    fun p => discDepth_mem_Ioo, fun i t w hw hne => ?_, ?_⟩, planeDisc,
    fun _ => EuclideanSpace.single (2 : Fin 3) (1 : ℝ),
    fun _ => EuclideanSpace.single (2 : Fin 4) (1 : ℝ), isOrientedSurface_planeDisc, contDiff_const,
    fun p hp w hw => inner_single_two_eq_zero h2 (h2 p hp) hw, fun i t => ?_, ∅, fun _ => 0, ?_,
    by simp, by simp⟩
  · rw [unknot_apply] at hw ⊢
    rw [fderiv_discDepth_unknotCurve]
    linarith [planeDisc_cone_strict hw hne]
  · refine Set.image_congr fun x _ => ?_
    congr 1
    unfold discDepth
    ring
  · rw [unknot_apply, fderiv_stereoInv_unknotCurve_single, sub_self]
    exact Submodule.zero_mem _
  · simp

/-- An Euler number of a pushed-in spanning surface is the boundary Euler number of the surface:
the two descriptions of the invariant agree. -/
theorem eq_of_isEulerNumber_of_isBoundaryEulerNumber {n : ℕ}
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {F : Set (EuclideanSpace ℝ (Fin 3))}
    {F' : Set (EuclideanSpace ℝ (Fin 4))} {e e' : ℤ} (hF : L.IsSpanningSurface F)
    (hpush : L.IsPushedIn F F') (he : L.IsEulerNumber F' e)
    (he' : L.IsBoundaryEulerNumber F e') : e = e' := by
  obtain ⟨f, hf, hf0, hf01, hfd, rfl⟩ := hpush
  obtain ⟨-, v, hv, hin, hev⟩ := he'
  obtain ⟨m, hm, -⟩ := hF.exists_transferLinkingNumber
  have hlt : ∀ y ∈ F, f y < 1 := fun y hy => by
    by_cases hyL : y ∈ L.carrier
    · rw [hf0 y hyL]
      exact one_pos
    · exact (hf01 y ⟨hy, hyL⟩).2
  have h2 := hF.two_mul_eulerNumber_eq hf hf0 hlt hfd hm he
  have hmeq : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i j,
      m i j = 2 * curveLinkingNumber (L i) (fun t => L j t + ε • v j t) :=
    Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j =>
      hF.eventually_transferLinkingNumber_eq (hm i j) hv hin
  obtain ⟨ε, h, hm'⟩ := (hev.and hmeq).exists
  simp only [hm', ← Finset.mul_sum] at h2
  omega

/-- The flat disc pushed into the ball has Euler number zero, and no other number. -/
theorem isEulerNumber_pushed_planeDisc_iff (e : ℤ) :
    Link.IsEulerNumber unknot ((fun x => ((1 + x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) / 2) •
      (stereoInv x : EuclideanSpace ℝ (Fin 4))) '' planeDisc) e ↔ e = 0 := by
  refine ⟨fun he => ?_, fun he => he ▸ isEulerNumber_pushed_planeDisc⟩
  have hspan : Link.IsSpanningSurface unknot planeDisc :=
    ⟨isCompact_iff_compactSpace.2 planeDisc_isOfType.compactSpace,
      Link.component_inter_nonempty convex_planeDisc.isPreconnected
        (fun x hx => ⟨(mem_carrier_unknot_iff.1 hx).2, (mem_carrier_unknot_iff.1 hx).1.le⟩)
        ⟨_, unknot.apply_mem_carrier 0 0⟩,
      fun p hp => isSurfaceAt_planeDisc (by rwa [carrier_unknot] at hp), fun p hp => by
        rw [carrier_unknot] at hp ⊢
        exact isSurfaceWithEdgeAt_planeDisc hp⟩
  refine eq_of_isEulerNumber_of_isBoundaryEulerNumber hspan ⟨discDepth, contDiff_discDepth,
    fun p => discDepth_eq_zero, fun p => discDepth_mem_Ioo, fun i t w hw hne => ?_, ?_⟩ he
    ((isBoundaryEulerNumber_planeDisc_iff 0).2 rfl)
  · rw [unknot_apply] at hw ⊢
    rw [fderiv_discDepth_unknotCurve]
    linarith [planeDisc_cone_strict hw hne]
  · refine Set.image_congr fun x _ => ?_
    congr 1
    unfold discDepth
    ring

/-- Every Euler number of a band with half a twist pushed into the ball is two: with this
orientation convention the Seifert framing of its edge lies two turns from the band. -/
theorem eq_two_of_isEulerNumber_pushed_halfTwistBand {F' : Set (EuclideanSpace ℝ (Fin 4))}
    {e : ℤ} (hpush : Link.IsPushedIn halfTwistKnot halfTwistBand F')
    (he : Link.IsEulerNumber halfTwistKnot F' e) : e = 2 := by
  have hspan : Link.IsSpanningSurface halfTwistKnot halfTwistBand := by
    refine ⟨isCompact_isConnected_halfTwistBand.1,
      Link.component_inter_nonempty
        isCompact_isConnected_halfTwistBand.2.isPreconnected ?_
        ⟨_, halfTwistKnot.apply_mem_carrier 0 0⟩, ?_, ?_⟩ <;>
      rw [carrier_halfTwistKnot]
    · exact fun p hp => hp.1
    · exact fun p hp => isSurfaceAt_halfTwistBand hp.1 fun he => hp.2 ⟨hp.1, he⟩
    · exact fun p hp => isSurfaceWithEdgeAt_halfTwistBand hp.1 hp.2
  exact eq_of_isEulerNumber_of_isBoundaryEulerNumber hspan hpush he
    ((isBoundaryEulerNumber_halfTwistBand_iff 2).2 rfl)

/-- Every spanning surface has exactly one boundary Euler number: the inward field does not
matter. -/
theorem existsUnique_isBoundaryEulerNumber {n : ℕ}
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {F : Set (EuclideanSpace ℝ (Fin 3))}
    (hF : L.IsSpanningSurface F) : ∃! e, L.IsBoundaryEulerNumber F e :=
  GordonLitherland.exists_isBoundaryEulerNumber hF

/-- Every push-in of a spanning surface has exactly one Euler number, the boundary Euler number
of the surface: the Seifert surface and the section do not matter. -/
theorem isEulerNumber_iff_isBoundaryEulerNumber {n : ℕ} (hn : 0 < n)
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {F : Set (EuclideanSpace ℝ (Fin 3))}
    {F' : Set (EuclideanSpace ℝ (Fin 4))} (hF : L.IsSpanningSurface F)
    (hpush : L.IsPushedIn F F') (e : ℤ) :
    L.IsEulerNumber F' e ↔ L.IsBoundaryEulerNumber F e := by
  obtain ⟨e₀, he₀⟩ : ∃ e₀, L.IsEulerNumber F' e₀ := by
    obtain ⟨f, hf, hf0, hf01, hfd, rfl⟩ := hpush
    have hlt : ∀ y ∈ F, f y < 1 := fun y hy => by
      by_cases hyL : y ∈ L.carrier
      · rw [hf0 y hyL]
        exact one_pos
      · exact (hf01 y ⟨hy, hyL⟩).2
    obtain ⟨S, ν, hS⟩ := exists_isOrientedSurface hn L
    obtain ⟨W, U, b, Z, hW, hFW, hU, hb, hUn, hbd, hZ, hZL, hreg⟩ :=
      hF.exists_section hf hf0 (fun p hp => (hf01 p hp).1) hfd hS.2.1
        (fun i t => hS.unit_normal_link i t) contDiff_stereoLam stereoLam_pos
    obtain ⟨e₀, he₀⟩ := exists_isIndexSum_of_section hS hF hf hf0 hlt hW hFW hU hb hUn hbd
      (Z.finite_toSet.subset fun x hx => (hZ x).2 hx)
      fun x hx hb0 hU0 => ⟨hZL x ((hZ x).2 ⟨hx, hb0, hU0⟩), hreg x ((hZ x).2 ⟨hx, hb0, hU0⟩)⟩
    exact ⟨e₀, ⟨F, hF, f, hf, hf0, hf01, hfd, rfl⟩, he₀⟩
  obtain ⟨e₁, he₁, hu⟩ := existsUnique_isBoundaryEulerNumber hF
  constructor
  · intro he
    rwa [eq_of_isEulerNumber_of_isBoundaryEulerNumber hF hpush he he₁]
  · intro he
    rwa [hu e he, ← eq_of_isEulerNumber_of_isBoundaryEulerNumber hF hpush he₀ he₁]

/-- The band with half a twist can be pushed into the ball, and every push-in has the Euler number
two: a value which is not zero, on a surface which is not orientable. -/
theorem exists_isEulerNumber_pushed_halfTwistBand :
    (∃ F', Link.IsPushedIn halfTwistKnot halfTwistBand F') ∧
      ∀ F', Link.IsPushedIn halfTwistKnot halfTwistBand F' →
        Link.IsEulerNumber halfTwistKnot F' 2 := by
  have hspan : Link.IsSpanningSurface halfTwistKnot halfTwistBand := by
    refine ⟨isCompact_isConnected_halfTwistBand.1,
      Link.component_inter_nonempty
        isCompact_isConnected_halfTwistBand.2.isPreconnected ?_
        ⟨_, halfTwistKnot.apply_mem_carrier 0 0⟩, ?_, ?_⟩ <;>
      rw [carrier_halfTwistKnot]
    · exact fun p hp => hp.1
    · exact fun p hp => isSurfaceAt_halfTwistBand hp.1 fun he => hp.2 ⟨hp.1, he⟩
    · exact fun p hp => isSurfaceWithEdgeAt_halfTwistBand hp.1 hp.2
  exact ⟨hspan.exists_isPushedIn, fun F' hpush =>
    (isEulerNumber_iff_isBoundaryEulerNumber one_pos hspan hpush 2).2
      ((isBoundaryEulerNumber_halfTwistBand_iff 2).2 rfl)⟩

/-- The 3-sphere has no normal index sum: a section normal to it would vanish on the whole link. -/
theorem not_isIndexSum_sphere (e : ℤ) :
    ¬ Link.IsEulerNumber.IsIndexSum unknot (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) e := by
  rintro ⟨S, ν, s, -, -, horth, hlink, Z, index, hZ, -, -⟩
  have hσd : ∀ x, HasFDerivAt (fun x => (stereoInv x : EuclideanSpace ℝ (Fin 4)))
      (fderiv ℝ (fun x => (stereoInv x : EuclideanSpace ℝ (Fin 4))) x) x := fun x =>
    ((contDiff_coe_stereoInv.differentiable (by simp)) x).hasFDerivAt
  have hzero : ∀ t, s (stereoInv (unknotCurve t) : EuclideanSpace ℝ (Fin 4)) = 0 := by
    intro t
    set x := unknotCurve t
    set P : EuclideanSpace ℝ (Fin 4) := (stereoInv x : EuclideanSpace ℝ (Fin 4)) with hP
    set A := fderiv ℝ (fun x => (stereoInv x : EuclideanSpace ℝ (Fin 4))) x
    have hcone : tangentConeAt ℝ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) P ⊆
        ((Submodule.span ℝ {P})ᗮ : Submodule ℝ (EuclideanSpace ℝ (Fin 4))) := fun w hw => by
      have h := fderiv_eq_zero_of_mem_tangentConeAt ((hasFDerivAt_id P).norm_sq)
        (eventually_mem_nhdsWithin.mono fun y hy => by
          show ‖y‖ ^ 2 = ‖P‖ ^ 2
          rw [mem_sphere_zero_iff_norm.1 hy, mem_sphere_zero_iff_norm.1 (stereoInv x).2]) hw
      rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right]
      simpa using h
    have hrange : ∀ v, A v ∈ tangentConeAt ℝ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) P :=
      fun v => by
        have hm := ((hσd x).hasFDerivWithinAt (s := Set.univ)).mapsTo_tangent_cone
          (show v ∈ tangentConeAt ℝ (Set.univ : Set (EuclideanSpace ℝ (Fin 3))) x by simp)
        refine tangentConeAt_mono ?_ hm
        rintro _ ⟨y, -, rfl⟩
        exact (stereoInv y).2
    have hle : LinearMap.range A.toLinearMap ≤ (Submodule.span ℝ {P})ᗮ := by
      rintro _ ⟨v, rfl⟩
      exact hcone (hrange v)
    have hP0 : P ≠ 0 := fun h => by
      have := mem_sphere_zero_iff_norm.1 (stereoInv x).2
      rw [← hP, h, norm_zero] at this
      exact zero_ne_one this
    have heq : LinearMap.range A.toLinearMap = (Submodule.span ℝ {P})ᗮ := by
      refine Submodule.eq_of_le_of_finrank_eq hle ?_
      have h1 := LinearMap.finrank_range_of_inj (f := A.toLinearMap)
        (fderiv_coe_stereoInv_injective x)
      have h2 := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {P})
      rw [finrank_span_singleton hP0, finrank_euclideanSpace_fin] at h2
      rw [h1, finrank_euclideanSpace_fin]
      omega
    have hsub : s P - A (ν x) ∈ (Submodule.span ℝ {P})ᗮ :=
      (Submodule.span_le.2 hcone) (hlink 0 t)
    have hsP : s P ∈ LinearMap.range A.toLinearMap := by
      rw [heq]
      have := Submodule.add_mem _ hsub (hle ⟨ν x, rfl⟩)
      simpa using this
    obtain ⟨v, hv⟩ := hsP
    have h0 := horth P (stereoInv x).2 _ (hrange v)
    rw [show A v = s P from hv, real_inner_self_eq_norm_sq] at h0
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h0)
  have hinf : ((fun t => (stereoInv (unknotCurve t) : EuclideanSpace ℝ (Fin 4))) ''
      Set.Icc (0 : ℝ) 1).Infinite := by
    refine (Set.Icc_infinite zero_lt_one).image fun a ha b hb h => ?_
    have h' := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0)
      (stereoInv_injective (Subtype.ext h))
    exact Real.injOn_cos ⟨ha.1, by linarith [ha.2, Real.pi_gt_three]⟩
      ⟨hb.1, by linarith [hb.2, Real.pi_gt_three]⟩ h'
  refine hinf (Z.finite_toSet.subset ?_)
  rintro _ ⟨t, -, rfl⟩
  rw [hZ]
  exact ⟨(stereoInv _).2, hzero t⟩

/-- The Euler number is the sum of the local indices, a negative number here: for the empty link
and the plane `y₂ = y₃ = 0` the field `(0, 0, y₀, -y₁)` gives `-1`. -/
theorem isIndexSum_plane_neg_one :
    Link.IsEulerNumber.IsIndexSum (trivialLink 0) {y : EuclideanSpace ℝ (Fin 4) | y 2 = 0 ∧ y 3 = 0}
      (-1) := by
  have e : (fun y : EuclideanSpace ℝ (Fin 4) =>
      (!₂[0, 0, y 0, -y 1] : EuclideanSpace ℝ (Fin 4))) = planeNormalField 1 (-1) :=
    funext fun y => by rw [planeNormalField_apply, one_mul, neg_one_mul]
  have hc : (trivialLink 0).carrier = ∅ := Link.carrier_eq_empty _
  refine ⟨∅, fun _ => 0, fun y => !₂[0, 0, y 0, -y 1],
    ⟨⟨isCompact_empty, fun p hp => hp.1.elim, fun p hp => (hc ▸ hp : p ∈ (∅ : Set _)).elim,
      fun p hp => hp.elim⟩, contDiff_const, fun p hp => hp.elim,
      fun γ w hγ _ => (hγ 0 le_rfl).elim⟩,
    e ▸ (planeNormalField 1 (-1)).contDiff, fun p hp w hw => ?_, fun i => i.elim0,
    {0}, fun _ => -1, ?_, ?_, by simp⟩
  · have h2 := fderiv_eq_zero_of_mem_tangentConeAt
      ((EuclideanSpace.proj (2 : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).hasFDerivAt (x := p))
      (eventually_mem_nhdsWithin.mono fun x hx => hx.1.trans hp.1.symm) hw
    have h3 := fderiv_eq_zero_of_mem_tangentConeAt
      ((EuclideanSpace.proj (3 : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).hasFDerivAt (x := p))
      (eventually_mem_nhdsWithin.mono fun x hx => hx.2.trans hp.2.symm) hw
    have h2' : w 2 = 0 := h2
    have h3' : w 3 = 0 := h3
    simp [PiLp.inner_apply, Fin.sum_univ_four, h2', h3']
  · ext y
    simp only [Finset.coe_singleton, Set.mem_singleton_iff]
    constructor
    · rintro rfl
      refine ⟨⟨rfl, rfl⟩, ?_⟩
      ext j
      fin_cases j <;> simp
    · rintro ⟨⟨h2, h3⟩, h⟩
      ext j
      fin_cases j
      · simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 2) h
      · simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 3) h
      · exact h2
      · exact h3
  · intro p hp
    rw [Finset.mem_singleton.1 hp]
    exact (isLocalIndex_plane_iff (-1)).2.1.2 rfl

/-- Only pushed-in spanning surfaces have Euler numbers: the unbounded plane of the previous
example has none, although it has an index sum. -/
theorem not_isEulerNumber_plane (e : ℤ) :
    ¬ Link.IsEulerNumber (trivialLink 0) {y : EuclideanSpace ℝ (Fin 4) | y 2 = 0 ∧ y 3 = 0} e := by
  rintro ⟨⟨F, hF, f, -, -, hio, -, he⟩, -⟩
  obtain ⟨x, hx, hxe⟩ : (!₂[2, 0, 0, 0] : EuclideanSpace ℝ (Fin 4)) ∈
      (fun x => (1 - f x) • (stereoInv x : EuclideanSpace ℝ (Fin 4))) '' F :=
    he ▸ ⟨rfl, rfl⟩
  have hc : x ∉ (trivialLink 0).carrier := by simp [Link.carrier]
  obtain ⟨h0, h1⟩ := hio x ⟨hx, hc⟩
  have hn := congrArg norm hxe
  simp only [norm_smul_stereoInv h1.le] at hn
  have h2 : ‖(!₂[2, 0, 0, 0] : EuclideanSpace ℝ (Fin 4))‖ = 2 := by
    rw [EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_four]
  linarith

end SurfaceEulerNumberSanity

end Knot
