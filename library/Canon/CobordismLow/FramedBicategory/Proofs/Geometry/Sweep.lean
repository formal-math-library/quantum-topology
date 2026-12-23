import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.SweepMap
import Canon.Lemmas.CobordismLow.CurveFraming
import Canon.Lemmas.CobordismLow.FramedDiffeo
import Canon.Lemmas.CobordismLow.Immersion
import Canon.Lemmas.CobordismLow.VerticalComp

/-!
# Framed 1-bordisms with diffeomorphic framed curves are inverse to each other's sweeps

A diffeomorphism between the surfaces of two framed 1-bordisms which keeps heights, commutes with
translation in height, carries the one framing to the other and fixes the points at early and at
late times is swept out by a framed 2-bordism. Sweeps compose to sweeps, and the sweep of the
identity is equivalent to the cylinder.

## Main definitions

* `CobordismLow.IsExactDiffeo`: such a diffeomorphism, given by the map of curves.
* `CobordismLow.FramedTwoBordism.IsSweep`: a 2-bordism swept out by one.

## Main results

* `CobordismLow.IsExactDiffeo.exists_inverse`: mutually inverse 2-bordisms.
-/

open Set Filter Topology Real Function
open scoped ContDiff

noncomputable section

namespace CobordismLow

open FramedSurface

variable {X Y : FramedPoints} {M N P : FramedBordism X Y}
  {φ ψ χ : ℝ × Ambient → ℝ × Ambient}

/-- The surface of a framed 1-bordism is the cylinder on its curve. -/
theorem FramedBordism.carrier_eq_heightCylinder (M : FramedBordism X Y) :
    M.toSurface.carrier = heightCylinder M.curve :=
  Set.ext fun q ↦ ⟨fun h ↦ ⟨trivial, (M.mem_carrier_iff_zero q).1 h⟩,
    fun h ↦ (M.mem_carrier_iff_zero q).2 h.2⟩

/-- The curve of a framed 1-bordism is compact over intervals of time. -/
theorem FramedBordism.isCompact_curve_inter (M : FramedBordism X Y) (a b : ℝ) :
    IsCompact (M.curve ∩ Icc a b ×ˢ univ) := by
  have h : M.curve ∩ Icc a b ×ˢ univ =
      Prod.snd '' (M.toSurface.carrier ∩ heightTime ⁻¹' ({0} ×ˢ Icc a b)) := by
    ext p
    constructor
    · rintro ⟨hp, hpt, -⟩
      exact ⟨(0, p), ⟨hp, rfl, hpt⟩, rfl⟩
    · rintro ⟨⟨s, p⟩, ⟨hp, hs, hpt⟩, rfl⟩
      obtain rfl : s = 0 := hs
      exact ⟨hp, hpt, trivial⟩
  rw [h]
  exact (M.isCompact_line a b).image continuous_snd

/-- Maps which are locally framed maps of agreeing surfaces are framed maps. -/
theorem isFramedMap_of_local {S T : FramedSurface} {f : SurfaceSpace → SurfaceSpace}
    (h : ∀ p ∈ S.carrier, ∃ (S' T' : FramedSurface) (f' : SurfaceSpace → SurfaceSpace)
      (U V : Set SurfaceSpace), IsFramedMap f' S' T' ∧ IsOpen U ∧ p ∈ U ∧ AgreeOn U S S' ∧
        AgreeOn V T T' ∧ EqOn f f' (S.carrier ∩ U) ∧ f' p ∈ V) :
    IsFramedMap f S T := by
  refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_, fun p hp i ↦ ?_⟩ <;>
    obtain ⟨S', T', f', U, V, hf', hU, hpU, hS, hT, he, hV⟩ := h p hp
  · rw [he ⟨hp, hpU⟩]
    exact (hT _ hV).1.2 (hf'.mapsTo ((hS p hpU).1.1 hp))
  · exact (fderivWithin_apply_congr hU hpU hS hp hf'.contDiffOn he).1
  · rw [(fderivWithin_apply_congr hU hpU hS hp hf'.contDiffOn he).2 _
      ((S.isTangentFrame p hp).2.2 i), (hS p hpU).2, he ⟨hp, hpU⟩, (hT _ hV).2]
    exact hf'.fderivWithin_frame ((hS p hpU).1.1 hp) i

/-- Framed maps which agree on a band of heights glue to a framed map of surfaces agreeing with
theirs below and above. -/
theorem isFramedMap_ite_height {S T S₁ T₁ S₂ T₂ : FramedSurface}
    {f₁ f₂ : SurfaceSpace → SurfaceSpace} {k₁ k₂ : ℝ} {V₁ V₂ : Set SurfaceSpace} (hk : k₁ < k₂)
    (h₁ : IsFramedMap f₁ S₁ T₁) (h₂ : IsFramedMap f₂ S₂ T₂)
    (hS₁ : AgreeOn (belowHeight k₂) S S₁) (hS₂ : AgreeOn (aboveHeight k₁) S S₂)
    (hT₁ : AgreeOn V₁ T T₁) (hT₂ : AgreeOn V₂ T T₂)
    (hV₁ : ∀ p ∈ S.carrier, p.1 < k₂ → f₁ p ∈ V₁) (hV₂ : ∀ p ∈ S.carrier, k₁ < p.1 → f₂ p ∈ V₂)
    (hband : ∀ p ∈ S.carrier, k₁ < p.1 → p.1 < k₂ → f₁ p = f₂ p) :
    IsFramedMap (fun q ↦ if q.1 < k₂ then f₁ q else f₂ q) S T :=
  isFramedMap_of_local fun p hp ↦ by
    rcases lt_or_ge p.1 k₂ with hlt | hge
    · exact ⟨_, _, f₁, belowHeight k₂, V₁, h₁, isOpen_lt continuous_fst continuous_const, hlt,
        hS₁, hT₁, fun q hq ↦ if_pos hq.2, hV₁ p hp hlt⟩
    · refine ⟨_, _, f₂, aboveHeight k₁, V₂, h₂, isOpen_lt continuous_const continuous_fst,
        hk.trans_le hge, hS₂, hT₂, fun q hq ↦ ?_, hV₂ p hp (hk.trans_le hge)⟩
      by_cases hq₂ : q.1 < k₂
      · exact (if_pos hq₂).trans (hband q hq.1 hq.2 hq₂)
      · exact if_neg hq₂

/-- `φ` and `ψ` are mutually inverse maps of the curves of `M` and `N` which carry the framings
to each other, and `φ` fixes the points at early and at late times. -/
structure IsExactDiffeo (M N : FramedBordism X Y) (φ ψ : ℝ × Ambient → ℝ × Ambient) : Prop where
  isFramedMap : IsFramedMap (Prod.map id φ) M.toSurface N.toSurface
  isFramedMap_inv : IsFramedMap (Prod.map id ψ) N.toSurface M.toSurface
  left_inv : LeftInvOn ψ φ M.curve
  right_inv : LeftInvOn φ ψ N.curve
  exists_fixed : ∃ δ > 0, ∃ R, ∀ p ∈ M.curve, p.1 < δ ∨ R < p.1 → φ p = p

namespace IsExactDiffeo

/-- The map of curves sends the curve to the curve. -/
theorem mapsTo (h : IsExactDiffeo M N φ ψ) : MapsTo φ M.curve N.curve :=
  fun _ hp ↦ h.isFramedMap.mapsTo hp

/-- Near and beyond the ends the curves of the two bordisms are the same. -/
theorem exists_curve_iff (M N : FramedBordism X Y) :
    ∃ δ > 0, ∀ p : ℝ × Ambient, p.1 < δ ∨ max M.length N.length < p.1 →
      (p ∈ M.curve ↔ p ∈ N.curve) := by
  obtain ⟨δ, hδ, hX, hY⟩ := M.exists_collar
  obtain ⟨δ', hδ', hX', hY'⟩ := N.exists_collar
  refine ⟨min δ δ', lt_min hδ hδ', fun p hp ↦ ?_⟩
  rcases hp with h | h
  · exact (hX (0, p) (h.trans_le (min_le_left _ _))).1.trans
      (hX' (0, p) (h.trans_le (min_le_right _ _))).1.symm
  · have h1 := (le_max_left M.length N.length).trans_lt h
    have h2 := (le_max_right M.length N.length).trans_lt h
    exact (hY (0, p) (show M.length - δ < p.1 by linarith)).1.trans
      (hY' (0, p) (show N.length - δ' < p.1 by linarith)).1.symm

/-- The inverse of an exact diffeomorphism is one. -/
protected theorem symm (h : IsExactDiffeo M N φ ψ) : IsExactDiffeo N M ψ φ := by
  refine ⟨h.isFramedMap_inv, h.isFramedMap, h.right_inv, h.left_inv, ?_⟩
  obtain ⟨δ, hδ, R, hfix⟩ := h.exists_fixed
  obtain ⟨δ', hδ', hiff⟩ := exists_curve_iff M N
  refine ⟨min δ δ', lt_min hδ hδ', max R (max M.length N.length), fun q hq hqt ↦ ?_⟩
  have hqM : q ∈ M.curve := (hiff q (hqt.imp (fun h ↦ h.trans_le (min_le_right _ _))
    fun h ↦ (le_max_right _ _).trans_lt h)).2 hq
  conv_lhs => rw [← hfix q hqM (hqt.imp (fun h ↦ h.trans_le (min_le_left _ _))
    fun h ↦ (le_max_left _ _).trans_lt h)]
  exact h.left_inv hqM

end IsExactDiffeo

/-- `S` is swept out by `φ`: a height-preserving diffeomorphism from the surface of `M` to that of
`S` carries framing to framing, is the identity far below, is `φ` far above and fixes the points at
early and at late times. -/
def FramedTwoBordism.IsSweep (S : FramedTwoBordism M N) (φ : ℝ × Ambient → ℝ × Ambient) : Prop :=
  ∃ f g : SurfaceSpace → SurfaceSpace, IsFramedMap f M.toSurface S.toSurface ∧
    IsFramedMap g S.toSurface M.toSurface ∧ InvOn g f M.toSurface.carrier S.toSurface.carrier ∧
    (∀ p ∈ M.toSurface.carrier, (f p).1 = p.1) ∧
    (∃ a, ∀ p ∈ M.toSurface.carrier, p.1 < a → f p = p) ∧
    (∃ b, ∀ p ∈ M.toSurface.carrier, b < p.1 → f p = Prod.map id φ p) ∧
    ∃ δ > 0, ∃ R, ∀ p ∈ M.toSurface.carrier, p.2.1 < δ ∨ R < p.2.1 → f p = p

/-- An exact diffeomorphism moves points in a band of times only: scaled to unit steps, it is
localised in a window, and outside a slightly larger one the two bordisms are collars. -/
theorem IsExactDiffeo.exists_localised (h : IsExactDiffeo M N φ ψ) :
    ∃ δ R l m E : ℝ, 0 < δ ∧ Localised l m E M.curve φ ∧
      (∀ x : ℝ, x < δ / 2 ∨ R + δ / 2 < x → E + 2 ≤ |l * (x - m)|) ∧
      AgreeOn (beforeTime (δ / 2)) M.toSurface X.sheet ∧
      AgreeOn (afterTime (R + δ / 2)) M.toSurface Y.sheet := by
  obtain ⟨δ₀, hδ₀, R₀, hfix₀⟩ := h.exists_fixed
  obtain ⟨δM, hδM, hMX, hMY⟩ := M.exists_collar
  obtain ⟨δs, hδs, hiff⟩ := IsExactDiffeo.exists_curve_iff M N
  set δ := min δ₀ (min δM δs)
  have hδ : 0 < δ := lt_min hδ₀ (lt_min hδM hδs)
  set R := max (max R₀ δ) (max M.length N.length)
  have hδR : δ ≤ R := (le_max_right _ _).trans (le_max_left _ _)
  have hfix : ∀ p ∈ M.curve, p.1 < δ ∨ R < p.1 → φ p = p := fun p hp hpt ↦
    hfix₀ p hp (hpt.imp (fun k ↦ k.trans_le (min_le_left _ _))
      fun k ↦ ((le_max_left _ _).trans (le_max_left _ _)).trans_lt k)
  set m := (δ + R) / 2
  set l := 4 / δ
  set E := l * ((R - δ) / 2)
  have hl : 0 < l := by positivity
  have hld : l * (δ / 2) = 2 := by simp only [l]; field_simp; ring
  have hband : ∀ x : ℝ, |l * (x - m)| ≤ E ↔ δ ≤ x ∧ x ≤ R := fun x ↦ by
    rw [abs_mul, abs_of_pos hl, mul_le_mul_iff_right₀ hl, abs_le]
    simp only [m]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  have hloc : Localised l m E M.curve φ := by
    refine ⟨hl, mul_nonneg hl.le (by linarith), h.left_inv.injOn, fun p hp hpE ↦ ?_,
      fun p hp hpE ↦ ?_⟩
    · refine hfix p hp ?_
      by_contra hc
      push Not at hc
      exact absurd ((hband p.1).2 hc) (not_le.2 hpE)
    · refine (hband _).2 ?_
      by_contra hc
      simp only [not_and_or, not_le] at hc
      have hqM : φ p ∈ M.curve := (hiff (φ p) (hc.imp
        (fun k ↦ k.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
        fun k ↦ (le_max_right _ _).trans_lt k)).2 (h.mapsTo hp)
      have hback : φ p = p := h.left_inv.injOn hqM hp (hfix (φ p) hqM hc)
      rw [hback] at hc
      have hb := (hband p.1).1 hpE
      rcases hc with k | k <;> linarith [hb.1, hb.2]
  have hfar : ∀ x : ℝ, x < δ / 2 ∨ R + δ / 2 < x → E + 2 ≤ |l * (x - m)| := fun x hx ↦ by
    rw [abs_mul, abs_of_pos hl]
    have : (R - δ) / 2 + δ / 2 ≤ |x - m| := by
      simp only [m]
      rcases hx with k | k
      · exact le_abs.2 (Or.inr (by linarith))
      · exact le_abs.2 (Or.inl (by linarith))
    calc E + 2 = l * ((R - δ) / 2 + δ / 2) := by rw [mul_add, hld]
      _ ≤ l * |x - m| := mul_le_mul_of_nonneg_left this hl.le
  exact ⟨δ, R, l, m, E, hδ, hloc, hfar,
    hMX.mono fun q (hq : q.2.1 < δ / 2) ↦
      show q.2.1 < δM by linarith [min_le_right δ₀ (min δM δs), min_le_left δM δs],
    hMY.mono fun q (hq : R + δ / 2 < q.2.1) ↦ show M.length - δM < q.2.1 by
      linarith [le_max_right (max R₀ δ) (max M.length N.length),
        le_max_left M.length N.length]⟩

/-- The map of curves is smooth and its derivative is injective along the curve. -/
theorem IsExactDiffeo.contDiffOn_and_eq_zero (h : IsExactDiffeo M N φ ψ) :
    ContDiffOn ℝ ∞ φ M.curve ∧
      ∀ p ∈ M.curve, ∀ w ∈ Submodule.span ℝ (tangentConeAt ℝ M.curve p),
        fderivWithin ℝ φ M.curve p w = 0 → w = 0 := by
  have hφs : ContDiffOn ℝ ∞ φ M.curve := by
    have := (contDiff_snd.comp_contDiffOn h.isFramedMap.contDiffOn).comp
      (f := fun p : ℝ × Ambient ↦ ((0 : ℝ), p)) (contDiff_const.prodMk contDiff_id).contDiffOn
      fun p hp ↦ hp
    exact this.congr fun p _ ↦ rfl
  refine ⟨hφs, ?_⟩
  have hψs : ContDiffOn ℝ ∞ ψ N.curve := by
    have := (contDiff_snd.comp_contDiffOn h.isFramedMap_inv.contDiffOn).comp
      (f := fun p : ℝ × Ambient ↦ ((0 : ℝ), p)) (contDiff_const.prodMk contDiff_id).contDiffOn
      fun p hp ↦ hp
    exact this.congr fun p _ ↦ rfl
  intro p hp w hw h0
  have e := fderivWithin_apply_of_eventuallyEq_id (h := ψ ∘ φ) (s := M.curve) (x := p)
    (eventually_nhdsWithin_of_forall fun q hq ↦ h.left_inv hq) (h.left_inv hp) hw
  rw [fderivWithin_comp_apply ((hψs _ (h.mapsTo hp)).differentiableWithinAt (by simp))
    ((hφs p hp).differentiableWithinAt (by simp)) h.mapsTo hw, h0, map_zero] at e
  exact e.symm

/-- Every exact diffeomorphism is swept out by a framed 2-bordism. -/
theorem IsExactDiffeo.exists_isSweep (h : IsExactDiffeo M N φ ψ) :
    ∃ S : FramedTwoBordism M N, S.IsSweep φ := by
  obtain ⟨δ, R, l, m, E, hδ, hloc, hfar, hMX, hMY⟩ := h.exists_localised
  obtain ⟨hφs, hdφ⟩ := h.contDiffOn_and_eq_zero
  have hl := hloc.pos
  set f := sweepMap l m E φ
  have hC := M.carrier_eq_heightCylinder
  set g := invFunOn f (heightCylinder M.curve)
  have hgf : LeftInvOn g f (heightCylinder M.curve) := hloc.injOn_sweepMap.leftInvOn_invFunOn
  obtain ⟨T, hT, hfT, hgT⟩ := exists_image (F := M.toSurface) (f := f) (g := g)
    (hC ▸ contDiffOn_sweepMap hφs)
    (fun q hq w hw h0 ↦ hloc.eq_zero_of_fderivWithin hφs hdφ (hC ▸ hq) (hC ▸ hw) (hC ▸ h0))
    (hC ▸ hgf) (hC ▸ hloc.continuousOn_inverse hφs M.isCompact_curve_inter)
  have hinv : InvOn g f M.toSurface.carrier T.carrier := by
    refine ⟨hC ▸ hgf, fun q hq ↦ ?_⟩
    obtain ⟨p, hp, rfl⟩ : q ∈ f '' M.toSurface.carrier := hT ▸ hq
    rw [(hC ▸ hgf : LeftInvOn g f M.toSurface.carrier) hp]
  -- regions in which the sweep is the identity or the map
  have hopenT : IsOpen {q : SurfaceSpace | q.2.1 < δ / 2 ∨ R + δ / 2 < q.2.1} :=
    (isOpen_lt (continuous_fst.comp continuous_snd) continuous_const).union
      (isOpen_lt continuous_const (continuous_fst.comp continuous_snd))
  have hside : AgreeOn {q : SurfaceSpace | q.2.1 < δ / 2 ∨ R + δ / 2 < q.2.1} T M.toSurface := by
    have hid : ∀ q, (q.2.1 < δ / 2 ∨ R + δ / 2 < q.2.1) → q ∈ M.toSurface.carrier → f q = q :=
      fun q hq hqM ↦ hloc.sweepMap_of_far ((M.mem_curve_iff q).2 hqM) (hfar _ hq)
    have hev : ∀ q, (q.2.1 < δ / 2 ∨ R + δ / 2 < q.2.1) → f =ᶠ[𝓝[M.toSurface.carrier] q] id :=
      fun q hq ↦ by
        filter_upwards [nhdsWithin_le_nhds (hopenT.mem_nhds hq), self_mem_nhdsWithin]
          with x hx hxM using hid x hx hxM
    refine agreeOn_of_isFramedMap hfT (isFramedMap_id _) (fun q hq hqT ↦ ?_) fun q hq hqM ↦
      ⟨q, hqM, rfl, hev q hq⟩
    have hqM : q ∈ M.toSurface.carrier := by
      refine (M.mem_curve_iff q).1 ((hloc.mem_image_iff_of_far (hfar _ hq)).1 ?_)
      rw [← hC, ← hT]
      exact hqT
    exact ⟨q, hqM, hid q hq hqM, hev q hq⟩
  have hlow : AgreeOn (belowHeight 0) T M.toSurface := by
    have hev : ∀ q : SurfaceSpace, q.1 < 0 → f =ᶠ[𝓝[M.toSurface.carrier] q] id := fun q hq ↦ by
      filter_upwards [nhdsWithin_le_nhds ((isOpen_lt continuous_fst continuous_const).mem_nhds hq)]
        with x hx using sweepMap_of_le hl.ne' (le_of_lt hx)
    refine agreeOn_of_isFramedMap hfT (isFramedMap_id _) (fun q (hq : q.1 < 0) hqT ↦ ?_)
      fun q (hq : q.1 < 0) hqM ↦ ⟨q, hqM, rfl, hev q hq⟩
    obtain ⟨p, hp, rfl⟩ : q ∈ f '' M.toSurface.carrier := hT ▸ hqT
    exact ⟨p, hp, rfl, hev p hq⟩
  have hhigh : AgreeOn (aboveHeight 8) T N.toSurface := by
    have hev : ∀ q : SurfaceSpace, 8 < q.1 → f =ᶠ[𝓝[M.toSurface.carrier] q] Prod.map id φ :=
      fun q hq ↦ by
        filter_upwards [nhdsWithin_le_nhds
          ((isOpen_lt continuous_const continuous_fst).mem_nhds hq)]
          with x hx using sweepMap_of_ge hl.ne' (le_of_lt hx)
    refine agreeOn_of_isFramedMap hfT h.isFramedMap (fun q (hq : 8 < q.1) hqT ↦ ?_)
      fun q (hq : 8 < q.1) hqN ↦ ?_
    · obtain ⟨p, hp, rfl⟩ : q ∈ f '' M.toSurface.carrier := hT ▸ hqT
      exact ⟨p, hp, rfl, hev p hq⟩
    · refine ⟨Prod.map id ψ q, h.isFramedMap_inv.mapsTo hqN, ?_, hev _ hq⟩
      exact Prod.ext rfl (h.right_inv ((N.mem_curve_iff q).2 hqN))
  refine ⟨{
    toSurface := T
    isCompact_inter := fun K hK ↦ by
      rw [hT, hC]
      exact hloc.isCompact_image_inter hφs M.isCompact_curve_inter hK
    exists_bottom := ⟨0, hlow⟩
    exists_top := ⟨8, hhigh⟩
    exists_left := ⟨δ / 2, by linarith, (hside.mono fun q hq ↦ Or.inl hq).trans hMX⟩
    exists_right := ⟨R + δ / 2, (hside.mono fun q hq ↦ Or.inr hq).trans hMY⟩ },
    f, g, hfT, hgT, hinv, fun _ _ ↦ rfl, ⟨0, fun p _ hp ↦ sweepMap_of_le hl.ne' hp.le⟩,
    ⟨8, fun p _ hp ↦ sweepMap_of_ge hl.ne' hp.le⟩, δ / 2, by linarith, R + δ / 2,
    fun p hp hpt ↦ hloc.sweepMap_of_far ((M.mem_curve_iff p).2 hp) (hfar _ hpt)⟩

/-- A framed bordism is unchanged by shifts of the height. -/
theorem FramedBordism.sub_height_mem (M : FramedBordism X Y) (c : ℝ) {q : SurfaceSpace}
    (hq : q ∈ M.toSurface.carrier) : q - (c, ((0 : ℝ), (0 : Ambient))) ∈ M.toSurface.carrier := by
  rwa [← congrArg FramedSurface.carrier (M.isHeightInvariant c)] at hq

/-- An exact diffeomorphism followed by a height-preserving one out of its target, both shifted in
height, is a framed diffeomorphism onto the shifted surface, and preserves heights. -/
theorem IsExactDiffeo.translate_comp (h : IsExactDiffeo M N φ ψ) {T : FramedTwoBordism N P}
    {f g : SurfaceSpace → SurfaceSpace} (hf : IsFramedMap f N.toSurface T.toSurface)
    (hg : IsFramedMap g T.toSurface N.toSurface)
    (hinv : InvOn g f N.toSurface.carrier T.toSurface.carrier)
    (hf1 : ∀ p ∈ N.toSurface.carrier, (f p).1 = p.1) (c : ℝ) :
    let v : SurfaceSpace := (c, ((0 : ℝ), (0 : Ambient)))
    let F : SurfaceSpace → SurfaceSpace := fun q ↦ f (Prod.map id φ (q - v)) + v
    let G : SurfaceSpace → SurfaceSpace := fun q ↦ Prod.map id ψ (g (q - v)) + v
    IsFramedMap F M.toSurface (T.toSurface.translate c 0) ∧
      IsFramedMap G (T.toSurface.translate c 0) M.toSurface ∧
      InvOn G F M.toSurface.carrier (T.toSurface.translate c 0).carrier ∧
      (∀ p ∈ M.toSurface.carrier, (F p).1 = p.1) ∧
      ∀ q ∈ (T.toSurface.translate c 0).carrier, (G q).1 = q.1 := by
  intro v F G
  refine ⟨?_, ?_, ⟨fun p hp ↦ ?_, fun q hq ↦ ?_⟩, fun p hp ↦ ?_, fun q hq ↦ ?_⟩
  · have := (hf.comp h.isFramedMap).translate c 0
    rwa [M.isHeightInvariant c] at this
  · have := (h.isFramedMap_inv.comp hg).translate c 0
    rwa [M.isHeightInvariant c] at this
  · change Prod.map id ψ (g (f (Prod.map id φ (p - v)) + v - v)) + v = p
    rw [add_sub_cancel_right, hinv.1 (h.isFramedMap.mapsTo (M.sub_height_mem c hp))]
    exact (congrArg (· + v) (Prod.ext rfl
      (h.left_inv ((M.mem_curve_iff _).2 (M.sub_height_mem c hp))) :
        Prod.map id ψ (Prod.map id φ (p - v)) = p - v)).trans (sub_add_cancel p v)
  · have hq' : q - v ∈ T.toSurface.carrier := hq
    change f (Prod.map id φ (Prod.map id ψ (g (q - v)) + v - v)) + v = q
    rw [add_sub_cancel_right, show Prod.map id φ (Prod.map id ψ (g (q - v))) = g (q - v) from
      Prod.ext rfl (h.right_inv ((N.mem_curve_iff _).2 (hg.mapsTo hq'))), hinv.2 hq',
      sub_add_cancel]
  · change (f _).1 + c = p.1
    rw [hf1 _ (h.isFramedMap.mapsTo (M.sub_height_mem c hp))]
    simp
  · change (g (q - v)).1 + c = q.1
    rw [show (g (q - v)).1 = (q - v).1 from (hf1 _ (hg.mapsTo hq)).symm.trans
      (congrArg Prod.fst (hinv.2 hq))]
    simp [v]

namespace FramedTwoBordism.IsSweep

/-- Sweeps compose vertically to sweeps of the composite map. -/
theorem exists_comp {S : FramedTwoBordism M N} {T : FramedTwoBordism N P}
    (hS : S.IsSweep φ) (hT : T.IsSweep χ) (h : IsExactDiffeo M N φ ψ) :
    ∃ U : FramedTwoBordism M P, IsVertComp S T U ∧ U.IsSweep (χ ∘ φ) := by
  obtain ⟨f, g, hf, hg, ⟨hgf, hfg⟩, hf1, ⟨a, ha⟩, ⟨b, hb⟩, δ, hδ, R, hfix⟩ := hS
  obtain ⟨f', g', hf', hg', ⟨hgf', hfg'⟩, hf'1, ⟨a', ha'⟩, ⟨b', hb'⟩, δ', hδ', R', hfix'⟩ := hT
  obtain ⟨δφ, hδφ, Rφ, hφfix⟩ := h.exists_fixed
  obtain ⟨bS, hbS⟩ := S.exists_top
  obtain ⟨aT, haT⟩ := T.exists_bottom
  set k₁ := max b bS
  set c := k₁ + 1 - min a' aT
  have hk : k₁ < k₁ + 1 := lt_add_one _
  have hSN : AgreeOn (aboveHeight k₁) S.toSurface N.toSurface :=
    hbS.mono fun q hq ↦ (le_max_right b bS).trans_lt hq
  have hTN : AgreeOn (belowHeight (k₁ + 1)) (T.toSurface.translate c 0) N.toSurface :=
    (agreeOn_translate_below haT c).mono fun q (hq : q.1 < k₁ + 1) ↦
      show q.1 < aT + c by simp only [c]; linarith [min_le_right a' aT]
  obtain ⟨U, hU₁, hU₂⟩ := exists_glue_heights S T hk hSN hTN
  set v : SurfaceSpace := (c, ((0 : ℝ), (0 : Ambient)))
  set F₂ : SurfaceSpace → SurfaceSpace := fun q ↦ f' (Prod.map id φ (q - v)) + v
  set G₂ : SurfaceSpace → SurfaceSpace := fun q ↦ Prod.map id ψ (g' (q - v)) + v
  obtain ⟨hF₂, hG₂, ⟨hGF₂, hFG₂⟩, hF₂1, hG₂1⟩ :=
    h.translate_comp hf' hg' ⟨hgf', hfg'⟩ hf'1 c
  have hg1 : ∀ q ∈ S.toSurface.carrier, (g q).1 = q.1 := fun q hq ↦ by
    conv_rhs => rw [← hfg hq]
    exact (hf1 _ (hg.mapsTo hq)).symm
  have hband : ∀ q ∈ M.toSurface.carrier, k₁ < q.1 → q.1 < k₁ + 1 → f q = F₂ q :=
    fun q hq h1 h2 ↦ by
      rw [hb q hq ((le_max_left b bS).trans_lt h1)]
      change _ = f' (Prod.map id φ (q - v)) + v
      rw [ha' _ (h.isFramedMap.mapsTo (M.sub_height_mem c hq)) (by
        change q.1 - c < a'
        simp only [c]
        linarith [min_le_left a' aT])]
      simp [v, Prod.ext_iff, Prod.mk_zero_zero]
  have hband' : ∀ q ∈ U.toSurface.carrier, k₁ < q.1 → q.1 < k₁ + 1 → g q = G₂ q :=
    fun q hq h1 h2 ↦ by
      have hq' := (hU₂ q h1).1.1 hq
      have hp := hG₂.mapsTo hq'
      have hp1 := hG₂1 q hq'
      have hback : F₂ (G₂ q) = q := hFG₂ hq'
      conv_lhs => rw [← hback, ← hband _ hp (by rwa [hp1]) (by rwa [hp1])]
      exact hgf hp
  classical
  set F : SurfaceSpace → SurfaceSpace := fun q ↦ if q.1 < k₁ + 1 then f q else F₂ q
  set G : SurfaceSpace → SurfaceSpace := fun q ↦ if q.1 < k₁ + 1 then g q else G₂ q
  have hFU : IsFramedMap F M.toSurface U.toSurface :=
    isFramedMap_ite_height hk hf hF₂ (.refl _ _) (.refl _ _) hU₁ hU₂
      (fun p hp hlt ↦ show (f p).1 < k₁ + 1 by rwa [hf1 p hp])
      (fun p hp hlt ↦ show k₁ < (F₂ p).1 by rwa [hF₂1 p hp]) hband
  have hGU : IsFramedMap G U.toSurface M.toSurface :=
    isFramedMap_ite_height hk hg hG₂ hU₁ hU₂ (.refl univ _) (.refl univ _)
      (fun _ _ _ ↦ trivial) (fun _ _ _ ↦ trivial) hband'
  refine ⟨U, ⟨c, k₁, k₁ + 1, hk, hSN, hTN, hU₁, hU₂⟩, F, G, hFU, hGU,
    ⟨fun p hp ↦ ?_, fun q hq ↦ ?_⟩,
    fun p hp ↦ ?_, ⟨min a (k₁ + 1), fun p hp hpa ↦ ?_⟩, ⟨max (k₁ + 1) (b' + c), fun p hp hpb ↦ ?_⟩,
    min (min δ δ') δφ, lt_min (lt_min hδ hδ') hδφ, max (max R R') Rφ, fun p hp hpt ↦ ?_⟩
  · by_cases hlt : p.1 < k₁ + 1
    · rw [show F p = f p from if_pos hlt, show G (f p) = g (f p) from if_pos (by rwa [hf1 p hp])]
      exact hgf hp
    · rw [show F p = F₂ p from if_neg hlt,
        show G (F₂ p) = G₂ (F₂ p) from if_neg (by rwa [hF₂1 p hp])]
      exact hGF₂ hp
  · by_cases hlt : q.1 < k₁ + 1
    · have hqS : q ∈ S.toSurface.carrier := (hU₁ q hlt).1.1 hq
      rw [show G q = g q from if_pos hlt,
        show F (g q) = f (g q) from if_pos (by rwa [hg1 q hqS])]
      exact hfg hqS
    · have hqT := (hU₂ q (hk.trans_le (not_lt.1 hlt))).1.1 hq
      rw [show G q = G₂ q from if_neg hlt,
        show F (G₂ q) = F₂ (G₂ q) from if_neg (by rwa [hG₂1 q hqT])]
      exact hFG₂ hqT
  · by_cases hlt : p.1 < k₁ + 1
    · simp only [F, hlt, if_true]; exact hf1 p hp
    · simp only [F, hlt, if_false]; exact hF₂1 p hp
  · simp only [F, hpa.trans_le (min_le_right _ _), if_true]
    exact ha p hp (hpa.trans_le (min_le_left _ _))
  · have h1 := (le_max_left (k₁ + 1) (b' + c)).trans_lt hpb
    have h2 := (le_max_right (k₁ + 1) (b' + c)).trans_lt hpb
    simp only [F, not_lt.2 h1.le, if_false]
    change f' (Prod.map id φ (p - v)) + v = _
    rw [hb' _ (h.isFramedMap.mapsTo (M.sub_height_mem c hp)) (show b' < p.1 - c by linarith)]
    simp [v, Prod.ext_iff, Prod.mk_zero_zero]
  · have ht : (p.2.1 < δ ∨ R < p.2.1) ∧ (p.2.1 < δ' ∨ R' < p.2.1) ∧
        (p.2.1 < δφ ∨ Rφ < p.2.1) := by
      rcases hpt with k | k
      · simp only [lt_min_iff] at k
        exact ⟨Or.inl k.1.1, Or.inl k.1.2, Or.inl k.2⟩
      · simp only [max_lt_iff] at k
        exact ⟨Or.inr k.1.1, Or.inr k.1.2, Or.inr k.2⟩
    by_cases hlt : p.1 < k₁ + 1
    · simp only [F, hlt, if_true]; exact hfix p hp ht.1
    · simp only [F, hlt, if_false]
      change f' (Prod.map id φ (p - v)) + v = p
      have hφp : Prod.map id φ (p - v) = p - v :=
        Prod.ext rfl (hφfix _ ((M.mem_curve_iff _).2 (M.sub_height_mem c hp))
          (by simpa [v] using ht.2.2))
      have hmem := h.isFramedMap.mapsTo (M.sub_height_mem c hp)
      rw [hφp] at hmem ⊢
      rw [hfix' _ hmem (by simpa [v] using ht.2.1), sub_add_cancel]

/-- A sweep of a map which is the identity on the curve is equivalent to the cylinder. -/
theorem isEquivalent_id {S : FramedTwoBordism M M} (hS : S.IsSweep φ)
    (hφ : EqOn φ id M.curve) : S.IsEquivalent (FramedTwoBordism.id M) := by
  obtain ⟨f, g, hf, hg, hinv, hf1, ⟨a, ha⟩, ⟨b, hb⟩, δ, hδ, R, hfix⟩ := hS
  obtain ⟨a', ha'⟩ := S.exists_bottom
  obtain ⟨b', hb'⟩ := S.exists_top
  obtain ⟨δ', hδ', hl⟩ := S.exists_left
  obtain ⟨R', hr⟩ := S.exists_right
  obtain ⟨δM, hδM, hMX, hMY⟩ := M.exists_collar
  set K := Icc (min a a') (max b b') ×ˢ Icc (min δ (min δ' δM)) (max R (max R' M.length))
  have hout : ∀ p ∈ M.toSurface.carrier, heightTime p ∉ K → f p = p := fun p hp hpK ↦ by
    simp only [K, heightTime, mem_prod, mem_Icc, not_and_or, not_le] at hpK
    rcases hpK with (k | k) | k | k
    · exact ha p hp (k.trans_le (min_le_left _ _))
    · rw [hb p hp ((le_max_left _ _).trans_lt k)]
      exact Prod.ext rfl (hφ ((M.mem_curve_iff p).2 hp))
    · exact hfix p hp (Or.inl (k.trans_le (min_le_left _ _)))
    · exact hfix p hp (Or.inr ((le_max_left _ _).trans_lt k))
  have hsame : ∀ q, heightTime q ∉ K → q ∈ S.toSurface.carrier → q ∈ M.toSurface.carrier := by
    intro q hqK hq
    simp only [K, heightTime, mem_prod, mem_Icc, not_and_or, not_le] at hqK
    rcases hqK with (k | k) | k | k
    · exact (ha' q (k.trans_le (min_le_right _ _))).1.1 hq
    · exact (hb' q ((le_max_right _ _).trans_lt k)).1.1 hq
    · simp only [lt_min_iff] at k
      exact (hMX q k.2.2).1.2 ((hl q k.2.1).1.1 hq)
    · simp only [max_lt_iff] at k
      exact (hMY q (show M.length - δM < q.2.1 by linarith [k.2.2])).1.2 ((hr q k.2.1).1.1 hq)
  have hd : IsFramedDiffeo K M.toSurface S.toSurface f g := by
    refine .of_pushFrame_eq hf.mapsTo hg.mapsTo hinv hf.contDiffOn hg.contDiffOn hout
      (fun q hq hqK ↦ ?_) fun q hq ↦ funext fun i ↦ ?_
    · conv_lhs => rw [← hout q (hsame q hqK hq) hqK]
      exact hinv.1 (hsame q hqK hq)
    · change fderivWithin ℝ f _ (g q) (M.toSurface.frame (g q) i) = _
      rw [hf.fderivWithin_frame (hg.mapsTo hq), hinv.2 hq]
  exact ⟨K, isCompact_Icc.prod isCompact_Icc, g, f, hd.symm⟩

end FramedTwoBordism.IsSweep

/-- Framed bordisms with exactly diffeomorphic framed curves are joined by mutually inverse
2-bordisms. -/
theorem IsExactDiffeo.exists_inverse (h : IsExactDiffeo M N φ ψ) :
    ∃ (S : FramedTwoBordism M N) (T : FramedTwoBordism N M),
      (∃ U, FramedTwoBordism.IsVertComp S T U ∧ U.IsEquivalent (FramedTwoBordism.id M)) ∧
        ∃ V, FramedTwoBordism.IsVertComp T S V ∧ V.IsEquivalent (FramedTwoBordism.id N) := by
  obtain ⟨S, hS⟩ := h.exists_isSweep
  obtain ⟨T, hT⟩ := h.symm.exists_isSweep
  obtain ⟨U, hU, hUs⟩ := hS.exists_comp hT h
  obtain ⟨V, hV, hVs⟩ := hT.exists_comp hS h.symm
  exact ⟨S, T, ⟨U, hU, hUs.isEquivalent_id h.left_inv⟩, V, hV, hVs.isEquivalent_id h.right_inv⟩

end CobordismLow
