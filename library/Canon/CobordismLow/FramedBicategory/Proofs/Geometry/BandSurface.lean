import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.ForgetSurface
import Canon.Other.Proofs.Lemmas.TQFT.Extended.Generator.Monotone
import Canon.Lemmas.CobordismLow.Submanifold

/-!
# Framed bands

A band is the surface `(2 y - 1) ^ 2 = G (s, t)` in heights `s`, times `t` and positions `y` on
the first axis of `ℓ²`. Two vector fields on the space of these three coordinates which span its
tangent planes frame it.

## Main definitions

* `CobordismLow.bandEmbed`, `CobordismLow.bandCoords`: the three coordinates in the ambient space.
* `CobordismLow.BandFraming G`: two vector fields framing the band of `G`.
* `CobordismLow.BandFraming.surface`: the framed band.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace CobordismLow

open Canon.Bord2 (IsRegularFunction sheet lineSurface mem_lineSurface surfaceBasis)

/-- The point of height `s`, time `t` and position `y` on the first axis, for `(s, t, y)`. -/
def bandEmbed : ℝ × ℝ × ℝ →L[ℝ] SurfaceSpace :=
  (ContinuousLinearMap.id ℝ ℝ).prodMap
    ((ContinuousLinearMap.id ℝ ℝ).prodMap
      ((1 : ℝ →L[ℝ] ℝ).smulRight Canon.firstAxis))

/-- The height, the time and the first coordinate of the position of a point. -/
def bandCoords : SurfaceSpace →L[ℝ] ℝ × ℝ × ℝ :=
  (ContinuousLinearMap.id ℝ ℝ).prodMap ((ContinuousLinearMap.id ℝ ℝ).prodMap Canon.firstCoord)

/-- The point with given height, time and position on the axis. -/
theorem bandEmbed_apply (q : ℝ × ℝ × ℝ) :
    bandEmbed q = (q.1, (q.2.1, q.2.2 • Canon.firstAxis)) :=
  rfl

/-- The three coordinates of a point. -/
theorem bandCoords_apply (p : SurfaceSpace) :
    bandCoords p = (p.1, p.2.1, Canon.firstCoord p.2.2) :=
  rfl

/-- The coordinates invert the embedding. -/
@[simp]
theorem bandCoords_bandEmbed (q : ℝ × ℝ × ℝ) : bandCoords (bandEmbed q) = q := by
  simp [bandCoords_apply, bandEmbed_apply, Canon.firstCoord_firstAxis]

/-- The points of the band of `G` in the ambient space. -/
def bandCarrier (G : ℝ × ℝ → ℝ) : Set SurfaceSpace :=
  {p | sheet G (bandCoords p) = 0 ∧ bandEmbed (bandCoords p) = p}

/-- Two vector fields on `ℝ × ℝ × ℝ` which, at each zero of the function of the band of `G`, are
smooth, independent and killed by its differential. -/
structure BandFraming (G : ℝ × ℝ → ℝ) where
  /-- The two vector fields. -/
  field : ℝ × ℝ × ℝ → Fin 2 → ℝ × ℝ × ℝ
  regular : IsRegularFunction G
  contDiff_field : ContDiff ℝ ∞ field
  fderiv_field : ∀ q, sheet G q = 0 → ∀ i, fderiv ℝ (sheet G) q (field q i) = 0
  linearIndependent_field : ∀ q, sheet G q = 0 → LinearIndependent ℝ (field q)

namespace BandFraming

variable {G G' : ℝ × ℝ → ℝ} (B : BandFraming G)

/-- The points of the band are those of the signed band. -/
theorem bandCarrier_eq (B : BandFraming G) (a : ℤˣ) :
    bandCarrier G = (lineSurface (Canon.Bord2.isRegularFunction_sheet B.regular) a).carrier := by
  ext p
  rw [mem_lineSurface]
  simp [bandCarrier, bandCoords_apply, bandEmbed_apply, Prod.ext_iff]

/-- The embedded zeros are the points of the band. -/
theorem bandEmbed_mem (_B : BandFraming G) {q : ℝ × ℝ × ℝ} :
    bandEmbed q ∈ bandCarrier G ↔ sheet G q = 0 := by
  simp [bandCarrier]

/-- The band is a submanifold. -/
theorem isSubmanifold_bandCarrier (B : BandFraming G) : IsSubmanifold 2 (bandCarrier G) :=
    fun p hp ↦ by
  rw [B.bandCarrier_eq 1] at hp ⊢
  obtain ⟨c, hc⟩ := (lineSurface _ (1 : ℤˣ)).isSubmanifold p hp
  exact ⟨{ c with }, hc⟩

/-- The two fields are a tangent frame of the zero set. -/
theorem isTangentFrame_field {q : ℝ × ℝ × ℝ} (hq : sheet G q = 0) :
    IsTangentFrame {x | sheet G x = 0} q (B.field q) := by
  have hS := Canon.Bord2.isRegularFunction_sheet B.regular
  obtain ⟨c, hc⟩ := (Canon.Bord2.zeroSet surfaceBasis hS (1 : ℤˣ)).isSubmanifold q hq
  let c' : SubmanifoldChart 2 {x | sheet G x = 0} := { c with }
  have hf := c'.isTangentFrame_fderiv_param ⟨hq, hc⟩ (a := fun i ↦ Pi.single i 1)
    (by
      convert (Pi.basisFun ℝ (Fin 2)).linearIndependent using 1
      funext i
      simp)
  refine ⟨hq, B.linearIndependent_field q hq, fun i ↦ ?_⟩
  exact Submodule.span_le.2 (range_subset_iff.2 hf.2.2)
    (Canon.Bord2.mem_span_of_fderiv_eq_zero surfaceBasis hS hf (B.fderiv_field q hq i))

/-- The two fields, carried into the ambient space, are a tangent frame of the band. -/
theorem isTangentFrame_bandCarrier {p : SurfaceSpace} (hp : p ∈ bandCarrier G) :
    IsTangentFrame (bandCarrier G) p fun i ↦ bandEmbed (B.field (bandCoords p) i) := by
  have h := B.isTangentFrame_field hp.1
  refine ⟨hp, h.2.1.map' bandEmbed.toLinearMap (LinearMap.ker_eq_bot.2
    (Function.LeftInverse.injective bandCoords_bandEmbed)), fun i ↦ ?_⟩
  have := mapsTo_span_tangentConeAt (t := bandCarrier G)
    (bandEmbed.hasFDerivAt.hasFDerivWithinAt (s := {x | sheet G x = 0}))
    (fun x hx ↦ B.bandEmbed_mem.2 hx) (h.2.2 i)
  rwa [hp.2] at this

open scoped Classical in
/-- The framed band. -/
def surface : FramedSurface where
  carrier := bandCarrier G
  frame p := if p ∈ bandCarrier G then fun i ↦ bandEmbed (B.field (bandCoords p) i) else 0
  isSubmanifold := B.isSubmanifold_bandCarrier
  contDiffOn_frame := by
    have h : ContDiff ℝ ∞ fun p ↦ fun i ↦ bandEmbed (B.field (bandCoords p) i) :=
      contDiff_pi.2 fun i ↦ bandEmbed.contDiff.comp
        ((contDiff_pi.1 B.contDiff_field i).comp bandCoords.contDiff)
    exact h.contDiffOn.congr fun p hp ↦ if_pos hp
  isTangentFrame p hp := by
    rw [if_pos hp]
    exact B.isTangentFrame_bandCarrier hp
  frame_eq_zero p hp := if_neg hp

/-- Membership in a framed band. -/
theorem mem_surface {p : SurfaceSpace} :
    p ∈ B.surface.carrier ↔ sheet G (bandCoords p) = 0 ∧ bandEmbed (bandCoords p) = p :=
  Iff.rfl

/-- The framing of a band at its points. -/
theorem frame_surface {p : SurfaceSpace} (hp : p ∈ B.surface.carrier) (i : Fin 2) :
    B.surface.frame p i = bandEmbed (B.field (bandCoords p) i) :=
  congrFun (if_pos hp) i

/-- A translate of a framed band is the framed band of the translated data. -/
theorem translate_surface (C : BandFraming G') (a b : ℝ)
    (hG : ∀ s t, G' (s, t) = G (s - a, t - b))
    (hF : ∀ s t y, sheet G' (s, t, y) = 0 → C.field (s, t, y) = B.field (s - a, t - b, y)) :
    B.surface.translate a b = C.surface := by
  have hc : ∀ p : SurfaceSpace,
      bandCoords (p - (a, (b, 0))) = (p.1 - a, p.2.1 - b, Canon.firstCoord p.2.2) := fun p ↦ by
    simp [bandCoords_apply]
  have hiff : ∀ p : SurfaceSpace, p - (a, (b, 0)) ∈ B.surface.carrier ↔ p ∈ C.surface.carrier := by
    intro p
    simp only [mem_surface, hc, sheet]
    simp [bandCoords_apply, bandEmbed_apply, Prod.ext_iff, hG]
  ext1
  · exact Set.ext hiff
  · funext p
    change B.surface.frame (p - (a, (b, 0))) = C.surface.frame p
    by_cases h : p ∈ C.surface.carrier
    · funext i
      rw [B.frame_surface ((hiff p).2 h), C.frame_surface h, hc, bandCoords_apply]
      exact congrArg bandEmbed (congrFun (hF _ _ _ (by simpa [bandCoords_apply] using h.1)) i).symm
    · rw [C.surface.frame_eq_zero p h, B.surface.frame_eq_zero _ fun h' ↦ h ((hiff p).1 h')]

/-- A band is compact over compact parts of the plane if its function is bounded above. -/
theorem isCompact_surface_inter {K : Set (ℝ × ℝ)} (hK : IsCompact K) :
    IsCompact (B.surface.carrier ∩ heightTime ⁻¹' K) := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn B.regular.contDiff.continuous.continuousOn
  let g : (ℝ × ℝ) × ℝ → SurfaceSpace := fun z ↦ bandEmbed (z.1.1, z.1.2, z.2)
  have hg : Continuous g := by fun_prop
  have hZ : IsClosed {z : (ℝ × ℝ) × ℝ | sheet G (z.1.1, z.1.2, z.2) = 0} :=
    isClosed_eq ((Canon.Bord2.contDiff_sheet B.regular.contDiff).continuous.comp
      ((continuous_fst.comp continuous_fst).prodMk
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd))) continuous_const
  refine (congrArg IsCompact ?_).mp
    (((hK.prod (isCompact_Icc (a := -(|M| + 1)) (b := |M| + 1))).inter_right hZ).image hg)
  ext p
  constructor
  · rintro ⟨z, ⟨⟨hz, -⟩, hz0⟩, rfl⟩
    exact ⟨B.bandEmbed_mem.2 hz0, by simpa [g, heightTime, bandEmbed_apply] using hz⟩
  · rintro ⟨hp, hpK⟩
    refine ⟨((p.1, p.2.1), Canon.firstCoord p.2.2), ⟨⟨hpK, ?_⟩, hp.1⟩, hp.2⟩
    have h := hp.1
    have hb := (hM _ hpK).trans (le_abs_self M)
    rw [Real.norm_eq_abs] at hb
    simp only [bandCoords_apply, sheet] at h
    have := le_abs_self (G (p.1, p.2.1))
    simp only [heightTime] at hb
    constructor <;> nlinarith [abs_nonneg M]

/-- If the fields make the differential of the band positive on a negative third vector, the
orientation of the framed band is that of the signed band of sign `-1`. -/
theorem orientation_surface
    (h : ∀ q, sheet G q = 0 → ∃ n, 0 < fderiv ℝ (sheet G) q n ∧
      Canon.Bord2.normalDet surfaceBasis n (B.field q) < 0) :
    B.surface.orientation =
      lineSurface (Canon.Bord2.isRegularFunction_sheet B.regular) (-1 : ℤˣ) := by
  refine FramedSurface.orientation_eq (B.bandCarrier_eq _) fun p hp ↦ ?_
  obtain ⟨n, hn, hneg⟩ := h _ hp.1
  have hsign : (Canon.Bord2.zeroSet surfaceBasis
      (Canon.Bord2.isRegularFunction_sheet B.regular) (-1 : ℤˣ)).HasSign (bandCoords p)
      (B.field (bandCoords p)) 1 :=
    ⟨B.isTangentFrame_field hp.1, n, hn, Or.inr ⟨hneg, (neg_neg _).symm⟩⟩
  have := Canon.Bord2.lineTag.prodId.prodId.hasSign_map_apply
    (Canon.Bord2.lineTag_prodId_prodId_source.symm ▸ subset_univ _) hsign
  have hd : fderiv ℝ Canon.Bord2.lineTag.prodId.prodId.toFun (bandCoords p) = bandEmbed :=
    bandEmbed.hasFDerivAt.fderiv
  rw [hd] at this
  rw [show B.surface.frame p = bandEmbed ∘ B.field (bandCoords p) from
    funext fun i ↦ B.frame_surface hp i]
  have e : Canon.Bord2.lineTag.prodId.prodId.toFun (bandCoords p) = p := hp.2
  rw [e] at this
  exact this

end BandFraming

end CobordismLow
