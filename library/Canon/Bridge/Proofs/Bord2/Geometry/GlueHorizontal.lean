/-
Horizontal composites of 2-bordisms as horizontal gluings of their squares.
-/
import Canon.Bridge.Proofs.Bord2.Geometry.GlueVertical
import Canon.Other.Proofs.TQFT.Extended.HorizontalComp

/-!
# Horizontal composites as gluings of squares

A horizontal composite is cut along the graph of a profile over the heights.  Normalised, the cut
is the curve `τ = E (L u)` of the square; at each height `u` the maps of a seam at the time `L u`
carry the two squares onto its two sides, and the lines `s ↦ (u, E (L u + s))` are a bicollar.

## Main definitions

* `Bridge.Bord2.curveSeam hE hL V`: the lines across the curve.
* `Bridge.Bord2.IsCurvePair hE L w a b F G`: `F` and `G` apply at each height `u` the maps of a
  seam at the time `L u`.

## Main results

* `Bridge.Bord2.exists_isHGluing_square`, `exists_isHorizontalGluing_orientedSquare`: horizontal
  composites are horizontal gluings.
* `Bridge.Bord2.isHComp_squareClass`, `isHComp_orientedSquareClass`: the same for classes.
-/

open Set Filter Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Bridge.Bord2

open Canon BordismB

variable {r : ℝ} {E L : ℝ → ℝ}

/-- The lines `s ↦ (u, E (L u + s), v)` across a curve of cuts. -/
def curveSeam (hE : IsNormaliser r E) (hL : ContDiff ℝ ∞ L) (V : Type*) [TopologicalSpace V] :
    ℝ × (ℝ × V) ≃ₜ ℝ × (ℝ × V) :=
  ((swapLine V).trans (planeProd V (timeShearPlane L hL))).trans (hE.tailMap V)

/-- The lines across a curve of cuts are smooth, and so are their inverses. -/
theorem contDiff_curveSeam (hE : IsNormaliser r E) (hL : ContDiff ℝ ∞ L) (V : Type*)
    [NormedAddCommGroup V] [NormedSpace ℝ V] :
    ContDiff ℝ ∞ (curveSeam hE hL V) ∧ ContDiff ℝ ∞ (curveSeam hE hL V).symm :=
  ⟨hE.contDiff_tailMap.1.comp
      ((contDiff_planeProd (contDiff_timeShearPlane hL)).comp (contDiff_swapLine V)),
    ((contDiff_swapLine V).comp
      (contDiff_planeProd_symm (contDiff_timeShearPlane_symm hL))).comp hE.contDiff_tailMap.2⟩

/-- At each height `u` the maps `F` and `G` apply the maps `a u` and `b u` of a seam at the time
`L u` to the time. -/
structure IsCurvePair (hE : IsNormaliser r E) (L : ℝ → ℝ) (w : ℝ) (a b : ℝ → ℝ → ℝ)
    (F G : SurfaceAmbient ≃ₜ SurfaceAmbient) : Prop where
  contDiff_time : ContDiff ℝ ∞ L
  pair : ∀ u, IsSeamPair hE (L u) w (a u) (b u)
  left_apply : ∀ q, F q = (q.1, (a q.1 q.2.1, q.2.2))
  right_apply : ∀ q, G q = (q.1, (b q.1 q.2.1, q.2.2))

namespace IsCurvePair

variable {hE : IsNormaliser r E} {w : ℝ} {a b : ℝ → ℝ → ℝ}
  {F G : SurfaceAmbient ≃ₜ SurfaceAmbient} (h : IsCurvePair hE L w a b F G)

include h

/-- The inverse of the first map. -/
theorem left_symm_apply (q : SurfaceAmbient) :
    F.symm q = (q.1, ((h.pair q.1).left.homeo.symm q.2.1, q.2.2)) := by
  rw [F.symm_apply_eq, h.left_apply]
  exact Prod.ext rfl (Prod.ext ((h.pair q.1).left.homeo.apply_symm_apply q.2.1).symm rfl)

/-- The inverse of the second map. -/
theorem right_symm_apply (q : SurfaceAmbient) :
    G.symm q = (q.1, ((h.pair q.1).right.homeo.symm q.2.1, q.2.2)) := by
  rw [G.symm_apply_eq, h.right_apply]
  exact Prod.ext rfl (Prod.ext ((h.pair q.1).right.homeo.apply_symm_apply q.2.1).symm rfl)

/-- The first map carries the unit box into itself. -/
theorem mapsTo_left : MapsTo F unitBox unitBox := fun q hq => by
  rw [h.left_apply]
  have ht := (h.pair q.1).left_mem hq.2.1
  exact ⟨hq.1, ⟨ht.1, ht.2.trans (h.pair q.1).image_mem.2⟩, trivial⟩

/-- The second map carries the unit box into itself. -/
theorem mapsTo_right : MapsTo G unitBox unitBox := fun q hq => by
  rw [h.right_apply]
  have ht := (h.pair q.1).right_mem hq.2.1
  exact ⟨hq.1, ⟨(h.pair q.1).image_mem.1.trans ht.1, ht.2⟩, trivial⟩

variable {ε : Type} [InvolutiveNeg ε] {X Y Z : BordismPoints ε} {M M' : MooreBordism X Y}
  {N N' : MooreBordism Y Z} {S : Canon.TwoBordism M M'} {T : Canon.TwoBordism N N'}
  {U : Canon.TwoBordism (M.comp N) (M'.comp N')}

/-- The maps of the squares given by a curve of cuts split a seam, when the collars of the common
side are standard and the composite is a sheet near the curve. -/
theorem isSeamSplit
    (hA : IsBoxEmbedding (normaliseSurface S).toSubmanifold (normaliseSurface U).toSubmanifold
      unitBox F)
    (hB : IsBoxEmbedding (normaliseSurface T).toSubmanifold (normaliseSurface U).toSubmanifold
      unitBox G)
    {c : ℝ} (hc : 0 < c) (hcw : c ≤ w)
    (hS : ∀ t, 0 ≤ t → t < c → squareProfile S t = collarProfile t)
    (hT : ∀ t, 0 ≤ t → t < c → squareProfile T t = collarProfile t)
    (hC : SignedSubmanifold.AgreeOn {q | hE.homeo.symm q.2.1 - L q.1 ∈ Ioo (-c) c}
      (normaliseSurface U).toSubmanifold Y.sheet) :
    IsSeamSplit ((𝓡∂ 1).prod (𝓡∂ 1)) (𝓡∂ 1) (squareVal (S := U)) (sideVal Y)
      (curveSeam hE h.contDiff_time BordismAmbient) c
      (hA.map (range_squareVal S) (range_squareVal U))
      (hB.map (range_squareVal T) (range_squareVal U)) (squareOutCollar S) (squareInCollar T) := by
  have hU : IsSmoothDomain ((𝓡∂ 1).prod (𝓡∂ 1)) (squareVal (S := U)) := isSmoothDomain_squareVal
  refine ⟨hU, isSmoothDomain_sideVal Y, (contDiff_curveSeam hE _ _).1,
    (contDiff_curveSeam hE _ _).2, hc,
    hA.injective_map _ _ (isSmoothDomain_squareVal (S := S)),
    hB.injective_map _ _ (isSmoothDomain_squareVal (S := T)), ?_, ?_,
    fun t y ht htc => ?_, fun t y ht htc => ?_, fun k hk => ?_⟩
  · rw [hA.range_map _ _ hU.injective]
    refine Set.ext fun k => ?_
    obtain ⟨hu, ht, -⟩ := (squareVal_mem k).2
    obtain ⟨ha0, ha1, -, -⟩ := (h.pair (squareVal k).1).apply_ends
    have hn := (h.pair (squareVal k).1).left
    have htime : a (squareVal k).1 (hn.homeo.symm (squareVal k).2.1) = (squareVal k).2.1 :=
      hn.homeo.apply_symm_apply _
    show F.symm (squareVal k) ∈ unitBox ↔ hE.homeo.symm (squareVal k).2.1 - L (squareVal k).1 ≤ 0
    rw [h.left_symm_apply, sub_nonpos, ← hE.strictMono.le_iff_le,
      ← hE.homeo_apply (hE.homeo.symm _), Homeomorph.apply_symm_apply, ← ha1]
    refine ⟨fun hb => htime ▸ hn.strictMono.monotone hb.2.1.2, fun hb => ⟨hu, ⟨?_, ?_⟩, trivial⟩⟩
    · show (0 : ℝ) ≤ _
      rw [← hn.strictMono.le_iff_le, htime, ha0]
      exact ht.1
    · show _ ≤ (1 : ℝ)
      rw [← hn.strictMono.le_iff_le, htime]
      exact hb
  · rw [hB.range_map _ _ hU.injective]
    refine Set.ext fun k => ?_
    obtain ⟨hu, ht, -⟩ := (squareVal_mem k).2
    obtain ⟨-, -, hb0, hb1⟩ := (h.pair (squareVal k).1).apply_ends
    have hn := (h.pair (squareVal k).1).right
    have htime : b (squareVal k).1 (hn.homeo.symm (squareVal k).2.1) = (squareVal k).2.1 :=
      hn.homeo.apply_symm_apply _
    show G.symm (squareVal k) ∈ unitBox ↔ 0 ≤ hE.homeo.symm (squareVal k).2.1 - L (squareVal k).1
    rw [h.right_symm_apply, sub_nonneg, ← hE.strictMono.le_iff_le,
      ← hE.homeo_apply (hE.homeo.symm _), Homeomorph.apply_symm_apply, ← hb0]
    refine ⟨fun hb => htime ▸ hn.strictMono.monotone hb.2.1.1, fun hb => ⟨hu, ⟨?_, ?_⟩, trivial⟩⟩
    · show (0 : ℝ) ≤ _
      rw [← hn.strictMono.le_iff_le, htime]
      exact hb
    · show _ ≤ (1 : ℝ)
      rw [← hn.strictMono.le_iff_le, htime, hb1]
      exact ht.2
  · rw [hA.val_map (range_squareVal S) (range_squareVal U), h.left_apply]
    show ((sideVal Y y).1, (a (sideVal Y y).1 (1 - squareProfile S _), (sideVal Y y).2)) =
      ((sideVal Y y).1, (E (-t + L (sideVal Y y).1), (sideVal Y y).2))
    obtain ⟨hm, hinv⟩ := collarProfile_mem ht (htc.le.trans hcw)
    rw [halfLineCoord_mk_of_nonneg ht, hS t ht htc, (h.pair _).left_end _ hm, hinv,
      neg_add_eq_sub]
  · rw [hB.val_map (range_squareVal T) (range_squareVal U), h.right_apply]
    show ((sideVal Y y).1, (b (sideVal Y y).1 (squareProfile T _), (sideVal Y y).2)) =
      ((sideVal Y y).1, (E (t + L (sideVal Y y).1), (sideVal Y y).2))
    obtain ⟨hm, hinv⟩ := collarProfile_mem ht (htc.le.trans hcw)
    rw [halfLineCoord_mk_of_nonneg ht, hT t ht htc, (h.pair _).right_start _ hm, hinv, add_comm t]
  · show ((squareVal k).1, (squareVal k).2.2) ∈ range (sideVal Y)
    rw [range_sideVal]
    exact ⟨(squareVal_mem k).2.1, ((hC (squareVal k) hk).1.1 (squareVal_mem k).1).2.2⟩

/-- Where the composite is the first surface, sheet near the curve, the first map embeds the
square of that surface. -/
theorem isBoxEmbedding_left {ℓ : ℝ → ℝ} {η R : ℝ} {hc : ContDiff ℝ ∞ F}
    {hc' : ContDiff ℝ ∞ F.symm} (hF : Y.sheet.transport F hc hc' = Y.sheet)
    (hℓ : ∀ u, L u = ℓ (hE.homeo.symm u)) (hη : 0 < η) (hη' : η ≤ 1 / 2) (hRS : IsBoxed S R)
    (hRU : IsBoxed U R) (hr : R + 1 ≤ r) (hLr : ∀ u, |L u| + 1 ≤ r)
    (hS : SignedSubmanifold.AgreeOn (rightOfCurve fun s => ℓ s - η) S.toSubmanifold Y.sheet)
    (hU : SignedSubmanifold.AgreeOn (leftOfCurve fun s => ℓ s + η) U.toSubmanifold
      S.toSubmanifold)
    (hfix : ∀ u, ∀ x ≤ Real.sigmoid (L u - η / 2), a u x = x) :
    IsBoxEmbedding (normaliseSurface S).toSubmanifold (normaliseSurface U).toSubmanifold unitBox
      F := by
  have hsm := hE.homeo.symm.continuous
  have hmem : ∀ u {d}, |d| ≤ η → L u + d ∈ Icc (-r) r := fun u d hd => by
    obtain ⟨h₁, h₂⟩ := abs_le.1 hd
    obtain ⟨h₃, h₄⟩ := abs_le.1 (le_sub_iff_add_le.2 (hLr u))
    exact ⟨by linarith, by linarith⟩
  refine ⟨hc, hc', h.mapsTo_left, {q | hE.homeo.symm q.2.1 < L q.1 + η},
    isOpen_lt (hsm.comp (continuous_fst.comp continuous_snd))
      ((h.contDiff_time.continuous.comp continuous_fst).add continuous_const), ?_, ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    rw [h.left_apply]
    refine lt_of_le_of_lt ?_ (lt_add_of_pos_right _ hη)
    show hE.homeo.symm (a q.1 q.2.1) ≤ L q.1
    rw [← hE.strictMono.le_iff_le, ← hE.homeo_apply (hE.homeo.symm _),
      Homeomorph.apply_symm_apply]
    exact ((h.pair q.1).left_mem hq.2.1).2
  rw [normaliseSurface_eq hRU hE hr, normaliseSurface_eq hRS hE hr]
  have hUS : SignedSubmanifold.AgreeOn {q : SurfaceAmbient | hE.homeo.symm q.2.1 < L q.1 + η}
      (hE.surface U) (hE.surface S) := fun q (hq : hE.homeo.symm q.2.1 < L q.1 + η) =>
    (hU.transport (hE.squareMap BordismAmbient) hE.contDiff_squareMap hE.contDiff_squareMap_symm) q
      (show hE.homeo.symm q.2.1 < ℓ (hE.homeo.symm q.1) + η by rwa [← hℓ])
  have hSY : SignedSubmanifold.AgreeOn {q : SurfaceAmbient | L q.1 - η < hE.homeo.symm q.2.1}
      (hE.surface S) Y.sheet := by
    have h' := hS.transport (hE.squareMap BordismAmbient) hE.contDiff_squareMap
      hE.contDiff_squareMap_symm
    rw [hE.transport_sheet] at h'
    exact h'.mono fun q (hq : L q.1 - η < hE.homeo.symm q.2.1) =>
      show ℓ (hE.homeo.symm q.1) - η < hE.homeo.symm q.2.1 by rwa [← hℓ]
  intro q (hq : hE.homeo.symm q.2.1 < L q.1 + η)
  have h₀ := hUS q hq
  rcases lt_or_ge (hE.homeo.symm q.2.1) (L q.1 - η / 2) with hlt | hge
  · have h₂ := SignedSubmanifold.agreeOn_transport_self hc hc' (hE.surface S)
      (U := {z : SurfaceAmbient | hE.homeo.symm z.2.1 < L z.1 - η / 2})
      (isOpen_lt (hsm.comp (continuous_fst.comp continuous_snd))
        ((h.contDiff_time.continuous.comp continuous_fst).sub continuous_const))
      (fun z (hz : hE.homeo.symm z.2.1 < L z.1 - η / 2) => ?_) q hlt
    · exact ⟨h₀.1.trans h₂.1.symm, fun v e => (h₀.2 v e).trans (h₂.2 v e).symm⟩
    · rw [sub_eq_add_neg] at hz
      have hz' := (hE.symm_lt_iff (hmem z.1 (d := -(η / 2))
        (by rw [abs_neg, abs_of_pos (by linarith)]; linarith))).1 hz
      rw [← sub_eq_add_neg] at hz'
      rw [h.left_symm_apply]
      exact Prod.ext rfl (Prod.ext
        ((h.pair z.1).left.homeo.symm_apply_eq.2 (hfix z.1 _ hz'.le).symm) rfl)
  · have hlo : L q.1 - η < hE.homeo.symm q.2.1 := by linarith
    have h₁ := hSY q hlo
    have hcross : L q.1 - η < hE.homeo.symm ((h.pair q.1).left.homeo.symm q.2.1) := by
      have hm : L q.1 - η ∈ Icc (-r) r := hmem q.1 (d := -η) (by rw [abs_neg, abs_of_pos hη])
      refine (hE.lt_symm_iff hm).2 ?_
      rw [← (h.pair q.1).left.strictMono.lt_iff_lt,
        ← (h.pair q.1).left.homeo_apply ((h.pair q.1).left.homeo.symm _),
        Homeomorph.apply_symm_apply, hfix _ _ (Real.sigmoid_le (by linarith))]
      exact (hE.lt_symm_iff hm).1 hlo
    have h₂ := (hSY.transport F hc hc') q (by rw [mem_preimage, h.left_symm_apply]; exact hcross)
    rw [hF] at h₂
    exact ⟨(h₀.1.trans h₁.1).trans h₂.1.symm,
      fun v e => ((h₀.2 v e).trans (h₁.2 v e)).trans (h₂.2 v e).symm⟩

/-- Where the composite is the sheared second surface, sheet near the curve, the second map embeds
the square of that surface. -/
theorem isBoxEmbedding_right {ℓ : ℝ → ℝ} {hℓ : ContDiff ℝ ∞ ℓ} {η R : ℝ} {hc : ContDiff ℝ ∞ G}
    {hc' : ContDiff ℝ ∞ G.symm} (hG : ∀ P : BordismPoints ε, P.sheet.transport G hc hc' = P.sheet)
    (hL : ∀ u, L u = ℓ (hE.homeo.symm u)) (hη : 0 < η) (hη' : η ≤ 1 / 2) (hRT : IsBoxed T R)
    (hRU : IsBoxed U R) (hLr : ∀ u, |L u| + R + 2 ≤ r)
    (hT : SignedSubmanifold.AgreeOn (univ ×ˢ (Iio η ×ˢ univ)) T.toSubmanifold Y.sheet)
    (hU : SignedSubmanifold.AgreeOn (rightOfCurve fun s => ℓ s - η) U.toSubmanifold
      (T.toSubmanifold.shear ℓ hℓ))
    (hband : SignedSubmanifold.AgreeOn {q | hE.homeo.symm q.2.1 - L q.1 ∈ Ioo (-η) η}
      (normaliseSurface U).toSubmanifold Y.sheet)
    (hshift : ∀ u, ∀ t ∈ Icc (η / 2) (R + 1), b u (Real.sigmoid t) = Real.sigmoid (t + L u)) :
    IsBoxEmbedding (normaliseSurface T).toSubmanifold (normaliseSurface U).toSubmanifold unitBox
      G := by
  have hsm := hE.homeo.symm.continuous
  have hR1 := hRT.one_le
  have hr : R + 1 ≤ r := by linarith [abs_nonneg (L 0), hLr 0]
  have hL' : ∀ u, -r + R + 2 ≤ L u ∧ L u ≤ r - R - 2 := fun u => by
    obtain ⟨h₁, h₂⟩ := abs_le.1 (le_refl |L u|)
    exact ⟨by linarith [hLr u], by linarith [hLr u]⟩
  have hbtime : ∀ (u τ : ℝ) {t}, t ∈ Icc (η / 2) (R + 1) →
      (Real.sigmoid t < (h.pair u).right.homeo.symm τ ↔ Real.sigmoid (t + L u) < τ) ∧
      ((h.pair u).right.homeo.symm τ < Real.sigmoid t ↔ τ < Real.sigmoid (t + L u)) := by
    intro u τ t ht
    constructor
    · conv_lhs => rw [← (h.pair u).right.strictMono.lt_iff_lt, hshift u t ht,
        ← (h.pair u).right.homeo_apply ((h.pair u).right.homeo.symm τ),
        Homeomorph.apply_symm_apply]
    · conv_lhs => rw [← (h.pair u).right.strictMono.lt_iff_lt, hshift u t ht,
        ← (h.pair u).right.homeo_apply ((h.pair u).right.homeo.symm τ),
        Homeomorph.apply_symm_apply]
  refine ⟨hc, hc', h.mapsTo_right, {q | L q.1 - η < hE.homeo.symm q.2.1},
    isOpen_lt ((h.contDiff_time.continuous.comp continuous_fst).sub continuous_const)
      (hsm.comp (continuous_fst.comp continuous_snd)), ?_, ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    rw [h.right_apply]
    refine lt_of_lt_of_le (sub_lt_self _ hη) ?_
    show L q.1 ≤ hE.homeo.symm (b q.1 q.2.1)
    rw [← hE.strictMono.le_iff_le, ← hE.homeo_apply (hE.homeo.symm _),
      Homeomorph.apply_symm_apply]
    exact ((h.pair q.1).right_mem hq.2.1).1
  rw [normaliseSurface_eq hRU hE hr] at hband ⊢
  rw [normaliseSurface_eq hRT hE hr]
  intro q (hq : L q.1 - η < hE.homeo.symm q.2.1)
  rcases lt_or_ge (hE.homeo.symm q.2.1) (L q.1 + η) with hlt | hge
  · have h₁ := hband q ⟨show -η < _ by linarith, show _ < η by linarith⟩
    have hcross : (h.pair q.1).right.homeo.symm q.2.1 < Real.sigmoid η := by
      refine (hbtime _ _ ⟨by linarith, by linarith⟩).2.2 ?_
      rw [add_comm]
      exact (hE.symm_lt_iff ⟨by linarith [hL' q.1], by linarith [hL' q.1]⟩).1 hlt
    have h₂ := ((hE.surface_left hη (by linarith) hT).transport G hc hc') q
      (by rw [mem_preimage, h.right_symm_apply]; exact hcross)
    rw [hG] at h₂
    exact ⟨h₁.1.trans h₂.1.symm, fun v e => (h₁.2 v e).trans (h₂.2 v e).symm⟩
  rcases lt_or_ge (hE.homeo.symm q.2.1) (L q.1 + R + 3 / 4) with hlt | hge'
  · have hsq := hE.contDiff_squareMap (V := BordismAmbient)
    have hsq' := hE.contDiff_squareMap_symm (V := BordismAmbient)
    have h₁ : SignedSubmanifold.AgreeOn
        {z : SurfaceAmbient | L z.1 - η < hE.homeo.symm z.2.1}
        (hE.surface U) ((T.toSubmanifold.shear ℓ hℓ).transport (hE.squareMap _) hsq hsq') :=
      (hU.transport (hE.squareMap BordismAmbient) hsq hsq').mono
        fun z (hz : L z.1 - η < hE.homeo.symm z.2.1) =>
          show ℓ (hE.homeo.symm z.1) - η < hE.homeo.symm z.2.1 by rwa [← hL]
    rw [SignedSubmanifold.shear, SignedSubmanifold.transport_transport
      (planeProd BordismAmbient (timeShearPlane ℓ hℓ)) _ _ (hE.squareMap BordismAmbient) hsq hsq'
      (hsq.comp (contDiff_planeProd (contDiff_timeShearPlane hℓ)))
      ((contDiff_planeProd_symm (contDiff_timeShearPlane_symm hℓ)).comp hsq')] at h₁
    rw [IsNormaliser.surface, IsNormaliser.surface,
      SignedSubmanifold.transport_transport _ hsq hsq' G hc hc' (hc.comp hsq) (hsq'.comp hc')]
    have h₂ := SignedSubmanifold.agreeOn_transport_congr
      (e := (planeProd BordismAmbient (timeShearPlane ℓ hℓ)).trans (hE.squareMap BordismAmbient))
      (hsq.comp (contDiff_planeProd (contDiff_timeShearPlane hℓ)))
      ((contDiff_planeProd_symm (contDiff_timeShearPlane_symm hℓ)).comp hsq') T.toSubmanifold
      ((hE.squareMap BordismAmbient).trans G) (hc.comp hsq) (hsq'.comp hc')
      (U := {z : SurfaceAmbient | L z.1 + η / 2 < hE.homeo.symm z.2.1 ∧
        hE.homeo.symm z.2.1 < L z.1 + R + 1})
      ((isOpen_lt ((h.contDiff_time.continuous.comp continuous_fst).add continuous_const)
        (hsm.comp (continuous_fst.comp continuous_snd))).inter
        (isOpen_lt (hsm.comp (continuous_fst.comp continuous_snd))
          (((h.contDiff_time.continuous.comp continuous_fst).add continuous_const).add
            continuous_const)))
      (fun z hz => ?_) q ⟨show _ < _ by linarith, show _ < _ by linarith⟩
    · exact ⟨(h₁ q hq).1.trans h₂.1, fun v e => ((h₁ q hq).2 v e).trans (h₂.2 v e)⟩
    obtain ⟨hz₁, hz₂⟩ := hz
    set s := hE.homeo.symm z.2.1 with hs
    have hx : (h.pair z.1).right.homeo.symm z.2.1 = Real.sigmoid (s - L z.1) := by
      rw [Homeomorph.symm_apply_eq, IsNormaliser.homeo_apply,
        hshift _ _ ⟨by linarith, by linarith⟩, sub_add_cancel,
        ← hE.eq_sigmoid s ⟨by linarith [hL' z.1], by linarith [hL' z.1]⟩, ← hE.homeo_apply, hs,
        Homeomorph.apply_symm_apply]
    show (hE.homeo.symm z.1, (s - ℓ (hE.homeo.symm z.1), z.2.2)) =
      (hE.squareMap BordismAmbient).symm (G.symm z)
    rw [h.right_symm_apply, hx]
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    show s - ℓ (hE.homeo.symm z.1) = hE.homeo.symm (Real.sigmoid (s - L z.1))
    rw [← hE.eq_sigmoid _ ⟨by linarith [hL' z.1], by linarith [hL' z.1]⟩, ← hE.homeo_apply,
      Homeomorph.symm_apply_apply, hL]
  · have hhi : L q.1 + R < hE.homeo.symm q.2.1 := by linarith
    have hTR := SignedSubmanifold.AgreeOn.shear _ hRT.right hℓ
    rw [SignedSubmanifold.shear_sheet] at hTR
    have hUZ := ((hU.mono inter_subset_left).trans (hTR.mono inter_subset_right)).transport
      (hE.squareMap BordismAmbient) hE.contDiff_squareMap hE.contDiff_squareMap_symm
    rw [hE.transport_sheet] at hUZ
    have h₁ := hUZ q ⟨show ℓ (hE.homeo.symm q.1) - η < hE.homeo.symm q.2.1 by rw [← hL]; linarith,
      trivial, show R < hE.homeo.symm q.2.1 - ℓ (hE.homeo.symm q.1) by rw [← hL]; linarith,
      trivial⟩
    have hcross : Real.sigmoid R < (h.pair q.1).right.homeo.symm q.2.1 := by
      refine lt_trans (Real.sigmoid_strictMono (show R < R + 1 / 2 by linarith))
        ((hbtime _ _ ⟨by linarith, by linarith⟩).1.2 ?_)
      exact (hE.lt_symm_iff ⟨by linarith [hL' q.1], by linarith [hL' q.1]⟩).1 (by linarith)
    have h₂ := ((hE.surface_right hRT hr).transport G hc hc') q
      (by rw [mem_preimage, h.right_symm_apply]; exact hcross)
    rw [hG] at h₂
    exact ⟨h₁.1.trans h₂.1.symm, fun v e => (h₁.2 v e).trans (h₂.2 v e).symm⟩

end IsCurvePair

/-- A family of increasing maps of the line, smooth in the height, acts on the time; such a map
fixes double cylinders. -/
theorem exists_curveMap {α : ℝ × ℝ → ℝ} (hα : ContDiff ℝ ∞ α) (hL : ContDiff ℝ ∞ L) {C : ℝ}
    (hn : ∀ u, IsNormaliser (-1) fun x => α (L u, x)) (hC : ∀ u x, |α (L u, x) - x| ≤ C)
    (ε : Type) [InvolutiveNeg ε] :
    ∃ (F : SurfaceAmbient ≃ₜ SurfaceAmbient) (h : ContDiff ℝ ∞ F) (h' : ContDiff ℝ ∞ F.symm),
      (∀ q, F q = (q.1, (α (L q.1, q.2.1), q.2.2))) ∧
      ∀ P : BordismPoints ε, P.sheet.transport F h h' = P.sheet := by
  set g : ℝ × ℝ → ℝ := fun p => α (L p.1, p.2) - p.2
  have hg : ContDiff ℝ ∞ g :=
    (hα.comp ((hL.comp contDiff_fst).prodMk contDiff_snd)).sub contDiff_snd
  have hd : ∀ p, -1 < fderiv ℝ g p (0, 1) := by
    rintro ⟨u, x⟩
    have hd₁ : HasDerivAt (fun y => g (u, y)) (fderiv ℝ g (u, x) (0, 1)) x :=
      (hg.differentiable (by simp) (u, x)).hasFDerivAt.comp_hasDerivAt x
        ((hasDerivAt_const x u).prodMk (hasDerivAt_id x))
    have hd₂ : HasDerivAt (fun y => g (u, y)) (deriv (fun y => α (L u, y)) x - 1) x :=
      (((hn u).contDiff.differentiable (by simp)) x).hasDerivAt.sub (hasDerivAt_id x)
    rw [hd₁.unique hd₂]
    linarith [(hn u).deriv_pos x]
  obtain ⟨θ, hθ, hθ', hpos, hθp⟩ :=
    Canon.exists_homeomorph_shear hg (fun p => hC p.1 p.2) hd
  refine ⟨planeProd BordismAmbient θ, contDiff_planeProd hθ, contDiff_planeProd_symm hθ',
    fun q => by rw [planeProd_apply, hθp]; simp [g],
    fun P => P.toSubmanifold.transport_planeProd_sheet hθ hθ' fun x => ?_⟩
  have hfst : ∀ p, (θ.symm p).1 = p.1 := fun p => by
    conv_rhs => rw [← θ.apply_symm_apply p, hθp]
  have he : HasFDerivAt (fun p => (θ.symm p).1) (ContinuousLinearMap.fst ℝ ℝ ℝ) x :=
    hasFDerivAt_fst.congr_of_eventuallyEq (Eventually.of_forall hfst)
  have hv : ∀ v, (fderiv ℝ θ.symm x v).1 = v.1 := fun v =>
    DFunLike.congr_fun ((hθ'.differentiable (by simp) x).hasFDerivAt.fst.unique he) v
  simpa [planeJacobianDet, hv] using hpos x

variable {ε : Type} [InvolutiveNeg ε] {X Y Z : BordismPoints ε} {M M' : MooreBordism X Y}
  {N N' : MooreBordism Y Z} {S : Canon.TwoBordism M M'} {T : Canon.TwoBordism N N'}
  {U : Canon.TwoBordism (M.comp N) (M'.comp N')}

/-- The curve at which a horizontal composite is cut and maps of seams along it: they embed the
two squares into that of the composite, leave it a sheet near the curve, and at the lowest and
highest heights are the maps of gluings of slabs. -/
theorem exists_horizontalSeam (h : Canon.TwoBordism.IsHorizComp S T U) :
    ∃ (r w : ℝ) (E L : ℝ → ℝ) (a b : ℝ → ℝ → ℝ) (F G : SurfaceAmbient ≃ₜ SurfaceAmbient)
      (hE : IsNormaliser r E) (_hp : IsCurvePair hE L w a b F G),
      IsBoxEmbedding (normaliseSurface S).toSubmanifold (normaliseSurface U).toSubmanifold unitBox
        F ∧
      IsBoxEmbedding (normaliseSurface T).toSubmanifold (normaliseSurface U).toSubmanifold unitBox
        G ∧
      SignedSubmanifold.AgreeOn {q | hE.homeo.symm q.2.1 - L q.1 ∈ Ioo (-w) w}
        (normaliseSurface U).toSubmanifold Y.sheet ∧
      (∀ u ≤ w, a u = a 0 ∧ b u = b 0) ∧ (∀ u, 1 - w ≤ u → a u = a 1 ∧ b u = b 1) ∧
      IsStandardSeam M N (a 0) (b 0) ∧ IsStandardSeam M' N' (a 1) (b 1) := by
  obtain ⟨ℓ, hℓ, η₀, hη₀, hS₀, -, hUS, hUT⟩ := h
  obtain ⟨K, hKl, hKr⟩ := hℓ.eventually_eq
  obtain ⟨D, hD⟩ := hℓ.exists_bound
  obtain ⟨η₁, hη₁, hη₁', hM, hN, hMN⟩ := exists_seamWidth M N
  obtain ⟨η₂, hη₂, hη₂', hM', hN', hMN'⟩ := exists_seamWidth M' N'
  obtain ⟨δ, hδ, hTl⟩ := T.exists_left
  set η := min (min η₀ δ) (min η₁ η₂)
  have hη : 0 < η := lt_min (lt_min hη₀ hδ) (lt_min hη₁ hη₂)
  have hle : η ≤ η₀ ∧ η ≤ δ ∧ η ≤ η₁ ∧ η ≤ η₂ := by simp [η]
  have hη' : η ≤ 1 / 2 := hle.2.2.1.trans hη₁'
  obtain ⟨R₁, hR₁⟩ := exists_isBoxed S
  obtain ⟨R₂, hR₂⟩ := exists_isBoxed T
  obtain ⟨R₃, hR₃⟩ := exists_isBoxed U
  set B := max (max R₁ R₂) (max R₃ |K|)
  have hB : R₁ ≤ B ∧ R₂ ≤ B ∧ R₃ ≤ B ∧ |K| ≤ B :=
    ⟨(le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _),
      (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  have hB1 : 1 ≤ B := hR₁.one_le.trans hB.1
  have hKB : -B ≤ -|K| ∧ -|K| ≤ -K := ⟨neg_le_neg hB.2.2.2, neg_le_neg (le_abs_self K)⟩
  have hlow : ∀ s ≤ -B, ℓ s = M.length := fun s hs => hKl s (by linarith)
  have hhigh : ∀ s, B ≤ s → ℓ s = M'.length := fun s hs => hKr s (by linarith)
  have hD0 : 0 ≤ D := (hℓ.nonneg 0).trans (hD 0)
  have hMD : M.length ≤ D := by rw [← hlow (-B) le_rfl]; exact hD _
  have hMD' : M'.length ≤ D := by rw [← hhigh B le_rfl]; exact hD _
  obtain ⟨r, E, α, β, C, hE, hr, hα, hβ, w₀, hw₀, hspec⟩ :=
    exists_isSeamPair 0 D (R := B + 1) (half_pos hη) (by linarith)
  rw [abs_of_nonneg hD0, abs_zero, abs_of_nonneg (by linarith : (0 : ℝ) ≤ B + 1)] at hr
  set L : ℝ → ℝ := fun u => ℓ (hE.homeo.symm u)
  have hL : ∀ u, |L u| ≤ D := fun u => by rw [abs_of_nonneg (hℓ.nonneg _)]; exact hD _
  have hLs : ContDiff ℝ ∞ L := hℓ.contDiff.comp hE.contDiff_homeo_symm
  obtain ⟨F, hF, hF', hFq, hFsheet⟩ :=
    exists_curveMap hα hLs (fun u => (hspec _ (hL u)).1.left)
      (fun u x => ((hspec _ (hL u)).2.1 x).1) ε
  obtain ⟨G, hG, hG', hGq, hGsheet⟩ :=
    exists_curveMap hβ hLs (fun u => (hspec _ (hL u)).1.right)
      (fun u x => ((hspec _ (hL u)).2.1 x).2) ε
  set w := min (min w₀ η) (Real.sigmoid (-B))
  have hw : 0 < w := lt_min (lt_min hw₀ hη) (Real.sigmoid_pos _)
  have hwle : w ≤ w₀ ∧ w ≤ η ∧ w ≤ Real.sigmoid (-B) := by simp [w]
  have hsig : Real.sigmoid B = 1 - Real.sigmoid (-B) := by rw [Real.sigmoid_neg]; ring
  have hL₀ : ∀ u ≤ w, L u = M.length := fun u hu => hlow _ <|
    le_of_not_gt fun hc => by
      linarith [(hE.lt_symm_iff ⟨by linarith, by linarith⟩).1 hc, hwle.2.2]
  have hL₁ : ∀ u, 1 - w ≤ u → L u = M'.length := fun u hu => hhigh _ <|
    le_of_not_gt fun hc => by
      linarith [(hE.symm_lt_iff ⟨by linarith, by linarith⟩).1 hc, hwle.2.2]
  have hp : IsCurvePair hE L w (fun u x => α (L u, x)) (fun u x => β (L u, x)) F G :=
    ⟨hLs, fun u => (hspec _ (hL u)).1.mono hw hwle.1, hFq, hGq⟩
  have hS : SignedSubmanifold.AgreeOn (rightOfCurve fun s => ℓ s - η) S.toSubmanifold Y.sheet :=
    hS₀.mono fun q (hq : ℓ q.1 - η < q.2.1) => show ℓ q.1 - η₀ < q.2.1 by linarith
  have hU₁ : SignedSubmanifold.AgreeOn (leftOfCurve fun s => ℓ s + η) U.toSubmanifold
      S.toSubmanifold :=
    hUS.mono fun q (hq : q.2.1 < ℓ q.1 + η) => show q.2.1 < ℓ q.1 + η₀ by linarith
  have hband : SignedSubmanifold.AgreeOn {q | hE.homeo.symm q.2.1 - L q.1 ∈ Ioo (-η) η}
      (normaliseSurface U).toSubmanifold Y.sheet := by
    have h' := ((hU₁.mono inter_subset_left).trans (hS.mono inter_subset_right)).transport
      (hE.squareMap BordismAmbient) hE.contDiff_squareMap hE.contDiff_squareMap_symm
    rw [hE.transport_sheet] at h'
    rw [normaliseSurface_eq (hR₃.mono hB.2.2.1) hE (by linarith)]
    exact h'.mono fun q hq =>
      ⟨show hE.homeo.symm q.2.1 < L q.1 + η by linarith [hq.2],
        show L q.1 - η < hE.homeo.symm q.2.1 by linarith [hq.1]⟩
  refine ⟨r, w, E, L, fun u x => α (L u, x), fun u x => β (L u, x), F, G, hE, hp,
    hp.isBoxEmbedding_left (hFsheet Y) (fun _ => rfl) hη hη' (hR₁.mono hB.1) (hR₃.mono hB.2.2.1)
      (by linarith) (fun u => by linarith [hL u]) hS hU₁ fun u => (hspec _ (hL u)).2.2.1,
    hp.isBoxEmbedding_right hGsheet (fun _ => rfl) hη hη' (hR₂.mono hB.2.1) (hR₃.mono hB.2.2.1)
      (fun u => by linarith [hL u])
      (hTl.mono fun q hq => ⟨trivial, (mem_Iio.1 hq.2.1).trans_le hle.2.1, trivial⟩)
      (hUT.mono fun q (hq : ℓ q.1 - η < q.2.1) => show ℓ q.1 - η₀ < q.2.1 by linarith) hband
      fun u t ht => by simpa using (hspec _ (hL u)).2.2.2 t ⟨by linarith [ht.1], ht.2⟩,
    hband.mono fun q hq => ⟨by linarith [hq.1], by linarith [hq.2]⟩,
    fun u hu => by simp [hL₀ u hu, hL₀ 0 hw.le],
    fun u hu => by simp [hL₁ u hu, hL₁ 1 (by linarith)], ?_, ?_⟩
  · have hlen := hR₂.length_left
    obtain ⟨hpM, -, hfix, hshift⟩ := hspec M.length (by rwa [abs_of_nonneg M.length_nonneg])
    have hst := isStandardSeam_of_seamPair (N := N) hpM (by linarith) hη hη'
      (hM.mono fun q hq => ⟨mem_Ioi.2 (by linarith [mem_Ioi.1 hq.1]), trivial⟩)
      (hN.mono fun q hq => ⟨(mem_Iio.1 hq.1).trans_le hle.2.2.1, trivial⟩)
      (hMN.mono fun q hq => ⟨Ioo_subset_Ioo (by linarith) (by linarith) hq.1, trivial⟩) hfix
      fun t ht => by simpa using hshift t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    simpa only [hL₀ 0 hw.le] using hst
  · have hlen := hR₂.length_right
    obtain ⟨hpM, -, hfix, hshift⟩ := hspec M'.length (by rwa [abs_of_nonneg M'.length_nonneg])
    have hst := isStandardSeam_of_seamPair (N := N') hpM (by linarith) hη hη'
      (hM'.mono fun q hq => ⟨mem_Ioi.2 (by linarith [mem_Ioi.1 hq.1]), trivial⟩)
      (hN'.mono fun q hq => ⟨(mem_Iio.1 hq.1).trans_le hle.2.2.2, trivial⟩)
      (hMN'.mono fun q hq => ⟨Ioo_subset_Ioo (by linarith) (by linarith) hq.1, trivial⟩) hfix
      fun t ht => by simpa using hshift t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    simpa only [hL₁ 1 (by linarith)] using hst

/-- The square of a horizontal composite of 2-bordisms is a horizontal gluing of the two squares,
over gluings of the slabs of the sources and of the targets. -/
theorem exists_isHGluing_square (h : Canon.TwoBordism.IsHorizComp S T U) :
    ∃ (a₁ a₂ b₁ b₂ : ℝ → ℝ) (hA : IsStandardSeam M N a₁ a₂)
      (hB : IsStandardSeam M' N' b₁ b₂) (F G : SurfaceAmbient ≃ₜ SurfaceAmbient)
      (hF : IsBoxEmbedding (normaliseSurface S).toSubmanifold (normaliseSurface U).toSubmanifold
        unitBox F)
      (hG : IsBoxEmbedding (normaliseSurface T).toSubmanifold (normaliseSurface U).toSubmanifold
        unitBox G),
      Unoriented.BordismB.TwoBordism.IsHGluing (square S) (square T) (square U) hA.left.map
        hA.right.map hB.left.map hB.right.map (hF.map (range_squareVal S) (range_squareVal U))
        (hG.map (range_squareVal T) (range_squareVal U)) := by
  obtain ⟨r, w, E, L, a, b, F, G, hE, hp, hF, hG, hC, hlo, hhi, hA, hB⟩ := exists_horizontalSeam h
  refine ⟨a 0, b 0, a 1, b 1, hA, hB, F, G, hF, hG, ?_⟩
  have hw : 0 < w := (hp.pair 0).width_pos
  obtain ⟨w₁, hw₁, hprofS⟩ := exists_squareProfile_eq S
  obtain ⟨w₂, hw₂, hprofT⟩ := exists_squareProfile_eq T
  obtain ⟨w₃, hw₃, hprofU⟩ := exists_squareProfile_eq U
  set c := min (min w₁ w₂) (min w₃ w)
  have hc : 0 < c := lt_min (lt_min hw₁ hw₂) (lt_min hw₃ hw)
  have hle : c ≤ w₁ ∧ c ≤ w₂ ∧ c ≤ w₃ ∧ c ≤ w := by simp [c]
  have hS : IsSmoothDomain ((𝓡∂ 1).prod (𝓡∂ 1)) (squareVal (S := S)) := isSmoothDomain_squareVal
  have hT : IsSmoothDomain ((𝓡∂ 1).prod (𝓡∂ 1)) (squareVal (S := T)) := isSmoothDomain_squareVal
  have hU : IsSmoothDomain ((𝓡∂ 1).prod (𝓡∂ 1)) (squareVal (S := U)) := isSmoothDomain_squareVal
  have hs := hp.isSeamSplit hF hG hc hle.2.2.2
    (fun t ht htc => hprofS t ht (htc.trans_le hle.1))
    (fun t ht htc => hprofT t ht (htc.trans_le hle.2.1))
    (hC.mono fun q hq => Ioo_subset_Ioo (neg_le_neg hle.2.2.2) hle.2.2.2 hq)
  have hl₁ := fun z hz =>
    hF.isLocalDiffeomorphAt_map (range_squareVal S) (range_squareVal U) hS hU
      (hs.range_left_mem_nhds (a := z) hz)
  have hl₂ := fun z hz =>
    hG.isLocalDiffeomorphAt_map (range_squareVal T) (range_squareVal U) hT hU
      (hs.range_right_mem_nhds (b := z) hz)
  have hcA := (hF.contMDiff_map (range_squareVal S) (range_squareVal U) hS hU).continuous
  have hcB := (hG.contMDiff_map (range_squareVal T) (range_squareVal U) hT hU).continuous
  have hiA := hF.injective_map (range_squareVal S) (range_squareVal U) hS
  have hiB := hG.injective_map (range_squareVal T) (range_squareVal U) hT
  refine ⟨⟨hA.isGluing, hB.isGluing⟩, ⟨hcA, hcB⟩, ⟨hiA, hiB⟩, ⟨hs.range_union, hs.eq_iff⟩, hl₁, hl₂,
    hs.isLocalDiffeomorphAt_bicollar,
    ⟨c, hc, fun p hpc => ?_, fun p hpc => ?_, fun p hpc => ?_, fun p hpc => ?_⟩,
    ⟨c, hc, fun p hpc => ?_⟩, c, hc, fun p hpc => ?_⟩
  all_goals
    have h0 := halfLineCoord_nonneg p.1
    have hpc' : halfLineCoord p.1 < c := hpc
    obtain ⟨hm, -⟩ := collarProfile_mem h0 (by linarith : halfLineCoord p.1 ≤ w)
  · refine hU.injective ((hF.val_map _ _ _).trans ((hp.left_apply _).trans ?_))
    show (squareProfile S _, (a (squareProfile S _) (slabVal p.2).1, (slabVal p.2).2)) =
      (squareProfile U _, slabVal (hA.left.map p.2))
    rw [hprofS _ h0 (by linarith), hprofU _ h0 (by linarith), (hlo _ hm.2).1]
    exact Prod.ext rfl (hA.left.slabVal_map p.2).symm
  · refine hU.injective ((hG.val_map _ _ _).trans ((hp.right_apply _).trans ?_))
    show (squareProfile T _, (b (squareProfile T _) (slabVal p.2).1, (slabVal p.2).2)) =
      (squareProfile U _, slabVal (hA.right.map p.2))
    rw [hprofT _ h0 (by linarith), hprofU _ h0 (by linarith), (hlo _ hm.2).2]
    exact Prod.ext rfl (hA.right.slabVal_map p.2).symm
  · refine hU.injective ((hF.val_map _ _ _).trans ((hp.left_apply _).trans ?_))
    show (1 - squareProfile S _, (a (1 - squareProfile S _) (slabVal p.2).1, (slabVal p.2).2)) =
      (1 - squareProfile U _, slabVal (hB.left.map p.2))
    rw [hprofS _ h0 (by linarith), hprofU _ h0 (by linarith),
      (hhi _ (by linarith [hm.2])).1]
    exact Prod.ext rfl (hB.left.slabVal_map p.2).symm
  · refine hU.injective ((hG.val_map _ _ _).trans ((hp.right_apply _).trans ?_))
    show (1 - squareProfile T _, (b (1 - squareProfile T _) (slabVal p.2).1, (slabVal p.2).2)) =
      (1 - squareProfile U _, slabVal (hB.right.map p.2))
    rw [hprofT _ h0 (by linarith), hprofU _ h0 (by linarith),
      (hhi _ (by linarith [hm.2])).2]
    exact Prod.ext rfl (hB.right.slabVal_map p.2).symm
  · refine hU.injective ((hF.val_map _ _ _).trans ((hp.left_apply _).trans ?_))
    show ((sideVal X p.2).1, (a (sideVal X p.2).1 (squareProfile S _), (sideVal X p.2).2)) =
      ((sideVal X p.2).1, (squareProfile U _, (sideVal X p.2).2))
    rw [hprofS _ h0 (by linarith), hprofU _ h0 (by linarith), (hp.pair _).left_fix _ hm]
  · refine hU.injective ((hG.val_map _ _ _).trans ((hp.right_apply _).trans ?_))
    show ((sideVal Z p.2).1, (b (sideVal Z p.2).1 (1 - squareProfile T _), (sideVal Z p.2).2)) =
      ((sideVal Z p.2).1, (1 - squareProfile U _, (sideVal Z p.2).2))
    rw [hprofT _ h0 (by linarith), hprofU _ h0 (by linarith), (hp.pair _).right_fix _ hm]

/-- The class of the square of a horizontal composite of 2-cells is a horizontal composite of
their classes, over gluings of the slabs. -/
theorem isHComp_squareClass (x : TwoCell M M') (y : TwoCell N N') :
    ∃ (a₁ a₂ b₁ b₂ : ℝ → ℝ) (hA : IsStandardSeam M N a₁ a₂) (hB : IsStandardSeam M' N' b₁ b₂),
      Unoriented.BordismB.TwoBordism.Class.IsHComp hA.left.map hA.right.map hB.left.map
        hB.right.map (squareClass x) (squareClass y) (squareClass (x.hcomp y)) := by
  obtain ⟨S, rfl⟩ := x.exists_rep
  obtain ⟨T, rfl⟩ := y.exists_rep
  obtain ⟨U, hU⟩ := S.exists_isHorizComp T
  obtain ⟨a₁, a₂, b₁, b₂, hA, hB, F, G, hF, hG, hg⟩ := exists_isHGluing_square hU
  exact ⟨_, _, _, _, hA, hB, square S, square T, square U, _, _, rfl, rfl,
    by rw [TwoCell.hcomp_mk hU, squareClass_mk], hg⟩

/-- The collar of the side over the target object of a square is a collar of that face. -/
theorem isFaceCollar_squareOutCollar (S : Canon.TwoBordism M M') :
    BordismB.IsFaceCollar ((𝓡∂ 1).prod (𝓡∂ 1)) (𝓡∂ 1) (squareOutCollar S) :=
  BordismB.isFaceCollar_of_compactSpace (squareOutCollar_spec S).1 (squareOutCollar_spec S).2.1

/-- The collar of the side over the source object of a square is a collar of that face. -/
theorem isFaceCollar_squareInCollar (S : Canon.TwoBordism M M') :
    BordismB.IsFaceCollar ((𝓡∂ 1).prod (𝓡∂ 1)) (𝓡∂ 1) (squareInCollar S) :=
  BordismB.isFaceCollar_of_compactSpace (squareInCollar_spec S).1 (squareInCollar_spec S).2.1

/-- The oriented square of a horizontal composite of 2-bordisms of signed points is a horizontal
gluing of the two oriented squares. -/
theorem exists_isHorizontalGluing_orientedSquare {X Y Z : BordismPoints ℤˣ}
    {M M' : MooreBordism X Y} {N N' : MooreBordism Y Z} {S : Canon.TwoBordism M M'}
    {T : Canon.TwoBordism N N'} {U : Canon.TwoBordism (M.comp N) (M'.comp N')}
    (h : Canon.TwoBordism.IsHorizComp S T U) :
    ∃ (a₁ a₂ b₁ b₂ : ℝ → ℝ) (hA : IsStandardSeam M N a₁ a₂) (hB : IsStandardSeam M' N' b₁ b₂),
      ∃ j j', BordismB.TwoBordism.IsHorizontalGluing (orientedSquare S) (orientedSquare T)
        (orientedSquare U) hA.left.map hA.right.map hB.left.map hB.right.map j j' := by
  obtain ⟨a₁, a₂, b₁, b₂, hA, hB, F, G, hF, hG, -, hcont, hinj, hcov, hl₁,
    hl₂, hbi, ⟨e, he, hs₁, hs₂, ht₁, ht₂⟩, hin, hout⟩ := exists_isHGluing_square h
  refine ⟨_, _, _, _, hA, hB, _, _, hA.left.isGluing_orientedSlab hA.right hA.isGluing,
    hB.left.isGluing_orientedSlab hB.right hB.isGluing,
    ⟨hcont, hinj, hcov, fun z hz => ⟨hl₁ z hz, ?_⟩, fun z hz => ⟨hl₂ z hz, ?_⟩, hbi,
      isFaceCollar_squareOutCollar S, isFaceCollar_squareInCollar T⟩, hin, hout,
    ⟨e, he, fun t ht => ⟨fun p => hs₁ (t, p) ht, fun p => hs₂ (t, p) ht⟩⟩,
    e, he, fun t ht => ⟨fun p => ht₁ (t, p) ht, fun p => ht₂ (t, p) ht⟩⟩
  · exact hF.preservesAt_map (pK := squarePoint) (pK' := squarePoint) _ _ isSmoothDomain_squareVal
      isSmoothDomain_squareVal (by rw [Module.finrank_prod, finrank_euclideanSpace_fin])
      bijective_mfderiv_squarePoint bijective_mfderiv_squarePoint z
  · exact hG.preservesAt_map (pK := squarePoint) (pK' := squarePoint) _ _ isSmoothDomain_squareVal
      isSmoothDomain_squareVal (by rw [Module.finrank_prod, finrank_euclideanSpace_fin])
      bijective_mfderiv_squarePoint bijective_mfderiv_squarePoint z

/-- The oriented class of a horizontal composite of 2-cells is a horizontal composite of their
classes, over gluings of the oriented slabs. -/
theorem isHComp_orientedSquareClass {X Y Z : BordismPoints ℤˣ} {M M' : MooreBordism X Y}
    {N N' : MooreBordism Y Z} (x : TwoCell M M') (y : TwoCell N N') :
    ∃ (a₁ a₂ b₁ b₂ : ℝ → ℝ) (hA : IsStandardSeam M N a₁ a₂) (hB : IsStandardSeam M' N' b₁ b₂),
      BordismB.TwoBordism.Class.IsHComp hA.left.map hA.right.map hB.left.map hB.right.map
        (orientedSquareClass x) (orientedSquareClass y) (orientedSquareClass (x.hcomp y)) := by
  obtain ⟨S, rfl⟩ := x.exists_rep
  obtain ⟨T, rfl⟩ := y.exists_rep
  obtain ⟨U, hU⟩ := S.exists_isHorizComp T
  obtain ⟨a₁, a₂, b₁, b₂, hA, hB, j, j', hg⟩ := exists_isHorizontalGluing_orientedSquare hU
  exact ⟨_, _, _, _, hA, hB, orientedSquare S, orientedSquare T, orientedSquare U, j, j', rfl, rfl,
    by rw [TwoCell.hcomp_mk hU, orientedSquareClass_mk], hg⟩

end Bridge.Bord2
