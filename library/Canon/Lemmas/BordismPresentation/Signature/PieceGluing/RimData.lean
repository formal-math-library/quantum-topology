/-
Rim patches of products, of turned corners and of disjoint unions.
-/
import Canon.Lemmas.BordismPresentation.Signature.PieceGluing.CornerTwist
import Canon.Lemmas.BordismPresentation.Signature.PieceGluing.RimPatch
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.ElimCollar
import Canon.Lemmas.Manifold.ImplantFamily
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.LocalDiffeomorphSlice

/-!
# Rim patches of products and corners

The data of a rim patch (`BordismPresentation.Signature.IsRimSide`) is made of three kinds of
parts: products, where the collar is not bent; corners, where it is bent by the twist of the
corner; and the disjoint union of two such.

## Main definitions

* `BordismPresentation.Signature.cornerSide`, `turnPair`: a side at a corner.
* `BordismPresentation.Signature.sumSide`: a side on a disjoint union.

## Main results

* `IsRimSide.of_product`, `IsRimSide.of_corner`, `IsRimSide.sum`, `IsRimSide.mono`.
* `isRimOverlap_of_eventually`: two points of a patch over one point of the rim are compatible
  as soon as the two sides are.
-/

open Set Function Filter Topology
open Manifold (halfLineMk halfLineCoord halfLineCoord_mk_of_nonneg)
open scoped Manifold ContDiff

noncomputable section

namespace BordismPresentation.Signature

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {F : Type} [TopologicalSpace F] [ChartedSpace H' F]
  {PA : Type} [TopologicalSpace PA] [ChartedSpace H' PA]
  {PB : Type} [TopologicalSpace PB] [ChartedSpace H' PB]
  {P : Type}
  {EY : Type} [NormedAddCommGroup EY] [NormedSpace ℝ EY]
  {HY : Type} [TopologicalSpace HY] {K : ModelWithCorners ℝ EY HY}
  {Z : Type} [TopologicalSpace Z] [ChartedSpace HY Z]
  {ι : F → PA} {β : PA → P} {χ : ℝ × Z → P} {q : ℝ × Z → F}

theorem IsRimSide.mono {D D' : Set (EuclideanHalfSpace 1 × (ℝ × Z))}
    {Ξ : EuclideanHalfSpace 1 × (ℝ × Z) → EuclideanHalfSpace 1 × PA}
    (h : IsRimSide (J := J) K D ι β χ Ξ q) (hD : IsOpen D') (hsub : D' ⊆ D)
    (h0 : ∀ z, (halfLineMk 0, ((0 : ℝ), z)) ∈ D') : IsRimSide (J := J) K D' ι β χ Ξ q where
  isOpen := hD
  mem_zero := h0
  continuousOn := h.continuousOn.mono hsub
  injOn := h.injOn
  isOpen_image O hO := h.isOpen_image O (hO.trans hsub)
  isLocalDiffeomorphAt p hp := h.isLocalDiffeomorphAt p (hsub hp)
  height_eq_zero_iff p hp := h.height_eq_zero_iff p (hsub hp)
  mem_range_iff p hp := h.mem_range_iff p (hsub hp)
  piece p hp := h.piece p (hsub hp)
  free p hp := h.free p (hsub hp)
  inner p hp := h.inner p (hsub hp)
  rim := h.rim

/-- A local diffeomorphism on an open set is an open map there, injective near every point. -/
theorem isOpen_image_and_injOn {E₁ H₁ M E₂ H₂ N : Type} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
    [TopologicalSpace M] [ChartedSpace H₁ M] [NormedAddCommGroup E₂]
    [NormedSpace ℝ E₂] [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
    [TopologicalSpace N] [ChartedSpace H₂ N] {f : M → N} {U : Set M}
    (hf : ∀ x ∈ U, IsLocalDiffeomorphAt I₁ I₂ ∞ f x) :
    (∀ O ⊆ U, IsOpen O → IsOpen (f '' O)) ∧ ∀ x ∈ U, ∃ O ∈ 𝓝 x, InjOn f O := by
  refine ⟨fun O hOU hO =>
    Manifold.isOpen_image_of_forall_isLocalDiffeomorphAt hO fun x hx => hf x (hOU hx),
    fun x hx => ?_⟩
  · obtain ⟨Φ, hxΦ, heq⟩ := hf x hx
    refine ⟨Φ.source, Φ.open_source.mem_nhds hxΦ, fun a ha b hb h => ?_⟩
    exact Φ.toPartialEquiv.injOn ha hb ((heq ha).symm.trans (h.trans (heq hb)))

/-! ### Products -/

/-- **A product patch.**  A map `ψ`, a local diffeomorphism near `0`, whose points are on the
piece exactly at the non-negative coordinates, gives the side of a patch on which the collar is
not bent. -/
theorem IsRimSide.of_product {U : Set (ℝ × Z)} (hU : IsOpen U) (h0 : ∀ z, ((0 : ℝ), z) ∈ U)
    {ψ : ℝ × Z → PA} (hψ : ∀ p ∈ U, IsLocalDiffeomorphAt (𝓘(ℝ).prod K) J ∞ ψ p)
    (hmem : ∀ p ∈ U, ψ p ∈ range ι ↔ 0 ≤ p.1)
    (hpiece : ∀ p ∈ U, 0 ≤ p.1 → ψ p = ι (q p))
    (hfree : ∀ p ∈ U, p.1 ≤ 0 → β (ψ p) = χ p)
    (hq : ∀ p ∈ U, 0 < p.1 → q p ∉ J.boundary F ∧ IsLocalDiffeomorphAt (𝓘(ℝ).prod K) J ∞ q p)
    (hq0 : ∀ z, q (0, z) ∈ J.boundary F) :
    IsRimSide (J := J) K (univ ×ˢ U) ι β χ (fun p => (p.1, ψ p.2)) q := by
  have hd : ∀ p ∈ univ ×ˢ U, IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓘(ℝ).prod K)) ((𝓡∂ 1).prod J) ∞
      (fun r : EuclideanHalfSpace 1 × (ℝ × Z) => (r.1, ψ r.2)) p :=
    fun p hp => IsLocalDiffeomorphAt.prodMap
      ((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph p.1) (hψ _ hp.2)
  obtain ⟨hop, hinj⟩ := isOpen_image_and_injOn hd
  exact
    { isOpen := isOpen_univ.prod hU
      mem_zero := fun z => ⟨mem_univ _, h0 z⟩
      continuousOn := fun p hp => (hd p hp).contMDiffAt.continuousAt.continuousWithinAt
      injOn := fun z => hinj _ ⟨mem_univ _, h0 z⟩
      isOpen_image := hop
      isLocalDiffeomorphAt := fun p hp _ => hd p hp
      height_eq_zero_iff := fun _ _ => Iff.rfl
      mem_range_iff := fun p hp _ => hmem _ hp.2
      piece := fun p hp _ => hpiece _ hp.2
      free := fun p hp _ hw => ⟨hfree _ hp.2 hw.le, Eventually.of_forall fun _ => rfl⟩
      inner := fun p hp _ hw => by
        refine ⟨(hq _ hp.2 hw).1, (hq _ hp.2 hw).2, ?_⟩
        filter_upwards [((isOpen_univ.prod (hU.inter (isOpen_Ioi.preimage
          continuous_fst))).mem_nhds (show p ∈ univ ×ˢ (U ∩ Prod.fst ⁻¹' Ioi (0 : ℝ)) from
            ⟨mem_univ _, hp.2, hw⟩))] with p' hp'
        exact Prod.ext rfl (hpiece _ hp'.2.1 (le_of_lt hp'.2.2))
      rim := fun z => ⟨hq0 z, by rw [← hpiece _ (h0 z) le_rfl]; exact hfree _ (h0 z) le_rfl⟩ }

/-! ### Corners -/

variable {Y : Type} [TopologicalSpace Y]

/-- The turn of a corner, in the coordinates `(w, (u, y)) ↦ (u', (v', y))`. -/
def turnPair (r : ℝ × (ℝ × Y)) : ℝ × (ℝ × Y) :=
  ((cornerTurn ⟨r.2.1, r.1⟩).re, ((cornerTurn ⟨r.2.1, r.1⟩).im, r.2.2))

/-- The side at a corner: the twist, followed by the map `ψ` of the corner coordinates. -/
def cornerSide (e : Z → ℝ × Y) (ψ : ℝ × (ℝ × Y) → PA) (p : EuclideanHalfSpace 1 × (ℝ × Z)) :
    EuclideanHalfSpace 1 × PA :=
  Prod.map id ψ (cornerTwist Y (Prod.map id (Prod.map id e) p))

/-- The points within `δ` of the corner. -/
def cornerTube (δ : ℝ) (e : Z → ℝ × Y) : Set (EuclideanHalfSpace 1 × (ℝ × Z)) :=
  {p | ‖(⟨(e p.2.2).1, p.2.1⟩ : ℂ)‖ < δ}

variable {EW : Type} [NormedAddCommGroup EW] [NormedSpace ℝ EW] {HW : Type}
  [TopologicalSpace HW] {KY : ModelWithCorners ℝ EW HW} [ChartedSpace HW Y]

/-- The turn is a local diffeomorphism away from the corner. -/
theorem isLocalDiffeomorphAt_turnPair {r : ℝ × (ℝ × Y)} (h : ¬(r.1 = 0 ∧ r.2.1 = 0)) :
    IsLocalDiffeomorphAt (𝓘(ℝ).prod (𝓘(ℝ).prod KY)) (𝓘(ℝ).prod (𝓘(ℝ).prod KY)) ∞ turnPair r := by
  have hd := isLocalDiffeomorphAt_cornerTwist (K := KY) (Y := Y)
    (q := ((halfLineMk 0 : EuclideanHalfSpace 1), r)) fun h' => h h'.2
  refine Manifold.isLocalDiffeomorphAt_of_prodMap_id (R := EuclideanHalfSpace 1)
    (IR := 𝓡∂ 1) (r := halfLineMk 0) (Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq hd ?_)
  have hne : (⟨r.2.1, r.1⟩ : ℂ) ≠ 0 := fun h0 =>
    h ⟨congrArg Complex.im h0, congrArg Complex.re h0⟩
  have hev : ∀ᶠ z : EuclideanHalfSpace 1 × (ℝ × (ℝ × Y)) in 𝓝 (halfLineMk 0, r),
      |halfLineCoord z.1| < ‖(⟨z.2.2.1, z.2.1⟩ : ℂ)‖ := by
    refine (isOpen_lt ((Manifold.continuous_halfLineCoord.comp continuous_fst).abs)
      (continuous_norm.comp (contDiff_complex_mk.continuous.comp
        (continuous_snd.snd.fst.prodMk continuous_snd.fst)))).mem_nhds ?_
    simpa [halfLineCoord_mk_of_nonneg] using norm_pos_iff.2 hne
  filter_upwards [hev] with z hz
  show cornerTwist Y (z.1, (z.2.1, (z.2.2.1, z.2.2.2))) = (z.1, turnPair z.2)
  rw [cornerTwist_apply, twistPlane_of_le hz.le]
  rfl

/-- Above the axis both turned coordinates are positive. -/
theorem turn_pos {p : ℂ} (h : 0 < p.im) : 0 < (cornerTurn p).re ∧ 0 < (cornerTurn p).im := by
  have h0 : ∀ z, twistPlane 0 z = cornerTurn z := fun z =>
    twistPlane_of_le (by rw [abs_zero]; exact norm_nonneg z)
  obtain ⟨h1, h2⟩ := (twistPlane_turn_nonneg_iff (t := 0) (p := p)
    (by rw [abs_zero]; exact norm_nonneg p)).2 h.le
  rw [h0] at h1 h2
  have hinj : ∀ z, cornerTurn z = cornerTurn p → z.im = p.im := fun z hz => by
    have := congrArg (twistPlaneInv 0) (((h0 z).trans hz).trans (h0 p).symm)
    rw [twistPlaneInv_twistPlane, twistPlaneInv_twistPlane] at this
    rw [this]
  refine ⟨h1.lt_of_ne fun he => ?_, h2.lt_of_ne fun he => ?_⟩
  · have := hinj ⟨-(cornerTurn p).im, 0⟩ (by
      rcases h2.eq_or_lt with h' | h'
      · rw [show (⟨-(cornerTurn p).im, 0⟩ : ℂ) = 0 from Complex.ext (by simp [← h']) rfl,
          show cornerTurn p = 0 from Complex.ext he.symm h'.symm]
        exact angleMap_zero _
      · rw [← h0, twistPlane_linear (by simp) (by simp)]
        rw [if_neg (by simp [h'])]
        exact Complex.ext he (neg_neg _))
    simp at this
    linarith
  · have := hinj ⟨(cornerTurn p).re, 0⟩ (by
      rw [← h0, twistPlane_linear (by simp) (by simp), if_pos h1]
      exact Complex.ext rfl he)
    simp at this
    linarith

/-- **A corner.**  The corner coordinates `(u', (v', y))` of the side map into it by `ψ`, the
piece being the quadrant, where `ψ` is `ι ∘ q₀`; below the axis the twisted collar is the free
part. -/
theorem IsRimSide.of_corner {δ : ℝ} {e : Z → ℝ × Y}
    (he : IsLocalDiffeomorph K (𝓘(ℝ).prod KY) ∞ e) (hδ : ∀ z, |(e z).1| < δ)
    {ψ : ℝ × (ℝ × Y) → PA} {q₀ : ℝ × (ℝ × Y) → F}
    (hψ : ∀ r, ‖(⟨r.1, r.2.1⟩ : ℂ)‖ < δ →
      IsLocalDiffeomorphAt (𝓘(ℝ).prod (𝓘(ℝ).prod KY)) J ∞ ψ r)
    (hmem : ∀ r, ‖(⟨r.1, r.2.1⟩ : ℂ)‖ < δ → ψ r ∈ range ι → 0 ≤ r.1 ∧ 0 ≤ r.2.1)
    (hpiece : ∀ r, ‖(⟨r.1, r.2.1⟩ : ℂ)‖ < δ → 0 ≤ r.1 → 0 ≤ r.2.1 → ψ r = ι (q₀ r))
    (hq : ∀ r, ‖(⟨r.1, r.2.1⟩ : ℂ)‖ < δ → 0 < r.1 → 0 < r.2.1 →
      q₀ r ∉ J.boundary F ∧ IsLocalDiffeomorphAt (𝓘(ℝ).prod (𝓘(ℝ).prod KY)) J ∞ q₀ r)
    (hq0 : ∀ r, r.1 = 0 ∨ r.2.1 = 0 → q₀ r ∈ J.boundary F)
    (hfree : ∀ w z, w ≤ 0 → ‖(⟨(e z).1, w⟩ : ℂ)‖ < δ →
      β (ψ (turnPair (w, e z))) = χ (w, z)) :
    IsRimSide (J := J) K (cornerTube δ e) ι β χ (cornerSide e ψ)
      (fun r => q₀ (turnPair (Prod.map id e r))) := by
  have hec : Continuous e := he.isLocalHomeomorph.continuous
  have hDo : IsOpen (cornerTube δ e) := isOpen_lt (continuous_norm.comp
    (contDiff_complex_mk.continuous.comp ((hec.comp continuous_snd.snd).fst.prodMk
      continuous_snd.fst))) continuous_const
  let T : EuclideanHalfSpace 1 × (ℝ × (ℝ × Y)) → EuclideanHalfSpace 1 × (ℝ × (ℝ × Y)) :=
    cornerTwist Y
  have hT : ∀ p ∈ cornerTube δ e, ‖(⟨(T (Prod.map id (Prod.map id e) p)).2.1,
      (T (Prod.map id (Prod.map id e) p)).2.2.1⟩ : ℂ)‖ < δ := fun p hp =>
    lt_of_eq_of_lt (norm_twistPlane _ ⟨(e p.2.2).1, p.2.1⟩) hp
  have he₁ : ∀ r : ℝ × Z, IsLocalDiffeomorphAt (𝓘(ℝ).prod K) (𝓘(ℝ).prod (𝓘(ℝ).prod KY)) ∞
      (Prod.map id e) r := fun r => IsLocalDiffeomorphAt.prodMap
    ((Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph r.1) (he _)
  have he₂ : ∀ p : EuclideanHalfSpace 1 × (ℝ × Z), IsLocalDiffeomorphAt
      ((𝓡∂ 1).prod (𝓘(ℝ).prod K)) ((𝓡∂ 1).prod (𝓘(ℝ).prod (𝓘(ℝ).prod KY))) ∞
      (Prod.map id (Prod.map id e)) p := fun p => IsLocalDiffeomorphAt.prodMap
    ((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph p.1) (he₁ _)
  have hψ₁ : ∀ p ∈ cornerTube δ e, IsLocalDiffeomorphAt
      ((𝓡∂ 1).prod (𝓘(ℝ).prod (𝓘(ℝ).prod KY))) ((𝓡∂ 1).prod J) ∞ (Prod.map id ψ)
      (T (Prod.map id (Prod.map id e) p)) := fun p hp => IsLocalDiffeomorphAt.prodMap
    ((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph _) (hψ _ (hT p hp))
  obtain ⟨hψo, hψi⟩ := isOpen_image_and_injOn
    (f := (Prod.map id ψ : EuclideanHalfSpace 1 × (ℝ × (ℝ × Y)) → EuclideanHalfSpace 1 × PA))
    (U := T '' (Prod.map id (Prod.map id e) '' cornerTube δ e)) (by
      rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact hψ₁ p hp)
  obtain ⟨he₂o, he₂i⟩ := isOpen_image_and_injOn
    (f := (Prod.map id (Prod.map id e) : EuclideanHalfSpace 1 × (ℝ × Z) → _))
    (U := univ) fun p _ => he₂ p
  have hturn : ∀ p : EuclideanHalfSpace 1 × (ℝ × Z), halfLineCoord p.1 = 0 →
      cornerSide e ψ p = (p.1, ψ (turnPair (Prod.map id e p.2))) := fun p h0 => by
    show (p.1, ψ ((fun v : ℂ => (v.re, (v.im, (e p.2.2).2)))
      (twistPlane (halfLineCoord p.1) ⟨(e p.2.2).1, p.2.1⟩))) = _
    rw [twistPlane_of_le (by rw [h0, abs_zero]; exact norm_nonneg _)]
    rfl
  have hnear : ∀ p : EuclideanHalfSpace 1 × (ℝ × Z), halfLineCoord p.1 = 0 → p.2.1 ≠ 0 →
      ∀ᶠ p' in 𝓝 p, cornerSide e ψ p' = (p'.1, ψ (turnPair (Prod.map id e p'.2))) :=
    fun p h0 hw => by
      filter_upwards [(isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst)
        continuous_snd.fst.abs).mem_nhds (show halfLineCoord p.1 < |p.2.1| by
          rw [h0]; exact abs_pos.2 hw)] with p' hp'
      show (p'.1, ψ ((fun v : ℂ => (v.re, (v.im, (e p'.2.2).2)))
        (twistPlane (halfLineCoord p'.1) ⟨(e p'.2.2).1, p'.2.1⟩))) = _
      rw [twistPlane_of_le (by
        rw [abs_of_nonneg (Manifold.halfLineCoord_nonneg _)]
        exact hp'.le.trans (Complex.abs_im_le_norm ⟨(e p'.2.2).1, p'.2.1⟩))]
      rfl
  have hdisc : ∀ p ∈ cornerTube δ e,
      ‖(⟨(turnPair (Prod.map id e p.2)).1, (turnPair (Prod.map id e p.2)).2.1⟩ : ℂ)‖ < δ :=
    fun p hp => lt_of_eq_of_lt
      (norm_angleMap cornerAngle (⟨(e p.2.2).1, p.2.1⟩ : ℂ)) hp
  have hquad : ∀ p : EuclideanHalfSpace 1 × (ℝ × Z),
      (0 ≤ (turnPair (Prod.map id e p.2)).1 ∧ 0 ≤ (turnPair (Prod.map id e p.2)).2.1) ↔
        0 ≤ p.2.1 := fun p => by
    have h := twistPlane_turn_nonneg_iff (t := 0) (p := ⟨(e p.2.2).1, p.2.1⟩)
      (by rw [abs_zero]; exact norm_nonneg _)
    rw [twistPlane_of_le (by rw [abs_zero]; exact norm_nonneg _)] at h
    exact h
  have h0D : ∀ z, ((halfLineMk 0 : EuclideanHalfSpace 1), ((0 : ℝ), z)) ∈ cornerTube δ e :=
    fun z => (show ‖(⟨(e z).1, 0⟩ : ℂ)‖ < δ by
      rw [show (⟨(e z).1, 0⟩ : ℂ) = ((e z).1 : ℂ) from rfl, Complex.norm_real]
      exact hδ z)
  refine ⟨hDo, h0D, fun p hp => ?_, fun z => ?_, fun O hO hOo => ?_, fun p hp hh => ?_,
    fun p _ => Iff.rfl, fun p hp h0 => ?_, fun p hp h0 hw => ?_, fun p hp h0 hw => ?_,
    fun p hp h0 hw => ?_, fun z => ?_⟩
  · exact ((hψ₁ p hp).contMDiffAt.continuousAt.comp
      (f := fun r => T (Prod.map id (Prod.map id e) r))
      (ContinuousAt.comp (g := T) (cornerTwist Y).continuous.continuousAt
        (he₂ p).contMDiffAt.continuousAt)).continuousWithinAt
  · obtain ⟨O₁, hO₁, h₁⟩ := he₂i _ (mem_univ (halfLineMk 0, ((0 : ℝ), z)))
    obtain ⟨O₂, hO₂, h₂⟩ := hψi _ ⟨_, ⟨_, h0D z, rfl⟩, rfl⟩
    refine ⟨O₁ ∩ (fun r => T (Prod.map id (Prod.map id e) r)) ⁻¹' O₂, inter_mem hO₁
      ((ContinuousAt.comp (g := T) (cornerTwist Y).continuous.continuousAt
        (he₂ _).contMDiffAt.continuousAt).preimage_mem_nhds hO₂), fun a ha b hb h => ?_⟩
    exact h₁ ha.1 hb.1 ((cornerTwist Y).injective (h₂ ha.2 hb.2 h))
  · rw [show cornerSide e ψ '' O = Prod.map id ψ '' (T '' (Prod.map id (Prod.map id e) '' O)) by
      simp only [image_image]; rfl]
    exact hψo _ (image_mono (image_mono hO))
      ((cornerTwist Y).isOpenMap _ (he₂o O (subset_univ O) hOo))
  · refine ((he₂ p).comp _ _ (g := T) (isLocalDiffeomorphAt_cornerTwist ?_)).comp _ _
      (g := Prod.map id ψ) (hψ₁ p hp)
    rintro ⟨ht, hw, -⟩
    rcases hh with hh | hh
    · exact hh.ne' ht
    · exact hh.ne hw
  · rw [hturn p h0]
    refine ⟨fun h => (hquad p).1 (hmem _ (hdisc p hp) h), fun h => ?_⟩
    obtain ⟨h1, h2⟩ := (hquad p).2 h
    exact ⟨_, (hpiece _ (hdisc p hp) h1 h2).symm⟩
  · rw [hturn p h0]
    obtain ⟨h1, h2⟩ := (hquad p).2 hw
    exact hpiece _ (hdisc p hp) h1 h2
  · refine ⟨?_, ?_⟩
    · rw [hturn p h0]
      exact hfree _ _ hw.le hp
    · filter_upwards [hnear p h0 hw.ne] with p' hp'
      rw [hp', hturn (halfLineMk 0, p'.2) (halfLineCoord_mk_of_nonneg le_rfl)]
  · obtain ⟨h1, h2⟩ := turn_pos (p := ⟨(e p.2.2).1, p.2.1⟩) hw
    obtain ⟨hb, hd⟩ := hq _ (hdisc p hp) h1 h2
    refine ⟨hb, ((he₁ p.2).comp _ _ (g := turnPair) (isLocalDiffeomorphAt_turnPair
      fun h => hw.ne' h.1)).comp _ _ (g := q₀) hd, ?_⟩
    filter_upwards [hnear p h0 hw.ne', hDo.mem_nhds hp,
      (isOpen_Ioi.preimage continuous_snd.fst).mem_nhds (show p.2.1 ∈ Ioi (0 : ℝ) from hw)]
      with p' hp' hpD hpw
    rw [hp']
    obtain ⟨h1, h2⟩ := (hquad p').2 (le_of_lt hpw)
    exact Prod.ext rfl (hpiece _ (hdisc p' hpD) h1 h2)
  · obtain ⟨h1, h2⟩ := (hquad (halfLineMk 0, ((0 : ℝ), z))).2 le_rfl
    refine ⟨hq0 _ ?_, ?_⟩
    · have hn : |(0 : ℝ)| ≤ ‖(⟨(e z).1, 0⟩ : ℂ)‖ := by rw [abs_zero]; exact norm_nonneg _
      show (cornerTurn ⟨(e z).1, 0⟩).re = 0 ∨ (cornerTurn ⟨(e z).1, 0⟩).im = 0
      rw [← twistPlane_of_le hn, twistPlane_linear hn (by simp)]
      split_ifs
      · exact Or.inr rfl
      · exact Or.inl rfl
    · rw [← hpiece _ (hdisc _ (h0D z)) h1 h2]
      exact hfree 0 z le_rfl (h0D z)

/-! ### Disjoint unions -/

variable {Z' : Type} [TopologicalSpace Z'] [ChartedSpace HY Z'] {χ' : ℝ × Z' → P}
  {q' : ℝ × Z' → F}

/-- A side on a disjoint union. -/
def sumSide {α : Type} (f : EuclideanHalfSpace 1 × (ℝ × Z) → α)
    (g : EuclideanHalfSpace 1 × (ℝ × Z') → α) (p : EuclideanHalfSpace 1 × (ℝ × (Z ⊕ Z'))) : α :=
  Manifold.elimCollar (fun r => f (p.1, r)) (fun r => g (p.1, r)) p.2

/-- The union of a set over `Z` and one over `Z'`. -/
def sumTube (D : Set (EuclideanHalfSpace 1 × (ℝ × Z)))
    (D' : Set (EuclideanHalfSpace 1 × (ℝ × Z'))) :
    Set (EuclideanHalfSpace 1 × (ℝ × (Z ⊕ Z'))) :=
  Prod.map id (Prod.map id Sum.inl) '' D ∪ Prod.map id (Prod.map id Sum.inr) '' D'

/-- **The disjoint union of two patches.** -/
theorem IsRimSide.sum {D : Set (EuclideanHalfSpace 1 × (ℝ × Z))}
    {D' : Set (EuclideanHalfSpace 1 × (ℝ × Z'))}
    {Ξ : EuclideanHalfSpace 1 × (ℝ × Z) → EuclideanHalfSpace 1 × PA}
    {Ξ' : EuclideanHalfSpace 1 × (ℝ × Z') → EuclideanHalfSpace 1 × PA}
    (h : IsRimSide (J := J) K D ι β χ Ξ q) (h' : IsRimSide (J := J) K D' ι β χ' Ξ' q') :
    IsRimSide (J := J) K (sumTube D D') ι β (Manifold.elimCollar χ χ') (sumSide Ξ Ξ')
      (Manifold.elimCollar q q') := by
  set l : EuclideanHalfSpace 1 × (ℝ × Z) → EuclideanHalfSpace 1 × (ℝ × (Z ⊕ Z')) :=
    Prod.map id (Prod.map id Sum.inl) with hl
  set r : EuclideanHalfSpace 1 × (ℝ × Z') → EuclideanHalfSpace 1 × (ℝ × (Z ⊕ Z')) :=
    Prod.map id (Prod.map id Sum.inr) with hr
  have hlo : IsOpenEmbedding l :=
    IsOpenEmbedding.id.prodMap (IsOpenEmbedding.id.prodMap IsOpenEmbedding.inl)
  have hro : IsOpenEmbedding r :=
    IsOpenEmbedding.id.prodMap (IsOpenEmbedding.id.prodMap IsOpenEmbedding.inr)
  have hm : ∀ p ∈ sumTube D D', (∃ a ∈ D, l a = p) ∨ ∃ a ∈ D', r a = p := fun p hp => hp
  have hel : ∀ (a : EuclideanHalfSpace 1 × (ℝ × Z)) {Q : _ → Prop},
      (∀ᶠ b in 𝓝 a, Q (l b)) → ∀ᶠ b in 𝓝 (l a), Q b := fun a Q hQ => by
    rw [← hlo.map_nhds_eq a]; exact hQ
  have her : ∀ (a : EuclideanHalfSpace 1 × (ℝ × Z')) {Q : _ → Prop},
      (∀ᶠ b in 𝓝 a, Q (r b)) → ∀ᶠ b in 𝓝 (r a), Q b := fun a Q hQ => by
    rw [← hro.map_nhds_eq a]; exact hQ
  have hld : ∀ a, IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓘(ℝ).prod K))
      ((𝓡∂ 1).prod (𝓘(ℝ).prod K)) ∞ l a := fun a => IsLocalDiffeomorphAt.prodMap
    ((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph a.1)
    (IsLocalDiffeomorphAt.prodMap ((Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph a.2.1)
      (isLocalDiffeomorphAt_inl a.2.2))
  have hrd : ∀ a, IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓘(ℝ).prod K))
      ((𝓡∂ 1).prod (𝓘(ℝ).prod K)) ∞ r a := fun a => IsLocalDiffeomorphAt.prodMap
    ((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph a.1)
    (IsLocalDiffeomorphAt.prodMap ((Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph a.2.1)
      (isLocalDiffeomorphAt_inr a.2.2))
  refine ⟨(hlo.isOpenMap _ h.isOpen).union (hro.isOpenMap _ h'.isOpen), ?_, fun p hp => ?_,
    ?_, fun O hO hOo => ?_, fun p hp hh => ?_, fun p hp => ?_, fun p hp => ?_,
    fun p hp => ?_, fun p hp h0 hw => ?_, fun p hp h0 hw => ?_, ?_⟩
  · rintro (z | z)
    · exact Or.inl ⟨_, h.mem_zero z, rfl⟩
    · exact Or.inr ⟨_, h'.mem_zero z, rfl⟩
  · rcases hm p hp with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
    · exact ((hlo.continuousAt_iff (g := sumSide Ξ Ξ')).1
        (h.continuousOn.continuousAt (h.isOpen.mem_nhds ha))).continuousWithinAt
    · exact ((hro.continuousAt_iff (g := sumSide Ξ Ξ')).1
        (h'.continuousOn.continuousAt (h'.isOpen.mem_nhds ha))).continuousWithinAt
  · rintro (z | z)
    · obtain ⟨O, hO, hi⟩ := h.injOn z
      refine ⟨l '' O, hlo.isOpenMap.image_mem_nhds hO, ?_⟩
      rintro _ ⟨b, hb, rfl⟩ _ ⟨c, hc, rfl⟩ he
      exact congrArg l (hi hb hc he)
    · obtain ⟨O, hO, hi⟩ := h'.injOn z
      refine ⟨r '' O, hro.isOpenMap.image_mem_nhds hO, ?_⟩
      rintro _ ⟨b, hb, rfl⟩ _ ⟨c, hc, rfl⟩ he
      exact congrArg r (hi hb hc he)
  · have he : sumSide Ξ Ξ' '' O = Ξ '' (D ∩ l ⁻¹' O) ∪ Ξ' '' (D' ∩ r ⁻¹' O) := by
      ext x
      constructor
      · rintro ⟨p, hp, rfl⟩
        rcases hm p (hO hp) with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
        · exact Or.inl ⟨a, ⟨ha, hp⟩, rfl⟩
        · exact Or.inr ⟨a, ⟨ha, hp⟩, rfl⟩
      · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
        · exact ⟨l a, ha.2, rfl⟩
        · exact ⟨r a, ha.2, rfl⟩
    rw [he]
    exact (h.isOpen_image _ inter_subset_left (h.isOpen.inter (hOo.preimage hlo.continuous))).union
      (h'.isOpen_image _ inter_subset_left (h'.isOpen.inter (hOo.preimage hro.continuous)))
  · rcases hm p hp with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
    · exact Manifold.isLocalDiffeomorphAt_of_comp_right (hld a) (h.isLocalDiffeomorphAt a ha hh)
    · exact Manifold.isLocalDiffeomorphAt_of_comp_right (hrd a) (h'.isLocalDiffeomorphAt a ha hh)
  · rcases hm p hp with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
    exacts [h.height_eq_zero_iff a ha, h'.height_eq_zero_iff a ha]
  · rcases hm p hp with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
    exacts [h.mem_range_iff a ha, h'.mem_range_iff a ha]
  · rcases hm p hp with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
    exacts [h.piece a ha, h'.piece a ha]
  · rcases hm p hp with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
    exacts [⟨(h.free a ha h0 hw).1, hel a ((h.free a ha h0 hw).2.mono fun b hb => hb)⟩,
      ⟨(h'.free a ha h0 hw).1, her a ((h'.free a ha h0 hw).2.mono fun b hb => hb)⟩]
  · rcases hm p hp with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
    · obtain ⟨h1, h2, h3⟩ := h.inner a ha h0 hw
      exact ⟨h1, Manifold.isLocalDiffeomorphAt_elimCollar_inl h2, hel a h3⟩
    · obtain ⟨h1, h2, h3⟩ := h'.inner a ha h0 hw
      exact ⟨h1, Manifold.isLocalDiffeomorphAt_elimCollar_inr h2, her a h3⟩
  · rintro (z | z)
    exacts [h.rim z, h'.rim z]

/-! ### Overlaps -/

/-- Two points of a patch over one point of the rim are compatible as soon as a map `σ` between
their neighbourhoods commutes with the two sides: it then commutes with the patch. -/
theorem isRimOverlap_of_eventually {D : Set (EuclideanHalfSpace 1 × (ℝ × Z))}
    {ιA : F → PA} {ιB : F → PB} {β : PA → P} {γ : PB → P}
    {ΞA : EuclideanHalfSpace 1 × (ℝ × Z) → EuclideanHalfSpace 1 × PA}
    {ΞB : EuclideanHalfSpace 1 × (ℝ × Z) → EuclideanHalfSpace 1 × PB}
    (hA : IsRimSide (J := J) K D ιA β χ ΞA q)
    (hB : IsRimSide (J := J) K D ιB γ (fun p => χ (-p.1, p.2)) ΞB q) {σ : Z → Z} {z z' : Z}
    (hσ : ContinuousAt σ z) (hz : σ z = z')
    (hev : ∀ᶠ p in 𝓝 ((halfLineMk 0 : EuclideanHalfSpace 1), ((0 : ℝ), z)),
      ΞA (p.1, (p.2.1, σ p.2.2)) = ΞA p ∧ ΞB (p.1, (p.2.1, σ p.2.2)) = ΞB p) :
    IsRimOverlap χ ΞA ΞB z z' := by
  refine ⟨σ, hσ, hz, ?_⟩
  set z₀ : EuclideanHalfSpace 1 × (ℝ × Z) := (halfLineMk 0, ((0 : ℝ), z)) with hz₀
  have hD : ∀ᶠ p in 𝓝 z₀, p ∈ D ∧ (p.1, (p.2.1, σ p.2.2)) ∈ D := by
    have hc : ContinuousAt (fun p : EuclideanHalfSpace 1 × (ℝ × Z) => (p.1, (p.2.1, σ p.2.2)))
        z₀ := continuous_fst.continuousAt.prodMk (continuous_snd.fst.continuousAt.prodMk
      (ContinuousAt.comp (g := σ) hσ continuous_snd.snd.continuousAt))
    exact Eventually.and (hA.isOpen.mem_nhds (hA.mem_zero z))
      (hc.preimage_mem_nhds (hA.isOpen.mem_nhds (hA.mem_zero (σ z))))
  have hG := hev.and hD
  have hf : ∀ c : ℝ, ∀ᶠ p : EuclideanHalfSpace 1 × (ℝ × Z) in 𝓝 z₀,
      (ΞA (halfLineMk 0, (c * p.2.1, σ p.2.2)) = ΞA (halfLineMk 0, (c * p.2.1, p.2.2)) ∧
        ΞB (halfLineMk 0, (c * p.2.1, σ p.2.2)) = ΞB (halfLineMk 0, (c * p.2.1, p.2.2))) ∧
      (halfLineMk 0, (c * p.2.1, p.2.2)) ∈ D ∧ (halfLineMk 0, (c * p.2.1, σ p.2.2)) ∈ D :=
    fun c => by
      have hc : Continuous fun p : EuclideanHalfSpace 1 × (ℝ × Z) =>
          ((halfLineMk 0 : EuclideanHalfSpace 1), (c * p.2.1, p.2.2)) :=
        continuous_const.prodMk ((continuous_const.mul continuous_snd.fst).prodMk
          continuous_snd.snd)
      have ht : Tendsto (fun p : EuclideanHalfSpace 1 × (ℝ × Z) =>
          ((halfLineMk 0 : EuclideanHalfSpace 1), (c * p.2.1, p.2.2))) (𝓝 z₀) (𝓝 z₀) := by
        have := hc.tendsto z₀
        simpa [hz₀] using this
      exact ht.eventually hG
  filter_upwards [hev, hf 1, hf (-1)] with p hp h1 h2
  refine ⟨?_, hp⟩
  simp only [one_mul] at h1
  simp only [neg_mul, one_mul] at h2
  have hc0 : halfLineCoord (halfLineMk 0 : EuclideanHalfSpace 1) = 0 :=
    halfLineCoord_mk_of_nonneg le_rfl
  rcases lt_trichotomy p.2.1 0 with hs | hs | hs
  · have e1 := (hA.free _ h1.2.2 hc0 hs).1
    have e2 := (hA.free _ h1.2.1 hc0 hs).1
    simp only at e1 e2
    rw [← e1, h1.1.1, e2]
  · have e1 := hA.piece _ h1.2.2 hc0 hs.ge
    have e2 := hA.piece _ h1.2.1 hc0 hs.ge
    have e3 := h1.1.1
    simp only [hs] at e1 e2 e3 ⊢
    rw [show p.2 = ((0 : ℝ), p.2.2) from Prod.ext hs rfl]
    refine ((hA.rim (σ p.2.2)).2.symm.trans ?_).trans (hA.rim p.2.2).2
    rw [← e1, e3, e2]
  · have e1 := (hB.free _ h2.2.2 hc0 (neg_neg_of_pos hs)).1
    have e2 := (hB.free _ h2.2.1 hc0 (neg_neg_of_pos hs)).1
    simp only [neg_neg] at e1 e2
    rw [← e1, h2.1.2, e2]

end BordismPresentation.Signature

end
