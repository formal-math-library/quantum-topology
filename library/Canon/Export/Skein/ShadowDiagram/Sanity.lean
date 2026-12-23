import Canon.Export.Skein.ShadowDiagram
import Canon.Export.Skein.ShadowDiagram.Witnesses.MoebiusCount
import Canon.Lemmas.Export.Skein.BracketWitness.Circles
import Canon.Lemmas.Export.Skein.BracketWitness.EightDiagram
import Canon.Lemmas.Export.Skein.BracketWitness.Turns
import Canon.Lemmas.Export.Skein.FramingDeformation
import Canon.Lemmas.Skein.Fibred.SmoothlyFibred
import Canon.Skein.TwistedBand

/-!
# Tests of regular projections, their diagrams and half twists

* An interval bundle over a surface is vertically fibred; a constant map is not.
* Every regular projection has exactly one diagram and some count of half twists exists for a
  band in general position.
* Flat annuli round unit circles at different heights have a regular projection exactly if no two
  of the circles coincide or touch in the plane and no three pass through one point.
* The flat annulus has count `0`; the annulus with a left-handed full twist has count `-2` and
  no other; the Möbius band with a right-handed half twist has count `1`; the circle in a
  vertical plane has no regular projection.
* A framing has one count only.  Each further right-handed half turn of a band adds `1` to it, and
  the band round the unit circle with `k` such turns has count `k`.  So has a band round the core
  circle of the Möbius strip, where annuli have the odd counts.
* Annuli and Möbius bands, as in the framed links with half-integer framings, are framings.
* In the diagram of the lifted figure eight the corners swept counterclockwise from the upper
  branch to the lower one are marked.
-/

noncomputable section

namespace Export.ShadowDiagramSanity

open scoped Manifold ContDiff Topology
open Set Skein Skein.Fibred Skein.SurfaceDiagram BracketWitness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

omit [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- Vertical coordinates are fibre charts. -/
theorem isVerticalChart_iff {o : Manifold.Orientation I M} {p : M → F}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → M} : IsVerticalChart o p e ψ ↔ IsFibreChart o p e ψ :=
  ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ => ⟨h1, h2, h3, h4, h5, h6, h7⟩,
    fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7⟩⟩

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- Vertically fibred maps are smoothly fibred ones. -/
theorem isVerticallyFibred_iff {o : Manifold.Orientation I M} {p : M → F} :
    IsVerticallyFibred o p ↔ IsSmoothlyFibred o p := by
  simp only [IsVerticallyFibred, IsSmoothlyFibred, IsFibred, isVerticalChart_iff]

omit [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- Regular shadows are shadows regular over the whole surface. -/
theorem hasRegularShadows_iff {o : Manifold.Orientation I M} {p : M → F} {n : ℕ}
    {c : Fin n → ℝ → M} : HasRegularShadows o p c ↔ IsRegularOver o p c univ := by
  simp only [HasRegularShadows, IsRegularOver, isVerticalChart_iff, mem_univ, forall_const]

omit [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- Vertical points are vertical points of band germs. -/
theorem isVerticalPoint_iff {o : Manifold.Orientation I M} {p : M → F} {n : ℕ}
    {g : Fin n → ℝ × ℝ → M} {i : Fin n} {s : ℝ} :
    IsVerticalPoint o p g i s ↔ IsVerticalAt o p g i s := by
  simp only [IsVerticalPoint, IsVerticalAt, isVerticalChart_iff]

/-- The diagram of a link is its shadow diagram. -/
theorem isLinkDiagramOver_iff {o : Manifold.Orientation I M} {p : M → F} {n : ℕ}
    {c : Fin n → ℝ → M} {D : SurfaceDiagram (∅ : Set F)} :
    IsLinkDiagramOver o p c D ↔ IsSmoothlyFibred o p ∧ IsCoreSystem I c ∧
      IsRegularOver o p c univ ∧ IsShadowDiagram o p c D := by
  simp only [IsLinkDiagramOver, IsShadowDiagram, isVerticallyFibred_iff, hasRegularShadows_iff,
    isVerticalChart_iff]

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- A regular band germ counted at once gives a count of half twists of its bands. -/
theorem isFramingHalfTwists_of_isHalfTwistNumber {o : Manifold.Orientation I M} {p : M → F}
    (hp : IsSmoothlyFibred o p) {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b)
    (hreg : IsRegularGerm o p b) {h : ℤ} (hh : IsHalfTwistNumber o p b h) :
    IsFramingHalfTwists o p b h := by
  obtain ⟨V, σ, hV, hσ, rfl⟩ := hh
  exact ⟨isVerticallyFibred_iff.2 hp, fun _ => b, isFramingDeformation_of_isGermFamily
    ⟨fun i => (hb.1 i).comp (contMDiff_iff_contDiff.2 contDiff_snd), fun _ _ => hb.isBandGerm⟩,
    rfl, fun _ _ _ _ => rfl, hasRegularShadows_iff.2 hreg.2.1,
    fun e ψ h i s => hreg.2.2 e ψ (isVerticalChart_iff.1 h) i s, V, σ,
    fun x => (hV x).trans (by rw [isVerticalPoint_iff]),
    fun x hx e ψ h => hσ x hx e ψ (isVerticalChart_iff.1 h), rfl⟩

/-- **An interval bundle over a surface is vertically fibred**, for either orientation. -/
theorem isVerticallyFibred_of_isIBundle [T2Space M] [T2Space F] (hE : Module.finrank ℝ E = 3)
    {p : M → F} {s : F → M} (hps : Manifold.IsIBundleWithZeroSection I (𝓡∂ 2) p s)
    (o : Manifold.Orientation I M) : IsVerticallyFibred o p :=
  isVerticallyFibred_iff.2 (isSmoothlyFibred_of_isIBundleWithZeroSection hE hps o)

/-- A constant map is not vertically fibred. -/
theorem not_isVerticallyFibred_const (y : EuclideanHalfSpace 2) :
    ¬ IsVerticallyFibred spaceOrientation fun _ : Space => y := by
  rintro ⟨h, -⟩
  obtain ⟨e, ψ, ⟨ht, -, -, -, -, hp, -⟩, -⟩ := h 0 BoundarylessManifold.isInteriorPoint
  have h0 := (hp 0).symm.trans (hp !₂[1, 0, 0])
  have h1 := e.symm.injOn (by simp [ht]) (by simp [ht]) h0
  simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h1

/-- **A regular projection has exactly one diagram.** -/
theorem existsUnique_isLinkDiagramOver [T2Space M] [T2Space F] {o : Manifold.Orientation I M}
    {p : M → F} {L : FramedLink I M} {n : ℕ} {b : Fin n → ℝ × ℝ → M}
    (h : IsRegularProjection o p L b) :
    ∃! D, IsLinkDiagramOver o p (fun i t => b i (t, 0)) D := by
  obtain ⟨hp, hb, -, hreg⟩ := h
  rw [isVerticallyFibred_iff] at hp
  rw [hasRegularShadows_iff] at hreg
  have hc := isCoreSystem_of_isBandFamily hb
  obtain ⟨D, hD⟩ := exists_isShadowDiagram hp hc hreg
  exact ⟨D, isLinkDiagramOver_iff.2 ⟨hp, hc, hreg, hD⟩,
    fun D' hD' => (isLinkDiagramOver_iff.1 hD').2.2.2.unique hp hc hreg hD⟩

/-- The flat, twisted and figure-eight bands have regular projections. -/
theorem exists_isRegularProjection :
    (∃ w L, IsRegularProjection spaceOrientation proj L (bands circleCurve radial w)) ∧
    (∃ w L, IsRegularProjection spaceOrientation proj L (bands circleCurve turning w)) ∧
    ∃ w L, IsRegularProjection spaceOrientation proj L (bands eightCurve eightNormal w) := by
  have hp := isVerticallyFibred_iff.2 isSmoothlyFibred_proj
  obtain ⟨w₁, -, h₁, L₁, hL₁⟩ := exists_flatBands
  obtain ⟨w₂, -, h₂, L₂, hL₂⟩ := exists_twistedBands
  obtain ⟨w₃, -, h₃, L₃, hL₃⟩ := exists_eightBands
  exact ⟨⟨w₁, L₁, hp, h₁, hL₁, hasRegularShadows_iff.2 (isRegularOver_circle h₁)⟩,
    ⟨w₂, L₂, hp, h₂, hL₂, hasRegularShadows_iff.2 (isRegularOver_circle h₂)⟩,
    ⟨w₃, L₃, hp, h₃, hL₃, hasRegularShadows_iff.2 (isRegularOver_eight h₃)⟩⟩

/-- **The circle in a vertical plane has no regular projection**: its shadow is not immersed. -/
theorem not_isRegularProjection_vertical (w : ℝ)
    (L : FramedLink 𝓘(ℝ, Space) Space) :
    ¬ IsRegularProjection spaceOrientation proj L (bands verticalCurve
        (fun _ => !₂[0, 1, 0]) w) := by
  rintro ⟨-, -, -, h⟩
  exact h.1 logChart id (isVerticalChart_iff.2 isFibreChart_id) 0 0 (proj_mem_source _)
    (deriv_shadow_vertical _ w)

/-- **Flat annuli round unit circles at different heights** have a regular projection exactly if
no two of the circles coincide or touch in the plane and no three pass through one point. -/
theorem isRegularProjection_circles_iff {n : ℕ} {a : Fin n → Plane} {w : ℝ}
    {L : FramedLink 𝓘(ℝ, Space) Space} (hb : IsBandFamily 𝓘(ℝ, Space) (circleBands a w))
    (hL : (L : Set Space) = bandSet (circleBands a w)) :
    IsRegularProjection spaceOrientation proj L (circleBands a w) ↔
      (∀ i j, i ≠ j → a i ≠ a j ∧ dist (a i) (a j) ≠ 2) ∧
        ∀ i j k, i ≠ j → j ≠ k → i ≠ k → ∀ x, dist x (a i) = 1 → dist x (a j) = 1 →
          dist x (a k) ≠ 1 := by
  rw [IsRegularProjection, hasRegularShadows_iff, isRegularOver_circles_iff hb]
  exact ⟨fun h => h.2.2.2, fun h => ⟨isVerticallyFibred_iff.2 isSmoothlyFibred_proj, hb, hL, h⟩⟩

/-- Circles that touch in the plane have no regular projection. -/
theorem not_isRegularProjection_touching (w : ℝ) (L : FramedLink 𝓘(ℝ, Space) Space) :
    ¬ IsRegularProjection spaceOrientation proj L (circleBands ![0, !₂[2, 0]] w) := fun h =>
  (((isRegularProjection_circles_iff h.2.1 h.2.2.1).1 h).1 0 1 (by decide)).2 <| by
    rw [dist_eq_iff two_pos.le]
    norm_num

/-- Three circles through the origin, each two of them transverse, have no regular projection. -/
theorem not_isRegularProjection_concurrent (w : ℝ) (L : FramedLink 𝓘(ℝ, Space) Space) :
    ¬ IsRegularProjection spaceOrientation proj L
      (circleBands ![!₂[1, 0], !₂[0, 1], !₂[3 / 5, 4 / 5]] w) := fun h => by
  refine ((isRegularProjection_circles_iff h.2.1 h.2.2.1).1 h).2 0 1 2 (by decide) (by decide)
    (by decide) 0 ?_ ?_ ?_ <;>
  · rw [dist_eq_iff zero_le_one]
    simp <;> norm_num

/-- The flat annulus has no half twist. -/
theorem isFramingHalfTwists_flat {w : ℝ} (hw : 0 < w)
    (hb : IsBandFamily 𝓘(ℝ, Space) (bands circleCurve radial w)) :
    IsFramingHalfTwists spaceOrientation proj (bands circleCurve radial w) 0 :=
  isFramingHalfTwists_of_isHalfTwistNumber isSmoothlyFibred_proj hb (flat_germ hw hb).1
    (flat_germ hw hb).2

/-- **A left-handed full twist counts `-2`.** -/
theorem isFramingHalfTwists_twisted {w : ℝ} (hw : 0 < w)
    (hb : IsBandFamily 𝓘(ℝ, Space) (bands circleCurve turning w)) :
    IsFramingHalfTwists spaceOrientation proj (bands circleCurve turning w) (-2) :=
  isFramingHalfTwists_of_isHalfTwistNumber isSmoothlyFibred_proj hb (twisted_germ hw hb).1
    (twisted_germ hw hb).2

/-- **No deformation that keeps the core removes the twist.** -/
theorem eq_neg_two_of_twisted [T2Space (EuclideanHalfSpace 2)] {w : ℝ} (hw : 0 < w)
    (hb : IsBandFamily 𝓘(ℝ, Space) (bands circleCurve turning w)) {h : ℤ}
    (hh : IsFramingHalfTwists spaceOrientation proj (bands circleCurve turning w) h) : h = -2 := by
  obtain ⟨-, G, hG, h0, hfix, -, hs, V, σ, hV, hσ, hsum⟩ := hh
  exact deformation_eq (fun θ => (norm_shadowL_le θ).1) (twisted_germ hw hb)
    (hG.isGermFamily (by rw [h0]; exact hb.2.1)) h0 hfix
    (fun e ψ h i s => hs e ψ (isVerticalChart_iff.2 h) i s)
    ⟨V, σ, fun x => (hV x).trans (by rw [isVerticalPoint_iff]),
      fun x hx e ψ h => hσ x hx e ψ (isVerticalChart_iff.2 h), hsum⟩

/-- The twisted annulus is not framed parallel to the surface. -/
theorem not_isFramingHalfTwists_twisted_zero [T2Space (EuclideanHalfSpace 2)] {w : ℝ}
    (hw : 0 < w) (hb : IsBandFamily 𝓘(ℝ, Space) (bands circleCurve turning w)) :
    ¬ IsFramingHalfTwists spaceOrientation proj (bands circleCurve turning w) 0 := fun h =>
  absurd (eq_neg_two_of_twisted hw hb h) (by norm_num)

/-- **A Möbius band with a right-handed half twist counts `1`.** -/
theorem isFramingHalfTwists_moebius {w : ℝ} (hw : 0 < w) :
    (∀ i s t, bands circleCurve halfTurning w i (s + 1, t) =
        bands circleCurve halfTurning w i (s, -t)) ∧
      IsFramingHalfTwists spaceOrientation proj (bands circleCurve halfTurning w) 1 := by
  obtain ⟨hs, V, σ, hV, hσ, hsum⟩ := moebius_count hw
  refine ⟨moebius_flip w, isVerticallyFibred_iff.2 isSmoothlyFibred_proj,
    fun _ => bands circleCurve halfTurning w,
    ⟨fun i => (contMDiff_moebius w i).comp (contMDiff_iff_contDiff.2 contDiff_snd),
      fun _ _ => ⟨isCoreSystem_moebius w, injective_mfderiv_moebius hw,
        fun i => Or.inr (moebius_flip w i)⟩⟩,
    rfl, fun _ _ _ _ => rfl, hasRegularShadows_iff.2 (isRegularOver_moebius w),
    fun e ψ h => hs e ψ (isVerticalChart_iff.1 h), V, σ,
    fun x => (hV x).trans (by rw [isVerticalPoint_iff]),
    fun x hx e ψ h => hσ x hx e ψ (isVerticalChart_iff.1 h), hsum⟩

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- **The number of half twists does not depend on the deformation**, for any surface, whether it is
orientable or not. -/
theorem eq_of_isFramingHalfTwists {o : Manifold.Orientation I M} {p : M → F} {n : ℕ}
    {b : Fin n → ℝ × ℝ → M} {h h' : ℤ} (hh : IsFramingHalfTwists o p b h)
    (hh' : IsFramingHalfTwists o p b h') : h = h' :=
  hh.unique hh'

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- **A further right-handed half turn of a band adds `1`**, so that a full turn adds `2`.  The band
`i` lies in oriented coordinates `B i` round its core, and is turned `k i` further half times. -/
theorem eq_add_of_turns {o : Manifold.Orientation I M} {p : M → F} {n : ℕ}
    {B : Fin n → Space → M} (hB : IsTube o B) {θ : Fin n → ℝ → ℝ} (hθ : ∀ i, ContDiff ℝ ∞ (θ i))
    {m k : Fin n → ℤ} (hm : ∀ i s, θ i (s + 1) = θ i s + m i * Real.pi) {h h' : ℤ}
    (hh : IsFramingHalfTwists o p (fun i q =>
      B i !₂[q.1, q.2 * Real.cos (θ i q.1), q.2 * Real.sin (θ i q.1)]) h)
    (hh' : IsFramingHalfTwists o p (fun i q =>
      B i !₂[q.1, q.2 * Real.cos (θ i q.1 + k i * Real.pi * q.1),
        q.2 * Real.sin (θ i q.1 + k i * Real.pi * q.1)]) h') :
    h' = h + ∑ i, k i := by
  have h1 := IsFramingHalfTwists.eq_add (θ := fun i s => θ i s + k i * Real.pi * s)
    (k := fun i => m i + k i) hB (fun i => (hθ i).add (by fun_prop)) hθ
    (fun i s => by rw [hm]; push_cast; ring) hm hh' hh
  simpa using h1

/-- **The band round the unit circle that makes `k` right-handed half turns has count `k`.**  It is
an annulus for even `k` and a Möbius band for odd `k`. -/
theorem isFramingHalfTwists_turns (k : ℤ) :
    IsFramingHalfTwists spaceOrientation proj (fun (_ : Fin 1) q =>
      (!₂[(1 + q.2 * Real.cos (k * Real.pi * q.1)) * Real.cos (2 * Real.pi * q.1),
        (1 + q.2 * Real.cos (k * Real.pi * q.1)) * Real.sin (2 * Real.pi * q.1),
        -(q.2 * Real.sin (k * Real.pi * q.1))] : Space)) k :=
  isFramingHalfTwists_circleTube k

/-- **Over a one-sided curve annuli have odd counts.**  In the twisted thickening of the Möbius
strip, the core circle of the strip has a band with count `k` for every `k`: an annulus if `k` is
odd and a Möbius band if `k` is even. -/
theorem exists_isFramingHalfTwists_moebiusStrip :
    letI := Manifold.halfPlaneCharts Manifold.MoebiusStrip
    ∃ o : Manifold.Orientation (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 1)) Manifold.MoebiusStrip.Thickening,
      ∀ k : ℤ, ∃ b : Fin 1 → ℝ × ℝ → Manifold.MoebiusStrip.Thickening,
        (∀ s, b 0 (s, 0) = .zero (.coreLoop (2 * Real.pi * s))) ∧
        (∀ s t, b 0 (s + 1, t) = b 0 (s, if Even k then -t else t)) ∧
        IsFramingHalfTwists o Manifold.MoebiusStrip.thickeningCore.proj b k := by
  obtain ⟨o, ho⟩ := Manifold.MoebiusStrip.isFramingHalfTwists_coreTube
  refine ⟨o, fun k => ⟨_, fun s => ?_, Manifold.MoebiusStrip.tubeBand_coreTube_add_one k, ho k⟩⟩
  simpa [tubeBand] using Manifold.MoebiusStrip.coreTube_axis_eq_zero s

/-- **Annuli and Möbius bands are framings**: the bands of a link with half-integer framings,
read with period `1`, form a deformation of framings that stands still. -/
theorem isFramingDeformation_of_isTwistedBandFamily [T2Space M] {n : ℕ}
    {b : Fin n → ℝ × ℝ → M} (hb : IsTwistedBandFamily I b) :
    IsFramingDeformation I fun _ i q => b i (2 * Real.pi * q.1, q.2) := by
  obtain ⟨hsm, hper, himm, hinj, hint⟩ := hb
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hsc : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (bandScale (2 * Real.pi) 1) :=
    (bandScale (2 * Real.pi) 1).contDiff.contMDiff
  have hb' : ∀ i, (fun q : ℝ × ℝ => b i (2 * Real.pi * q.1, q.2)) =
      b i ∘ bandScale (2 * Real.pi) 1 := fun i => funext fun q => by simp [bandScale_apply]
  have hsm' : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun q : ℝ × ℝ =>
      b i (2 * Real.pi * q.1, q.2) := fun i => hb' i ▸ (hsm i).comp hsc
  have himm' : ∀ i s, Function.Injective
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun q : ℝ × ℝ => b i (2 * Real.pi * q.1, q.2)) (s, 0)) := by
    intro i s x y hxy
    rw [hb' i, mfderiv_comp _ ((hsm i).mdifferentiable (by simp) _)
      (hsc.mdifferentiable (by simp) _), mfderiv_eq_fderiv,
      (bandScale (2 * Real.pi) 1).fderiv] at hxy
    exact bandScale_injective Real.two_pi_pos.ne' one_ne_zero
      (himm i _ _ (by simp) hxy)
  have hflip : ∀ i, (∀ s t, b i (2 * Real.pi * (s + 1), t) = b i (2 * Real.pi * s, t)) ∨
      ∀ s t, b i (2 * Real.pi * (s + 1), t) = b i (2 * Real.pi * s, -t) := fun i =>
    (hper i).imp (fun h s t => by rw [mul_add, mul_one, h]) fun h s t => by
      rw [mul_add, mul_one, h]
  have hper0 : ∀ i, Function.Periodic (fun s => b i (2 * Real.pi * s, (0 : ℝ))) 1 := fun i s =>
    (hflip i).elim (fun h => h s 0) fun h => by simpa using h s 0
  have hline : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun s : ℝ => ((s, 0) : ℝ × ℝ) :=
    (contDiff_id.prodMk contDiff_const).contMDiff
  refine ⟨fun i => (hsm' i).comp (contMDiff_iff_contDiff.2 contDiff_snd), fun _ _ =>
    ⟨⟨fun i => (hsm' i).comp hline, fun i s => hper0 i s, fun i s => ?_, fun i j s s' h => ?_,
      fun i s => hint i _ 0 h0⟩, himm', hflip⟩⟩
  · intro x y hxy
    have hd : HasFDerivAt (fun s : ℝ => ((s, 0) : ℝ × ℝ))
        ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ)) s :=
      (hasFDerivAt_id s).prodMk (hasFDerivAt_const (0 : ℝ) s)
    have hxy' : mfderiv 𝓘(ℝ, ℝ) I
        ((fun q : ℝ × ℝ => b i (2 * Real.pi * q.1, q.2)) ∘ fun s : ℝ => ((s, 0) : ℝ × ℝ)) s x =
        mfderiv 𝓘(ℝ, ℝ) I
          ((fun q : ℝ × ℝ => b i (2 * Real.pi * q.1, q.2)) ∘ fun s : ℝ => ((s, 0) : ℝ × ℝ)) s y :=
      hxy
    rw [mfderiv_comp s ((hsm' i).mdifferentiable (by simp) _) (hline.mdifferentiable (by simp) s),
      mfderiv_eq_fderiv, hd.fderiv] at hxy'
    exact congrArg Prod.fst (himm' i s hxy')
  · have hred : ∀ i r, b i (2 * Real.pi * r, (0 : ℝ)) = b i (2 * Real.pi * Int.fract r, 0) :=
      fun i r => by
        have h1 : b i (2 * Real.pi * (r - ⌊r⌋ * 1), (0 : ℝ)) = b i (2 * Real.pi * r, 0) :=
          ((hper0 i).int_mul ⌊r⌋).sub_eq r
        rw [mul_one] at h1
        exact h1.symm
    have hmem : ∀ (i : Fin n) (r : ℝ), (i, 2 * Real.pi * Int.fract r, (0 : ℝ)) ∈
        {x : Fin n × ℝ × ℝ | x.2.1 ∈ Ico 0 (2 * Real.pi) ∧ x.2.2 ∈ Icc (-1 : ℝ) 1} := fun i r =>
      ⟨⟨mul_nonneg Real.two_pi_pos.le (Int.fract_nonneg r),
        mul_lt_of_lt_one_right Real.two_pi_pos (Int.fract_lt_one r)⟩, h0⟩
    have he := hinj (hmem i s) (hmem j s') (((hred i s).symm.trans h).trans (hred j s'))
    simp only [Prod.mk.injEq, and_true, mul_eq_mul_left_iff, Real.two_pi_pos.ne', or_false] at he
    exact ⟨he.1, ⌊s'⌋ - ⌊s⌋, by
      have := he.2
      simp only [Int.fract] at this
      push_cast
      linarith⟩

/-- The diagram of a round circle is determined. -/
theorem eq_of_circle [T2Space (EuclideanHalfSpace 2)] {w : ℝ}
    (hb : IsBandFamily 𝓘(ℝ, Space) (bands circleCurve radial w))
    {D D' : SurfaceDiagram (∅ : Set (EuclideanHalfSpace 2))}
    (hD : IsLinkDiagramOver spaceOrientation proj
        (fun i t => bands circleCurve radial w i (t, 0)) D)
    (hD' : IsLinkDiagramOver spaceOrientation proj
        (fun i t => bands circleCurve radial w i (t, 0)) D') :
    D = D' :=
  (isLinkDiagramOver_iff.1 hD).2.2.2.unique isSmoothlyFibred_proj
    (isCoreSystem_of_isBandFamily hb) (isRegularOver_circle hb)
    (isLinkDiagramOver_iff.1 hD').2.2.2

/-- **The marked corners of the figure eight**: there is a diagram, and at the node it marks the
corners swept counterclockwise from the upper branch to the lower one, the first and third
quadrants of coordinates in which the figure is the pair of axes. -/
theorem exists_diagram_eight_mark [T2Space (EuclideanHalfSpace 2)] {w : ℝ}
    (hb : IsBandFamily 𝓘(ℝ, Space) (bands eightCurve eightNormal w)) :
    ∃ D, IsLinkDiagramOver spaceOrientation proj
        (fun i t => bands eightCurve eightNormal w i (t, 0)) D ∧
      D.mark node = ((fun q => 0 < crossChart q 0 * crossChart q 1 :
        EuclideanHalfSpace 2 → Prop) : Filter.Germ (𝓝 node) Prop) := by
  obtain ⟨D, hD⟩ := exists_isShadowDiagram isSmoothlyFibred_proj
    (isCoreSystem_of_isBandFamily hb) (isRegularOver_eight hb)
  exact ⟨D, isLinkDiagramOver_iff.2 ⟨isSmoothlyFibred_proj, isCoreSystem_of_isBandFamily hb,
    isRegularOver_eight hb, hD⟩, eight_mark hb hD⟩

/-- Every diagram of the figure eight has these marked corners. -/
theorem diagram_eight_mark [T2Space (EuclideanHalfSpace 2)] {w : ℝ}
    (hb : IsBandFamily 𝓘(ℝ, Space) (bands eightCurve eightNormal w))
    {D : SurfaceDiagram (∅ : Set (EuclideanHalfSpace 2))}
    (hD : IsLinkDiagramOver spaceOrientation proj
      (fun i t => bands eightCurve eightNormal w i (t, 0)) D) :
    D.mark node = ((fun q => 0 < crossChart q 0 * crossChart q 1 :
      EuclideanHalfSpace 2 → Prop) : Filter.Germ (𝓝 node) Prop) :=
  eight_mark hb (isLinkDiagramOver_iff.1 hD).2.2.2

end Export.ShadowDiagramSanity

end
