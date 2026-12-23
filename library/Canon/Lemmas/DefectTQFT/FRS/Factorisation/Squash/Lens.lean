/-
Ball coordinates on the lens over a part of the flat disc.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CapQuotient.Changes
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Squash.Disc
import Canon.Lemmas.Manifold.OpenGluing

/-!
# The lens over a part of the disc

Let `G` embed a horizontal part `P` of the flat disc in a surface and let a regular equation `h`
of the boundary be `κ` times `1 - x² - z²` there.  Then the lens `t² ≤ h` over the part is the
part of the unit ball over `P`, by `(x, y, z) ↦ (G (x, z), y √κ)`.

## Main definitions

* `DefectTQFT.FlatDisc.IsLensChart h G κ J`: the hypotheses, the part being `z ∈ J`.
* `DefectTQFT.FlatDisc.lensPoint`, `DefectTQFT.FlatDisc.lensCoord`: the coordinates, both ways.

## Main results

* `DefectTQFT.FlatDisc.IsLensChart.lensCoord_spec`,
  `DefectTQFT.FlatDisc.IsLensChart.lensPoint_spec`:
  they are inverse to each other.
* `DefectTQFT.FlatDisc.IsLensChart.isLocalDiffeomorphAt_lensPoint`,
  `DefectTQFT.FlatDisc.IsLensChart.isLocalDiffeomorphAt_lensCoord`: they are smooth inside.
-/

open Set Filter Function TopologicalSpace
open scoped Manifold ContDiff Topology

noncomputable section

namespace DefectTQFT.FlatDisc

/-- The part of the disc at the heights `J`. -/
def heightPart (J : Set ℝ) : Set Carrier :=
  {x | (flatCoord x).2 ∈ J}

/-- The closed ball at the heights `J`. -/
def ballPart (J : Set ℝ) : Set (ℝ × ℝ × ℝ) :=
  {q | q.1 ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2 ≤ 1 ∧ q.2.2 ∈ J}

/-- The open ball at the heights `J`. -/
def openBallPart (J : Set ℝ) : Set (ℝ × ℝ × ℝ) :=
  {q | q.1 ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2 < 1 ∧ q.2.2 ∈ J}

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- The map `G` embeds the part of the disc at the heights `J`, and `h` is `κ` times the equation
of the circle there. -/
structure IsLensChart (h : S → ℝ) (G : Carrier → S) (κ : Carrier → ℝ) (J : Set ℝ) : Prop where
  isOpen : IsOpen J
  isLocalDiffeomorphAt : ∀ x ∈ heightPart J, IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ G x
  injOn : InjOn G (heightPart J)
  contMDiffOn : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ κ (heightPart J)
  height : ∀ x ∈ heightPart J, 0 < κ x ∧ h (G x) = κ x * flatHeight x

/-- The point of the lens with the ball coordinates `q`. -/
def lensPoint (G : Carrier → S) (κ : Carrier → ℝ) (q : ℝ × ℝ × ℝ) : S × ℝ :=
  (G (flatPt (q.1, q.2.2)), q.2.1 * Real.sqrt (κ (flatPt (q.1, q.2.2))))

/-- The ball coordinates of a point of the lens. -/
def lensCoord (G : Carrier → S) (κ : Carrier → ℝ) (J : Set ℝ) (w : S × ℝ) : ℝ × ℝ × ℝ :=
  let x := invFunOn G (heightPart J) w.1
  ((flatCoord x).1, w.2 / Real.sqrt (κ x), (flatCoord x).2)

/-- The lens over the part. -/
def lensRegion (h : S → ℝ) (G : Carrier → S) (J : Set ℝ) : Set (S × ℝ) :=
  {w | w.1 ∈ G '' heightPart J ∧ w.2 ^ 2 ≤ h w.1}

/-- The inside of the lens. -/
def openLensRegion (h : S → ℝ) (G : Carrier → S) (J : Set ℝ) : Set (S × ℝ) :=
  {w | w.1 ∈ G '' heightPart J ∧ w.2 ^ 2 < h w.1}

theorem mem_disc_of_mem_ballPart {J : Set ℝ} {q : ℝ × ℝ × ℝ} (hq : q ∈ ballPart J) :
    (q.1, q.2.2) ∈ disc := by
  show q.1 ^ 2 + q.2.2 ^ 2 ≤ 1
  linarith [hq.1, sq_nonneg q.2.1]

namespace IsLensChart

variable {h : S → ℝ} {G : Carrier → S} {κ : Carrier → ℝ} {J : Set ℝ}
  (hL : IsLensChart h G κ J)

include hL

theorem isOpen_heightPart : IsOpen (heightPart J) :=
  hL.isOpen.preimage (continuous_snd.comp contMDiff_flatCoord.continuous)

omit hL in
theorem flatPt_mem_heightPart {q : ℝ × ℝ × ℝ} (hq : q ∈ ballPart J) :
    flatPt (q.1, q.2.2) ∈ heightPart J := by
  show (flatCoord (flatPt (q.1, q.2.2))).2 ∈ J
  rw [flatCoord_flatPt (mem_disc_of_mem_ballPart hq)]
  exact hq.2

/-- The height of a lens point in ball coordinates. -/
theorem height_lensPoint {q : ℝ × ℝ × ℝ} (hq : q ∈ ballPart J) :
    h (lensPoint G κ q).1 - (lensPoint G κ q).2 ^ 2 =
      κ (flatPt (q.1, q.2.2)) * (1 - (q.1 ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2)) := by
  obtain ⟨hpos, hh⟩ := hL.height _ (flatPt_mem_heightPart hq)
  show h (G _) - (q.2.1 * Real.sqrt _) ^ 2 = _
  rw [hh, flatHeight, flatCoord_flatPt (mem_disc_of_mem_ballPart hq), mul_pow,
    Real.sq_sqrt hpos.le]
  ring

/-- **Lens points are in the lens, and their coordinates are the given ones.** -/
theorem lensPoint_spec {q : ℝ × ℝ × ℝ} (hq : q ∈ ballPart J) :
    lensPoint G κ q ∈ lensRegion h G J ∧ lensCoord G κ J (lensPoint G κ q) = q := by
  have hx := flatPt_mem_heightPart hq
  have hpos := (hL.height _ hx).1
  refine ⟨⟨mem_image_of_mem G hx, ?_⟩, ?_⟩
  · have := hL.height_lensPoint hq
    nlinarith [hq.1]
  · simp only [lensCoord, lensPoint]
    rw [hL.injOn.leftInvOn_invFunOn hx, flatCoord_flatPt (mem_disc_of_mem_ballPart hq),
      mul_div_cancel_right₀ _ (Real.sqrt_pos.2 hpos).ne']

/-- A point of the lens lies on the sphere exactly when it lies on `t² = h`. -/
theorem lensPoint_eq_iff {q : ℝ × ℝ × ℝ} (hq : q ∈ ballPart J) :
    (lensPoint G κ q).2 ^ 2 = h (lensPoint G κ q).1 ↔ q.1 ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2 = 1 := by
  have hpos := (hL.height _ (flatPt_mem_heightPart hq)).1
  have := hL.height_lensPoint hq
  constructor <;> intro e
  · rw [← e, sub_self] at this
    linarith [(mul_eq_zero.1 this.symm).resolve_left hpos.ne']
  · rw [e, sub_self, mul_zero] at this
    linarith

/-- On the sphere the fibre coordinate is the root of the equation, with the sign of `y`. -/
theorem lensPoint_sphere {q : ℝ × ℝ × ℝ} (hq : q ∈ ballPart J)
    (hs : q.1 ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2 = 1) :
    lensPoint G κ q =
      (G (flatPt (q.1, q.2.2)), Real.sign q.2.1 * Real.sqrt (h (G (flatPt (q.1, q.2.2))))) := by
  obtain ⟨hpos, hh⟩ := hL.height _ (flatPt_mem_heightPart hq)
  refine Prod.ext rfl ?_
  rw [hh, flatHeight, flatCoord_flatPt (mem_disc_of_mem_ballPart hq),
    show 1 - q.1 ^ 2 - q.2.2 ^ 2 = q.2.1 ^ 2 by linarith, Real.sqrt_mul hpos.le,
    Real.sqrt_sq_eq_abs]
  show q.2.1 * _ = _
  rcases lt_trichotomy q.2.1 0 with hy | hy | hy
  · rw [Real.sign_of_neg hy, abs_of_neg hy]
    ring
  · simp [hy]
  · rw [Real.sign_of_pos hy, abs_of_pos hy]
    ring

/-- Lens points inside. -/
theorem lensPoint_mem_open {q : ℝ × ℝ × ℝ} (hq : q ∈ openBallPart J) :
    lensPoint G κ q ∈ openLensRegion h G J := by
  have hq' : q ∈ ballPart J := ⟨hq.1.le, hq.2⟩
  exact ⟨(hL.lensPoint_spec hq').1.1, lt_of_le_of_ne (hL.lensPoint_spec hq').1.2
    fun e => hq.1.ne ((hL.lensPoint_eq_iff hq').1 e)⟩

/-- **Every point of the lens is the lens point of its coordinates.** -/
theorem lensCoord_spec {w : S × ℝ} (hw : w ∈ lensRegion h G J) :
    lensCoord G κ J w ∈ ballPart J ∧ lensPoint G κ (lensCoord G κ J w) = w := by
  obtain ⟨⟨x, hx, hxw⟩, ht⟩ := hw
  obtain ⟨hpos, hh⟩ := hL.height x hx
  have he : lensCoord G κ J w = ((flatCoord x).1, w.2 / Real.sqrt (κ x), (flatCoord x).2) := by
    simp only [lensCoord]
    rw [← hxw, hL.injOn.leftInvOn_invFunOn hx]
  refine ⟨?_, ?_⟩
  · rw [he]
    refine ⟨?_, hx⟩
    show (flatCoord x).1 ^ 2 + (w.2 / Real.sqrt (κ x)) ^ 2 + (flatCoord x).2 ^ 2 ≤ 1
    rw [← hxw, hh, flatHeight] at ht
    rw [div_pow, Real.sq_sqrt hpos.le]
    have : w.2 ^ 2 / κ x ≤ 1 - (flatCoord x).1 ^ 2 - (flatCoord x).2 ^ 2 :=
      (div_le_iff₀' hpos).2 ht
    linarith
  · rw [he]
    simp only [lensPoint, Prod.mk.eta, flatPt_flatCoord,
      div_mul_cancel₀ _ (Real.sqrt_pos.2 hpos).ne', hxw]

/-- Coordinates of points inside. -/
theorem lensCoord_mem_open {w : S × ℝ} (hw : w ∈ openLensRegion h G J) :
    lensCoord G κ J w ∈ openBallPart J := by
  obtain ⟨h1, h2⟩ := hL.lensCoord_spec ⟨hw.1, hw.2.le⟩
  refine ⟨lt_of_le_of_ne h1.1 fun e => hw.2.ne ?_, h1.2⟩
  have := (hL.lensPoint_eq_iff h1).2 e
  rwa [h2] at this

theorem isOpen_image : IsOpen (G '' heightPart J) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hx, rfl⟩
  filter_upwards [Manifold.OpenGluing.eventually_invFunOn_eq_localInverse
    (U := ⟨_, hL.isOpen_heightPart⟩) hL.injOn hx (hL.isLocalDiffeomorphAt x hx)] with y hy
  exact hy.1

theorem contMDiffAt_invFunOn {s : S} (hs : s ∈ G '' heightPart J) :
    ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ (invFunOn G (heightPart J)) s := by
  obtain ⟨x, hx, rfl⟩ := hs
  refine (hL.isLocalDiffeomorphAt x hx).localInverse_contMDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [Manifold.OpenGluing.eventually_invFunOn_eq_localInverse
    (U := ⟨_, hL.isOpen_heightPart⟩) hL.injOn hx (hL.isLocalDiffeomorphAt x hx)] with y hy
  exact hy.2

/-- **The coordinates are smooth on the open set over the part.** -/
theorem contMDiffAt_lensCoord {w : S × ℝ} (hw : w.1 ∈ G '' heightPart J) :
    ContMDiffAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (lensCoord G κ J) w := by
  have hi := (hL.contMDiffAt_invFunOn hw).comp w
    (contMDiffAt_fst (I := 𝓡∂ 2) (J := 𝓘(ℝ, ℝ)) (N := ℝ))
  have hmem : invFunOn G (heightPart J) w.1 ∈ heightPart J := invFunOn_mem hw
  have hk := (hL.contMDiffOn.contMDiffAt (hL.isOpen_heightPart.mem_nhds hmem)).comp w hi
  have hc := (contMDiff_flatCoord _).comp w hi
  have hd : ContMDiffAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun w : S × ℝ => w.2 / Real.sqrt (κ (invFunOn G (heightPart J) w.1))) w :=
    contMDiffAt_snd.div₀ ((Real.contDiffAt_sqrt (hL.height _ hmem).1.ne').contMDiffAt.comp w hk)
      (Real.sqrt_pos.2 (hL.height _ hmem).1).ne'
  exact (((contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).contMDiff _).comp w hc).prodMk_space
    (hd.prodMk_space (((contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).contMDiff _).comp w hc))

/-- The lens points are smooth inside. -/
theorem contMDiffAt_lensPoint {q : ℝ × ℝ × ℝ} (hq : q ∈ openBallPart J) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (lensPoint G κ) q := by
  have hlt : q.1 ^ 2 + q.2.2 ^ 2 < 1 := by linarith [hq.1, sq_nonneg q.2.1]
  have hP : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 2) ∞ (fun q => flatPt (q.1, q.2.2)) q := by
    refine (contMDiffOn_flatPt.contMDiffAt ?_).comp q
      (show ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => (q.1, q.2.2) by fun_prop).contMDiff.contMDiffAt
    exact mem_of_superset ((isOpen_lt (by fun_prop) continuous_const).mem_nhds
      (show (q.1, q.2.2) ∈ {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 1} from hlt))
      fun p hp => le_of_lt (a := p.1 ^ 2 + p.2 ^ 2) hp
  have hmem := flatPt_mem_heightPart (J := J) (q := q) ⟨hq.1.le, hq.2⟩
  refine ((hL.isLocalDiffeomorphAt _ hmem).contMDiffAt.comp q hP).prodMk ?_
  exact ((show ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => q.2.1 by fun_prop).contMDiff.contMDiffAt).mul
    ((Real.contDiffAt_sqrt (hL.height _ hmem).1.ne').contMDiffAt.comp q
      ((hL.contMDiffOn.contMDiffAt (hL.isOpen_heightPart.mem_nhds hmem)).comp q hP))

omit hL in
theorem isOpen_openBallPart (hJ : IsOpen J) : IsOpen (openBallPart J) :=
  (isOpen_lt (f := fun q : ℝ × ℝ × ℝ => q.1 ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2) (by fun_prop)
    continuous_const).inter
    (hJ.preimage (show Continuous fun q : ℝ × ℝ × ℝ => q.2.2 by fun_prop))

theorem isOpen_openLensRegion (hh : Continuous h) : IsOpen (openLensRegion h G J) :=
  (hL.isOpen_image.preimage continuous_fst).inter
    (isOpen_lt (by fun_prop) (hh.comp continuous_fst))

/-- **Inside, the lens points are a local diffeomorphism.** -/
theorem isLocalDiffeomorphAt_lensPoint (hh : Continuous h) {q : ℝ × ℝ × ℝ}
    (hq : q ∈ openBallPart J) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (lensPoint G κ) q :=
  DefectTQFT.FRS.isLocalDiffeomorphAt_of_inverseOn (isOpen_openBallPart hL.isOpen)
    (hL.isOpen_openLensRegion hh)
    (fun _ hy => ⟨hL.lensPoint_mem_open hy, (hL.lensPoint_spec ⟨hy.1.le, hy.2⟩).2,
      hL.contMDiffAt_lensPoint hy⟩)
    (fun _ hz => ⟨hL.lensCoord_mem_open hz, (hL.lensCoord_spec ⟨hz.1, hz.2.le⟩).2,
      hL.contMDiffAt_lensCoord hz.1⟩) hq

/-- **Inside, the coordinates are a local diffeomorphism.** -/
theorem isLocalDiffeomorphAt_lensCoord (hh : Continuous h) {w : S × ℝ}
    (hw : w ∈ openLensRegion h G J) :
    IsLocalDiffeomorphAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (lensCoord G κ J) w :=
  DefectTQFT.FRS.isLocalDiffeomorphAt_of_inverseOn (hL.isOpen_openLensRegion hh)
    (isOpen_openBallPart hL.isOpen)
    (fun _ hz => ⟨hL.lensCoord_mem_open hz, (hL.lensCoord_spec ⟨hz.1, hz.2.le⟩).2,
      hL.contMDiffAt_lensCoord hz.1⟩)
    (fun _ hy => ⟨hL.lensPoint_mem_open hy, (hL.lensPoint_spec ⟨hy.1.le, hy.2⟩).2,
      hL.contMDiffAt_lensPoint hy⟩) hw

/-- Lens points depend continuously on their coordinates up to the sphere. -/
theorem continuousOn_lensPoint : ContinuousOn (lensPoint G κ) (ballPart J) := by
  have hP : ContinuousOn (fun q : ℝ × ℝ × ℝ => flatPt (q.1, q.2.2)) (ballPart J) :=
    contMDiffOn_flatPt.continuousOn.comp (by fun_prop) fun q hq => mem_disc_of_mem_ballPart hq
  have hmaps : MapsTo (fun q : ℝ × ℝ × ℝ => flatPt (q.1, q.2.2)) (ballPart J) (heightPart J) :=
    fun q hq => flatPt_mem_heightPart hq
  have hG : ContinuousOn G (heightPart J) := fun x hx =>
    (hL.isLocalDiffeomorphAt x hx).contMDiffAt.continuousAt.continuousWithinAt
  exact (hG.comp hP hmaps).prodMk ((by fun_prop : Continuous fun q : ℝ × ℝ × ℝ => q.2.1)
    |>.continuousOn.mul (Real.continuous_sqrt.comp_continuousOn
      (hL.contMDiffOn.continuousOn.comp hP hmaps)))

end IsLensChart

end DefectTQFT.FlatDisc

end
