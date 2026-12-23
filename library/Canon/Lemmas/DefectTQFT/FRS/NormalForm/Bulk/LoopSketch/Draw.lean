/-
Drawing the sheared loop on the world sheet.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CapPiece.Drawing
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.LoopSketch.Shear

/-!
# Drawing a sheared sketch in a frame

The plane of a sketch around an insertion is drawn by the warp, then a shear along the verticals of
the disc coordinates, then the frame.  The composite is a drawing map which keeps the orientation.

## Main definitions

* `DefectTQFT.FRS.loopPlane φ`: the warp followed by `φ` in the disc coordinates.
* `DefectTQFT.FRS.loopBox`: the convex window which is drawn.
* `DefectTQFT.FRS.BulkFrame.loopDrawing`: the drawing map.

## Main results

* `DefectTQFT.FRS.BulkFrame.isDrawingMap_loopDrawing`,
  `DefectTQFT.FRS.BulkFrame.isPositivePair_loopDrawing`.
-/

open CategoryTheory Set Function Clasper
open scoped ContDiff Manifold

noncomputable section

universe w v u

namespace DefectTQFT.FRS

open Net (Plane)

/-- The coordinates of a point of the plane. -/
def planePair : Plane →L[ℝ] ℝ × ℝ :=
  (EuclideanSpace.proj (0 : Fin 2)).prod (EuclideanSpace.proj (1 : Fin 2))

theorem planePair_apply (z : Plane) : planePair z = (z 0, z 1) :=
  rfl

theorem planePair_injective : Injective planePair := fun z z' e => by
  ext i
  fin_cases i
  exacts [congrArg Prod.fst e, congrArg Prod.snd e]

/-- The warp, followed by an isotopy read in the coordinates of the disc. -/
def loopPlane (φ : SupportedIsotopy 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) (q : ℝ × ℝ) : ℝ × ℝ :=
  rebend (φ.toFun 1 (unbend (warp q)))

/-- The window which is drawn. -/
def loopBox : Set Plane :=
  {z | z 0 ∈ Ioo (-(11 / 10) : ℝ) (51 / 10) ∧ z 1 ∈ Ioo (9 / 10 : ℝ) (24 / 5)}

theorem isOpen_loopBox : IsOpen loopBox :=
  (isOpen_Ioo.preimage (EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).continuous).inter
    (isOpen_Ioo.preimage (EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).continuous)

theorem convex_loopBox : Convex ℝ loopBox :=
  ((convex_Ioo _ _).linear_preimage
      (EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).toLinearMap).inter
    ((convex_Ioo _ _).linear_preimage
      (EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).toLinearMap)

theorem loopBox_nonempty : loopBox.Nonempty :=
  ⟨!₂[2, 2], ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩

/-- The warp keeps the window in the rectangle of a frame. -/
theorem warp_mem_frameRect {z : Plane} (hz : z ∈ loopBox) : warp (planePair z) ∈ frameRect := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
  have hg := abs_warpGain_le (z 1)
  have := chartEps_le
  have := chartEps_pos
  obtain ⟨p1, p2⟩ := plateau_mem_Icc 1 (z 0)
  obtain ⟨p3, p4⟩ := plateau_mem_Icc 3 (z 0)
  have hw : warpWeight (z 0) ∈ Icc (0 : ℝ) 4 := ⟨by simp [warpWeight]; linarith,
    by simp [warpWeight]; linarith⟩
  have hb : |warpGain (z 1) * warpWeight (z 0)| ≤ 8 * chartEps * 4 := by
    rw [abs_mul, abs_of_nonneg hw.1]
    exact mul_le_mul hg hw.2 hw.1 (by positivity)
  obtain ⟨b1, b2⟩ := abs_le.1 hb
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [planePair_apply, warp] <;> linarith

/-- The area of the images under a linear map of pairs. -/
theorem area_map_pair (L : ℝ × ℝ →L[ℝ] Plane) (a b : ℝ × ℝ) :
    area (L a) (L b) = area (L (1, 0)) (L (0, 1)) * (a.1 * b.2 - a.2 * b.1) := by
  have hd : ∀ c : ℝ × ℝ, c = c.1 • ((1 : ℝ), (0 : ℝ)) + c.2 • ((0 : ℝ), (1 : ℝ)) := fun c => by
    simp
  conv_lhs => rw [hd a, hd b]
  simp only [area, map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- The derivative of the drawn plane map multiplies areas by a positive factor. -/
theorem exists_hasFDerivAt_loopPlane {φ : SupportedIsotopy 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)}
    (h1 : ∀ p, (φ.toFun 1 p).1 = p.1)
    (h2 : ∀ u v, 0 < deriv (fun v => (φ.toFun 1 (u, v)).2) v) (q : ℝ × ℝ) :
    ∃ L : ℝ × ℝ →L[ℝ] ℝ × ℝ, HasFDerivAt (loopPlane φ) L q ∧
      ∃ m > (0 : ℝ), ∀ a b : ℝ × ℝ,
        (L a).1 * (L b).2 - (L a).2 * (L b).1 = m * (a.1 * b.2 - a.2 * b.1) := by
  -- each step keeps one coordinate
  have hlin : ∀ (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) (a b : ℝ × ℝ),
      (L a).1 * (L b).2 - (L a).2 * (L b).1 = ((L (1, 0)).1 * (L (0, 1)).2 -
        (L (1, 0)).2 * (L (0, 1)).1) * (a.1 * b.2 - a.2 * b.1) := by
    intro L a b
    have hd : ∀ c : ℝ × ℝ, c = c.1 • ((1 : ℝ), (0 : ℝ)) + c.2 • ((0 : ℝ), (1 : ℝ)) := fun c => by
      simp
    conv_lhs => rw [hd a, hd b]
    simp only [map_add, map_smul, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]
    ring
  have hhor : ∀ (f : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ), DifferentiableAt ℝ f p →
      (∀ p', (f p').2 = p'.2) → ∀ {d : ℝ}, 0 < d → HasDerivAt (fun x => (f (x, p.2)).1) d p.1 →
      ∃ L : ℝ × ℝ →L[ℝ] ℝ × ℝ, HasFDerivAt f L p ∧
        0 < (L (1, 0)).1 * (L (0, 1)).2 - (L (1, 0)).2 * (L (0, 1)).1 := by
    intro f p hf hs d hd hx
    have hL := hf.hasFDerivAt
    refine ⟨_, hL, ?_⟩
    set L := fderiv ℝ f p
    have e2 : ∀ c, (L c).2 = c.2 := fun c => congrArg (fun M => M c)
      (((hL.snd).congr_of_eventuallyEq (Filter.Eventually.of_forall fun p' => (hs p').symm)).unique
        hasFDerivAt_snd :)
    have e1 : (L (1, 0)).1 = d := by
      have h : HasDerivAt (fun x => f (x, p.2)) (L (1, 0)) p.1 := hL.comp_hasDerivAt_of_eq p.1
        ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2)) rfl
      exact HasDerivAt.unique h.fst hx
    rw [e1, e2, e2]
    simpa using hd
  have hver : ∀ (f : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ), DifferentiableAt ℝ f p →
      (∀ p', (f p').1 = p'.1) → 0 < deriv (fun y => (f (p.1, y)).2) p.2 →
      ∃ L : ℝ × ℝ →L[ℝ] ℝ × ℝ, HasFDerivAt f L p ∧
        0 < (L (1, 0)).1 * (L (0, 1)).2 - (L (1, 0)).2 * (L (0, 1)).1 := by
    intro f p hf hs hd
    have hL := hf.hasFDerivAt
    refine ⟨_, hL, ?_⟩
    set L := fderiv ℝ f p
    have e1 : ∀ c, (L c).1 = c.1 := fun c => congrArg (fun M => M c)
      (((hL.fst).congr_of_eventuallyEq (Filter.Eventually.of_forall fun p' => (hs p').symm)).unique
        hasFDerivAt_fst :)
    have e2 : (L (0, 1)).2 = deriv (fun y => (f (p.1, y)).2) p.2 := by
      have h : HasDerivAt (fun y => f (p.1, y)) (L (0, 1)) p.2 := hL.comp_hasDerivAt_of_eq p.2
        ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2)) rfl
      exact (HasDerivAt.deriv (show HasDerivAt (fun y => (f (p.1, y)).2) (L (0, 1)).2 p.2 from
        h.snd)).symm
    rw [e1, e1, e2]
    simpa using hd
  have hu : ContDiff ℝ ∞ unbend :=
    (contDiff_fst.sub (contDiff_lineShift.comp contDiff_snd)).prodMk contDiff_snd
  have hφ : ContDiff ℝ ∞ (φ.toFun 1) := (φ.contMDiff 1).contDiff
  obtain ⟨d, hd, hw⟩ := hasDerivAt_warp q.2 q.1
  obtain ⟨L₁, hL₁, p₁⟩ := hhor warp q (contDiff_warp.differentiable (by simp) _) warp_snd hd hw
  obtain ⟨L₂, hL₂, p₂⟩ := hhor unbend (warp q) (hu.differentiable (by simp) _) (fun _ => rfl)
    one_pos (show HasDerivAt (fun x : ℝ => x - lineShift (warp q).2) 1 (warp q).1 from
      (hasDerivAt_id' _).sub_const _)
  obtain ⟨L₃, hL₃, p₃⟩ := hver (φ.toFun 1) (unbend (warp q)) (hφ.differentiable (by simp) _) h1
    (h2 _ _)
  obtain ⟨L₄, hL₄, p₄⟩ := hhor rebend (φ.toFun 1 (unbend (warp q)))
    (contDiff_rebend.differentiable (by simp) _) (fun _ => rfl) one_pos
    (show HasDerivAt (fun x : ℝ => x + lineShift (φ.toFun 1 (unbend (warp q))).2) 1
      (φ.toFun 1 (unbend (warp q))).1 from (hasDerivAt_id' _).add_const _)
  refine ⟨_, hL₄.comp q (hL₃.comp q (hL₂.comp q hL₁)), _,
    mul_pos p₄ (mul_pos p₃ (mul_pos p₂ p₁)), fun a b => ?_⟩
  simp only [ContinuousLinearMap.comp_apply]
  rw [hlin L₄, hlin L₃, hlin L₂, hlin L₁ a b]
  ring

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [FrobeniusObj A] {X : WorldSheet k A} {b : X.Bulk}

namespace BulkFrame

variable (F : BulkFrame X b) (φ : SupportedIsotopy 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))

/-- The plane of a sketch drawn in the frame. -/
def loopDrawing (z : Plane) : X.carrier :=
  F (loopPlane φ (planePair z))

variable {φ} (hdom : ∀ q ∈ F.dom, rebend (φ.toFun 1 (unbend q)) ∈ F.dom)

include hdom

theorem loopPlane_mem_dom {z : Plane} (hz : z ∈ loopBox) : loopPlane φ (planePair z) ∈ F.dom :=
  hdom _ (F.rect_subset (warp_mem_frameRect hz))

/-- The drawing is an immersion of the window at each point. -/
theorem hasMFDerivAt_loopDrawing (h1 : ∀ p, (φ.toFun 1 p).1 = p.1)
    (h2 : ∀ u v, 0 < deriv (fun v => (φ.toFun 1 (u, v)).2) v) {z : Plane} (hz : z ∈ loopBox) :
    ∃ L : ℝ × ℝ →L[ℝ] ℝ × ℝ, HasMFDerivAt 𝓘(ℝ, Plane) (𝓡∂ 2) (F.loopDrawing φ) z
        ((F.diff (loopPlane φ (planePair z))).comp (L.comp planePair)) ∧
      ∃ m > (0 : ℝ), ∀ a b : ℝ × ℝ,
        (L a).1 * (L b).2 - (L a).2 * (L b).1 = m * (a.1 * b.2 - a.2 * b.1) := by
  obtain ⟨L, hL, hm⟩ := exists_hasFDerivAt_loopPlane h1 h2 (planePair z)
  refine ⟨L, ?_, hm⟩
  exact ((F.contMDiffOn.contMDiffAt (F.isOpen_dom.mem_nhds
    (F.loopPlane_mem_dom hdom hz))).mdifferentiableAt (by simp)).hasMFDerivAt.comp z
    (hL.comp z planePair.hasFDerivAt).hasMFDerivAt

/-- **It is a drawing map.** -/
theorem isDrawingMap_loopDrawing (h1 : ∀ p, (φ.toFun 1 p).1 = p.1)
    (h2 : ∀ u v, 0 < deriv (fun v => (φ.toFun 1 (u, v)).2) v) :
    IsDrawingMap (F.loopDrawing φ) loopBox where
  convex := convex_loopBox
  nonempty_interior := by rw [isOpen_loopBox.interior_eq]; exact loopBox_nonempty
  smooth z hz := by
    have hu : ContDiff ℝ ∞ unbend :=
      (contDiff_fst.sub (contDiff_lineShift.comp contDiff_snd)).prodMk contDiff_snd
    exact ((F.contMDiffOn.contMDiffAt (F.isOpen_dom.mem_nhds
      (F.loopPlane_mem_dom hdom hz))).comp z ((contDiff_rebend.comp ((φ.contMDiff 1).contDiff.comp
        (hu.comp contDiff_warp))).comp planePair.contDiff).contMDiff.contMDiffAt).contMDiffWithinAt
  injOn z hz z' hz' e := by
    have h := congrArg unbend (F.injOn (F.loopPlane_mem_dom hdom hz)
      (F.loopPlane_mem_dom hdom hz') e)
    simp only [loopPlane, unbend_rebend] at h
    have h' := congrArg rebend ((φ.diffeo 1).injective h)
    rw [rebend_unbend, rebend_unbend] at h'
    exact planePair_injective (warp_injective h')
  injective_deriv z hz := by
    obtain ⟨L, hd, m, hm, hdet⟩ := F.hasMFDerivAt_loopDrawing hdom h1 h2 hz
    rw [mfderivWithin_of_isOpen isOpen_loopBox hz, hd.mfderiv]
    refine (F.bijective_diff (F.loopPlane_mem_dom hdom hz)).1.comp ?_
    refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
    have hx := hdet (planePair a) (0, 1)
    have hy := hdet (1, 0) (planePair a)
    have h0 : L (planePair a) = 0 := ha
    simp only [h0] at hx hy
    simp only [Prod.fst_zero, Prod.snd_zero, zero_mul, mul_zero, sub_self, mul_one, one_mul,
      sub_zero] at hx hy
    refine planePair_injective (Eq.trans ?_ (_root_.map_zero planePair).symm)
    exact Prod.ext ((mul_eq_zero.1 hx.symm).resolve_left hm.ne')
      ((mul_eq_zero.1 hy.symm).resolve_left hm.ne')

/-- **It keeps the orientation.** -/
theorem isPositivePair_loopDrawing (h1 : ∀ p, (φ.toFun 1 p).1 = p.1)
    (h2 : ∀ u v, 0 < deriv (fun v => (φ.toFun 1 (u, v)).2) v) {z : Plane} (hz : z ∈ loopBox)
    {a b : Plane} (hab : 0 < area a b) :
    IsPositivePair X.orientation (F.loopDrawing φ z) (drawDeriv (F.loopDrawing φ) loopBox z a)
      (drawDeriv (F.loopDrawing φ) loopBox z b) := by
  obtain ⟨L, hd, m, hm, hdet⟩ := F.hasMFDerivAt_loopDrawing hdom h1 h2 hz
  obtain ⟨σ, -, hσ⟩ := exists_sign_isPositivePair X.orientation (F.loopDrawing φ z)
  have hpos := (hσ _ _).1 (F.positive _ (F.loopPlane_mem_dom hdom hz))
  rw [drawDeriv, mfderivWithin_of_isOpen isOpen_loopBox hz, hd.mfderiv]
  refine (hσ _ _).2 ?_
  show 0 < σ * area (F.diff (loopPlane φ (planePair z)) (L (planePair a)))
    (F.diff (loopPlane φ (planePair z)) (L (planePair b)))
  rw [area_map_pair, hdet, ← mul_assoc]
  exact mul_pos hpos (mul_pos hm hab)

/-- It draws into the interior. -/
theorem mapsTo_loopDrawing : MapsTo (F.loopDrawing φ) loopBox ((𝓡∂ 2).interior X.carrier) :=
  fun _ hz => F.mapsTo_interior (F.loopPlane_mem_dom hdom hz)

end BulkFrame

end DefectTQFT.FRS

end
