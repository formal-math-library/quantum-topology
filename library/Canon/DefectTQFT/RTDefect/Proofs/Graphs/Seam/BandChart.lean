/-
The square of a bubble squeezed into coordinates along a circle.
-/
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.Seam.BubblePart
import Canon.DefectTQFT.RTDefect.Proofs.DualDrawing.FlatGraph

/-!
# The chart of a bubble in a band

In coordinates `b` of height and of the point of a circle, a profile `φ` from `0` to `η` takes
the place `p` and the level `z` of the column of a seam to the height `φ (seamHeight p)` over the
angle `seamAngle z`.  Around the square of the contents this is a drawing map of positive sign.

## Main definitions

* `FieldTheoryResults.RTDefect.bandChart`: the map, good on `FieldTheoryResults.RTDefect.bandRoom`.
* `FieldTheoryResults.RTDefect.IsBandProfile`: the profiles.

## Main results

* `FieldTheoryResults.RTDefect.isDrawingMap_bandChart`, `FieldTheoryResults.RTDefect.isPositivePair_bandChart`.
* `FieldTheoryResults.RTDefect.bandChart_mem_interior`: its image is in the interior.
-/

open Set Function Filter Topology Module Manifold
open DefectTQFT DefectTQFT.FRS DefectTQFT.RTDefect
open DefectTQFT.Net (Plane)
open scoped Manifold ContDiff

noncomputable section

namespace FieldTheoryResults.RTDefect

/-- The plane is the product of two lines. -/
theorem preservesAt_plane_prod (q : ℝ × ℝ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) planeOrientation).PreservesAt
      (realLine.prod realLine) (fun p : ℝ × ℝ => p) q ∧
    HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (fun p : ℝ × ℝ => p) q
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) := by
  have hd := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := q)).hasMFDerivAt.prodMk
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := q)).hasMFDerivAt
  refine ⟨?_, hd⟩
  have h2 : 2 = finrank ℝ (ℝ × ℝ) := by simp [finrank_prod]
  refine Manifold.Orientation.preservesAt_of_basis_det_pos (n := 2) h2.symm h2.symm
    (Basis.finTwoProd ℝ) (Basis.finTwoProd ℝ) rfl _root_.Orientation.prod_singleton_orientation ?_
  have key : 0 < (Basis.finTwoProd ℝ).det fun i =>
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))
        (Basis.finTwoProd ℝ i) := by
    rw [Basis.det_apply, Matrix.det_fin_two]
    simp [Basis.toMatrix_apply]
  exact key.trans_eq (congrArg _ (funext fun i => (DFunLike.congr_fun hd.mfderiv _).symm))

/-- A profile: smooth, strictly increasing, from `0` to `η`, which is below `w`. -/
structure IsBandProfile (w η : ℝ) (φ : ℝ → ℝ) : Prop where
  /-- The depth is positive. -/
  pos : 0 < η
  /-- It is below the bound. -/
  lt : η < w
  /-- The profile is smooth. -/
  smooth : ContDiff ℝ ∞ φ
  /-- It starts at `0`. -/
  zero : φ 0 = 0
  /-- It ends at the depth. -/
  one : φ 1 = η
  /-- It increases regularly. -/
  deriv_pos : ∀ t, 0 < deriv φ t

namespace IsBandProfile

variable {w η : ℝ} {φ : ℝ → ℝ} (h : IsBandProfile w η φ)
include h

/-- A profile increases. -/
theorem strictMono : StrictMono φ :=
  strictMono_of_deriv_pos h.deriv_pos

/-- Inside the cylinder the heights are between `0` and the depth. -/
theorem mem_Ioo {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : φ t ∈ Ioo 0 η :=
  ⟨h.zero ▸ h.strictMono ht.1, h.one ▸ h.strictMono ht.2⟩

/-- Up to the ends the heights are between `0` and the depth. -/
theorem mem_Icc {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : φ t ∈ Icc 0 η :=
  ⟨h.zero ▸ h.strictMono.monotone ht.1, h.one ▸ h.strictMono.monotone ht.2⟩

/-- A height of the profile is good. -/
theorem abs_lt {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : |φ t| < w := by
  obtain ⟨h0, h1⟩ := h.mem_Icc ht
  exact _root_.abs_lt.2 ⟨by linarith [h.pos, h.lt], by linarith [h.lt]⟩

end IsBandProfile

/-- The open rectangle on which the chart of a bubble is good. -/
def bandRoom : Set Plane :=
  {z | z 0 ∈ Ioo (-1 / 4 : ℝ) (5 / 4) ∧ z 1 ∈ Ioo (-3 / 2 : ℝ) (5 / 2)}

/-- The rectangle is open. -/
theorem isOpen_bandRoom : IsOpen bandRoom :=
  (isOpen_Ioo.preimage (by fun_prop : Continuous fun z : Plane => z 0)).inter
    (isOpen_Ioo.preimage (by fun_prop : Continuous fun z : Plane => z 1))

/-- It is convex. -/
theorem convex_bandRoom : Convex ℝ bandRoom :=
  ((convex_Ioo _ _).linear_preimage ((EuclideanSpace.proj 0 : Plane →L[ℝ] ℝ)).toLinearMap).inter
    ((convex_Ioo _ _).linear_preimage ((EuclideanSpace.proj 1 : Plane →L[ℝ] ℝ)).toLinearMap)

/-- The square of the contents is in it. -/
theorem contentBox_subset_bandRoom : contentBox ⊆ bandRoom := fun z hz => by
  obtain ⟨⟨h0, h1⟩, h2, h3⟩ := hz
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- Its heights and angles are inside the band. -/
theorem seamHeight_mem_of_room {z : Plane} (hz : z ∈ bandRoom) :
    seamHeight (z 0) ∈ Ioo (0 : ℝ) 1 ∧ seamAngle (z 1) ∈ Ioo (-1 : ℝ) 1 := by
  obtain ⟨⟨h0, h1⟩, h2, h3⟩ := hz
  simp only [seamHeight, seamAngle]
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 2) Y]

/-- **The chart of a bubble in a band.** -/
def bandChart (b : ℝ × Circle → Y) (φ : ℝ → ℝ) (z : Plane) : Y :=
  b (φ (seamHeight (z 0)), Circle.exp (seamAngle (z 1)))

variable [IsManifold (𝓡∂ 2) ∞ Y] {o : Manifold.Orientation (𝓡∂ 2) Y} {b : ℝ × Circle → Y}
  {w η : ℝ} {φ : ℝ → ℝ}
  (hb : ∀ t z, |t| < w → IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡∂ 2) ∞ b (t, z))
  (hφ : IsBandProfile w η φ)

include hb hφ

omit [IsManifold (𝓡∂ 2) ∞ Y] in
/-- The chart is regular at a point of the rectangle. -/
theorem bijective_mfderiv_bandChart {z : Plane} (hz : z ∈ bandRoom) :
    ContMDiffAt 𝓘(ℝ, Plane) (𝓡∂ 2) ∞ (bandChart b φ) z ∧
      Injective (mfderiv 𝓘(ℝ, Plane) (𝓡∂ 2) (bandChart b φ) z) := by
  obtain ⟨ht, -⟩ := seamHeight_mem_of_room hz
  set a : Plane → ℝ := fun z => φ (seamHeight (z 0))
  set e : Plane → ℝ := fun z => seamAngle (z 1)
  have ha : HasFDerivAt a ((deriv φ (seamHeight (z 0)) * (3 / 40)) •
      (EuclideanSpace.proj 0 : Plane →L[ℝ] ℝ)) z := by
    have h1 : HasDerivAt (fun p : ℝ => φ (seamHeight p))
        (deriv φ (seamHeight (z 0)) * (3 / 40)) (z 0) :=
      ((hφ.smooth.differentiable (by simp) _).hasDerivAt).comp (z 0)
        (((((hasDerivAt_id (z 0)).sub_const _).mul_const _).const_add _).congr_deriv (one_mul _))
    exact h1.comp_hasFDerivAt (f := fun w : Plane => w 0) z
      (EuclideanSpace.proj 0 : Plane →L[ℝ] ℝ).hasFDerivAt
  have he : HasFDerivAt e ((3 / 10 : ℝ) • (EuclideanSpace.proj 1 : Plane →L[ℝ] ℝ)) z := by
    have h1 : HasDerivAt seamAngle (3 / 10 : ℝ) (z 1) :=
      (((hasDerivAt_id (z 1)).sub_const _).mul_const _).congr_deriv (one_mul _)
    exact h1.comp_hasFDerivAt (f := fun w : Plane => w 1) z
      (EuclideanSpace.proj 1 : Plane →L[ℝ] ℝ).hasFDerivAt
  have hexp := (Surface.preserves_circleExp (e z))
  have hsa : ContMDiff 𝓘(ℝ, Plane) 𝓘(ℝ, ℝ) ∞ a :=
    (hφ.smooth.comp (by unfold seamHeight; fun_prop)).contMDiff
  have hse : ContMDiff 𝓘(ℝ, Plane) 𝓘(ℝ, ℝ) ∞ e :=
    (show ContDiff ℝ ∞ e by simp only [e, seamAngle]; fun_prop).contMDiff
  have hloc := hb (a z) (Circle.exp (e z)) (hφ.abs_lt (Ioo_subset_Icc_self ht))
  have hg : ContMDiff 𝓘(ℝ, Plane) (𝓘(ℝ, ℝ).prod (𝓡 1)) ∞ fun z => (a z, Circle.exp (e z)) :=
    hsa.prodMk (contMDiff_circleExp.comp hse)
  refine ⟨hloc.contMDiffAt.comp z hg.contMDiffAt, ?_⟩
  have hdg := (ha.hasMFDerivAt).prodMk
    ((contMDiff_circleExp (m := ∞)).mdifferentiableAt (by simp) |>.hasMFDerivAt.comp z
      he.hasMFDerivAt)
  have hd := (hloc.mdifferentiableAt (by simp)).hasMFDerivAt.comp z hdg
  show Injective (mfderiv 𝓘(ℝ, Plane) (𝓡∂ 2) (b ∘ fun y => (a y, (⇑Circle.exp ∘ e) y)) z)
  rw [hd.mfderiv]
  intro u v huv
  have h1 := (hloc.mfderivToContinuousLinearEquiv (by simp)).injective huv
  have h2 := congrArg Prod.fst h1
  have h3 := congrArg Prod.snd h1
  obtain ⟨A, hA, -⟩ := hexp
  have h4 := A.injective ((hA _).trans (h3.trans (hA _).symm))
  refine PiLp.ext fun i => ?_
  fin_cases i
  · have hne : deriv φ (seamHeight (z 0)) * (3 / 40) ≠ 0 :=
      (mul_pos (hφ.deriv_pos _) (by norm_num)).ne'
    exact mul_left_cancel₀ hne h2
  · exact mul_left_cancel₀ (by norm_num : (3 / 10 : ℝ) ≠ 0) h4

/-- The chart is a drawing map. -/
theorem isDrawingMap_bandChart (hinj : InjOn b (Ioo (-w) w ×ˢ univ)) :
    IsDrawingMap (bandChart b φ) bandRoom where
  convex := convex_bandRoom
  nonempty_interior := by
    rw [isOpen_bandRoom.interior_eq]
    exact ⟨0, by constructor <;> norm_num⟩
  smooth z hz := (bijective_mfderiv_bandChart hb hφ hz).1.contMDiffWithinAt
  injOn z hz z' hz' h := by
    obtain ⟨ht, ha⟩ := seamHeight_mem_of_room hz
    obtain ⟨ht', ha'⟩ := seamHeight_mem_of_room hz'
    have h' := hinj ⟨abs_lt.1 (hφ.abs_lt (Ioo_subset_Icc_self ht)), mem_univ _⟩
      ⟨abs_lt.1 (hφ.abs_lt (Ioo_subset_Icc_self ht')), mem_univ _⟩ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h'
    have h3 := eq_of_circleExp_eq (x := seamAngle (z 1)) (y := seamAngle (z' 1)) h2
      (abs_le.2 ⟨by linarith [ha.1, ha'.2], by linarith [ha.2, ha'.1]⟩)
    have h4 := hφ.strictMono.injective h1
    simp only [seamHeight, seamAngle] at h3 h4
    ext i
    fin_cases i
    · show z 0 = z' 0
      linarith
    · show z 1 = z' 1
      linarith
  injective_deriv z hz := by
    rw [mfderivWithin_of_isOpen isOpen_bandRoom hz]
    exact (bijective_mfderiv_bandChart hb hφ hz).2

omit [IsManifold (𝓡∂ 2) ∞ Y] in
/-- The chart maps inside. -/
theorem bandChart_mem_interior {z : Plane} (hz : z ∈ bandRoom) :
    bandChart b φ z ∈ (𝓡∂ 2).interior Y := by
  obtain ⟨ht, -⟩ := seamHeight_mem_of_room hz
  have hloc := hb (φ (seamHeight (z 0))) (Circle.exp (seamAngle (z 1)))
    (hφ.abs_lt (Ioo_subset_Icc_self ht))
  exact (hloc.mdifferentiableAt (by simp)).isInteriorPoint_of_surjective_mfderiv
    (hloc.mfderivToContinuousLinearEquiv (by simp)).surjective
    BoundarylessManifold.isInteriorPoint

/-- **The chart has positive sign.** -/
theorem isPositivePair_bandChart (hinj : InjOn b (Ioo (-w) w ×ˢ univ))
    (hpos : ∀ t z, |t| < w →
      (realLine.prod Surface.circleOrientation).PreservesAt o b (t, z)) :
    ∀ z ∈ bandRoom, ∀ u v : Plane, 0 < area u v → IsPositivePair o (bandChart b φ z)
      (drawDeriv (bandChart b φ) bandRoom z u) (drawDeriv (bandChart b φ) bandRoom z v) := by
  have hD := isDrawingMap_bandChart hb hφ hinj
  obtain ⟨σ, hσ, hsign⟩ := hD.exists_sign o
  intro z hz u v huv
  obtain ⟨ht, -⟩ := seamHeight_mem_of_room hz
  set p : ℝ × ℝ := (z 0, z 1)
  let L : Plane →L[ℝ] ℝ × ℝ :=
    (EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).prod (EuclideanSpace.proj (1 : Fin 2))
  set h1 : ℝ → ℝ := fun p => φ (seamHeight p)
  have hd1 : HasDerivAt h1 (deriv φ (seamHeight (z 0)) * (3 / 40)) (z 0) :=
    ((hφ.smooth.differentiable (by simp) _).hasDerivAt).comp (z 0)
      (((((hasDerivAt_id (z 0)).sub_const _).mul_const _).const_add _).congr_deriv (one_mul _))
  have hd2 : HasDerivAt seamAngle (3 / 10 : ℝ) (z 1) :=
    (((hasDerivAt_id (z 1)).sub_const _).mul_const _).congr_deriv (one_mul _)
  have ho1 : realLine.PreservesAt realLine h1 (z 0) :=
    Manifold.Orientation.preservesAt_real_of_deriv_pos rfl rfl
      (by rw [hd1.deriv]; exact mul_pos (hφ.deriv_pos _) (by norm_num))
  have hexp := (contMDiff_circleExp (m := ∞)).mdifferentiableAt (x := seamAngle (z 1)) (by simp)
  have ho2 : realLine.PreservesAt Surface.circleOrientation (Circle.exp ∘ seamAngle) (z 1) :=
    Manifold.Orientation.PreservesAt.comp (Surface.preserves_circleExp (seamAngle (z 1)))
      (Manifold.Orientation.preservesAt_real_of_deriv_pos rfl rfl
        (by rw [hd2.deriv]; norm_num))
      hexp hd2.differentiableAt.mdifferentiableAt
  have hm1 := hd1.differentiableAt.mdifferentiableAt
  have hm2 := hexp.comp (z 1) hd2.differentiableAt.mdifferentiableAt
  have h2 : (realLine.prod realLine).PreservesAt (realLine.prod Surface.circleOrientation)
      (Prod.map h1 (Circle.exp ∘ seamAngle)) p :=
    Manifold.Orientation.PreservesAt.prodMap ho1 ho2 hm1 hm2
  obtain ⟨hp, hpd⟩ := preservesAt_plane_prod p
  have hq := Manifold.Orientation.PreservesAt.comp (f := fun q : ℝ × ℝ => q) h2 hp
    (hm1.prodMap hm2) hpd.mdifferentiableAt
  set g : ℝ × ℝ → Y := b ∘ Prod.map h1 (Circle.exp ∘ seamAngle) ∘ fun q => q
  have hloc := hb (h1 (z 0)) (Circle.exp (seamAngle (z 1)))
    (hφ.abs_lt (Ioo_subset_Icc_self ht))
  have hgo : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) planeOrientation).PreservesAt o g p :=
    Manifold.Orientation.PreservesAt.comp (hpos _ _ (hφ.abs_lt (Ioo_subset_Icc_self ht))) hq
      (hloc.mdifferentiableAt (by simp)) ((hm1.prodMap hm2).comp p hpd.mdifferentiableAt)
  have hgd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) g p :=
    (hloc.mdifferentiableAt (by simp)).comp p ((hm1.prodMap hm2).comp p hpd.mdifferentiableAt)
  have hdraw : ∀ u, drawDeriv (bandChart b φ) bandRoom z u =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) g p (L u) : EuclideanSpace ℝ (Fin 2)) := fun u => by
    show mfderivWithin 𝓘(ℝ, Plane) (𝓡∂ 2) (bandChart b φ) bandRoom z u = _
    rw [mfderivWithin_of_isOpen isOpen_bandRoom hz]
    exact DFunLike.congr_fun (hgd.hasMFDerivAt.comp z
      (hasMFDerivAt_iff_hasFDerivAt.2 L.hasFDerivAt)).mfderiv u
  have h := (hsign z hz !₂[1, 0] !₂[0, 1]).1 (by
    rw [hdraw, hdraw, show L !₂[1, 0] = ((1 : ℝ), (0 : ℝ)) by simp [L],
      show L !₂[0, 1] = ((0 : ℝ), (1 : ℝ)) by simp [L]]
    exact isPositivePair_of_preservesAt hgo)
  refine (hsign z hz u v).2 ?_
  rcases hσ with rfl | rfl
  · simpa using huv
  · norm_num [area] at h

end FieldTheoryResults.RTDefect

end
