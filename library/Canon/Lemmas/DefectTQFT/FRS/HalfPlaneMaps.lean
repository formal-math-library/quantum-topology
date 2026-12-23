/-
Maps of the half-plane to its boundary line, and a chart of it.
-/
import Canon.DefectTQFT.FRS.Double
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# The half-plane and its boundary line

## Main definitions

* `DefectTQFT.FRS.HalfPlane.toLine`: the projection to the boundary line.
* `DefectTQFT.FRS.HalfPlane.toLineBy g`: the map to the line with second coordinate `g`.
* `DefectTQFT.FRS.HalfPlane.upperChart`: a chart standing on the boundary line.
-/

namespace DefectTQFT.FRS.HalfPlane

open Set
open scoped Manifold ContDiff

noncomputable section

/-- The coordinate `0` of the plane. -/
def height₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0

/-- The projection of the plane to the line `v 0 = 0`. -/
def dropHeight : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ContinuousLinearMap.id ℝ _ - height₀.smulRight (EuclideanSpace.single 0 1)

theorem dropHeight_mem (v : EuclideanSpace ℝ (Fin 2)) : dropHeight v ∈ range (𝓡∂ 2) := by
  rw [range_modelWithCornersEuclideanHalfSpace]
  simp [dropHeight, height₀]

/-- The projection of the half-plane to its boundary line. -/
def toLine (x : EuclideanHalfSpace 2) : EuclideanHalfSpace 2 := (𝓡∂ 2).symm (dropHeight x.1)

theorem toLine_val (x : EuclideanHalfSpace 2) : (toLine x).1 = dropHeight x.1 :=
  (𝓡∂ 2).right_inv (dropHeight_mem x.1)

theorem boundary_halfPlane (x : EuclideanHalfSpace 2) :
    x ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) ↔ x.1 0 = 0 := by
  change extChartAt (𝓡∂ 2) x x ∈ frontier (range (𝓡∂ 2)) ↔ _
  rw [frontier_range_modelWithCornersEuclideanHalfSpace]
  simp only [extChartAt, mfld_simps]
  simp [modelWithCornersEuclideanHalfSpace]
  exact eq_comm

theorem contMDiff_toLine : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ toLine :=
  (𝓡∂ 2).contMDiffOn_symm.comp_contMDiff (dropHeight.contMDiff.comp (𝓡∂ 2).contMDiff)
    fun x => dropHeight_mem x.1

theorem hasMFDerivAt_height₀ (x : EuclideanHalfSpace 2) :
    HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, ℝ) (fun x : EuclideanHalfSpace 2 => x.1 0) x height₀ :=
  height₀.hasMFDerivAt.comp x (𝓡∂ 2).hasMFDerivAt

theorem hasMFDerivAt_toLine (x : EuclideanHalfSpace 2) :
    HasMFDerivAt (𝓡∂ 2) (𝓡∂ 2) toLine x dropHeight := by
  have h := HasMFDerivWithinAt.comp (s := univ) x
    ((𝓡∂ 2).hasMFDerivWithinAt_symm (dropHeight_mem x.1))
    (dropHeight.hasMFDerivAt.comp x (𝓡∂ 2).hasMFDerivAt).hasMFDerivWithinAt
    (fun y _ => dropHeight_mem y.1)
  exact hasMFDerivWithinAt_univ.1 h

/-- The point `(0, u)` of the plane, written as a function of a point of the plane. -/
def linePoint (g : EuclideanSpace ℝ (Fin 2) → ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  g v • EuclideanSpace.single 1 1

theorem linePoint_mem (g : EuclideanSpace ℝ (Fin 2) → ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    linePoint g v ∈ range (𝓡∂ 2) := by
  rw [range_modelWithCornersEuclideanHalfSpace]
  simp [linePoint]

/-- The map of the half-plane to its boundary line given by the second coordinate `g`. -/
def toLineBy (g : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanHalfSpace 2) : EuclideanHalfSpace 2 :=
  (𝓡∂ 2).symm (linePoint g x.1)

theorem toLineBy_val (g : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanHalfSpace 2) :
    (toLineBy g x).1 = linePoint g x.1 :=
  (𝓡∂ 2).right_inv (linePoint_mem g x.1)

theorem hasMFDerivAt_toLineBy {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    {g' : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ} {x : EuclideanHalfSpace 2} (hg : HasFDerivAt g g' x.1) :
    HasMFDerivAt (𝓡∂ 2) (𝓡∂ 2) (toLineBy g) x (g'.smulRight (EuclideanSpace.single 1 1)) := by
  have hl : HasFDerivAt (linePoint g) (g'.smulRight (EuclideanSpace.single 1 1)) x.1 :=
    hg.smul_const _
  have h := HasMFDerivWithinAt.comp (s := univ) x
    ((𝓡∂ 2).hasMFDerivWithinAt_symm (linePoint_mem g x.1))
    (hl.hasMFDerivAt.comp x (𝓡∂ 2).hasMFDerivAt).hasMFDerivWithinAt
    (fun y _ => linePoint_mem g y.1)
  exact hasMFDerivWithinAt_univ.1 h

/-- The second coordinate sheared by `|t - 1/2| (t - 1/2) + 1/4` at the height `t`. -/
def kink (v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  v 1 + (|v 0 - 1 / 2| * (v 0 - 1 / 2) + 1 / 4)

/-- The second coordinate squeezed at the height `1 / 2`. -/
def squeeze (v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  v 1 + 4 * v 0 / (1 + 4 * v 0 ^ 2) * (v 1 ^ 3 - v 1)

/-- The chart of the half-plane which puts the first coordinate across and the second, shifted
by `1`, up. -/
def upperChart (q : ℝ × ℝ) : EuclideanHalfSpace 2 :=
  (𝓡∂ 2).symm ((q.2 + 1) • EuclideanSpace.single 0 1 + q.1 • EuclideanSpace.single 1 1)

theorem upperChart_val {q : ℝ × ℝ} (hq : 0 ≤ q.2 + 1) :
    (upperChart q).1 =
      (q.2 + 1) • EuclideanSpace.single 0 1 + q.1 • EuclideanSpace.single 1 1 :=
  (𝓡∂ 2).right_inv (by
    rw [range_modelWithCornersEuclideanHalfSpace]
    simp [hq])


/-- The height is a regular equation of the boundary line of the half-plane. -/
theorem isBoundaryDefining_height₀ :
    IsBoundaryDefining (fun x : EuclideanHalfSpace 2 => x.1 0) where
  contMDiff := height₀.contMDiff.comp (𝓡∂ 2).contMDiff
  nonneg x := x.2
  eq_zero_iff x := (boundary_halfPlane x).symm
  mfderiv_ne_zero x _ h := by
    rw [(hasMFDerivAt_height₀ x).mfderiv] at h
    have h' : (height₀ (EuclideanSpace.single 0 1) : ℝ) = 0 :=
      DFunLike.congr_fun h (EuclideanSpace.single 0 (1 : ℝ))
    simp [height₀] at h'

theorem contMDiffAt_toLineBy {g : EuclideanSpace ℝ (Fin 2) → ℝ} {n : WithTop ℕ∞}
    {x : EuclideanHalfSpace 2} (hg : ContDiffAt ℝ n g x.1) :
    ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) n (toLineBy g) x := by
  have h1 : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) n (fun y => linePoint g y.1) x :=
    (hg.smul contDiffAt_const).contMDiffAt.comp x (𝓡∂ 2).contMDiff.contMDiffAt
  have h2 := ((𝓡∂ 2).contMDiffOn_symm (linePoint g x.1) (linePoint_mem g x.1)).comp x
    (h1.contMDiffWithinAt (s := univ)) (fun y _ => linePoint_mem g y.1)
  exact h2.contMDiffAt Filter.univ_mem

theorem toLineBy_eq_self {g : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanHalfSpace 2}
    (hg : g x.1 = x.1 1) (hx : x ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2)) :
    toLineBy g x = x := by
  rw [boundary_halfPlane] at hx
  apply Subtype.ext
  rw [toLineBy_val]
  ext i
  fin_cases i <;> simp [linePoint, hg, hx]

theorem injective_toLineBy {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    {g' : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ} {x : EuclideanHalfSpace 2} (hg : HasFDerivAt g g' x.1)
    (h1 : g' (EuclideanSpace.single 1 1) ≠ 0) :
    ∀ v : TangentSpace (𝓡∂ 2) x,
      mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) (fun x : EuclideanHalfSpace 2 => x.1 0) x v = 0 →
        mfderiv (𝓡∂ 2) (𝓡∂ 2) (toLineBy g) x v = 0 → v = 0 := by
  refine fun (v : EuclideanSpace ℝ (Fin 2)) hd hπ => ?_
  rw [(hasMFDerivAt_height₀ x).mfderiv] at hd
  rw [(hasMFDerivAt_toLineBy hg).mfderiv] at hπ
  change height₀ v = (0 : ℝ) at hd
  change g' v • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) = (0 : EuclideanSpace ℝ (Fin 2)) at hπ
  have hv : v = v 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext i
    fin_cases i
    · simpa [height₀] using hd
    · simp
  have h0 : g' v = 0 := (smul_eq_zero.1 hπ).resolve_right (by simp)
  rw [hv, map_smul, smul_eq_mul, mul_eq_zero] at h0
  change v = 0
  rw [hv, h0.resolve_right h1, zero_smul]

theorem bijOn_toLineBy {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hinj : ∀ t, 0 ≤ t → t ≤ 1 → ∀ u v : ℝ, g !₂[t, u] = g !₂[t, v] → u = v)
    (hsurj : ∀ t, 0 ≤ t → t ≤ 1 → ∀ w, ∃ u, g !₂[t, u] = w) :
    BijOn (fun x : EuclideanHalfSpace 2 => (toLineBy g x, x.1 0)) {x | x.1 0 ≤ 1}
      ((𝓡∂ 2).boundary (EuclideanHalfSpace 2) ×ˢ Icc 0 1) := by
  have eta : ∀ x : EuclideanSpace ℝ (Fin 2), !₂[x 0, x 1] = x := fun x => by
    ext i
    fin_cases i <;> simp
  refine ⟨fun x hx => ⟨(boundary_halfPlane _).2 ?_, x.2, hx⟩, ?_, ?_⟩
  · simp [toLineBy_val, linePoint]
  · intro x hx y _ h
    simp only [Prod.mk.injEq] at h
    have h1 : g x.1 = g y.1 := by
      have := congrArg (fun z : EuclideanHalfSpace 2 => z.1 1) h.1
      simpa [toLineBy_val, linePoint] using this
    rw [← eta x.1, ← eta y.1, ← h.2] at h1
    apply Subtype.ext
    rw [← eta x.1, ← eta y.1, ← h.2, hinj _ x.2 hx _ _ h1]
  · rintro ⟨p, t⟩ ⟨hp, h0, h1⟩
    rw [boundary_halfPlane] at hp
    dsimp only at hp h0 h1
    obtain ⟨u, hu⟩ := hsurj t h0 h1 (p.1 1)
    refine ⟨⟨!₂[t, u], by simpa using h0⟩, by simpa using h1,
      Prod.ext (Subtype.ext ?_) (by simp)⟩
    dsimp only
    rw [toLineBy_val]
    ext i
    fin_cases i <;> simp [linePoint, hu, hp]

theorem hasDerivAt_absMulSelf (t : ℝ) :
    HasDerivAt (fun t : ℝ => |t - 1 / 2| * (t - 1 / 2)) (2 * |t - 1 / 2|) t := by
  have hne : ∀ y : ℝ, y ≠ 1 / 2 →
      HasDerivAt (fun t : ℝ => |t - 1 / 2| * (t - 1 / 2)) (2 * |y - 1 / 2|) y := fun y hy => by
    have hsub : HasDerivAt (fun t : ℝ => t - 1 / 2) 1 y := (hasDerivAt_id y).sub_const _
    rcases lt_or_gt_of_ne (sub_ne_zero.2 hy) with hn | hn
    · refine (((hasDerivAt_abs_neg hn).comp y hsub).fun_mul hsub).congr_deriv ?_
      rw [Function.comp_apply, abs_of_neg hn]; ring
    · refine (((hasDerivAt_abs_pos hn).comp y hsub).fun_mul hsub).congr_deriv ?_
      rw [Function.comp_apply, abs_of_pos hn]; ring
  by_cases ht : t = 1 / 2
  · subst ht
    exact hasDerivAt_of_hasDerivAt_of_ne (g := fun t => 2 * |t - 1 / 2|) hne (by fun_prop)
      (by fun_prop)
  · exact hne t ht

theorem hasFDerivAt_kink (v : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt kink ((EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
      (2 * |v 0 - 1 / 2|) • height₀) v := by
  have h0 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) => w 0) height₀ v := height₀.hasFDerivAt
  exact ((EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt).add
    (((hasDerivAt_absMulSelf (v 0)).comp_hasFDerivAt (f := fun w : EuclideanSpace ℝ (Fin 2) => w 0)
      v h0).add_const (1 / 4))

theorem contDiffAt_kink {n : ℕ∞} {v : EuclideanSpace ℝ (Fin 2)} (hv : v 0 ≠ 1 / 2) :
    ContDiffAt ℝ n kink v := by
  have h0 : ContDiffAt ℝ (n : WithTop ℕ∞) (fun w : EuclideanSpace ℝ (Fin 2) => w 0 - 1 / 2) v :=
    height₀.contDiff.contDiffAt.sub contDiffAt_const
  exact (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.contDiffAt.add
    ((((contDiffAt_abs (sub_ne_zero.2 hv)).comp (f := fun w : EuclideanSpace ℝ (Fin 2) => w 0 - 1 / 2)
      v h0).mul h0).add contDiffAt_const)

theorem hasMFDerivAt_upperChart (q : ℝ × ℝ) (hq : 0 < q.2 + 1) :
    HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) upperChart q
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
          (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
        (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) := by
  have hF : HasFDerivAt (fun q : ℝ × ℝ => (q.2 + 1) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      q.1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) _ q :=
    (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.add_const 1).smul_const _).add ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.smul_const _)
  have hev : ∀ᶠ r : ℝ × ℝ in nhds q,
      (r.2 + 1) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        r.1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∈ range (𝓡∂ 2) := by
    filter_upwards [(continuous_snd.add continuous_const).continuousAt.eventually
      (lt_mem_nhds hq)] with r hr
    rw [range_modelWithCornersEuclideanHalfSpace]
    simpa using hr.le
  have hmem : q ∈ {r : ℝ × ℝ | (r.2 + 1) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      r.1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∈ range (𝓡∂ 2)} := hev.self_of_nhds
  exact (HasMFDerivWithinAt.comp q ((𝓡∂ 2).hasMFDerivWithinAt_symm hmem)
    hF.hasMFDerivAt.hasMFDerivWithinAt (fun r hr => hr)).hasMFDerivAt hev

end

end DefectTQFT.FRS.HalfPlane
