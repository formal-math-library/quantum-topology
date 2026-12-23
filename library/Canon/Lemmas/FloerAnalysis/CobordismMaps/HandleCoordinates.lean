/-
The coordinates of a two-handle carried by a tube into the cylinder.
-/
import Canon.FloerAnalysis.BasedCobordism
import Canon.Lemmas.Bordism.CylinderEnds
import Canon.Lemmas.FloerAnalysis.CobordismMaps.DualTurn
import Canon.Lemmas.Knot.TubeCoordinates
import Mathlib.Geometry.Manifold.Instances.Icc

/-!
# The coordinates of a two-handle at a tube

For a tube `T` the point `(a, b)` of the handle coordinates with `a ≠ 0` goes to the point
`T (arg a, conj b)`, and for `1 ≤ ‖a‖` to the time `2 - ‖a‖` of the cylinder.  On the image of the
tube these maps are inverted by the functions `handleCoord` and `toHandle`.

## Main definitions

* `FloerAnalysis.attach T`, `FloerAnalysis.handleCoord T`, `FloerAnalysis.toHandle T`.
* `FloerAnalysis.cylMk`, `FloerAnalysis.cylTime`, `FloerAnalysis.cylPoint`: the coordinates of the
  cylinder.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace FloerAnalysis

variable {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} (T : Knot.Tube K)

/-! ### The cylinder -/

/-- The four-manifold of the cylinder over a based three-manifold. -/
abbrev cylinderSpace (X : BasedThreeManifold) : Type :=
  (BordismB.cylinder X.toClosedOrientedManifold).carrier

/-- The time of a point of the cylinder. -/
def cylTime (z : cylinderSpace X) : ℝ := ((show Icc (0 : ℝ) 1 × X.carrier from z).1 : ℝ)

/-- The point of the three-manifold under a point of the cylinder. -/
def cylPoint (z : cylinderSpace X) : X.carrier := (show Icc (0 : ℝ) 1 × X.carrier from z).2

/-- The point of the cylinder at the given time, clamped to the interval, over a point. -/
def cylMk (s : ℝ) (y : X.carrier) : cylinderSpace X :=
  show Icc (0 : ℝ) 1 × X.carrier from (projIcc 0 1 zero_le_one s, y)

/-- The time lies in the interval. -/
theorem cylTime_mem (z : cylinderSpace X) : cylTime z ∈ Icc (0 : ℝ) 1 :=
  (show Icc (0 : ℝ) 1 × X.carrier from z).1.2

/-- The time of a point given by a time in the interval. -/
theorem cylTime_cylMk {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (y : X.carrier) :
    cylTime (cylMk s y) = s :=
  congrArg Subtype.val (projIcc_of_mem zero_le_one hs)

/-- The point under a point given by its coordinates. -/
@[simp]
theorem cylPoint_cylMk (s : ℝ) (y : X.carrier) : cylPoint (cylMk s y) = y := rfl

/-- A point is given by its coordinates. -/
@[simp]
theorem cylMk_cylTime_cylPoint (z : cylinderSpace X) : cylMk (cylTime z) (cylPoint z) = z :=
  Prod.ext (projIcc_val zero_le_one _) rfl

/-- The time is smooth. -/
theorem contMDiff_cylTime : ContMDiff (𝓡∂ 4) 𝓘(ℝ, ℝ) ∞ (cylTime (X := X)) :=
  (contMDiff_subtypeVal_Icc.comp contMDiff_fst).comp
    (BordismB.cylinderDiffeomorph X.toClosedOrientedManifold).contMDiff

/-- The point under a point of the cylinder depends smoothly on it. -/
theorem contMDiff_cylPoint : ContMDiff (𝓡∂ 4) (𝓡 3) ∞ (cylPoint (X := X)) :=
  contMDiff_snd.comp (BordismB.cylinderDiffeomorph X.toClosedOrientedManifold).contMDiff

/-- The time is continuous. -/
theorem continuous_cylTime : Continuous (cylTime (X := X)) := contMDiff_cylTime.continuous

/-- The point under a point of the cylinder depends continuously on it. -/
theorem continuous_cylPoint : Continuous (cylPoint (X := X)) := contMDiff_cylPoint.continuous

/-- A map into the cylinder given by smooth coordinates is smooth where the time stays in the
interval. -/
theorem contMDiffAt_cylMk {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {P : Type*} [TopologicalSpace P]
    [ChartedSpace H P] {f : P → ℝ} {g : P → X.carrier} {x : P}
    (hf : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ f x) (hg : ContMDiffAt I (𝓡 3) ∞ g x)
    (hmem : ∀ᶠ y in 𝓝 x, f y ∈ Icc (0 : ℝ) 1) :
    ContMDiffAt I (𝓡∂ 4) ∞ (fun y => cylMk (f y) (g y)) x := by
  have h1 : ContMDiffAt I (𝓡∂ 1) ∞ (fun y => projIcc 0 1 zero_le_one (f y)) x :=
    (ContMDiffWithinAt.comp (t := Icc (0 : ℝ) 1) x
      (contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1) (f x) hmem.self_of_nhds)
      (hf.contMDiffWithinAt (s := f ⁻¹' Icc 0 1)) fun _ hy => hy).contMDiffAt hmem
  exact (BordismB.cylinderDiffeomorph X.toClosedOrientedManifold).symm.contMDiff.contMDiffAt.comp x
    (h1.prodMk hg)

/-! ### The coordinates at the tube -/

/-- The attaching map in handle coordinates, `(a, b) ↦ T (arg a, conj b)`. -/
def attach (q : ℂ × ℂ) : X.carrier := T 0 (Complex.arg q.1, conj q.2)

/-- The handle coordinates `(exp (i t), conj w)` of the point `T (t, w)`. -/
def handleCoord : X.carrier → ℂ × ℂ :=
  T.dualDescend fun p => (Complex.exp (p.1 * Complex.I), conj p.2)

/-- The handle coordinates of a point of the tube. -/
theorem handleCoord_apply (p : ℝ × ℂ) :
    handleCoord T (T 0 p) = (Complex.exp (p.1 * Complex.I), conj p.2) := by
  refine T.dualDescend_apply (fun t w => ?_) p
  push_cast
  rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- The attaching map undoes the handle coordinates. -/
theorem attach_smul_handleCoord {y : X.carrier} (hy : y ∈ range (T 0)) {r : ℝ} (hr : 0 < r) :
    attach T (r • (handleCoord T y).1, (handleCoord T y).2) = y := by
  obtain ⟨⟨t, w⟩, rfl⟩ := hy
  rw [attach, handleCoord_apply, Complex.real_smul, Complex.arg_real_mul _ hr,
    Complex.arg_exp_mul_I, Complex.conj_conj]
  obtain ⟨k, hk⟩ : ∃ k : ℤ, toIocMod Real.two_pi_pos (-Real.pi) t = t + k * (2 * Real.pi) :=
    ⟨-toIocDiv Real.two_pi_pos (-Real.pi) t, by rw [toIocMod]; simp [sub_eq_add_neg]⟩
  rw [hk]
  exact T.apply_add_two_pi_int t k w

/-- The handle coordinates undo the attaching map up to the length of the first coordinate. -/
theorem handleCoord_attach (q : ℂ × ℂ) :
    handleCoord T (attach T q) = (Complex.exp (Complex.arg q.1 * Complex.I), q.2) := by
  rw [attach, handleCoord_apply, Complex.conj_conj]

/-- The first handle coordinate has length one. -/
theorem norm_handleCoord_fst {y : X.carrier} (hy : y ∈ range (T 0)) :
    ‖(handleCoord T y).1‖ = 1 := by
  obtain ⟨⟨t, w⟩, rfl⟩ := hy
  rw [handleCoord_apply, Complex.norm_exp_ofReal_mul_I]

/-- The attaching map takes values in the tube. -/
theorem attach_mem_range (q : ℂ × ℂ) : attach T q ∈ range (T 0) := mem_range_self _

/-- The attaching map is smooth away from `a = 0`. -/
theorem contMDiffAt_attach {q : ℂ × ℂ} (hq : q.1 ≠ 0) :
    ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓡 3) ∞ (attach T) q := by
  obtain ⟨V, A, hV, hqV, -, hA, hk, -⟩ := Complex.exists_contDiffOn_arg_branch hq
  have hs : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => (A p.1, conj p.2)) q :=
    ((hA.contDiffAt (hV.mem_nhds hqV)).comp q contDiffAt_fst).prodMk
      (Complex.conjCLE.contDiff.contDiffAt.comp q contDiffAt_snd)
  refine ((T.contMDiff_self 0).contMDiffAt.comp q hs.contMDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [(hV.preimage continuous_fst).mem_nhds hqV] with p hp
  obtain ⟨k, hk⟩ := hk p.1 hp
  rw [comp_apply, attach, show A p.1 = Complex.arg p.1 + k * (2 * Real.pi) by linarith]
  exact (T.apply_add_two_pi_int _ k _).symm

/-- The handle coordinates are smooth on the tube. -/
theorem contMDiffAt_handleCoord {y : X.carrier} (hy : y ∈ range (T 0)) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ × ℂ) ∞ (handleCoord T) y := by
  obtain ⟨p, rfl⟩ := hy
  refine T.contMDiffAt_dualDescend (fun t w => ?_) ?_
  · push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  · have h : ContDiff ℝ ∞ fun p : ℝ × ℂ => (Complex.exp (p.1 * Complex.I), conj p.2) :=
      ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const).cexp.prodMk
        (Complex.conjCLE.contDiff.comp contDiff_snd)
    exact h.contMDiff.contMDiffAt

/-- The point of the handle coordinates at a point of the cylinder over the tube. -/
def toHandle (z : ℝ × X.carrier) : ℂ × ℂ :=
  ((2 - z.1) • (handleCoord T z.2).1, (handleCoord T z.2).2)

/-- The first radius of the point of the handle coordinates. -/
theorem norm_toHandle_fst {z : ℝ × X.carrier} (hs : z.1 ≤ 2) (hy : z.2 ∈ range (T 0)) :
    ‖(toHandle T z).1‖ = 2 - z.1 := by
  rw [toHandle, norm_smul, norm_handleCoord_fst T hy, mul_one,
    Real.norm_of_nonneg (by linarith)]

/-- The attaching map undoes the passage to handle coordinates. -/
theorem attach_toHandle {z : ℝ × X.carrier} (hs : z.1 < 2) (hy : z.2 ∈ range (T 0)) :
    attach T (toHandle T z) = z.2 :=
  attach_smul_handleCoord T hy (by linarith)

/-- The passage to handle coordinates undoes the attaching map. -/
theorem toHandle_attach (q : ℂ × ℂ) : toHandle T (2 - ‖q.1‖, attach T q) = q := by
  rw [toHandle, handleCoord_attach]
  refine Prod.ext ?_ rfl
  show (2 - (2 - ‖q.1‖)) • Complex.exp (Complex.arg q.1 * Complex.I) = q.1
  rw [sub_sub_cancel, Complex.real_smul, Complex.norm_mul_exp_arg_mul_I]

/-- The passage to handle coordinates is smooth on the tube. -/
theorem contMDiffAt_toHandle {z : ℝ × X.carrier} (hy : z.2 ∈ range (T 0)) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ × ℂ) ∞ (toHandle T) z := by
  have hG : ContDiff ℝ ∞ fun p : ℝ × (ℂ × ℂ) => ((2 - p.1) • p.2.1, p.2.2) :=
    ((contDiff_const.sub contDiff_fst).smul (contDiff_fst.comp contDiff_snd)).prodMk
      (contDiff_snd.comp contDiff_snd)
  exact hG.contMDiff.contMDiffAt.comp z
    (contMDiffAt_fst.prodMk_space ((contMDiffAt_handleCoord T hy).comp z contMDiffAt_snd))

/-- A point of the tube has its second radius in the handle coordinates. -/
theorem norm_handleCoord_snd (p : ℝ × ℂ) : ‖(handleCoord T (T 0 p)).2‖ = ‖p.2‖ := by
  rw [handleCoord_apply, Complex.norm_conj]

end FloerAnalysis

end
