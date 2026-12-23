/-
Tests for orbifold bundles with connection along a surface of cone angle `π`.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Canon.InstantonFloer.ConeBundle
import Canon.Lemmas.InstantonFloer.ConeSpheres

/-!
# Tests for `ConeBundle` and its orbifold forms

* The product of two Riemann spheres with the surface `(sphere) × {0, ∞}` has an orbifold bundle:
  the branched double cover is the squaring map of the second factor, the metric is the product
  of two round metrics on the cover, the bundle is the flat one in which the covering involution
  turns the fibre by a half turn about an axis.
* The constant function along the axis is an orbifold 0-form, those across it are none.
* A nonempty space which is all surface has no such structure.
-/

namespace ConeBundleSanity

open Matrix InstantonFloer Filter
open scoped ContDiff Topology

noncomputable section

/-- The branched double cover squares the complex coordinate across the surface. -/
theorem cover_squares (x : Coord) : complexW (branchedCover x) = complexW x ^ 2 :=
  complexW_cover x

/-- The covering involution changes the sign of that coordinate and keeps the cover. -/
theorem involution_negates (x : Coord) :
    complexW (coverInvolution x) = -complexW x ∧
      complexA (coverInvolution x) = complexA x :=
  ⟨complexW_involution x, complexA_involution x⟩

/-- The sphere product has an orbifold bundle whose surface is met by a chart. -/
theorem exists_coneBundle :
    ∃ B : ConeBundle (OnePoint ℂ × OnePoint ℂ) surface,
      ∃ i : B.Index, B.reflection i * B.reflection i = 1 ∧ B.reflection i ≠ 1 :=
  ⟨spheres, (false, false), halfTurn_sq,
    spheres.reflection_ne_one (false, false) ⟨0, trivial, rfl, rfl⟩⟩

/-- The constant function along the axis of the half turn is an orbifold 0-form. -/
theorem axis_isForm :
    (fun (_ : spheres.Index) (_ : Coord) (_ : Fin 0 → Fin 4) => ![(0 : ℝ), 0, 1]) ∈
      spheres.forms 0 :=
  axis_mem_forms

/-- A constant function across the axis changes sign under the involution: it is no form. -/
theorem across_notMem_forms :
    (fun (_ : spheres.Index) (_ : Coord) (_ : Fin 0 → Fin 4) => ![(1 : ℝ), 0, 0]) ∉
      spheres.forms 0 := by
  intro h
  have hr : complexW ![0, 0, 1, 0] ≠ 0 := by simp [complexW, Complex.ext_iff]
  have hS : chart (false, false) (branchedCover ![0, 0, 1, 0]) ∉ surface := fun e =>
    pow_ne_zero 2 hr ((complexW_cover _).symm.trans ((affine_mem (b := false)).1 e))
  have hsm : ContDiffOn ℝ ∞ coverInvolution Set.univ := by
    refine (contDiff_pi.2 fun s => ?_).contDiffOn
    fin_cases s <;> simp [coverInvolution] <;>
      first | exact (contDiff_apply ℝ ℝ _).neg | exact contDiff_apply ℝ ℝ _
  have hlift : ∀ r, spheres.coverChart (false, false) (coverInvolution r) =
      spheres.coverChart (false, false) r := fun r => by
    change chart _ (branchedCover (coverInvolution r)) = chart _ (branchedCover r)
    congr 1
    funext s; fin_cases s <;> simp [branchedCover, coverInvolution]
  have h' := h.2.2.2 (false, false) (false, false) Set.univ coverInvolution isOpen_univ
    (Set.subset_univ _) (Set.mapsTo_univ _ _) hsm (fun r _ => hlift r) ![0, 0, 1, 0] trivial hS
    Fin.elim0
  rw [(spheres.transition_self _ _ trivial hS).2] at h'
  have h0 := congrFun h' 0
  simp [spheres, halfTurn, mulVec_diagonal] at h0
  linarith

/-- A nonempty space that is all surface has no orbifold bundle. -/
theorem not_coneBundle_univ {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [Nonempty X] : IsEmpty (ConeBundle X (Set.univ : Set X)) := by
  refine ⟨fun B => ?_⟩
  obtain ⟨i, y, hy, -⟩ := B.exists_chart (Classical.arbitrary X)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (B.isOpen_domain i) y hy
  have h0 := (B.chart_mem_iff i y hy).1 trivial
  have hy' : y + Pi.single 2 (ε / 2) ∈ B.domain i := hball (by
    rw [Metric.mem_ball, dist_self_add_left]
    calc ‖(Pi.single 2 (ε / 2) : Coord)‖ = ε / 2 := by
          rw [Pi.norm_single, Real.norm_of_nonneg (by linarith)]
      _ < ε := by linarith)
  have h1 := ((B.chart_mem_iff i _ hy').1 trivial).1
  simp [h0.1] at h1
  linarith

/-- The axis of the half turn, as an element of the Lie algebra. -/
def axisVec : Fin 3 → ℝ := ![0, 0, 1]

/-- The rotation about the axis by the angle `t`. -/
def rot (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos t, -Real.sin t, 0; Real.sin t, Real.cos t, 0; 0, 0, 1]

theorem rot_zero : rot 0 = 1 := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [rot]

theorem rot_mul (s t : ℝ) : rot s * rot t = rot (s + t) := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [rot, mul_apply, Fin.sum_univ_three, Real.cos_add, Real.sin_add] <;> ring

theorem rot_mem (t : ℝ) : rot t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  refine mem_specialOrthogonalGroup_iff.2 ⟨(mem_orthogonalGroup_iff' _ _).2 ?_, ?_⟩
  · ext a b
    fin_cases a <;> fin_cases b <;>
      simp [rot, mul_apply, Fin.sum_univ_three] <;> nlinarith [Real.sin_sq_add_cos_sq t]
  · simp [rot, det_fin_three]
    nlinarith [Real.sin_sq_add_cos_sq t]

theorem rot_comm {E : Matrix (Fin 3) (Fin 3) ℝ} (hE : E = 1 ∨ E = halfTurn) (t : ℝ) :
    rot t * E = E * rot t := by
  rcases hE with rfl | rfl
  · simp
  · ext a b
    fin_cases a <;> fin_cases b <;> simp [rot, halfTurn, mul_apply, Fin.sum_univ_three]

theorem rot_axis {E : Matrix (Fin 3) (Fin 3) ℝ} (hE : E = 1 ∨ E = halfTurn) (t : ℝ)
    (w : Fin 3 → ℝ) :
    (rot t * E) *ᵥ crossProduct axisVec w = crossProduct axisVec ((rot t * E) *ᵥ w) := by
  have hE' : E *ᵥ crossProduct axisVec w = crossProduct axisVec (E *ᵥ w) := by
    rcases hE with rfl | rfl
    · simp
    · funext s
      fin_cases s <;> simp [halfTurn, axisVec, cross_apply, mulVec_diagonal]
  have hR : ∀ u, rot t *ᵥ crossProduct axisVec u = crossProduct axisVec (rot t *ᵥ u) := by
    intro u
    funext s
    fin_cases s <;>
      simp [rot, axisVec, cross_apply, mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  rw [← mulVec_mulVec, ← mulVec_mulVec, hE', hR]

theorem frames_cases (i j : Bool × Bool) (x y : Coord) :
    frames i j x y = 1 ∨ frames i j x y = halfTurn := by
  unfold frames
  split_ifs
  · exact .inl rfl
  · exact .inr rfl

/-- The bundle of `spheres` in the frames turned about the axis by the angle `x₀`. -/
def twisted : ConeBundle (OnePoint ℂ × OnePoint ℂ) surface :=
  { spheres with
    connection := fun _ _ μ => if μ = 0 then -axisVec else 0
    contDiffOn_connection := fun _ _ _ => contDiffOn_const
    transition := fun i j x y => rot (y 0 - x 0) * frames i j x y
    transition_mem := fun i j x hx y hy h hS =>
      mul_mem (rot_mem _) (spheres.transition_mem i j x hx y hy h hS)
    transition_self := fun i x hx hS => by
      obtain ⟨h1, h2⟩ := spheres.transition_self i x hx hS
      have hτ : coverInvolution x 0 = x 0 := rfl
      change frames i i x x = 1 at h1
      change frames i i x (coverInvolution x) = halfTurn at h2
      constructor
      · simp [h1, rot_zero]
      · simp [h2, hτ, rot_zero, spheres]
    transition_comp := fun i j l x hx y hy z hz hxy hyz hS => by
      have h := spheres.transition_comp i j l x hx y hy z hz hxy hyz hS
      change frames j l y z * frames i j x y = frames i l x z at h
      rw [← h, mul_assoc, ← mul_assoc (frames j l y z), ← rot_comm (frames_cases j l y z),
        mul_assoc (rot (y 0 - x 0)), ← mul_assoc (rot (z 0 - y 0)), rot_mul,
        sub_add_sub_cancel]
    exists_lift := fun i j x _ y _ h => by
      obtain ⟨U, φ, E, hE, hU, hxU, hφx, hφ, hall⟩ := exists_lift_frames h
      have hθ : ContDiffOn ℝ ∞ (fun r => φ r 0 - r 0) U :=
        ((contDiff_apply ℝ ℝ (0 : Fin 4)).comp_contDiffOn hφ).sub
          (contDiff_apply ℝ ℝ (0 : Fin 4)).contDiffOn
      refine ⟨U, φ, fun r => rot (φ r 0 - r 0) * E, hU, hxU, Set.subset_univ _, hφx,
        Set.mapsTo_univ _ _, hφ, fun a b => ?_,
        fun r hr => ⟨(hall r hr).1, (hall r hr).2.1, ?_, (hall r hr).2.2.2, fun μ v => ?_⟩⟩
      · have hc := Real.contDiff_cos.comp_contDiffOn hθ
        have hs := Real.contDiff_sin.comp_contDiffOn hθ
        simp only [mul_apply, Fin.sum_univ_three]
        fin_cases a <;> fin_cases b <;> simp [rot] <;>
          fun_prop (disch := assumption)
      · intro hS
        rw [(hall r hr).2.2.1 hS]
      · have hd : HasFDerivAt (fun s => φ s 0 - s 0)
            ((ContinuousLinearMap.proj 0).comp (fderiv ℝ φ r) - ContinuousLinearMap.proj 0) r := by
          refine HasFDerivAt.sub ?_ (hasFDerivAt_apply 0 r)
          exact (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 4) (φ r)).comp r
            ((hφ.contDiffAt (hU.mem_nhds hr)).differentiableAt (by simp)).hasFDerivAt
        have hp : partialDeriv μ (fun s => (rot (φ s 0 - s 0) * E) *ᵥ v) r =
            (jacobian φ r 0 μ - if μ = 0 then 1 else 0) •
              crossProduct axisVec ((rot (φ r 0 - r 0) * E) *ᵥ v) := by
          have hvec : HasFDerivAt (fun s => (rot (φ s 0 - s 0) * E) *ᵥ v)
              (((ContinuousLinearMap.proj 0).comp (fderiv ℝ φ r) -
                ContinuousLinearMap.proj 0).smulRight
                  (crossProduct axisVec ((rot (φ r 0 - r 0) * E) *ᵥ v))) r := by
            simp only [← mulVec_mulVec]
            refine hasFDerivAt_pi'.2 fun s => ?_
            have hc := hd.cos
            have hs := hd.sin
            have key : ∀ (a b : ℝ) (t : ℝ),
                (rot t *ᵥ (![a, b, (E *ᵥ v) 2])) = ![Real.cos t * a - Real.sin t * b,
                  Real.sin t * a + Real.cos t * b, (E *ᵥ v) 2] := fun a b t => by
              funext u; fin_cases u <;> simp [rot, mulVec, dotProduct, Fin.sum_univ_three] <;> ring
            have ev : (![(E *ᵥ v) 0, (E *ᵥ v) 1, (E *ᵥ v) 2]) = E *ᵥ v := by
              funext u; fin_cases u <;> rfl
            rw [← ev]
            simp only [key]
            fin_cases s
            · refine ((hc.mul_const _).sub (hs.mul_const _)).congr_fderiv ?_
              ext u; simp [axisVec, cross_apply]; ring
            · refine ((hs.mul_const _).add (hc.mul_const _)).congr_fderiv ?_
              ext u; simp [axisVec, cross_apply]; ring
            · refine (hasFDerivAt_const _ r).congr_fderiv ?_
              ext u; simp [axisVec, cross_apply]
          rw [partialDeriv, hvec.fderiv]
          simp [jacobian, Pi.single_apply, eq_comm]
        rw [hp, Finset.sum_eq_single 0 (fun ν _ hν => by simp [hν])
          fun h0 => absurd (Finset.mem_univ _) h0]
        simp only [↓reduceIte]
        split_ifs with hμ <;>
          simp only [map_neg, map_zero, smul_neg, LinearMap.neg_apply, LinearMap.smul_apply,
            map_smul, LinearMap.zero_apply, mulVec_neg, mulVec_zero, rot_axis hE, sub_zero] <;>
          module }

/-- A model connection of holonomy parameter `1/4`: the half turn is the rotation by `4π/4` about
the axis, all changes of frames fix the axis, and the connection is along it, in the standard
frames and in turned frames, in which it is not zero. -/
theorem exists_coneBundle_model :
    halfTurn = rot (4 * Real.pi * (1 / 4)) ∧
      ∃ B : ConeBundle (OnePoint ℂ × OnePoint ℂ) surface,
        (∃ i x μ, B.connection i x μ ≠ 0) ∧ (∀ i, B.reflection i = halfTurn) ∧
          ∀ i j x y, B.transition i j x y *ᵥ axisVec = axisVec ∧
            ∀ μ, crossProduct (B.connection i x μ) axisVec = 0 := by
  refine ⟨?_, twisted, ⟨(false, false), 0, 0, fun e => ?_⟩, fun _ => rfl, fun i j x y => ⟨?_, fun μ => ?_⟩⟩
  · rw [show 4 * Real.pi * (1 / 4) = Real.pi by ring]
    ext a b; fin_cases a <;> fin_cases b <;> simp [rot, halfTurn]
  · have := congrFun e 2
    simp [twisted, axisVec] at this
  · change (rot _ * frames i j x y) *ᵥ axisVec = axisVec
    rcases frames_cases i j x y with e | e <;> rw [e] <;> funext s <;> fin_cases s <;>
      simp [rot, halfTurn, axisVec, mulVec, dotProduct, mul_apply, Fin.sum_univ_three]
  · change crossProduct (if μ = 0 then -axisVec else 0) axisVec = 0
    split_ifs
    · funext s; fin_cases s <;> simp [axisVec, cross_apply]
    · simp

/-- A rotation of order two has diagonal sum `-1`. -/
theorem trace_involution {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (h2 : R * R = 1) (h1 : R ≠ 1) :
    R.trace = -1 := by
  obtain ⟨ho, hd⟩ := mem_specialOrthogonalGroup_iff.1 hR
  have ht : Rᵀ = R := by
    calc Rᵀ = Rᵀ * (R * R) := by rw [h2, mul_one]
      _ = R := by rw [← mul_assoc, (mem_orthogonalGroup_iff' _ _).1 ho, one_mul]
  have ha : R.adjugate = R := by
    calc R.adjugate = R.adjugate * (R * R) := by rw [h2, mul_one]
      _ = R := by rw [← mul_assoc, adjugate_mul, hd, one_smul, one_mul]
  have e := fun a b => congrFun (congrFun h2 a) b
  have e00 := e 0 0
  have e11 := e 1 1
  have e22 := e 2 2
  have s01 := congrFun (congrFun ht 0) 1
  have s02 := congrFun (congrFun ht 0) 2
  have s12 := congrFun (congrFun ht 1) 2
  have a00 := congrFun (congrFun ha 0) 0
  have a11 := congrFun (congrFun ha 1) 1
  have a22 := congrFun (congrFun ha 2) 2
  simp [mul_apply, Fin.sum_univ_three] at e00 e11 e22
  simp at s01 s02 s12
  rw [adjugate_fin_three] at a00 a11 a22
  simp at a00 a11 a22
  rw [s01] at e11
  rw [s02] at e22
  rw [s12] at e22
  rw [s01, s02] at e00
  rw [s12] at e11
  have hq : (R.trace + 1) * (R.trace - 3) = 0 := by
    simp only [Matrix.trace, diag_apply, Fin.sum_univ_three]
    rw [s01] at a22
    rw [s02] at a11
    rw [s12] at a00
    nlinarith
  rcases mul_eq_zero.1 hq with h | h
  · linarith
  · exfalso
    simp only [Matrix.trace, diag_apply, Fin.sum_univ_three] at h
    have b0 : R 0 0 ≤ 1 := by nlinarith [sq_nonneg (R 0 1), sq_nonneg (R 0 2)]
    have b1 : R 1 1 ≤ 1 := by nlinarith [sq_nonneg (R 0 1), sq_nonneg (R 1 2)]
    have b2 : R 2 2 ≤ 1 := by nlinarith [sq_nonneg (R 0 2), sq_nonneg (R 1 2)]
    have d0 : R 0 0 = 1 := by linarith
    have d1 : R 1 1 = 1 := by linarith
    have d2 : R 2 2 = 1 := by linarith
    rw [d0] at e00
    rw [d2] at e22
    have z01 : R 0 1 = 0 := by nlinarith [sq_nonneg (R 0 1), sq_nonneg (R 0 2)]
    have z02 : R 0 2 = 0 := by nlinarith [sq_nonneg (R 0 1), sq_nonneg (R 0 2)]
    have z12 : R 1 2 = 0 := by nlinarith [sq_nonneg (R 0 2), sq_nonneg (R 1 2)]
    apply h1
    rw [eta_fin_three R, one_fin_three, s01, s02, s12, d0, d1, d2, z01, z02, z12]

/-- Where a chart meets the surface the covering involution acts on the fibre as a half turn: a
rotation of order two, of diagonal sum `-1`. -/
theorem reflection_isHalfTurn {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {S : Set X} (B : ConeBundle X S) (i : B.Index) (y : Coord) (hy : y ∈ B.domain i)
    (hS : B.chart i y ∈ S) :
    B.reflection i * B.reflection i = 1 ∧ (B.reflection i).trace = -1 ∧
      (B.reflection i).det = 1 := by
  obtain ⟨h2, h3⟩ := (B.chart_mem_iff i y hy).1 hS
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (B.isOpen_domain i) y hy
  let t : ℝ := min (ε / 2) 1
  have ht : 0 < t := lt_min (by linarith) one_pos
  let x : Coord := ![y 0, y 1, t, 0]
  have hxy : branchedCover x = y + Pi.single 2 (t ^ 2) := by
    funext s; fin_cases s <;> simp [x, branchedCover, h2, h3]
  have hx : x ∈ branchedCover ⁻¹' B.domain i := by
    rw [Set.mem_preimage, hxy]
    refine hball ?_
    rw [Metric.mem_ball, dist_self_add_left, Pi.norm_single, Real.norm_of_nonneg (sq_nonneg t)]
    calc t ^ 2 ≤ t := by nlinarith [min_le_right (ε / 2) 1]
      _ ≤ ε / 2 := min_le_left _ _
      _ < ε := by linarith
  have hnS : B.chart i (branchedCover x) ∉ S := fun e => by
    have := ((B.chart_mem_iff i _ hx).1 e).1
    simp [x, branchedCover] at this
    exact ht.ne' this
  have hττ : coverInvolution (coverInvolution x) = x := by
    funext s; fin_cases s <;> simp [coverInvolution]
  have hcov : branchedCover (coverInvolution x) = branchedCover x := by
    funext s; fin_cases s <;> simp [coverInvolution, branchedCover]
  have hτ : coverInvolution x ∈ branchedCover ⁻¹' B.domain i := by
    rw [Set.mem_preimage, hcov]; exact hx
  have hSO : B.reflection i ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
    rw [← (B.transition_self i x hx hnS).2]
    exact B.transition_mem i i x hx _ hτ (by rw [hcov]) hnS
  have hR : B.reflection i * B.reflection i = 1 := by
    have h := B.transition_comp i i i x hx _ hτ x hx (by rw [hcov]) (by rw [hcov]) hnS
    have hb := (B.transition_self i (coverInvolution x) hτ (by rw [hcov]; exact hnS)).2
    rw [hττ] at hb
    rwa [hb, (B.transition_self i x hx hnS).2, (B.transition_self i x hx hnS).1] at h
  exact ⟨hR, trace_involution hSO hR (B.reflection_ne_one i ⟨y, hy, h2, h3⟩),
    (mem_specialOrthogonalGroup_iff.1 hSO).2⟩

end

end ConeBundleSanity
