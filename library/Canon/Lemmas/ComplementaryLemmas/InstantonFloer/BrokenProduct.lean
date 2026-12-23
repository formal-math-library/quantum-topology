/-
The cylinder over a closed manifold with a closed subset taken out, and its product metrics.
-/
import Canon.Lemmas.ComplementaryLemmas.Manifold.ConeAngleSum
import Canon.Lemmas.Manifold.BilinearFormSection
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.LocalDiffeomorphCodRestrict
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian

/-!
# Stretched metrics on a cylinder

Let `K` be a closed subset of a manifold `Y`.  On the part of `ℝ × Y` off `ℝ × K` there are the
metrics `h(t) dt² + a`, for a metric `a` of `Y` off `K`.

## Main definitions

* `ComplementaryLemmas.offSlice`, `ComplementaryLemmas.offCylinder`: the complements in `Y` and in `ℝ × Y`.
* `ComplementaryLemmas.cylinderShift`: the map `(t, y) ↦ (t + c, y)` of the one cylinder into the other.
* `ComplementaryLemmas.lineForm h a`: the form `h(t) dt² + a`.
-/

open Set Filter Bundle Topology TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas

open Manifold

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] {K : Set Y}

/-- The complement of a closed subset. -/
abbrev offSlice (hK : IsClosed K) : Opens Y := ⟨Kᶜ, hK.isOpen_compl⟩

/-- The complement of the cylinder over a closed subset. -/
abbrev offCylinder (hK : IsClosed K) : Opens (ℝ × Y) :=
  ⟨(univ ×ˢ K)ᶜ, (isClosed_univ.prod hK).isOpen_compl⟩

/-- The map `(t, y) ↦ (t + c, y)` of the cylinder over the complement of `K`. -/
def cylinderShift (hK : IsClosed K) (c : ℝ) (p : ℝ × offSlice hK) : offCylinder hK :=
  ⟨(p.1 + c, p.2.1), fun h => p.2.2 h.2⟩

variable (hK : IsClosed K) (c : ℝ)

/-- The map `cylinderShift` is injective. -/
theorem injective_cylinderShift : Function.Injective (cylinderShift hK c) := fun p q h => by
  have h1 := congrArg Subtype.val h
  exact Prod.ext (add_right_cancel (congrArg Prod.fst h1)) (Subtype.ext (congrArg Prod.snd h1))

/-- The image of the part of the cylinder over a set of times. -/
theorem image_cylinderShift (D : Set ℝ) :
    cylinderShift hK c '' (D ×ˢ univ) = {x | x.1.1 - c ∈ D} := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    simpa [cylinderShift] using hp.1
  · exact fun hx => ⟨(x.1.1 - c, ⟨x.1.2, fun h => x.2 ⟨trivial, h⟩⟩), ⟨hx, trivial⟩,
      Subtype.ext (Prod.ext (sub_add_cancel _ _) rfl)⟩

/-- The map `cylinderShift`, as a map into `ℝ × Y`, is a local diffeomorphism. -/
theorem isLocalDiffeomorph_val_cylinderShift :
    IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
      fun p : ℝ × offSlice hK => (p.1 + c, (p.2 : Y)) := fun p =>
  (IsLocalDiffeomorph.prodMap (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph
    (isLocalDiffeomorph_subtype_val (I := I) (offSlice hK)) p).comp _ _
    ((lineShift I Y c).isLocalDiffeomorph _)

/-- The map `cylinderShift` is a local diffeomorphism. -/
theorem isLocalDiffeomorph_cylinderShift :
    IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞ (cylinderShift hK c) :=
  isLocalDiffeomorph_codRestrict_opens (isLocalDiffeomorph_val_cylinderShift hK c) (offCylinder hK)
    fun p h => p.2.2 h.2

/-! ### The metrics -/

/-- The form `h(t) dt² + a` on `ℝ × Y`. -/
def lineForm (h : ℝ → ℝ) (a : ∀ y : Y, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
    (x : ℝ × Y) : ℝ × F →L[ℝ] ℝ × F →L[ℝ] ℝ :=
  h x.1 • (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (ContinuousLinearMap.fst ℝ ℝ F)
      (ContinuousLinearMap.fst ℝ ℝ F) +
    (show F →L[ℝ] F →L[ℝ] ℝ from a x.2).bilinearComp (ContinuousLinearMap.snd ℝ ℝ F)
      (ContinuousLinearMap.snd ℝ ℝ F)

/-- The value of the form `h(t) dt² + a`. -/
theorem lineForm_apply (h : ℝ → ℝ)
    (a : ∀ y : Y, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) (x : ℝ × Y) (v w : ℝ × F) :
    lineForm h a x v w = h x.1 * (v.1 * w.1) + a x.2 v.2 w.2 := rfl

/-- The form `h(t) dt² + a` on the complement of the cylinder over `K`. -/
def offForm (h : ℝ → ℝ) (a : ∀ y : Y, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
    (x : offCylinder hK) : ℝ × F →L[ℝ] ℝ × F →L[ℝ] ℝ :=
  pullbackForms (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) (fun x => (lineForm h a x :)) Subtype.val x

/-- The metric `a` on the complement of `K`. -/
def sliceForm (a : ∀ y : Y, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) (y : offSlice hK) :
    F →L[ℝ] F →L[ℝ] ℝ :=
  pullbackForms I I a Subtype.val y

/-- The form `h(t) dt² + a` in the coordinates of `cylinderShift`. -/
theorem offForm_cylinderShift (h : ℝ → ℝ)
    (a : ∀ y : Y, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) (t : ℝ) (y : offSlice hK)
    (v w : ℝ × F) :
    offForm hK h a (cylinderShift hK c (t, y))
      (mfderiv (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) (cylinderShift hK c) (t, y) v)
      (mfderiv (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) (cylinderShift hK c) (t, y) w) =
      h (t + c) * (v.1 * w.1) + sliceForm hK a y v.2 w.2 := by
  have hd : ∀ u : ℝ × F, (mfderiv (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I)
      (Subtype.val : offCylinder hK → ℝ × Y) (cylinderShift hK c (t, y))
      (mfderiv (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) (cylinderShift hK c) (t, y) u) : ℝ × F) =
        (u.1, mfderiv I I (Subtype.val : offSlice hK → Y) y u.2) := fun u => by
    have h1 := mfderiv_comp_apply (t, y)
      ((isLocalDiffeomorph_subtype_val (I := 𝓘(ℝ, ℝ).prod I) (n := ∞)
        (offCylinder hK)).mdifferentiable (by simp) (cylinderShift hK c (t, y)))
      ((isLocalDiffeomorph_cylinderShift (I := I) hK c).mdifferentiable (by simp) (t, y)) u
    refine h1.symm.trans ?_
    have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => t + c) t (ContinuousLinearMap.id ℝ ℝ) :=
      ((hasFDerivAt_id t).add_const c).hasMFDerivAt
    have h3 := mfderiv_prodMap (p := (t, y)) h2.mdifferentiableAt
      ((isLocalDiffeomorph_subtype_val (I := I) (n := ∞) (offSlice hK)).mdifferentiable
        (by simp) y)
    rw [h2.mfderiv] at h3
    exact congrArg (fun L : ℝ × F →L[ℝ] ℝ × F => L u) h3
  exact congrArg₂ (fun a' b' : ℝ × F => (lineForm h a (t + c, (y : Y)) a' b' : ℝ)) (hd v) (hd w)

/-- The metric `a` is positive on the complement of `K`, if it is singular at most along a subset of
`K`. -/
theorem sliceForm_pos [IsManifold I ∞ Y] [BoundarylessManifold I Y] {k : ℕ} {K' : Set Y}
    {a : ∀ y : Y, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ}
    (ha : IsConeAnglePiMetric k I K' a) (hK' : K' ⊆ K) (y : offSlice hK) (v : F) (hv : v ≠ 0) :
    0 < sliceForm hK a y v v :=
  ha.pos y.1 ⟨by rw [I.interior_eq_univ]; trivial, fun h => y.2 (hK' h)⟩ _ fun h =>
    hv (((isLocalDiffeomorph_subtype_val (I := I) (n := ∞) (offSlice
      hK)).mfderivToContinuousLinearEquiv (by simp) y).injective (h.trans (map_zero _).symm))

/-- The metric `a` on the complement of `K` as a Riemannian metric, if it is singular at most along
a subset of `K`. -/
def sliceMetric [FiniteDimensional ℝ F] [IsManifold I ∞ Y] [BoundarylessManifold I Y] {k : ℕ}
    {K' : Set Y} {a : ∀ y : Y, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ}
    (ha : IsConeAnglePiMetric k I K' a) (hK' : K' ⊆ K) :
    ContMDiffRiemannianMetric I ∞ F (fun y : offSlice hK => TangentSpace I y) where
  inner y := (sliceForm hK a y :)
  symm y _ _ := ha.symm y.1 ⟨by rw [I.interior_eq_univ]; trivial, fun h => y.2 (hK' h)⟩ _ _
  pos y v hv := sliceForm_pos hK ha hK' y v hv
  isVonNBounded y :=
    (isVonNBounded_setOf_posDef_lt_one (sliceForm hK a y) (sliceForm_pos hK ha hK' y) :)
  contMDiff y := contMDiffWithinAt_univ.1 (contMDiffWithinAt_pullbackForms
    (ha.contMDiffOn y.1 ⟨by rw [I.interior_eq_univ]; trivial, fun h => y.2 (hK' h)⟩)
    (isLocalDiffeomorph_subtype_val (I := I) (n := ∞) (offSlice hK)).contMDiff.contMDiffAt
    fun z _ => ⟨by rw [I.interior_eq_univ]; trivial, fun h => z.2 (hK' h)⟩)

/-- The form `c(t) dt²` on `ℝ × Y`. -/
def timeForm (c : ℝ → ℝ) (x : ℝ × Y) : ℝ × F →L[ℝ] ℝ × F →L[ℝ] ℝ :=
  c x.1 • (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (ContinuousLinearMap.fst ℝ ℝ F)
    (ContinuousLinearMap.fst ℝ ℝ F)

/-- The form `c(t) dt²` is smooth. -/
theorem contMDiff_timeForm [IsManifold I ∞ Y] {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, ℝ × F →L[ℝ] ℝ × F →L[ℝ] ℝ)) ∞
      fun x : ℝ × Y => TotalSpace.mk' (ℝ × F →L[ℝ] ℝ × F →L[ℝ] ℝ)
        (E := fun x : ℝ × Y => TangentSpace (𝓘(ℝ, ℝ).prod I) x →L[ℝ]
          TangentSpace (𝓘(ℝ, ℝ).prod I) x →L[ℝ] ℝ) x (timeForm (F := F) c x :) := by
  set β : ∀ t : ℝ, TangentSpace 𝓘(ℝ, ℝ) t →L[ℝ] TangentSpace 𝓘(ℝ, ℝ) t →L[ℝ] ℝ := fun t =>
    (c t • ContinuousLinearMap.mul ℝ ℝ :)
  have hβ : ∀ x : ℝ × Y, pullbackForms (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) β Prod.fst x = timeForm c x :=
    fun x => ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => by
      have e : ∀ u : ℝ × F, (mfderiv (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (Prod.fst : ℝ × Y → ℝ) x u : ℝ) =
          u.1 := fun u => by
        rw [mfderiv_fst]
        rfl
      exact congrArg₂ (fun a b : ℝ => c x.1 * (a * b)) (e v) (e w)
  intro x
  have h := contMDiffWithinAt_univ.1 (contMDiffWithinAt_pullbackForms (I := 𝓘(ℝ, ℝ).prod I)
    (f := (Prod.fst : ℝ × Y → ℝ)) (y₀ := x) (t := univ) ((contMDiff_bilinearFormSection_iff _).2
      (contDiff_smul_bilinearForm hc (ContinuousLinearMap.mul ℝ
        ℝ))).contMDiffAt.contMDiffWithinAt contMDiffAt_fst (mapsTo_univ _ _))
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun y => congrArg (TotalSpace.mk' _ y)
    (hβ y).symm)

/-- **Stretching in the direction of the line.**  If `dt² + a` has cone angle `π` along `S`, then so
has `h(t) dt² + a` for every smooth `h ≥ 1`. -/
theorem isConeAnglePiMetric_lineForm [IsManifold I ∞ Y] {k : ℕ} {S : Set (ℝ × Y)}
    {a : ∀ y : Y, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ}
    (ha : IsConeAnglePiMetric k (𝓘(ℝ, ℝ).prod I) S fun x => (lineForm (fun _ => 1) a x :))
    {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (h1 : ∀ t, 1 ≤ h t) :
    IsConeAnglePiMetric k (𝓘(ℝ, ℝ).prod I) S fun x => (lineForm h a x :) := by
  have key := isConeAnglePiMetric_add ha (contMDiff_timeForm (I := I) (hh.sub contDiff_const))
    (fun x v w => congrArg ((h x.1 - 1) * ·) (mul_comm _ _))
    fun x v => mul_nonneg (sub_nonneg.2 (h1 _)) (mul_self_nonneg _)
  have e : ∀ x : ℝ × Y, lineForm h a x = lineForm (fun _ => 1) a x +
      timeForm (fun t => h t - 1) x := fun x =>
    ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w =>
      (show ∀ r c d : ℝ, c * d + r = 1 * d + r + (c - 1) * d from fun r c d => by ring)
        (a x.2 v.2 w.2) (h x.1) (v.1 * w.1)
  exact (funext e : (fun x : ℝ × Y => lineForm h a x) = _) ▸ key

/-- For a smooth metric `a` the metric `h(t) dt² + a` is smooth. -/
theorem isConeAnglePiMetric_empty_lineForm [IsManifold I ∞ Y] [BoundarylessManifold I Y] {k : ℕ}
    (l : ℕ) {a : ∀ y : Y, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ}
    (ha : IsConeAnglePiMetric k I ∅ a) {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (h1 : ∀ t, 0 < h t) :
    IsConeAnglePiMetric l (𝓘(ℝ, ℝ).prod I) ∅ fun x : ℝ × Y => (lineForm h a x :) := by
  have hi : ∀ y : Y, y ∈ I.interior Y \ ∅ := fun y => ⟨by rw [I.interior_eq_univ]; trivial, id⟩
  refine ⟨fun x _ => ?_, fun x _ v w => ?_, fun x _ v hv => ?_, fun p hp => hp.2.elim⟩
  · have e : ∀ x : ℝ × Y, lineForm h a x = timeForm h x +
        pullbackForms (𝓘(ℝ, ℝ).prod I) I a Prod.snd x := fun x =>
      ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => by
        have e : ∀ u : ℝ × F, (mfderiv (𝓘(ℝ, ℝ).prod I) I (Prod.snd : ℝ × Y → Y) x u : F) = u.2 :=
          fun u => by
            rw [mfderiv_snd]
            rfl
        exact congrArg (h x.1 * (v.1 * w.1) + ·)
          (congrArg₂ (fun r s : F => (a x.2 r s : ℝ)) (e v) (e w)).symm
    have h2 := contMDiffWithinAt_pullbackForms (I := 𝓘(ℝ, ℝ).prod I) (f := (Prod.snd : ℝ × Y → Y))
      (y₀ := x) (s := univ) (ha.contMDiffOn x.2 (hi _)) contMDiffAt_snd fun y _ => hi y.2
    have h3 := (contMDiffWithinAt_univ.2 (contMDiff_timeForm (I := I) hh x)).add_section h2
    refine ContMDiffWithinAt.mono ?_ (subset_univ _)
    simp only [e]
    exact h3
  · exact congrArg₂ (fun r s => h x.1 * r + s) (mul_comm _ _) (ha.symm x.2 (hi _) _ _)
  · change 0 < h x.1 * (v.1 * v.1) + a x.2 v.2 v.2
    rcases eq_or_ne v.2 0 with h2 | h2
    · have h3 : v.1 ≠ 0 := fun h3 => hv (Prod.ext h3 h2)
      exact add_pos_of_pos_of_nonneg (mul_pos (h1 _) (mul_self_pos.2 h3))
        ((congrArg (fun u : F => (a x.2 u u : ℝ)) h2).trans (map_zero _)).ge
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (h1 _).le (mul_self_nonneg _))
        (ha.pos x.2 (hi _) _ h2)

/-- The points off the singular set of a metric of cone angle `π` are dense. -/
theorem dense_compl_of_isConeAnglePiMetric [IsManifold I ∞ Y] [BoundarylessManifold I Y] {k : ℕ}
    {a : ∀ y : Y, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ}
    (ha : IsConeAnglePiMetric k I K a) : Dense Kᶜ := fun y => by
  by_cases hy : y ∈ K
  · obtain ⟨V, ψ, -, hV, h0, hψ0, -, -, -, hsm, -, hmem, -⟩ :=
      ha.exists_chart y ⟨by rw [I.interior_eq_univ]; trivial, hy⟩
    have ht : Tendsto (fun t : ℝ => ((0, (t : ℂ)) : EuclideanSpace ℝ (Fin k) × ℂ)) (𝓝[≠] 0)
        (𝓝 0) :=
      ((by fun_prop : Continuous fun t : ℝ =>
        ((0, (t : ℂ)) : EuclideanSpace ℝ (Fin k) × ℂ)).tendsto' 0 0 (by simp)).mono_left
          nhdsWithin_le_nhds
    refine mem_closure_of_tendsto (hψ0 ▸ (hsm.continuousOn.continuousAt (hV.mem_nhds h0)).tendsto.comp
      ht) ?_
    filter_upwards [ht.eventually (hV.mem_nhds h0), self_mem_nhdsWithin] with t h1 h2 h3
    exact h2 (Complex.ofReal_eq_zero.1 ((hmem _ h1).1 h3))
  · exact subset_closure hy

/-! ### The factor of a broken metric -/

/-- A factor `h` with `h(t) = 1 / t²` near `t = 0` and `h(t) = 1` for `1 ≤ |t|`. -/
def breakFactor (t : ℝ) : ℝ :=
  1 + Real.smoothTransition (3 - 4 * t ^ 2) * ((t ^ 2)⁻¹ - 1)

/-- Near `t = 0` the factor is `1 / t²`. -/
theorem breakFactor_of_abs_lt {t : ℝ} (h : |t| < 1 / 2) : breakFactor t = (t ^ 2)⁻¹ := by
  have h1 : t ^ 2 < 1 / 4 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg t]
  rw [breakFactor, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

/-- Far from `t = 0` the factor is `1`. -/
theorem breakFactor_of_one_le {t : ℝ} (h : 1 ≤ |t|) : breakFactor t = 1 := by
  have h1 : 1 ≤ t ^ 2 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg t]
  rw [breakFactor, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, add_zero]

/-- Near every time other than `0` the factor agrees with a smooth one that is at least `1`. -/
theorem exists_eventuallyEq_breakFactor {t₀ : ℝ} (h₀ : t₀ ≠ 0) :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ (∀ t, 1 ≤ h t) ∧ h =ᶠ[𝓝 t₀] breakFactor := by
  have h2 : 0 < t₀ ^ 2 := by positivity
  refine ⟨fun t => 1 + Real.smoothTransition (4 * t ^ 2 / t₀ ^ 2 - 1) *
    (Real.smoothTransition (3 - 4 * t ^ 2) * ((t ^ 2)⁻¹ - 1)), ?_, fun t => ?_, ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun t => ?_
    rcases eq_or_ne t 0 with rfl | ht
    · refine (contDiffAt_const (c := 1)).congr_of_eventuallyEq ?_
      have : ∀ᶠ t : ℝ in 𝓝 0, 4 * t ^ 2 / t₀ ^ 2 - 1 < 0 :=
        (Continuous.tendsto' (by fun_prop) 0 (-1) (by simp)).eventually_lt_const (by norm_num)
      filter_upwards [this] with t ht
      rw [Real.smoothTransition.zero_of_nonpos ht.le, zero_mul, add_zero]
    · have h3 : ContDiffAt ℝ ∞ (fun t : ℝ => (t ^ 2)⁻¹) t :=
        (contDiffAt_id.pow 2).inv (pow_ne_zero 2 ht)
      have h4 : ContDiffAt ℝ ∞ (fun t : ℝ => Real.smoothTransition (4 * t ^ 2 / t₀ ^ 2 - 1)) t :=
        (Real.smoothTransition.contDiff.comp (((contDiff_const.mul (contDiff_id.pow
          2)).div_const _).sub contDiff_const)).contDiffAt
      have h5 : ContDiffAt ℝ ∞ (fun t : ℝ => Real.smoothTransition (3 - 4 * t ^ 2)) t :=
        (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul
          (contDiff_id.pow 2)))).contDiffAt
      exact contDiffAt_const.add (h4.mul (h5.mul (h3.sub contDiffAt_const)))
  · refine le_add_of_nonneg_right ?_
    rcases eq_or_ne t 0 with rfl | ht
    · rw [Real.smoothTransition.zero_of_nonpos (by simp), zero_mul]
    refine mul_nonneg (Real.smoothTransition.nonneg _) ?_
    rcases le_total 1 (t ^ 2) with h3 | h3
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
    · exact mul_nonneg (Real.smoothTransition.nonneg _)
        (sub_nonneg.2 ((one_le_inv₀ (by positivity)).2 h3))
  · have : ∀ᶠ t : ℝ in 𝓝 t₀, 1 < 4 * t ^ 2 / t₀ ^ 2 - 1 :=
      (Continuous.tendsto' (by fun_prop) t₀ 3 (by field_simp; norm_num)).eventually_const_lt
        (by norm_num)
    filter_upwards [this] with t ht
    rw [Real.smoothTransition.one_of_one_le ht.le, one_mul, breakFactor]

/-! ### The cut and the ends -/

variable (B : Set (Fin 1))

/-- The cut along the slice at the time `0`, for `0 ∈ B`, and no cut otherwise. -/
def zeroSlice : Set (ℝ × Y) :=
  Subtype.val '' ⋃ i ∈ B, range fun y => (fun _ : Fin 1 => cylinderShift hK 0) i (0, y)

/-- The points of the cut. -/
theorem mem_zeroSlice {x : ℝ × Y} : x ∈ zeroSlice hK B ↔ x.1 = 0 ∧ x.2 ∉ K ∧ 0 ∈ B := by
  constructor
  · rintro ⟨_, hx, rfl⟩
    obtain ⟨i, hi, y, rfl⟩ := mem_iUnion₂.1 hx
    exact ⟨add_zero _, y.2, Subsingleton.elim i 0 ▸ hi⟩
  · exact fun hx => ⟨cylinderShift hK 0 (0, ⟨x.2, hx.2.1⟩), mem_iUnion₂.2 ⟨0, hx.2.2, _, rfl⟩,
      Prod.ext ((add_zero _).trans hx.1.symm) rfl⟩

/-- A point of the closure of the cut has the time `0`. -/
theorem of_mem_closure_zeroSlice {x : ℝ × Y} (hx : x ∈ closure (zeroSlice hK B)) :
    x.1 = 0 ∧ 0 ∈ B := by
  refine ⟨closure_minimal (fun y hy => ((mem_zeroSlice hK B).1 hy).1)
    (isClosed_eq continuous_fst continuous_const) hx, ?_⟩
  obtain ⟨y, hy⟩ := closure_nonempty_iff.1 ⟨x, hx⟩
  exact ((mem_zeroSlice hK B).1 hy).2.2

/-- The closure of the cut is the whole slice at the time `0`. -/
theorem mem_closure_zeroSlice (h : Dense Kᶜ) {x : ℝ × Y} (hx : x.1 = 0) (hB : 0 ∈ B) :
    x ∈ closure (zeroSlice hK B) := by
  have e : {0} ×ˢ Kᶜ ⊆ zeroSlice hK B := fun y hy => (mem_zeroSlice hK B).2 ⟨hy.1, hy.2, hB⟩
  refine closure_mono e ?_
  rw [closure_prod_eq, closure_singleton, h.closure_eq]
  exact ⟨hx, trivial⟩

/-- What is left of a cylinder over a compact manifold, if the ends and a neighbourhood of the cut
are taken away, lies in a compact set. -/
theorem exists_isCompact_cylinder [CompactSpace Y] (T : ℝ) :
    ∃ C : Set (ℝ × Y), IsCompact C ∧ Disjoint C (closure (zeroSlice hK B)) ∧
      Subtype.val '' (cylinderShift hK (-1) '' (Iio (-T) ×ˢ univ) ∪
        cylinderShift hK 1 '' (Ioi T ×ˢ univ) ∪ ⋃ i ∈ B,
          (fun _ => cylinderShift hK 0) i '' ({r | |r| < Real.exp (-T)} ×ˢ univ))ᶜ ⊆ C := by
  refine ⟨(Icc (-T - 1) (T + 1) \ {r | |r| < Real.exp (-T) ∧ 0 ∈ B}) ×ˢ univ,
    (isCompact_Icc.diff ?_).prod isCompact_univ, ?_, ?_⟩
  · exact (isOpen_lt continuous_abs continuous_const).and isOpen_const
  · refine disjoint_left.2 fun x hx hx' => hx.1.2 ⟨?_, (of_mem_closure_zeroSlice hK B hx').2⟩
    rw [(of_mem_closure_zeroSlice hK B hx').1, abs_zero]
    exact Real.exp_pos _
  · rintro _ ⟨x, hx, rfl⟩
    rw [image_cylinderShift, image_cylinderShift] at hx
    simp only [mem_compl_iff, mem_union, not_or, mem_ofPred_eq, mem_Iio, mem_Ioi, not_lt] at hx
    refine ⟨⟨⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩, fun hr => hx.2 ?_⟩, trivial⟩
    refine mem_iUnion₂.2 ⟨0, hr.2, ?_⟩
    show x ∈ cylinderShift hK 0 '' _
    rw [image_cylinderShift]
    simpa using hr.1

end ComplementaryLemmas
