/-
Tests for the unit tangent bundle.
-/
import Canon.Geometry.Manifold.UnitTangentBundle
import Canon.Lemmas.Manifold.HalfSpaceFlatMetric
import Canon.Lemmas.Manifold.HalfSpaceCurve
import Canon.Lemmas.Manifold.ScaledMetric
import Canon.Lemmas.Topology.VectorBundleSum
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Tests for the unit tangent bundle

For a smooth manifold `M` with a Riemannian metric `g`:

* the points of the unit tangent bundle are the tangent vectors of norm one, for the norm that
  `g` gives to the tangent spaces; the zero vectors are not among them; on the line through a
  point `(p, w)` of the unit tangent bundle only `w` and `-w` give points of it; every tangent
  vector that is not zero has exactly one positive multiple in it; the points of the unit
  tangent bundle of the metric `c ^ 2 • g` are those of `g` with the vector divided by `c`;
* the canonical projection of the unit tangent bundle is continuous, and onto when the model
  space is not zero;
* the choice of the metric does not matter: rescaling to length one is a homeomorphism between
  the unit tangent bundles of two metrics, over `M`;
* the canonical lift `t ↦ (α(t), α'(t) / ‖α'(t)‖)` of an immersion `α` of `[0, 1]` is a
  continuous path in the unit tangent bundle.

For the closed half-plane with its flat metric, a surface with one boundary edge:

* the points of the unit tangent bundle are the pairs `(p, w)` with `w` of Euclidean length
  one; `(3/5, 4/5)` gives one at every point and `(1, 1)` gives none; for four times the flat
  metric `(1/2, 0)` gives one and `(1, 0)` gives none;
* the unit tangent bundle is homeomorphic to the product of the half-plane and the circle, by
  `(p, w) ↦ (p, w)`;
* the boundary edge, run through in its two directions, has the canonical lifts
  `t ↦ ((0, t), (0, 1))` and `t ↦ ((0, -t), (0, -1))`; they lie over the boundary and do not
  meet.
-/

namespace Manifold.UnitTangentBundleSanity

open scoped Manifold ContDiff
open Bundle Set

section general

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] (g : ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x))

/-! ### Length one -/

/-- **Norm one.**  With the norm that the metric `g` gives to the tangent spaces,
`‖w‖ = √(g_p(w, w))`, a point `(p, w)` of the tangent bundle is a point of the unit tangent
bundle exactly when `‖w‖ = 1`. -/
theorem exists_eq_iff_norm (v : TangentBundle I M) :
    letI : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    (∃ u : UnitTangentBundle g, u.1 = v) ↔ ‖v.2‖ = 1 := by
  let _ : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  have h : ‖v.2‖ = √(g.inner v.proj v.2 v.2) := norm_eq_sqrt_real_inner v.2
  rw [h, Real.sqrt_eq_one]
  exact ⟨fun ⟨u, hu⟩ => hu ▸ u.2, fun hv => ⟨⟨v, hv⟩, rfl⟩⟩

/-- The zero vector at a point is not a point of the unit tangent bundle. -/
theorem not_exists_eq_zero (p : M) : ¬ ∃ u : UnitTangentBundle g, u.1 = ⟨p, 0⟩ := by
  rintro ⟨u, hu⟩
  have h := u.2
  rw [hu] at h
  simp [IsUnitTangentVector] at h

/-- No point of the unit tangent bundle is a zero vector. -/
theorem ne_zero (u : UnitTangentBundle g) : u.1.2 ≠ 0 := by
  intro h
  have := u.2
  simp [IsUnitTangentVector, h] at this

/-- The multiple `c • w` of a unit tangent vector `w` has `g(c • w, c • w) = c ^ 2`. -/
theorem inner_smul_self (u : UnitTangentBundle g) (c : ℝ) :
    g.inner u.1.proj (c • u.1.2) (c • u.1.2) = c ^ 2 := by
  have h : g.inner u.1.proj u.1.2 u.1.2 = 1 := u.2
  simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, h]
  ring

/-- A tangent vector is a point of the unit tangent bundle exactly when it is a unit tangent
vector. -/
theorem exists_eq_iff (v : TangentBundle I M) :
    (∃ u : UnitTangentBundle g, u.1 = v) ↔ IsUnitTangentVector g v :=
  ⟨fun ⟨u, hu⟩ => hu ▸ u.2, fun hv => ⟨⟨v, hv⟩, rfl⟩⟩

/-- A multiple `c • w` of a point `(p, w)` of the unit tangent bundle is a point of the unit
tangent bundle exactly when `c = 1` or `c = -1`: of the vectors on the line through `w`, only
`w` and `-w` have length one. -/
theorem exists_eq_smul_iff (u : UnitTangentBundle g) (c : ℝ) :
    (∃ u' : UnitTangentBundle g, u'.1 = ⟨u.1.proj, c • u.1.2⟩) ↔ c = 1 ∨ c = -1 := by
  rw [exists_eq_iff]
  change g.inner u.1.proj (c • u.1.2) (c • u.1.2) = 1 ↔ _
  rw [inner_smul_self, ← one_pow 2, sq_eq_sq_iff_eq_or_eq_neg, one_pow]

/-- With `(p, w)` also `(p, -w)` is a point of the unit tangent bundle. -/
theorem exists_eq_neg (u : UnitTangentBundle g) :
    ∃ u' : UnitTangentBundle g, u'.1 = ⟨u.1.proj, -u.1.2⟩ := by
  have h := (exists_eq_smul_iff g u (-1)).2 (Or.inr rfl)
  simpa using h

/-- Every tangent vector `w ≠ 0` has exactly one positive multiple in the unit tangent
bundle. -/
theorem existsUnique_pos_smul (p : M) (w : TangentSpace I p) (hw : w ≠ 0) :
    ∃! c : ℝ, 0 < c ∧ ∃ u : UnitTangentBundle g, u.1 = ⟨p, c • w⟩ := by
  have hpos := g.pos p w hw
  have key : ∀ c : ℝ, g.inner p (c • w) (c • w) = c ^ 2 * g.inner p w w := by
    intro c
    simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring
  refine ⟨(√(g.inner p w w))⁻¹, ⟨by positivity, (exists_eq_iff g _).2 ?_⟩, ?_⟩
  · change g.inner p (_ • w) (_ • w) = 1
    rw [key, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  · rintro c ⟨hc, h⟩
    have h := (exists_eq_iff g _).1 h
    change g.inner p (c • w) (c • w) = 1 at h
    rw [key] at h
    have h2 : c ^ 2 = (g.inner p w w)⁻¹ := eq_inv_of_mul_eq_one_left h
    rw [← Real.sqrt_inv, ← h2, Real.sqrt_sq hc.le]

/-- **Length is measured by the metric.**  For the metric `c ^ 2 • g` with `c ≥ 1`, the points
of the unit tangent bundle are the points `(p, w)` of the unit tangent bundle of `g` with `w`
divided by `c`. -/
theorem exists_eq_scaledMetric_iff (c : ℝ) (hc : 1 ≤ c) (p : M) (w : TangentSpace I p) :
    (∃ u : UnitTangentBundle (scaledMetric g (c ^ 2) (one_le_pow₀ hc)), u.1 = ⟨p, c⁻¹ • w⟩) ↔
      ∃ u : UnitTangentBundle g, u.1 = ⟨p, w⟩ := by
  have hc0 : c ≠ 0 := (zero_lt_one.trans_le hc).ne'
  rw [exists_eq_iff, exists_eq_iff]
  change c ^ 2 * g.inner p (c⁻¹ • w) (c⁻¹ • w) = 1 ↔ g.inner p w w = 1
  simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [show c ^ 2 * (c⁻¹ * (c⁻¹ * g.inner p w w)) = g.inner p w w by field_simp]

/-! ### The projection -/

/-- The canonical projection `(p, w) ↦ p` of the unit tangent bundle is continuous. -/
theorem continuous_proj : Continuous fun u : UnitTangentBundle g => u.1.proj :=
  (FiberBundle.continuous_proj E (TangentSpace I)).comp continuous_subtype_val

/-- When the model space is not zero, the canonical projection of the unit tangent bundle is
onto: there is a unit tangent vector at every point. -/
theorem surjective_proj [Nontrivial E] :
    Function.Surjective fun u : UnitTangentBundle g => u.1.proj := by
  intro p
  obtain ⟨w, hw⟩ := exists_ne (0 : E)
  obtain ⟨c, ⟨-, u, hu⟩, -⟩ := existsUnique_pos_smul g p (w : TangentSpace I p) hw
  exact ⟨u, congrArg TotalSpace.proj hu⟩

/-! ### Rescaling to length one -/

/-- The tangent vector `w / ‖w‖` at the same point, for the length `‖w‖ = √(g_p(w, w))`. -/
noncomputable def rescale (v : TangentBundle I M) : TangentBundle I M :=
  ⟨v.proj, (√(g.inner v.proj v.2 v.2))⁻¹ • v.2⟩

/-- A tangent vector `w ≠ 0`, rescaled, is a point of the unit tangent bundle. -/
theorem exists_eq_rescale (v : TangentBundle I M) (hv : v.2 ≠ 0) :
    ∃ u : UnitTangentBundle g, u.1 = rescale g v := by
  rw [exists_eq_iff]
  have hpos := g.pos v.proj v.2 hv
  change g.inner v.proj (_ • v.2) (_ • v.2) = 1
  simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [← mul_assoc, ← sq, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']

/-- Rescaling does not move a unit tangent vector. -/
theorem rescale_eq_self (u : UnitTangentBundle g) : rescale g u.1 = u.1 := by
  have h : g.inner u.1.proj u.1.2 u.1.2 = 1 := u.2
  simp [rescale, h]

/-- Rescaling for `g` a positive multiple of a unit tangent vector for `g` gives it back. -/
theorem rescale_smul (u : UnitTangentBundle g) {c : ℝ} (hc : 0 < c) :
    rescale g ⟨u.1.proj, c • u.1.2⟩ = u.1 := by
  change (⟨u.1.proj, (√(g.inner u.1.proj (c • u.1.2) (c • u.1.2)))⁻¹ • c • u.1.2⟩ :
    TangentBundle I M) = u.1
  rw [inner_smul_self, Real.sqrt_sq hc.le, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]

/-- The function `(p, w) ↦ g_p(w, w)` on the tangent bundle is continuous. -/
theorem continuous_inner_self :
    Continuous fun v : TangentBundle I M => g.inner v.proj v.2 v.2 := by
  let _ : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  have : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  exact Continuous.inner_bundle (F := E) (E := fun x : M => TangentSpace I x)
    (b := fun v : TangentBundle I M => v.proj) (v := fun v => v.2) (w := fun v => v.2)
    continuous_id continuous_id

/-- Rescaling a continuous family of tangent vectors, none of them zero, gives a continuous
family of tangent vectors. -/
theorem continuous_rescale {Y : Type*} [TopologicalSpace Y] {v : Y → TangentBundle I M}
    (hv : Continuous v) (h0 : ∀ y, (v y).2 ≠ 0) : Continuous fun y => rescale g (v y) := by
  have hc : Continuous fun y => (√(g.inner (v y).proj (v y).2 (v y).2))⁻¹ :=
    (Real.continuous_sqrt.comp ((continuous_inner_self g).comp hv)).inv₀ fun y =>
      (Real.sqrt_pos.2 (g.pos _ _ (h0 y))).ne'
  have h := continuous_totalSpace_sum_smul (F := E) (E := fun x : M => TangentSpace I x)
    (Finset.univ : Finset Unit) (f := fun y => (v y).proj)
    ((FiberBundle.continuous_proj E (TangentSpace I)).comp hv)
    (c := fun _ y => (√(g.inner (v y).proj (v y).2 (v y).2))⁻¹) (v := fun _ y => (v y).2)
    (fun _ _ => hc) (fun _ _ => hv)
  simpa [rescale] using h

/-! ### Any metric will do -/

/-- **The choice of the metric does not matter.**  For two Riemannian metrics `g` and `g'` on
`M`, rescaling to length one for `g'` is a homeomorphism from the unit tangent bundle for `g`
onto the unit tangent bundle for `g'`; it commutes with the projections to `M` and keeps every
vector on its ray. -/
theorem exists_homeomorph (g' : ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x)) :
    ∃ e : UnitTangentBundle g ≃ₜ UnitTangentBundle g', ∀ u, (e u).1 = rescale g' u.1 := by
  have key : ∀ (g₁ g₂ : ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x))
      (u : UnitTangentBundle g₁), rescale g₁ (rescale g₂ u.1) = u.1 := fun g₁ g₂ u =>
    rescale_smul g₁ u (inv_pos.2 (Real.sqrt_pos.2 (g₂.pos _ _ (ne_zero g₁ u))))
  have mem : ∀ (g₁ g₂ : ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x))
      (u : UnitTangentBundle g₁), IsUnitTangentVector g₂ (rescale g₂ u.1) := fun g₁ g₂ u =>
    (exists_eq_iff g₂ _).1 (exists_eq_rescale g₂ u.1 (ne_zero g₁ u))
  exact ⟨{ toFun := fun u => ⟨rescale g' u.1, mem g g' u⟩
           invFun := fun u => ⟨rescale g u.1, mem g' g u⟩
           left_inv := fun u => Subtype.ext (key g g' u)
           right_inv := fun u => Subtype.ext (key g' g u)
           continuous_toFun :=
            (continuous_rescale g' continuous_subtype_val (ne_zero g)).subtype_mk _
           continuous_invFun :=
            (continuous_rescale g continuous_subtype_val (ne_zero g')).subtype_mk _ },
    fun _ => rfl⟩

/-! ### The canonical lift of an immersed arc -/

/-- **The canonical lift.**  Let `α` be an immersion of the interval `[0, 1]` into `M`: a map
of class `C¹` on `[0, 1]` whose velocity `α'(t)` is not zero for any `t` of `[0, 1]`.  Then
`t ↦ (α(t), α'(t) / ‖α'(t)‖)` is a continuous path in the unit tangent bundle. -/
theorem exists_canonicalLift (α : ℝ → M) (hα : ContMDiffOn 𝓘(ℝ, ℝ) I 1 α (Icc 0 1))
    (hα' : ∀ t ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) I α (Icc 0 1) t (1 : ℝ) ≠ 0) :
    ∃ γ : C(Icc (0 : ℝ) 1, UnitTangentBundle g), ∀ t : Icc (0 : ℝ) 1,
      (γ t).1 = rescale g ⟨α t, mfderivWithin 𝓘(ℝ, ℝ) I α (Icc 0 1) t (1 : ℝ)⟩ := by
  have hvel : Continuous fun t : Icc (0 : ℝ) 1 =>
      (⟨α t, mfderivWithin 𝓘(ℝ, ℝ) I α (Icc 0 1) t (1 : ℝ)⟩ : TangentBundle I M) := by
    have h1 := hα.continuousOn_tangentMapWithin le_rfl
      (uniqueMDiffOn_iff_uniqueDiffOn.2 (uniqueDiffOn_Icc zero_lt_one))
    have h2 : Continuous fun t : Icc (0 : ℝ) 1 => (⟨t, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ) :=
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm.continuous.comp
        (continuous_subtype_val.prodMk continuous_const)
    exact h1.comp_continuous h2 fun t => t.2
  exact ⟨⟨fun t => ⟨rescale g ⟨α t, mfderivWithin 𝓘(ℝ, ℝ) I α (Icc 0 1) t (1 : ℝ)⟩,
      (exists_eq_iff g _).1 (exists_eq_rescale g _ (hα' t t.2))⟩,
    (continuous_rescale g hvel fun t => hα' t t.2).subtype_mk _⟩, fun _ => rfl⟩

end general

/-! ### The closed half-plane, a surface with one boundary edge -/

section halfPlane

/-- The plane `ℝ²`. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- The closed half-plane `{x ∈ ℝ² | 0 ≤ x₀}`: a connected surface whose boundary is the one
edge `x₀ = 0`. -/
abbrev HalfPlane : Type := EuclideanHalfSpace 2

/-- The vector part of a tangent vector of the half-plane, a vector of `ℝ²`. -/
def vec (v : TangentBundle (𝓡∂ 2) HalfPlane) : Plane := v.2

/-- The tangent vector of the half-plane at the point `x` with vector part `w`. -/
def tangent (x : HalfPlane) (w : Plane) : TangentBundle (𝓡∂ 2) HalfPlane := ⟨x, w⟩

/-- For the flat metric of the half-plane, the points of the unit tangent bundle are the pairs
`(p, w)` with `w` a vector of `ℝ²` of Euclidean length one. -/
theorem exists_eq_halfPlane_iff (v : TangentBundle (𝓡∂ 2) HalfPlane) :
    (∃ u : UnitTangentBundle (halfSpaceFlatMetric 2), u.1 = v) ↔ ‖vec v‖ = 1 := by
  rw [exists_eq_iff]
  change inner ℝ (vec v) (vec v) = 1 ↔ _
  rw [real_inner_self_eq_norm_sq, pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]

/-- At every point of the half-plane, the vector `(3/5, 4/5)` gives a point of the unit
tangent bundle. -/
theorem exists_eq_three_four (x : HalfPlane) :
    ∃ u : UnitTangentBundle (halfSpaceFlatMetric 2), u.1 = tangent x !₂[3 / 5, 4 / 5] := by
  rw [exists_eq_halfPlane_iff]
  change ‖(!₂[3 / 5, 4 / 5] : Plane)‖ = 1
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
  simp [Fin.sum_univ_two]
  norm_num

/-- At no point of the half-plane does the vector `(1, 1)`, of length `√2`, give a point of
the unit tangent bundle. -/
theorem not_exists_eq_one_one (x : HalfPlane) :
    ¬ ∃ u : UnitTangentBundle (halfSpaceFlatMetric 2), u.1 = tangent x !₂[1, 1] := by
  rw [exists_eq_halfPlane_iff]
  change ¬ ‖(!₂[1, 1] : Plane)‖ = 1
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
  simp [Fin.sum_univ_two]

/-- For four times the flat metric of the half-plane, the vector `(1/2, 0)` gives a point of
the unit tangent bundle at every point. -/
theorem exists_eq_scaled_half (x : HalfPlane) :
    ∃ u : UnitTangentBundle (scaledMetric (halfSpaceFlatMetric 2) 4 (by norm_num)),
      u.1 = tangent x !₂[1 / 2, 0] := by
  rw [exists_eq_iff]
  change 4 * inner ℝ (!₂[1 / 2, 0] : Plane) (!₂[1 / 2, 0] : Plane) = 1
  rw [real_inner_self_eq_norm_sq, EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_two]
  norm_num

/-- For four times the flat metric of the half-plane, the vector `(1, 0)` gives at no point a
point of the unit tangent bundle, although its Euclidean length is one: its length for this
metric is two. -/
theorem not_exists_eq_scaled_one (x : HalfPlane) :
    ¬ ∃ u : UnitTangentBundle (scaledMetric (halfSpaceFlatMetric 2) 4 (by norm_num)),
      u.1 = tangent x !₂[1, 0] := by
  rw [exists_eq_iff]
  change ¬ 4 * inner ℝ (!₂[1, 0] : Plane) (!₂[1, 0] : Plane) = 1
  rw [real_inner_self_eq_norm_sq, EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_two]

/-- **The unit tangent bundle of the half-plane is the half-plane times the circle.**  The
map `(p, w) ↦ (p, w)` is a homeomorphism from the unit tangent bundle of the flat half-plane
onto the product of the half-plane and the unit circle of `ℝ²`; so the fibre of the
projection over each point is a circle. -/
theorem exists_homeomorph_halfPlane :
    ∃ e : UnitTangentBundle (halfSpaceFlatMetric 2) ≃ₜ HalfPlane × Metric.sphere (0 : Plane) 1,
      ∀ u, (e u).1 = u.1.proj ∧ ((e u).2 : Plane) = vec u.1 := by
  have hto : Continuous fun v : TangentBundle (𝓡∂ 2) HalfPlane => (v.proj, vec v) :=
    (tangentBundleModelSpaceHomeomorph (𝓡∂ 2)).continuous
  have hinv : Continuous fun x : HalfPlane × Plane => tangent x.1 x.2 :=
    (tangentBundleModelSpaceHomeomorph (𝓡∂ 2)).symm.continuous
  have hiff : ∀ v : TangentBundle (𝓡∂ 2) HalfPlane,
      IsUnitTangentVector (halfSpaceFlatMetric 2) v ↔ ‖vec v‖ = 1 := fun v =>
    (exists_eq_iff _ v).symm.trans (exists_eq_halfPlane_iff v)
  refine ⟨{ toFun := fun u => (u.1.proj, ⟨vec u.1,
              mem_sphere_zero_iff_norm.2 ((hiff u.1).1 u.2)⟩)
            invFun := fun x => ⟨tangent x.1 x.2.1,
              (hiff _).2 (mem_sphere_zero_iff_norm.1 x.2.2)⟩
            left_inv := fun u => rfl
            right_inv := fun x => rfl
            continuous_toFun := ?_
            continuous_invFun := ?_ }, fun u => ⟨rfl, rfl⟩⟩
  · exact ((continuous_fst.comp hto).comp continuous_subtype_val).prodMk
      (((continuous_snd.comp hto).comp continuous_subtype_val).subtype_mk _)
  · exact (hinv.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _

/-! ### The boundary edge of the half-plane and its canonical lifts -/

/-- The boundary edge `x₀ = 0` of the half-plane, run through in the direction `ε`:
the arc `t ↦ (0, ε t)`. -/
noncomputable def edge (ε t : ℝ) : HalfPlane := ⟨!₂[0, ε * t], by simp⟩

/-- The edge lies on the boundary of the half-plane. -/
theorem edge_mem_boundary (ε t : ℝ) : edge ε t ∈ (𝓡∂ 2).boundary HalfPlane :=
  (mem_boundary_euclideanHalfSpace_iff _).2 (by simp [edge])

/-- The edge, read in `ℝ²`, is the line `t ↦ t • (0, ε)`. -/
theorem coe_edge (ε : ℝ) :
    (fun t : ℝ => ((𝓡∂ 2) (edge ε t) : Plane)) = fun t => t • (!₂[0, ε] : Plane) := by
  funext t
  ext i
  fin_cases i <;> simp [edge, mul_comm]

/-- The velocity of the edge run through in the direction `ε` is the vector `(0, ε)`. -/
theorem mfderivWithin_edge (ε t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (edge ε) (Icc 0 1) t (1 : ℝ) = (!₂[0, ε] : Plane) := by
  have hc : ContDiff ℝ 1 (fun t : ℝ => ((𝓡∂ 2) (edge ε t) : Plane)) := by
    rw [coe_edge]
    exact contDiff_id.smul contDiff_const
  have hmd : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (edge ε) (Icc 0 1) t :=
    ((contMDiffOn_of_model_comp (I := 𝓡∂ 2) (J := 𝓘(ℝ, ℝ)) (k := 1)
      hc.contMDiff.contMDiffOn) t ht).mdifferentiableWithinAt one_ne_zero
  rw [hmd.mfderivWithin]
  simp only [writtenInExtChartAt, extChartAt, chartAt_self_eq, mfld_simps]
  have hd : HasDerivAt (fun t : ℝ => t • (!₂[0, ε] : Plane)) ((1 : ℝ) • (!₂[0, ε] : Plane)) t :=
    (hasDerivAt_id t).smul_const _
  change fderivWithin ℝ (fun t : ℝ => ((𝓡∂ 2) (edge ε t) : Plane)) (Icc 0 1) t 1 = _
  rw [coe_edge, hd.hasFDerivAt.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
  simp

/-- **The canonical lifts of the boundary edge.**  The edge of the half-plane, run through in
the direction `ε = 1` or `ε = -1`, is an immersed arc; its canonical lift is the path
`t ↦ ((0, ε t), (0, ε))` in the unit tangent bundle, the velocity `(0, ε)` having length one,
and this path lies over the boundary of the half-plane. -/
theorem exists_canonicalLift_edge (ε : ℝ) (hε : ε = 1 ∨ ε = -1) :
    ∃ γ : C(Icc (0 : ℝ) 1, UnitTangentBundle (halfSpaceFlatMetric 2)), ∀ t : Icc (0 : ℝ) 1,
      (γ t).1 = rescale (halfSpaceFlatMetric 2)
          ⟨edge ε t, mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (edge ε) (Icc 0 1) t (1 : ℝ)⟩ ∧
        (γ t).1 = tangent (edge ε t) !₂[0, ε] ∧
        (γ t).1.proj ∈ (𝓡∂ 2).boundary HalfPlane := by
  have hc : ContDiff ℝ 1 (fun t : ℝ => ((𝓡∂ 2) (edge ε t) : Plane)) := by
    rw [coe_edge]
    exact contDiff_id.smul contDiff_const
  have hne : (!₂[0, ε] : Plane) ≠ 0 := by
    intro h0
    have h1 := congrArg (fun w : Plane => w 1) h0
    rcases hε with rfl | rfl <;> simp at h1
  obtain ⟨γ, hγ⟩ := exists_canonicalLift (halfSpaceFlatMetric 2) (edge ε)
    (contMDiffOn_of_model_comp (I := 𝓡∂ 2) (J := 𝓘(ℝ, ℝ)) (k := 1) hc.contMDiff.contMDiffOn)
    fun t ht => by rw [mfderivWithin_edge ε t ht]; exact hne
  have h2 : ∀ t : Icc (0 : ℝ) 1, (γ t).1 = tangent (edge ε t) !₂[0, ε] := by
    intro t
    rw [hγ t, mfderivWithin_edge ε t t.2]
    obtain ⟨u, hu⟩ : ∃ u : UnitTangentBundle (halfSpaceFlatMetric 2),
        u.1 = tangent (edge ε t) !₂[0, ε] := by
      rw [exists_eq_halfPlane_iff]
      change ‖(!₂[0, ε] : Plane)‖ = 1
      rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
      rcases hε with rfl | rfl <;> simp [Fin.sum_univ_two]
    have h3 := rescale_eq_self (halfSpaceFlatMetric 2) u
    rw [hu] at h3
    exact h3
  refine ⟨γ, fun t => ⟨hγ t, h2 t, ?_⟩⟩
  rw [h2 t]
  exact edge_mem_boundary ε t

/-- The two canonical lifts of the boundary edge, for its two directions, do not meet. -/
theorem tangent_edge_ne (s t : ℝ) :
    tangent (edge 1 s) !₂[0, 1] ≠ tangent (edge (-1) t) !₂[0, -1] := by
  intro h
  have h2 : vec (tangent (edge 1 s) !₂[0, 1]) 1 = vec (tangent (edge (-1) t) !₂[0, -1]) 1 := by
    rw [h]
  simp [vec, tangent] at h2
  norm_num at h2

end halfPlane

end Manifold.UnitTangentBundleSanity
