/-
The normal rays of the zero section of a trivial bundle.
-/
import Canon.Lemmas.ComplementaryLemmas.RealBlowUp.Model
import Mathlib.Analysis.Normed.Module.Ray

/-!
# The normal rays of the zero section

For a manifold `Y`, a ray of the normal space `T(Y × ℝᵏ⁺¹) / TY` at a point `(y, 0)` contains the
class of exactly one unit vector `u` of `ℝᵏ⁺¹`.

## Main definitions

* `ComplementaryLemmas.RealBlowUp.normalEquiv`: the normal space of `Y × 0` at a point.
* `ComplementaryLemmas.RealBlowUp.normalRay`: the ray of a unit vector.
-/

open Set Metric Module Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComplementaryLemmas.RealBlowUp

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*} [TopologicalSpace G]
  (K : ModelWithCorners ℝ F G) {Y : Type*} [TopologicalSpace Y] [ChartedSpace G Y] {k : ℕ}

/-- Every ray of a vector space that is isomorphic to `ℝᵏ⁺¹` is the ray of a unique unit vector. -/
theorem bijective_rayOfNeZero {V : Type*} [AddCommGroup V] [Module ℝ V] (e : 𝔼 (k + 1) ≃ₗ[ℝ] V) :
    Function.Bijective fun u : 𝕊 k => rayOfNeZero ℝ (e u)
      (e.map_ne_zero_iff.2 (ne_zero_of_mem_unit_sphere u)) := by
  refine ⟨fun u v h => Subtype.ext ?_, fun r => ?_⟩
  · have h1 : SameRay ℝ (u : 𝔼 (k + 1)) v := (SameRay.sameRay_map_iff e).1 ((ray_eq_iff _ _).1 h)
    exact h1.eq_of_norm_eq
      ((mem_sphere_zero_iff_norm.1 u.2).trans (mem_sphere_zero_iff_norm.1 v.2).symm)
  · induction r using Module.Ray.ind with | h v hv =>
    have hw : e.symm v ≠ 0 := e.symm.map_ne_zero_iff.2 hv
    refine ⟨⟨‖e.symm v‖⁻¹ • e.symm v, ?_⟩, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)]
    · refine (ray_eq_iff _ _).2 ?_
      rw [map_smul, e.apply_symm_apply]
      exact SameRay.sameRay_pos_smul_left v (inv_pos.2 (norm_pos_iff.2 hw))

/-- The inclusion of the zero section. -/
def zeroSection {Y : Type*} (k : ℕ) (y : Y) : Y × 𝔼 k := (y, 0)

/-- The complement of the zero section. -/
theorem compl_range_zeroSection {Y : Type*} :
    (range (zeroSection (Y := Y) k))ᶜ = {p | p.2 ≠ 0} := by
  ext p
  refine not_congr ⟨?_, fun h => ⟨p.1, Prod.ext rfl h.symm⟩⟩
  rintro ⟨y, rfl⟩
  rfl

/-- The tangent vectors of the zero section at a point. -/
abbrev zeroTangent (k : ℕ) (y : Y) :
    Submodule ℝ (TangentSpace (normalModel K k) (zeroSection k y)) :=
  LinearMap.range (mfderiv K (normalModel K k) (zeroSection k) y :
    TangentSpace K y →ₗ[ℝ] TangentSpace (normalModel K k) (zeroSection k y))

/-- A tangent vector at a point of the zero section is tangent to it if its second component is
zero. -/
theorem mem_zeroTangent_iff {y : Y} {v : F × 𝔼 k} :
    (show TangentSpace (normalModel K k) (zeroSection k y) from v) ∈ zeroTangent K k y ↔
      v.2 = 0 := by
  have h : mfderiv K (normalModel K k) (zeroSection k) y = ContinuousLinearMap.inl ℝ F (𝔼 k) :=
    mfderiv_prod_left
  constructor
  · rintro ⟨w, hw⟩
    have h1 := congrArg (fun L : F →L[ℝ] F × 𝔼 k => L w) h
    exact (congrArg Prod.snd hw).symm.trans (congrArg Prod.snd h1)
  · intro hv
    refine ⟨v.1, ?_⟩
    have h1 := congrArg (fun L : F →L[ℝ] F × 𝔼 k => L v.1) h
    exact h1.trans (Prod.ext rfl hv.symm)

/-- The normal space of the zero section is `ℝᵏ`. -/
def normalEquiv (y : Y) :
    𝔼 k ≃ₗ[ℝ] TangentSpace (normalModel K k) (zeroSection k y) ⧸ zeroTangent K k y :=
  LinearEquiv.ofBijective ((zeroTangent K k y).mkQ.comp (LinearMap.inr ℝ F (𝔼 k))) (by
    constructor
    · refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
      exact (mem_zeroTangent_iff K).1 ((Submodule.Quotient.mk_eq_zero _).1 hu)
    · intro q
      obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ q
      refine ⟨(show F × 𝔼 k from v).2, ?_⟩
      refine (Submodule.Quotient.eq _).2 ?_
      exact (mem_zeroTangent_iff K
        (v := (0, (show F × 𝔼 k from v).2) - (show F × 𝔼 k from v))).2 (sub_self _))

/-- The ray of the normal space of the zero section with the direction `u`. -/
def normalRay (y : Y) (u : 𝕊 k) : Module.Ray ℝ
    (TangentSpace (normalModel K (k + 1)) (zeroSection (k + 1) y) ⧸ zeroTangent K (k + 1) y) :=
  rayOfNeZero ℝ (normalEquiv K y (u : 𝔼 (k + 1)))
    ((normalEquiv K y).map_ne_zero_iff.2 (ne_zero_of_mem_unit_sphere u))

/-- The points over the zero section are the points of radius zero. -/
theorem polar_mem_range_iff {Y : Type*} {b : Y × EuclideanHalfSpace 1 × 𝕊 k} :
    polar b ∈ range (zeroSection (Y := Y) (k + 1)) ↔ halfLineCoord b.2.1 = 0 := by
  rw [← polar_snd_eq_zero_iff]
  exact ⟨fun ⟨_, h⟩ => (congrArg Prod.snd h).symm, fun h => ⟨b.1, Prod.ext rfl h.symm⟩⟩

end ComplementaryLemmas.RealBlowUp
