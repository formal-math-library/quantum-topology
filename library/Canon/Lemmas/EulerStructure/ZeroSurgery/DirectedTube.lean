/-
The tubes of the new solid torus directed by the meridian.
-/
import Canon.Lemmas.EulerStructure.ZeroSurgery.Frame

/-!
# Directed tubes of the new solid torus

Every tube directed by the meridian is a twist of the one whose parallel is the old circle, so
the coordinates of a field in it are sheared.

## Main results

* `Manifold3.ZeroSurgery.exists_twist_eq`: a directed tube is a twist.
* `Manifold3.ZeroSurgery.coords_shear`: the coordinates are sheared.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter PoleDegree ComplexConjugate

noncomputable section

namespace Manifold3.ZeroSurgery

open Knot.SphereTube UnknotCharge IsChargeStructure

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
  {K : Knot.Link (𝓡 3) M 1} {T' : Knot.Tube K}
  {K' : Knot.Link (𝓡 3) M 1} {T'' : Knot.Tube K'}

/-- **A directed tube is a twist of the new one.** -/
theorem exists_twist_eq [T2Space M] (hT' : IsNewTube φ T') (h : IsDirectedTube (tube 0) φ T'') :
    ∃ s : ℤ, ∀ (t : ℝ) (w : ℂ),
      T'' 0 (t, w) = T' 0 (t, Complex.exp (((s * t : ℝ) : ℂ) * Complex.I) * w) := by
  obtain ⟨s, hs⟩ := h
  refine ⟨s 0, fun t w => ?_⟩
  have key : ∀ w : ℂ, w ≠ 0 →
      T'' 0 (t, w) = T' 0 (t, Complex.exp (((s 0 * t : ℝ) : ℂ) * Complex.I) * w) := fun w hw => by
    obtain ⟨a, θ, rfl⟩ := SurgeryData.exists_exp_eq hw
    rw [hs, ← Complex.exp_add, show ((s 0 * t : ℝ) : ℂ) * Complex.I +
      ((a : ℂ) + (θ : ℂ) * Complex.I) = (a : ℂ) + ((θ + s 0 * t : ℝ) : ℂ) * Complex.I by
        push_cast; ring, hT']
    congr 3
    ring
  have h1 : Continuous fun w : ℂ => T'' 0 (t, w) :=
    (T''.continuous 0).comp (continuous_const.prodMk continuous_id)
  have h2 : Continuous fun w : ℂ =>
      T' 0 (t, Complex.exp (((s 0 * t : ℝ) : ℂ) * Complex.I) * w) :=
    (T'.continuous 0).comp (continuous_const.prodMk (continuous_const.mul continuous_id))
  exact congrFun (h1.ext_on (dense_compl_singleton 0) h2 key) w

/-- **The coordinates in a twist are sheared.** -/
theorem coords_shear [IsManifold (𝓡 3) ∞ M] {s : ℤ}
    (hs : ∀ (t : ℝ) (w : ℂ),
      T'' 0 (t, w) = T' 0 (t, Complex.exp (((s * t : ℝ) : ℂ) * Complex.I) * w))
    (G : ∀ x : M, TangentSpace (𝓡 3) x) (w : ℂ) :
    T'.coords 0 G (0, w) = ((T''.coords 0 G (0, w)).1,
      (T''.coords 0 G (0, w)).2 +
        ((s * (T''.coords 0 G (0, w)).1 : ℝ) : ℂ) * Complex.I * w) := by
  set c := T''.coords 0 G (0, w) with hc
  set γ : ℝ → ℝ × ℂ := fun u => (u * c.1, w + (u : ℂ) * c.2)
  set γ' : ℝ → ℝ × ℂ := fun u => (u * c.1,
    Complex.exp (((s * (u * c.1) : ℝ) : ℂ) * Complex.I) * (w + (u : ℂ) * c.2))
  have hid : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp
  have hlin : HasDerivAt (fun u : ℝ => u * c.1) c.1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const c.1
  have hγ : HasDerivAt γ (c.1, c.2) 0 :=
    hlin.prodMk (by simpa using (hid.mul_const c.2).const_add w)
  have hγ' : HasDerivAt γ' (c.1, c.2 + ((s * c.1 : ℝ) : ℂ) * Complex.I * w) 0 := by
    refine hlin.prodMk ?_
    have h1 := (((hlin.const_mul (s : ℝ)).ofReal_comp.mul_const Complex.I).cexp).mul
      ((hid.mul_const c.2).const_add w)
    refine h1.congr_deriv ?_
    simp
    ring
  have hcurve : T'' 0 ∘ γ = T' 0 ∘ γ' := funext fun u => hs _ _
  have k1 := mfderiv_comp_curve (f := T'' 0) ((T''.contMDiff_self 0).mdifferentiableAt (by simp)) hγ
  have k2 := mfderiv_comp_curve (f := T' 0) ((T'.contMDiff_self 0).mdifferentiableAt (by simp)) hγ'
  rw [hcurve] at k1
  have k3 := k1.symm.trans k2
  rw [show γ 0 = ((0 : ℝ), w) by simp [γ], show γ' 0 = ((0 : ℝ), w) by simp [γ']] at k3
  refine T'.coords_of_eq 0 ?_
  have hpt : T'' 0 (0, w) = T' 0 (0, w) := by simpa using hs 0 w
  rw [← hpt, ← T''.mfderiv_coords 0 (u := G), ← hc]
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact k3

end Manifold3.ZeroSurgery
