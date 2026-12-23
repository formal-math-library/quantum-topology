/-
A meridian and a longitude of the Clifford torus cross transversally with sign one, at any two
angles.
-/
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.Manifold.SphereIsometry
import Canon.Lemmas.Manifold3.HeegaardCode
import Canon.Lemmas.Manifold3.HeegaardCodeDiffeomorph

/-!
# Crossings of the circles of the Clifford torus

For any two points `a`, `b` of the circle the lower circle `u ↦ (u, a) / √2` and the upper
circle `u ↦ (b, u) / √2` of the Clifford torus cross transversally, with sign `1` for the
standard orientation of the sphere: a rotation of the two coordinates of `ℂ × ℂ` carries the
crossing at `a = b = 1` to this one.

## Main results

* `FloerAnalysis.Grid.isHeegaardCrossing_cliffordLower_cliffordUpper`: the crossing.
-/

open scoped Manifold ContDiff Real
open Module Metric Set Manifold3

namespace FloerAnalysis.Grid

/-- Turning the parameter of two crossing curves moves the parameters of the crossing. -/
theorem isHeegaardCrossing_mul_left {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {o : Manifold.Orientation I M} {H₁ H₂ : Set M}
    {a b : Circle → M} {c d s t : Circle} {ε : ℤˣ}
    (h : IsHeegaardCrossing o H₁ H₂ (fun u => a (c * u)) (fun u => b (d * u)) s t ε) :
    IsHeegaardCrossing o H₁ H₂ a b (c * s) (d * t) ε := by
  obtain ⟨hs, ha, hb, hra, hrb, ψ, hψ, hψi, hψo, hψa, hψb, hψ₁, hψ₂, hψx, hψy⟩ := h
  have back : ∀ (f : Circle → M) (e : Circle), Topology.IsEmbedding (fun u => f (e * u)) →
      Topology.IsEmbedding f := fun f e hf => by
    have he : f = (fun u => f (e * u)) ∘ Homeomorph.mulLeft e⁻¹ := by
      funext u
      simp [Homeomorph.coe_mulLeft]
    rw [he]
    exact hf.comp (Homeomorph.mulLeft e⁻¹).isEmbedding
  have hr : ∀ (f : Circle → M) (e : Circle), range (fun u => f (e * u)) = range f := fun f e =>
    (Homeomorph.mulLeft e).surjective.range_comp f
  refine ⟨hs, back a c ha, back b d hb, (hr a c) ▸ hra, (hr b d) ▸ hrb, ψ, hψ, hψi, hψo, hψa,
    hψb, hψ₁, hψ₂, fun x => ?_, fun y => ?_⟩
  · obtain ⟨θ, hθ, hxθ, he⟩ := hψx x
    exact ⟨θ, hθ, hxθ, by rw [he, mul_assoc]⟩
  · obtain ⟨θ, hθ, hyθ, he⟩ := hψy y
    exact ⟨θ, hθ, hyθ, by rw [he, mul_assoc]⟩

/-- The rotation of the two pairs of coordinates by two unit complex numbers. -/
noncomputable def pairTurn (b a : Circle) :
    EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  ((Manifold.swapPairs.trans (Manifold.rotLastTwo b)).trans Manifold.swapPairs).trans
    (Manifold.rotLastTwo a)

/-- The rotation of the last pair of coordinates has positive determinant, being the square of
the rotation by half the angle. -/
theorem det_rotLastTwo_pos (θ : Circle) :
    0 < LinearMap.det ((Manifold.rotLastTwo θ).toLinearEquiv :
      EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) := by
  obtain ⟨x, rfl⟩ : ∃ x : ℝ, Circle.exp x = θ := ⟨_, Circle.exp_arg θ⟩
  have h : ((Manifold.rotLastTwo (Circle.exp x)).toLinearEquiv :
      EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) =
      ((Manifold.rotLastTwo (Circle.exp (x / 2))).toLinearEquiv :
        EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) ∘ₗ
      (Manifold.rotLastTwo (Circle.exp (x / 2))).toLinearEquiv := by
    refine LinearMap.ext fun v => ?_
    change Manifold.rotLastTwo (Circle.exp x) v =
      Manifold.rotLastTwo (Circle.exp (x / 2)) (Manifold.rotLastTwo (Circle.exp (x / 2)) v)
    rw [← Manifold.rotLastTwo_mul_apply, ← Circle.exp_add, add_halves]
  rw [h, LinearMap.det_comp]
  exact mul_self_pos.2
    (LinearEquiv.isUnit_det' (Manifold.rotLastTwo (Circle.exp (x / 2))).toLinearEquiv).ne_zero

/-- The rotation of the two pairs of coordinates has positive determinant. -/
theorem det_pairTurn_pos (b a : Circle) :
    0 < LinearMap.det ((pairTurn b a).toLinearEquiv :
      EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) := by
  have hsw := LinearEquiv.isUnit_det' Manifold.swapPairs.toLinearEquiv
  have h : ((pairTurn b a).toLinearEquiv :
      EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) =
      ((Manifold.rotLastTwo a).toLinearEquiv :
        EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) ∘ₗ
      ((Manifold.swapPairs.toLinearEquiv :
        EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) ∘ₗ
      (((Manifold.rotLastTwo b).toLinearEquiv :
        EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) ∘ₗ
        Manifold.swapPairs.toLinearEquiv)) := rfl
  rw [h, LinearMap.det_comp, LinearMap.det_comp, LinearMap.det_comp]
  have h1 := det_rotLastTwo_pos a
  have h2 := det_rotLastTwo_pos b
  nlinarith [mul_pos h1 h2, mul_self_pos.2 hsw.ne_zero,
    mul_pos (mul_pos h1 h2) (mul_self_pos.2 hsw.ne_zero)]

/-- The rotation of the two pairs in coordinates. -/
theorem pairTurn_apply (b a : Circle) (x : EuclideanSpace ℝ (Fin 4)) :
    pairTurn b a x = !₂[(b : ℂ).re * x 0 - (b : ℂ).im * x 1,
      (b : ℂ).im * x 0 + (b : ℂ).re * x 1, (a : ℂ).re * x 2 - (a : ℂ).im * x 3,
      (a : ℂ).im * x 2 + (a : ℂ).re * x 3] := by
  ext i
  fin_cases i <;> simp [pairTurn, Manifold.swapPairs_apply]

/-- The rotation of the two pairs carries the circles through the point `(1, 1) / √2` to the
circles through `(b, a) / √2`. -/
theorem pairTurn_cliffordLower (b a u : Circle) :
    pairTurn b a (cliffordLower 1 u : EuclideanSpace ℝ (Fin 4)) = cliffordLower a (b * u) ∧
    pairTurn b a (cliffordUpper 1 u : EuclideanSpace ℝ (Fin 4)) = cliffordUpper b (a * u) := by
  constructor <;>
    · rw [pairTurn_apply]
      simp only [coe_cliffordLower, coe_cliffordUpper, Circle.coe_one, Circle.coe_mul,
        Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im]
      ext i
      fin_cases i <;> simp <;> ring

/-- The rotation of the two pairs keeps each solid torus: it keeps the length of each pair. -/
theorem pairTurn_sq (b a : Circle) (x : EuclideanSpace ℝ (Fin 4)) :
    pairTurn b a x 0 ^ 2 + pairTurn b a x 1 ^ 2 = x 0 ^ 2 + x 1 ^ 2 ∧
    pairTurn b a x 2 ^ 2 + pairTurn b a x 3 ^ 2 = x 2 ^ 2 + x 3 ^ 2 := by
  have hb := Circle.normSq_coe b
  have ha := Circle.normSq_coe a
  rw [Complex.normSq_apply] at ha hb
  rw [pairTurn_apply]
  simp
  constructor
  · linear_combination (x 0 ^ 2 + x 1 ^ 2) * hb
  · linear_combination (x 2 ^ 2 + x 3 ^ 2) * ha

/-- **A meridian and a longitude of the Clifford torus cross with sign one.**  For the standard
orientation of the sphere the lower circle through the second coordinate `a` and the upper circle
through the first coordinate `b` cross at the parameters `b` and `a` with sign `1`. -/
theorem isHeegaardCrossing_cliffordLower_cliffordUpper (a b : Circle) :
    IsHeegaardCrossing (Manifold.sphereOrientation 3)
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2}
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2}
      (cliffordLower a) (cliffordUpper b) b a 1 := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    Manifold.fact_finrank_euclideanSpace_succ 3
  let D : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    { toEquiv := Manifold.sphereEquiv (pairTurn b a)
      contMDiff_toFun := (Manifold.contMDiff_sphereEquiv _).of_le le_top
      contMDiff_invFun := (Manifold.contMDiff_sphereEquiv _).of_le le_top }
  have hpres : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) D :=
    (Manifold.preserves_sphereEquiv_iff 3 (pairTurn b a)).2 (det_pairTurn_pos b a)
  have h₀ := (isHeegaardCrossing_clifford_of_im_eq_zero 1 1 (by simp) (by simp)
    (coe_cliffordLower 1) (coe_cliffordUpper 1)).map_diffeomorph D hpres
  have hcoe : ∀ x, (D x : EuclideanSpace ℝ (Fin 4)) = pairTurn b a x := fun x => rfl
  have himage : ∀ (f g : EuclideanSpace ℝ (Fin 4) → ℝ),
      (∀ x, f (pairTurn b a x) = f x ∧ g (pairTurn b a x) = g x) →
      D '' {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | f x ≤ g x} =
        {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | f x ≤ g x} := fun f g hfg => by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [Set.mem_ofPred_eq, hcoe, (hfg _).1, (hfg _).2]
      exact hx
    · intro hy
      refine ⟨D.symm y, ?_, D.apply_symm_apply y⟩
      rw [Set.mem_ofPred_eq] at hy ⊢
      rw [← (hfg _).1, ← (hfg (D.symm y : EuclideanSpace ℝ (Fin 4))).2, ← hcoe, D.apply_symm_apply]
      exact hy
  rw [himage (fun x => x 0 ^ 2 + x 1 ^ 2) (fun x => x 2 ^ 2 + x 3 ^ 2)
      (fun x => pairTurn_sq b a x),
    himage (fun x => x 2 ^ 2 + x 3 ^ 2) (fun x => x 0 ^ 2 + x 1 ^ 2)
      (fun x => (pairTurn_sq b a x).symm)] at h₀
  have eL : (fun u => D (cliffordLower 1 u)) = fun u => cliffordLower a (b * u) := funext fun u =>
    Subtype.ext ((hcoe _).trans (pairTurn_cliffordLower b a u).1)
  have eU : (fun u => D (cliffordUpper 1 u)) = fun u => cliffordUpper b (a * u) := funext fun u =>
    Subtype.ext ((hcoe _).trans (pairTurn_cliffordLower b a u).2)
  rw [eL, eU] at h₀
  simpa using isHeegaardCrossing_mul_left h₀

end FloerAnalysis.Grid
