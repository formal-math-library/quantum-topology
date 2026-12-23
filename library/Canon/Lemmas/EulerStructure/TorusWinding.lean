/-
Winding fields of the two-torus and the homology relation between vector fields.
-/
import Canon.Lemmas.EulerStructure.Homologous
import Canon.Lemmas.Manifold.TorusFrame
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting

/-!
# Winding fields of the two-torus

On the flat torus `ℝ² / ℤ²` a vector field without zeros is a map to the punctured plane, and it
has a winding number along each of the two coordinate circles.  The winding numbers do not
change under a homotopy through fields without zeros on the complement of a point, so they are
invariants of the homology class of the field.

## Main definitions

* `SmoothEulerStructure.windingField n`: the unit vector field on the torus whose direction at
  the image of `x` has the angle `2 π (n 0 * x 0 + n 1 * x 1)`; it turns `n 0` times along the
  first coordinate circle and `n 1` times along the second.

## Main results

* `SmoothEulerStructure.lift_sub_eq_of_loops`: the winding number of a loop in the punctured
  plane does not change under a homotopy of loops.
* `SmoothEulerStructure.isRelativeVectorField_windingField`: the winding fields are relative
  vector fields.
* `SmoothEulerStructure.eq_of_homologous_windingField`: homologous winding fields have the same
  winding numbers.
* `SmoothEulerStructure.exists_continuous_log`: a continuous map from a real topological vector
  space to the punctured complex plane has a continuous logarithm.
* `SmoothEulerStructure.exists_homologous_windingField`: every vector field without zeros on
  the torus is homologous to a winding field.

This file contains lemmas only, besides the winding fields themselves.
-/

open scoped Manifold Topology
open Set Manifold Manifold.FlatTorus

noncomputable section

namespace SmoothEulerStructure

/-- **Homotopy invariance of the winding number.**  Let `G` be a homotopy of loops in the
punctured plane: a continuous map on the square with `G (t, 0) = G (t, 1)` for all `t`.  If
`ℓ₀` and `ℓ₁` are continuous logarithms of the loops `G (0, ·)` and `G (1, ·)`, then they have
the same increment: the two loops wind around the origin the same number of times. -/
theorem lift_sub_eq_of_loops (G : C(unitInterval × unitInterval, {z : ℂ // z ≠ 0}))
    (hloop : ∀ t : unitInterval, G (t, 0) = G (t, 1)) (ℓ₀ ℓ₁ : C(unitInterval, ℂ))
    (h₀ : ∀ s : unitInterval, Complex.exp (ℓ₀ s) = G (0, s))
    (h₁ : ∀ s : unitInterval, Complex.exp (ℓ₁ s) = G (1, s)) :
    ℓ₀ 1 - ℓ₀ 0 = ℓ₁ 1 - ℓ₁ 0 := by
  have cov := Complex.isCoveringMap_exp
  have H0 : ∀ s : unitInterval, G (0, s) = (⟨_, Complex.exp_ne_zero (ℓ₀ s)⟩ : {z : ℂ // z ≠ 0}) :=
    fun s => Subtype.ext (h₀ s).symm
  set Λ := cov.liftHomotopy G ℓ₀ H0 with hΛdef
  have hΛ : ∀ p : unitInterval × unitInterval, Complex.exp (Λ p) = G p := fun p =>
    congrArg Subtype.val (congrFun (cov.liftHomotopy_lifts G ℓ₀ H0) p)
  have hΛ0 : ∀ s : unitInterval, Λ (0, s) = ℓ₀ s := fun s => cov.liftHomotopy_zero G ℓ₀ H0 s
  -- along the side `s = 1` and the side `s = 0` the lifts differ by a constant
  have hc : Complex.exp (ℓ₀ 1 - ℓ₀ 0) = 1 := by
    rw [Complex.exp_sub, h₀, h₀, ← hloop 0, div_self (G (0, 0)).2]
  have e1 : (fun t : unitInterval => Λ (t, 1)) =
      fun t : unitInterval => Λ (t, 0) + (ℓ₀ 1 - ℓ₀ 0) := by
    refine cov.eq_of_comp_eq (Λ.continuous.comp (by fun_prop))
      ((Λ.continuous.comp (by fun_prop)).add continuous_const) ?_ 0 ?_
    · funext t
      apply Subtype.ext
      show Complex.exp (Λ (t, 1)) = Complex.exp (Λ (t, 0) + (ℓ₀ 1 - ℓ₀ 0))
      rw [Complex.exp_add, hc, mul_one, hΛ, hΛ, hloop t]
    · show Λ (0, 1) = Λ (0, 0) + (ℓ₀ 1 - ℓ₀ 0)
      rw [hΛ0, hΛ0]
      ring
  -- along the side `t = 1` the lift and `ℓ₁` differ by a constant
  have hc' : Complex.exp (Λ (1, 0) - ℓ₁ 0) = 1 := by
    rw [Complex.exp_sub, hΛ, h₁, div_self (G (1, 0)).2]
  have e2 : (fun s : unitInterval => Λ (1, s)) =
      fun s : unitInterval => ℓ₁ s + (Λ (1, 0) - ℓ₁ 0) := by
    refine cov.eq_of_comp_eq (Λ.continuous.comp (by fun_prop))
      (ℓ₁.continuous.add continuous_const) ?_ 0 ?_
    · funext s
      apply Subtype.ext
      show Complex.exp (Λ (1, s)) = Complex.exp (ℓ₁ s + (Λ (1, 0) - ℓ₁ 0))
      rw [Complex.exp_add, hc', mul_one, hΛ, h₁]
    · show Λ (1, 0) = ℓ₁ 0 + (Λ (1, 0) - ℓ₁ 0)
      ring
  have h3 := congrFun e1 1
  have h4 := congrFun e2 1
  linear_combination h4 - h3

/-- A vector of the plane as a complex number: `(a, b) ↦ a + b i`. -/
def planeComplex (v : EuclideanSpace ℝ (Fin 2)) : ℂ := (v 0 : ℂ) + (v 1 : ℂ) * Complex.I

/-- The map `planeComplex` from the plane to the complex numbers is continuous. -/
theorem continuous_planeComplex : Continuous planeComplex := by
  have h0 : Continuous fun v : EuclideanSpace ℝ (Fin 2) => v 0 :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous
  have h1 : Continuous fun v : EuclideanSpace ℝ (Fin 2) => v 1 :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous
  exact (Complex.continuous_ofReal.comp h0).add
    ((Complex.continuous_ofReal.comp h1).mul continuous_const)

/-- The complex number of the vector `(Re z, Im z)` is `z`. -/
theorem planeComplex_re_im (z : ℂ) :
    planeComplex (!₂[z.re, z.im] : EuclideanSpace ℝ (Fin 2)) = z := by
  simp [planeComplex, Complex.re_add_im]

/-- A vector of the plane is given by the real and imaginary parts of its complex number. -/
theorem re_im_planeComplex (v : EuclideanSpace ℝ (Fin 2)) :
    (!₂[(planeComplex v).re, (planeComplex v).im] : EuclideanSpace ℝ (Fin 2)) = v := by
  ext i
  fin_cases i <;> simp [planeComplex]

/-- The complex number of a vector of the plane that is not zero is not zero. -/
theorem planeComplex_ne_zero {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) : planeComplex v ≠ 0 := by
  intro h0
  apply hv
  rw [← re_im_planeComplex v, h0]
  ext i
  fin_cases i <;> simp

/-- The winding field of the flat torus `ℝ² / ℤ²` with the winding numbers `n`: the vector field
whose value at the image of `x` is the unit vector with the angle `2 π (n 0 * x 0 + n 1 * x 1)`,
that is, `(cos, sin)` of this angle in the coordinate frame.  It turns `n 0` times,
counterclockwise, along the first coordinate circle and `n 1` times along the second; for
`n = 0` it is the first coordinate field. -/
def windingField (n : Fin 2 → ℤ) : (q : FlatTorus 2) → TangentSpace (𝓡 2) q := fun q =>
  (!₂[(torusPhase n q).re, (torusPhase n q).im] : EuclideanSpace ℝ (Fin 2))

/-- The winding field, read on the plane. -/
theorem windingField_proj (n : Fin 2 → ℤ) (x : EuclideanSpace ℝ (Fin 2)) :
    (windingField n (proj x) : EuclideanSpace ℝ (Fin 2)) =
      !₂[Real.cos (2 * Real.pi * (n 0 * x 0 + n 1 * x 1)),
        Real.sin (2 * Real.pi * (n 0 * x 0 + n 1 * x 1))] := by
  have h : torusPhase n (proj x) =
      Complex.exp (((2 * Real.pi * (n 0 * x 0 + n 1 * x 1) : ℝ) : ℂ) * Complex.I) := by
    rw [torusPhase_proj, Fin.sum_univ_two]
    congr 1
    push_cast
    ring
  show (!₂[(torusPhase n (proj x)).re, (torusPhase n (proj x)).im] : EuclideanSpace ℝ (Fin 2)) = _
  rw [h, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- The winding fields are continuous vector fields without zeros: relative vector fields of the
torus, which has no boundary. -/
theorem isRelativeVectorField_windingField (n : Fin 2 → ℤ) :
    IsRelativeVectorField (𝓡 2) (windingField n) := by
  have hc : Continuous (torusPhase n) := (UnitAddTorus.mFourier n).continuous
  refine ⟨?_, fun q h0 => ?_, fun x hx => ?_⟩
  · have h := Manifold.continuous_tangent_smul_add_smul (I := 𝓡 2) (M := FlatTorus 2)
      (p := fun q : FlatTorus 2 => q) (σ := fun q => torusFrame 0 q) (τ := fun q => torusFrame 1 q)
      (a := fun q => (torusPhase n q).re) (b := fun q => (torusPhase n q).im)
      (contMDiff_torusFrame 0).continuous (contMDiff_torusFrame 1).continuous
      (Complex.continuous_re.comp hc) (Complex.continuous_im.comp hc)
    convert h using 3 with q
    show (!₂[(torusPhase n q).re, (torusPhase n q).im] : EuclideanSpace ℝ (Fin 2)) =
      (torusPhase n q).re • (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) +
        (torusPhase n q).im • (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))
    ext i
    fin_cases i <;> simp
  · have h1 : (!₂[(torusPhase n q).re, (torusPhase n q).im] : EuclideanSpace ℝ (Fin 2)) = 0 := h0
    have hre : (torusPhase n q).re = 0 := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h1
    have him : (torusPhase n q).im = 0 := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h1
    have h2 : torusPhase n q = 0 := Complex.ext hre him
    have h3 := norm_torusPhase n q
    rw [h2, norm_zero] at h3
    exact zero_ne_one h3
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
    exact absurd hx (notMem_empty x)

/-- The flat torus is connected: the connected component of every point is the whole torus. -/
theorem connectedComponent_flatTorus {d : ℕ} (q : FlatTorus d) : connectedComponent q = univ := by
  have h : IsPreconnected (univ : Set (FlatTorus d)) := by
    rw [← image_univ_of_surjective (proj_surjective (d := d))]
    exact isPreconnected_univ.image _ continuous_proj.continuousOn
  have : PreconnectedSpace (FlatTorus d) := ⟨h⟩
  exact PreconnectedSpace.connectedComponent_eq_univ q

/-- The winding field with the winding numbers `n`, as a complex number, is the character of the
torus with frequency `n`. -/
theorem planeComplex_windingField (n : Fin 2 → ℤ) (q : FlatTorus 2) :
    planeComplex (windingField n q) = torusPhase n q :=
  planeComplex_re_im _

/-- **Winding numbers are invariants of the homology class.**  If the winding fields of the
torus with the winding numbers `n` and `m` are homologous, then `n j = m j` for both coordinate
circles `j`: a homotopy through fields without zeros on the complement of a point, restricted to
a coordinate circle which misses the point, is a homotopy of loops in the punctured plane, and
the winding number of a loop does not change under such a homotopy. -/
theorem apply_eq_of_homologous_windingField {n m : Fin 2 → ℤ}
    (h : Homologous (𝓡 2) (windingField n) (windingField m)) (j : Fin 2) : n j = m j := by
  classical
  -- the other coordinate, the base point of the loop and the loop in the direction `j`
  obtain ⟨k, hkj, hsum⟩ : ∃ k : Fin 2, k ≠ j ∧ ∀ f : Fin 2 → ℂ, ∑ i, f i = f k + f j := by
    refine ⟨j + 1, ?_, fun f => ?_⟩ <;> fin_cases j <;> simp [Fin.sum_univ_two, add_comm]
  set z : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single k (1 / 2 : ℝ) with hz
  let γ : ℝ → FlatTorus 2 := fun s => proj (z + s • EuclideanSpace.single j (1 : ℝ))
  have hγc : Continuous γ := continuous_proj.comp (by fun_prop)
  have hγk : ∀ s : ℝ, (z + s • EuclideanSpace.single j (1 : ℝ)) k = 1 / 2 := by
    intro s
    simp [hz, hkj]
  have hγj : ∀ s : ℝ, (z + s • EuclideanSpace.single j (1 : ℝ)) j = s := by
    intro s
    simp [hz, hkj.symm]
  have hγne : ∀ s, γ s ≠ proj 0 := by
    intro s hs
    obtain ⟨a, ha⟩ := proj_eq_proj_iff.1 hs k
    rw [hγk] at ha
    have h1 : (2 : ℝ) * a = -1 := by
      have : ((0 : EuclideanSpace ℝ (Fin 2)) k : ℝ) = 0 := rfl
      rw [this] at ha
      linarith
    have h2 : (2 * a : ℤ) = -1 := by exact_mod_cast h1
    omega
  have hγ01 : γ 1 = γ 0 := by
    show proj (z + (1 : ℝ) • EuclideanSpace.single j (1 : ℝ)) =
      proj (z + (0 : ℝ) • EuclideanSpace.single j (1 : ℝ))
    rw [one_smul, zero_smul, add_zero, proj_add_single_one]
  obtain ⟨F, hF, hF', hF''⟩ := h (proj 0)
  have hmem : ∀ s, γ s ∈ connectedComponent (proj (0 : EuclideanSpace ℝ (Fin 2))) \ {proj 0} :=
    fun s => ⟨by rw [connectedComponent_flatTorus]; trivial, hγne s⟩
  -- the homotopy along the loop, as a map to the plane
  let Fv : ℝ → FlatTorus 2 → EuclideanSpace ℝ (Fin 2) := fun t y => F t y
  have hFv : ContinuousOn (fun p : ℝ × ℝ => Fv p.1 (γ p.2)) (Icc 0 1 ×ˢ univ) := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ =>
        (⟨γ p.2, F p.1 (γ p.2)⟩ : TangentBundle (𝓡 2) (FlatTorus 2))) (Icc 0 1 ×ˢ univ) :=
      hF.comp (f := fun p : ℝ × ℝ => (p.1, γ p.2)) (by fun_prop)
        (fun p hp => ⟨hp.1, hmem p.2⟩)
    exact continuous_tangentBundle_snd.comp_continuousOn h1
  have hFv0 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s, Fv t (γ s) ≠ 0 :=
    fun t ht s => (hF' t ht (γ s) (hmem s)).1
  let G : C(unitInterval × unitInterval, {z : ℂ // z ≠ 0}) :=
    ⟨fun p => ⟨planeComplex (Fv p.1 (γ p.2)), planeComplex_ne_zero (hFv0 p.1 p.1.2 p.2)⟩,
      (continuous_planeComplex.comp (hFv.comp_continuous
        (f := fun p : unitInterval × unitInterval => ((p.1 : ℝ), (p.2 : ℝ))) (by fun_prop)
        (fun p => ⟨p.1.2, mem_univ _⟩))).subtype_mk _⟩
  have hloop : ∀ t : unitInterval, G (t, 0) = G (t, 1) := by
    intro t
    apply Subtype.ext
    show planeComplex (Fv t (γ ((0 : unitInterval) : ℝ))) =
      planeComplex (Fv t (γ ((1 : unitInterval) : ℝ)))
    rw [Set.Icc.coe_zero, Set.Icc.coe_one, hγ01]
  -- the logarithms of the two loops
  let ℓ : (Fin 2 → ℤ) → C(unitInterval, ℂ) := fun n =>
    ⟨fun s => 2 * Real.pi * Complex.I * ((n k : ℂ) * (1 / 2 : ℝ) + (n j : ℂ) * ((s : ℝ) : ℂ)),
      by fun_prop⟩
  have hphase : ∀ (n : Fin 2 → ℤ) (s : ℝ), torusPhase n (γ s) =
      Complex.exp (2 * Real.pi * Complex.I * ((n k : ℂ) * (1 / 2 : ℝ) + (n j : ℂ) * (s : ℂ))) := by
    intro n s
    show torusPhase n (proj (z + s • EuclideanSpace.single j (1 : ℝ))) = _
    rw [torusPhase_proj, hsum, hγk, hγj]
  have h₀ : ∀ s : unitInterval, Complex.exp (ℓ n s) = G (0, s) := by
    intro s
    show Complex.exp (2 * Real.pi * Complex.I * ((n k : ℂ) * (1 / 2 : ℝ) +
      (n j : ℂ) * ((s : ℝ) : ℂ))) = planeComplex (Fv ((0 : unitInterval) : ℝ) (γ s))
    rw [Set.Icc.coe_zero, ← hphase, ← planeComplex_windingField]
    show planeComplex (windingField n (γ s)) = planeComplex (F 0 (γ s))
    rw [(hF'' (γ s) (hmem s)).1]
  have h₁ : ∀ s : unitInterval, Complex.exp (ℓ m s) = G (1, s) := by
    intro s
    show Complex.exp (2 * Real.pi * Complex.I * ((m k : ℂ) * (1 / 2 : ℝ) +
      (m j : ℂ) * ((s : ℝ) : ℂ))) = planeComplex (Fv ((1 : unitInterval) : ℝ) (γ s))
    rw [Set.Icc.coe_one, ← hphase, ← planeComplex_windingField]
    show planeComplex (windingField m (γ s)) = planeComplex (F 1 (γ s))
    rw [(hF'' (γ s) (hmem s)).2]
  have key := lift_sub_eq_of_loops G hloop (ℓ n) (ℓ m) h₀ h₁
  have key' : 2 * Real.pi * Complex.I * ((n k : ℂ) * (1 / 2 : ℝ) + (n j : ℂ) * ((1 : ℝ) : ℂ)) -
      2 * Real.pi * Complex.I * ((n k : ℂ) * (1 / 2 : ℝ) + (n j : ℂ) * ((0 : ℝ) : ℂ)) =
      2 * Real.pi * Complex.I * ((m k : ℂ) * (1 / 2 : ℝ) + (m j : ℂ) * ((1 : ℝ) : ℂ)) -
      2 * Real.pi * Complex.I * ((m k : ℂ) * (1 / 2 : ℝ) + (m j : ℂ) * ((0 : ℝ) : ℂ)) := key
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have h5 : (n j : ℂ) = (m j : ℂ) := by
    apply mul_left_cancel₀ hpi
    push_cast at key'
    linear_combination key'
  exact_mod_cast h5

/-- Homologous winding fields of the torus have the same winding numbers. -/
theorem eq_of_homologous_windingField {n m : Fin 2 → ℤ}
    (h : Homologous (𝓡 2) (windingField n) (windingField m)) : n = m :=
  funext fun j => apply_eq_of_homologous_windingField h j

/-- A continuous map from a real topological vector space to the punctured complex plane has a
continuous logarithm: the space is contracted to the origin along its rays, and the homotopy is
lifted through the exponential map. -/
theorem exists_continuous_log {W : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    [ContinuousSMul ℝ W] (f : C(W, {z : ℂ // z ≠ 0})) :
    ∃ L : C(W, ℂ), ∀ x, Complex.exp (L x) = f x := by
  have cov := Complex.isCoveringMap_exp
  let H : C(unitInterval × W, {z : ℂ // z ≠ 0}) :=
    ⟨fun p => f ((p.1 : ℝ) • p.2), f.continuous.comp (by fun_prop)⟩
  let f0 : C(W, ℂ) := ContinuousMap.const _ (Complex.log (f 0))
  have H0 : ∀ x, H (0, x) = (⟨_, Complex.exp_ne_zero (f0 x)⟩ : {z : ℂ // z ≠ 0}) := by
    intro x
    apply Subtype.ext
    show (f (((0 : unitInterval) : ℝ) • x) : ℂ) = Complex.exp (Complex.log (f 0))
    rw [Set.Icc.coe_zero, zero_smul, Complex.exp_log (f 0).2]
  refine ⟨⟨fun x => cov.liftHomotopy H f0 H0 (1, x),
    (cov.liftHomotopy H f0 H0).continuous.comp (by fun_prop)⟩, fun x => ?_⟩
  have h := congrArg Subtype.val (congrFun (cov.liftHomotopy_lifts H f0 H0) (1, x))
  have h1 : (H (1, x) : ℂ) = f x := by
    show (f (((1 : unitInterval) : ℝ) • x) : ℂ) = f x
    rw [Set.Icc.coe_one, one_smul]
  exact h.trans h1

/-- **Every vector field without zeros on the torus is homologous to a winding field.**  The
field, read as a map to the punctured complex plane, has a continuous logarithm on the plane
`ℝ²`; the logarithm changes by `2 π i (n j)`, with `n j` an integer, under the translation by
the `j`-th basis vector, so the quotient of the field by the winding field with the winding
numbers `n` is `exp g` for a continuous function `g` on the torus, and `exp ((1 - t) g)` times
the winding field is a homotopy through fields without zeros. -/
theorem exists_homologous_windingField {u : (q : FlatTorus 2) → TangentSpace (𝓡 2) q}
    (hu : IsRelativeVectorField (𝓡 2) u) :
    ∃ n : Fin 2 → ℤ, Homologous (𝓡 2) u (windingField n) := by
  have cov := Complex.isCoveringMap_exp
  let V : FlatTorus 2 → EuclideanSpace ℝ (Fin 2) := fun q => u q
  have hV : Continuous V := continuous_tangentBundle_snd.comp hu.1
  have hV0 : ∀ q, V q ≠ 0 := hu.2.1
  -- a logarithm on the plane
  obtain ⟨L, hL⟩ := exists_continuous_log (W := EuclideanSpace ℝ (Fin 2))
    ⟨fun x => ⟨planeComplex (V (proj x)), planeComplex_ne_zero (hV0 _)⟩,
      (continuous_planeComplex.comp (hV.comp continuous_proj)).subtype_mk _⟩
  have hL' : ∀ x, Complex.exp (L x) = planeComplex (V (proj x)) := hL
  -- its periods
  have hper : ∀ j : Fin 2, ∀ x : EuclideanSpace ℝ (Fin 2),
      L (x + EuclideanSpace.single j (1 : ℝ)) =
        L x + (L (EuclideanSpace.single j (1 : ℝ)) - L 0) := by
    intro j
    refine congrFun (cov.eq_of_comp_eq (L.continuous.comp (by fun_prop))
      (L.continuous.add continuous_const) ?_ 0 ?_)
    · funext x
      apply Subtype.ext
      show Complex.exp (L (x + EuclideanSpace.single j (1 : ℝ))) =
        Complex.exp (L x + (L (EuclideanSpace.single j (1 : ℝ)) - L 0))
      have h1 : proj (EuclideanSpace.single j (1 : ℝ)) = proj (0 : EuclideanSpace ℝ (Fin 2)) := by
        have := proj_add_single_one (0 : EuclideanSpace ℝ (Fin 2)) j
        rwa [zero_add] at this
      rw [Complex.exp_add, Complex.exp_sub, hL', hL', hL', hL', proj_add_single_one, h1,
        div_self (planeComplex_ne_zero (hV0 _)), mul_one]
    · show L (0 + EuclideanSpace.single j (1 : ℝ)) =
        L 0 + (L (EuclideanSpace.single j (1 : ℝ)) - L 0)
      rw [zero_add]
      ring
  have hint : ∀ j : Fin 2, ∃ a : ℤ,
      L (EuclideanSpace.single j (1 : ℝ)) - L 0 = a * (2 * Real.pi * Complex.I) := by
    intro j
    refine Complex.exp_eq_one_iff.1 ?_
    have h1 : proj (EuclideanSpace.single j (1 : ℝ)) = proj (0 : EuclideanSpace ℝ (Fin 2)) := by
      have := proj_add_single_one (0 : EuclideanSpace ℝ (Fin 2)) j
      rwa [zero_add] at this
    rw [Complex.exp_sub, hL', hL', h1, div_self (planeComplex_ne_zero (hV0 _))]
  choose n hn using hint
  -- the logarithm minus its linear part is periodic
  let g : EuclideanSpace ℝ (Fin 2) → ℂ := fun x =>
    L x - 2 * Real.pi * Complex.I * ∑ i, (n i : ℂ) * (x i : ℂ)
  have hgc : Continuous g := by
    refine L.continuous.sub (continuous_const.mul (continuous_finsetSum _ fun i _ => ?_))
    exact continuous_const.mul
      (Complex.continuous_ofReal.comp (EuclideanSpace.proj i).continuous)
  have hstep : ∀ (j : Fin 2) (x : EuclideanSpace ℝ (Fin 2)),
      g (x + EuclideanSpace.single j (1 : ℝ)) = g x := by
    intro j x
    show L (x + EuclideanSpace.single j (1 : ℝ)) - 2 * Real.pi * Complex.I *
        ∑ i, (n i : ℂ) * (((x + EuclideanSpace.single j (1 : ℝ)) i : ℝ) : ℂ) =
      L x - 2 * Real.pi * Complex.I * ∑ i, (n i : ℂ) * (x i : ℂ)
    rw [hper, hn]
    have h2 : ∑ i, (n i : ℂ) * (((x + EuclideanSpace.single j (1 : ℝ)) i : ℝ) : ℂ) =
        ∑ i, (n i : ℂ) * (x i : ℂ) + n j := by
      fin_cases j <;> simp [Fin.sum_univ_two] <;> ring
    rw [h2]
    ring
  have hz : ∀ (j : Fin 2) (a : ℤ) (x : EuclideanSpace ℝ (Fin 2)),
      g (x + (a : ℝ) • EuclideanSpace.single j (1 : ℝ)) = g x := by
    intro j a
    induction a using Int.induction_on with
    | zero => intro x; simp
    | succ a ih =>
      intro x
      have h3 : x + (((a : ℤ) + 1 : ℤ) : ℝ) • EuclideanSpace.single j (1 : ℝ) =
          (x + ((a : ℤ) : ℝ) • EuclideanSpace.single j (1 : ℝ)) +
            EuclideanSpace.single j (1 : ℝ) := by
        push_cast
        rw [add_smul, one_smul, add_assoc]
      rw [h3, hstep, ih]
    | pred a ih =>
      intro x
      have h3 : x + ((-(a : ℤ) : ℤ) : ℝ) • EuclideanSpace.single j (1 : ℝ) =
          (x + ((-(a : ℤ) - 1 : ℤ) : ℝ) • EuclideanSpace.single j (1 : ℝ)) +
            EuclideanSpace.single j (1 : ℝ) := by
        push_cast
        rw [sub_smul, one_smul]
        abel
      rw [← hstep j, ← h3, ih]
  have hg : ∀ x y : EuclideanSpace ℝ (Fin 2), proj x = proj y → g y = g x := by
    intro x y hxy
    choose a ha using proj_eq_proj_iff.1 hxy
    have h3 : y = (x + (a 0 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)) +
        (a 1 : ℝ) • EuclideanSpace.single 1 (1 : ℝ) := by
      ext i
      fin_cases i
      · have := ha 0
        simp
        linarith
      · have := ha 1
        simp
        linarith
    rw [h3, hz, hz]
  -- the function on the torus
  let gT : FlatTorus 2 → ℂ := fun q => g (lift q)
  have hgT : ∀ x, gT (proj x) = g x := fun x => hg x (lift (proj x)) (proj_lift (proj x)).symm
  have hgTc : Continuous gT := by
    rw [isQuotientMap_proj.continuous_iff]
    have : gT ∘ proj = g := funext hgT
    rw [this]
    exact hgc
  have hfac : ∀ q, planeComplex (V q) = Complex.exp (gT q) * torusPhase n q := by
    intro q
    obtain ⟨x, rfl⟩ := proj_surjective q
    rw [hgT, torusPhase_proj, ← Complex.exp_add, ← hL']
    congr 1
    show L x = L x - 2 * Real.pi * Complex.I * ∑ i, (n i : ℂ) * (x i : ℂ) +
      2 * Real.pi * Complex.I * ∑ j, (n j : ℂ) * (x j : ℂ)
    ring
  -- the homotopy
  let c : ℝ → FlatTorus 2 → ℂ := fun t q => Complex.exp ((1 - t : ℝ) * gT q) * torusPhase n q
  have hc : Continuous fun p : ℝ × FlatTorus 2 => c p.1 p.2 := by
    have h1 : Continuous fun p : ℝ × FlatTorus 2 => ((1 - p.1 : ℝ) : ℂ) * gT p.2 :=
      (Complex.continuous_ofReal.comp (continuous_const.sub continuous_fst)).mul
        (hgTc.comp continuous_snd)
    exact (Complex.continuous_exp.comp h1).mul
      ((UnitAddTorus.mFourier n).continuous.comp continuous_snd)
  have hc0 : ∀ t q, c t q ≠ 0 := by
    intro t q h0
    have h1 := norm_torusPhase n q
    rcases mul_eq_zero.1 h0 with h2 | h2
    · exact Complex.exp_ne_zero _ h2
    · rw [h2, norm_zero] at h1
      exact zero_ne_one h1
  refine ⟨n, fun x => ⟨fun t q =>
    (!₂[(c t q).re, (c t q).im] : EuclideanSpace ℝ (Fin 2)), ?_, fun t _ q _ => ⟨?_, ?_⟩,
    fun q _ => ⟨?_, ?_⟩⟩⟩
  · have h := Manifold.continuous_tangent_smul_add_smul (I := 𝓡 2) (M := FlatTorus 2)
      (p := fun p : ℝ × FlatTorus 2 => p.2) (σ := fun p => torusFrame 0 p.2)
      (τ := fun p => torusFrame 1 p.2) (a := fun p => (c p.1 p.2).re)
      (b := fun p => (c p.1 p.2).im)
      ((contMDiff_torusFrame 0).continuous.comp continuous_snd)
      ((contMDiff_torusFrame 1).continuous.comp continuous_snd)
      (Complex.continuous_re.comp hc) (Complex.continuous_im.comp hc)
    refine Continuous.continuousOn ?_
    convert h using 3 with p
    congr 1
    show (!₂[(c p.1 p.2).re, (c p.1 p.2).im] : EuclideanSpace ℝ (Fin 2)) =
      (c p.1 p.2).re • (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) +
        (c p.1 p.2).im • (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))
    ext i
    fin_cases i <;> simp
  · intro h0
    have h1 : (!₂[(c t q).re, (c t q).im] : EuclideanSpace ℝ (Fin 2)) = 0 := h0
    have h2 := planeComplex_re_im (c t q)
    rw [h1] at h2
    refine hc0 t q (h2.symm.trans ?_)
    simp [planeComplex]
  · intro hb
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hb
    exact absurd hb (notMem_empty q)
  · show (!₂[(c 0 q).re, (c 0 q).im] : EuclideanSpace ℝ (Fin 2)) = V q
    have h1 : c 0 q = planeComplex (V q) := by
      show Complex.exp (((1 - 0 : ℝ) : ℂ) * gT q) * torusPhase n q = _
      rw [hfac]
      simp
    rw [h1, re_im_planeComplex]
  · show (!₂[(c 1 q).re, (c 1 q).im] : EuclideanSpace ℝ (Fin 2)) = windingField n q
    have h1 : c 1 q = torusPhase n q := by
      show Complex.exp (((1 - 1 : ℝ) : ℂ) * gT q) * torusPhase n q = _
      simp
    rw [h1]
    rfl

end SmoothEulerStructure
