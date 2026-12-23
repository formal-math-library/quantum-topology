/-
The similarity of the round chart as a diffeomorphism of the 3-sphere.
-/
import Canon.Lemmas.Knot.StereographicEquivalence
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.RibbonGraph.SphereGraph
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Similarities of space on the 3-sphere

A similarity `x ↦ k x + c` of space, `k ≠ 0`, read through the inverse stereographic projection,
is the restriction to the 3-sphere of a quotient of two quadratic maps of `ℝ⁴` which is smooth
near the sphere, so it extends over the pole to a diffeomorphism.  With `k = 4` and
`c = (-2, -2, -2)` it carries the drawing of a diagram by the inverse stereographic projection
to the drawing by the chart `RibbonGraphB.roundChart`.

## Main definitions and results

* `CGP.SphereSimilarity.map k c hk`: the similarity on the 3-sphere;
  `CGP.SphereSimilarity.map_stereoInv`.
* `CGP.roundSimilarity`: the diffeomorphism of the similarity of the round chart, with
  `CGP.roundSimilarity_stereoInv` and `CGP.preserves_roundSimilarity`.
-/

open scoped Manifold ContDiff Topology
open RibbonGraphB Set Metric

noncomputable section

namespace CGP

namespace SphereSimilarity

variable (k : ℝ) (c : EuclideanSpace ℝ (Fin 3))

/-- The last factor of the denominator, and its part `|x'|² / (1 - v₃)` for the numerator `x'`
of the moved stereographic projection of `v`. -/
def square (v : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  k ^ 2 * (1 + v 3) + 2 * k * (c 0 * v 0 + c 1 * v 1 + c 2 * v 2) +
    (c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2) * (1 - v 3)

/-- The similarity on `ℝ⁴` near the 3-sphere. -/
def ambient (v : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  (square k c v + (1 - v 3))⁻¹ •
    !₂[2 * (k * v 0 + (1 - v 3) * c 0), 2 * (k * v 1 + (1 - v 3) * c 1),
      2 * (k * v 2 + (1 - v 3) * c 2), square k c v - (1 - v 3)]

/-- Over a point `x` of space the factor is `2 |k x + c|² / (|x|² + 1)`. -/
theorem square_stereoInv (x : EuclideanSpace ℝ (Fin 3)) :
    square k c (Knot.stereoInv x : EuclideanSpace ℝ (Fin 4)) =
      2 * ‖k • x + c‖ ^ 2 / (‖x‖ ^ 2 + 1) := by
  have hpos : (0 : ℝ) < ‖x‖ ^ 2 + 1 := by positivity
  have hn : ‖k • x + c‖ ^ 2 =
      k ^ 2 * ‖x‖ ^ 2 + 2 * k * (c 0 * x 0 + c 1 * x 1 + c 2 * x 2) +
        (c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2) := by
    rw [Knot.norm_sq_eq_sum_three, Knot.norm_sq_eq_sum_three]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [hn, square, Knot.stereoInv_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp
  ring

/-- The denominator does not vanish over a point of space. -/
theorem denominator_stereoInv (x : EuclideanSpace ℝ (Fin 3)) :
    square k c (Knot.stereoInv x : EuclideanSpace ℝ (Fin 4)) +
      (1 - (Knot.stereoInv x : EuclideanSpace ℝ (Fin 4)) 3) =
        2 * (‖k • x + c‖ ^ 2 + 1) / (‖x‖ ^ 2 + 1) := by
  have hpos : (0 : ℝ) < ‖x‖ ^ 2 + 1 := by positivity
  rw [square_stereoInv, Knot.stereoInv_apply]
  simp only [Matrix.cons_val]
  field_simp
  ring

/-- Over a point of space the map is the similarity. -/
theorem ambient_stereoInv (x : EuclideanSpace ℝ (Fin 3)) :
    ambient k c (Knot.stereoInv x : EuclideanSpace ℝ (Fin 4)) =
      (Knot.stereoInv (k • x + c) : EuclideanSpace ℝ (Fin 4)) := by
  have hpos : (0 : ℝ) < ‖x‖ ^ 2 + 1 := by positivity
  have hpos' : (0 : ℝ) < ‖k • x + c‖ ^ 2 + 1 := by positivity
  rw [ambient, denominator_stereoInv, square_stereoInv, Knot.stereoInv_apply,
    Knot.stereoInv_apply]
  ext i
  fin_cases i <;>
    simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue] <;>
    field_simp <;> ring

/-- At the pole the denominator is `2 k²`. -/
theorem denominator_pole :
    square k c (Knot.spherePole : EuclideanSpace ℝ (Fin 4)) +
      (1 - (Knot.spherePole : EuclideanSpace ℝ (Fin 4)) 3) = 2 * k ^ 2 := by
  simp [square, Knot.spherePole]
  ring

variable {k}

/-- The map fixes the pole. -/
theorem ambient_pole (hk : k ≠ 0) :
    ambient k c (Knot.spherePole : EuclideanSpace ℝ (Fin 4)) =
      (Knot.spherePole : EuclideanSpace ℝ (Fin 4)) := by
  rw [ambient, denominator_pole]
  ext i
  fin_cases i <;> simp [square, Knot.spherePole]
  field_simp
  ring

/-- The denominator does not vanish on the 3-sphere. -/
theorem denominator_ne_zero (hk : k ≠ 0) (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    square k c y + (1 - (y : EuclideanSpace ℝ (Fin 4)) 3) ≠ 0 := by
  by_cases hy : y = Knot.spherePole
  · subst hy
    rw [denominator_pole]
    positivity
  · rw [← Knot.stereoInv_stereoProj_of_ne_spherePole hy, denominator_stereoInv]
    positivity

/-- The map keeps the 3-sphere. -/
theorem ambient_mem (hk : k ≠ 0) (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ambient k c y ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  by_cases hy : y = Knot.spherePole
  · subst hy
    rw [ambient_pole c hk]
    exact Knot.spherePole.2
  · rw [← Knot.stereoInv_stereoProj_of_ne_spherePole hy, ambient_stereoInv]
    exact (Knot.stereoInv _).2

/-- The similarity `x ↦ k x + c` on the 3-sphere. -/
def map (hk : k ≠ 0) (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨ambient k c y, ambient_mem c hk y⟩

/-- The map is the similarity over space. -/
theorem map_stereoInv (hk : k ≠ 0) (x : EuclideanSpace ℝ (Fin 3)) :
    map c hk (Knot.stereoInv x) = Knot.stereoInv (k • x + c) :=
  Subtype.ext (ambient_stereoInv k c x)

/-- The map fixes the pole, as a point of the 3-sphere. -/
theorem map_pole (hk : k ≠ 0) : map c hk Knot.spherePole = Knot.spherePole :=
  Subtype.ext (ambient_pole c hk)

/-- The map is smooth. -/
theorem contMDiff_map (hk : k ≠ 0) : ContMDiff (𝓡 3) (𝓡 3) ∞ (map c hk) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hc : ∀ j : Fin 4, ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 4) => z j :=
    fun j => contDiff_euclidean.1 contDiff_id j
  have hs : ContDiff ℝ ∞ (square k c) := by
    unfold square
    have h0 := hc 0; have h1 := hc 1; have h2 := hc 2; have h3 := hc 3
    fun_prop
  have hnum : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 4) =>
      (!₂[2 * (k * v 0 + (1 - v 3) * c 0), 2 * (k * v 1 + (1 - v 3) * c 1),
        2 * (k * v 2 + (1 - v 3) * c 2), square k c v - (1 - v 3)] :
          EuclideanSpace ℝ (Fin 4)) := by
    rw [contDiff_euclidean]
    have h0 := hc 0; have h1 := hc 1; have h2 := hc 2; have h3 := hc 3
    intro i
    fin_cases i <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.zero_eta,
        Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;> fun_prop
  refine ContMDiff.codRestrict_sphere (fun y => ?_) (ambient_mem c hk)
  refine ContMDiffAt.comp (g := ambient k c) y ?_ (contMDiff_coe_sphere (n := 3) y)
  refine ContDiffAt.contMDiffAt ?_
  have hden : ContDiffAt ℝ ∞
      (fun v : EuclideanSpace ℝ (Fin 4) => (square k c v + (1 - v 3))⁻¹)
      (y : EuclideanSpace ℝ (Fin 4)) :=
    (hs.add (contDiff_const.sub (hc 3))).contDiffAt.inv (denominator_ne_zero c hk y)
  exact hden.smul hnum.contDiffAt

/-- Two similarities compose to the similarity of the products. -/
theorem map_map {l : ℝ} (d : EuclideanSpace ℝ (Fin 3)) (hk : k ≠ 0) (hl : l ≠ 0)
    (h : ∀ x : EuclideanSpace ℝ (Fin 3), l • (k • x + c) + d = x)
    (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : map d hl (map c hk y) = y := by
  by_cases hy : y = Knot.spherePole
  · subst hy
    rw [map_pole, map_pole]
  · rw [← Knot.stereoInv_stereoProj_of_ne_spherePole hy, map_stereoInv, map_stereoInv, h]

end SphereSimilarity

/-- The similarity `RibbonGraphB.roundScale` as a diffeomorphism of the 3-sphere. -/
def roundSimilarity : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 where
  toFun := SphereSimilarity.map (k := (4 : ℝ)) !₂[-2, -2, -2] (by norm_num)
  invFun := SphereSimilarity.map (k := (4⁻¹ : ℝ)) !₂[1 / 2, 1 / 2, 1 / 2] (by norm_num)
  left_inv := SphereSimilarity.map_map (k := (4 : ℝ)) (l := (4⁻¹ : ℝ)) _ _ (by norm_num)
      (by norm_num) fun x => by
    ext i
    fin_cases i <;> simp <;> ring
  right_inv := SphereSimilarity.map_map (k := (4⁻¹ : ℝ)) (l := (4 : ℝ)) _ _ (by norm_num)
      (by norm_num) fun x => by
    ext i
    fin_cases i <;> simp <;> ring
  contMDiff_toFun := SphereSimilarity.contMDiff_map (k := (4 : ℝ)) _ (by norm_num)
  contMDiff_invFun := SphereSimilarity.contMDiff_map (k := (4⁻¹ : ℝ)) _ (by norm_num)

/-- The diffeomorphism carries the inverse stereographic projection to the round chart. -/
theorem roundSimilarity_stereoInv (p : ℝ × ℝ × ℝ) :
    roundSimilarity (Knot.stereoInv !₂[p.1, p.2.1, p.2.2]) = roundChart p := by
  show SphereSimilarity.map (k := (4 : ℝ)) !₂[-2, -2, -2] (by norm_num) _ = _
  refine (SphereSimilarity.map_stereoInv (k := (4 : ℝ)) !₂[-2, -2, -2] (by norm_num) _).trans (congrArg Knot.stereoInv ?_)
  rw [roundScale, Skein.ofCoords3_apply]
  ext i
  fin_cases i <;> simp <;> ring

/-- The diffeomorphism preserves the orientation of the 3-sphere. -/
theorem preserves_roundSimilarity :
    (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) roundSimilarity := by
  have hrank : (1 : Cardinal) < Module.rank ℝ (EuclideanSpace ℝ (Fin 4)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  have hpre : IsPreconnected (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
    have := isPreconnected_iff_preconnectedSpace.1
      (isPreconnected_sphere hrank (0 : EuclideanSpace ℝ (Fin 4)) 1)
    exact isPreconnected_univ
  intro y
  refine Manifold.Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt
    (n := (∞ : WithTop ℕ∞)) (by simp) hpre (fun x _ => roundSimilarity.isLocalDiffeomorph x)
    (mem_univ ((fun p : ℝ × ℝ × ℝ => Knot.stereoInv !₂[p.1, p.2.1, p.2.2]) (0, 0, 0))) ?_
    (mem_univ y)
  have hcomp : ⇑roundSimilarity ∘ (fun p : ℝ × ℝ × ℝ => Knot.stereoInv !₂[p.1, p.2.1, p.2.2]) =
      roundChart := funext roundSimilarity_stereoInv
  have hd : MDifferentiableAt (𝓡 3) (𝓡 3) roundSimilarity
      ((fun p : ℝ × ℝ × ℝ => Knot.stereoInv !₂[p.1, p.2.1, p.2.2]) (0, 0, 0)) :=
    roundSimilarity.contMDiff.mdifferentiableAt (by simp)
  have hj : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3)
      (fun p : ℝ × ℝ × ℝ => Knot.stereoInv !₂[p.1, p.2.1, p.2.2]) (0, 0, 0) :=
    (contMDiff_stereoInv_coords _).mdifferentiableAt (by simp)
  have hc : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (Manifold.sphereOrientation 3)
      (⇑roundSimilarity ∘ fun p : ℝ × ℝ × ℝ => Knot.stereoInv !₂[p.1, p.2.1, p.2.2]) (0, 0, 0) := by
    rw [hcomp]
    exact preserves_roundChart _
  exact Manifold.Orientation.PreservesAt.of_comp_right
    (j := fun p : ℝ × ℝ × ℝ => Knot.stereoInv !₂[p.1, p.2.1, p.2.2]) (ψ := ⇑roundSimilarity)
    (preserves_stereoInv_coords _) hc hd hj

end CGP
