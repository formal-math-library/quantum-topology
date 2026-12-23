/-
A nice Heegaard diagram of the product of the two-sphere and the circle.
-/
import Canon.Lemmas.Checks.BigonDiagram.Code
import Canon.Lemmas.Manifold3.HeegaardSphereCircle

/-!
# The hat Heegaard Floer homology of the product of the two-sphere and the circle

The equator splits the product into two solid tori. The equator over a point and a wave around it
are attaching circles that cross in two points.

## Main result

* `Checks.BigonDiagram.isHatHomology`: the hat homology is that of a code with two bigons, of
  dimension two.
-/

open Set Complex Topology HeegaardFloer Manifold3 Metric
open scoped Real

noncomputable section

namespace Checks.BigonDiagram

/-- The wave in terms of the sine. -/
theorem arcsin_sin (x : ℝ) : Real.arcsin (Real.sin (2 * π * x)) = 2 * π * wave x := by
  have hpi := Real.pi_pos
  obtain ⟨n, hn⟩ : ∃ n : ℤ, |x - n - 1 / 4| ≤ 1 / 2 :=
    ⟨round (x - 1 / 4), by rw [sub_right_comm]; exact abs_sub_round _⟩
  have h0 := wave_add_intCast (x - n) n
  rw [sub_add_cancel, wave_eq hn] at h0
  have hs : Real.sin (2 * π * x) = Real.sin (2 * π * (x - n)) := by
    rw [mul_sub, mul_comm (2 * π) (n : ℝ), Real.sin_sub_int_mul_two_pi]
  obtain ⟨h₁, h₂⟩ := abs_le.1 hn
  rw [h0, hs]
  rcases le_total (x - n) (1 / 4) with h | h
  · rw [abs_of_nonpos (by linarith), Real.arcsin_sin (by nlinarith) (by nlinarith)]
    ring
  · rw [abs_of_nonneg (by linarith), ← Real.sin_pi_sub,
      Real.arcsin_sin (by nlinarith) (by nlinarith)]
    ring

/-- The points of the equator. -/
def equator (u : Circle) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨!₂[(u : ℂ).re, (u : ℂ).im, 0], equatorPoint_mem_sphere u⟩

/-- The covering of the torus over the equator. -/
def cover (z : ℂ) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle :=
  (equator (Circle.exp (2 * π * z.re)), Circle.exp (2 * π * z.im))

/-- The lower circle: the equator over a point. -/
def lower (_ : Fin 1) (u : Circle) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle :=
  (equator u, 1)

/-- The twist that carries the equator over a point to a wave around it. -/
def twist : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle ≃ₜ
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle where
  toFun x := (x.1, x.2 * Circle.exp (Real.arcsin ((x.1 : EuclideanSpace ℝ (Fin 3)) 1)))
  invFun x := (x.1, x.2 / Circle.exp (Real.arcsin ((x.1 : EuclideanSpace ℝ (Fin 3)) 1)))
  left_inv x := by simp
  right_inv x := by simp
  continuous_toFun := by
    have := Real.continuous_arcsin
    fun_prop
  continuous_invFun := by
    have := Real.continuous_arcsin
    fun_prop

/-- The upper circle: a wave around the lower one. -/
def upper (i : Fin 1) (u : Circle) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle :=
  twist (lower i u)

/-- The two circles form a Heegaard diagram. -/
theorem isHeegaardDiagram : IsHeegaardDiagram 1
    {p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle | (p.1 : EuclideanSpace ℝ (Fin 3)) 2 ≤ 0}
    {p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle | 0 ≤ (p.1 : EuclideanSpace ℝ (Fin 3)) 2}
    lower upper := by
  have h := (isAttachingCircles_sphereCircle (σ := 1) (by norm_num) 1 (γ := lower)
    (H := {p | 0 ≤ (p.1 : EuclideanSpace ℝ (Fin 3)) 2})
    (H' := {p | (p.1 : EuclideanSpace ℝ (Fin 3)) 2 ≤ 0}) (fun p => by simp)
    (fun p => by simp) (fun _ _ => rfl) fun _ _ => rfl).image twist
  rw [twist.image_eq_preimage_symm, twist.image_eq_preimage_symm] at h
  exact isHeegaardDiagram_iff.2 ⟨isHeegaardSplitting_sphereCircle,
    isAttachingCircles_sphereCircle (σ := -1) (by norm_num) 1 (fun p => by simp)
      (fun p => by simp) (fun _ _ => rfl) fun _ _ => rfl, h⟩

/-- Two angles in units of a full turn give one point when they differ by an integer. -/
theorem exp_eq_iff {x y : ℝ} :
    Circle.exp (2 * π * x) = Circle.exp (2 * π * y) ↔ ∃ k : ℤ, x = y + k := by
  rw [Circle.exp_eq_exp]
  refine exists_congr fun k => ⟨fun h => ?_, fun h => by rw [h]; ring⟩
  exact mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith)

/-- The points of the equator are determined by their angle. -/
theorem equator_injective : Function.Injective equator := fun u v h => by
  have h1 := congrArg (fun x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
    ((x : EuclideanSpace ℝ (Fin 3)) 0, (x : EuclideanSpace ℝ (Fin 3)) 1)) h
  exact Circle.ext (Complex.ext (congrArg Prod.fst h1) (congrArg Prod.snd h1))

/-- Every point of the sphere at height zero is on the equator. -/
theorem exists_equator {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hx : (x : EuclideanSpace ℝ (Fin 3)) 2 = 0) : ∃ u, equator u = x := by
  have h := sphere_fin_three_sq x
  rw [hx] at h
  refine ⟨⟨⟨(x : EuclideanSpace ℝ (Fin 3)) 0, (x : EuclideanSpace ℝ (Fin 3)) 1⟩,
    mem_sphere_zero_iff_norm.2 ?_⟩, Subtype.ext ?_⟩
  · rw [Complex.norm_def, Complex.normSq_mk, Real.sqrt_eq_one]
    linarith
  · ext i
    fin_cases i
    · rfl
    · rfl
    · exact hx.symm

/-- The two circles and the covering of the torus form a diagram with two bigons. -/
theorem isBigonDiagram : IsBigonDiagram
    ({p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle |
      (p.1 : EuclideanSpace ℝ (Fin 3)) 2 ≤ 0} ∩
        {p | 0 ≤ (p.1 : EuclideanSpace ℝ (Fin 3)) 2})
    cover (Function.uncurry lower) (Function.uncurry upper) where
  continuous := by
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (by fun_prop)
    fun_prop
  range_eq := by
    ext ⟨x, w⟩
    constructor
    · rintro ⟨z, hz⟩
      rw [← hz]
      exact ⟨le_refl (0 : ℝ), le_refl (0 : ℝ)⟩
    · rintro ⟨h₁, h₂⟩
      obtain ⟨u, rfl⟩ := exists_equator (le_antisymm h₁ h₂)
      refine ⟨⟨Complex.arg u / (2 * π), Complex.arg w / (2 * π)⟩, ?_⟩
      simp [cover, mul_div_cancel₀]
  eq_iff z w := by
    rw [cover, cover, Prod.mk.injEq, equator_injective.eq_iff, exp_eq_iff, exp_eq_iff]
    exact ⟨fun ⟨⟨k, hk⟩, l, hl⟩ => ⟨k, l, hk, hl⟩, fun ⟨k, l, hk, hl⟩ => ⟨⟨k, hk⟩, l, hl⟩⟩
  lower_subset := by
    rintro _ ⟨⟨i, u⟩, rfl⟩
    exact ⟨le_refl (0 : ℝ), le_refl (0 : ℝ)⟩
  upper_subset := by
    rintro _ ⟨⟨i, u⟩, rfl⟩
    exact ⟨le_refl (0 : ℝ), le_refl (0 : ℝ)⟩
  lower_iff z := by
    have h : cover z ∈ range (Function.uncurry lower) ↔
        Circle.exp (2 * π * z.im) = Circle.exp (2 * π * 0) := by
      rw [mul_zero, Circle.exp_zero]
      exact ⟨fun ⟨⟨i, u⟩, h⟩ => (congrArg Prod.snd h).symm,
        fun h => ⟨(0, Circle.exp (2 * π * z.re)), Prod.ext rfl h.symm⟩⟩
    rw [h, exp_eq_iff]
    simp
  upper_iff z := by
    have h : cover z ∈ range (Function.uncurry upper) ↔
        Circle.exp (2 * π * z.im) = Circle.exp (2 * π * wave z.re) := by
      have h1 (u : Circle) (i : Fin 1) : Function.uncurry upper (i, u) =
          (equator u, Circle.exp (Real.arcsin (u : ℂ).im)) := Prod.ext rfl (one_mul _)
      have h2 : ((Circle.exp (2 * π * z.re) : Circle) : ℂ).im = Real.sin (2 * π * z.re) := by
        rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
      constructor
      · rintro ⟨⟨i, u⟩, h⟩
        rw [h1] at h
        obtain rfl := equator_injective (congrArg Prod.fst h)
        rw [← arcsin_sin, ← h2]
        exact (congrArg Prod.snd h).symm
      · intro h
        refine ⟨(0, Circle.exp (2 * π * z.re)), ?_⟩
        rw [h1, h2, arcsin_sin, ← h]
        rfl
    rw [h, exp_eq_iff]

/-- **The hat Heegaard Floer homology of `S² × S¹`**: that of the code, of dimension two. -/
theorem isHatHomology : IsHatHomology (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle)
    (hatHomology edge (fun _ => (0 : Fin 1)) base) :=
  ⟨1, _, _, _, _, _, 2, _, _, _, isHeegaardDiagram, isBigonDiagram.isCellCode, hasBigonSquareFaces,
    isAdmissibleCode, ⟨LinearEquiv.refl _ _⟩⟩

end Checks.BigonDiagram

end
