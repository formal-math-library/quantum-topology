/-
Moving finitely many fibres of a linear circle action on the 3-sphere onto a Seifert link.
-/
import Canon.Lemmas.Knot.ConjPow
import Canon.Lemmas.Knot.KeyChain
import Canon.Lemmas.Knot.RingKeys
import Canon.Lemmas.Knot.SphereStretch
import Canon.Lemmas.Manifold3.SeifertFibred.Model

/-!
# Unions of fibres of a linear action on the 3-sphere

For coprime non-zero `a`, `b` the orbits of `θ • (z₁, z₂) = (θ ^ a z₁, θ ^ b z₂)` are the two axes
and, on each torus `|z₁| = r`, the curves on which `ψ = u₁ ^ b / u₂ ^ a` is constant, `u₁`, `u₂`
being the phases.  Changing `ψ` by an amount depending on `r`, and `r` by an amount depending on
`ψ`, moves any finitely many regular orbits onto those of a Seifert link.

## Main results

* `Knot.exists_ambientIsotopic_seifertLink_or_keyChainLink`.
-/

open Set Topology

noncomputable section

namespace Knot

/-- The point `(r u, √(1 - r²) v)` of the sphere. -/
def joinPoint (x : unitInterval × Circle × Circle) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  sphereMk ((x.1 : ℝ) * (x.2.1 : ℂ).re) ((x.1 : ℝ) * (x.2.1 : ℂ).im)
    (√(1 - (x.1 : ℝ) ^ 2) * (x.2.2 : ℂ).re) (√(1 - (x.1 : ℝ) ^ 2) * (x.2.2 : ℂ).im) (by
      have h : ∀ u : Circle, (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 := fun u => by
        have h := Circle.normSq_coe u
        rw [Complex.normSq_apply] at h
        linarith
      have h1 : √(1 - (x.1 : ℝ) ^ 2) ^ 2 = 1 - (x.1 : ℝ) ^ 2 :=
        Real.sq_sqrt (by nlinarith [x.1.2.1, x.1.2.2])
      linear_combination (x.1 : ℝ) ^ 2 * h x.2.1 + √(1 - (x.1 : ℝ) ^ 2) ^ 2 * h x.2.2 + h1)

/-- The first complex coordinate in join coordinates. -/
theorem coord_one_joinPoint (x : unitInterval × Circle × Circle) :
    (⟨(joinPoint x).1 0, (joinPoint x).1 1⟩ : ℂ) = ((x.1 : ℝ) : ℂ) * (x.2.1 : ℂ) := by
  apply Complex.ext <;> simp [joinPoint]

/-- The second complex coordinate in join coordinates. -/
theorem coord_two_joinPoint (x : unitInterval × Circle × Circle) :
    (⟨(joinPoint x).1 2, (joinPoint x).1 3⟩ : ℂ) =
      ((√(1 - (x.1 : ℝ) ^ 2) : ℝ) : ℂ) * (x.2.2 : ℂ) := by
  apply Complex.ext <;> simp [joinPoint]

/-- Join coordinates are continuous. -/
theorem continuous_joinPoint : Continuous joinPoint := by
  have hu : Continuous fun x : unitInterval × Circle × Circle => (x.2.1 : ℂ) := by fun_prop
  have hv : Continuous fun x : unitInterval × Circle × Circle => (x.2.2 : ℂ) := by fun_prop
  exact continuous_sphereMk (.mul (by fun_prop) (Complex.continuous_re.comp hu))
    (.mul (by fun_prop) (Complex.continuous_im.comp hu))
    (.mul (by fun_prop) (Complex.continuous_re.comp hv))
    (.mul (by fun_prop) (Complex.continuous_im.comp hv)) _

/-- Every point of the sphere has join coordinates. -/
theorem surjective_joinPoint : Function.Surjective joinPoint := by
  intro p
  have hs := sum_sq_apply_sphere p
  have hn : ∀ x y : ℝ, ‖(⟨x, y⟩ : ℂ)‖ ^ 2 = x ^ 2 + y ^ 2 := fun x y => by
    rw [Complex.sq_norm, Complex.normSq_mk]
    ring
  have h1 : ‖(⟨p.1 0, p.1 1⟩ : ℂ)‖ ≤ 1 := by
    nlinarith [hn (p.1 0) (p.1 1), norm_nonneg (⟨p.1 0, p.1 1⟩ : ℂ), sq_nonneg (p.1 2),
      sq_nonneg (p.1 3)]
  have h2 : √(1 - ‖(⟨p.1 0, p.1 1⟩ : ℂ)‖ ^ 2) = ‖(⟨p.1 2, p.1 3⟩ : ℂ)‖ := by
    have h0 : (0 : ℝ) ≤ 1 - ‖(⟨p.1 0, p.1 1⟩ : ℂ)‖ ^ 2 := by
      nlinarith [hn (p.1 0) (p.1 1), sq_nonneg (p.1 2), sq_nonneg (p.1 3)]
    rw [Real.sqrt_eq_iff_eq_sq h0 (norm_nonneg _), hn, hn]
    linarith
  obtain ⟨u, hu⟩ := exists_circle_mul_norm ⟨p.1 0, p.1 1⟩
  obtain ⟨v, hv⟩ := exists_circle_mul_norm ⟨p.1 2, p.1 3⟩
  refine ⟨(⟨_, norm_nonneg _, h1⟩, u, v), ?_⟩
  have hz := coord_one_joinPoint (⟨_, norm_nonneg _, h1⟩, u, v)
  have hw := coord_two_joinPoint (⟨_, norm_nonneg _, h1⟩, u, v)
  rw [← hu] at hz
  rw [h2, ← hv] at hw
  exact sphere_ext_apply (congrArg Complex.re hz) (congrArg Complex.im hz)
    (congrArg Complex.re hw) (congrArg Complex.im hw)

/-- Join coordinates are unique but for the circle that an end of the interval collapses. -/
theorem joinPoint_eq_iff {x y : unitInterval × Circle × Circle} :
    joinPoint x = joinPoint y ↔ x.1 = y.1 ∧ (x.1 = 0 ∨ x.2.1 = y.2.1) ∧
      (x.1 = 1 ∨ x.2.2 = y.2.2) := by
  constructor
  · intro h
    have h1 : ((x.1 : ℝ) : ℂ) * (x.2.1 : ℂ) = ((y.1 : ℝ) : ℂ) * (y.2.1 : ℂ) := by
      rw [← coord_one_joinPoint, ← coord_one_joinPoint, h]
    have h2 : ((√(1 - (x.1 : ℝ) ^ 2) : ℝ) : ℂ) * (x.2.2 : ℂ) =
        ((√(1 - (y.1 : ℝ) ^ 2) : ℝ) : ℂ) * (y.2.2 : ℂ) := by
      rw [← coord_two_joinPoint, ← coord_two_joinPoint, h]
    have hr : x.1 = y.1 := Subtype.ext <| by
      simpa [Real.norm_eq_abs, abs_of_nonneg x.1.2.1, abs_of_nonneg y.1.2.1, Circle.norm_coe] using
        congrArg norm h1
    rw [← hr] at h1 h2
    refine ⟨hr, (em (x.1 = 0)).imp_right fun h0 => ?_, (em (x.1 = 1)).imp_right fun h0 => ?_⟩
    · exact Circle.ext (mul_left_cancel₀
        (Complex.ofReal_ne_zero.2 fun e => h0 (Subtype.ext e)) h1)
    · refine Circle.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 fun e => ?_) h2)
      rw [Real.sqrt_eq_zero (by nlinarith [x.1.2.1, x.1.2.2])] at e
      exact h0 (Subtype.ext (show (x.1 : ℝ) = 1 by nlinarith [x.1.2.1]))
  · rintro ⟨hr, h1, h2⟩
    have e1 : ((x.1 : ℝ) : ℂ) * (x.2.1 : ℂ) = ((y.1 : ℝ) : ℂ) * (y.2.1 : ℂ) := by
      rw [← hr]
      rcases h1 with h | h <;> simp [h]
    have e2 : ((√(1 - (x.1 : ℝ) ^ 2) : ℝ) : ℂ) * (x.2.2 : ℂ) =
        ((√(1 - (y.1 : ℝ) ^ 2) : ℝ) : ℂ) * (y.2.2 : ℂ) := by
      rw [← hr]
      rcases h2 with h | h <;> simp [h]
    rw [← coord_one_joinPoint, ← coord_one_joinPoint] at e1
    rw [← coord_two_joinPoint, ← coord_two_joinPoint] at e2
    exact sphere_ext_apply (congrArg Complex.re e1) (congrArg Complex.im e1)
      (congrArg Complex.re e2) (congrArg Complex.im e2)

/-- The torus coordinate of an orbit of the action of type `(a, b)` and the radius of its torus. -/
def orbitCoord (a b : ℤ) (x : unitInterval × Circle × Circle) : unitInterval × Circle :=
  (x.1, x.2.1 ^ b / x.2.2 ^ a)

/-- The regular orbits with coordinates in `C` and the axes named by `Y`. -/
def fibreUnion (a b : ℤ) (C : Set (unitInterval × Circle)) (Y : Set (Fin 2)) :
    Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  joinPoint '' {x | orbitCoord a b x ∈ C ∨ (0 ∈ Y ∧ x.1 = 1) ∨ (1 ∈ Y ∧ x.1 = 0)}

/-- Membership of a union of fibres in join coordinates. -/
theorem joinPoint_mem_fibreUnion_iff {a b : ℤ} {C : Set (unitInterval × Circle)}
    {Y : Set (Fin 2)} (hC : ∀ c ∈ C, c.1 ≠ 0 ∧ c.1 ≠ 1) (x : unitInterval × Circle × Circle) :
    joinPoint x ∈ fibreUnion a b C Y ↔
      orbitCoord a b x ∈ C ∨ (0 ∈ Y ∧ x.1 = 1) ∨ (1 ∈ Y ∧ x.1 = 0) := by
  refine ⟨?_, fun h => mem_image_of_mem joinPoint h⟩
  rintro ⟨y, hy, h⟩
  obtain ⟨hr, hu, hv⟩ := joinPoint_eq_iff.1 h
  rcases hy with hy | hy | hy
  · obtain ⟨h0, h1⟩ := hC _ hy
    have he : y = x := Prod.ext hr (Prod.ext (hu.resolve_left h0) (hv.resolve_left h1))
    exact Or.inl (he ▸ hy)
  · exact Or.inr (Or.inl (hr ▸ hy))
  · exact Or.inr (Or.inr (hr ▸ hy))

/-- Changing the torus coordinate of every orbit by an amount depending on the radius. -/
theorem ambientIsotopic_fibreUnion_twist {a b s t : ℤ} (hst : a * s + b * t = 1)
    (f : C(unitInterval, ℝ)) (C : Set (unitInterval × Circle)) (Y : Set (Fin 2)) :
    AmbientIsotopic (fibreUnion a b C Y)
      (fibreUnion a b ((fun c => (c.1, c.2 * Circle.exp (f c.1))) '' C) Y) := by
  let Φ : ℝ × (unitInterval × Circle × Circle) → unitInterval × Circle × Circle := fun p =>
    (p.2.1, p.2.2.1 * Circle.exp (p.1 * f p.2.1) ^ t, p.2.2.2 / Circle.exp (p.1 * f p.2.1) ^ s)
  have he : Continuous fun p : ℝ × (unitInterval × Circle × Circle) =>
      Circle.exp (p.1 * f p.2.1) := by fun_prop
  refine ambientIsotopic_image_of_flow continuous_joinPoint surjective_joinPoint (Φ := Φ)
    (.prodMk (by fun_prop) (.prodMk (.mul (by fun_prop) (he.zpow t))
      ((show Continuous fun p : ℝ × (unitInterval × Circle × Circle) => p.2.2.2 by fun_prop).div'
        (he.zpow s)))) (fun x => by simp [Φ]) (fun r x => ?_) (fun r x y h => ?_) fun x => ?_
  · simp only [Φ, neg_mul, Circle.exp_neg, inv_zpow]
    refine Prod.ext rfl (Prod.ext (mul_inv_cancel_right _ _) ?_)
    rw [div_inv_eq_mul]
    exact div_mul_cancel _ _
  · obtain ⟨hr, hu, hv⟩ := joinPoint_eq_iff.1 h
    exact joinPoint_eq_iff.2 ⟨hr, hu.imp_right fun e => by simp only [Φ, hr, e],
      hv.imp_right fun e => by simp only [Φ, hr, e]⟩
  · have hψ : orbitCoord a b (Φ (1, x)) =
        ((orbitCoord a b x).1, (orbitCoord a b x).2 * Circle.exp (f (orbitCoord a b x).1)) := by
      refine Prod.ext rfl ?_
      simp only [orbitCoord, Φ, one_mul, mul_zpow, div_zpow, ← zpow_mul]
      have h1 : Circle.exp (f x.1) ^ (t * b) * Circle.exp (f x.1) ^ (s * a) =
          Circle.exp (f x.1) := by
        rw [← zpow_add, show t * b + s * a = 1 by linarith, zpow_one]
      rw [div_div_eq_mul_div, mul_assoc, h1, mul_div_right_comm]
    have hinj : Function.Injective fun c : unitInterval × Circle =>
        (c.1, c.2 * Circle.exp (f c.1)) := fun c d h => by
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      simp only at h1 h2
      rw [h1] at h2
      exact Prod.ext h1 (mul_right_cancel h2)
    simp only [mem_ofPred_eq, hψ, hinj.mem_set_image (a := orbitCoord a b x)]
    rfl

/-- Changing the radius of every orbit by an amount depending on its torus coordinate. -/
theorem ambientIsotopic_fibreUnion_radial (a b : ℤ) (f : C(Circle, ℝ))
    (C : Set (unitInterval × Circle)) (Y : Set (Fin 2)) :
    AmbientIsotopic (fibreUnion a b C Y)
      (fibreUnion a b ((fun c => (intervalFlow (f c.2) c.1, c.2)) '' C) Y) := by
  let Φ : ℝ × (unitInterval × Circle × Circle) → unitInterval × Circle × Circle := fun p =>
    (intervalFlow (p.1 * f (orbitCoord a b p.2).2) p.2.1, p.2.2)
  have hψ : Continuous fun x : unitInterval × Circle × Circle => (orbitCoord a b x).2 :=
    ((continuous_fst.comp continuous_snd).zpow b).div'
      ((continuous_snd.comp continuous_snd).zpow a)
  have hm : Continuous fun p : ℝ × (unitInterval × Circle × Circle) =>
      (p.1 * f (orbitCoord a b p.2).2, p.2.1) :=
    .prodMk (continuous_fst.mul (f.continuous.comp (hψ.comp continuous_snd))) (by fun_prop)
  refine ambientIsotopic_image_of_flow continuous_joinPoint surjective_joinPoint (Φ := Φ)
    (.prodMk (continuous_intervalFlow.comp hm) (by fun_prop))
    (fun x => by simp [Φ, intervalFlow_zero])
    (fun r x => Prod.ext (by simp [Φ, orbitCoord, neg_mul, intervalFlow_neg]) rfl)
    (fun r x y h => ?_) fun x => ?_
  · obtain ⟨hr, hu, hv⟩ := joinPoint_eq_iff.1 h
    rw [joinPoint_eq_iff]
    rcases em (x.1 = 0) with h0 | h0
    · have h0' : y.1 = 0 := hr ▸ h0
      exact ⟨by simp [Φ, intervalFlow_eq_zero_iff.2 h0, intervalFlow_eq_zero_iff.2 h0'],
        Or.inl (intervalFlow_eq_zero_iff.2 h0),
        Or.inr (hv.resolve_left fun h1 => zero_ne_one (h0.symm.trans h1))⟩
    rcases em (x.1 = 1) with h1 | h1
    · have h1' : y.1 = 1 := hr ▸ h1
      exact ⟨by simp [Φ, intervalFlow_eq_one_iff.2 h1, intervalFlow_eq_one_iff.2 h1'],
        Or.inr (hu.resolve_left h0), Or.inl (intervalFlow_eq_one_iff.2 h1)⟩
    rw [show x = y from Prod.ext hr (Prod.ext (hu.resolve_left h0) (hv.resolve_left h1))]
    exact ⟨rfl, Or.inr rfl, Or.inr rfl⟩
  · have hinj : Function.Injective fun c : unitInterval × Circle =>
        (intervalFlow (f c.2) c.1, c.2) := fun c d h => by
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      simp only at h1 h2
      refine Prod.ext ?_ h2
      rw [← intervalFlow_neg (f c.2) c.1, h1, h2, intervalFlow_neg]
    have hψ1 : orbitCoord a b (Φ (1, x)) =
        (intervalFlow (f (orbitCoord a b x).2) (orbitCoord a b x).1, (orbitCoord a b x).2) := by
      simp [Φ, orbitCoord]
    simp only [mem_ofPred_eq, hψ1, hinj.mem_set_image (a := orbitCoord a b x)]
    simp [Φ]

/-- Orbits of distinct radii get any torus coordinates. -/
theorem ambientIsotopic_fibreUnion_of_radii {a b : ℤ} (hab : IsCoprime a b) {ι : Type*} [Finite ι]
    (r : ι → unitInterval) (hr : Function.Injective r) (ψ ψ' : ι → Circle) (Y : Set (Fin 2)) :
    AmbientIsotopic (fibreUnion a b (range fun j => (r j, ψ j)) Y)
      (fibreUnion a b (range fun j => (r j, ψ' j)) Y) := by
  obtain ⟨s, t, hst⟩ := hab
  obtain ⟨f, hf⟩ := exists_continuousMap_eq hr fun j => Complex.arg ((ψ' j / ψ j : Circle) : ℂ)
  have h := ambientIsotopic_fibreUnion_twist (a := a) (b := b) (s := s) (t := t) (by linarith) f
    (range fun j => (r j, ψ j)) Y
  rw [← range_comp] at h
  simpa only [Function.comp_def, ContinuousMap.coe_mk, hf, Circle.exp_arg, mul_div_cancel] using h

/-- Orbits of distinct torus coordinates get any radii. -/
theorem ambientIsotopic_fibreUnion_of_angles (a b : ℤ) {ι : Type*} [Finite ι]
    (r r' : ι → unitInterval) (hr : ∀ j, r j ≠ 0 ∧ r j ≠ 1) (hr' : ∀ j, r' j ≠ 0 ∧ r' j ≠ 1)
    (ψ : ι → Circle) (hψ : Function.Injective ψ) (Y : Set (Fin 2)) :
    AmbientIsotopic (fibreUnion a b (range fun j => (r j, ψ j)) Y)
      (fibreUnion a b (range fun j => (r' j, ψ j)) Y) := by
  choose L hL using fun j => exists_intervalFlow_eq (hr j).1 (hr j).2 (hr' j).1 (hr' j).2
  obtain ⟨f, hf⟩ := exists_continuousMap_eq hψ L
  have h := ambientIsotopic_fibreUnion_radial a b f (range fun j => (r j, ψ j)) Y
  rw [← range_comp] at h
  simpa [Function.comp_def, hf, hL] using h

/-- A twist by a generic multiple of the radius separates the torus coordinates. -/
theorem exists_injective_mul_exp {ι : Type*} [Finite ι] {c : ι → unitInterval × Circle}
    (hc : Function.Injective c) :
    ∃ ε : ℝ, Function.Injective fun j => (c j).2 * Circle.exp (ε * (c j).1) := by
  have hbad : (⋃ q : {q : ι × ι // (c q.1).1 ≠ (c q.2).1}, {ε : ℝ |
      (c q.1.1).2 * Circle.exp (ε * (c q.1.1).1) =
        (c q.1.2).2 * Circle.exp (ε * (c q.1.2).1)}).Countable := by
    refine countable_iUnion fun q => (countable_range fun m : ℤ =>
      (Complex.arg (((c q.1.2).2 / (c q.1.1).2 : Circle) : ℂ) + m * (2 * Real.pi)) /
        (((c q.1.1).1 : ℝ) - (c q.1.2).1)).mono fun ε hε => ?_
    have hd : ((c q.1.1).1 : ℝ) - (c q.1.2).1 ≠ 0 := sub_ne_zero.2 fun e => q.2 (Subtype.ext e)
    have he : Circle.exp (ε * (((c q.1.1).1 : ℝ) - (c q.1.2).1)) =
        Circle.exp (Complex.arg (((c q.1.2).2 / (c q.1.1).2 : Circle) : ℂ)) := by
      rw [Circle.exp_arg, mul_sub, Circle.exp_sub, div_eq_div_iff_mul_eq_mul, mul_comm]
      exact hε
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 he
    exact ⟨m, by simp only; rw [← hm]; field_simp⟩
  by_contra! h
  refine Cardinal.not_countable_real (hbad.mono fun ε _ => ?_)
  obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.1 (h ε)
  refine mem_iUnion.2 ⟨⟨(i, j), fun e => hne (hc (Prod.ext e ?_))⟩, hij⟩
  rw [e] at hij
  exact mul_right_cancel hij

/-- Any `k` regular orbits are carried to `k` chosen ones, keeping the axes. -/
theorem ambientIsotopic_fibreUnion_of_injective {a b : ℤ} (hab : IsCoprime a b) {k : ℕ}
    {c : Fin k → unitInterval × Circle} (hc : Function.Injective c)
    (hc1 : ∀ j, (c j).1 ≠ 0 ∧ (c j).1 ≠ 1) {r₀ : unitInterval} (hr₀ : r₀ ≠ 0 ∧ r₀ ≠ 1)
    (ψ₀ : Fin k → Circle) (hψ₀ : Function.Injective ψ₀) (Y : Set (Fin 2)) :
    AmbientIsotopic (fibreUnion a b (range c) Y)
      (fibreUnion a b (range fun j => (r₀, ψ₀ j)) Y) := by
  obtain ⟨s, t, hst⟩ := hab
  obtain ⟨ε, hε⟩ := exists_injective_mul_exp hc
  have e1 := ambientIsotopic_fibreUnion_twist (a := a) (b := b) (s := s) (t := t) (by linarith)
    ⟨fun r => ε * (r : ℝ), by fun_prop⟩ (range c) Y
  rw [← range_comp] at e1
  let r₁ : Fin k → unitInterval := fun j => ⟨((j : ℕ) + 1) / (k + 1), by positivity, by
    rw [div_le_one (by positivity)]
    exact_mod_cast (Nat.succ_le_succ j.isLt.le)⟩
  have hr₁ : Function.Injective r₁ := fun i j h => by
    have h : ((i : ℕ) + 1 : ℝ) / (k + 1) = ((j : ℕ) + 1) / (k + 1) := congrArg Subtype.val h
    rw [div_left_inj' (by positivity), add_left_inj] at h
    exact Fin.ext (by exact_mod_cast h)
  have hr₁' : ∀ j, r₁ j ≠ 0 ∧ r₁ j ≠ 1 := fun j =>
    ⟨fun h => by
      have h : ((j : ℕ) + 1 : ℝ) / (k + 1) = 0 := congrArg Subtype.val h
      rw [div_eq_zero_iff] at h
      rcases h with h | h <;> linarith [(Nat.cast_nonneg (α := ℝ) (j : ℕ)),
        (Nat.cast_nonneg (α := ℝ) k)],
    fun h => by
      have h : ((j : ℕ) + 1 : ℝ) / (k + 1) = 1 := congrArg Subtype.val h
      rw [div_eq_one_iff_eq (by positivity), add_left_inj] at h
      exact j.isLt.ne (by exact_mod_cast h)⟩
  exact ((e1.trans (ambientIsotopic_fibreUnion_of_angles a b (fun j => (c j).1) r₁ hc1 hr₁'
    (fun j => (c j).2 * Circle.exp (ε * (c j).1)) hε Y)).trans
    (ambientIsotopic_fibreUnion_of_radii ⟨s, t, hst⟩ r₁ hr₁ _ ψ₀ Y)).trans
    (ambientIsotopic_fibreUnion_of_angles a b r₁ (fun _ => r₀) hr₁' (fun _ => hr₀) ψ₀ hψ₀ Y)

/-- The power with conjugates of a point in polar form. -/
theorem conjPow_ofReal_mul (r : ℝ) (u : Circle) (n : ℤ) :
    conjPow ((r : ℂ) * u) n = ((r ^ n.natAbs : ℝ) : ℂ) * ((u ^ n : Circle) : ℂ) := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · simp [conjPow, mul_pow]
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [conjPow]
    · unfold conjPow
      rw [if_neg (by omega), neg_neg, Int.toNat_natCast, map_mul, Complex.conj_ofReal, mul_pow,
        Int.natAbs_neg, Int.natAbs_natCast, zpow_neg, zpow_natCast, ← inv_pow, Circle.coe_pow,
        Circle.coe_inv_eq_conj, Complex.ofReal_pow]

/-- The axes named by `Y`, in coordinates. -/
theorem joinPoint_axes (Y : Set (Fin 2)) (x : unitInterval × Circle × Circle) :
    ((0 ∈ Y ∧ (joinPoint x).1 2 = 0 ∧ (joinPoint x).1 3 = 0) ∨
      (1 ∈ Y ∧ (joinPoint x).1 0 = 0 ∧ (joinPoint x).1 1 = 0)) ↔
      (0 ∈ Y ∧ x.1 = 1) ∨ (1 ∈ Y ∧ x.1 = 0) := by
  have h : ∀ z w : ℝ, z = 0 ∧ w = 0 ↔ (⟨z, w⟩ : ℂ) = 0 := fun z w => by simp [Complex.ext_iff]
  rw [h, h, coord_one_joinPoint, coord_two_joinPoint]
  simp only [mul_eq_zero, Circle.coe_ne_zero, or_false, Complex.ofReal_eq_zero]
  rw [Real.sqrt_eq_zero (by nlinarith [x.1.2.1, x.1.2.2]), Subtype.ext_iff, Subtype.ext_iff]
  simp only [Icc.coe_zero, Icc.coe_one]
  refine or_congr (and_congr_right fun _ => ⟨fun h => ?_, fun h => by rw [h]; norm_num⟩) Iff.rfl
  nlinarith [x.1.2.1]

/-- A Seifert link, as a union of orbits. -/
theorem exists_seifertLink_eq_fibreUnion {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) {k : ℕ} (hk : 0 < k)
    (Y : Set (Fin 2)) :
    ∃ r₀ : unitInterval, (r₀ ≠ 0 ∧ r₀ ≠ 1) ∧ seifertLink (k * b) (k * a) Y =
      fibreUnion a b
        (range fun j : Fin k => (r₀, Circle.exp (2 * Real.pi * (j : ℕ) / k))) Y := by
  have hP : 0 < ((k : ℤ) * b).natAbs := Int.natAbs_pos.2 (mul_ne_zero (by omega) hb)
  have hQ : 0 < ((k : ℤ) * a).natAbs := Int.natAbs_pos.2 (mul_ne_zero (by omega) ha)
  obtain ⟨r, r', hr, hr', hsum, hpow⟩ := exists_pos_sq_add_sq_eq_one_and_pow_eq_pow hP hQ
  have hr1 : r < 1 := by nlinarith
  have hs : √(1 - r ^ 2) = r' := by
    rw [show 1 - r ^ 2 = r' ^ 2 by linarith, Real.sqrt_sq hr'.le]
  let r₀ : unitInterval := ⟨r, hr.le, hr1.le⟩
  have hr₀ : r₀ ≠ 0 ∧ r₀ ≠ 1 :=
    ⟨fun h => hr.ne' (congrArg Subtype.val h), fun h => hr1.ne (congrArg Subtype.val h)⟩
  refine ⟨r₀, hr₀, ?_⟩
  ext p
  obtain ⟨x, rfl⟩ := surjective_joinPoint p
  rw [joinPoint_mem_fibreUnion_iff (by rintro _ ⟨j, rfl⟩; exact hr₀)]
  simp only [seifertLink_eq_conjPow, mem_union, mem_ofPred_eq, or_assoc]
  rw [joinPoint_axes]
  refine or_congr_left ?_
  rw [coord_one_joinPoint, coord_two_joinPoint, conjPow_ofReal_mul, conjPow_ofReal_mul]
  have hA : ((x.1 : ℝ) ^ ((k : ℤ) * b).natAbs = √(1 - (x.1 : ℝ) ^ 2) ^ ((k : ℤ) * a).natAbs) ↔
      (x.1 : ℝ) = r := by
    refine ⟨fun h => ?_, fun h => by rw [h, hs, hpow]⟩
    rcases lt_trichotomy (x.1 : ℝ) r with hlt | heq | hlt
    · exfalso
      have h1 := pow_lt_pow_left₀ hlt x.1.2.1 hP.ne'
      have h2 : √(1 - r ^ 2) < √(1 - (x.1 : ℝ) ^ 2) :=
        Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith [x.1.2.1])
      rw [hs] at h2
      have := pow_lt_pow_left₀ h2 hr'.le hQ.ne'
      linarith
    · exact heq
    · exfalso
      have h1 := pow_lt_pow_left₀ hlt hr.le hP.ne'
      have h2 : √(1 - (x.1 : ℝ) ^ 2) < √(1 - r ^ 2) :=
        Real.sqrt_lt_sqrt (by nlinarith [x.1.2.1, x.1.2.2]) (by nlinarith)
      rw [hs] at h2
      have := pow_lt_pow_left₀ h2 (Real.sqrt_nonneg _) hQ.ne'
      linarith
  constructor
  · intro h
    have hn := congrArg norm h
    simp only [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg x.1.2.1 _), abs_of_nonneg (pow_nonneg (Real.sqrt_nonneg _) _)] at hn
    have hx := hA.1 hn
    rw [hx, hs, ← hpow] at h
    have hu : x.2.1 ^ ((k : ℤ) * b) = x.2.2 ^ ((k : ℤ) * a) :=
      Circle.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (pow_pos hr _).ne') h)
    have h1 : (orbitCoord a b x).2 ^ (k : ℤ) = 1 := by
      simp only [orbitCoord, div_zpow, ← zpow_mul, mul_comm b, mul_comm a, hu, div_self']
    obtain ⟨m, hm⟩ := Manifold3.exists_exp_of_zpow_eq_one (Int.natCast_ne_zero.2 hk.ne') h1
    have hk' : (k : ℤ) ≠ 0 := by omega
    refine ⟨⟨(m % k).toNat, by
      have := Int.emod_lt_of_pos m (show (0 : ℤ) < k by omega)
      omega⟩, Prod.ext (Subtype.ext hx.symm) ?_⟩
    rw [hm]
    refine Circle.exp_eq_exp.2 ⟨-(m / k), ?_⟩
    have he : (((m % k).toNat : ℕ) : ℝ) = ((m % k : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (Int.emod_nonneg m hk')
    have hd : ((m % k : ℤ) : ℝ) + k * ((m / k : ℤ) : ℝ) = m := by
      exact_mod_cast Int.emod_add_mul_ediv m k
    have hk'' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
    simp only [he]
    push_cast
    field_simp
    linear_combination hd
  · rintro ⟨j, hj⟩
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hj
    have hx : (x.1 : ℝ) = r := (congrArg Subtype.val h1).symm
    have hu : x.2.1 ^ ((k : ℤ) * b) = x.2.2 ^ ((k : ℤ) * a) := by
      rw [← div_eq_one, mul_comm (k : ℤ) b, mul_comm (k : ℤ) a, zpow_mul, zpow_mul, ← div_zpow]
      simp only [orbitCoord] at h2
      rw [← h2, zpow_natCast, ← Circle.exp_natCast_mul, Circle.exp_eq_one]
      exact ⟨(j : ℕ), by
        have hk'' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
        push_cast
        field_simp⟩
    rw [hu, hA.2 hx]

/-- Every point of the circle is a power with any non-zero exponent. -/
theorem exists_zpow_eq_circle {n : ℤ} (hn : n ≠ 0) (w : Circle) : ∃ θ : Circle, θ ^ n = w :=
  ⟨Circle.exp (Complex.arg (w : ℂ) / n), by
    rw [← Circle.exp_intCast_mul, mul_div_cancel₀ _ (Int.cast_ne_zero.2 hn), Circle.exp_arg]⟩

/-- One orbit, in coordinates. -/
theorem exists_zpow_joinPoint_iff {a b : ℤ} (hab : IsCoprime a b) (ha : a ≠ 0) (hb : b ≠ 0)
    (x y : unitInterval × Circle × Circle) :
    (∃ θ : Circle, (⟨(joinPoint y).1 0, (joinPoint y).1 1⟩ : ℂ) =
        (θ ^ a : Circle) * (⟨(joinPoint x).1 0, (joinPoint x).1 1⟩ : ℂ) ∧
      (⟨(joinPoint y).1 2, (joinPoint y).1 3⟩ : ℂ) =
        (θ ^ b : Circle) * (⟨(joinPoint x).1 2, (joinPoint x).1 3⟩ : ℂ)) ↔
      y.1 = x.1 ∧ (x.1 = 0 ∨ x.1 = 1 ∨ orbitCoord a b y = orbitCoord a b x) := by
  have key : ∀ θ : Circle, ((⟨(joinPoint y).1 0, (joinPoint y).1 1⟩ : ℂ) =
        (θ ^ a : Circle) * (⟨(joinPoint x).1 0, (joinPoint x).1 1⟩ : ℂ) ∧
      (⟨(joinPoint y).1 2, (joinPoint y).1 3⟩ : ℂ) =
        (θ ^ b : Circle) * (⟨(joinPoint x).1 2, (joinPoint x).1 3⟩ : ℂ)) ↔
      joinPoint y = joinPoint (x.1, θ ^ a * x.2.1, θ ^ b * x.2.2) := by
    intro θ
    rw [coord_one_joinPoint x, coord_two_joinPoint x]
    have e1 := coord_one_joinPoint (x.1, θ ^ a * x.2.1, θ ^ b * x.2.2)
    have e2 := coord_two_joinPoint (x.1, θ ^ a * x.2.1, θ ^ b * x.2.2)
    rw [Circle.coe_mul, mul_left_comm] at e1 e2
    rw [← e1, ← e2]
    refine ⟨fun h => ?_, fun h => by rw [h]; exact ⟨rfl, rfl⟩⟩
    exact sphere_ext_apply (congrArg Complex.re h.1) (congrArg Complex.im h.1)
      (congrArg Complex.re h.2) (congrArg Complex.im h.2)
  simp only [key, joinPoint_eq_iff]
  constructor
  · rintro ⟨θ, hr, hu, hv⟩
    refine ⟨hr, ?_⟩
    rcases em (x.1 = 0) with h0 | h0
    · exact Or.inl h0
    rcases em (x.1 = 1) with h1 | h1
    · exact Or.inr (Or.inl h1)
    refine Or.inr (Or.inr (Prod.ext hr ?_))
    simp only [orbitCoord, hu.resolve_left (hr.trans_ne h0), hv.resolve_left (hr.trans_ne h1),
      mul_zpow, ← zpow_mul, mul_comm b a]
    exact mul_div_mul_left_eq_div _ _ _
  · rintro ⟨hr, h0 | h1 | he⟩
    · obtain ⟨θ, hθ⟩ := exists_zpow_eq_circle hb (y.2.2 / x.2.2)
      exact ⟨θ, hr, Or.inl (hr.trans h0), Or.inr (by rw [hθ, div_mul_cancel])⟩
    · obtain ⟨θ, hθ⟩ := exists_zpow_eq_circle ha (y.2.1 / x.2.1)
      exact ⟨θ, hr, Or.inr (by rw [hθ, div_mul_cancel]), Or.inl (hr.trans h1)⟩
    · obtain ⟨s, t, hst⟩ := hab
      have hw : (y.2.1 / x.2.1) ^ b = (y.2.2 / x.2.2) ^ a := by
        have h2 := (Prod.ext_iff.1 he).2
        simp only [orbitCoord] at h2
        rw [div_zpow, div_zpow]
        exact (div_eq_div_iff_div_eq_div).1 h2
      refine ⟨(y.2.1 / x.2.1) ^ s * (y.2.2 / x.2.2) ^ t, hr, Or.inr ?_, Or.inr ?_⟩
      · rw [mul_zpow, ← zpow_mul, ← zpow_mul, mul_comm t a, zpow_mul _ a t, ← hw, ← zpow_mul,
          ← zpow_add, show s * a + b * t = 1 by linarith, zpow_one, div_mul_cancel]
      · rw [mul_zpow, ← zpow_mul, ← zpow_mul, mul_comm s b, zpow_mul _ b s, hw, ← zpow_mul,
          ← zpow_add, show a * s + t * b = 1 by linarith, zpow_one, div_mul_cancel]

/-- **Finitely many orbits of a linear action form a Seifert link or a key chain.** -/
theorem exists_ambientIsotopic_seifertLink_or_keyChainLink {a b : ℤ} (hab : IsCoprime a b)
    (ha : a ≠ 0) (hb : b ≠ 0) {s : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hs : s.Finite) (hne : s.Nonempty)
    {P : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hP : ∀ y, y ∈ P ↔ ∃ x ∈ s, ∃ θ : Circle,
      (⟨y.1 0, y.1 1⟩ : ℂ) = (θ ^ a : Circle) * (⟨x.1 0, x.1 1⟩ : ℂ) ∧
        (⟨y.1 2, y.1 3⟩ : ℂ) = (θ ^ b : Circle) * (⟨x.1 2, x.1 3⟩ : ℂ)) :
    (∃ p q : ℤ, ∃ X : Set (Fin 2), p ≠ 0 ∧ q ≠ 0 ∧ AmbientIsotopic P (seifertLink p q X)) ∨
      ∃ k : ℕ, AmbientIsotopic P (keyChainLink k) := by
  let T : Set (unitInterval × Circle × Circle) := joinPoint ⁻¹' s
  let C : Set (unitInterval × Circle) :=
    orbitCoord a b '' {x | x ∈ T ∧ x.1 ≠ 0 ∧ x.1 ≠ 1}
  let Y : Set (Fin 2) := {i | ∃ x ∈ T, (i = 0 ∧ x.1 = 1) ∨ (i = 1 ∧ x.1 = 0)}
  have hC : ∀ c ∈ C, c.1 ≠ 0 ∧ c.1 ≠ 1 := by
    rintro _ ⟨x, hx, rfl⟩
    exact hx.2
  have hCf : C.Finite := by
    refine (Set.Finite.of_finite_image (f := joinPoint) (hs.subset ?_) fun x hx y _ h => ?_).image _
    · rintro _ ⟨x, hx, rfl⟩
      exact hx.1
    · obtain ⟨hr, hu, hv⟩ := joinPoint_eq_iff.1 h
      exact Prod.ext hr (Prod.ext (hu.resolve_left hx.2.1) (hv.resolve_left hx.2.2))
  have hPC : P = fibreUnion a b C Y := by
    ext p
    obtain ⟨y, rfl⟩ := surjective_joinPoint p
    rw [hP, joinPoint_mem_fibreUnion_iff hC]
    constructor
    · rintro ⟨_, hx, hθ⟩
      obtain ⟨x, rfl⟩ := surjective_joinPoint ‹_›
      obtain ⟨hr, hor⟩ := (exists_zpow_joinPoint_iff hab ha hb x y).1 hθ
      rcases hor with h0 | h1 | he
      · exact Or.inr (Or.inr ⟨⟨x, hx, Or.inr ⟨rfl, h0⟩⟩, hr.trans h0⟩)
      · exact Or.inr (Or.inl ⟨⟨x, hx, Or.inl ⟨rfl, h1⟩⟩, hr.trans h1⟩)
      · rcases em (x.1 = 0) with h0 | h0
        · exact Or.inr (Or.inr ⟨⟨x, hx, Or.inr ⟨rfl, h0⟩⟩, hr.trans h0⟩)
        rcases em (x.1 = 1) with h1 | h1
        · exact Or.inr (Or.inl ⟨⟨x, hx, Or.inl ⟨rfl, h1⟩⟩, hr.trans h1⟩)
        exact Or.inl ⟨x, ⟨hx, h0, h1⟩, he.symm⟩
    · rintro (⟨x, ⟨hx, h0, h1⟩, he⟩ | ⟨⟨x, hx, hor⟩, hy⟩ | ⟨⟨x, hx, hor⟩, hy⟩)
      · exact ⟨_, hx, (exists_zpow_joinPoint_iff hab ha hb x y).2
          ⟨(congrArg Prod.fst he).symm, Or.inr (Or.inr he.symm)⟩⟩
      · rcases hor with ⟨-, h⟩ | ⟨h, -⟩
        · exact ⟨_, hx, (exists_zpow_joinPoint_iff hab ha hb x y).2
            ⟨hy.trans h.symm, Or.inr (Or.inl h)⟩⟩
        · exact absurd h (by decide)
      · rcases hor with ⟨h, -⟩ | ⟨-, h⟩
        · exact absurd h (by decide)
        · exact ⟨_, hx, (exists_zpow_joinPoint_iff hab ha hb x y).2
            ⟨hy.trans h.symm, Or.inl h⟩⟩
  obtain ⟨k, c, hc, hck⟩ := hCf.fin_param
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · right
    have hC0 : C = ∅ := by rw [← hck]; exact range_eq_empty _
    have hPY : P = {p | 0 ∈ Y ∧ p.1 2 = 0 ∧ p.1 3 = 0} ∪
        {p | 1 ∈ Y ∧ p.1 0 = 0 ∧ p.1 1 = 0} := by
      ext p
      obtain ⟨x, rfl⟩ := surjective_joinPoint p
      simp only [hPC, hC0, joinPoint_mem_fibreUnion_iff (C := ∅) (by simp), mem_empty_iff_false,
        false_or, mem_union, mem_ofPred_eq, joinPoint_axes]
    by_cases h0 : (0 : Fin 2) ∈ Y <;> by_cases h1 : (1 : Fin 2) ∈ Y
    · refine ⟨1, ?_⟩
      rw [hPY, union_comm]
      convert AmbientIsotopic.refl (keyChainLink 1) using 1
      ext p
      simp [keyChainLink, h0, h1]
    · refine ⟨0, ?_⟩
      have h := ambientIsotopic_tilt_image (Real.pi / 2)
        {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | x.1 2 = 0 ∧ x.1 3 = 0}
      rw [tilt_image_greatCircle_snd] at h
      convert h using 1
      · simp [hPY, h0, h1]
      · simp [keyChainLink]
    · refine ⟨0, ?_⟩
      convert AmbientIsotopic.refl (keyChainLink 0) using 1
      simp [hPY, keyChainLink, h0, h1]
    · exfalso
      obtain ⟨p, hp⟩ := hne
      have h : p ∈ P := (hP p).2 ⟨p, hp, 1, by simp, by simp⟩
      simp [hPY, h0, h1] at h
  · left
    obtain ⟨r₀, hr₀, heq⟩ := exists_seifertLink_eq_fibreUnion ha hb hk Y
    refine ⟨k * b, k * a, Y, mul_ne_zero (by omega) hb, mul_ne_zero (by omega) ha, ?_⟩
    rw [heq, hPC, ← hck]
    refine ambientIsotopic_fibreUnion_of_injective hab hc (fun j => hC _ (hck ▸ mem_range_self j))
      hr₀ _ (fun i j h => ?_) Y
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
    have hk'' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
    field_simp at hm
    have hm' : ((i : ℕ) : ℤ) = (j : ℕ) + m * k := by
      have : ((i : ℕ) : ℝ) = (j : ℕ) + m * k := by linarith
      exact_mod_cast this
    have hi := i.isLt
    have hj := j.isLt
    rcases lt_trichotomy m 0 with h | h | h
    · nlinarith [show m * (k : ℤ) ≤ -(k : ℤ) by nlinarith]
    · subst h
      exact Fin.ext (by omega)
    · nlinarith [show (k : ℤ) ≤ m * (k : ℤ) by nlinarith]

end Knot
