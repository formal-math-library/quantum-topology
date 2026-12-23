/-
How often a homeomorphism of the plane turns a pair of points.
-/
import Canon.Lemmas.Topology.LogChange

/-!
# Turning numbers of pairs of points

A homeomorphism of the plane at bounded distance from the identity is joined to the identity by
the same map carried out on smaller and smaller scales.  Along this path the difference of two
points turns by a definite amount, the turning of the pair.

## Main results

* `AdditionalLemmas.Lego.turning_comp`: the turning of a composite.
* `AdditionalLemmas.Lego.turning_family`: the turning at the end of an isotopy.
-/

open Set Filter Topology

noncomputable section

namespace AdditionalLemmas.Lego

variable {g h : ℂ → ℂ}

/-- The map `g` of the plane carried out on the scale `s`, with the identity on the scale zero. -/
def scaled (g : ℂ → ℂ) (s : ℝ) (z : ℂ) : ℂ :=
  z + s * (g ((s : ℂ)⁻¹ * z) - (s : ℂ)⁻¹ * z)

/-- On the scale zero the map is the identity. -/
theorem scaled_zero (g : ℂ → ℂ) (z : ℂ) : scaled g 0 z = z := by
  simp [scaled]

/-- On another scale the map is conjugate to `g`. -/
theorem scaled_of_ne (g : ℂ → ℂ) {s : ℝ} (hs : s ≠ 0) (z : ℂ) :
    scaled g s z = s * g ((s : ℂ)⁻¹ * z) := by
  rw [scaled, mul_sub, mul_inv_cancel_left₀ (by exact_mod_cast hs)]
  ring

/-- On the scale one the map is `g`. -/
theorem scaled_one (g : ℂ → ℂ) (z : ℂ) : scaled g 1 z = g z := by
  simp [scaled]

/-- Scaling respects composites. -/
theorem scaled_scaled (g h : ℂ → ℂ) (s : ℝ) (z : ℂ) :
    scaled g s (scaled h s z) = scaled (g ∘ h) s z := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp only [scaled_zero]
  · simp only [scaled_of_ne _ hs, Function.comp_apply]
    rw [inv_mul_cancel_left₀ (by exact_mod_cast hs)]

/-- Scaling respects injectivity. -/
theorem scaled_injective (hg : Function.Injective g) (s : ℝ) : Function.Injective (scaled g s) := by
  intro x y h
  rcases eq_or_ne s 0 with rfl | hs
  · simpa only [scaled_zero] using h
  · have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs
    simp only [scaled_of_ne _ hs] at h
    exact mul_left_cancel₀ (inv_ne_zero hs') (hg (mul_left_cancel₀ hs' h))

/-- A continuous family of maps at bounded distance from the identity is jointly continuous in the
parameter, the scale and the point. -/
theorem continuous_scaled {A : Type*} [TopologicalSpace A] {K : A → ℂ → ℂ}
    (hK : Continuous fun q : A × ℂ => K q.1 q.2) {C : ℝ} (hC : ∀ a z, ‖K a z - z‖ ≤ C) :
    Continuous fun q : A × ℝ × ℂ => scaled (K q.1) q.2.1 q.2.2 := by
  unfold scaled
  refine (continuous_snd.comp continuous_snd).add (continuous_iff_continuousAt.2 ?_)
  rintro ⟨a₀, t₀, x₀⟩
  have hs : Continuous fun q : A × ℝ × ℂ => (q.2.1 : ℂ) := by fun_prop
  rcases eq_or_ne t₀ 0 with rfl | ht
  · rw [ContinuousAt, Complex.ofReal_zero, zero_mul]
    exact Tendsto.zero_mul_isBoundedUnder_le (hs.tendsto' _ _ Complex.ofReal_zero)
      (isBoundedUnder_of ⟨C, fun q => hC _ _⟩)
  · have hi : ContinuousAt (fun q : A × ℝ × ℂ => (q.2.1 : ℂ)⁻¹ * q.2.2) (a₀, t₀, x₀) :=
      (hs.continuousAt.inv₀ (by exact_mod_cast ht)).mul (by fun_prop)
    exact hs.continuousAt.mul ((ContinuousAt.comp
      (f := fun q : A × ℝ × ℂ => (q.1, (q.2.1 : ℂ)⁻¹ * q.2.2)) hK.continuousAt
      (continuousAt_fst.prodMk hi)).sub hi)

/-- The turning of the vector from `y` to `x` under the map `g`, which is carried out on growing
scales. -/
def turning (g : ℂ → ℂ) (x y : ℂ) : ℂ :=
  Complex.logChange fun s : unitInterval => scaled g s x - scaled g s y

/-- The turning of a composite. -/
theorem turning_comp {C D : ℝ} (hg : Continuous g) (hg' : Function.Injective g)
    (hgC : ∀ z, ‖g z - z‖ ≤ C) (hh : Continuous h) (hh' : Function.Injective h)
    (hhD : ∀ z, ‖h z - z‖ ≤ D) {x y : ℂ} (hxy : x ≠ y) :
    turning (g ∘ h) x y = turning h x y + turning g (h x) (h y) := by
  have cg : Continuous fun q : ℝ × ℂ => scaled g q.1 q.2 :=
    (continuous_scaled (A := Unit) (K := fun _ => g) (by fun_prop) fun _ => hgC).comp
      ((continuous_const (y := ())).prodMk continuous_id)
  have ch : Continuous fun q : ℝ × ℂ => scaled h q.1 q.2 :=
    (continuous_scaled (A := Unit) (K := fun _ => h) (by fun_prop) fun _ => hhD).comp
      ((continuous_const (y := ())).prodMk continuous_id)
  have key (w : ℂ) : Continuous fun p : unitInterval × unitInterval =>
      scaled g p.1 (scaled h p.2 w) :=
    cg.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (ch.comp ((continuous_subtype_val.comp continuous_snd).prodMk continuous_const)))
  have h1 := Complex.logChange_diag (G := fun p => scaled g p.1 (scaled h p.2 x) -
    scaled g p.1 (scaled h p.2 y)) ((key x).sub (key y)) fun p => sub_ne_zero.2 fun e =>
      hxy (scaled_injective hh' _ (scaled_injective hg' _ e))
  simp only [scaled_scaled, Icc.coe_zero, Icc.coe_one, scaled_zero, scaled_one] at h1
  exact h1

/-- The turning at the end of a family. -/
theorem turning_family {K : unitInterval → ℂ → ℂ} {C : ℝ}
    (hK : Continuous fun q : unitInterval × ℂ => K q.1 q.2)
    (hinj : ∀ u, Function.Injective (K u)) (hC : ∀ u z, ‖K u z - z‖ ≤ C) {x y : ℂ} (hxy : x ≠ y) :
    turning (K 1) x y = turning (K 0) x y + Complex.logChange fun u => K u x - K u y := by
  have key (w : ℂ) : Continuous fun p : unitInterval × unitInterval => scaled (K p.1) p.2 w :=
    (continuous_scaled hK hC).comp (continuous_fst.prodMk
      ((continuous_subtype_val.comp continuous_snd).prodMk continuous_const))
  have h1 := Complex.logChange_boundary (G := fun p => scaled (K p.1) p.2 x - scaled (K p.1) p.2 y)
    ((key x).sub (key y)) fun p => sub_ne_zero.2 fun e => hxy (scaled_injective (hinj _) _ e)
  simp only [Icc.coe_zero, Icc.coe_one, scaled_zero, scaled_one,
    Complex.logChange_const (sub_ne_zero.2 hxy), zero_add] at h1
  exact h1

/-- The identity turns nothing. -/
theorem turning_id {x y : ℂ} (hxy : x ≠ y) : turning id x y = 0 := by
  have (s : ℝ) (z : ℂ) : scaled id s z = z := by simp [scaled]
  simp only [turning, this]
  exact Complex.logChange_const (sub_ne_zero.2 hxy)

end AdditionalLemmas.Lego
