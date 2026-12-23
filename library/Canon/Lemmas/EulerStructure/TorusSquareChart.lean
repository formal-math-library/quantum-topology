/-
A chart of the flat torus whose image is an open square of side one.
-/
import Canon.Lemmas.EulerStructure.CircleBall

/-!
# A square chart of the flat torus

The torus `ℝ² / ℤ²` is covered, up to a circle in each direction, by the image of one open square
of side `1`.  The plane is mapped onto the open square about a point `c` coordinate by
coordinate, by the map `t ↦ s / (2 (1 + |s|))` with `s = 100 t`, and the square is projected to
the torus: the composite `Manifold.FlatTorus.squareChart c` is an open embedding of the plane,
and the image of its unit disc contains the image of the open square of half-side `12 / 25`
about `c`.

## Main results

* `Manifold.FlatTorus.isOpenEmbedding_squareChart`: the chart is an open embedding.
* `Manifold.FlatTorus.proj_mem_squareChart_image_ball`: the image of the unit disc contains the
  image of the open square of half-side `12 / 25`.
* `Manifold.FlatTorus.exists_proj_eq_of_abs_le`: every point of the torus `ℝᵈ / ℤᵈ` is the image
  of a point of the closed cube of side `1` about `c`.
-/

open Set Metric Topology

namespace Manifold.FlatTorus

/-- The chart of the torus `ℝ² / ℤ²` whose image is the image of the open square of side `1`
about the point `c`: the plane is mapped onto the square, coordinate by coordinate, by the map
`t ↦ s / (2 (1 + |s|))` with `s = 100 t`, and the square is projected to the torus. -/
noncomputable def squareChart (c w : EuclideanSpace ℝ (Fin 2)) : FlatTorus 2 :=
  proj (c + WithLp.toLp 2 fun i => squash (100 * w i) / 2)

/-- **The square chart is an open embedding** of the plane into the torus. -/
theorem isOpenEmbedding_squareChart (c : EuclideanSpace ℝ (Fin 2)) :
    IsOpenEmbedding (squareChart c) := by
  let ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun w => c + WithLp.toLp 2 fun i => squash (100 * w i) / 2
  let χ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x => WithLp.toLp 2 fun i => 2 * (x i - c i) / (1 - |2 * (x i - c i)|) / 100
  have hψc : Continuous ψ := continuous_const.add ((PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i => (continuous_squash.comp
      (continuous_const.mul (EuclideanSpace.proj i).continuous)).div_const 2))
  have hψi : ∀ w i, ψ w i - c i = squash (100 * w i) / 2 := fun w i => by
    show (c + WithLp.toLp 2 fun i => squash (100 * w i) / 2) i - c i = _
    rw [PiLp.add_apply]
    exact add_sub_cancel_left _ _
  have hχψ : ∀ w, χ (ψ w) = w := fun w => by
    ext i
    show 2 * (ψ w i - c i) / (1 - |2 * (ψ w i - c i)|) / 100 = w i
    have h1 : 2 * (ψ w i - c i) = squash (100 * w i) := by
      rw [hψi]
      ring
    rw [h1, squash_div_one_sub_abs_squash]
    ring
  have habs : ∀ {s : ℝ}, |s| < 1 / 2 → |2 * s| < 1 := fun {s} hs => by
    rw [abs_mul, abs_two]
    linarith
  have hψχ : ∀ x : EuclideanSpace ℝ (Fin 2), (∀ i, |x i - c i| < 1 / 2) → ψ (χ x) = x :=
    fun x hx => by
      ext i
      show (c + WithLp.toLp 2 fun i =>
        squash (100 * (2 * (x i - c i) / (1 - |2 * (x i - c i)|) / 100)) / 2) i = x i
      rw [PiLp.add_apply]
      show c i + squash (100 * (2 * (x i - c i) / (1 - |2 * (x i - c i)|) / 100)) / 2 = x i
      have h1 : 100 * (2 * (x i - c i) / (1 - |2 * (x i - c i)|) / 100) =
          2 * (x i - c i) / (1 - |2 * (x i - c i)|) := by
        ring
      rw [h1, squash_div_one_sub_abs (habs (hx i))]
      ring
  have hci : ∀ i : Fin 2, Continuous fun x : EuclideanSpace ℝ (Fin 2) => x i - c i := fun i =>
    ((EuclideanSpace.proj i).continuous).sub continuous_const
  have hS : IsOpen {x : EuclideanSpace ℝ (Fin 2) | ∀ i, |x i - c i| < 1 / 2} := by
    have e : {x : EuclideanSpace ℝ (Fin 2) | ∀ i, |x i - c i| < 1 / 2} =
        ⋂ i, {x | |x i - c i| < 1 / 2} := by
      ext x
      simp
    rw [e]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (hci i).abs continuous_const
  have hne : ∀ i, ∀ x ∈ {x : EuclideanSpace ℝ (Fin 2) | ∀ i, |x i - c i| < 1 / 2},
      1 - |2 * (x i - c i)| ≠ 0 := fun i x hx => (sub_pos.2 (habs (hx i))).ne'
  have hχc : ContinuousOn χ {x : EuclideanSpace ℝ (Fin 2) | ∀ i, |x i - c i| < 1 / 2} :=
    (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i =>
      (((continuous_const.mul (hci i)).continuousOn.div
        (continuousOn_const.sub (continuous_const.mul (hci i)).abs.continuousOn)
        (hne i)).div_const 100))
  have hψo : IsOpenMap ψ := by
    intro U hU
    have e : ψ '' U = {x : EuclideanSpace ℝ (Fin 2) | ∀ i, |x i - c i| < 1 / 2} ∩ χ ⁻¹' U := by
      ext x
      constructor
      · rintro ⟨w, hw, rfl⟩
        refine ⟨fun i => ?_, ?_⟩
        · have h1 := abs_squash_lt_one (100 * w i)
          rw [hψi, abs_div, abs_two]
          linarith
        · show χ (ψ w) ∈ U
          rw [hχψ]
          exact hw
      · rintro ⟨hx, hxU⟩
        exact ⟨χ x, hxU, hψχ x hx⟩
    rw [e]
    exact hχc.isOpen_inter_preimage hS hU
  have hinj : Function.Injective (squareChart c) := by
    intro w w' h
    have h1 : ψ w = ψ w' := by
      ext i
      obtain ⟨n, hn⟩ := proj_eq_proj_iff.1 h i
      have a := abs_lt.1 (abs_squash_lt_one (100 * w i))
      have a' := abs_lt.1 (abs_squash_lt_one (100 * w' i))
      have e : ψ w' i - ψ w i = squash (100 * w' i) / 2 - squash (100 * w i) / 2 := by
        rw [← hψi w' i, ← hψi w i]
        ring
      have hn' : (n : ℝ) = squash (100 * w' i) / 2 - squash (100 * w i) / 2 := hn.symm.trans e
      have hn0 : n = 0 := by
        have l1 : ((-1 : ℤ) : ℝ) < n := by
          push_cast
          linarith
        have l2 : (n : ℝ) < ((1 : ℤ) : ℝ) := by
          push_cast
          linarith
        have l1' := Int.cast_lt.1 l1
        have l2' := Int.cast_lt.1 l2
        omega
      rw [hn0, Int.cast_zero] at hn
      exact (sub_eq_zero.1 hn).symm
    rw [← hχψ w, h1, hχψ]
  exact IsOpenEmbedding.of_continuous_injective_isOpenMap (continuous_proj.comp hψc) hinj
    (isOpenMap_proj.comp hψo)

/-- The image of the unit disc under the square chart contains the image of the open square of
half-side `12 / 25` about the point `c`. -/
theorem proj_mem_squareChart_image_ball {c x : EuclideanSpace ℝ (Fin 2)}
    (hx : ∀ i, |x i - c i| < 12 / 25) :
    proj x ∈ squareChart c '' ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  have habs : ∀ i, |2 * (x i - c i)| < 24 / 25 := fun i => by
    rw [abs_mul, abs_two]
    linarith [hx i]
  have hlt : ∀ i, |2 * (x i - c i) / (1 - |2 * (x i - c i)|) / 100| < 6 / 25 := fun i => by
    have h1 : (0 : ℝ) < 1 - |2 * (x i - c i)| := by linarith [habs i]
    rw [abs_div, abs_div, abs_of_pos h1, abs_of_pos (by norm_num : (0 : ℝ) < 100), div_div,
      div_lt_iff₀ (by positivity)]
    linarith [habs i]
  refine ⟨WithLp.toLp 2 fun i => 2 * (x i - c i) / (1 - |2 * (x i - c i)|) / 100, ?_, ?_⟩
  · rw [mem_ball_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_lt' one_pos, Fin.sum_univ_two]
    have h0 := hlt 0
    have h1 := hlt 1
    show ‖2 * (x 0 - c 0) / (1 - |2 * (x 0 - c 0)|) / 100‖ ^ 2 +
      ‖2 * (x 1 - c 1) / (1 - |2 * (x 1 - c 1)|) / 100‖ ^ 2 < 1 ^ 2
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    nlinarith [abs_nonneg (2 * (x 0 - c 0) / (1 - |2 * (x 0 - c 0)|) / 100),
      abs_nonneg (2 * (x 1 - c 1) / (1 - |2 * (x 1 - c 1)|) / 100)]
  · show proj (c + WithLp.toLp 2 fun i =>
      squash (100 * (2 * (x i - c i) / (1 - |2 * (x i - c i)|) / 100)) / 2) = proj x
    congr 1
    ext i
    rw [PiLp.add_apply]
    show c i + squash (100 * (2 * (x i - c i) / (1 - |2 * (x i - c i)|) / 100)) / 2 = x i
    have h1 : 100 * (2 * (x i - c i) / (1 - |2 * (x i - c i)|) / 100) =
        2 * (x i - c i) / (1 - |2 * (x i - c i)|) := by
      ring
    rw [h1, squash_div_one_sub_abs (by linarith [habs i])]
    ring

/-- Every point of the torus `ℝᵈ / ℤᵈ` is the image of a point of the closed cube of side `1`
about the point `c`. -/
theorem exists_proj_eq_of_abs_le {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) (q : FlatTorus d) :
    ∃ x : EuclideanSpace ℝ (Fin d), proj x = q ∧ ∀ i, |x i - c i| ≤ 1 / 2 := by
  let a : EuclideanSpace ℝ (Fin d) := c - WithLp.toLp 2 fun _ => 1 / 2
  have ha : ∀ i, a i = c i - 1 / 2 := fun i => rfl
  refine ⟨a + lift (q - proj a), ?_, fun i => ?_⟩
  · rw [proj_add, proj_lift]
    abel
  · have h := (AddCircle.equivIco (1 : ℝ) 0 ((q - proj a) i)).2
    have h1 : lift (q - proj a) i = (AddCircle.equivIco (1 : ℝ) 0 ((q - proj a) i) : ℝ) := rfl
    rw [PiLp.add_apply, ha, h1, abs_le]
    constructor <;> linarith [h.1, h.2]

end Manifold.FlatTorus
