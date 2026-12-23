/-
The turns of a circle valued map on the complement of a lens space knot, read in the 3-sphere.
-/
import Canon.Lemmas.FloerApplications.LensSpace.DualKnot.GreatCircleTurns
import Canon.Lemmas.FloerApplications.LensSpace.DualKnot.LiftKnot

/-!
# The sign of the longitude

Let a knot of `L(p, q)` lift to the 3-sphere with its period turned by the `i`-th element of the
group and with the argument of the second coordinate rising by `2π j/p`, where `j ≡ q i` and
`p ∣ q i² + 1`.  If a map of the complement to the circle turns `ε p` times along the meridian,
then it turns `-ε` times modulo `p` along every parallel.

## Main results

* `FarFloer.LensDual.dvd_turns_add`: the congruence.
-/

open Set Metric Real
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.LensDual

open LensBerge (Projection zc wc S3)

variable {p : ℕ} {q : ℤ}

/-- The elements of the group turn the great circle in itself. -/
theorem greatCircle_add_eq_rot (m : ℤ) (θ : ℝ) :
    Knot.SphereTube.greatCircle 0 (θ + 2 * π * m / p) =
      rot p q m (Knot.SphereTube.greatCircle 0 θ) := by
  have hz : ∀ t, zc (Knot.SphereTube.greatCircle 0 t : S3) = Circle.exp t := fun t => by
    apply Complex.ext <;>
      simp [zc, Knot.SphereTube.coe_greatCircle, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im]
  have hw : ∀ t, wc (Knot.SphereTube.greatCircle 0 t : S3) = 0 := fun t => by
    apply Complex.ext <;> simp [wc, Knot.SphereTube.coe_greatCircle]
  refine LensBerge.ext_zc_wc ?_ ?_
  · rw [zc_rot, hz, hz, add_comm, Circle.exp_add, Circle.coe_mul]
  · rw [wc_rot, hw, hw, mul_zero]

variable {L : Type} [TopologicalSpace L] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) L]
  [IsManifold (𝓡 3) ∞ L] [T2Space L] {oL : Manifold.Orientation (𝓡 3) L}
  (π' : Projection p q oL) {K : Knot.Link (𝓡 3) L 1} {T : Knot.Tube K} {F : ℝ × ℂ → S3}
  {i j : ℤ}

/-- **The sign.**  If a map turns `ε p` times along the meridian of the knot, its turns along a
parallel are `-ε` modulo `p`. -/
theorem dvd_turns_add (hp : 0 < p) (hij : (p : ℤ) ∣ q * i ^ 2 + 1) (hj : (p : ℤ) ∣ j - q * i)
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ F) (hlift : ∀ z, π' (F z) = T 0 z)
    (hper : ∀ θ w, F (θ + 2 * π, w) = rot p q i (F (θ, w)))
    (hT : T.PreservesOrientation oL) {r B : ℝ → ℝ} (hr : ∀ θ, 0 < r θ) (hBc : Continuous B)
    (hB : ∀ θ, B (θ + 2 * π) = B θ + 2 * π * j / p)
    (hwc : ∀ θ, wc (F (θ, 0) : S3) = r θ * (Circle.exp (B θ) : ℂ))
    {g : L → Circle} (hg : Continuous fun x : K.complement => g x) {a b ε : ℤ}
    (hμ : Circle.HasTurns (fun τ => g (T 0 (0, Complex.exp (2 * π * τ * Complex.I)))) a)
    (hlam : Circle.HasTurns (fun τ => g (T 0 (2 * π * τ, 1))) b) (ha : a = ε * p) :
    (p : ℤ) ∣ b + ε := by
  have hp' : (p : ℝ) ≠ 0 := by positivity
  obtain ⟨c, hc⟩ := hij
  have hqp : IsCoprime (p : ℤ) q := ⟨c, -i ^ 2, by linear_combination -hc⟩
  have hip : IsCoprime (p : ℤ) i := ⟨c, -(q * i), by linear_combination -hc⟩
  obtain ⟨K', T', ho, hT', hcompl⟩ := exists_liftTube π' hp hqp hip hF hlift hper hT
  obtain ⟨u, -, hm⟩ := K'.exists_circle_map_complement
  have hFc : Continuous F := hF.continuous
  have hG : Continuous fun x : K'.complement => g (π' x) :=
    hg.comp (f := fun x : K'.complement => (⟨π' x, hcompl x x.2⟩ : K.complement))
      ((π'.continuous.comp continuous_subtype_val).subtype_mk _)
  obtain ⟨f, hf⟩ := exists_lift_zpow (g := fun x => g (π' x)) ho hm hG (A := a) <| by
    convert hμ using 4 with τ
    rw [hT', mul_zero, hlift]
  have hK' : ∀ t, K' 0 t = F (p * t, 0) := fun t => by rw [← T'.core, hT']
  have hback : ∀ x : S3, π' x ∈ K.complement → x ∈ K'.complement := fun x hx => by
    rw [Knot.Link.mem_complement] at hx ⊢
    intro k t ht
    obtain rfl : k = 0 := Subsingleton.elim k 0
    refine hx 0 (p * t) ?_
    rw [← T.core, ← hlift, ← hK', ht]
  have hrot : ∀ (m : ℤ) (x : S3), x ∈ K'.complement → rot p q m x ∈ K'.complement :=
    fun m x hx => hback _ (by rw [apply_rot]; exact hcompl x hx)
  -- the great circle
  let G₀ : ℝ → S3 := Knot.SphereTube.greatCircle 0
  have hG₀c : Continuous G₀ := (Knot.SphereTube.greatCircle.contMDiff 0).continuous
  have hG₀K : ∀ t, G₀ t ∈ K'.complement := fun t => by
    rw [Knot.Link.mem_complement]
    intro k s hs
    obtain rfl : k = 0 := Subsingleton.elim k 0
    have h1 : wc (G₀ t : S3) = 0 := by
      apply Complex.ext <;> simp [G₀, wc, Knot.SphereTube.coe_greatCircle]
    rw [← hs, hK', hwc] at h1
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 (hr _).ne') (Circle.coe_ne_zero _) h1
  have hN : Circle.HasTurns (fun τ => wDirection (K' 0 (2 * π * τ))) j := by
    refine ⟨⟨fun τ => B (p * (2 * π * τ)), hBc.comp (by fun_prop)⟩, fun τ => ?_, fun τ => ?_⟩
    · refine (wDirection_eq (hr (p * (2 * π * τ))) ?_).symm
      rw [hK']
      exact hwc _
    · have h := apply_add_intCast (f := fun x => B (2 * π * x)) (c := 2 * π * j / p)
        (fun x => by rw [mul_add, mul_one, hB]) p (p * τ)
      show B (p * (2 * π * (τ + 1))) = B (p * (2 * π * τ)) + _
      rw [show (p : ℝ) * (2 * π * (τ + 1)) = 2 * π * (p * τ + p) by ring,
        show (p : ℝ) * (2 * π * τ) = 2 * π * (p * τ) by ring]
      push_cast at h ⊢
      rw [h]
      field_simp
  have hw0 : ∀ t, Knot.SphereTube.wCoord (K' 0 t : EuclideanSpace ℝ (Fin 4)) ≠ 0 := fun t h => by
    have h1 : wc (K' 0 t : S3) = 0 := h
    rw [hK', hwc] at h1
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 (hr _).ne') (Circle.coe_ne_zero _) h1
  have hgc : Circle.HasTurns (fun τ => g (π' (G₀ (2 * π * τ)))) (a * j) :=
    hasTurns_of_lift (g := fun x => g (π' x)) hf (γ := fun τ => G₀ (2 * π * τ))
      (hG₀c.comp (by fun_prop))
      (fun τ => by
        rw [mul_add, mul_one]
        exact Knot.SphereTube.greatCircle.periodic 0 _)
      (fun τ => hG₀K _) (hasTurns_greatCircle_of_wDirection hw0 hm hN)
  -- the core circle of the lens space
  obtain ⟨c₀, D, hD, hDc⟩ := Circle.exists_hasTurns (f := fun τ => g (π' (G₀ (2 * π * τ / p))))
    (hG.comp (f := fun τ : ℝ => (⟨_, hG₀K (2 * π * τ / p)⟩ : K'.complement))
      ((hG₀c.comp (by fun_prop)).subtype_mk _))
    fun τ => by
      have h := greatCircle_add_eq_rot (p := p) (q := q) 1 (2 * π * τ / p)
      rw [show 2 * π * (τ + 1) / p = 2 * π * τ / p + 2 * π * ((1 : ℤ) : ℝ) / p by
        push_cast; ring]
      show g (π' (Knot.SphereTube.greatCircle 0 _)) = _
      rw [h, apply_rot]
  have hscale : ∀ m : ℤ, Circle.HasTurns (fun τ => g (π' (G₀ (2 * π * (m * τ) / p)))) (m * c₀) :=
    fun m => ⟨⟨fun τ => D (m * τ), by fun_prop⟩, fun τ => hD _, fun τ => by
      show D (m * (τ + 1)) = D (m * τ) + _
      rw [mul_add, mul_one, apply_add_intCast hDc m]
      push_cast
      ring⟩
  have hc₀ : (p : ℤ) * c₀ = a * j := by
    refine Circle.HasTurns.unique ?_ hgc
    convert hscale p using 4 with τ
    push_cast
    field_simp
  have hc₁ : c₀ = ε * j := mul_left_cancel₀ (show (p : ℤ) ≠ 0 by omega) (by
    rw [hc₀, ha]; ring)
  -- the four curves
  have := K'.pathConnectedSpace_complement_sphere
  let P₀ : K'.complement := ⟨F (0, 1), hback _ (by
    rw [hlift]; exact T.mem_complement 0 0 one_ne_zero)⟩
  let Q₀ : K'.complement := ⟨G₀ 0, hG₀K 0⟩
  let P₁ : K'.complement := ⟨rot p q i P₀, hrot i _ P₀.2⟩
  let Q₁ : K'.complement := ⟨rot p q i Q₀, hrot i _ Q₀.2⟩
  have hline : ∀ c : ℝ → Circle, Continuous c → ∃ D : C(ℝ, ℝ), ∀ s, Circle.exp (D s) = c s :=
    fun c hc => by
      obtain ⟨D, hD⟩ := Circle.exists_lift_plane ⟨fun v => c v.1, hc.comp continuous_fst⟩
      exact ⟨⟨fun s => D (s, 0), by fun_prop⟩, fun s => hD (s, 0)⟩
  have hstep : ∀ (c : ℝ → K'.complement), Continuous c → ∀ Ψ : C(ℝ, ℝ),
      (∀ s, Circle.exp (Ψ s) = g (π' (c s))) →
      ∃ Δ : ℝ, Circle.exp Δ = u (c 1) / u (c 0) ∧
        Ψ 1 - Ψ 0 = a * Δ + f (c 1) - f (c 0) := by
    intro c hc Ψ hΨ
    obtain ⟨Θ, hΘ⟩ := hline _ (u.continuous.comp hc)
    obtain ⟨m, hm'⟩ := Circle.exists_lift_sub_const (D := Ψ) (D' := fun s => a * Θ s + f (c s))
      Ψ.continuous (by fun_prop) fun s => by
        rw [hΨ, Circle.exp_add, show (a : ℝ) * Θ s = a • Θ s from (zsmul_eq_mul _ _).symm,
          Circle.exp_zsmul, hΘ]
        exact hf (c s)
    exact ⟨Θ 1 - Θ 0, by rw [Circle.exp_sub, hΘ, hΘ]; rfl, by rw [hm', hm']; ring⟩
  obtain ⟨D₁, hD₁, hD₁'⟩ := hlam
  obtain ⟨Δ₁, e₁, E₁⟩ := hstep (fun s => ⟨F (2 * π * s, 1), hback _ (by
      rw [hlift]; exact T.mem_complement 0 _ one_ne_zero)⟩)
    ((hFc.comp (by fun_prop)).subtype_mk _) D₁ fun s => by rw [hD₁, hlift]
  obtain ⟨D₂, hD₂, hD₂'⟩ := hscale i
  obtain ⟨Δ₂, e₂, E₂⟩ := hstep (fun s => ⟨G₀ (2 * π * (i * s) / p), hG₀K _⟩)
    ((hG₀c.comp (by fun_prop)).subtype_mk _) D₂ hD₂
  let δ : ℝ → K'.complement := (PathConnectedSpace.somePath Q₀ P₀).extend
  have hδc : Continuous δ := Path.continuous_extend _
  obtain ⟨Ψ, hΨ⟩ := hline _ (hG.comp hδc)
  obtain ⟨Δ₃, e₃, E₃⟩ := hstep δ hδc Ψ hΨ
  obtain ⟨Δ₄, e₄, E₄⟩ := hstep (fun s => ⟨rot p q i (δ s), hrot i _ (δ s).2⟩)
    (((continuous_rot p q i).comp (continuous_subtype_val.comp hδc)).subtype_mk _) Ψ
    fun s => by rw [hΨ, apply_rot]; rfl
  have z₁ : (⟨F (2 * π * 1, 1), hback _ (by
      rw [hlift]; exact T.mem_complement 0 _ one_ne_zero)⟩ : K'.complement) = P₁ :=
    Subtype.ext (show F (2 * π * 1, 1) = rot p q i (F (0, 1)) by rw [← hper, mul_one, zero_add])
  have z₂ : (⟨G₀ (2 * π * (i * 1) / p), hG₀K _⟩ : K'.complement) = Q₁ := Subtype.ext <| by
    show G₀ (2 * π * (i * 1) / p) = rot p q i (G₀ 0)
    simp only [G₀, ← greatCircle_add_eq_rot, mul_one, zero_add]
  have z₃ : δ 0 = Q₀ ∧ δ 1 = P₀ := ⟨Path.extend_zero _, Path.extend_one _⟩
  have hD₁'' : D₁ 1 = D₁ 0 + b * (2 * π) := by simpa using hD₁' 0
  have hD₂'' : D₂ 1 = D₂ 0 + (i * c₀ : ℤ) * (2 * π) := by simpa using hD₂' 0
  simp only [z₁, z₂, z₃.1, z₃.2, mul_zero, zero_div] at e₁ e₂ e₃ e₄ E₁ E₂ E₃ E₄
  change Circle.exp Δ₁ = u P₁ / u P₀ at e₁
  change _ = _ + f P₁ - f P₀ at E₁
  change Circle.exp Δ₂ = u Q₁ / u Q₀ at e₂
  change _ = _ + f Q₁ - f Q₀ at E₂
  change Circle.exp Δ₄ = u P₁ / u Q₁ at e₄
  change _ = _ + f P₁ - f Q₁ at E₄
  obtain ⟨k, hk⟩ := Circle.exp_eq_one.1 (show Circle.exp (Δ₁ - Δ₂ + Δ₃ - Δ₄) = 1 by
    rw [Circle.exp_sub, Circle.exp_add, Circle.exp_sub, e₁, e₂, e₃, e₄]
    apply Circle.ext
    push_cast
    have hu : ∀ x, (u x : ℂ) ≠ 0 := fun x => Circle.coe_ne_zero _
    field_simp [hu])
  have hfin : b - i * c₀ = a * k := by
    have h : ((b - i * c₀ : ℤ) : ℝ) * (2 * π) = ((a * k : ℤ) : ℝ) * (2 * π) := by
      push_cast at hD₂'' ⊢
      linear_combination E₁ - E₂ + E₃ - E₄ - hD₁'' + hD₂'' + (a : ℝ) * hk
    exact_mod_cast mul_right_cancel₀ (by positivity) h
  obtain ⟨d, hd⟩ := hj
  exact ⟨ε * (k + i * d + c), by
    rw [ha, hc₁] at hfin
    linear_combination hfin + ε * i * hd + ε * hc⟩

end FarFloer.LensDual

end
