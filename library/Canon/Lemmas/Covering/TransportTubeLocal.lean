/-
Path transports near one point of the core of a tube.
-/
import Canon.Lemmas.Covering.TransportTube

/-!
# Path transports near one point of the core of a tube

Let `ν : ℝ × ℂ → X` be a tube map (`FundamentalGroup.IsTubeMap`) and `τ` a path transport with
values in a commutative group on a set which contains the tube off its core.

* `PathTransport.toFun_meridian_eq`: the values of `τ` on the meridian circles
  `t ↦ ν (s₀, w₀ e^{2πit})`, `w₀ ≠ 0`, of the tube do not depend on `s₀` and `w₀`.
* `PathTransport.exists_comap_inclusion_eq_of_local`: extension over the core is a local
  matter.  If near one point of the core the transport `τ` agrees, off the core, with a transport
  defined on a whole neighbourhood of that point, then `τ` is the restriction of a transport
  defined across the core.
-/

open Set unitInterval FundamentalGroup

universe u v

namespace PathTransport

variable {X : Type u} [TopologicalSpace X] {A : Type v} [CommGroup A] {ν : ℝ × ℂ → X}

/-- **All meridian circles of a tube have the same transport.**  Let `ν` be a tube map and `τ` a
path transport with values in a commutative group on a set `S` which contains the points of the
tube off the core.  The values of `τ` on two loops of `S` which run once around the meridian
circles `t ↦ ν (s₀, w₀ e^{2πit})` and `t ↦ ν (s₁, w₁ e^{2πit})`, with `w₀` and `w₁` not zero,
are equal. -/
theorem toFun_meridian_eq (h : IsTubeMap ν) {S : Set X}
    (hS : ∀ s : ℝ, ∀ w : ℂ, w ≠ 0 → ν (s, w) ∈ S) (τ : PathTransport ↥S A) {b b' : ↥S}
    (μ : Path b b) (μ' : Path b' b') (s₀ s₁ : ℝ) {w₀ w₁ : ℂ} (hw₀ : w₀ ≠ 0) (hw₁ : w₁ ≠ 0)
    (hμ : ∀ t : I, (μ t : X) = ν (s₀, w₀ * Complex.exp (2 * Real.pi * t * Complex.I)))
    (hμ' : ∀ t : I, (μ' t : X) = ν (s₁, w₁ * Complex.exp (2 * Real.pi * t * Complex.I))) :
    τ.toFun μ = τ.toFun μ' := by
  -- the meridian circles between the two, with radii `e^{(1 - r) log w₀ + r log w₁}`
  let K : C(I × I, ↥S) :=
    ⟨fun x => ⟨ν (s₀ + (x.1 : ℝ) * (s₁ - s₀),
        Complex.exp ((1 - ((x.1 : ℝ) : ℂ)) * Complex.log w₀ + ((x.1 : ℝ) : ℂ) * Complex.log w₁) *
          Complex.exp (2 * Real.pi * ((x.2 : ℝ) : ℂ) * Complex.I)),
      hS _ _ (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _))⟩,
      Continuous.subtype_mk (h.continuous.comp (by fun_prop)) _⟩
  have hsq := τ.along_square K
  have hleft : τ.along ⟨fun r => K (0, r), by fun_prop⟩ = τ.toFun μ := by
    refine τ.along_eq _ μ fun t => Subtype.ext ?_
    show ν (s₀ + (((0 : I) : ℝ)) * (s₁ - s₀),
      Complex.exp ((1 - ((((0 : I) : ℝ)) : ℂ)) * Complex.log w₀ +
        ((((0 : I) : ℝ)) : ℂ) * Complex.log w₁) *
        Complex.exp (2 * Real.pi * ((t : ℝ) : ℂ) * Complex.I)) = (μ t : X)
    rw [hμ, Icc.coe_zero, Complex.ofReal_zero, zero_mul, zero_mul, add_zero, add_zero, sub_zero,
      one_mul, Complex.exp_log hw₀]
  have hright : τ.along ⟨fun r => K (1, r), by fun_prop⟩ = τ.toFun μ' := by
    refine τ.along_eq _ μ' fun t => Subtype.ext ?_
    show ν (s₀ + (((1 : I) : ℝ)) * (s₁ - s₀),
      Complex.exp ((1 - ((((1 : I) : ℝ)) : ℂ)) * Complex.log w₀ +
        ((((1 : I) : ℝ)) : ℂ) * Complex.log w₁) *
        Complex.exp (2 * Real.pi * ((t : ℝ) : ℂ) * Complex.I)) = (μ' t : X)
    rw [hμ', Icc.coe_one, Complex.ofReal_one, one_mul, one_mul, sub_self, zero_mul, zero_add,
      add_sub_cancel, Complex.exp_log hw₁]
  have htop : τ.along ⟨fun s => K (s, 1), by fun_prop⟩ =
      τ.along ⟨fun s => K (s, 0), by fun_prop⟩ := by
    refine τ.along_congr fun t => Subtype.ext ?_
    show ν (_, _ * Complex.exp (2 * Real.pi * ((((1 : I) : ℝ)) : ℂ) * Complex.I)) =
      ν (_, _ * Complex.exp (2 * Real.pi * ((((0 : I) : ℝ)) : ℂ) * Complex.I))
    rw [Icc.coe_one, Complex.ofReal_one, mul_one, Complex.exp_two_pi_mul_I, Icc.coe_zero,
      Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero]
  rw [hleft, hright, htop, mul_comm] at hsq
  exact (mul_right_cancel hsq).symm

/-- **Extension of a path transport over the core of a tube is a local matter.**  Let `ν` be a
tube map in a space `X`, let `T` be a set containing the tube and `S` an open set inside `T` such
that `T \ S` is the core of the tube, and let `τ` be a path transport on `S` with values in a
commutative group.  If for one point of the core and one open set `U` containing it some path
transport on `U` agrees with `τ` on all paths inside `U` and `S`, then `τ` is the restriction
of a path transport on `T`. -/
theorem exists_comap_inclusion_eq_of_local (h : IsTubeMap ν) {S T U : Set X} (hS : IsOpen S)
    (hST : S ⊆ T) (hrange : range ν ⊆ T) (hcore : T \ S = range fun s : ℝ => ν (s, 0))
    (τ : PathTransport ↥S A) (hU : IsOpen U) {s₀ : ℝ} (hs₀ : ν (s₀, 0) ∈ U)
    (ρ : PathTransport ↥U A)
    (hρ : ∀ {a b : X} (p : Path a b) (hpU : ∀ t, p t ∈ U) (hpS : ∀ t, p t ∈ S),
      ρ.toFun (p.subtypeMk hpU) = τ.toFun (p.subtypeMk hpS)) :
    ∃ ρ' : PathTransport ↥T A, ρ'.comap ⟨inclusion hST, continuous_inclusion hST⟩ = τ := by
  have hSν := mem_of_diff_eq_core h hrange hcore
  -- a small meridian disc inside `U`
  obtain ⟨ε, hε, hεU⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ w : ℂ, ‖w‖ ≤ ε → ν (s₀, w) ∈ U := by
    have hc : Continuous fun w : ℂ => ν (s₀, w) := h.continuous.comp (by fun_prop)
    have hmem : (fun w : ℂ => ν (s₀, w)) ⁻¹' U ∈ nhds (0 : ℂ) :=
      (hU.preimage hc).mem_nhds hs₀
    obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.1 hmem
    refine ⟨δ / 2, by positivity, fun w hw => hδU ?_⟩
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  have hε0 : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε.ne'
  -- its boundary circle, a loop of the space inside `U` and `S`
  let m : Path (ν (s₀, ε)) (ν (s₀, ε)) :=
    { toFun := fun t => ν (s₀, ε * Complex.exp (2 * Real.pi * t * Complex.I))
      continuous_toFun := h.continuous.comp (by fun_prop)
      source' := by
        show ν (s₀, ε * Complex.exp (2 * Real.pi * (((0 : I) : ℝ) : ℂ) * Complex.I)) = _
        rw [Icc.coe_zero, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
      target' := by
        show ν (s₀, ε * Complex.exp (2 * Real.pi * (((1 : I) : ℝ) : ℂ) * Complex.I)) = _
        rw [Icc.coe_one, Complex.ofReal_one, mul_one, Complex.exp_two_pi_mul_I, mul_one] }
  have hmt : ∀ t : I, m t = ν (s₀, ε * Complex.exp (2 * Real.pi * t * Complex.I)) := fun _ => rfl
  have hmS : ∀ t, m t ∈ S := fun t => hSν _ _ (mul_ne_zero hε0 (Complex.exp_ne_zero _))
  have hnorm : ∀ (r t : I), ‖(ε : ℂ) * ((1 - ((r : ℝ) : ℂ)) *
      Complex.exp (2 * Real.pi * ((t : ℝ) : ℂ) * Complex.I) + ((r : ℝ) : ℂ))‖ ≤ ε := by
    intro r t
    have h1 : ‖Complex.exp (2 * Real.pi * ((t : ℝ) : ℂ) * Complex.I)‖ = 1 := by
      have e : 2 * (Real.pi : ℂ) * ((t : ℝ) : ℂ) * Complex.I =
          ((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [e, Complex.norm_exp_ofReal_mul_I]
    have h2 : ‖(1 - ((r : ℝ) : ℂ)) * Complex.exp (2 * Real.pi * ((t : ℝ) : ℂ) * Complex.I) +
        ((r : ℝ) : ℂ)‖ ≤ 1 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, h1, mul_one, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.2 r.2.2), abs_of_nonneg r.2.1]
      linarith
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε]
    exact mul_le_of_le_one_right hε.le h2
  have hmU : ∀ t, m t ∈ U := fun t => hεU _ (by
    have := hnorm 0 t
    rwa [Icc.coe_zero, Complex.ofReal_zero, sub_zero, one_mul, add_zero] at this)
  -- the circle is contracted inside `U`, across the disc
  have hρ1 : ρ.toFun (m.subtypeMk hmU) = 1 := by
    let K : C(I × I, ↥U) :=
      ⟨fun x => ⟨ν (s₀, ε * ((1 - ((x.2 : ℝ) : ℂ)) *
          Complex.exp (2 * Real.pi * ((x.1 : ℝ) : ℂ) * Complex.I) + ((x.2 : ℝ) : ℂ))),
        hεU _ (hnorm x.2 x.1)⟩,
        Continuous.subtype_mk (h.continuous.comp (by fun_prop)) _⟩
    have hhom : (m.subtypeMk hmU).Homotopic (Path.refl _) := by
      refine Path.Homotopic.of_square_const K (fun t => Subtype.ext ?_)
        (fun t => Subtype.ext ?_) (fun r => Subtype.ext ?_) fun r => Subtype.ext ?_
      · show ν (s₀, ε * ((1 - (((0 : I) : ℝ) : ℂ)) * _ + (((0 : I) : ℝ) : ℂ))) = m t
        rw [hmt, Icc.coe_zero, Complex.ofReal_zero, sub_zero, one_mul, add_zero]
      · show ν (s₀, ε * ((1 - (((1 : I) : ℝ) : ℂ)) * _ + (((1 : I) : ℝ) : ℂ))) = ν (s₀, ε)
        rw [Icc.coe_one, Complex.ofReal_one, sub_self, zero_mul, zero_add, mul_one]
      · show ν (s₀, ε * ((1 - ((r : ℝ) : ℂ)) *
          Complex.exp (2 * Real.pi * (((0 : I) : ℝ) : ℂ) * Complex.I) + ((r : ℝ) : ℂ))) =
            ν (s₀, ε)
        rw [Icc.coe_zero, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one,
          sub_add_cancel, mul_one]
      · show ν (s₀, ε * ((1 - ((r : ℝ) : ℂ)) *
          Complex.exp (2 * Real.pi * (((1 : I) : ℝ) : ℂ) * Complex.I) + ((r : ℝ) : ℂ))) =
            ν (s₀, ε)
        rw [Icc.coe_one, Complex.ofReal_one, mul_one, Complex.exp_two_pi_mul_I, mul_one,
          sub_add_cancel, mul_one]
    rw [ρ.map_homotopic hhom, ρ.map_refl]
  -- hence the transport is trivial on the meridian of the tube
  have hτ1 : τ.toFun (meridianPath h hSν) = 1 := by
    rw [toFun_meridian_eq h hSν τ (meridianPath h hSν) (m.subtypeMk hmS) 0 s₀ one_ne_zero hε0
      (fun t => by rw [coe_meridianPath, one_mul]) fun t => hmt t, ← hρ m hmU hmS, hρ1]
  exact exists_comap_inclusion_eq_of_isTubeMap h hS hST hrange hcore τ _
    (fun s => coe_meridianPath h _ s) hτ1

end PathTransport
