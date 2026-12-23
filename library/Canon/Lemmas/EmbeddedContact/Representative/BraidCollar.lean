/-
Braids that shrink to closed orbits as boundaries of surfaces in `[-1, 1] × M`.
-/
import Canon.Lemmas.EmbeddedContact.Representative.BraidEnds
import Canon.Lemmas.EmbeddedContact.Representative.Linking

/-!
# Boundary circles with given braids

Near a boundary circle the slices of a surface in `[-1, 1] × M` may be the braids with the strands
`c x e^{∓ 2 π i θ / m}` about a closed orbit, where `x` is the distance from the boundary.

## Main definitions

* `EmbeddedContact.HasBraidCollar`: a surface has these slices near a puncture.

## Main results

* `EmbeddedContact.HasBraidCollar.isRim`: the puncture is a boundary circle.
* `EmbeddedContact.HasBraidCollar.exists_hasRimLinking`: two such circles have a linking number.
-/

universe u

open Filter Manifold3 Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

/-- The position on the circle of radius one at the angle `θ` of the first strand of a braid. -/
def unitStrand (σ : ℤˣ) (m : ℕ) (θ₀ θ : ℝ) : ℂ :=
  Complex.exp (-((σ : ℤ) : ℂ) * (2 * Real.pi * ((θ - θ₀) / m) : ℝ) * Complex.I)

variable {M : Type u} {Ψ : ℝ × ℂ → M} {σ : ℤˣ} {m m' : ℕ} {θ₀ θ₀' : ℝ} {c c' : ℂ}

theorem norm_unitStrand (θ : ℝ) : ‖unitStrand σ m θ₀ θ‖ = 1 := by
  rw [unitStrand, Complex.norm_exp]
  simp

theorem continuous_unitStrand : Continuous (unitStrand σ m θ₀) := by
  unfold unitStrand
  fun_prop

theorem unitStrand_add_nat (hm : 0 < m) (θ : ℝ) :
    unitStrand σ m θ₀ (θ + m) = unitStrand σ m θ₀ θ := by
  refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-σ, ?_⟩
  have : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  push_cast
  field_simp
  ring

/-- The differences of the strands of two braids with distinct radii turn round the origin. -/
theorem exists_hasWinding_unitStrand (hm : 0 < m) (hm' : 0 < m') (hc : ‖c‖ ≠ ‖c'‖) :
    ∃ k, Ends.HasWinding (fun θ => ∏ i ∈ Finset.range m, ∏ j ∈ Finset.range m',
      (c * unitStrand σ m θ₀ (θ + i) - c' * unitStrand σ m' θ₀' (θ + j))) 1 k := by
  have h0 (θ θ' : ℝ) : c * unitStrand σ m θ₀ θ - c' * unitStrand σ m' θ₀' θ' ≠ 0 := fun h => by
    have h1 := congrArg norm (sub_eq_zero.1 h)
    rw [norm_mul, norm_mul, norm_unitStrand, norm_unitStrand, mul_one, mul_one] at h1
    exact hc h1
  -- a product over all strands does not change along one turn
  have hshift {n : ℕ} {f : ℕ → ℂ} (hf : ∀ i, f i ≠ 0) (h : f n = f 0) :
      ∏ i ∈ Finset.range n, f (i + 1) = ∏ i ∈ Finset.range n, f i := by
    refine mul_right_cancel₀ (hf 0) ?_
    rw [← Finset.prod_range_succ', Finset.prod_range_succ, h]
  refine Ends.exists_hasWinding ?_ (fun θ => Finset.prod_ne_zero_iff.2 fun i _ =>
    Finset.prod_ne_zero_iff.2 fun j _ => h0 _ _) ?_
  · have := continuous_unitStrand (σ := σ) (m := m) (θ₀ := θ₀)
    have := continuous_unitStrand (σ := σ) (m := m') (θ₀ := θ₀')
    fun_prop
  · have h1 {σ : ℤˣ} {n : ℕ} {θ : ℝ} (hn : 0 < n) :
        unitStrand σ n θ (n : ℕ) = unitStrand σ n θ (0 : ℕ) := by
      simpa using unitStrand_add_nat (σ := σ) (θ₀ := θ) hn 0
    have h2 (θ : ℝ) := hshift (f := fun j : ℕ => c * unitStrand σ m θ₀ θ -
      c' * unitStrand σ m' θ₀' j) (fun j => h0 _ _) (by rw [h1 hm'])
    have h3 := hshift (f := fun i : ℕ => ∏ j ∈ Finset.range m', (c * unitStrand σ m θ₀ i -
      c' * unitStrand σ m' θ₀' j)) (fun i => Finset.prod_ne_zero_iff.2 fun j _ => h0 _ _)
        (Finset.prod_congr rfl fun j _ => by rw [h1 hm])
    simp only [Nat.cast_add, Nat.cast_one] at h2 h3
    simp only [add_comm (1 : ℝ), zero_add, h2, h3]

variable {S S' : Parametrisation M} {p : S.Domain} {p' : S'.Domain}

/-- The collar of a boundary circle whose slices are the braids with the strands
`c r e^{∓ 2 π i t}`, at the distance `r` from the boundary, in the coordinates `Ψ` near an orbit. -/
def braidCollar (Ψ : ℝ × ℂ → M) (σ : ℤˣ) (m : ℕ) (θ₀ : ℝ) (c : ℂ) (q : ℝ × ℝ) : ℝ × M :=
  ((σ : ℤ) * (1 - q.1), Ψ (m * q.2 + θ₀, c * (q.1 *
    Complex.exp (-((σ : ℤ) : ℂ) * (2 * Real.pi * q.2 : ℝ) * Complex.I))))

variable (Ψ σ m θ₀ c p) in
/-- Near the puncture `p` the surface `S` is a collar with braids as slices. -/
def HasBraidCollar : Prop :=
  ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ t : ℝ, S.map (S.endPoint p σ (r, t)) = braidCollar Ψ σ m θ₀ c (r, t)

/-- The slices of a collar with braids. -/
theorem HasBraidCollar.exists_isSlice (h : HasBraidCollar Ψ σ m θ₀ c p) (hm : 0 < m) :
    ∃ N ∈ 𝓝[≠] p, ∀ᶠ x : ℝ in 𝓝[>] 0, IsSlice Ψ S N ((σ : ℤ) * (1 - x)) m
      fun θ => c * (x * unitStrand σ m θ₀ θ) := by
  obtain ⟨δ, hδ, hS⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.1 (h.and
    ((eventually_chartAt_sub_endPoint S p σ).and
      (Parametrisation.eventually_continuous_endPoint (u := S) (p := p) σ)))
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  refine ⟨{w | ∃ r ∈ Ioo 0 δ, ∃ t, S.endPoint p σ (r, t) = w}, eventually_nhdsWithin_iff.2
    (Parametrisation.eventually_of_endPoint σ (by
      filter_upwards [Ioo_mem_nhdsGT hδ] with r hr t using ⟨r, hr, t, rfl⟩)), ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hδ] with x hx
  obtain ⟨h1, h2, h3⟩ := hS hx
  have hσ : ((σ : ℤ) : ℝ) ≠ 0 := by exact_mod_cast σ.isUnit.ne_zero
  have hz (θ : ℝ) : chartAt ℂ p (S.endPoint p σ (x, (θ - θ₀) / m)) - chartAt ℂ p p =
      x * unitStrand σ m θ₀ θ := h2 _
  refine ⟨by have := continuous_unitStrand (σ := σ) (m := m) (θ₀ := θ₀); fun_prop,
    fun θ => S.endPoint p σ (x, (θ - θ₀) / m), h3.comp (by fun_prop), fun θ => ?_,
    fun θ hθ θ' hθ' he => ?_, ?_, fun θ => ?_⟩
  · show (chartAt ℂ p).symm (chartAt ℂ p p + x * unitStrand σ m θ₀ (θ + m)) = _
    rw [unitStrand_add_nat hm]
    rfl
  · have h4 : unitStrand σ m θ₀ θ = unitStrand σ m θ₀ θ' := by
      refine mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hx.1.ne') ?_
      rw [← hz, ← hz]
      exact congrArg (fun w => chartAt ℂ p w - chartAt ℂ p p) he
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h4
    have h5 : θ = θ' + (-(σ * n) : ℤ) * m := by
      have h6 : ((σ : ℤ) : ℂ) * (σ : ℤ) = 1 := by exact_mod_cast Int.units_coe_mul_self σ
      have h7 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
      have h8 : (θ : ℂ) = θ' + (-(σ * n) : ℤ) * m := by
        push_cast at hn ⊢
        field_simp at hn
        linear_combination (-(σ : ℤ) : ℂ) * hn - (θ - θ') * h6
      exact_mod_cast h8
    generalize -(σ * n : ℤ) = k at h5
    obtain rfl : k = 0 := by
      have h6 : (k : ℝ) * m < 1 * m := by linarith [hθ.2, hθ'.1]
      have h7 : (-1 : ℝ) * m < k * m := by linarith [hθ.1, hθ'.2]
      have hm1 : (0 : ℝ) < m := Nat.cast_pos.2 hm
      have h8 := lt_of_mul_lt_mul_right h6 hm1.le
      have h9 := lt_of_mul_lt_mul_right h7 hm1.le
      have h10 : k < 1 := by exact_mod_cast h8
      have h11 : -1 < k := by exact_mod_cast h9
      omega
    simpa using h5
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨θ, rfl⟩
      exact ⟨⟨x, hx, _, rfl⟩, by rw [h1]; rfl⟩
    · rintro _ ⟨⟨r, hr, t, rfl⟩, hrx⟩
      rw [(hS hr).1] at hrx
      obtain rfl : r = x := by simpa using mul_left_cancel₀ hσ hrx
      refine ⟨m * t + θ₀, ?_⟩
      beta_reduce
      rw [add_sub_cancel_right, mul_div_cancel_left₀ _ hm0]
  · rw [h1]
    simp only [braidCollar, unitStrand]
    rw [mul_div_cancel₀ _ hm0, sub_add_cancel]

variable [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {ψ : (x : M) → TangentSpace (𝓡 3) x}
  {γ : ℝ → M} {T : ℝ}

/-- Embedded braids that shrink to an orbit give a boundary circle. -/
theorem HasBraidCollar.isRim (h : HasBraidCollar Ψ σ m θ₀ c p) (hm : 0 < m)
    (hγ : IsReebOrbit α γ T) (hΨ : IsOrbitTube α γ T Ψ) : S.IsRim α p σ (range γ) m := by
  obtain ⟨δ, hδ, hS⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.1 h
  refine ⟨hm, γ, T, T * θ₀, δ, braidCollar Ψ σ m θ₀ c, hγ, rfl, hδ, ?_, fun r t => ?_,
    fun t => ⟨?_, ?_⟩, fun r hr => hS hr⟩
  · have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => ((σ : ℤ) * (1 - q.1) : ℝ) := by fun_prop
    have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ => ((m * q.2 + θ₀, c * (q.1 *
        Complex.exp (-((σ : ℤ) : ℂ) * (2 * Real.pi * q.2 : ℝ) * Complex.I))) : ℝ × ℂ) :=
      (by fun_prop : ContDiff ℝ ∞ fun q : ℝ × ℝ => m * q.2 + θ₀).prodMk (contDiff_const.mul
        ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul (Complex.contDiff_exp.comp
          ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
            (by fun_prop : ContDiff ℝ ∞ fun q : ℝ × ℝ => 2 * Real.pi * q.2))).mul contDiff_const))))
    exact (h1.contMDiff.prodMk (hΨ.contMDiff.comp h2.contMDiff)).contMDiffOn
  · have h1 (w : ℂ) : Function.Periodic (fun θ => Ψ (θ, w)) 1 := fun θ => hΨ.map_add_one θ w
    have h2 : Complex.exp (-((σ : ℤ) : ℂ) * (2 * Real.pi * (t + 1) : ℝ) * Complex.I) =
        Complex.exp (-((σ : ℤ) : ℂ) * (2 * Real.pi * t : ℝ) * Complex.I) := by
      refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-σ, ?_⟩
      push_cast
      ring
    refine Prod.ext rfl ?_
    simp only [braidCollar, h2]
    rw [show (m * (t + 1) + θ₀ : ℝ) = m * t + θ₀ + m * 1 by ring]
    exact (h1 _).nat_mul m _
  · refine Prod.ext (by simp [braidCollar]) ?_
    simp only [braidCollar, Complex.ofReal_zero, zero_mul, mul_zero, hΨ.map_zero]
    congr 1
    ring
  · simp [braidCollar]

/-- **The linking number of two collars** whose braids have distinct radii. -/
theorem HasBraidCollar.exists_hasRimLinking (h : HasBraidCollar Ψ σ m θ₀ c p)
    (h' : HasBraidCollar Ψ σ m' θ₀' c' p') (hm : 0 < m) (hm' : 0 < m') (hc : ‖c‖ ≠ ‖c'‖)
    (hΨ : IsDirectedTube α ψ γ T Ψ) :
    ∃ k, HasRimLinking α ψ S S' p p' σ (range γ) m m' k := by
  obtain ⟨N, hN, hs⟩ := h.exists_isSlice hm
  obtain ⟨N', hN', hs'⟩ := h'.exists_isSlice hm'
  obtain ⟨k, hk⟩ := exists_hasWinding_unitStrand (σ := σ) (θ₀ := θ₀) (θ₀' := θ₀') hm hm' hc
  refine ⟨k, γ, T, Ψ, rfl, hΨ, N, hN, N', hN', fun ρ hρ => ?_⟩
  have hlim (c : ℂ) : ∀ᶠ x : ℝ in 𝓝[>] 0, ‖c‖ * x < ρ := nhdsWithin_le_nhds
    ((continuous_const_mul ‖c‖).continuousAt.eventually_lt_const (by simpa))
  have hnorm {σ : ℤˣ} {n : ℕ} {θ₀ : ℝ} {c : ℂ} {x : ℝ} (hx : 0 < x) (θ : ℝ) :
      ‖c * (x * unitStrand σ n θ₀ θ)‖ = ‖c‖ * x := by
    rw [norm_mul, norm_mul, norm_unitStrand, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hx.le]
  filter_upwards [hs, hs', hlim c, hlim c', self_mem_nhdsWithin] with x hx hx' hcx hcx' hx0
  refine ⟨_, _, fun θ => ⟨(hnorm hx0 θ).trans_lt hcx, (hnorm hx0 θ).trans_lt hcx'⟩, hx, hx', ?_⟩
  have h1 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ne_of_gt hx0)
  convert hk.const_mul (pow_ne_zero m (pow_ne_zero m' h1)) using 2 with θ
  simp_rw [mul_left_comm _ (x : ℂ), ← mul_sub, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_range]

/-- Two collars at one orbit whose braids have distinct radii do not meet near the boundary. -/
theorem HasBraidCollar.eventually_ne [T2Space M] (h : HasBraidCollar Ψ σ m θ₀ c p)
    (h' : HasBraidCollar Ψ σ m' θ₀' c' p') (hc : ‖c‖ ≠ ‖c'‖) (hΨ : IsDirectedTube α ψ γ T Ψ) :
    ∀ᶠ r in 𝓝[≠] p ×ˢ 𝓝[≠] p', S.map r.1 ≠ S'.map r.2 := by
  obtain ⟨ρ, N, κ, η, hη⟩ := hΨ.exists_isTubeChart hΨ.isReebOrbit
  have hσ : ((σ : ℤ) : ℝ) ≠ 0 := by exact_mod_cast σ.isUnit.ne_zero
  -- near the boundary the coordinate across the orbit has the absolute value `|c|` times the
  -- distance from the boundary
  have key {S : Parametrisation M} {p : S.Domain} {m : ℕ} {θ₀ : ℝ} {c : ℂ}
      (h : HasBraidCollar Ψ σ m θ₀ c p) : ∀ᶠ z in 𝓝[≠] p, ∃ r > 0,
        (S.map z).1 = (σ : ℤ) * (1 - r) ∧ ‖η (S.map z).2‖ = ‖c‖ * r := by
    refine eventually_nhdsWithin_iff.2 (Parametrisation.eventually_of_endPoint σ ?_)
    filter_upwards [h, self_mem_nhdsWithin, nhdsWithin_le_nhds ((continuous_const_mul
      ‖c‖).continuousAt.eventually_lt_const (by simpa using hη.pos))] with r hr hr0 hrρ t
    have h1 : ‖c * (r * Complex.exp (-((σ : ℤ) : ℂ) * (2 * Real.pi * t : ℝ) * Complex.I))‖ =
        ‖c‖ * r := by
      rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt hr0)]
      simp
    refine ⟨r, hr0, by rw [hr]; rfl, ?_⟩
    rw [hr, ← h1]
    exact congrArg norm (hη.map_eq _ (h1.trans_lt hrρ)).2
  filter_upwards [(key h).prod_mk (key h')] with r hr he
  obtain ⟨⟨x, hx, h1, h2⟩, x', hx', h1', h2'⟩ := hr
  rw [he, h1'] at h1
  obtain rfl : x' = x := by simpa using mul_left_cancel₀ hσ h1
  rw [he, h2'] at h2
  exact hc (mul_right_cancel₀ (ne_of_gt hx) h2).symm

end EmbeddedContact
