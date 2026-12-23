/-
Away from the knot a model knot solution is the Nahm pole.
-/
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Model.Export

/-!
# Model knot solutions away from the knot

Near a boundary point off the knot, at the angle `θ` about it, the model solution of the label `H`
is asymptotic to the Nahm pole `y⁻¹ ∑ tₐ dxᵃ` in the gauge of `exp(θ H)`.  So it coincides there
with the Nahm pole solution, and the label is the winding of the gauge about the knot.

## Main result

* `ChecksModelKnotPole.tendsto_pole`: this limit, for every label of every group.
-/

open Matrix Set Filter KapustinWitten
open scoped Matrix.Norms.Frobenius Topology ContDiff

universe u

noncomputable section

namespace ChecksModelKnotPole

variable {n : Type u} [Fintype n] [DecidableEq n] {G : Submonoid (Matrix n n ℂ)}
  {t : Fin 3 → Matrix n n ℂ} {H : Matrix n n ℂ} {A Φ : Coord → Fin 4 → Matrix n n ℂ}

/-- The roots turned by the angle about the knot are those of the turned triple. -/
theorem sum_root_eq {ι : Type u} [Fintype ι] {e v : ι → Matrix n n ℂ}
    {Λ : ι → Matrix n n ℂ →ₗ[ℝ] ℝ} {m : ι → ℕ} (D : RootData G t H e Λ m v)
    (hH : IsKnotLabel G t H) (θ : ℝ) :
    ∑ a, Complex.exp (θ * Complex.I) ^ m a • e a =
      NormedSpace.exp (θ • H) * t 1 * NormedSpace.exp (-(θ • H)) -
        Complex.I • (NormedSpace.exp (θ • H) * t 2 * NormedSpace.exp (-(θ • H))) := by
  have he : ∀ a, NormedSpace.exp (θ • H) * e a * NormedSpace.exp (-(θ • H)) =
      Complex.exp (θ * Complex.I) ^ m a • e a := fun a => by
    rw [← Complex.exp_nat_mul]
    refine exp_mul_mul_exp_neg ?_
    have h := D.eigen a H hH.1 hH.2.1
    rw [D.weight] at h
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, h, ← Complex.coe_smul, smul_smul]
    congr 1
    push_cast
    ring
  simp only [← he, ← Finset.mul_sum, ← Finset.sum_mul, D.sum, mul_sub, sub_mul, mul_smul_comm,
    smul_mul_assoc]

/-- **Away from the knot the model solution is the Nahm pole.**  At a boundary point off the knot
`y A` tends to zero and `y Φ` to `∑ tₐ dxᵃ`, turned by the element `exp(θ H)` of the group, where
`θ` is the angle of the point about the knot. -/
theorem tendsto_pole (hG : Gauge.IsCompactSimpleUnitaryGroup G) (h : IsModelKnotSolution G t H A Φ)
    {z : Coord} (hz : z 3 = 0) (hr : z 1 ^ 2 + z 2 ^ 2 ≠ 0) :
    let u := NormedSpace.exp (Complex.arg ⟨z 1, z 2⟩ • H)
    u ∈ G ∧ Tendsto (fun w => w 3 • A w) (𝓝[{w | 0 < w 3}] z) (𝓝 0) ∧
      Tendsto (fun w => w 3 • Φ w) (𝓝[{w | 0 < w 3}] z)
        (𝓝 (Fin.snoc (fun a => u * t a * uᴴ) 0)) := by
  intro u
  obtain ⟨ht, hH⟩ := h.1
  obtain ⟨ι, _, e, Λ, m, v, D⟩ := exists_rootData hG ht hH
  obtain ⟨p, hp, hlog, hslope, hcan⟩ := exists_canonical_modelKnotSolution hG ht hH D
  set θ := Complex.arg ⟨z 1, z 2⟩ with hθ
  have hHl : H ∈ Gauge.lieAlgebra G := (Gauge.mem_span_lieAlgebra_iff hG.isClosed).1 hH.1
  have hu : u ∈ G := hHl θ
  have hskew : ∀ X ∈ Gauge.lieAlgebra G, Xᴴ = -X := fun X hX =>
    Gauge.conjTranspose_eq_neg_of_mem_lieAlgebra hG.mem_unitaryGroup hX
  have hu' : uᴴ = NormedSpace.exp (-(θ • H)) := by
    rw [← Matrix.exp_conjTranspose, conjTranspose_smul, hskew H hHl, star_trivial, smul_neg]
  have hut : ∀ a, (u * t a * uᴴ)ᴴ = -(u * t a * uᴴ) := fun a => by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hskew _ (ht.1 a),
      neg_mul, mul_neg, mul_assoc]
  have hu0 : u * t 0 * uᴴ = t 0 := by
    have h0 := exp_mul_mul_exp_neg (A := θ • H) (e := t 0) (c := 0) (by
      rw [zero_smul, smul_mul_assoc, mul_smul_comm, hH.2.1, sub_self])
    rw [hu', h0, Complex.exp_zero, one_smul]
  set r := Real.sqrt (z 1 ^ 2 + z 2 ^ 2) with hrdef
  have hr0 : 0 < r := Real.sqrt_pos.2 (lt_of_le_of_ne (by positivity) hr.symm)
  have hr2 : r ^ 2 = z 1 ^ 2 + z 2 ^ 2 := Real.sq_sqrt (by positivity)
  obtain ⟨hA, hΦ⟩ := tendsto_scaled_knotFields D hp hlog hslope (z := r⁻¹ • z) (by simp [hz]) (by
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_add, ← hr2]
    field_simp)
  have hscale : Tendsto (fun w : Coord => r⁻¹ • w) (𝓝[{w | 0 < w 3}] z)
      (𝓝[{w | 0 < w 3}] (r⁻¹ • z)) :=
    tendsto_nhdsWithin_iff.2 ⟨((continuous_const_smul r⁻¹).tendsto z).mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun w hw => by
        simpa using mul_pos (inv_pos.2 hr0) hw⟩
  have hmove : ∀ w : Coord, 0 < w 3 →
      (r⁻¹ • w) 3 • knotConnection (knotPotential (t 0 + H) p) (r⁻¹ • w) = w 3 • A w ∧
      (r⁻¹ • w) 3 • knotHiggs e Λ m (knotPotential (t 0 + H) p) (r⁻¹ • w) = w 3 • Φ w := by
    intro w hw
    obtain ⟨h1, h2⟩ := eq_of_isModelKnotSolution hG ht hH hcan h hw
    obtain ⟨h3, h4⟩ := knotFields_move D hp hw (inv_pos.2 hr0) 0
    rw [zero_smul, add_zero] at h3 h4
    rw [h3, h4, h1, h2, smul_smul, smul_smul]
    simp [hr0.ne', mul_comm]
  refine ⟨hu, (hA.comp hscale).congr' (eventually_mem_nhdsWithin.mono fun w hw => (hmove w hw).1),
    ?_⟩
  have hζ : ((r⁻¹ • z) 1 : ℂ) + (r⁻¹ • z) 2 * Complex.I = Complex.exp (θ * Complex.I) := by
    have hn : ‖(⟨z 1, z 2⟩ : ℂ)‖ = r := by
      rw [Complex.norm_def, Complex.normSq_mk, hrdef, sq, sq]
    have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr0.ne'
    have h1 := Complex.norm_mul_exp_arg_mul_I ⟨z 1, z 2⟩
    rw [hn, ← hθ, Complex.mk_eq_add_mul_I] at h1
    rw [← mul_right_inj' hr', h1]
    simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_inv]
    field_simp
  have hlim : Tendsto (fun w => w 3 • Φ w) (𝓝[{w | 0 < w 3}] z) _ :=
    (hΦ.comp hscale).congr' (eventually_mem_nhdsWithin.mono fun w hw => (hmove w hw).2)
  obtain ⟨h1, h2⟩ := parts_sub (hut 1) (hut 2)
  rw [hζ, sum_root_eq D hH, ← hu', h1, h2] at hlim
  have hsnoc : (Fin.snoc (fun a => u * t a * uᴴ) 0 : Fin 4 → Matrix n n ℂ) =
      ![t 0, u * t 1 * uᴴ, u * t 2 * uᴴ, 0] := funext fun μ => by
    fin_cases μ
    exacts [hu0, rfl, rfl, rfl]
  rwa [hsnoc]

end ChecksModelKnotPole

end
