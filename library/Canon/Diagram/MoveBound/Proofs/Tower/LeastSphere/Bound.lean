/-
The size of primitive vertex coordinates.
-/
import Canon.Other.Proofs.Lemmas.Manifold.NormalSurface.VertexBound
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedExterior.VertexVector

/-!
# Primitive vertex coordinates are at most exponential

Primitive coordinates at a vertex of the admissible coordinates are the first integral point of
their ray, so they are a minimal vertex solution and at most exponential in the number of
tetrahedra.  This is the bound for the sphere of `LowDimensionalTopology.Tower.exists_vertex_sphere`.

## Main results

* `LowDimensionalTopology.Tower.le_two_pow_of_isPrimitive`
-/

open Canon Canon.TetraComplex Canon.Triangulation

namespace LowDimensionalTopology.Tower

variable {X : Type*} [TopologicalSpace X] {T : Triangulation X}
  {v : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) → ℕ}

/-- Primitive vertex coordinates are a minimal vertex solution. -/
theorem isMinimalVertexSolution_of_isPrimitive (hv : T.tetraComplex.IsAdmissible v)
    (hvv : T.tetraComplex.IsVertexVector v) (hprim : T.tetraComplex.IsPrimitive v) :
    T.IsMinimalVertexSolution (onDiscTypes v) := by
  classical
  obtain ⟨d₀, hd₀⟩ : ∃ d₀, onDiscTypes v d₀ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact absurd (hprim 2 fun s hs U hU => ⟨0, hcon (discType hs hU)⟩) (by norm_num)
  have hprop : ∀ x : T.NormalDiscType → ℝ, T.SatisfiesMatchingEquations x →
      (∀ d, onDiscTypes v d = 0 → x d = 0) →
      x = (x d₀ / ((onDiscTypes v d₀ : ℕ) : ℝ)) • fun d => ((onDiscTypes v d : ℕ) : ℝ) := by
    intro x hx hx0
    funext d
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div,
      eq_div_iff (Nat.cast_ne_zero.2 hd₀)]
    exact mul_eq_mul_of_isVertexVector hvv hx hx0 d d₀
  refine ⟨⟨fun h => hd₀ (congrFun h d₀), mem_normalCone_onDiscTypes hv, fun x hx y hy hxy =>
    ⟨_, hprop x hx.2 fun d hd => ?_⟩⟩, fun w hw ⟨c, hc⟩ d => ?_⟩
  · have h := congrFun hxy d
    simp only [Pi.add_apply, hd, Nat.cast_zero] at h
    linarith [hx.1 d, hy.1 d]
  have hmul : ∀ e, w e * onDiscTypes v d₀ = w d₀ * onDiscTypes v e := fun e => by
    have h₁ := congrFun hc e
    have h₂ := congrFun hc d₀
    simp only [Pi.smul_apply, smul_eq_mul] at h₁ h₂
    have : ((w e * onDiscTypes v d₀ : ℕ) : ℝ) = ((w d₀ * onDiscTypes v e : ℕ) : ℝ) := by
      push_cast
      rw [h₁, h₂]
      ring
    exact_mod_cast this
  have hdvd : onDiscTypes v d₀ ∣ w d₀ := by
    obtain ⟨g, p, q, hg, hcop, hp, hq⟩ :=
      Nat.exists_coprime' (Nat.gcd_pos_of_pos_right (w d₀) (Nat.pos_of_ne_zero hd₀))
    have hall : ∀ e, q ∣ onDiscTypes v e := fun e => hcop.symm.dvd_of_dvd_mul_left ⟨w e, by
      refine Nat.eq_of_mul_eq_mul_right hg ?_
      have := hmul e
      rw [hp, hq] at this
      linarith⟩
    rw [hp, hq, hprim q fun s hs U hU => hall (discType hs hU), one_mul]
    exact dvd_mul_left g p
  have hpos : 0 < w d₀ := Nat.pos_of_ne_zero fun h0 => hw (funext fun e => by
    simpa [h0, hd₀] using hmul e)
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.pos_of_ne_zero hd₀)
  rw [hmul d, mul_comm (w d₀)]
  exact Nat.mul_le_mul_left _ (Nat.le_of_dvd hpos hdvd)

/-- **Primitive vertex coordinates are at most exponential in the number of tetrahedra.** -/
theorem le_two_pow_of_isPrimitive (hv : T.tetraComplex.IsAdmissible v)
    (hvv : T.tetraComplex.IsVertexVector v) (hprim : T.tetraComplex.IsPrimitive v)
    {s U : Finset (Fin T.numVertices)} (hs : s ∈ T.tetraComplex.tets) (hU : U ∈ discParts s) :
    v s U ≤ 2 ^ (7 * T.numTetrahedra) :=
  ((isMinimalVertexSolution_of_isPrimitive hv hvv hprim).le_two_pow_and_size_le T
    (discType hs hU)).1

end LowDimensionalTopology.Tower
