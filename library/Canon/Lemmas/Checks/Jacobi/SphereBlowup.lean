/-
The blow-up of a power of a sphere along a diagonal.
-/
import Canon.Lemmas.Jacobi.Compactification.Blowup
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Blow-ups of the powers of a sphere

The coordinate of a configuration at a set `A` of points is the unit vector of the differences of
the points with their barycentre.  The points of the unit sphere that do not all agree on `A`, with
this vector, form the interior of the blow-up of the power of the sphere along the diagonal of `A`.
Closing up adds over every point of the diagonal exactly the unit normal vectors: tuples of tangent
vectors with sum zero and total square one.

## Main results

* `Checks.SphereBlowup.tendsto_direction`: the limit along a curve that leaves the diagonal.
* `Checks.SphereBlowup.closure_offDiagonal`: the closure is the blow-up along the diagonal.
* `Checks.SphereBlowup.mem_blowup_of_mem_knotCompactification`: the points of the compactified
  configurations lie in the product of these blow-ups.
-/

open Filter Jacobi Jacobi.Compactification
open scoped Topology RealInnerProductSpace

namespace Checks.SphereBlowup

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {A : Finset ι}

variable (E) in
/-- The tuples of points of the unit sphere that do not all agree on `A`, with their blow-up
coordinate at `A`. -/
def offDiagonal (A : Finset ι) : Set ((ι → E) × (ι → E)) :=
  {z | (∀ i, ‖z.1 i‖ = 1) ∧ (∃ i ∈ A, ∃ j ∈ A, z.1 i ≠ z.1 j) ∧ z.2 = direction A z.1}

variable (E) in
/-- The unit normal vectors of the diagonal of `A` in the power of the unit sphere: over a tuple
that agrees on `A`, the families of tangent vectors on `A` that are orthogonal to the constant
families and have length one. -/
def unitNormals (A : Finset ι) : Set ((ι → E) × (ι → E)) :=
  {z | (∀ i, ‖z.1 i‖ = 1) ∧ (∀ i ∈ A, ∀ j ∈ A, z.1 i = z.1 j) ∧ (∀ i ∉ A, z.2 i = 0) ∧
    (∀ i ∈ A, ⟪z.1 i, z.2 i⟫ = 0) ∧ ∑ i ∈ A, z.2 i = 0 ∧ ∑ i ∈ A, ‖z.2 i‖ ^ 2 = 1}

variable (E) in
/-- The blow-up of the power of the unit sphere along the diagonal of `A`. -/
def blowup (A : Finset ι) : Set ((ι → E) × (ι → E)) := offDiagonal E A ∪ unitNormals E A

/-- The points of the blow-up lie on the sphere, and its vectors are centred and of length one. -/
theorem isNormalised_of_mem_blowup {z : (ι → E) × (ι → E)} (hz : z ∈ blowup E A) :
    (∀ i, ‖z.1 i‖ = 1) ∧ IsNormalised A z.2 := by
  obtain ⟨h1, h2, h3⟩ | ⟨h1, -, -, -, h2⟩ := hz
  · exact ⟨h1, h3 ▸ isNormalised_direction h2⟩
  · exact ⟨h1, h2⟩

/-- A centred family of length one is its own direction. -/
theorem direction_eq_self {v : ι → E} (hv : IsNormalised A v) (h0 : ∀ i ∉ A, v i = 0) :
    direction A v = v := by
  have hc : ∀ i, centred A v i = v i := fun i => by rw [centred, hv.1, smul_zero, sub_zero]
  funext i
  by_cases hi : i ∈ A
  · simp only [direction, if_pos hi, spread, hc, hv.2, Real.sqrt_one, inv_one, one_smul]
  · rw [direction_of_not_mem v hi, h0 i hi]

/-- Through a point of the sphere there is a curve with any given tangent vector as velocity. -/
theorem exists_curve {p v : E} (hp : ‖p‖ = 1) (hv : ⟪p, v⟫ = 0) :
    ∃ c : ℝ → E, (∀ ε, ‖c ε‖ = 1) ∧ c 0 = p ∧ HasDerivAt c v 0 := by
  have hne : ∀ ε : ℝ, p + ε • v ≠ 0 := fun ε h => by
    have : ⟪p, p + ε • v⟫ = 1 := by
      rw [inner_add_right, real_inner_smul_right, hv, real_inner_self_eq_norm_sq, hp]; norm_num
    simp [h] at this
  have hl : HasDerivAt (fun ε : ℝ => p + ε • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  have hn : HasDerivAt (fun ε : ℝ => (Real.sqrt (‖p + ε • v‖ ^ 2))⁻¹) 0 0 :=
    ((hl.norm_sq.sqrt (by simp [hp])).inv (by simp [hp])).congr_deriv (by simp [hp, hv])
  refine ⟨fun ε => (Real.sqrt (‖p + ε • v‖ ^ 2))⁻¹ • (p + ε • v), fun ε => ?_, by simp [hp],
    (hn.smul hl).congr_deriv (by simp [hp])⟩
  dsimp only
  rw [Real.sqrt_sq (norm_nonneg _), norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 (hne ε))]

section Fintype

variable [Fintype ι]

/-- A curve that leaves the diagonal of `A` with a velocity that is not tangent to it has the
direction of this velocity as limit. -/
theorem tendsto_direction {c : ℝ → ι → E} {u : ι → E} (hc : HasDerivAt c u 0)
    (h0 : ∀ i ∈ A, ∀ j ∈ A, c 0 i = c 0 j) (hu : ∃ i ∈ A, ∃ j ∈ A, u i ≠ u j) :
    Tendsto (fun ε => direction A (c ε)) (𝓝[>] 0) (𝓝 (direction A u)) := by
  have hs : Tendsto (slope c 0) (𝓝[>] 0) (𝓝 u) := hc.tendsto_slope.mono_left (nhdsGT_le_nhdsNE _)
  refine ((contDiffAt_direction hu).continuousAt.tendsto.comp hs).congr'
    (eventually_nhdsWithin_of_forall fun ε hε => ?_)
  refine (direction_eq_of_sub (inv_pos.2 hε) fun i hi j hj => ?_)
  simp only [slope, vsub_eq_sub, sub_zero, Pi.smul_apply, Pi.sub_apply, ← smul_sub, h0 i hi j hj,
    sub_sub_sub_cancel_right]

/-- **The blow-up along a diagonal** is the closure of the tuples off the diagonal. -/
theorem closure_offDiagonal (A : Finset ι) : closure (offDiagonal E A) = blowup E A := by
  refine Set.Subset.antisymm (fun z hz => ?_) (Set.union_subset subset_closure ?_)
  · have key : ∀ {P : (ι → E) × (ι → E) → Prop}, IsClosed {w | P w} →
        (∀ w ∈ offDiagonal E A, P w) → P z := fun h h' => closure_minimal h' h hz
    have h1 : ∀ i, ‖z.1 i‖ = 1 := fun i =>
      key (isClosed_eq (by fun_prop) continuous_const) fun w hw => hw.1 i
    by_cases h : ∃ i ∈ A, ∃ j ∈ A, z.1 i ≠ z.1 j
    · have hc : ContinuousAt (fun w : (ι → E) × (ι → E) => w.2 - direction A w.1) z :=
        continuousAt_snd.sub ((contDiffAt_direction h).continuousAt.comp continuousAt_fst)
      have h2 := hc.continuousWithinAt.mem_closure (t := {0}) hz fun w hw => by simp [← hw.2.2]
      rw [closure_singleton, Set.mem_singleton_iff, sub_eq_zero] at h2
      exact Or.inl ⟨h1, h, h2⟩
    · push Not at h
      have h2 : IsNormalised A z.2 :=
        key ((isClosed_isNormalised A).preimage continuous_snd) fun w hw =>
          hw.2.2 ▸ isNormalised_direction hw.2.1
      refine Or.inr ⟨h1, h, fun i hi => key (isClosed_eq (by fun_prop) continuous_const)
        fun w hw => hw.2.2 ▸ direction_of_not_mem _ hi, fun i hi => ?_, h2⟩
      have h5 : ∀ j ∈ A, ⟪z.2 j, z.1 i⟫ = ⟪z.2 i, z.1 i⟫ := fun j hj => by
        have := key (P := fun w => ⟪w.2 i - w.2 j, w.1 i + w.1 j⟫ = 0)
          (isClosed_eq (by fun_prop) continuous_const) fun w hw => by
            rw [hw.2.2, direction_sub hi hj, inner_smul_left, real_inner_comm,
              (real_inner_add_sub_eq_zero_iff _ _).2 (by rw [hw.1, hw.1]), mul_zero]
        rw [← h i hi j hj, ← two_smul ℝ, inner_smul_right, inner_sub_left] at this
        linarith
      have h6 := congrArg (inner ℝ · (z.1 i)) h2.1
      simp only [sum_inner, inner_zero_left] at h6
      rw [Finset.sum_congr rfl h5, Finset.sum_const, nsmul_eq_mul, mul_eq_zero] at h6
      rw [real_inner_comm]
      exact h6.resolve_left (Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem hi))
  · rintro ⟨x, u⟩ ⟨hx, hA, hu0, hxu, hu⟩
    have h : ∀ i, ⟪x i, u i⟫ = 0 := fun i => by
      by_cases hi : i ∈ A
      · exact hxu i hi
      · exact (congrArg _ (hu0 i hi)).trans (inner_zero_right _)
    -- the tuple moves with the velocity `u`
    choose c hc1 hc0 hcd using fun i => exists_curve (hx i) (h i)
    have hd : HasDerivAt (fun ε i => c i ε) u 0 := hasDerivAt_pi.2 hcd
    have hne := IsNormalised.exists_ne hu
    have ht := tendsto_direction hd (fun i hi j hj => (hc0 i).trans ((hA i hi j hj).trans
      (hc0 j).symm)) hne
    rw [direction_eq_self hu hu0] at ht
    have hx' : Tendsto (fun ε i => c i ε) (𝓝[>] 0) (𝓝 x) := by
      have := hd.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      rwa [show (fun i => c i 0) = x from funext hc0] at this
    refine mem_closure_of_tendsto (hx'.prodMk_nhds ht) ?_
    obtain ⟨i, hi, j, hj, hij⟩ := hne
    have := (tendsto_pi_nhds.1 ht i).sub (tendsto_pi_nhds.1 ht j)
    filter_upwards [this.eventually_ne (sub_ne_zero.2 hij)] with ε hε
    refine ⟨fun i => hc1 i ε, ⟨i, hi, j, hj, fun h : c i ε = c j ε => hε ?_⟩, rfl⟩
    rw [direction_sub hi hj, h, sub_self, smul_zero]

/-- The blow-up is closed. -/
theorem isClosed_blowup (A : Finset ι) : IsClosed (blowup E A) :=
  closure_offDiagonal (E := E) A ▸ isClosed_closure

end Fintype

variable {t s : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {A : Finset (Option (Fin t ⊕ Fin s))}

/-- The coordinates of a configuration lie in the interior of the blow-up along every diagonal. -/
theorem knotBlowupMap_mem_offDiagonal {c : (Fin s → ℝ) × (Fin t → EuclideanSpace ℝ (Fin 3))}
    (hc : c ∈ knotTupleDomain γ) (hA : 2 ≤ A.card) :
    ((knotBlowupMap γ c).1, (knotBlowupMap γ c).2 A) ∈
      offDiagonal (EuclideanSpace ℝ (Fin 4)) A := by
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.1 hA
  exact ⟨fun v => norm_eq_one_of_allowed (allowed_spherePosition c v),
    ⟨i, hi, j, hj, (injective_spherePosition c hc.2).ne hij⟩, diagonalDirection_eq A _⟩

/-- The coordinates of a point of the compactified configurations lie in the blow-up along every
diagonal. -/
theorem mem_blowup_of_mem_knotCompactification
    {z : (Option (Fin t ⊕ Fin s) → EuclideanSpace ℝ (Fin 4)) ×
      (Finset (Option (Fin t ⊕ Fin s)) → Option (Fin t ⊕ Fin s) → EuclideanSpace ℝ (Fin 4))}
    (hz : z ∈ knotCompactification t s γ) (hA : 2 ≤ A.card) :
    (z.1, z.2 A) ∈ blowup (EuclideanSpace ℝ (Fin 4)) A := by
  rw [← closure_offDiagonal]
  refine map_mem_closure (f := fun z => (z.1, z.2 A)) (by fun_prop) hz ?_
  rintro _ ⟨c, hc, rfl⟩
  exact knotBlowupMap_mem_offDiagonal hc hA

end Checks.SphereBlowup
