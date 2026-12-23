import Canon.Bordism.Higher.ColouredBoundary
import Canon.Lemmas.Bordism.Higher.HalfCircle
import Canon.Manifold.Orientation.Interval
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# The half of the framed circle as an arc

The part of the framed circle of `Canon.Lemmas.Bordism.Higher.CircleBordism` in the closed
half-space `v ≥ 0` of `ℝ^∞` is a bordism with coloured boundary, whose coloured boundary
consists of the two points of the circle on the hyperplane.  It is parametrised by the unit
interval: the map `s ↦ (sin (π s) / 8, 1/2 - cos (π s) / 8)` runs through the half circle
counterclockwise, from its lowest point to its highest point.  This file gives the facts about
this parametrisation that the tests of the compact oriented manifolds with boundary use.

## Main definitions

* `HigherBord.PBordStrBdryGamma.halfCircle`: the half of the framed circle, a `1`-morphism of
  the bordisms with coloured boundary.
* `HigherBord.arcMap`, `HigherBord.arcEmbedding`: the parametrisation, on the line and on the
  unit interval.

## Main results

* `HigherBord.PBordStrBdryGamma.support_halfCircle`: the manifold of the half circle.
* `HigherBord.range_arcEmbedding`: the image of the parametrisation is the half circle.
* `HigherBord.isBoundaryPoint_iff_arcEmbedding`: the end points of the interval are the points
  sent to the hyperplane.
* `HigherBord.exists_basis_mem_graph_halfCircle`: the framing of the circle sends a positive
  tangent vector of the interval to the vector of the standard frame of the line.
-/

open scoped ContDiff Manifold Simplicial
open CategoryTheory Opposite Bundle Module

namespace HigherBord

/-- The framed circle crosses the hyperplane of `ℝ^∞` transversally, also inside the cuts: at
its two points on the hyperplane its tangent line is the line of the first coordinate, and it
does not meet its intervals. -/
theorem GraphInf.isTransverse_circle :
    GraphInf.IsTransverse (fun _ : Fin 1 => cupIntervals) StrSimplex.circle.graphInf := by
  refine ⟨fun z hz h0 => ?_, fun i j z hz h0 h1 h2 => ?_⟩
  · obtain ⟨z', hz', hpt, h1, -⟩ := StrSimplex.exists_mem_graphInf_circle_ne hz h0
    exact ⟨z', hz', hpt, by rw [h1]; exact one_ne_zero⟩
  · rw [Fin.fin_one_eq_zero i] at h1 h2
    exact (StrSimplex.not_mem_interval_circle hz j h1 h2).elim

/-- The half of the framed circle in the closed half-space `v ≥ 0`, a `1`-morphism of the
bordisms with coloured boundary and a framing: its intervals are those of the circle, and its
graph is the part of the graph of the framed circle over the half-space. -/
noncomputable def PBordStrBdryGamma.halfCircle :
    (((PBordStrBdryGamma (EuclideanSpace ℝ (Fin 1))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) 1 1).obj (1 : ℕ)).obj
      (op fun _ : Fin 1 => SimplexCategory.mk 1)) _⦋0⦌ :=
  ⟨(fun _ => cupIntervals, fun _ => StrSimplex.circle.graphInf ∩
    GraphInf.halfSpace (EuclideanSpace ℝ (Fin 1))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) 1 0),
    PBordStrGamma.circle, rfl, fun _ => GraphInf.isTransverse_circle, fun _ => rfl⟩

/-- The manifold of the half circle is the part of the circle of radius `1/8` about `(0, 1/2)`
with `v ≥ 0`. -/
theorem PBordStrBdryGamma.support_halfCircle :
    GraphInf.support (EuclideanSpace ℝ (Fin 1))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1)))
        (PBordStrBdryGamma.halfCircle.1.2 0) =
      Total.toInf '' {x | x ∈ circleSet ∧ 0 ≤ x.1 0} := by
  ext y
  constructor
  · rintro ⟨z, ⟨hz, hz0⟩, rfl⟩
    obtain ⟨x, u, hx, -, rfl⟩ := (StrSimplex.mem_graphInf_circle z).1 hz
    exact ⟨x, ⟨hx, (extendZero_one_zero x.1).symm.le.trans' hz0⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hx0⟩, rfl⟩
    rw [eq_planePoint x] at hx ⊢
    exact ⟨_, ⟨StrSimplex.zero_mem_graphInf_circle hx,
      hx0.trans (extendZero_one_zero _).symm.le⟩, rfl⟩

/-- The parametrisation of the right half of the circle of radius `1/8` about `(0, 1/2)`,
counterclockwise from the lowest point: `s ↦ (sin (π s) / 8, 1/2 - cos (π s) / 8)`. -/
noncomputable def arcMap (s : ℝ) : (Fin 1 → ℝ) × (Fin 1 → ℝ) :=
  (fun _ => Real.sin (Real.pi * s) / 8, fun _ => 1 / 2 - Real.cos (Real.pi * s) / 8)

/-- The velocity of the parametrisation of the half circle. -/
noncomputable def arcVelocity (s : ℝ) : (Fin 1 → ℝ) × (Fin 1 → ℝ) :=
  (fun _ => Real.pi * Real.cos (Real.pi * s) / 8, fun _ => Real.pi * Real.sin (Real.pi * s) / 8)

/-- The parametrisation of the half circle has the velocity `arcVelocity`. -/
theorem hasDerivAt_arcMap (s : ℝ) : HasDerivAt arcMap (arcVelocity s) s := by
  refine HasDerivAt.prodMk (hasDerivAt_pi.2 fun _ => ?_) (hasDerivAt_pi.2 fun _ => ?_)
  · have h := (((hasDerivAt_id' s).const_mul Real.pi).sin).div_const 8
    have he : Real.cos (Real.pi * s) * (Real.pi * 1) / 8 =
        Real.pi * Real.cos (Real.pi * s) / 8 := by ring
    rw [he] at h
    exact h
  · have h := ((((hasDerivAt_id' s).const_mul Real.pi).cos).div_const 8).const_sub (1 / 2)
    have he : -(-Real.sin (Real.pi * s) * (Real.pi * 1) / 8) =
        Real.pi * Real.sin (Real.pi * s) / 8 := by ring
    rw [he] at h
    exact h

/-- The parametrisation of the half circle is smooth. -/
theorem contDiff_arcMap : ContDiff ℝ ∞ arcMap := by
  refine ContDiff.prodMk (contDiff_pi.2 fun _ => ?_) (contDiff_pi.2 fun _ => ?_)
  · exact (ContDiff.sin (contDiff_const.mul contDiff_id)).div_const 8
  · exact contDiff_const.sub ((ContDiff.cos (contDiff_const.mul contDiff_id)).div_const 8)

/-- The parametrisation of the half circle by the unit interval. -/
noncomputable def arcEmbedding (z : Set.Icc (0 : ℝ) 1) : (Fin 1 → ℝ) × (Fin 1 → ℝ) :=
  arcMap z

/-- The parametrisation of the half circle by the unit interval is smooth. -/
theorem contMDiff_arcEmbedding :
    ContMDiff (𝓡∂ 1) 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 1 → ℝ)) ∞ arcEmbedding :=
  contDiff_arcMap.contMDiff.comp contMDiff_subtypeVal_Icc

/-- The parametrisation of the half circle by the unit interval is injective. -/
theorem injective_arcEmbedding : Function.Injective arcEmbedding := by
  intro z w h
  have h2 : 1 / 2 - Real.cos (Real.pi * z) / 8 = 1 / 2 - Real.cos (Real.pi * w) / 8 :=
    congrFun (congrArg Prod.snd h) 0
  have h3 : Real.cos (Real.pi * z) = Real.cos (Real.pi * w) := by linarith
  have hz : Real.pi * (z : ℝ) ∈ Set.Icc 0 Real.pi :=
    ⟨mul_nonneg Real.pi_pos.le z.2.1, by nlinarith [Real.pi_pos, z.2.2]⟩
  have hw : Real.pi * (w : ℝ) ∈ Set.Icc 0 Real.pi :=
    ⟨mul_nonneg Real.pi_pos.le w.2.1, by nlinarith [Real.pi_pos, w.2.2]⟩
  have h4 := Real.injOn_cos hz hw h3
  exact Subtype.ext (mul_left_cancel₀ Real.pi_ne_zero h4)

/-- The differential of the parametrisation of the half circle at a point of the unit interval
other than its right end, read in the preferred chart there. -/
theorem mfderiv_arcEmbedding_of_lt {z : Set.Icc (0 : ℝ) 1} (hz : (z : ℝ) < 1)
    (v : EuclideanSpace ℝ (Fin 1)) :
    mfderiv (𝓡∂ 1) 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 1 → ℝ)) arcEmbedding z v = v 0 • arcVelocity z := by
  have h1 := Manifold.hasMFDerivAt_subtypeVal_Icc_of_lt 0 1 hz
  have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 1 → ℝ)) arcMap (z : ℝ)
      ((1 : ℝ →L[ℝ] ℝ).smulRight (arcVelocity z)) :=
    (hasDerivAt_arcMap z).hasFDerivAt.hasMFDerivAt
  have h3 := (h2.comp z h1).mfderiv
  have h4 : mfderiv (𝓡∂ 1) 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 1 → ℝ)) arcEmbedding z =
      ((1 : ℝ →L[ℝ] ℝ).smulRight (arcVelocity z)).comp
        (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) := h3
  rw [h4]
  rfl

/-- The differential of the parametrisation of the half circle at the right end of the unit
interval, read in the preferred chart there, which reverses the parameter. -/
theorem mfderiv_arcEmbedding_of_le {z : Set.Icc (0 : ℝ) 1} (hz : 1 ≤ (z : ℝ))
    (v : EuclideanSpace ℝ (Fin 1)) :
    mfderiv (𝓡∂ 1) 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 1 → ℝ)) arcEmbedding z v =
      (-v 0) • arcVelocity z := by
  have h1 := Manifold.hasMFDerivAt_subtypeVal_Icc_of_le 0 1 hz
  have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 1 → ℝ)) arcMap (z : ℝ)
      ((1 : ℝ →L[ℝ] ℝ).smulRight (arcVelocity z)) :=
    (hasDerivAt_arcMap z).hasFDerivAt.hasMFDerivAt
  have h3 := (h2.comp z h1).mfderiv
  have h4 : mfderiv (𝓡∂ 1) 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 1 → ℝ)) arcEmbedding z =
      ((1 : ℝ →L[ℝ] ℝ).smulRight (arcVelocity z)).comp
        (-(EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) := h3
  rw [h4]
  rfl

/-- The velocity of the parametrisation of the half circle does not vanish. -/
theorem arcVelocity_ne_zero (s : ℝ) : arcVelocity s ≠ 0 := by
  intro h
  have h1 : Real.pi * Real.cos (Real.pi * s) / 8 = 0 := congrFun (congrArg Prod.fst h) 0
  have h2 : Real.pi * Real.sin (Real.pi * s) / 8 = 0 := congrFun (congrArg Prod.snd h) 0
  have h3 := Real.sin_sq_add_cos_sq (Real.pi * s)
  have hc : Real.cos (Real.pi * s) = 0 := by
    rcases mul_eq_zero.1 ((div_eq_zero_iff.1 h1).resolve_right (by norm_num)) with h | h
    · exact absurd h Real.pi_ne_zero
    · exact h
  have hs : Real.sin (Real.pi * s) = 0 := by
    rcases mul_eq_zero.1 ((div_eq_zero_iff.1 h2).resolve_right (by norm_num)) with h | h
    · exact absurd h Real.pi_ne_zero
    · exact h
  rw [hc, hs] at h3
  norm_num at h3

/-- The differentials of the parametrisation of the half circle by the unit interval are
injective. -/
theorem injective_mfderiv_arcEmbedding (z : Set.Icc (0 : ℝ) 1) :
    Function.Injective (mfderiv (𝓡∂ 1) 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 1 → ℝ)) arcEmbedding z) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have hv' : ∀ v : EuclideanSpace ℝ (Fin 1),
      mfderiv (𝓡∂ 1) 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 1 → ℝ)) arcEmbedding z v = 0 → v = 0 := by
    intro v hv
    have h0 : v 0 = 0 := by
      rcases lt_or_ge (z : ℝ) 1 with hz | hz
      · rw [mfderiv_arcEmbedding_of_lt hz] at hv
        exact (smul_eq_zero.1 hv).resolve_right (arcVelocity_ne_zero z)
      · rw [mfderiv_arcEmbedding_of_le hz] at hv
        exact neg_eq_zero.1 ((smul_eq_zero.1 hv).resolve_right (arcVelocity_ne_zero z))
    ext i
    rw [Fin.fin_one_eq_zero i]
    exact h0
  exact hv' v hv

/-- The parametrisation of the half circle takes its values in the circle. -/
theorem arcMap_mem_circleSet (s : ℝ) :
    (((arcMap s).1, (arcMap s).2, ExtSimplex.vertex 0) : Total 1 1 0) ∈ circleSet := by
  show (Real.sin (Real.pi * s) / 8) ^ 2 + (1 / 2 - Real.cos (Real.pi * s) / 8 - 1 / 2) ^ 2 =
    1 / 64
  have h := Real.sin_sq_add_cos_sq (Real.pi * s)
  linear_combination h / 64

/-- The image of the parametrisation of the half circle by the unit interval is the part of
the circle with `v ≥ 0`. -/
theorem range_arcEmbedding :
    Set.range (fun z : Set.Icc (0 : ℝ) 1 =>
        (((arcEmbedding z).1, (arcEmbedding z).2, ExtSimplex.vertex 0) : Total 1 1 0)) =
      {x | x ∈ circleSet ∧ 0 ≤ x.1 0} := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨arcMap_mem_circleSet z, ?_⟩
    show 0 ≤ Real.sin (Real.pi * z) / 8
    have h := Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le z.2.1)
      (by nlinarith [Real.pi_pos, z.2.2] : Real.pi * (z : ℝ) ≤ Real.pi)
    positivity
  · rintro ⟨hx, hx0⟩
    have hx' : x.1 0 ^ 2 + (x.2.1 0 - 1 / 2) ^ 2 = 1 / 64 := hx
    set c : ℝ := 4 - 8 * x.2.1 0 with hc
    have hc1 : -1 ≤ c := by nlinarith [sq_nonneg (x.1 0)]
    have hc2 : c ≤ 1 := by nlinarith [sq_nonneg (x.1 0)]
    have hsq : 1 - c ^ 2 = (8 * x.1 0) ^ 2 := by rw [hc]; nlinarith
    have ht0 : 0 ≤ Real.arccos c / Real.pi := div_nonneg (Real.arccos_nonneg c) Real.pi_pos.le
    have ht1 : Real.arccos c / Real.pi ≤ 1 := (div_le_one Real.pi_pos).2 (Real.arccos_le_pi c)
    have hmul : Real.pi * (Real.arccos c / Real.pi) = Real.arccos c :=
      mul_div_cancel₀ _ Real.pi_ne_zero
    refine ⟨⟨Real.arccos c / Real.pi, ht0, ht1⟩, ?_⟩
    rw [eq_planePoint x]
    refine Prod.ext (funext fun _ => ?_) (Prod.ext (funext fun _ => ?_) rfl)
    · show Real.sin (Real.pi * (Real.arccos c / Real.pi)) / 8 = x.1 0
      rw [hmul, Real.sin_arccos, hsq, Real.sqrt_sq (by linarith)]
      ring
    · show 1 / 2 - Real.cos (Real.pi * (Real.arccos c / Real.pi)) / 8 = x.2.1 0
      rw [hmul, Real.cos_arccos hc1 hc2, hc]
      ring

/-- The boundary points of the unit interval, its two ends, are the points that the
parametrisation of the half circle sends to the hyperplane of `ℝ^∞`. -/
theorem isBoundaryPoint_iff_arcEmbedding (z : Set.Icc (0 : ℝ) 1) :
    (𝓡∂ 1).IsBoundaryPoint z ↔ extendZero 1 (arcEmbedding z).1 0 = 0 := by
  have hb : (𝓡∂ 1).IsBoundaryPoint z ↔ z ∈ (𝓡∂ 1).boundary (Set.Icc (0 : ℝ) 1) := Iff.rfl
  rw [hb, boundary_Icc, extendZero_one_zero]
  have hz0 := z.2.1
  have hz1 := z.2.2
  have key : Real.sin (Real.pi * z) / 8 = 0 ↔ (z : ℝ) = 0 ∨ (z : ℝ) = 1 := by
    constructor
    · intro h
      have hs : Real.sin (Real.pi * z) = 0 := by linarith
      rcases lt_or_ge (z : ℝ) 1 with hlt | hge
      · left
        have h1 : -Real.pi < Real.pi * z := by nlinarith [Real.pi_pos]
        have h2 : Real.pi * (z : ℝ) < Real.pi := by nlinarith [Real.pi_pos]
        have h3 := (Real.sin_eq_zero_iff_of_lt_of_lt h1 h2).1 hs
        exact (mul_eq_zero.1 h3).resolve_left Real.pi_ne_zero
      · exact Or.inr (le_antisymm hz1 hge)
    · rintro (h | h)
      · rw [h, mul_zero, Real.sin_zero, zero_div]
      · rw [h, mul_one, Real.sin_pi, zero_div]
  show z ∈ ({⊥, ⊤} : Set (Set.Icc (0 : ℝ) 1)) ↔ Real.sin (Real.pi * z) / 8 = 0
  rw [key]
  constructor
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (h | h)
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)

/-- At every point of the unit interval there is a basis of the tangent line, positive for the
standard orientation, whose vector the framing of the circle sends to the vector `1` of the
standard frame of the line: the point of the half circle, the image of the vector under the
differential of the parametrisation and the vector of the frame form a triple of the graph of
the half circle. -/
theorem exists_basis_mem_graph_halfCircle (z : Set.Icc (0 : ℝ) 1) :
    ∃ b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) ℝ (TangentSpace (𝓡∂ 1) z),
      b.orientation = (Manifold.Orientation.icc 0 1).toFun z ∧
      ∀ i, ((Total.toInf ((arcEmbedding z).1, (arcEmbedding z).2, ExtSimplex.vertex 0),
          (extendZero 1
            (mfderiv (𝓡∂ 1) 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 1 → ℝ)) arcEmbedding z (b i)).1,
            (mfderiv (𝓡∂ 1) 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 1 → ℝ)) arcEmbedding z (b i)).2)),
          (⟨PUnit.unit, EuclideanSpace.basisFun (Fin 1) ℝ
              (Fin.cast finrank_euclideanSpace_fin i)⟩ :
            TotalSpace (EuclideanSpace ℝ (Fin 1))
              (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))))) ∈
        PBordStrBdryGamma.halfCircle.1.2 0 := by
  let b₀ : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) ℝ (EuclideanSpace ℝ (Fin 1)) :=
    (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.reindex
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)).symm)
  have hb₀ : ∀ i, b₀ i 0 = 1 := fun i => by
    simp [b₀, Fin.fin_one_eq_zero]
  have hcard : Fintype.card (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) = 1 := by simp
  have hpi := Real.pi_ne_zero
  have hu : ∀ u : (Fin 1 → ℝ) × (Fin 1 → ℝ), u = (Real.pi)⁻¹ • arcVelocity z →
      ∀ i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1))),
      ((Total.toInf ((arcEmbedding z).1, (arcEmbedding z).2, ExtSimplex.vertex 0),
          (extendZero 1 u.1, u.2)),
        (⟨PUnit.unit, EuclideanSpace.basisFun (Fin 1) ℝ
            (Fin.cast finrank_euclideanSpace_fin i)⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin 1))
            (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))))) ∈
        PBordStrBdryGamma.halfCircle.1.2 0 := by
    rintro u rfl i
    have hsc := Real.sin_sq_add_cos_sq (Real.pi * z)
    have hinv : (Real.pi)⁻¹ * Real.pi = 1 := inv_mul_cancel₀ hpi
    refine ⟨mem_graph_circle (arcMap_mem_circleSet z) ?_ ?_ _, ?_⟩
    · show Real.sin (Real.pi * z) / 8 * ((Real.pi)⁻¹ * (Real.pi * Real.cos (Real.pi * z) / 8)) +
        (1 / 2 - Real.cos (Real.pi * z) / 8 - 1 / 2) *
          ((Real.pi)⁻¹ * (Real.pi * Real.sin (Real.pi * z) / 8)) = 0
      ring
    · show 64 * (Real.sin (Real.pi * z) / 8 *
          ((Real.pi)⁻¹ * (Real.pi * Real.sin (Real.pi * z) / 8)) -
        (1 / 2 - Real.cos (Real.pi * z) / 8 - 1 / 2) *
          ((Real.pi)⁻¹ * (Real.pi * Real.cos (Real.pi * z) / 8))) = 1
      linear_combination
        (Real.sin (Real.pi * z) ^ 2 + Real.cos (Real.pi * z) ^ 2) * hinv + hsc
    · show (0 : ℝ) ≤ extendZero 1 (arcEmbedding z).1 0
      rw [extendZero_one_zero]
      show 0 ≤ Real.sin (Real.pi * z) / 8
      have h := Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le z.2.1)
        (by nlinarith [Real.pi_pos, z.2.2] : Real.pi * (z : ℝ) ≤ Real.pi)
      positivity
  rcases lt_or_ge (z : ℝ) 1 with hz | hz
  · let b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) ℝ (EuclideanSpace ℝ (Fin 1)) :=
      b₀.unitsSMul fun _ => Units.mk0 (Real.pi)⁻¹ (inv_ne_zero hpi)
    refine ⟨b, ?_, fun i => ?_⟩
    · change b.orientation = (Manifold.Orientation.icc 0 1).toFun z
      have hicc : (Manifold.Orientation.icc 0 1).toFun z = Manifold.Orientation.line := if_pos hz
      rw [hicc, Basis.orientation_unitsSMul]
      have hpos : (0 : ℝ) < (((∏ _i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1))),
          Units.mk0 (Real.pi)⁻¹ (inv_ne_zero hpi))⁻¹ : ℝˣ) : ℝ) := by
        rw [Finset.prod_const, Finset.card_univ, hcard, pow_one, Units.val_inv_eq_inv_val,
          Units.val_mk0, inv_inv]
        exact Real.pi_pos
      rw [Module.Ray.units_smul_of_pos _ hpos]
      rfl
    · refine hu _ ((mfderiv_arcEmbedding_of_lt hz (b i)).trans ?_) i
      have hbi : b i 0 = (Real.pi)⁻¹ := by
        rw [show b i = Units.mk0 (Real.pi)⁻¹ (inv_ne_zero hpi) • b₀ i from
          Basis.unitsSMul_apply _, Units.smul_def, PiLp.smul_apply, smul_eq_mul, hb₀, mul_one,
          Units.val_mk0]
      rw [hbi]
  · let b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) ℝ (EuclideanSpace ℝ (Fin 1)) :=
      b₀.unitsSMul fun _ => Units.mk0 (-(Real.pi)⁻¹) (neg_ne_zero.2 (inv_ne_zero hpi))
    refine ⟨b, ?_, fun i => ?_⟩
    · change b.orientation = (Manifold.Orientation.icc 0 1).toFun z
      have hicc : (Manifold.Orientation.icc 0 1).toFun z = -Manifold.Orientation.line :=
        if_neg (not_lt.2 hz)
      rw [hicc, Basis.orientation_unitsSMul]
      have hneg : (((∏ _i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1))),
          Units.mk0 (-(Real.pi)⁻¹) (neg_ne_zero.2 (inv_ne_zero hpi)))⁻¹ : ℝˣ) : ℝ) < 0 := by
        rw [Finset.prod_const, Finset.card_univ, hcard, pow_one, Units.val_inv_eq_inv_val,
          Units.val_mk0, inv_neg, inv_inv]
        exact neg_lt_zero.2 Real.pi_pos
      rw [Module.Ray.units_smul_of_neg _ hneg]
      rfl
    · refine hu _ ((mfderiv_arcEmbedding_of_le hz (b i)).trans ?_) i
      have hbi : b i 0 = -(Real.pi)⁻¹ := by
        rw [show b i = Units.mk0 (-(Real.pi)⁻¹) (neg_ne_zero.2 (inv_ne_zero hpi)) • b₀ i from
          Basis.unitsSMul_apply _, Units.smul_def, PiLp.smul_apply, smul_eq_mul, hb₀, mul_one,
          Units.val_mk0]
      rw [hbi, neg_neg]

end HigherBord
