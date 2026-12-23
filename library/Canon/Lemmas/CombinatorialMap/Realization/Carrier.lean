/-
Subcomplexes of a space glued from triangles.
-/
import Canon.Lemmas.CombinatorialMap.Realization.Basic

/-!
# Subcomplexes of a space glued from triangles

A set of corners spans a closed set, the points of the triangles whose coordinates vanish at the
other corners. A homeomorphism pushes a compact set that misses the span of the other corners into
a given neighbourhood of it.

## Main definitions and results

* `FlagSpace.carrier`: the span of a set of corners.
* `FlagSpace.exists_homeomorph_image_subset`: the push.
-/

open Set

variable {Φ : Type*} {σ : Fin 3 → Equiv.Perm Φ}

namespace FlagSpace

variable (σ) in
/-- The points of the triangles that vanish at the corners outside `P`. -/
def carrier (P : Φ → Fin 3 → Prop) : Set (FlagSpace σ) :=
  {p | ∃ x t, (∀ i, t.1 i ≠ 0 → P x i) ∧ mk σ x t = p}

theorem isClosed_carrier [Finite Φ] (P : Φ → Fin 3 → Prop) : IsClosed (carrier σ P) := by
  have h : carrier σ P =
      ⋃ x, mk σ x '' {t : stdSimplex ℝ (Fin 3) | ∀ i, t.1 i ≠ 0 → P x i} := by
    ext p
    simp [carrier]
  have : CompactSpace (stdSimplex ℝ (Fin 3)) :=
    isCompact_iff_compactSpace.1 (isCompact_stdSimplex ..)
  rw [h]
  refine isClosed_iUnion_of_finite fun x =>
    (IsClosed.isCompact ?_).image (continuous_mk x) |>.isClosed
  simp only [ne_eq, ← or_iff_not_imp_left, ofPred_forall]
  exact isClosed_iInter fun i => (isClosed_eq ((continuous_apply i).comp continuous_subtype_val)
    continuous_const).union isClosed_const

variable {P : Φ → Fin 3 → Prop}

theorem mk_mem_carrier (hP : ∀ i j, j ≠ i → ∀ x, P (σ i x) j ↔ P x j) {x : Φ}
    {t : stdSimplex ℝ (Fin 3)} : mk σ x t ∈ carrier σ P ↔ ∀ i, t.1 i ≠ 0 → P x i := by
  refine ⟨fun ⟨y, s, h, he⟩ => ?_, fun h => ⟨x, t, h, rfl⟩⟩
  obtain ⟨rfl, g, hg, rfl⟩ := mk_eq_mk.1 he
  exact (apply_eq_of_mem_changes (f := fun x => ∀ i, s.1 i ≠ 0 → P x i) (fun i hi x =>
    propext (forall₂_congr fun j hj => hP i j (fun h => hj (h ▸ hi)) x)) hg y).mpr h

open Classical in
theorem weight_mk (hP : ∀ i j, j ≠ i → ∀ x, P (σ i x) j ↔ P x j) (x : Φ)
    (t : stdSimplex ℝ (Fin 3)) :
    weight P hP (mk σ x t) = ∑ i, if P x i then t.1 i else 0 :=
  rfl

theorem weight_nonneg (hP : ∀ i j, j ≠ i → ∀ x, P (σ i x) j ↔ P x j) (p : FlagSpace σ) :
    0 ≤ weight P hP p := by
  classical
  obtain ⟨x, t, rfl⟩ := exists_mk p
  rw [weight_mk]
  refine Finset.sum_nonneg fun i _ => ?_
  split_ifs
  · exact t.2.1 i
  · exact le_rfl

/-- The weight of a set of corners vanishes only on the span of the others. -/
theorem weight_pos (hP : ∀ i j, j ≠ i → ∀ x, P (σ i x) j ↔ P x j) {p : FlagSpace σ}
    (hp : p ∉ carrier σ fun x i => ¬P x i) : 0 < weight P hP p := by
  classical
  obtain ⟨x, t, rfl⟩ := exists_mk p
  rw [mk_mem_carrier fun i j hj x => (hP i j hj x).not] at hp
  push Not at hp
  obtain ⟨i, hi, hPi⟩ := hp
  rw [weight_mk]
  refine Finset.sum_pos' (fun j _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩
  · split_ifs
    · exact t.2.1 j
    · exact le_rfl
  · rw [if_pos hPi]
    exact (t.2.1 i).lt_of_ne' hi

theorem weight_add (hP : ∀ i j, j ≠ i → ∀ x, P (σ i x) j ↔ P x j) (p : FlagSpace σ) :
    weight P hP p + weight (fun x i => ¬P x i) (fun i j hj x => (hP i j hj x).not) p = 1 := by
  classical
  obtain ⟨x, t, rfl⟩ := exists_mk p
  rw [weight_mk, weight_mk, ← Finset.sum_add_distrib, ← t.2.2]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : P x i <;> simp [h]

/-- A compact set that misses the span of the corners outside `P` is pushed by a homeomorphism
into a neighbourhood of the span of the corners in `P`. -/
theorem exists_homeomorph_image_subset [Finite Φ]
    (hP : ∀ i j, j ≠ i → ∀ x, P (σ i x) j ↔ P x j) {Q U : Set (FlagSpace σ)} (hQ : IsCompact Q)
    (hQP : Disjoint Q (carrier σ fun x i => ¬P x i)) (hU : IsOpen U) (hPU : carrier σ P ⊆ U) :
    ∃ ψ : FlagSpace σ ≃ₜ FlagSpace σ, ψ '' Q ⊆ U := by
  classical
  have hP' : ∀ i j, j ≠ i → ∀ x, ¬P (σ i x) j ↔ ¬P x j := fun i j hj x => (hP i j hj x).not
  -- the weight is bounded below on `Q` and bounded away from `1` off `U`
  obtain ⟨δ, hδ, hQδ⟩ : ∃ δ > 0, ∀ p ∈ Q, δ ≤ weight P hP p := by
    obtain rfl | hne := Q.eq_empty_or_nonempty
    · exact ⟨1, one_pos, fun p hp => hp.elim⟩
    · obtain ⟨q, hq, hmin⟩ := hQ.exists_isMinOn hne (continuous_weight hP).continuousOn
      exact ⟨_, weight_pos hP (disjoint_left.1 hQP hq), fun p hp => hmin hp⟩
  obtain ⟨ε, hε, hUε⟩ : ∃ ε > 0, ∀ p ∉ U, ε ≤ weight (fun x i => ¬P x i) hP' p := by
    obtain h | hne := Uᶜ.eq_empty_or_nonempty
    · exact ⟨1, one_pos, fun p hp => (h ▸ hp : p ∈ (∅ : Set _)).elim⟩
    · obtain ⟨q, hq, hmin⟩ :=
        hU.isClosed_compl.isCompact.exists_isMinOn hne
          (continuous_weight (K := fun x i => ¬P x i) hP').continuousOn
      refine ⟨_, weight_pos hP' fun h => hq (hPU ?_), fun p hp => hmin hp⟩
      simpa only [not_not] using h
  -- a large weight on the corners in `P`
  set c := 1 / (δ * ε) with hc
  have hc0 : 0 < c := by positivity
  refine ⟨rescale (fun x i => if P x i then c else 1)
    (fun x i => by split_ifs; exacts [hc0, one_pos]) fun i j hj x => by simp only [hP i j hj x], ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  by_contra hpU
  have h1 := hUε _ hpU
  have h2 := hQδ p hp
  have h3 := weight_add hP p
  obtain ⟨x, t, rfl⟩ := exists_mk p
  set W := weight P hP (mk σ x t) with hW
  set W' := weight (fun x i => ¬P x i) hP' (mk σ x t) with hW'
  have h4 : ∑ i, (if P x i then c else 1) * t.1 i = c * W + W' := by
    rw [hW, hW', weight_mk, weight_mk, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : P x i <;> simp [h]
  have h5 : weight (fun x i => ¬P x i) hP' (rescale (fun x i => if P x i then c else 1)
      (fun x i => by split_ifs; exacts [hc0, one_pos]) (fun i j hj x => by simp only [hP i j hj x])
      (mk σ x t)) = W' / ∑ i, (if P x i then c else 1) * t.1 i := by
    rw [rescale_mk, weight_mk, hW', weight_mk, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : P x i <;> simp [h, rescaleCoord, div_eq_mul_inv]
  have h6 : 0 ≤ W' := weight_nonneg hP' _
  have h7 : c * (δ * ε) = 1 := by rw [hc]; field_simp
  have h8 : c * δ ≤ c * W := mul_le_mul_of_nonneg_left h2 hc0.le
  rw [h5, h4, le_div_iff₀ (by linarith [mul_pos hc0 hδ])] at h1
  nlinarith [mul_le_mul_of_nonneg_left h8 hε.le, mul_nonneg hε.le h6]

end FlagSpace
