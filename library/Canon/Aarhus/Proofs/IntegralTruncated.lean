import Canon.Aarhus.Proofs.ClosedValue
import Canon.Lemmas.Jacobi.ProductLaws

/-!
# The formal Gaussian integral in the truncated algebras

The pairing with dual struts of a diagram without strut components has as many trivalent vertices
as the diagram, and such a diagram of degree `d` with `2 j` trivalent vertices has `d ≤ 4 j`. So
the formal Gaussian integral converges, and its terms of degree at most `n` give, in the algebra
modulo the graphs of degree greater than `n`, the sum of the pairings of the terms of the
perturbation.

## Main results

* `Jacobi.vertexProj_strutPairing_eq_zero`: the bound on the degree.
* `Jacobi.gaussianIntegralConverges_of_isGaussian`: convergence.
* `Jacobi.mk_sum_component_gaussianIntegral`: the integral in the truncated algebra.
* `Jacobi.sum_closedValue_eq_integral`: the main proposition with the formal Gaussian integral.
-/

noncomputable section

namespace Jacobi

open TangleSpace TangleDiagram

variable {K : Type} [Field K] [CharZero K] {k : ℕ}

/-- The pairing of a diagram with dual struts has as many trivalent vertices as the diagram. -/
theorem strutPairing_of_mem (A : Matrix (Colour k) (Colour k) K) (D : TangleDiagram (Colour k)) :
    strutPairing A (TangleSpace.of K (colourKinds k) D) ∈
      Space.trivalentPart K Empty (Fintype.card D.V) := by
  rw [strutPairing, TangleSpace.lift_of, glueThroughStruts, LinearMap.smul_apply,
    LinearMap.sum_apply]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun e _ => ?_)
  rw [LinearMap.smul_apply, LinearMap.comp_apply]
  refine Submodule.smul_mem _ _ ?_
  rw [Space.relabelLegs_cls, joinEnds, LinearMap.comp_apply, Space.contract_cls, map_smul,
    Space.relabelLegs_cls]
  exact Submodule.smul_mem _ _ (Space.cls_mem_trivalentPart K _)

/-- The pairing of a diagram with an odd number of legs is zero. -/
theorem strutPairing_of_eq_zero (A : Matrix (Colour k) (Colour k) K)
    (D : TangleDiagram (Colour k)) (h : ¬ 2 ∣ Fintype.card D.L) :
    strutPairing A (TangleSpace.of K (colourKinds k) D) = 0 := by
  rw [strutPairing, TangleSpace.lift_of, glueThroughStruts, LinearMap.smul_apply,
    LinearMap.sum_apply, Finset.sum_eq_zero fun e _ => absurd (Fintype.card_congr e) ?_, smul_zero]
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  omega

/-- A diagram without edges between legs has at most three legs for every trivalent vertex. -/
theorem card_legs_le {V L : Type} [Fintype V] [Fintype L] (D : Diagram V L)
    (h : D.LegsOnVertices) : Fintype.card L ≤ 3 * Fintype.card V := by
  choose f hf using h
  refine (Fintype.card_le_of_injective f fun l l' hl => ?_).trans_eq
    (by rw [Fintype.card_prod, Fintype.card_fin, mul_comm])
  have h' : D.pair (Sum.inr l) = D.pair (Sum.inr l') := by rw [hf, hf, hl]
  exact Sum.inr.inj (D.pair.injective h')

variable (K) in
/-- The term of degree `d` of a combination of coloured open diagrams. -/
def colouredDegreeTerm (d : ℕ) :
    TangleSpace K (colourKinds k) →ₗ[K] TangleSpace K (colourKinds k) :=
  TangleSpace.lift
    (fun D => if D.degree = d then TangleSpace.of K (colourKinds k) D else 0)
    (fun D E h => by
      have hdeg : E.degree = D.degree := by
        obtain ⟨f, g, -, -⟩ := h
        rw [TangleDiagram.degree, TangleDiagram.degree, Fintype.card_congr f, Fintype.card_congr g]
      rw [hdeg]
      split_ifs
      · exact of_iso h
      · rfl)
    (fun D v i j hij => by
      change (if D.degree = d then _ else 0) = -(if D.degree = d then _ else 0)
      split_ifs
      · exact of_swapSlots D v hij
      · exact neg_zero.symm)
    (fun D v w hD hvw => by
      change (if D.degree = d then _ else 0) =
        (if D.degree = d then _ else 0) + (if D.degree = d then _ else 0)
      split_ifs
      · exact of_ihx D hD hvw
      · exact (add_zero 0).symm)
    (fun _ s _ _ _ _ _ hs _ => by
      rcases hs with hs | hs <;> exact absurd hs (by simp [colourKinds]))
    (fun _ s _ hs _ => absurd hs (by simp [colourKinds]))

/-- A combination of degree `d` of diagrams without strut components: the pairing with dual
struts has parts with `i` trivalent vertices only for even `i` with `d ≤ 2 i`. -/
theorem vertexProj_strutPairing_eq_zero (A : Matrix (Colour k) (Colour k) K) {d i : ℕ}
    (hi : ¬ (2 ∣ i ∧ d ≤ 2 * i)) {x : TangleSpace K (colourKinds k)}
    (hd : x ∈ TangleSpace.degreePart K (colourKinds k) d) (hs : x ∈ strutFreePart K k) :
    Space.vertexProj K Empty i (strutPairing A x) = 0 := by
  have hx : colouredDegreeTerm K d x = x := by
    refine Submodule.span_induction ?_ (map_zero _) (fun a b _ _ ha hb => by rw [map_add, ha, hb])
      (fun r a _ ha => by rw [map_smul, ha]) hd
    rintro _ ⟨D, hD, rfl⟩
    rw [colouredDegreeTerm, TangleSpace.lift_of, if_pos hD]
  rw [← hx]
  clear hx hd
  induction hs using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨D, hD, rfl⟩ := hz
    rw [colouredDegreeTerm, TangleSpace.lift_of]
    split_ifs with hdeg
    · by_cases hL : 2 ∣ Fintype.card D.L
      · refine Space.vertexProj_of_mem_ne K (fun hV => hi ?_) (strutPairing_of_mem A D)
        have h2 := D.two_dvd_card
        have hle := card_legs_le D.graph hD
        rw [TangleDiagram.degree] at hdeg
        omega
      · rw [strutPairing_of_eq_zero A D hL, map_zero]
    · rw [map_zero, map_zero]
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, map_add, map_add, ha, hb, add_zero]
  | smul r a _ ha => rw [map_smul, map_smul, map_smul, ha, smul_zero]

variable {Λ : Matrix (Colour k) (Colour k) K}
  {G : GradedCompletion (TangleSpace.degreePart K (colourKinds k))}

/-- **Convergence.** The formal Gaussian integral of a non-degenerate Gaussian converges. -/
theorem gaussianIntegralConverges_of_isGaussian (hG : IsGaussian Λ G) (hΛ : IsUnit Λ.det) :
    GaussianIntegralConverges Λ G := by
  refine ⟨hG, hΛ, fun n => ⟨4 * n + 1, fun d hd => ?_⟩⟩
  set y := strutPairing Λ⁻¹ (GradedCompletion.component _ d (gaussianPerturbation Λ G))
  have hy : ∀ i, ¬ (2 ∣ i ∧ d ≤ 2 * i) → Space.vertexProj K Empty i y = 0 := fun i hi =>
    vertexProj_strutPairing_eq_zero _ hi (GradedCompletion.component_mem _ _) (hG.2 d)
  have hzero : y ∈ Submodule.span K
      {z | ∃ m, 2 * n < m ∧ ∃ D : Diagram (Fin m) Empty, z = Space.of K m D} := by
    have h := Space.sub_sum_vertexProj_mem K (2 * n) y
    rwa [Finset.sum_eq_zero fun i hi => hy i (by
      have := Finset.mem_range.1 hi
      omega), sub_zero] at h
  refine Submodule.span_le.2 ?_ hzero
  rintro _ ⟨m, hm, D, rfl⟩
  have h2 : 2 ∣ m := by
    have h := Equiv.Perm.two_dvd_card_support (σ := D.pair) (by ext x; simp [sq])
    have hs : D.pair.support = Finset.univ := by
      ext x
      simpa using D.pair_ne x
    rw [hs, Finset.card_univ] at h
    simp [Fintype.card_sum, Fintype.card_prod] at h
    omega
  obtain ⟨j, rfl⟩ := h2
  exact Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem (by omega)
    (Space.of_mem_trivalentPart K _ D))

/-- **The integral in the truncated algebra.** The terms up to degree `n` of the formal Gaussian
integral of a Gaussian are, modulo the graphs of degree greater than `n`, the pairings of the
terms of its perturbation, over any range beyond degree `4 n`. -/
theorem mk_sum_component_gaussianIntegral (hG : IsGaussian Λ G) {n N : ℕ} (hN : 4 * n + 1 ≤ N) :
    Space.Truncated.mk K n (∑ j ∈ Finset.range (n + 1),
        GradedCompletion.component _ j (gaussianIntegral Λ G)) =
      ∑ d ∈ Finset.range N, Space.Truncated.mk K n
        (strutPairing Λ⁻¹ (GradedCompletion.component _ d (gaussianPerturbation Λ G))) := by
  set P := fun d => GradedCompletion.component _ d (gaussianPerturbation Λ G)
  have hP : ∀ {d i}, ¬ (2 ∣ i ∧ d ≤ 2 * i) →
      Space.vertexProj K Empty i (strutPairing Λ⁻¹ (P d)) = 0 := fun hi =>
    vertexProj_strutPairing_eq_zero _ hi (GradedCompletion.component_mem _ _) (hG.2 _)
  have hcomp : ∀ j, GradedCompletion.component _ j (gaussianIntegral Λ G) =
      Space.vertexProj K Empty (2 * j) (∑ d ∈ Finset.range (4 * j + 1), strutPairing Λ⁻¹ (P d)) :=
    fun j => PowerSeries.coeff_mk j fun n => Space.vertexProj K Empty (2 * n)
      (∑ d ∈ Finset.range (4 * n + 1), strutPairing Λ⁻¹ (P d))
  rw [← map_sum, ← sub_eq_zero, ← map_sub, Space.Truncated.mk_eq_zero_iff]
  intro i hi
  rw [map_sub, map_sum, map_sum, sub_eq_zero]
  by_cases h2 : 2 ∣ i
  · obtain ⟨m, rfl⟩ := h2
    rw [Finset.sum_eq_single m]
    · rw [hcomp, Space.vertexProj_of_mem K _ (Space.vertexProj_mem K _ _), map_sum]
      refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun d _ hd => hP ?_
      rw [Finset.mem_range, not_lt] at hd
      omega
    · intro j _ hj
      exact Space.vertexProj_of_mem_ne K (by omega)
        (GradedCompletion.component_mem (𝒜 := Space.degreePart K) j _)
    · intro hm
      exact absurd (Finset.mem_range.2 (by omega)) hm
  · rw [Finset.sum_eq_zero fun j _ => ?_, Finset.sum_eq_zero fun d _ => hP fun h => h2 h.1]
    exact Space.vertexProj_of_mem_ne K (fun h => h2 ⟨j, h.symm⟩)
      (GradedCompletion.component_mem (𝒜 := Space.degreePart K) j _)

/-- **Main proposition.** For a Gaussian with matrix `Λ` the classes of `j_n` of the symmetrised
terms of degree at most `n (k + 1)` add up to `det(-Λ)^n` times the class of the formal Gaussian
integral. -/
theorem sum_closedValue_eq_integral (hG : IsGaussian Λ G) (hdet : IsUnit Λ.det) (n : ℕ) :
    ∑ d ∈ Finset.range (n * (k + 1) + 1),
        closedValue K k n (GradedCompletion.component _ d G) =
      (-Λ).det ^ n • Space.Truncated.mk K n (∑ j ∈ Finset.range (n + 1),
        GradedCompletion.component _ j (gaussianIntegral Λ G)) := by
  rw [mk_sum_component_gaussianIntegral hG (Nat.le_add_left _ (n * (k + 1))),
    ← sum_closedValue_eq hG hdet (by omega)]
  refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun d _ hd => ?_
  rw [Finset.mem_range, not_lt] at hd
  exact closedValue_eq_zero (by omega) (GradedCompletion.component_mem _ _)

end Jacobi

end
