/-
The algebra of squares of rational classes and of definite four-manifolds.
-/
import Canon.FloerAnalysis.SpinCFour
import Canon.Lemmas.Manifold.SignatureExistsUnique
import Canon.Lemmas.Manifold.SignatureNeg
import Canon.Lemmas.SingularCohomology.Relative

/-!
# Squares of rational classes

The value of the cup square of a relative rational cocycle on a chain with boundary in the
boundary is read in the real numbers, where it is known to depend only on the class.  This gives
the sign of the square in a definite manifold, its scaling and its change with the orientation.

## Main results

* `FloerAnalysis.IsCupSquare.neg_orientation`, `FloerAnalysis.IsCupSquare.smul`.
* `FloerAnalysis.cupValue_eq_zero_of_mem_coboundaries`: a relative cocycle that bounds in the
  whole space has square zero.
* `FloerAnalysis.cupValue_eq_of_map_eq`, `FloerAnalysis.IsCupSquare.eq_cupValue`: the square does
  not depend on the relative lift.
* `FloerAnalysis.AlmostComplexPair.Homologous.symm`: being homologous is symmetric.
-/

open scoped Manifold ContDiff
open Module AlgebraicTopology CategoryTheory Simplicial Opposite

noncomputable section

namespace FloerAnalysis

section Value

variable {X : Type} [TopologicalSpace X] {S : Set X}

/-- The value of the cup square of a rational two-cochain on a chain of degree four. -/
abbrev cupValue (φ : singularCochain X ℚ 2) (z : singularChain X (2 + 2)) : ℚ :=
  Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℚ ℚ) 2 2 φ φ) z

/-- A rational cochain read with values in the real numbers. -/
abbrev realCochain {n : ℕ} (φ : singularCochain X ℚ n) : singularCochain X ℝ n :=
  fun σ => (φ σ : ℝ)

/-- Reading a cochain in the real numbers commutes with the coboundary. -/
theorem realCochain_singularCoboundary {n : ℕ} (φ : singularCochain X ℚ n) :
    realCochain (singularCoboundary ℚ X ℚ n φ) = singularCoboundary ℝ X ℝ n (realCochain φ) := by
  funext σ
  simp only [realCochain, singularCoboundary_apply_eq_sum, zsmul_eq_mul]
  push_cast
  rfl

/-- A relative rational cocycle is a relative real cocycle. -/
theorem realCochain_mem_relativeCocycles {n : ℕ} {φ : singularCochain X ℚ n}
    (hφ : φ ∈ relativeCocycles ℚ X ℚ S n) :
    realCochain φ ∈ relativeCocycles ℝ X ℝ S n := by
  refine ⟨mem_relativeCochains_iff_forall.2 fun σ hσ => ?_, ?_⟩
  · simp [realCochain, mem_relativeCochains_iff_forall.1 hφ.1 σ hσ]
  · show singularCoboundary ℝ X ℝ n (realCochain φ) = 0
    rw [← realCochain_singularCoboundary, show singularCoboundary ℚ X ℚ n φ = 0 from hφ.2]
    funext σ
    simp [realCochain]

/-- The square of a rational cochain is the square of the same cochain read in the reals. -/
theorem cast_cupValue (φ : singularCochain X ℚ 2) (z : singularChain X (2 + 2)) :
    (cupValue φ z : ℝ) =
      Finsupp.linearCombination ℤ
        (cochainCup (LinearMap.mul ℝ ℝ) 2 2 (realCochain φ) (realCochain φ)) z := by
  simp only [cupValue, Finsupp.linearCombination_apply, Finsupp.sum, zsmul_eq_mul]
  push_cast
  simp [cochainCup, realCochain]

/-- A relative rational cocycle that is the coboundary of some cochain of the space has square
zero on a chain with boundary in the subspace. -/
theorem cupValue_eq_zero_of_mem_coboundaries {z : singularChain X (2 + 2)}
    (hz : singularChainBoundary X (2 + 2) z ∈ singularChainsIn X S (2 + 2 - 1))
    {φ : singularCochain X ℚ 2} (hφ : φ ∈ relativeCocycles ℚ X ℚ S 2)
    (hcob : φ ∈ singularCoboundariesB ℚ X ℚ 2) : cupValue φ z = 0 := by
  obtain ⟨χ, rfl⟩ := mem_singularCoboundaries_succ.1 hcob
  have key := Manifold.IntersectionForm.linearCombination_cochainCupAux_coboundary_left
    (N := 1 + 1 + (1 + 1)) (by omega) hz (realCochain χ)
    (realCochain_mem_relativeCocycles hφ).2 fun σ hσ => by
      rw [cochainCupAux_apply,
        Manifold.IntersectionForm.apply_eq_zero_of_mem_relativeCochains
          (realCochain_mem_relativeCocycles hφ).1 _ fun s => by
            rw [Manifold.IntersectionForm.toMap_map]
            exact hσ _,
        map_zero]
  rw [← realCochain_singularCoboundary] at key
  have := cast_cupValue (singularCoboundary ℚ X ℚ 1 χ) z
  exact_mod_cast this.trans key

/-- The values of the cup product of two rational cochains, read in the real numbers. -/
theorem cast_linearCombination_cochainCup (φ ψ : singularCochain X ℚ 2)
    (z : singularChain X (2 + 2)) :
    ((Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℚ ℚ) 2 2 φ ψ) z : ℚ) : ℝ) =
      Finsupp.linearCombination ℤ
        (cochainCup (LinearMap.mul ℝ ℝ) 2 2 (realCochain φ) (realCochain ψ)) z := by
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, zsmul_eq_mul]
  push_cast
  simp [cochainCup, realCochain]

/-- Two relative cocycles that are cohomologous in the whole space have the same square. -/
theorem cupValue_eq_of_sub_mem {z : singularChain X (2 + 2)}
    (hz : singularChainBoundary X (2 + 2) z ∈ singularChainsIn X S (2 + 2 - 1))
    {φ ψ : singularCochain X ℚ 2} (hφ : φ ∈ relativeCocycles ℚ X ℚ S 2)
    (hψ : ψ ∈ relativeCocycles ℚ X ℚ S 2) (hcob : φ - ψ ∈ singularCoboundariesB ℚ X ℚ 2) :
    cupValue φ z = cupValue ψ z := by
  obtain ⟨χ, hχ⟩ := mem_singularCoboundaries_succ.1 hcob
  have hd : φ = singularCoboundary ℚ X ℚ 1 χ + ψ := by rw [hχ, sub_add_cancel]
  have h0 := cupValue_eq_zero_of_mem_coboundaries hz (Submodule.sub_mem _ hφ hψ) hcob
  have hl := Manifold.IntersectionForm.linearCombination_cochainCupAux_coboundary_left
    (N := 1 + 1 + (1 + 1)) (by omega) hz (realCochain χ)
    (realCochain_mem_relativeCocycles hψ).2 fun σ hσ => by
      rw [cochainCupAux_apply,
        Manifold.IntersectionForm.apply_eq_zero_of_mem_relativeCochains
          (realCochain_mem_relativeCocycles hψ).1 _ fun s => by
            rw [Manifold.IntersectionForm.toMap_map]
            exact hσ _,
        map_zero]
  have hr := Manifold.IntersectionForm.linearCombination_cochainCupAux_coboundary_right
    (N := 1 + 1 + (1 + 1)) (by omega) hz (realCochain χ)
    (realCochain_mem_relativeCocycles hψ).2 fun σ hσ => by
      rw [cochainCupAux_apply,
        Manifold.IntersectionForm.apply_eq_zero_of_mem_relativeCochains
          (realCochain_mem_relativeCocycles hψ).1 _ fun s => by
            rw [Manifold.IntersectionForm.toMap_map]
            exact hσ _,
        map_zero, LinearMap.zero_apply]
  rw [← realCochain_singularCoboundary] at hl hr
  have hl' : Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℚ ℚ) 2 2
      (singularCoboundary ℚ X ℚ 1 χ) ψ) z = 0 := by
    exact_mod_cast (cast_linearCombination_cochainCup _ ψ z).trans hl
  have hr' : Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℚ ℚ) 2 2 ψ
      (singularCoboundary ℚ X ℚ 1 χ)) z = 0 := by
    exact_mod_cast (cast_linearCombination_cochainCup ψ _ z).trans hr
  rw [hχ] at hl' hr'
  have key : cupValue φ z = cupValue (φ - ψ) z + cupValue ψ z := by
    have e : φ = (φ - ψ) + ψ := (sub_add_cancel φ ψ).symm
    conv_lhs => rw [e]
    simp only [cupValue, map_add, LinearMap.add_apply, Finsupp.linearCombination_apply,
      Finsupp.sum, Pi.add_apply, smul_add, Finset.sum_add_distrib] at hl' hr' ⊢
    rw [hl', hr']
    ring
  rw [key, h0, zero_add]

/-- Two relative cocycles with one image in the cohomology of the space have the same square. -/
theorem cupValue_eq_of_map_eq {z : singularChain X (2 + 2)}
    (hz : singularChainBoundary X (2 + 2) z ∈ singularChainsIn X S (2 + 2 - 1))
    {φ ψ : relativeCocycles ℚ X ℚ S 2}
    (h : relativeCohomology.map ℚ ℚ 2 (ContinuousMap.id X) (Set.mapsTo_empty _ S)
        (Submodule.Quotient.mk φ) =
      relativeCohomology.map ℚ ℚ 2 (ContinuousMap.id X) (Set.mapsTo_empty _ S)
        (Submodule.Quotient.mk ψ)) :
    cupValue φ.1 z = cupValue ψ.1 z := by
  refine cupValue_eq_of_sub_mem hz φ.2 ψ.2 ?_
  have h' := (Submodule.Quotient.eq _).1 h
  obtain ⟨χ, -, hχ⟩ := h'
  refine mem_singularCoboundaries_succ.2 ⟨χ, hχ.trans (funext fun σ => ?_)⟩
  simp [relativeCocycleMap]
  rfl

/-- Scaling the cochain scales its square by the square of the factor. -/
theorem cupValue_smul (r : ℚ) (φ : singularCochain X ℚ 2) (z : singularChain X (2 + 2)) :
    cupValue (r • φ) z = r ^ 2 * cupValue φ z := by
  simp only [cupValue, map_smul, LinearMap.smul_apply, smul_smul, Finsupp.linearCombination_apply,
    Finsupp.sum, Pi.smul_apply, smul_eq_mul, zsmul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun σ _ => by ring

end Value

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {oX : Manifold.Orientation (𝓡∂ 4) X}
  {c : relativeCohomology ℚ X ℚ (∅ : Set X) 2} {q : ℚ}

/-- Reversing the orientation changes the sign of a square. -/
theorem IsCupSquare.neg_orientation (h : IsCupSquare oX c q) : IsCupSquare (-oX) c (-q) := by
  obtain ⟨z, φ, hz, hc, rfl⟩ := h
  exact ⟨-z, φ, hz.neg_orientation, hc, (map_neg _ _).symm⟩

/-- A square for the reversed orientation is minus a square. -/
theorem isCupSquare_neg_orientation_iff : IsCupSquare (-oX) c q ↔ IsCupSquare oX c (-q) := by
  refine ⟨fun h => ?_, fun h => by simpa using h.neg_orientation⟩
  simpa only [Manifold.Orientation.neg_neg] using h.neg_orientation

/-- The square of a multiple is the square times the square of the factor. -/
theorem IsCupSquare.smul (h : IsCupSquare oX c q) (r : ℚ) :
    IsCupSquare oX (r • c) (r ^ 2 * q) := by
  obtain ⟨z, φ, hz, hc, rfl⟩ := h
  refine ⟨z, r • φ, hz, ?_, (cupValue_smul r φ.1 z).symm⟩
  rw [Submodule.Quotient.mk_smul, map_smul, hc]

/-- Every relative lift of the class has, on one fundamental cycle, the square. -/
theorem IsCupSquare.eq_cupValue (h : IsCupSquare oX c q) :
    ∃ z : singularChain X (2 + 2), Manifold.IsFundamentalCycle oX z ∧
      ∀ φ : relativeCocycles ℚ X ℚ ((𝓡∂ 4).boundary X) 2,
        relativeCohomology.map ℚ ℚ 2 (ContinuousMap.id X) (Set.mapsTo_empty _ _)
            (Submodule.Quotient.mk φ) = c → cupValue φ.1 z = q := by
  obtain ⟨z, ψ, hz, hc, rfl⟩ := h
  exact ⟨z, hz, fun φ hφ => cupValue_eq_of_map_eq hz.2.1 (hφ.trans hc.symm)⟩

/-- With a fundamental cycle the class zero has square zero. -/
theorem isCupSquare_zero_of_isFundamentalCycle {z : singularChain X (2 + 2)}
    (hz : Manifold.IsFundamentalCycle oX z) : IsCupSquare oX 0 0 :=
  ⟨z, 0, hz, map_zero _, by simp⟩

/-- In a negative definite manifold, with squares taken on any one of its fundamental cycles that
witnesses it, every class other than zero has a negative square. -/
theorem IsNegativeDefinite.exists_forall_cupValue_neg (h : IsNegativeDefinite oX) :
    ∃ z : singularChain X (2 + 2), Manifold.IsFundamentalCycle oX z ∧
      ∀ φ : relativeCocycles ℚ X ℚ ((𝓡∂ 4).boundary X) 2,
        relativeCohomology.map ℚ ℚ 2 (ContinuousMap.id X) (Set.mapsTo_empty _ _)
            (Submodule.Quotient.mk φ) ≠ 0 → cupValue φ.1 z < 0 := by
  obtain ⟨⟨z, hz⟩, hneg⟩ := h
  exact ⟨z, hz, fun φ hφ => hneg (Submodule.Quotient.mk φ) (fun h0 => hφ (by rw [h0, map_zero]))
    _ ⟨z, φ, hz, rfl, rfl⟩⟩

/-- Being homologous is symmetric: run the isotopy backwards. -/
theorem AlmostComplexPair.Homologous.symm {S S' : AlmostComplexPair oX} (h : S.Homologous S') :
    S'.Homologous S := by
  obtain ⟨C, H, hC, hP, ⟨hcont, hpt⟩, hH⟩ := h
  refine ⟨C, fun t => H (1 - t), hC, by rwa [Set.union_comm], ⟨?_, fun t ht => ?_⟩,
    fun x hx => ⟨by simpa using (hH x hx).2, by simpa using (hH x hx).1⟩⟩
  · refine hcont.comp (f := fun p : ℝ × TangentBundle (𝓡∂ 4) X => (1 - p.1, p.2))
      (by fun_prop) fun p hp => ⟨⟨?_, ?_⟩, hp.2⟩
    · linarith [hp.1.2]
    · linarith [hp.1.1]
  · exact hpt (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-- A pair without punctures is homologous to itself. -/
theorem AlmostComplexPair.homologous_self {S : AlmostComplexPair oX} (hS : S.punctures = ∅) :
    S.Homologous S := by
  refine ⟨∅, fun _ => S.J, ⟨0, 0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0, fun i => i.elim0, Topology.IsEmbedding.of_subsingleton _, ?_⟩, by simp [hS], ?_,
    fun x _ => ⟨rfl, rfl⟩⟩
  · exact (Set.range_eq_empty _).symm
  · simpa [hS] using S.isAlmostComplex

end FloerAnalysis
