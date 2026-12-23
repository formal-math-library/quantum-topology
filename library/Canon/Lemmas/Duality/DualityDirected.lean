/-
Coboundaries on a subset are the cochains which vanish on its cycles; gluing of cochains along a
directed family of subsets.
-/
import Canon.Lemmas.Duality.CupPairing
import Canon.Lemmas.Duality.DirectedUnion
import Canon.Lemmas.Manifold.SphereFundamentalCycle

/-!
# Cochains on a directed union

Rational cohomology is dual to homology: a rational cochain is a coboundary on a subset `W` of a
space exactly when it vanishes on the cycles carried by `W`
(`AlgebraicTopology.linearCombination_eq_zero_of_mem_coboundariesOn`,
`AlgebraicTopology.mem_coboundariesOn_of_forall_linearCombination_eq_zero`).  For a family `S`
of open subsets directed by inclusion, the cycles of the union are carried by members, and
cochains on the members which take the same values on the cycles carried by smaller members are
glued to one cochain
(`AlgebraicTopology.exists_cochain_forall_linearCombination_eq_of_directedOn`).  These are the
inputs on cochains of the limit step of Poincaré duality in pairing form
(`AlgebraicTopology.Oriented.IsPoincareDualityOn.sUnion`).
-/

open CategoryTheory Opposite Set

universe u

noncomputable section

namespace AlgebraicTopology

section Cochains

variable {X : Type u} [TopologicalSpace X]

/-- The boundary of a boundary vanishes, in every degree. -/
theorem singularChainBoundary_comp_apply (j : ℕ) (c : singularChain X (j + 1)) :
    singularChainBoundary X j (singularChainBoundary X (j + 1) c) = 0 := by
  cases j with
  | zero => rfl
  | succ m => exact singularChainBoundary_singularChainBoundary m c

/-- A cochain which is a coboundary on `W` vanishes on the cycles carried by `W`. -/
theorem linearCombination_eq_zero_of_mem_coboundariesOn {W : Set X} {j : ℕ}
    {ψ : singularCochain X ℚ j} (hψ : ψ ∈ coboundariesOn W j) {z : singularChain X j}
    (hz : z ∈ singularChainsIn X W j) (hbz : singularChainBoundary X j z = 0) :
    Finsupp.linearCombination ℤ ψ z = 0 := by
  cases j with
  | zero => exact IsVanishingOn.linearCombination_eq_zero (mem_coboundariesOn_zero.1 hψ) hz
  | succ i =>
    obtain ⟨β, hβ⟩ := mem_coboundariesOn_succ.1 hψ
    have h1 := IsVanishingOn.linearCombination_eq_zero hβ hz
    rw [linearCombination_sub_cochain, linearCombination_singularCoboundary_eq, hbz, map_zero,
      sub_zero] at h1
    exact h1

/-- A rational cochain which vanishes on the cycles carried by `W` is a coboundary on `W`:
rational cohomology is dual to homology. -/
theorem mem_coboundariesOn_of_forall_linearCombination_eq_zero {W : Set X} {j : ℕ}
    {ψ : singularCochain X ℚ j}
    (h : ∀ z ∈ singularChainsIn X W j, singularChainBoundary X j z = 0 →
      Finsupp.linearCombination ℤ ψ z = 0) : ψ ∈ coboundariesOn W j := by
  cases j with
  | zero =>
    refine mem_coboundariesOn_zero.2 fun σ hσ => ?_
    have h1 := h (Finsupp.single σ 1) (single_mem_singularChainsIn_of_forall_mem σ hσ 1) rfl
    rwa [Finsupp.linearCombination_single, one_smul] at h1
  | succ i =>
    obtain ⟨β, hβ⟩ := exists_cochain_eq_coboundary_on ψ h
    exact mem_coboundariesOn_succ.2 ⟨β, fun σ hσ => by rw [Pi.sub_apply, hβ σ hσ, sub_self]⟩

/-- If two rational cochains take the same values on the cycles carried by `W`, their
coboundaries take the same values on the simplices lying in `W`. -/
theorem singularCoboundary_apply_eq_of_forall_linearCombination_eq {W : Set X} {j : ℕ}
    {ψ ψ' : singularCochain X ℚ j}
    (h : ∀ z ∈ singularChainsIn X W j, singularChainBoundary X j z = 0 →
      Finsupp.linearCombination ℤ ψ z = Finsupp.linearCombination ℤ ψ' z)
    (σ : (TopCat.toSSet.obj (TopCat.of X)).obj (op (SimplexCategory.mk (j + 1))))
    (hσ : ∀ t, SingularSimplex.toMap σ t ∈ W) :
    singularCoboundary ℚ X ℚ j ψ σ = singularCoboundary ℚ X ℚ j ψ' σ := by
  have hmem : Finsupp.single σ (1 : ℤ) ∈ singularChainsIn X W (j + 1) :=
    single_mem_singularChainsIn_of_forall_mem σ hσ 1
  have hb : singularChainBoundary X (j + 1) (Finsupp.single σ 1) ∈ singularChainsIn X W j :=
    singularChainBoundary_mem_singularChainsIn (n := j + 1) hmem
  have h1 := linearCombination_singularCoboundary_eq (R := ℚ) j ψ (Finsupp.single σ 1)
  rw [Finsupp.linearCombination_single, one_smul] at h1
  have h2 := linearCombination_singularCoboundary_eq (R := ℚ) j ψ' (Finsupp.single σ 1)
  rw [Finsupp.linearCombination_single, one_smul] at h2
  rw [h1, h2]
  exact h _ hb (singularChainBoundary_comp_apply j _)

/-- **Gluing cochains along a directed family.**  Let `S` be a non-empty directed family of open
sets and `Ψ W`, for `W` in `S`, rational cochains such that `Ψ W₁` and `Ψ W₂` take the same
values on the cycles carried by `W₁` whenever `W₁ ⊆ W₂`.  Then one cochain takes, for every `W`
in `S`, the same values as `Ψ W` on the cycles carried by `W`. -/
theorem exists_cochain_forall_linearCombination_eq_of_directedOn {S : Set (Set X)}
    (hne : S.Nonempty) (hdir : DirectedOn (· ⊆ ·) S) (hopen : ∀ W ∈ S, IsOpen W) {j : ℕ}
    (Ψ : Set X → singularCochain X ℚ j)
    (hΨ : ∀ W₁ ∈ S, ∀ W₂ ∈ S, W₁ ⊆ W₂ → ∀ z ∈ singularChainsIn X W₁ j,
      singularChainBoundary X j z = 0 →
      Finsupp.linearCombination ℤ (Ψ W₁) z = Finsupp.linearCombination ℤ (Ψ W₂) z) :
    ∃ ψ : singularCochain X ℚ j, ∀ W ∈ S, ∀ z ∈ singularChainsIn X W j,
      singularChainBoundary X j z = 0 →
      Finsupp.linearCombination ℤ ψ z = Finsupp.linearCombination ℤ (Ψ W) z := by
  -- the values on a cycle carried by two members agree
  have hcyc : ∀ W₁ ∈ S, ∀ W₂ ∈ S, ∀ z : singularChain X j, z ∈ singularChainsIn X W₁ j →
      z ∈ singularChainsIn X W₂ j → singularChainBoundary X j z = 0 →
      Finsupp.linearCombination ℤ (Ψ W₁) z = Finsupp.linearCombination ℤ (Ψ W₂) z := by
    intro W₁ h₁ W₂ h₂ z hz₁ hz₂ hbz
    obtain ⟨W₃, h₃, h₁₃, h₂₃⟩ := hdir W₁ h₁ W₂ h₂
    rw [hΨ W₁ h₁ W₃ h₃ h₁₃ z hz₁ hbz, hΨ W₂ h₂ W₃ h₃ h₂₃ z hz₂ hbz]
  -- the functional on the cycles carried by the union
  obtain ⟨N, hN⟩ : ∃ N : Submodule ℤ (singularChain X j), ∀ z : singularChain X j,
      z ∈ N ↔ z ∈ singularChainsIn X (⋃₀ S) j ∧ singularChainBoundary X j z = 0 :=
    ⟨singularChainsIn X (⋃₀ S) j ⊓ LinearMap.ker (singularChainBoundary X j), fun z => by
      rw [Submodule.mem_inf, LinearMap.mem_ker]⟩
  have hNmem : ∀ z : N, (z : singularChain X j) ∈ singularChainsIn X (⋃₀ S) j ∧
      singularChainBoundary X j (z : singularChain X j) = 0 := fun z => (hN z).mp z.2
  have hNex : ∀ z : N, ∃ W ∈ S, (z : singularChain X j) ∈ singularChainsIn X W j := fun z =>
    exists_mem_singularChainsIn_of_directedOn hne hdir hopen (hNmem z).1
  choose Wz hWzS hWz using hNex
  have hΛ : ∀ (z : N) (W : Set X), W ∈ S → (z : singularChain X j) ∈ singularChainsIn X W j →
      Finsupp.linearCombination ℤ (Ψ (Wz z)) (z : singularChain X j) =
        Finsupp.linearCombination ℤ (Ψ W) (z : singularChain X j) := fun z W hW hzW =>
    hcyc _ (hWzS z) W hW z (hWz z) hzW (hNmem z).2
  have hadd : ∀ z z' : N,
      Finsupp.linearCombination ℤ (Ψ (Wz (z + z'))) ((z + z' : N) : singularChain X j) =
        Finsupp.linearCombination ℤ (Ψ (Wz z)) (z : singularChain X j) +
          Finsupp.linearCombination ℤ (Ψ (Wz z')) (z' : singularChain X j) := by
    intro z z'
    obtain ⟨W, hW, h1, h2⟩ := hdir _ (hWzS z) _ (hWzS z')
    have hzW := singularChainsIn_mono h1 j (hWz z)
    have hz'W := singularChainsIn_mono h2 j (hWz z')
    have hzz' : ((z + z' : N) : singularChain X j) ∈ singularChainsIn X W j :=
      Submodule.add_mem _ hzW hz'W
    rw [hΛ (z + z') W hW hzz', hΛ z W hW hzW, hΛ z' W hW hz'W, Submodule.coe_add, map_add]
  obtain ⟨ψ, hψ⟩ := exists_cochain_linearCombination_eq N (AddMonoidHom.mk'
    (fun z : N => Finsupp.linearCombination ℤ (Ψ (Wz z)) (z : singularChain X j))
    hadd).toIntLinearMap
  refine ⟨ψ, fun W hW z hzW hbz => ?_⟩
  have hzN : z ∈ N := (hN z).mpr ⟨singularChainsIn_mono (subset_sUnion_of_mem hW) j hzW, hbz⟩
  exact (hψ ⟨z, hzN⟩).trans (hΛ ⟨z, hzN⟩ W hW hzW)

end Cochains

end AlgebraicTopology
