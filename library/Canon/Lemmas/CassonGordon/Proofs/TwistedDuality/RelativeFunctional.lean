/-
Relative cocycles from functionals on the cocycles of the inverse twist.
-/
import Canon.Bridge.Proofs.Manifold3.RelativeCapDuality
import Canon.Lemmas.Algebra.FreeSubmodule

/-!
# Relative cocycles from functionals on cocycles

Let capping with a chain `μ` whose boundary lies in `B` be acyclic on a compact Hausdorff space
with a twist `θ` over a principal ideal domain.  A functional on cochains that vanishes on the
coboundaries of the inverse twist is, on its cocycles, the value of a cocycle relative to `B` on
the cap product with `μ`, and a relative cocycle that vanishes on all cap products vanishes on
all relative cycles.

## Main results

* `Canon.EdgeTwist.exists_linearCombination_cap_eq`: the relative cocycle of a functional.
* `Canon.EdgeTwist.linearCombination_eq_zero_of_cap`: vanishing on relative cycles.
-/

noncomputable section

open Finsupp Set

namespace Canon.EdgeTwist

variable {X : Type} [TopologicalSpace X] {R : Type} [CommRing R] {n k j : ℕ} {B : Set X}
  (θ : EdgeTwist X R)

/-- A cochain that vanishes on the simplices in `B` vanishes on the chains in `B`. -/
private theorem linearCombination_eq_zero_of_mem {χ : SingularSimplex X j → R}
    (hχ : ∀ σ : SingularSimplex X j, range σ ⊆ B → χ σ = 0) {c : TwistedChains X R j}
    (hc : c ∈ twistedWithin R B j) : linearCombination R χ c = 0 := by
  rw [linearCombination_apply, Finsupp.sum]
  exact Finset.sum_eq_zero fun σ hσ => by rw [hχ σ (hc hσ), smul_zero]

variable [T2Space X] [CompactSpace X] {μ : TwistedChains X R (n + 1)}
  (hμ : (EdgeTwist.trivial X R).boundary n μ ∈ twistedWithin R B n)
  (hac : ((θ.comap (⟨Subtype.val, continuous_subtype_val⟩ : C((univ : Set X), X))).capTheory μ
    isOpen_univ hμ).IsAcyclicOn univ)
include hac

/-- A relative cocycle that vanishes on the cap products of all cocycles with the relative cycle
vanishes on all relative cycles. -/
theorem linearCombination_eq_zero_of_cap (h : k + (j + 1) = n + 1)
    {χ : SingularSimplex X (j + 1) → R}
    (hχB : ∀ σ : SingularSimplex X (j + 1), range σ ⊆ B → χ σ = 0)
    (hχ : θ.coboundary (j + 1) χ = 0)
    (h0 : ∀ φ : SingularSimplex X k → R, θ.inv.coboundary k φ = 0 →
      linearCombination R χ (θ.cap h φ μ) = 0)
    {z : TwistedChains X R (j + 1)} (hz : θ.boundary j z ∈ twistedWithin R B j) :
    linearCombination R χ z = 0 := by
  obtain ⟨φ, hφ, w, hw⟩ := θ.exists_twistedCap_sub_boundary_mem hμ hac h hz
  have := linearCombination_eq_zero_of_mem hχB hw
  rw [map_sub, map_sub, h0 φ hφ, θ.linearCombination_boundary, hχ, linearCombination_zero,
    LinearMap.zero_apply, zero_sub, sub_zero, neg_eq_zero] at this
  exact this

variable [IsDomain R] [IsPrincipalIdealRing R]

/-- **The relative cocycle of a functional**: a functional on cochains that vanishes on the
coboundaries of the inverse twist is, on its cocycles, the value of a relative cocycle on the cap
product with the relative cycle. -/
theorem exists_linearCombination_cap_eq (h : k + 1 + (j + 1) = n + 1)
    (N : (SingularSimplex X (k + 1) → R) →ₗ[R] R) (hN : ∀ g, N (θ.inv.coboundary k g) = 0) :
    ∃ χ : SingularSimplex X (j + 1) → R,
      (∀ σ : SingularSimplex X (j + 1), range σ ⊆ B → χ σ = 0) ∧ θ.coboundary (j + 1) χ = 0 ∧
      ∀ φ, θ.inv.coboundary (k + 1) φ = 0 → linearCombination R χ (θ.cap h φ μ) = N φ := by
  classical
  let Z : Submodule R (TwistedChains X R (j + 1)) := (twistedWithin R B j).comap (θ.boundary j)
  -- the value of the functional on the cocycle of a relative cycle
  have hwd : ∀ z φ φ', θ.inv.coboundary (k + 1) φ = 0 → θ.inv.coboundary (k + 1) φ' = 0 →
      (∃ w, θ.cap h φ μ - z - θ.boundary (j + 1) w ∈ twistedWithin R B (j + 1)) →
      (∃ w, θ.cap h φ' μ - z - θ.boundary (j + 1) w ∈ twistedWithin R B (j + 1)) →
      N φ = N φ' := by
    rintro z φ φ' hφ hφ' ⟨w, hw⟩ ⟨w', hw'⟩
    obtain ⟨g, hg⟩ := θ.exists_coboundary_eq_of_twistedCap hμ hac h (φ := φ - φ')
      (by rw [map_sub, hφ, hφ', sub_zero]) ⟨w - w', by
        convert sub_mem hw hw' using 1
        rw [map_sub, map_sub, LinearMap.sub_apply]
        abel⟩
    rw [← sub_eq_zero, ← map_sub, ← hg, hN]
  choose φ hφ w hw using fun z : Z => θ.exists_twistedCap_sub_boundary_mem hμ hac h z.2
  let f : Z →ₗ[R] R :=
    { toFun z := N (φ z)
      map_add' z z' := by
        rw [← map_add]
        refine hwd (z + z' : Z) _ _ (hφ _) (by rw [map_add, hφ, hφ, add_zero]) ⟨_, hw _⟩
          ⟨w z + w z', ?_⟩
        convert add_mem (hw z) (hw z') using 1
        rw [map_add, map_add, LinearMap.add_apply, Submodule.coe_add]
        abel
      map_smul' r z := by
        rw [RingHom.id_apply, ← map_smul]
        refine hwd (r • z : Z) _ _ (hφ _) (by rw [map_smul, hφ, smul_zero]) ⟨_, hw _⟩
          ⟨r • w z, ?_⟩
        convert Submodule.smul_mem _ r (hw z) using 1
        rw [map_smul, map_smul, LinearMap.smul_apply, Submodule.coe_smul, smul_sub, smul_sub] }
  have hf : ∀ (z : Z) φ', θ.inv.coboundary (k + 1) φ' = 0 →
      (∃ w, θ.cap h φ' μ - z - θ.boundary (j + 1) w ∈ twistedWithin R B (j + 1)) →
      f z = N φ' := fun z φ' hφ' h' => hwd z _ _ (hφ z) hφ' ⟨_, hw z⟩ h'
  -- its extension to all chains
  let π : TwistedChains X R j →ₗ[R] ({σ : SingularSimplex X j | ¬ range σ ⊆ B} →₀ R) :=
    lsubtypeDomain _
  have hπ : ∀ c, π c = 0 ↔ c ∈ twistedWithin R B j := fun c => by
    rw [lsubtypeDomain_apply, subtypeDomain_eq_zero_iff', twistedWithin, mem_supported']
    simp only [mem_ofPred_eq]
  obtain ⟨e, he⟩ := LinearMap.exists_comp_subtype_eq_of_free (π ∘ₗ θ.boundary j)
    (f ∘ₗ (LinearMap.ker (π ∘ₗ θ.boundary j)).subtype.codRestrict Z fun c => (hπ _).1 c.2)
  have he' : ∀ z : Z, e z = f z := fun z =>
    LinearMap.congr_fun he ⟨(z : TwistedChains X R (j + 1)), (hπ _).2 z.2⟩
  let χ : SingularSimplex X (j + 1) → R := fun σ => e (single σ 1)
  have hχ : linearCombination R χ = e := lhom_ext' fun σ => LinearMap.ext_ring (by simp [χ])
  refine ⟨χ, fun σ hσ => ?_, funext fun σ => ?_, fun φ' hφ' => ?_⟩
  · have hmem : single σ (1 : R) ∈ twistedWithin R B (j + 1) := single_mem_supported R 1 hσ
    rw [show χ σ = f ⟨_, θ.boundary_mem_within hmem⟩ from he' ⟨_, θ.boundary_mem_within hmem⟩,
      hf _ 0 (map_zero _) ⟨0, ?_⟩, map_zero]
    rw [map_zero, LinearMap.zero_apply, map_zero, zero_sub, sub_zero]
    exact neg_mem hmem
  · have hmem : θ.boundary j (θ.boundary (j + 1) (single σ 1)) ∈ twistedWithin R B j := by
      rw [boundary_boundary]
      exact zero_mem _
    change linearCombination R χ (θ.boundary (j + 1) (single σ 1)) = 0
    rw [hχ, he' ⟨_, hmem⟩, hf _ 0 (map_zero _) ⟨-single σ 1, ?_⟩, map_zero]
    rw [map_zero, LinearMap.zero_apply, map_neg, zero_sub, sub_neg_eq_add, neg_add_cancel]
    exact zero_mem _
  · have hmem : θ.boundary j (θ.cap h φ' μ) ∈ twistedWithin R B j := by
      obtain rfl : n = k + 1 + j := by omega
      rw [boundary_cap, hφ', map_zero, LinearMap.zero_apply, sub_zero]
      exact Submodule.smul_mem _ _ (θ.cap_mem_within _ _ hμ)
    rw [hχ, he' ⟨_, hmem⟩, hf _ φ' hφ' ⟨0, ?_⟩]
    rw [map_zero, sub_self, sub_zero]
    exact zero_mem _

end Canon.EdgeTwist

end
