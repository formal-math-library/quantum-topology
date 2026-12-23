/-
The terms of the Walker–Wang Hamiltonian in a pair of excitations of simple type.
-/
import Canon.HigherFusion.WalkerWang.Excitation
import Canon.Lemmas.HigherFusion.WalkerWang.TermBounds

/-!
# Elementary pairs break no term away from their boxes

Two particles of simple type are two excitations: away from the two boxes the state looks like the
ground state beneath it, so every term based there keeps its value one. A state that breaks a term
further than the scale from both boxes is no elementary pair, however simple it is at the boxes.

## Main results

* `Checks.ElementaryPair.apply_term`: the value of a term away from the boxes.
* `Checks.ElementaryPair.not_isElementaryPair`: a state with a third excitation is no pair.
-/

namespace Checks.ElementaryPair

open Quantum.Lattice HigherFusion.WalkerWang

variable {M : Type} [Fintype M] [DecidableEq M] {S : HalfSpaceLattice} {T : FusionTheory M}
  {B : T.Braiding} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset Site, VolumeOp (localDim T) X →⋆ₐ[ℂ] A}
  {hι : IsQuasiLocalAlgebra (localDim T) ι} {ℓ L : ℕ} {R R' : Finset Point} {ω ψ : A →ₗ[ℂ] ℂ}

/-- The support of a term lies in the ball of radius two round the point at which it is based. -/
theorem isSupportedIn_hamiltonianTerms (k : TermIndex) (hℓ : 2 ≤ ℓ) :
    IsSupportedIn T ι (nbhd {termPoint k} ℓ) (hamiltonianTerms S T B hι k) := by
  have near (s : Site) (hs : |(sitePoint s).1 - (termPoint k).1| ≤ 2 ∧
      |(sitePoint s).2.1 - (termPoint k).2.1| ≤ 2 ∧
      |((sitePoint s).2.2 : ℤ) - (termPoint k).2.2| ≤ 2) :
      basePoint s ∈ nbhd {termPoint k} ℓ := by
    rw [show basePoint s = sitePoint s by rcases s with (e | e) | x <;> rfl]
    exact ⟨_, rfl, by omega, by omega, by omega⟩
  rcases k with x | P
  · refine ⟨_, fun s hs => near s ?_, vertexTerm S T x, rfl⟩
    obtain ⟨h₁, h₂, h₃⟩ := sitePoint_nodeSites S x hs
    simp only [termPoint, Sum.elim_inl, abs_le] at h₁ h₂ h₃ ⊢
    omega
  · exact ⟨_, fun s hs => near s (sitePoint_plaquetteSites S P hs), plaquetteTerm S T B P, rfl⟩

/-- An elementary pair keeps every term satisfied that is based further than the scale from its
two boxes. -/
theorem apply_term (h : IsElementaryPair S T B hι ℓ L R R' ω ψ) {k : TermIndex}
    (hk : Disjoint (nbhd {termPoint k} ℓ) (R : Set Point))
    (hk' : Disjoint (nbhd {termPoint k} ℓ) (R' : Set Point)) :
    ψ (hamiltonianTerms S T B hι k) = 1 := by
  refine (h.isExcitation.agrees (termPoint k) (fun Q hQ => ?_) _
    (isSupportedIn_hamiltonianTerms k h.isExcitation.range_le)).trans
    (h.isExcitation.vacuum.2 k)
  rcases Finset.mem_insert.1 hQ with rfl | hQ
  · exact hk
  · exact Finset.mem_singleton.1 hQ ▸ hk'

/-- A state with a violated term further than the scale from both boxes has a third excitation: it
is no elementary pair over any ground state. -/
theorem not_isElementaryPair {k : TermIndex}
    (hk : Disjoint (nbhd {termPoint k} ℓ) (R : Set Point))
    (hk' : Disjoint (nbhd {termPoint k} ℓ) (R' : Set Point))
    (hψ : (ψ (hamiltonianTerms S T B hι k)).re < 1) :
    ¬ IsElementaryPair S T B hι ℓ L R R' ω ψ := fun h => by
  simp [apply_term h hk hk'] at hψ

end Checks.ElementaryPair
