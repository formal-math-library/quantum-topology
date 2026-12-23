/-
ℓ-weight spaces, characters and q-characters in category O of a Borel algebra.
-/
import Canon.QuantumGroup.QuantumAffineBorelClasses
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# q-characters in category `O`

For a module over the Borel algebra `U_q(𝔟)` the ℓ-weight space of an ℓ-weight `Ψ` is the joint
generalised eigenspace of the `φ^+_{i,m}`. Characters are functions on weights, q-characters
functions on ℓ-weights.

## Main definitions

* `GarsideBaxter.Borel.lWeightSpace`: the ℓ-weight spaces.
* `GarsideBaxter.Borel.character`, `GarsideBaxter.Borel.qCharacter`: characters and q-characters.
* `GarsideBaxter.Borel.lCharacterGroup`, `GarsideBaxter.Borel.lCharacterMul`: the additive group
  of the ring `ℰ_ℓ` of formal sums of rational ℓ-weights, and its product.
* `GarsideBaxter.Borel.lClass`, `GarsideBaxter.Borel.ofCharacter`: the classes `[Ψ]` and the
  sums `∑ c_ω [ω]` as elements of `ℰ_ℓ`.
-/

namespace GarsideBaxter

open QuantumGroup QuantumGroup.QuantumAffine QuantumGroup.QuantumAffine.Borel

namespace Borel

variable {I : Type} [Fintype I] [DecidableEq I] (C : CartanDatum I) (q : ℂˣ)

section

variable (V : Type*) [AddCommGroup V] [Module ℂ V] [Module (borel C q) V]
  [IsScalarTower ℂ (borel C q) V]

/-- The ℓ-weight space `V_Ψ`: the vectors `v` with a power `p`, the same for all operators, such
that `(φ^+_{i,m} - Ψ_{i,m})^p v = 0` for every `i` and `m`.

See more: frenkel-hernandez-baxter-s-relations p.9
Convention: `φ^+_{i,m}` is the element of `U_q(𝔟)` with that image in the loop algebra; in the source's domain (`C` indecomposable of finite type, `q` no root of unity) all of them lie in `U_q(𝔟)`; where one does not, `V_Ψ` is `0`. -/
noncomputable def lWeightSpace (Ψ : I → PowerSeries ℂ) : Submodule ℂ V :=
  ⨆ p : ℕ, ⨅ (i : I) (m : ℕ), ⨆ h : toLoop C q (phi C q 1 i m) ∈ borel C q,
    Module.End.genEigenspace (Algebra.lsmul ℂ ℂ V (⟨_, h⟩ : borel C q))
      (PowerSeries.coeff m (Ψ i)) p

/-- The character `χ(V)`: the function sending a weight `ω` to `dim V_ω`.

See more: frenkel-hernandez-baxter-s-relations p.11
Convention: for modules with finite-dimensional weight spaces, as in category `O`; an infinite dimension counts as `0`. -/
noncomputable def character (ω : I → ℂˣ) : ℤ :=
  Module.finrank ℂ (QuantumAffine.Borel.weightSpace C q V ω)

/-- The q-character `χ_q(V)`: the function sending an ℓ-weight `Ψ` to `dim V_Ψ`.

See more: frenkel-hernandez-baxter-s-relations p.11
Convention: for modules in category `O`; a function on all families of series, zero off the rational ℓ-weights there; an infinite dimension counts as `0`. -/
noncomputable def qCharacter (Ψ : I → PowerSeries ℂ) : ℤ :=
  Module.finrank ℂ (lWeightSpace C q V Ψ)

end

/-- The weights below `top`: those `ω` for which `ω * top⁻¹` is a product of inverses of the
simple roots. -/
def weightsBelow (top : I → ℂˣ) : Set (I → ℂˣ) :=
  {ω | ∃ n : I → ℕ, ω = top * ∏ i, (weightCharacter C q (fun j => C.cartan j i) ^ n i)⁻¹}

/-- The additive group of the ring `ℰ_ℓ`: the integer functions `c` on ℓ-weights, zero off the
rational ones, whose weights `Ψ(0)` lie below finitely many weights, with finitely many `Ψ` of
each weight where `c Ψ ≠ 0`. Its product is `lCharacterMul`.

See more: frenkel-hernandez-baxter-s-relations p.10
Convention: the ring is given by this additive group and the product `lCharacterMul` of unit `lClass 1`, under which it is closed for `q` no root of unity and `C` of finite type; the ℓ-weights are the rational ones, as there. -/
def lCharacterGroup : AddSubgroup ((I → PowerSeries ℂ) → ℤ) where
  carrier := {c | (∀ Ψ, c Ψ ≠ 0 → IsRationalLWeight Ψ) ∧
    (∃ S : Finset (I → ℂˣ), ∀ Ψ, c Ψ ≠ 0 → ∃ top ∈ S, ∃ ω ∈ weightsBelow C q top,
      ∀ i, PowerSeries.constantCoeff (Ψ i) = (ω i : ℂ)) ∧
    ∀ ω : I → ℂˣ,
      {Ψ | c Ψ ≠ 0 ∧ ∀ i, PowerSeries.constantCoeff (Ψ i) = (ω i : ℂ)}.Finite}
  zero_mem' := ⟨fun _ h => absurd rfl h, ⟨∅, fun _ h => absurd rfl h⟩,
    fun _ => Set.finite_empty.subset fun _ h => absurd rfl h.1⟩
  add_mem' := by
    rintro c d ⟨hc, ⟨S, hS⟩, hcf⟩ ⟨hd, ⟨T, hT⟩, hdf⟩
    have key : ∀ Ψ, (c + d) Ψ ≠ 0 → c Ψ ≠ 0 ∨ d Ψ ≠ 0 := fun Ψ h => by
      by_contra hn
      push Not at hn
      exact h (by simp [hn.1, hn.2])
    classical
    refine ⟨fun Ψ h => (key Ψ h).elim (hc Ψ) (hd Ψ), ⟨S ∪ T, fun Ψ h => ?_⟩, fun ω => ?_⟩
    · rcases key Ψ h with h | h
      · obtain ⟨top, ht, h'⟩ := hS Ψ h
        exact ⟨top, Finset.mem_union_left _ ht, h'⟩
      · obtain ⟨top, ht, h'⟩ := hT Ψ h
        exact ⟨top, Finset.mem_union_right _ ht, h'⟩
    · exact ((hcf ω).union (hdf ω)).subset fun Ψ h =>
        (key Ψ h.1).imp (fun h' => ⟨h', h.2⟩) fun h' => ⟨h', h.2⟩
  neg_mem' := by
    rintro c ⟨hc, ⟨S, hS⟩, hcf⟩
    exact ⟨fun Ψ h => hc Ψ (by simpa using h), ⟨S, fun Ψ h => hS Ψ (by simpa using h)⟩,
      fun ω => (hcf ω).subset fun Ψ h => ⟨by simpa using h.1, h.2⟩⟩

open Classical in
/-- The product of `ℰ_ℓ`: it is the bilinear extension of `[Ψ][Ψ'] = [ΨΨ']`, the ℓ-weights
multiplied componentwise.

See more: frenkel-hernandez-baxter-s-relations p.10
Convention: for two elements of `ℰ_ℓ`, `q` no root of unity and `C` of finite type, where each coefficient is a finite sum; an infinite sum counts as `0`. -/
noncomputable def lCharacterMul (c d : (I → PowerSeries ℂ) → ℤ) :
    (I → PowerSeries ℂ) → ℤ :=
  fun Φ => ∑ᶠ p : (I → PowerSeries ℂ) × (I → PowerSeries ℂ),
    if p.1 * p.2 = Φ then c p.1 * d p.2 else 0

open Classical in
/-- The class `[Ψ]` of an ℓ-weight: the function `1` at `Ψ` and `0` elsewhere.

See more: frenkel-hernandez-baxter-s-relations p.11 -/
noncomputable def lClass {I : Type} (Ψ : I → PowerSeries ℂ) : (I → PowerSeries ℂ) → ℤ :=
  fun Φ => if Φ = Ψ then 1 else 0

open Classical in
/-- The sum `∑ c_ω [ω]` over weights, each `[ω]` read as the constant ℓ-weight of `ω`.

See more: frenkel-hernandez-baxter-s-relations p.11
Convention: `ω` is determined by its constant ℓ-weight, so each sum has at most one term. -/
noncomputable def ofCharacter {I : Type} (c : (I → ℂˣ) → ℤ) : (I → PowerSeries ℂ) → ℤ :=
  fun Φ => ∑ᶠ ω : I → ℂˣ, if Φ = constantLWeight ω then c ω else 0

end Borel

end GarsideBaxter
