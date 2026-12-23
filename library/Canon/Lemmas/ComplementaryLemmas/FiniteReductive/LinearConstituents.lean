import Canon.Lemmas.ComplementaryLemmas.FiniteReductive.CommutativeGroup
import Canon.Lemmas.ComplementaryLemmas.FiniteReductive.Constituents

/-!
# Linear characters and commutative groups

A linear character is its only constituent, and the trivial character is the only unipotent character of
a commutative group.
-/

noncomputable section

universe u

open HopfAlgebra

namespace ComplementaryLemmas

variable {K : Type u} [Field K] [IsAlgClosed K] [CharZero K]

/-- A linear character is its only constituent. -/
theorem irreducibleConstituents_linear {Γ : Type u} [Group Γ] [Finite Γ] (θ : Γ →* Kˣ) :
    irreducibleConstituents (fun g => (θ g : K)) = {fun g => (θ g : K)} := by
  let ρ : Representation K Γ K := (Module.toModuleEnd K K : K →+* Module.End K K).toMonoidHom.comp
    ((Units.coeHom K).comp θ)
  have h : ρ.character = fun g => (θ g : K) := (character_line ρ).trans (funext fun g => mul_one _)
  rw [← h]
  exact irreducibleConstituents_character ρ

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] [Coalgebra.IsCocomm k H]
  {φ : H →ₐc[k] H} [Finite ((pointsEnd φ k).eqLocus (MonoidHom.id _))]

/-- The trivial character is the only unipotent character of a commutative group. -/
theorem unipotentCharacters_eq (T : FrobeniusTorus φ) :
    DeligneLusztigDatum.unipotentCharacters φ K = {fun _ => 1} := by
  have h1 := irreducibleConstituents_linear (K := K)
    (1 : (pointsEnd φ k).eqLocus (MonoidHom.id _) →* Kˣ)
  simp only [MonoidHom.one_apply, Units.val_one] at h1
  have h2 (T : FrobeniusTorus φ) : T.induction K (fun _ => 1) = fun _ => 1 :=
    funext fun g => T.induction_apply _ g
  ext χ
  simp only [DeligneLusztigDatum.unipotentCharacters, h2, h1]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨T, h⟩⟩

end ComplementaryLemmas

end
