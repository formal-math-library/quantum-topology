/-
Equivalences of type A modules from one triangular family of counts.
-/
import Canon.Lemmas.BorderedFloer.CountModule.CountMaps
import Canon.Lemmas.BorderedFloer.CountModule.EndsParity
import Canon.Lemmas.BorderedFloer.ModuleCategory.Invertible

/-!
# Equivalences from a triangular family of counts

A family of counts between two diagrams that satisfies the identity of a morphism, and that at the
empty sequence is one on a bijection of the generators and otherwise increases a height, gives a
homotopy equivalence of the type A modules.  So a change of the almost complex structure needs
neither an inverse family nor a homotopy: the continuation counts are triangular for the area of
their domains.

## Main results

* `BorderedFloer.isHomotopyEquivalent_of_triangularCount`: the equivalence.
-/

namespace BorderedFloer

open MatchedAlgebra AnalyticBorderedDiagram AInfinityModule

variable {k : ℕ} {Z : PointedMatchedCircle k} {H H' : AnalyticBorderedDiagram Z}
  {J : H.StructureFamily} {J' : H'.StructureFamily} [Fintype H.Generator] [Fintype H'.Generator]
  {M M' : AInfinityModule (borderedDGA Z)}

/-- **Equivalence from a triangular family of counts.** -/
theorem isHomotopyEquivalent_of_triangularCount
    {F : H.Generator → H'.Generator → List (Finset (Fin (4 * k) × Fin (4 * k))) → ZMod 2}
    (hF : RespectsPairs Z H.occupied H'.occupied F) (φ : H.Generator ≃ H'.Generator)
    (r : H.Generator → ℝ) (hd : ∀ x, F x (φ x) [] = 1)
    (ht : ∀ x y, F x y [] ≠ 0 → φ x ≠ y → r x < r (φ.symm y))
    (h : ∀ x z ρs, (∀ ρ ∈ ρs, ρ.Nonempty) → IsChordChain Z (H.occupied x) ρs →
      countBoundary J J' F x z ρs = 0)
    (hM : H.IsTypeAModule J M) (hM' : H'.IsTypeAModule J' M') :
    M.IsHomotopyEquivalent M' := by
  classical
  obtain ⟨hadm, e, he, ho⟩ := hM
  obtain ⟨V, hV, hp, hJ⟩ := exists_isOpen_split hadm
  obtain ⟨-, e', he', ho'⟩ := hM'
  have : Fintype M.Gen := Fintype.ofEquiv _ e.symm
  have : Fintype M'.Gen := Fintype.ofEquiv _ e'.symm
  have hnil : ∀ a b, moduleFamily e e' F [] a b = F (e a) (e' b) [] := fun a b =>
    weightedSum_nil (Z := Z) _ _
  obtain ⟨n, h₁, h₂⟩ := exists_inverse_of_triangular (moduleFamily e e' F [])
    ((e.trans φ).trans e'.symm) (fun a => r (e a)) (fun a => by rw [hnil]; simpa using hd (e a))
    fun a b hab hne => by
      have := ht (e a) (e' b) (hnil a b ▸ hab) fun hE => hne (by simp [hE])
      simpa using this
  exact (isMorphism_moduleFamily (endsOccupied_of_split hV hp hJ) e he ho e' he' ho' hF h
    ).isHomotopyEquivalent_of_inverse h₁ h₂

end BorderedFloer
