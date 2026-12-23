import Canon.Bridge.Proofs.FactorizationHomology.Properties.FatSlice
import Canon.Other.Proofs.Lemmas.HigherCategory.Kan.RightFibration
import Canon.Lemmas.InfinityCat.MappingSpaces.FibrePassage

/-!
# Fibres of the slice and of the fat slice over a vertex

For a vertex `y` of a quasicategory the fibres of the slice over `y` are Kan complexes, and the
comparison with the fat slice over `y` induces homotopy equivalences of fibres.

## Main results

* `InfinityCat.kanComplex_of_isPullback`: the fibres of a right fibration are Kan complexes.
* `InfinityCat.altSliceOver.isHomotopyEquivalence_fibre_ofSlim`: the comparison of fibres.

See more: Lurie, *Higher topos theory*, Corollary 4.2.1.8.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits

namespace InfinityCat

/-- The base change of a right fibration to the point is a Kan complex. -/
theorem kanComplex_of_isPullback {E S F : SSet.{u}} {q : E ⟶ S} (hq : IsRightFibration_o q)
    {a : Δ[0] ⟶ S} {i : F ⟶ E} {p : F ⟶ Δ[0]} (h : IsPullback i p q a) : KanComplex F := by
  refine kanComplex_of_isRightFibration fun n k hk ↦ ?_
  have hl := hq n k hk
  refine ⟨fun {top bot} sq ↦ ?_⟩
  have sq' : CommSq (top ≫ i) Λ[n + 1, k].ι q (bot ≫ a) :=
    ⟨by rw [Category.assoc, h.w, ← Category.assoc, ← Category.assoc,
      stdSimplex.isTerminalObj₀.hom_ext (top ≫ p) (Λ[n + 1, k].ι ≫ bot)]⟩
  refine ⟨⟨⟨h.lift sq'.lift bot sq'.fac_right, ?_, stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩⟩
  apply h.hom_ext
  · rw [Category.assoc, h.lift_fst, sq'.fac_left]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

namespace altSliceOver

variable {W : SSet.{u}} [Quasicategory W] {y : W _⦋0⦌} {a : Δ[0] ⟶ W} {R M : SSet.{u}}

/-- The comparison of the slice with the fat slice over a vertex induces a homotopy equivalence
between their fibres over every vertex, if the fibre of the fat slice is a Kan complex.

See more: Lurie, *Higher topos theory*, Corollaries 4.2.1.7 and 4.2.1.8. -/
theorem isHomotopyEquivalence_fibre_ofSlim {i : R ⟶ overVertex y} {pR : R ⟶ Δ[0]}
    {j : M ⟶ altSliceOver (yonedaEquiv.symm y)} {pM : M ⟶ Δ[0]}
    (hR : IsPullback i pR (overVertex.forget y) a) (hM : IsPullback j pM (forget _) a)
    [KanComplex M] (φ : R ⟶ M) (hφ : φ ≫ j = i ≫ ofSlim y) :
    IsHomotopyEquivalence φ := by
  obtain ⟨ψ, d, hψ, ⟨H₀, h₀₀, h₀₁, hH₀⟩, ⟨H₁, h₁₀, h₁₁, hH₁⟩, ⟨H₂, h₂₀, h₂₁, hH₂⟩⟩ :=
    exists_inverse_ofSlim y
  refine isHomotopyEquivalence_of_over hR hM (ofSlim y) ψ hψ H₀ ?_ h₀₀ h₀₁ H₁ H₂ ?_ ?_ h₁₀ h₂₀
    (h₁₁.trans h₂₁.symm) φ hφ (stdSimplex.isTerminalObj₀.hom_ext _ _)
  · rw [hH₀, Category.assoc (ofSlim y), hψ, ofSlim_forget]
  · rw [hH₁, Category.assoc ψ, ofSlim_forget, hψ]
  · rw [hH₂, Category.id_comp]

end altSliceOver

end InfinityCat
