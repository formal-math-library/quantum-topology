import Canon.Lemmas.LanglandsStatement.Hecke.DiscLocal

/-!
# The graphs as a divisor in the disc

The inverse image of a neighbourhood of the graphs under the inclusion of the disc is the
neighbourhood itself. Where the sum of the graphs is a Cartier divisor, so is its inverse image.

## Main results

* `ClassicalLanglands.IsDiscInclusion.isPullback_neighbourhoodToDisc`
* `ClassicalLanglands.IsDiscInclusion.exists_regular_equation`
-/

noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace ClassicalLanglands

variable {B : Scheme.{u}} {X S : Over B} {ι : Type v} [Fintype ι] {x : ι → (S ⟶ X)}
  [IsProper X.hom] [IsAffine S.left] {i : Spec (discRing x) ⟶ pullback X.hom S.hom}

/-- The inverse image in the disc of a neighbourhood of the graphs is the neighbourhood itself; in
particular that of the sum of the graphs is the sum of the graphs. -/
theorem IsDiscInclusion.isPullback_neighbourhoodToDisc (hi : IsDiscInclusion x i) (n : ℕ) :
    IsPullback (neighbourhoodToDisc x n) (𝟙 ((graphsIdeal x ^ (n + 1)).subscheme)) i
      (graphsIdeal x ^ (n + 1)).subschemeι := by
  have := isClosedImmersion_neighbourhoodToDisc (x := x) n
  refine isPullback_of_isClosedImmersion _ _ _ _ ((hi n).trans (Category.id_comp _).symm) ?_
  rw [Scheme.IdealSheafData.ker_subschemeι]
  exact (Scheme.IdealSheafData.comap_pow _ i _).trans (hi.ker_neighbourhoodToDisc n).symm

/-- The inverse image of the sum of the graphs in the disc is a Cartier divisor, where the sum of
the graphs is one. -/
theorem IsDiscInclusion.exists_regular_equation (hi : IsDiscInclusion x i)
    (hloc : ∀ y, ∃ W : (pullback X.hom S.hom).affineOpens, y ∈ W.1 ∧
      ∃ f, IsSMulRegular Γ(pullback X.hom S.hom, W.1) f ∧ (graphsIdeal x).ideal W = Ideal.span {f})
    (p : Spec (discRing x)) :
    ∃ V : (Spec (discRing x)).affineOpens, p ∈ V.1 ∧
      ∃ g, IsSMulRegular Γ(Spec (discRing x), V.1) g ∧
        ((graphsIdeal x).comap i).ideal V = Ideal.span {g} := by
  obtain ⟨W, hW, f, hreg, hf⟩ := hloc (i p)
  have := isSeparated_pullback (X := X) (S := S)
  have : IsAffineHom i :=
    MorphismProperty.of_postcomp (W' := @IsSeparated) _ i (terminal.from _) inferInstance
      inferInstance
  have hV : IsAffineOpen (i ⁻¹ᵁ W.1) := W.2.preimage i
  let := (i.app W.1).hom.toAlgebra
  refine ⟨⟨i ⁻¹ᵁ W.1, hV⟩, hW, i.app W.1 f, fun a b hab => sub_eq_zero.1
    ((hi.isPowerCompletion_app W hV hf hloc).regular _ ?_), ?_⟩
  · exact (mul_sub _ a b).trans (sub_eq_zero.2 hab)
  · rw [Scheme.IdealSheafData.ideal_comap_eq_map _ _ W ⟨_, hV⟩ le_rfl, hf, Ideal.map_span,
      Set.image_singleton, ← Scheme.Hom.app_eq_appLE]

end ClassicalLanglands
