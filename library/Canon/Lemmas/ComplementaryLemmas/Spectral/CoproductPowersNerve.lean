import Canon.Lemmas.ComplementaryLemmas.Spectral.CoproductPowers
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.RightAdjointColimit

/-!
# Maps out of the powers of an object of a category

Let `G` be a functor from `Fin∗ᵒᵖ` to a category such that `G⟨n⟩` is the coproduct of `n` copies of
`G⟨1⟩` by the maps opposite to `ρⁱ : ⟨n⟩ → ⟨1⟩`.  Then the functor `(B, ⟨n⟩) ↦ Map(G⟨n⟩, B)` on the
nerve takes values in commutative monoids of spaces.

## Main results

* `ComplementaryLemmas.isCMonValued_mapsFrom_nerveMap`
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite Limits SSet InfinityCat

noncomputable section

namespace ComplementaryLemmas

/-- An isomorphism carries colimit cocones to colimit cocones. -/
theorem isColimitCocone_comp_of_isIso {K C D : SSet.{u}} (e : C ⟶ D) [IsIso e]
    {h : K ⊗ Δ[1] ⟶ C} {x : C _⦋0⦌} (hh : IsColimitCocone h x) :
    IsColimitCocone (h ≫ e) (e.app _ x) :=
  hh.map_of_correspondence (𝟙 C) e (𝟙 C) (Category.comp_id _) (Category.id_comp _)
    (fun _ _ σ τ hσ _ => ⟨τ, by rw [← hσ, Category.comp_id], Category.comp_id _⟩)
    fun y => ⟨(inv e).app _ y, congrArg (fun φ => φ.app _ y) (IsIso.inv_hom_id e),
      fun _ σ τ hσ _ => ⟨τ ≫ inv e, by rw [← reassoc_of% hσ, IsIso.hom_inv_id, Category.comp_id],
        by rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]⟩⟩

/-- If `G⟨n⟩` is the coproduct of `n` copies of `G⟨1⟩` in a category, the functor
`(B, ⟨n⟩) ↦ Map(G⟨n⟩, B)` on its nerve takes values in commutative monoids. -/
theorem isCMonValued_mapsFrom_nerveMap {D : Type u} [SmallCategory D]
    (G : (AsSmall.{u} FinBasedSet.Skel)ᵒᵖ ⥤ D)
    (hG : ∀ n : ℕ, Nonempty (IsColimit (G.mapCocone (rhoCocone.{u} n))))
    {Q : SSet.{u}} (e : nerve D ⟶ Q) [IsIso e] : IsCMonValued (mapsFrom (nerveMap G ≫ e)) := by
  have := quasicategory_of_iso (asIso e)
  refine isCMonValued_mapsFrom _ fun n => ?_
  have h := isColimitCocone_comp_of_isIso e ((isColimitCocone_nerveCocone_iff _).2 (hG n))
  rw [← nerveCocone_comp_nerveMap, Category.assoc] at h
  have hv : (nerveMap G).app _ (finPointedOpVertex n) =
      nerveEquiv.symm (G.mapCocone (rhoCocone.{u} n)).pt := ComposableArrows.ext₀ rfl
  exact (congrArg (fun x => InfinityCat.IsColimitCocone _ (e.app _ x)) hv).mpr h

end ComplementaryLemmas

end
