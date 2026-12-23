import Canon.Lemmas.InfinityCat.PrLDuality.FamilySimplices

/-!
# Functors to a full subcategory

The functors from `X` to the full subcategory of `B` spanned by a set `S` of objects form the full
subcategory of the functors `X ⟶ B` whose values on objects lie in `S` (Cisinski, *Higher categories
and homotopical algebra*, proof of Proposition 5.7.4).

## Main results

* `Checks.FullSubcomplexFunctors.range_map_ι`: the equality.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  SimplicialCategory InfinityCat InfinityCat.TwoCells

namespace Checks.FullSubcomplexFunctors

variable {X B D : SSet.{u}}

/-- A map acts on families of functors by composition. -/
theorem map_app_funSimplex (g : B ⟶ D) {n : ℕ} (F : X ⊗ Δ[n] ⟶ B) :
    ((ihom X).map g).app _ (funSimplex F) = funSimplex (F ≫ g) := by
  rw [funSimplex_eq_transpose, funSimplex_eq_transpose, ← SSet.yonedaEquiv_comp,
    MonoidalClosed.curry_natural_right]

/-- The functors with values in a full subcategory are a full subcategory of the functors. -/
theorem range_map_ι (X B : SSet.{u}) (S : Set (B _⦋0⦌)) :
    Subcomplex.range ((ihom X).map (InfinityCat.fullSubcomplex B S).ι) =
      InfinityCat.fullSubcomplex ((ihom X).obj B)
        {φ | ∀ x, ((homEquiv' X B).symm φ).app _ x ∈ S} := by
  refine Subfunctor.ext (funext fun ⟨n⟩ ↦ Set.ext fun s ↦ ?_)
  induction n using SimplexCategory.rec with | _ n =>
  obtain ⟨F, rfl⟩ := exists_funSimplex_eq (X := X) (Y := B) s
  refine Iff.trans ?_ (funSimplex_mem_fullSubcomplex_iff (fun g ↦ ∀ x, g.app _ x ∈ S) F).symm
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨G, rfl⟩ := exists_funSimplex_eq t
    obtain rfl : G ≫ (InfinityCat.fullSubcomplex B S).ι = F :=
      funSimplex_injective ((map_app_funSimplex _ G).symm.trans ht)
    exact fun k x ↦ (vertex_mem_fullSubcomplex_iff _).1 ((memberAt G k).app _ x).2
  · intro h
    have hF : Subcomplex.range F ≤ InfinityCat.fullSubcomplex B S :=
      range_le_fullSubcomplex _ fun y ↦ by
        refine (congrArg (fun k ↦ F.app _ (y.1, k) ∈ S) ?_).mp (h y.2 y.1)
        exact SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext_zero_left _ _ rfl)
    exact ⟨funSimplex (Subcomplex.lift F hF), (map_app_funSimplex _ _).trans
      (congrArg funSimplex (Subcomplex.lift_ι F hF))⟩

end Checks.FullSubcomplexFunctors
