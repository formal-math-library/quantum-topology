/-
The rows of labelled points in Blanchet's reduced category.
-/
import Canon.Homfly.SUNReduced
import Canon.Lemmas.Homfly.SUNSkein.YoungObjects
import Canon.Lemmas.StatementNotions.SUNReduced.RowDegree

/-!
# The objects of the reduced category

The objects of Blanchet's category `H^{SU(N,K)}` are rows of signed labelled points, graded by the
number of points in their expansion, and those of `H^{PSU(N,K)}` are the rows whose degree is a
multiple of `N`.  The library adds direct sums.  This does not bring in other rows, except those
that are zero objects.

## Main results

* `Checks.ReducedRows.reducedSubcategory_signedRow_iff`: the rows in the reduced category.
-/

open CategoryTheory CategoryTheory.Limits Homfly Homfly.SUNSkeinCategory

namespace Checks.ReducedRows

variable {N K : ℕ} {x s : ℂˣ}

/-- A morphism from a row of a degree that `N` does not divide to a row of a degree that `N` divides
is zero. -/
theorem signedRow_hom_eq_zero (hN : 2 ≤ N) (hK : 1 ≤ K) (hxs : x ^ N = s⁻¹)
    (hx : IsPrimitiveRoot x (2 * N * (N + K))) {l l' : List (completionLabels s × Bool)}
    (hl : ¬ (N : ℤ) ∣ expandedDegree l) (hl' : (N : ℤ) ∣ expandedDegree l')
    (f : signedRow (fun μ : completionLabels s => young (k := ℂ) (N := N) x s μ.1) l ⟶
      signedRow (fun μ : completionLabels s => young (k := ℂ) (N := N) x s μ.1) l') : f = 0 := by
  suffices ∀ g ∈ Submodule.span ℂ _, g ≫ f = 0 by
    simpa using this _ (dominates_young hN hK hxs hx _ _ (𝟙 _))
  intro g hg
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨μ, a, b, rfl⟩ := hg
    by_cases hμ : (N : ℤ) ∣ expandedDegree l - μ.1.cells.card
    · rw [Category.assoc, young_hom_signedRow_eq_zero hN hK hxs hx μ.2 l'
        (fun h => hl (by simpa using dvd_add hμ ((dvd_sub_right hl').1 h))) (b ≫ f), comp_zero]
    · rw [young_hom_signedRow_eq_zero hN hK hxs hx μ.2 l hμ b, comp_zero, zero_comp]
  | zero => exact zero_comp
  | add g g' _ _ h h' => rw [Preadditive.add_comp, h, h', add_zero]
  | smul c g _ h => rw [Linear.smul_comp, h, smul_zero]

/-- **The rows of the reduced category** are those of degree zero modulo `N`. -/
theorem reducedSubcategory_signedRow_iff (hN : 2 ≤ N) (hK : 1 ≤ K) (hxs : x ^ N = s⁻¹)
    (hx : IsPrimitiveRoot x (2 * N * (N + K))) (l : List (completionLabels s × Bool))
    (hl : ¬ IsZero (signedRow (fun μ : completionLabels s => young (k := ℂ) (N := N) x s μ.1) l)) :
    reducedSubcategory ℂ N x s
      ((TensorCat.additiveCompletion.embedding (SUNSkeinCategory ℂ N x s)).obj
        (signedRow (fun μ : completionLabels s => young x s μ.1) l)) ↔
      (N : ℤ) ∣ expandedDegree l := by
  let E := TensorCat.additiveCompletion.embedding (SUNSkeinCategory ℂ N x s)
  have : E.Full := inferInstanceAs (Mat_.embedding _).Full
  have : E.Faithful := inferInstanceAs (Mat_.embedding _).Faithful
  have : E.Additive := inferInstanceAs (Mat_.embedding _).Additive
  refine ⟨fun ⟨n, l', b, ⟨hb⟩, ⟨e⟩⟩ => of_not_not fun h => hl ?_, fun h =>
    ⟨1, fun _ => ⟨l, h⟩, (limitBiconeOfUnique _).bicone, ⟨(limitBiconeOfUnique _).isBilimit⟩,
      ⟨Iso.refl _⟩⟩⟩
  have hπ : ∀ j, e.inv ≫ b.π j = 0 := fun j => by
    obtain ⟨g, hg⟩ := E.map_surjective (e.inv ≫ b.π j)
    rw [← hg, signedRow_hom_eq_zero hN hK hxs hx h (l' j).2 g, E.map_zero]
  have he : e.inv = 0 := by
    rw [← Category.comp_id e.inv, ← IsBilimit.total hb, Preadditive.comp_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [← Category.assoc, hπ, zero_comp]
  rw [IsZero.iff_id_eq_zero]
  refine E.map_injective ?_
  rw [E.map_id, E.map_zero, ← e.inv_hom_id, he, zero_comp]

end Checks.ReducedRows
