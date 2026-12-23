/-
Cobordisms modulo the local relations inside dotted cobordisms modulo theirs.
-/
import Canon.Lemmas.BarNatan.DottedFourTu
import Canon.Lemmas.BarNatan.DottedHandle
import Canon.Lemmas.BarNatan.LocalUniversal

/-!
# The local relations among dotted cobordisms

Bar-Natan remarks that the relations `S`, `T` and `4Tu` follow from the local relations for dotted
cobordisms.  So the functor from cobordisms to dotted cobordisms modulo the local relations factors
through cobordisms modulo `S`, `T` and `4Tu`.

## Main results

* `BarNatan.Cob3.existsUnique_additive_comp_eq_toDotl`: it factors in exactly one way.

## See more

* D. Bar-Natan, *Khovanov's homology for tangles and cobordisms*, section 11.2
-/

open CategoryTheory

namespace BarNatan

/-- **`Cob³•/l` extends `Cob³/l`**: the relations `S`, `T` and `4Tu` follow from those of dotted
cobordisms, so the functor from `Cob³` to `Cob³•/l` is the one to `Cob³/l`, followed by exactly one
additive functor. -/
theorem Cob3.existsUnique_additive_comp_eq_toDotl (R : Type) [CommRing R] (k : ℕ) :
    ∃! F : Cob3l k ⥤ Cob3Dotl R k, F.Additive ∧ Cob3.toCob3l k ⋙ F = Cob3.toDotl R k := by
  refine (Cob3.existsUnique_toCob3l_comp_eq_iff (Cob3.toDotl R k)).2
    ⟨fun O O' C hC => Cob3Dotl.homMk_ofCobordism_eq_zero_of_sphere R C hC, fun O O' C =>
      (Cob3Dotl.homMk_ofCobordism_addClosed_one R C).trans (two_nsmul _).symm, fun O O' E => ?_⟩
  have h := Cob3Dotl.homMk_ofCobordism_fourTu R E
  simp only [fourTuTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    one_smul, neg_smul] at h
  rw [← sub_eq_zero]
  refine Eq.trans ?_ h
  change _ + _ - (_ + _) = _ + (_ + (-_ + -_))
  abel

end BarNatan
