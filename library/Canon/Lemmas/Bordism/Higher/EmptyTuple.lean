/-
The tuples of empty bordisms among the objects of the Γ-object of bordisms.
-/
import Canon.Bordism.Higher.EmptyBordism

/-!
# The tuple of empty bordisms is determined by its entries

## Main result

* `HigherBord.PBordGamma.eq_empty_iff`
-/

open HigherCat.NUpleSimplicialSpace

namespace HigherBord.PBordGamma

/-- **The empty bordism.** An object of the space of tuples of bordisms is the tuple of empty
bordisms exactly when its interval is the one from `0` to `1` in every direction and all its
entries are the empty manifold. -/
theorem eq_empty_iff {n d m : ℕ} {p : Obj ((PBordGamma n d).obj m)} :
    p = empty n d m ↔ (∀ β, total p β = ∅) ∧
      ∀ i j s, (intervals p i).a j s = 0 ∧ (intervals p i).b j s = 1 := by
  refine ⟨fun h => h ▸ ⟨fun _ => rfl, fun _ _ _ => ⟨rfl, rfl⟩⟩, fun ⟨h, hI⟩ => ext ?_ (funext h)⟩
  refine funext fun i => IntSimplex.ext ?_ ?_ <;> ext j s
  exacts [(hI i j s).1, (hI i j s).2]

end HigherBord.PBordGamma
