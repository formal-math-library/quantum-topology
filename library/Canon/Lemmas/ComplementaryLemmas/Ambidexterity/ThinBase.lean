import Canon.Lemmas.ComplementaryLemmas.Ambidexterity.CartesianCells
import Canon.Lemmas.InfinityCat.CatLimits.ConeLifting

/-!
# Inner fibrations over thin bases

A map from a quasicategory to a simplicial set whose simplices are determined by their vertices is
an inner fibration.

## Main results

* `ComplementaryLemmas.innerFibration_of_isThin`.
-/

universe u

open CategoryTheory Simplicial SSet

namespace ComplementaryLemmas

/-- A map from a quasicategory to a thin simplicial set is an inner fibration. -/
theorem innerFibration_of_isThin {C S : SSet.{u}} [Quasicategory C] (hS : CartesianCells.IsThin S)
    (q : C ⟶ S) : InnerFibration q := by
  refine ⟨?_⟩
  rintro _ _ _ ⟨i, h0, hn⟩
  refine ⟨fun {σ τ} sq => ?_⟩
  obtain ⟨l, hl⟩ := Quasicategory.hornFilling h0 hn σ
  have e : Λ[_, i].ι ≫ l ≫ q = Λ[_, i].ι ≫ τ := by rw [← Category.assoc, ← hl, sq.w]
  exact ⟨⟨⟨l, hl.symm, hS fun v => ConcreteCategory.congr_hom (congrArg (fun φ => φ.app _) e)
    ⟨v, InfinityCat.mem_horn_vertex i v⟩⟩⟩⟩

end ComplementaryLemmas
