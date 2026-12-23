import Canon.Lemmas.Checks.PointedMorita.Objects
import Canon.Lemmas.Checks.PointedMorita.Pointings
import Canon.Lemmas.Checks.PointedMorita.Presentations

/-!
# The objects of a pointed Morita category are algebras

An algebra with `n` compatible multiplications in the pointed objects is an algebra in the symmetric
monoidal infinity-category itself.  So the objects of a pointed Morita category are given by such
algebras.

## Main results

* `HigherCat.PointedPresentation.exists_isDeltaAlg`: every object is given by an algebra.
-/

universe u

open CategoryTheory SSet Simplicial Opposite Limits InfinityCat Checks.PointedMorita

namespace HigherCat

variable {m n : ℕ} {S : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + m)}
  {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)} {C : SSet.{u}} {p : C ⟶ NDelta.{u} n}

/-- Every object of the pointed Morita category is given by an algebra with `n` compatible
multiplications. -/
theorem PointedPresentation.exists_isDeltaAlg (P : PointedPresentation S n B) {t : C ⟶ P.values.total}
    (ht : IsCutPullback P.values.proj p t) (x : (B.obj (1 : ℕ)).Obj) :
    ∃ a A, IsCellOf (K := zeroIndex (n + 1 + m)) P.embedding P.completion
        (NDelta.overProj (zeroIndex n) ≫ a) x ∧
      IsDeltaAlg (𝟙 _) p A ∧ a ≫ P.forget.app _ = A ≫ t := by
  have h := P.isPointedMoritaRows.1 (op (zeroIndex m))
  have ht' : IsCutPullback (P.pointedProj.app (op (zeroIndex m))) _ _ :=
    IsPullback.of_hasPullback (C := SSet.{u}) (Z := NFin.{u}) _ (NDelta.cut n)
  obtain ⟨A', hA', hx⟩ :=
    exists_isDeltaAlg_isCellOf P.isAlgRowsEmbedding (P.isCompletion (1 : ℕ)) h.1 ht' x
  obtain ⟨A, hA, e⟩ := h.exists_isDeltaAlg_forget ht ht' hA'
  exact ⟨_, A, hx, hA, (Category.assoc _ _ _).trans e.symm⟩

end HigherCat
