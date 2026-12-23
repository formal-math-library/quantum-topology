import Canon.Lemmas.Checks.HigherBord.BoundaryArrow

/-!
# The boundary condition of a field theory is one arrow

A field theory on the bordisms with coloured boundary has, at each frame of the base, one 1-morphism
from the unit to its value at the point as its boundary condition, up to equivalence.

## Main results

* `HigherBord.exists_hasBoundaryArrow_iff`
-/

open Bundle CategoryTheory HigherCat

namespace HigherBord

variable {n : ℕ} {X : Type} [TopologicalSpace X] {E : X → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin (n + 1))) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin (n + 1))) E]
  [VectorBundle ℝ (EuclideanSpace ℝ (Fin (n + 1))) E]

/-- **The boundary condition.** A field theory `Zb` on the bordisms with coloured boundary has one
boundary condition at each frame: there is an arrow `f` such that the boundary conditions are the
arrows with the ends of `f` that are equivalent to `f`. -/
theorem exists_hasBoundaryArrow_iff {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)}
    (Zb : (symmMonoidalFun
      (PBordStrBdryGamma (EuclideanSpace ℝ (Fin (n + 1))) E (n + 1) (n + 1)) B).Obj)
    (x : X) (b : OrthonormalBasis (Fin (n + 1)) ℝ (E x)) :
    ∃ (u c : (B.obj (1 : ℕ)).Obj) (f : ((B.obj (1 : ℕ)).homSpace u c).Obj),
      (∀ g : ((B.obj (1 : ℕ)).homSpace u c).Obj,
        HasBoundaryArrow Zb x b g ↔ IsEquivalentObj ((B.obj (1 : ℕ)).homSpace u c) f g) ∧
      ∀ (u' c' : (B.obj (1 : ℕ)).Obj) (g : ((B.obj (1 : ℕ)).homSpace u' c').Obj),
        HasBoundaryArrow Zb x b g → u' = u ∧ c' = c := by
  obtain ⟨u, c, f, hf⟩ :=
    symmMonoidalFun.exists_isArrowValue Zb (PBordStrBdryGamma.colouredPoint x b)
  refine ⟨u, c, f, fun g => ⟨?_, fun hg => ?_⟩, fun u' c' g ⟨_, e, he, _⟩ => he.ends_eq hf⟩
  · rintro ⟨-, e, he, hg⟩
    rwa [hf.unique he]
  · exact ⟨Checks.BoundaryArrow.exists_π₀_mk_eq_source hf, f, hf, hg⟩

end HigherBord
