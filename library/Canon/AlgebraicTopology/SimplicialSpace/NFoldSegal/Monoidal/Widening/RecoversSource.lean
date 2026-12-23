import Canon.AlgebraicTopology.SimplicialSpace.NFoldSegal.Monoidal.Sanity

open CategoryTheory Limits Opposite Simplicial SimplexCategory unitInterval Topology
open CategoryTheory.NFoldSimplicialObject
namespace MonoidalSanity

/-- The discrete nerve of `[1]` in the second direction of a 2-fold simplicial space,
`X_{a,b} = N([1])_b`, constant in the first direction.

Catalogue: qt-def-k-monoidal-structure-and-i-fold-delooping. -/
abbrev nerveSecond : NFoldSimplicialObject 2 DeltaGenerated.{0} :=
  Pi.eval (fun _ => SimplexCategoryᵒᵖ) 1 ⋙ intervalSS ⋙ TopCat.discrete ⋙
    TopCat.toDeltaGenerated

/-- `nerveSecond` is not a 2-fold Segal space: its space of objects `X_{0,•} = N([1])`
is not essentially constant, the degeneracy `X_{0,0} → X_{0,1}` (two points into three) missing
the nondegenerate edge `0 < 1`.

Catalogue: qt-def-k-monoidal-structure-and-i-fold-delooping. -/
theorem not_isSegalSpace_nerveSecond : ¬ IsSegalSpace nerveSecond := by
  rintro ⟨-, hc⟩
  have hs := surjective_of_weq _ (fun a b hab =>
    eq_of_joined_discrete (Y := Fin 2 →o Fin 2) a b hab)
    (hc 0 (fun _ => op ⦋0⦌) (fun _ => op ⦋1⦌))
  obtain ⟨v, hv⟩ := hs (OrderHom.id : Fin 2 →o Fin 2)
  have e₀ : (show Fin 1 →o Fin 2 from v) 0 = 0 :=
    congrArg (fun w : Fin 2 →o Fin 2 => w 0) hv
  have e₁ : (show Fin 1 →o Fin 2 from v) 0 = 1 :=
    congrArg (fun w : Fin 2 →o Fin 2 => w 1) hv
  exact absurd (e₀.symm.trans e₁) (by decide)

end MonoidalSanity
