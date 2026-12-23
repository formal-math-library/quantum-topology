import Canon.Lemmas.HigherCat.WeakEquivalence

/-!
# Homotopies of constant sections from edges

An edge of a simplicial set gives a homotopy between the two sections of a projection from a
product with it that are constant at its ends.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

universe u

namespace CobordismLow

open HigherCat

section General

variable {X S : SSet.{u}}

/-- An edge from `s` to `t` in `S` gives a homotopy between the two sections `x ↦ (x, s)` and
`x ↦ (x, t)` of the projection `X × S ⟶ X`. -/
theorem mk_lift_const_eq_of_edge {s t : S _⦋0⦌} (e : SSet.Edge s t) :
    HomotopyClass.mk (lift (𝟙 X) (SSet.const s)) =
      HomotopyClass.mk (lift (𝟙 X) (SSet.const t)) :=
  HomotopyClass.mk_eq_of_homotopy
    { h := X ◁ SSet.yonedaEquiv.symm e.edge
      h₀ := CartesianMonoidalCategory.hom_ext _ _ rfl
        ((SSet.const_comp (X := X) (SSet.stdSimplex.obj₀Equiv.symm 0)
          (SSet.yonedaEquiv.symm e.edge)).trans (congrArg SSet.const (by
            refine Eq.trans ?_ e.src_eq
            refine congrArg (fun f : ⦋0⦌ ⟶ ⦋1⦌ => S.map f.op e.edge) ?_
            ext i
            fin_cases i
            rfl)))
      h₁ := CartesianMonoidalCategory.hom_ext _ _ rfl
        ((SSet.const_comp (X := X) (SSet.stdSimplex.obj₀Equiv.symm 1)
          (SSet.yonedaEquiv.symm e.edge)).trans (congrArg SSet.const (by
            refine Eq.trans ?_ e.tgt_eq
            refine congrArg (fun f : ⦋0⦌ ⟶ ⦋1⦌ => S.map f.op e.edge) ?_
            ext i
            fin_cases i
            rfl)))
      rel := CartesianMonoidalCategory.hom_ext _ _
        (by
          ext _ ⟨⟨_, hx⟩, _⟩
          simp at hx)
        (by
          ext _ ⟨⟨_, hx⟩, _⟩
          simp at hx) }

end General

end CobordismLow
