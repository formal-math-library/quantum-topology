import Canon.CobordismLurie.MappingSpaceAction
import Canon.Lemmas.HigherCat.Equivariant
import Canon.Lemmas.HigherCat.DiscreteAction
import Mathlib.Algebra.Group.Action.End
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Tests for the conjugation action on a mapping space

Evaluation commutes with the actions, the fixed maps are the equivariant ones, and for
permutations acting on finite sets the values are computed.
-/

namespace CobordismLurie.MappingSpaceActionSanity

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat

universe u

/-- Evaluation commutes with the actions: the value of `g • a` at `g • p` is `g` applied to the
value of `a` at `p`. -/
theorem conj_evaluation (G P Y : SSet.{u}) [GrpObj G] [ModObj G P] [ModObj G Y]
    (n : SimplexCategoryᵒᵖ) (g : G.obj n) (a : ((ihom P).obj Y).obj n) (p : P.obj n) :
    letI := mappingSpaceModObj G P Y
    (smulApp G ((ihom P).obj Y) g a).app n (𝟙 n) (smulApp G P g p) =
      smulApp G Y g (a.app n (𝟙 n) p) := by
  change smulApp G Y (G.map (𝟙 n) g)
    (a.app n (𝟙 n) (smulApp G P (invApp G (G.map (𝟙 n) g)) (smulApp G P g p))) = _
  rw [Functor.map_id_apply, ← mulApp_smulApp, invApp_mulApp, oneApp_smulApp]

/-- A map is fixed by the conjugation action exactly when it is equivariant. -/
theorem conj_fixed_iff (G P Y : SSet.{u}) [GrpObj G] [ModObj G P] [ModObj G Y] (f : P ⟶ Y) :
    letI := mappingSpaceModObj G P Y
    (∀ (n : SimplexCategoryᵒᵖ) (g : G.obj n),
      smulApp G ((ihom P).obj Y) g (Functor.HomObj.ofNatTrans f) = Functor.HomObj.ofNatTrans f) ↔
      IsModHom G f := by
  rw [isModHom_iff_smulApp]
  constructor
  · intro h n g p
    have e := conj_evaluation G P Y n g (Functor.HomObj.ofNatTrans f) p
    rw [h n g] at e
    exact e
  · intro h n g
    refine Functor.HomObj.ext (funext fun c => funext fun b => ?_)
    ext p
    change smulApp G Y (G.map b g) (f.app c (smulApp G P (invApp G (G.map b g)) p)) = f.app c p
    rw [h, ← mulApp_smulApp, mulApp_invApp, oneApp_smulApp]

/-- For a discrete group acting on two sets, `γ` sends a function `f` to
`s ↦ γ • f (γ⁻¹ • s)`. -/
theorem conj_discrete (Γ S T : Type u) [Group Γ] [MulAction Γ S] [MulAction Γ T] (f : S → T)
    (n : SimplexCategoryᵒᵖ) (γ : Γ) (s : S) :
    letI := mappingSpaceModObj (discreteSSet Γ) (discreteSSet S) (discreteSSet T)
    discreteSSet.toPoint ((smulApp (discreteSSet Γ)
        ((ihom (discreteSSet S)).obj (discreteSSet T)) (discreteSSet.ofPoint n γ)
        (Functor.HomObj.ofNatTrans (discreteSSetMap f))).app n (𝟙 n)
          (discreteSSet.ofPoint n s)) = γ • f (γ⁻¹ • s) :=
  rfl

/-- The transposition of the booleans moves the constant map at true to the constant map at
false, in every dimension. -/
theorem conj_swap_const (n : SimplexCategoryᵒᵖ) :
    letI := mappingSpaceModObj (discreteSSet (Equiv.Perm Bool)) (discreteSSet Bool)
      (discreteSSet Bool)
    discreteSSet.toPoint ((smulApp (discreteSSet (Equiv.Perm Bool))
        ((ihom (discreteSSet Bool)).obj (discreteSSet Bool))
        (discreteSSet.ofPoint n (Equiv.swap true false))
        (Functor.HomObj.ofNatTrans (discreteSSetMap fun _ : Bool => true))).app n (𝟙 n)
          (discreteSSet.ofPoint n true)) = false :=
  (conj_discrete (Equiv.Perm Bool) Bool Bool _ n (Equiv.swap true false) true).trans (by decide)

/-- The source is moved by the inverse: the three-cycle `0 ↦ 1 ↦ 2 ↦ 0` sends the function that
is `1` at `0` and `0` elsewhere to one with the value `2` at `1`. -/
theorem conj_cycle (n : SimplexCategoryᵒᵖ) :
    letI := mappingSpaceModObj (discreteSSet (Equiv.Perm (Fin 3))) (discreteSSet (Fin 3))
      (discreteSSet (Fin 3))
    discreteSSet.toPoint ((smulApp (discreteSSet (Equiv.Perm (Fin 3)))
        ((ihom (discreteSSet (Fin 3))).obj (discreteSSet (Fin 3)))
        (discreteSSet.ofPoint n (finRotate 3))
        (Functor.HomObj.ofNatTrans (discreteSSetMap fun s : Fin 3 =>
          if s = 0 then (1 : Fin 3) else 0))).app n (𝟙 n) (discreteSSet.ofPoint n 1)) = 2 :=
  (conj_discrete (Equiv.Perm (Fin 3)) (Fin 3) (Fin 3) _ n (finRotate 3) 1).trans (by decide)

end CobordismLurie.MappingSpaceActionSanity
