/-
The matrix of a step beside a still record.
-/
import Canon.Lemmas.BarNatan.ShiftedCircle
import Canon.Lemmas.BarNatan.Union.Product
import Canon.Lemmas.BarNatan.Union.StepCoeff
import Canon.Lemmas.BarNatan.Union.StepUnion

/-!
# The matrix of a step beside a still record

On enhanced states the entries of a step beside a still record are those of the step times the
identity of the record, with the sign of the step and the signs of the unions.

## Main results

* `BarNatan.OrientedTangleDiagram.Union.khovanovCoeff_step_eq`, `khovanovCoeff_step_ne`.
-/

noncomputable section

open CategoryTheory

namespace BarNatan.OrientedTangleDiagram.Union

variable {X X' Y Z Z' : OrientedTangleDiagram []} {st : MovieStep X X'} {tau : MovieStep Z Z'}
  {u : Union X Y Z} {u' : Union X' Y Z'}

/-- **The matrix at one state of the still record.** -/
theorem khovanovCoeff_step_eq
    (heq : ∀ (a : X.State) (a' : X'.State) (t : Y.State)
        (z : Cobordism (X.smoothing a) (X'.smoothing a') →₀ ℤ),
        (CategoryTheory.Quotient.functor (localRel 0)).map (X := Cob3.freeOf (X.smoothing a))
            (Y := Cob3.freeOf (X'.smoothing a')) z = st.entry a a' →
        tau.entry (u.state a t) (u'.state a' t) =
          ((-1 : ℤ) ^ ((X.numNegative + X'.numNegative) * cubeHeight t) * u.stateSign a t *
              u'.stateSign a' t) •
            (CategoryTheory.Quotient.functor (localRel 0)).map
              (X := Cob3.freeOf (Z.smoothing (u.state a t)))
              (Y := Cob3.freeOf (Z'.smoothing (u'.state a' t)))
              (z.mapDomain fun C => (C.disjointUnion (Y.cubeCob t t)).transport
                (u.smoothingIso a t) (u'.smoothingIso a' t)))
    (s : X.State) (t : Y.State) (s' : X'.State) (S : Finset (X.smoothing s).Loop)
    (T : Finset (Y.smoothing t).Loop) (S' : Finset (X'.smoothing s').Loop)
    (T' : Finset (Y.smoothing t).Loop) :
    Cob3l.khovanovCoeff (tau.entry (u.state s t) (u'.state s' t)) (u.loops S T) (u'.loops S' T') =
      (-1) ^ ((X.numNegative + X'.numNegative) * cubeHeight t) * u.stateSign s t *
        u'.stateSign s' t * Cob3l.khovanovCoeff (st.entry s s') S S' *
          if T = T' then 1 else 0 := by
  obtain ⟨z, hz⟩ := Quot.exists_rep (st.entry s s')
  refine (congrArg (fun f => Cob3l.khovanovCoeff f _ _) (heq s s' t z hz)).trans ?_
  refine (Cob3l.khovanovCoeff_zsmul _ _ _ _).trans ((congrArg (_ * ·)
    ((u.khovanovCoeff_mapDomain_disjointUnion u' (Y.cubeCob t t) z S T S' T').trans
      (congrArg₂ (· * ·) (congrArg (fun f => Cob3l.khovanovCoeff f S S') hz)
        (khovanovEntry_cubeCob_self Y t T T')))).trans ?_)
  ring

/-- **The matrix between different states of the still record** is zero. -/
theorem khovanovCoeff_step_ne
    (hne : ∀ (a : X.State) (a' : X'.State) (t t' : Y.State), t ≠ t' →
      tau.entry (u.state a t) (u'.state a' t') = 0)
    (s : X.State) (t : Y.State) (s' : X'.State) (t' : Y.State) (h : t ≠ t')
    (S : Finset (X.smoothing s).Loop) (T : Finset (Y.smoothing t).Loop)
    (S' : Finset (X'.smoothing s').Loop) (T' : Finset (Y.smoothing t').Loop) :
    Cob3l.khovanovCoeff (tau.entry (u.state s t) (u'.state s' t')) (u.loops S T)
        (u'.loops S' T') = 0 := by
  rw [hne s s' t t' h, Cob3l.khovanovCoeff_zero]

end BarNatan.OrientedTangleDiagram.Union
