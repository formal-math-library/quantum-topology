import Canon.CategoryTheory.Monoidal.Center
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Basic

namespace CategoryTheory.CenterEndReadingProbe

universe u

open MonoidalCategory Opposite Limits

section Discrete

variable {G : Type u} [Group G]

/-- The discrete monoidal category of a group, with `X* = X⁻¹`. -/
local instance probeExactPairing (X : Discrete G) : ExactPairing X ⟨X.as⁻¹⟩ where
  coevaluation' := Discrete.eqToHom (show (1 : G) = X.as * X.as⁻¹ from (mul_inv_cancel _).symm)
  evaluation' := Discrete.eqToHom (show X.as⁻¹ * X.as = (1 : G) from inv_mul_cancel _)
  coevaluation_evaluation' := Subsingleton.elim _ _
  evaluation_coevaluation' := Subsingleton.elim _ _

/-- The discrete monoidal category of a group is right rigid. -/
local instance probeRightRigid : RightRigidCategory (Discrete G) where
  rightDual X := { rightDual := ⟨X.as⁻¹⟩ }

/-- The end `∫_N (N ⊗ -) ⊗ N*` does not exist in the discrete category of `Perm (Fin 3)`, just
as the coend does not (`not_hasCoend_regularBimoduleAction_perm`): a wedge would force
`X = N X N⁻¹` for all `N`. -/
theorem not_hasEnd_regularBimoduleAction_perm :
    ¬ HasEnd (regularBimoduleActionFunctor (Discrete (Equiv.Perm (Fin 3)))) := by
  intro _
  have h₁ := Discrete.eq_of_hom
    ((end_.π (regularBimoduleActionFunctor (Discrete (Equiv.Perm (Fin 3)))) ⟨1⟩).app
      ⟨Equiv.swap 0 1⟩)
  have h₂ := Discrete.eq_of_hom
    ((end_.π (regularBimoduleActionFunctor (Discrete (Equiv.Perm (Fin 3))))
      ⟨Equiv.swap 1 2⟩).app ⟨Equiv.swap 0 1⟩)
  have h : (1 * Equiv.swap 0 1 * 1⁻¹ : Equiv.Perm (Fin 3)) =
      Equiv.swap 1 2 * Equiv.swap 0 1 * (Equiv.swap 1 2)⁻¹ := h₁.symm.trans h₂
  revert h
  decide

section Comm

variable {A : Type u} [CommGroup A]

/-- The coend exists in the discrete category of a commutative group (the same construction as
`hasCoend_regularBimoduleAction_discrete` in the file of checks, restated here). -/
theorem hasCoend_discrete : HasCoend (regularBimoduleActionFunctor (Discrete A)) := by
  let c : Cowedge (regularBimoduleActionFunctor (Discrete A)) :=
    Cowedge.mk (𝟭 _)
      (fun N => { app := fun X => Discrete.eqToHom
                    (show N.as * X.as * N.as⁻¹ = X.as by rw [mul_inv_cancel_comm]) })
      (fun _ _ _ => NatTrans.ext (funext fun _ => Subsingleton.elim _ _))
  refine HasColimit.mk ⟨c, Multicofork.IsColimit.mk _
    (fun s => { app := fun X => Discrete.eqToHom
                  (show X.as = (s.pt.obj X).as from
                    (show (1 : A) * X.as * 1⁻¹ = X.as by rw [one_mul, inv_one, mul_one]).symm.trans
                      (Discrete.eq_of_hom ((s.π ⟨1⟩).app X))) })
    (fun _ _ => NatTrans.ext (funext fun _ => Subsingleton.elim _ _))
    (fun _ _ _ => NatTrans.ext (funext fun _ => Subsingleton.elim _ _))⟩

/-- The end `∫_N (N ⊗ -) ⊗ N*` exists in the discrete category of a commutative group: since
`N X N⁻¹ = X`, the identity functor with identity projections is a limit wedge. -/
theorem hasEnd_discrete : HasEnd (regularBimoduleActionFunctor (Discrete A)) := by
  let c : Wedge (regularBimoduleActionFunctor (Discrete A)) :=
    Wedge.mk (𝟭 _)
      (fun N => { app := fun X => Discrete.eqToHom
                    (show X.as = N.as * X.as * N.as⁻¹ by rw [mul_inv_cancel_comm]) })
      (fun _ _ _ => NatTrans.ext (funext fun _ => Subsingleton.elim _ _))
  refine HasLimit.mk ⟨c, Multifork.IsLimit.mk _
    (fun s => { app := fun X => Discrete.eqToHom
                  ((Discrete.eq_of_hom ((s.ι ⟨1⟩).app X)).trans
                    (show (1 : A) * X.as * 1⁻¹ = X.as by rw [one_mul, inv_one, mul_one])) })
    (fun _ _ => NatTrans.ext (funext fun _ => Subsingleton.elim _ _))
    (fun _ _ _ => NatTrans.ext (funext fun _ => Subsingleton.elim _ _))⟩

attribute [local instance] hasCoend_discrete hasEnd_discrete

/-- In the discrete category of a commutative group the end reading is the identity functor,
as the coend reading is (`regularObjectAction_discrete_iso_id`). -/
theorem end_discrete_iso_id :
    Nonempty (end_ (regularBimoduleActionFunctor (Discrete A)) ≅ 𝟭 _) :=
  ⟨NatIso.ofComponents
    (fun X => Discrete.eqToIso
      ((Discrete.eq_of_hom
        ((end_.π (regularBimoduleActionFunctor (Discrete A)) ⟨1⟩).app X)).trans
          (show (1 : A) * X.as * 1⁻¹ = X.as by rw [one_mul, inv_one, mul_one])))
    (fun _ => Subsingleton.elim _ _)⟩

/-- So, in the discrete category of a commutative group, the module's `regularObjectAction` (the
coend) and the end reading are isomorphic: this object does not tell them apart. -/
theorem regularObjectAction_iso_end_discrete :
    Nonempty (regularObjectAction (Discrete A) ≅
      end_ (regularBimoduleActionFunctor (Discrete A))) :=
  ⟨NatIso.ofComponents
    (fun X => Discrete.eqToIso
      (((Discrete.eq_of_hom
        ((coend.ι (regularBimoduleActionFunctor (Discrete A)) ⟨1⟩).app X)).symm.trans
          (Discrete.eq_of_hom
            ((end_.π (regularBimoduleActionFunctor (Discrete A)) ⟨1⟩).app X)).symm)))
    (fun _ => Subsingleton.elim _ _)⟩

end Comm

end Discrete

end CategoryTheory.CenterEndReadingProbe
