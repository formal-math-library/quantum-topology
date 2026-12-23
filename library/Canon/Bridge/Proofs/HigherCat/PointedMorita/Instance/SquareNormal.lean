import Canon.Bridge.Proofs.HigherCat.PointedMorita.Instance.ObjectData
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Instance.SnakeAlgebra

/-!
# The square of a morphism under the coevaluations

Let `M : A → B` and `σM : σA → σB` be edges between points with duals, and `S` a square over the
evaluations.  If some square `T : 1 → σM ⊗ M`, with any sides, has invertible snakes with `S`,
then so does one whose sides are the coevaluations: after making both snakes identities the sides
are determined by the yankings.

## Main results

* `HigherCat.PointedMorita.ObjectDuals.exists_square`: the square.
-/

universe u

open CategoryTheory Simplicial

namespace HigherCat.PointedMorita

open SquareData

namespace ObjectDuals

variable {C : SquareCalculus.{u}} {P : PathClass C}

/-- The pairing of an object with a dual is dual. -/
theorem isDual_pairing {B : C.Ob 0} (D : ObjectDuals P B) :
    (⟨B, D.σB, D.e, D.c, D.src_e, D.tgt_e, D.src_c, D.tgt_c⟩ : Pairing C.toSquareData 0).IsDual :=
  ⟨D.yanking _, D.yanking' _⟩

/-- The square under the coevaluations. -/
theorem exists_square {A B : C.Ob 0} (DA : ObjectDuals P A) (DB : ObjectDuals P B)
    {M σM : C.Ob 1} (M₀ : C.res (vtx ![0]) M = A) (M₁ : C.res (vtx ![1]) M = B)
    (σM₀ : C.res (vtx ![0]) σM = DA.σB) (σM₁ : C.res (vtx ![1]) σM = DB.σB) {S T : C.Mor 1}
    (src_S : C.src S = C.ten M σM) (tgt_S : C.tgt S = C.unit 1)
    (S₀ : C.resM (vtx ![0]) S = DA.e) (S₁ : C.resM (vtx ![1]) S = DB.e)
    (src_T : C.src T = C.unit 1) (tgt_T : C.tgt T = C.ten σM M)
    (snake : ∀ h, C.IsIso (C.comp (C.tenM (C.one M) T) (C.tenM S (C.one M)) h))
    (snake' : ∀ h, C.IsIso (C.comp (C.tenM T (C.one σM)) (C.tenM (C.one σM) S) h)) :
    ∃ T' : C.Mor 1, C.src T' = C.unit 1 ∧ C.tgt T' = C.ten σM M ∧
      C.resM (vtx ![0]) T' = DA.c ∧ C.resM (vtx ![1]) T' = DB.c ∧
      (∀ h, C.comp (C.tenM (C.one M) T') (C.tenM S (C.one M)) h = C.one M) ∧
      (∀ h, C.comp (C.tenM T' (C.one σM)) (C.tenM (C.one σM) S) h = C.one σM) := by
  let D : Pairing C.toSquareData 1 := ⟨M, σM, S, T, src_S, tgt_S, src_T, tgt_T⟩
  obtain ⟨U, hs, ht, -, -, hD⟩ := D.exists_isDual (snake _) (snake' _)
  have e₁ : ∀ h, C.comp (C.tenM (C.one M) (D.slideT U hs ht).T) (C.tenM S (C.one M)) h =
      C.one M := fun _ => hD.snake_eq
  have side : ∀ {X : C.Ob 0} (DX : ObjectDuals P X) (v : ⦋0⦌ ⟶ ⦋1⦌), C.res v M = X →
      C.res v σM = DX.σB → C.resM v S = DX.e → C.resM v (D.slideT U hs ht).T = DX.c := by
    intro X DX v vM vσ vS
    have Ts : C.src (C.resM v (D.slideT U hs ht).T) = C.unit 0 := by
      rw [C.src_resM, (D.slideT U hs ht).src_T, C.res_unit]
    have Tt : C.tgt (C.resM v (D.slideT U hs ht).T) = C.ten DX.σB X := by
      rw [C.tgt_resM, (D.slideT U hs ht).tgt_T, C.res_ten]
      exact congrArg₂ C.ten vσ vM
    have H : C.tgt (C.tenM (C.one M) (D.slideT U hs ht).T) = C.src (C.tenM S (C.one M)) := by
      rw [C.tgt_tenM, C.src_tenM, C.tgt_one, C.src_one, src_S]
      exact (congrArg (C.ten _) (D.slideT U hs ht).tgt_T).trans (C.ten_assoc _ _ _).symm
    obtain ⟨h', e⟩ := resM_comp_eq v H
      (by rw [C.resM_tenM, C.resM_one, vM] :
        C.resM v (C.tenM (C.one M) (D.slideT U hs ht).T) =
          C.tenM (C.one X) (C.resM v (D.slideT U hs ht).T))
      (by rw [C.resM_tenM, C.resM_one, vM, vS] :
        C.resM v (C.tenM S (C.one M)) = C.tenM DX.e (C.one X))
    rw [e₁, C.resM_one, vM] at e
    have k : C.tgt DX.c = C.src (C.tenM (C.one DX.σB) (C.one X)) := by
      rw [C.tenM_one, C.src_one, DX.tgt_c]
    exact ((DX.isDual_pairing.eq_comp_snake _ Ts Tt).trans
      (C.comp_congr rfl (congrArg (C.tenM _) e.symm) _)).trans
        ((C.comp_congr rfl (C.tenM_one _ _) k).trans (C.comp_one' _))
  exact ⟨_, (D.slideT U hs ht).src_T, (D.slideT U hs ht).tgt_T, side DA _ M₀ σM₀ S₀,
    side DB _ M₁ σM₁ S₁, e₁, fun _ => hD.snake'_eq⟩

end ObjectDuals

end HigherCat.PointedMorita
