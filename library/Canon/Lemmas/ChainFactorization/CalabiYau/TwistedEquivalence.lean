/-
Sign twists of the category of an open theory are quasi-equivalences too.
-/
import Canon.Lemmas.ChainFactorization.CalabiYau.SignTwist
import Canon.Lemmas.ChainFactorization.OpenPresentation.HomotopyInverse
import Canon.Lemmas.StatementNotions.OpenModuli.HomotopyEquivalence

/-!
# Other signs

Twisting the operations of an extended category twice by the same signs changes nothing.  So the
functor from open theories to extended categories stays one half of a quasi-equivalence when the
signs of the operations, units and pairings are changed: only examples tell the signs apart.

## Main results

* `ChainFactorization.SignTwist.exists_areHomotopyInverse_twist`
-/

universe u

noncomputable section

namespace ChainFactorization.SignTwist

open CategoryTheory

variable {K : Type u} [Field K] {d : ℤ} {L : Type u} (e p : ℤ)

/-- Twisting twice changes nothing. -/
def twistTwice : twistFunctor e p ⋙ twistFunctor e p ⟶ 𝟭 (UnitalExtendedCalabiYau.{u, u, u} K L d) where
  app Φ :=
    { app := fun _ => LinearMap.id
      app_mem := fun h => h
      d_app := fun _ => rfl
      app_perm := fun _ _ => rfl
      app_comparison := fun _ _ => rfl
      app_act := fun g α x => by
        show ((discTwist e p g).negOnePow : ℤ) • ((discTwist e p g).negOnePow : ℤ) • Φ.act g α x = _
        rw [smul_smul, ← Units.val_mul, ← Int.negOnePow_add, Int.negOnePow_even _ ⟨_, rfl⟩,
          Units.val_one, one_smul]
        rfl }
  naturality _ _ _ := rfl

/-- The twist is its own inverse up to quasi-isomorphism. -/
theorem areHomotopyInverse_twistFunctor :
    AreHomotopyInverse (UnitalExtendedCalabiYau.quasiIso.{u, u, u} (K := K) (Λ := L) (dim := d))
      UnitalExtendedCalabiYau.quasiIso (twistFunctor e p) (twistFunctor e p) := by
  have h : Functor.QuasiIsomorphic UnitalExtendedCalabiYau.quasiIso UnitalExtendedCalabiYau.quasiIso
      (twistFunctor e p ⋙ twistFunctor e p) (𝟭 (UnitalExtendedCalabiYau.{u, u, u} K L d)) :=
    .rel _ _ ⟨fun _ _ _ hf => hf, fun _ _ _ hf => hf, twistTwice e p, fun _ _ =>
      ⟨rfl, fun _ _ h => h, fun z hz => ⟨z, hz, 0, (map_zero _).trans (sub_self z).symm⟩⟩⟩
  exact ⟨fun _ _ _ hf => hf, fun _ _ _ hf => hf, h, h⟩

/-- The twisted category of an open theory is one half of a quasi-equivalence. -/
theorem exists_areHomotopyInverse_twist (K : Type u) [Field K] [CharZero K] (d : ℤ) (L : Type u)
    (e p : ℤ) : ∃ G, AreHomotopyInverse (theoryQuasiIso.{u, u, u, u} K (Open K d L))
      (UnitalExtendedCalabiYau.quasiIso.{u, u, u} (K := K) (Λ := L) (dim := d))
      (TheoryCalabiYau.extendedCategory K d L ⋙ twistFunctor e p) G :=
  ⟨_, StatementNotions.OpenModuli.AreHomotopyInverse.comp
    (areHomotopyInverse_extendedCategory K d L) (areHomotopyInverse_twistFunctor e p)⟩

end ChainFactorization.SignTwist

end
