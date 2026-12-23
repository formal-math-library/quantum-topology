import Canon.Lemmas.BMW.MarkovModel.Base
import Canon.Lemmas.BMW.MarkovModel.Step

/-!
# Systems of walk projections of all lengths

If the loop value and `q - q⁻¹` are not zero and the parameters admit a walk graph, then a model
has systems of walk idempotents of all lengths, with the same idempotents, each obtained from the
one before by the frame of an ideal of the basic construction.

## Main results

* `BMW.MarkovModel.exists_systems`: the systems.
-/

namespace BMW

namespace MarkovModel

variable {r q : ℂˣ} {B : Type*} [Ring B] [Algebra ℂ B] (M : MarkovModel r q B)

/-- **Systems of walk idempotents of all lengths**, all with the same idempotents, which beyond
one strand are the new ones of frames of the ideals of the basic construction. -/
theorem exists_systems (Γ : WalkGraph r q) (hx : loop r q ≠ 0) (hη : eta q ≠ 0) :
    ∃ S : ∀ n, M.System Γ n, (∀ n k a (t : Γ.Walk k a), k ≤ n → (S n).P t = (S k).P t) ∧
      ∀ m, ∃ F : M.IdealFrame (S (m + 1)), ∀ k a (t : Γ.Walk k a),
        (S (m + 2)).P t = F.nextP t := by
  obtain ⟨S₁⟩ := M.exists_system_one Γ hx hη
  choose F next hnext using fun n (S : M.System Γ (n + 1)) => S.exists_succ hx hη
  let T : ∀ n, M.System Γ (n + 1) := fun n => Nat.rec S₁ next n
  let S : ∀ n, M.System Γ n := fun n =>
    match n with
    | 0 => S₁.restrict (Nat.zero_le 1)
    | n + 1 => T n
  have hstep : ∀ n k a (t : Γ.Walk k a), k ≤ n → (S (n + 1)).P t = (S n).P t := by
    rintro (_ | n) k a t hk
    · rfl
    · exact (hnext n (T n) k a t).trans ((F n (T n)).nextP_of_le t hk)
  refine ⟨S, fun n k a t hk => ?_, fun m => ⟨F m (T m), hnext m (T m)⟩⟩
  induction n with
  | zero => obtain rfl := Nat.le_zero.mp hk; rfl
  | succ n ih =>
    rcases hk.lt_or_eq with hk' | rfl
    · rw [hstep n k a t (Nat.lt_succ_iff.mp hk'), ih (Nat.lt_succ_iff.mp hk')]
    · rfl

/-- A system of every length. -/
theorem exists_system (Γ : WalkGraph r q) (hx : loop r q ≠ 0) (hη : eta q ≠ 0) (n : ℕ) :
    Nonempty (M.System Γ n) :=
  (M.exists_systems Γ hx hη).elim fun S _ => ⟨S n⟩

end MarkovModel

end BMW
