import Canon.Lemmas.AltlandZirnbauer.DoubledSystem
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Phases as differences of Hamiltonians

The phases of momentum pairs are the differences of gapped Hamiltonians with the same asymptotics:
there is exactly one extension of the phase from momentum pairs to such differences that homotopies
keep, and it is additive over three Hamiltonians.

## Main results

* `AltlandZirnbauer.MomentumPhases.existsUnique_difference`: the phase of a difference.
-/

namespace AltlandZirnbauer

open Filter Topology unitInterval FreeFermion

variable {L : CartanLabel} {d : ℕ}

namespace AsymptoticPair

open ClassSpace

/-- Equal Hamiltonians have the same asymptotics. -/
lemma tendsto_self {V : ClassSpace L} {H : C(MomSpace d, V.carrier →L[ℂ] V.carrier)}
    (h : V.IsAdmissible H) :
    Tendsto (fun k => Ring.inverse (H k) * H k) (cocompact (MomSpace d)) (𝓝 1) :=
  tendsto_nhds_of_eventually_eq (.of_forall fun k => Ring.inverse_mul_cancel _ (h.isUnit k))

/-- Two families, on one copy of the system each. -/
noncomputable def diagMap {V : ClassSpace L} (H H' : C(MomSpace d, V.carrier →L[ℂ] V.carrier)) :
    C(MomSpace d, (V.sum V).carrier →L[ℂ] (V.sum V).carrier) where
  toFun k := diag (H k) (H' k)
  continuous_toFun := by
    have e := (continuous_diag (V := V)).comp (H.continuous.prodMk H'.continuous)
    exact e

lemma isAdmissible_diagMap {V : ClassSpace L} {A B : C(MomSpace d, V.carrier →L[ℂ] V.carrier)}
    (hA : V.IsAdmissible A) (hB : V.IsAdmissible B) : (V.sum V).IsAdmissible (diagMap A B) := by
  have e := isAdmissible_diag hA hB
  exact e

lemma tendsto_diagMap {V : ClassSpace L} {A A' B B' : C(MomSpace d, V.carrier →L[ℂ] V.carrier)}
    (hA : V.IsAdmissible A) (hB : V.IsAdmissible B)
    (h : Tendsto (fun k => Ring.inverse (A k) * A' k) (cocompact (MomSpace d)) (𝓝 1))
    (h' : Tendsto (fun k => Ring.inverse (B k) * B' k) (cocompact (MomSpace d)) (𝓝 1)) :
    Tendsto (fun k => Ring.inverse (diagMap A B k) * diagMap A' B' k) (cocompact (MomSpace d))
      (𝓝 1) := by
  have e := tendsto_diag (fun k => hA.isUnit k) (fun k => hB.isUnit k) h h'
  exact e

/-- Two pairs on a system have a sum on two copies of it. -/
lemma phase_diagMap {V : ClassSpace L} {A A' B B' : C(MomSpace d, V.carrier →L[ℂ] V.carrier)}
    (hA : V.IsAdmissible A) (hA' : V.IsAdmissible A') (hB : V.IsAdmissible B)
    (hB' : V.IsAdmissible B') (hAA') (hBB') :
    phase ⟨V.sum V, diagMap A B, diagMap A' B', isAdmissible_diagMap hA hB,
      isAdmissible_diagMap hA' hB', tendsto_diagMap hA hB hAA' hBB'⟩ =
    phase ⟨V, A, A', hA, hA', hAA'⟩ + phase ⟨V, B, B', hB, hB', hBB'⟩ := by
  refine IsDirectSum.phase_eq ⟨LinearIsometryEquiv.refl ℂ _, fun _ _ _ => rfl, fun _ _ _ => rfl,
    fun _ _ => rfl, fun k v => ?_, fun k v => ?_⟩
  · exact ext_sum (left_diag _ _ _) (right_diag _ _ _)
  · exact ext_sum (left_diag _ _ _) (right_diag _ _ _)

/-- Turning two copies of the system exchanges the Hamiltonians on them, if a third one has the same
asymptotics. -/
lemma phase_diagMap_swap {V : ClassSpace L} {A B C : C(MomSpace d, V.carrier →L[ℂ] V.carrier)}
    (hA : V.IsAdmissible A) (hB : V.IsAdmissible B) (hC : V.IsAdmissible C)
    (hAB : Tendsto (fun k => Ring.inverse (A k) * B k) (cocompact (MomSpace d)) (𝓝 1))
    (hBC : Tendsto (fun k => Ring.inverse (B k) * C k) (cocompact (MomSpace d)) (𝓝 1)) (h) (h') :
    phase ⟨V.sum V, diagMap A B, diagMap B C, isAdmissible_diagMap hA hB,
      isAdmissible_diagMap hB hC, h⟩ =
    phase ⟨V.sum V, diagMap A B, diagMap C B, isAdmissible_diagMap hA hB,
      isAdmissible_diagMap hC hB, h'⟩ := by
  have hsnd : Tendsto Prod.snd (cocompact (I × MomSpace d)) (cocompact (MomSpace d)) :=
    (isProperMap_iff_tendsto_cocompact.1 isProperMap_snd_of_compactSpace).2
  let θ : I → ℝ := fun t => t * (Real.pi / 2)
  have hcs : ∀ x : I × MomSpace d, Real.cos (θ x.1) ^ 2 + Real.sin (θ x.1) ^ 2 = 1 := fun x =>
    Real.cos_sq_add_sin_sq _
  let J : (V.sum V).carrier →L[ℂ] (V.sum V).carrier := quarter
  let G : C(I × MomSpace d, (V.sum V).carrier →L[ℂ] (V.sum V).carrier) :=
    ⟨fun x => turn J (Real.cos (θ x.1)) (Real.sin (θ x.1)) * diagMap B C x.2 *
      turn J (Real.cos (θ x.1)) (-Real.sin (θ x.1)), by
      have e1 := (continuous_turn J).comp (f := fun x : I × MomSpace d =>
        (Real.cos (θ x.1), Real.sin (θ x.1))) (by fun_prop)
      have e2 := (continuous_turn J).comp (f := fun x : I × MomSpace d =>
        (Real.cos (θ x.1), -Real.sin (θ x.1))) (by fun_prop)
      exact (e1.mul ((diagMap B C).continuous.comp continuous_snd)).mul e2⟩
  have hG : ∀ t, (V.sum V).IsAdmissible fun k => G (t, k) := fun t => by
    have e := isAdmissible_turn quarter_mul_quarter inner_quarter
      (fun ε h v => ext_sum (by simp) (by simp)) (fun ε h v => ext_sum (by simp) (by simp))
      (fun h v => ext_sum (by simp) (by simp)) (isAdmissible_diagMap hB hC)
      (Real.cos_sq_add_sin_sq (θ t))
    exact e
  have hu : ∀ k, IsUnit (diagMap B B k) := fun k => isUnit_diag (hB.isUnit k) (hB.isUnit k)
  have hcomm : ∀ (k : MomSpace d) (c s : ℝ), Ring.inverse (diagMap B B k) * turn J c s =
      turn J c s * Ring.inverse (diagMap B B k) := fun k c s => by
    have e : Commute (turn J c s) (diagMap B B k) :=
      ((Commute.one_left _).smul_left _).add_left
        (Commute.smul_left (show Commute J (diag (B k) (B k)) from quarter_mul_diag _ _) _)
    calc _ = Ring.inverse (diagMap B B k) * turn J c s *
          (diagMap B B k * Ring.inverse (diagMap B B k)) := by
          rw [Ring.mul_inverse_cancel _ (hu k), mul_one]
      _ = Ring.inverse (diagMap B B k) * (turn J c s * diagMap B B k) *
          Ring.inverse (diagMap B B k) := by simp only [mul_assoc]
      _ = _ := by rw [e.eq, ← mul_assoc, Ring.inverse_mul_cancel _ (hu k), one_mul]
  have hlim : Tendsto (fun x : I × MomSpace d => Ring.inverse (diagMap A B x.2) * G x)
      (cocompact (I × MomSpace d)) (𝓝 1) := by
    have e1 := (tendsto_diagMap hA hB hAB (tendsto_self hB)).comp hsnd
    have e2 := tendsto_turn (J := J) quarter_mul_quarter inner_quarter
      ((tendsto_diagMap hB hB (tendsto_self hB) hBC).comp hsnd) hcs
    refine tendsto_inverse_mul_trans (fun x => hu x.2) e1 (e2.congr fun x => ?_)
    show turn J _ _ * (Ring.inverse (diagMap B B x.2) * diagMap B C x.2) * turn J _ _ =
      Ring.inverse (diagMap B B x.2) * (turn J _ _ * diagMap B C x.2 * turn J _ _)
    rw [← mul_assoc, ← hcomm, mul_assoc, mul_assoc, mul_assoc]
  refine (homotopic_of_path ((diagMap A B).comp .snd) G (fun _ => isAdmissible_diagMap hA hB) hG
    hlim (fun _ => rfl) ?_ (fun _ => rfl) ?_).phase_eq
  · intro k
    show diagMap B C k = turn J (Real.cos (((0 : I) : ℝ) * (Real.pi / 2)))
      (Real.sin (((0 : I) : ℝ) * (Real.pi / 2))) * diagMap B C k *
      turn J (Real.cos (((0 : I) : ℝ) * (Real.pi / 2))) (-Real.sin (((0 : I) : ℝ) * (Real.pi / 2)))
    simp [turn]
  · intro k
    show diagMap C B k = turn J (Real.cos (((1 : I) : ℝ) * (Real.pi / 2)))
      (Real.sin (((1 : I) : ℝ) * (Real.pi / 2))) * diagMap B C k *
      turn J (Real.cos (((1 : I) : ℝ) * (Real.pi / 2))) (-Real.sin (((1 : I) : ℝ) * (Real.pi / 2)))
    have e : J * diagMap B C k = diagMap C B k * J := quarter_mul_diag _ _
    have e' : J * J = -1 := quarter_mul_quarter
    simp [turn, e, mul_assoc, e']

/-- The phases of three Hamiltonians with the same asymptotics add up. -/
lemma phase_add {V : ClassSpace L} {A B C : C(MomSpace d, V.carrier →L[ℂ] V.carrier)}
    (hA : V.IsAdmissible A) (hB : V.IsAdmissible B) (hC : V.IsAdmissible C) (hAB) (hBC) (hAC) :
    phase ⟨V, A, C, hA, hC, hAC⟩ = phase ⟨V, A, B, hA, hB, hAB⟩ + phase ⟨V, B, C, hB, hC, hBC⟩ := by
  rw [← phase_diagMap hA hB hB hC hAB hBC, phase_diagMap_swap hA hB hC hAB hBC _
    (tendsto_diagMap hA hB hAC (tendsto_self hB)), phase_diagMap hA hC hB hB hAC (tendsto_self hB),
    phase_self, add_zero]

end AsymptoticPair

/-- **Phases of pairs are the differences of Hamiltonians with the same asymptotics.** There is
exactly one way to attach a phase to every two gapped Hamiltonians of one system with the same
asymptotics so that homotopic pairs have one phase and the Hamiltonian and the limit of a momentum
pair have the phase of that pair. These phases add up over direct sums and over three Hamiltonians
with the same asymptotics. -/
theorem MomentumPhases.existsUnique_difference (L : CartanLabel) (d : ℕ) :
    ∃! δ : AsymptoticPair L d → MomentumPhases L d,
      (∀ P Q, P.Homotopic Q → δ P = δ Q) ∧
      (∀ P : MomentumPair L d, δ P.toAsymptoticPair = .mk P) ∧
      (∀ P Q R, P.IsDirectSum Q R → δ P = δ Q + δ R) ∧
      ∀ (V : ClassSpace L) (A B C : C(MomSpace d, V.carrier →L[ℂ] V.carrier)) (hA) (hB) (hC) (hAB)
        (hBC) (hAC),
        δ ⟨V, A, C, hA, hC, hAC⟩ = δ ⟨V, A, B, hA, hB, hAB⟩ + δ ⟨V, B, C, hB, hC, hBC⟩ := by
  refine ⟨AsymptoticPair.phase, ⟨fun _ _ h => h.phase_eq, AsymptoticPair.phase_toAsymptoticPair,
    fun _ _ _ h => h.phase_eq, fun _ _ _ _ hA hB hC hAB hBC hAC =>
      AsymptoticPair.phase_add hA hB hC hAB hBC hAC⟩, fun δ hδ => funext fun P => ?_⟩
  obtain ⟨Q, R, hPQ, hQR⟩ := P.exists_homotopic
  rw [hδ.1 _ _ hPQ, hδ.1 _ _ hQR, hδ.2.1, hPQ.phase_eq, hQR.phase_eq,
    AsymptoticPair.phase_toAsymptoticPair]

end AltlandZirnbauer
