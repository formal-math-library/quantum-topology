/-
A linear operator with framings has two orientations.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.BorderAlgebra

/-!
# The two orientations of a linear operator

A framing of a linear operator orients its determinant line, and two framings give the same
orientation if their relative sign is one.  So the framings fall into two classes.

## Main result

* `FloerAnalysis.Orientation.natCard_orientations`
-/

open SingularInstanton

namespace FloerAnalysis.Orientation

/-- **A linear operator with a framing has two orientations.** -/
theorem natCard_orientations {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T]
    [Module ℝ T] {D : U → T} {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)}
    (hD : IsLinearMap ℝ fun u : U0 => D u) (hQ : ∀ q ∈ Q0, (fun u => -q u) ∈ Q0)
    (h0 : (fun _ => 0) ∈ Q0) {f : Border U T} (hf : f.IsFraming D U0 T0 Q0) :
    Nat.card (Quot fun f g : {f : Border U T // f.IsFraming D U0 T0 Q0} =>
      relSign D U0 T0 Q0 f.1 g.1 = 1) = 2 := by
  have e : Equivalence fun f g : {f : Border U T // f.IsFraming D U0 T0 Q0} =>
      relSign D U0 T0 Q0 f.1 g.1 = 1 :=
    ⟨fun f => relSign_self f.2 U0.zero_mem T0.zero_mem hD.map_zero,
      fun h => (relSign_comm hD).trans h,
      fun {f g k} h h' => by rw [← relSign_trans hD f.2 g.2 k.2, h, h', one_mul]⟩
  have h1 := isFraming_stabilise h0 hf 1
  let i : Fin (stabilise f 1).n := ⟨f.n, by rw [(stabilise_level f 1).2]; exact f.n.lt_succ_self⟩
  have h2 := relSign_negRow h1 hQ U0.zero_mem T0.zero_mem hD.map_zero i
  have h3 := h1.negRow hQ i
  refine Nat.card_eq_two_iff.2 ⟨Quot.mk _ ⟨_, h3⟩, Quot.mk _ ⟨_, h1⟩, fun h => ?_,
    Set.eq_univ_of_forall fun x => Quot.inductionOn x fun g => ?_⟩
  · have h4 := (Equivalence.quot_mk_eq_iff e _ _).1 h
    rw [h2] at h4
    omega
  · have h4 := relSign_trans hD g.2 h1 g.2
    rw [relSign_comm hD (f := stabilise f 1), e.refl g] at h4
    rcases mul_self_eq_one_iff.1 h4 with h5 | h5
    · exact .inr (Quot.sound h5)
    · refine .inl (Quot.sound ?_)
      rw [← relSign_trans hD g.2 h1 h3, h5, relSign_comm hD, h2, neg_mul_neg, one_mul]

end FloerAnalysis.Orientation
