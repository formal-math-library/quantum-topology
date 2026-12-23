import Canon.Lemmas.CobordismLow.Generic.FlatJets
import Canon.Lemmas.CobordismLow.Generic.NullProjection

/-!
# Generic parameters avoid flat jets

For a family of jets depending on a parameter `p` and on unknowns `z`, in which the parameter
moves the jets independently, the parameters for which no jet is flat up to the step `r` are
dense as soon as there are fewer unknowns than `r`: the flat jets lie in countably many sets cut
out by `r` independent equations.

## Main results

* `CobordismLow.dense_setOf_forall_not_isFlatJet`: generic parameters avoid flat jets.
-/

open Module
open scoped ContDiff

namespace CobordismLow

/-- **Generic jets are not flat.** If countably many families of jets have fewer than `r` unknowns
and the parameter moves each independently, then for a dense set of parameters none of their jets
is flat up to the step `r`. -/
theorem dense_setOf_forall_not_isFlatJet {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] {κ : Type*} [Countable κ] {Z : κ → Type*}
    [∀ a, NormedAddCommGroup (Z a)] [∀ a, NormedSpace ℝ (Z a)] [∀ a, FiniteDimensional ℝ (Z a)]
    {r : ℕ} (J : ∀ a, P × Z a → JetSpace r) (U : ∀ a, Set (P × Z a))
    (hdim : ∀ a, finrank ℝ (Z a) < r)
    (hJ : ∀ a, ∀ x ∈ U a, ContDiffAt ℝ 1 (J a) x ∧
      Function.Surjective ((fderiv ℝ (J a) x).comp (ContinuousLinearMap.inl ℝ P (Z a)))) :
    Dense {p : P | ∀ a z, (p, z) ∈ U a → ¬ IsFlatJet r (jetCoeff (J a (p, z)))} := by
  obtain ⟨ι, _, F, hF, hcover⟩ := exists_countable_equations_flatJet r
  refine (dense_setOf_forall_ne_zero (P := P) (Z := fun a : κ × ι => Z a.1)
    (W := fun _ => Fin r → ℝ) (fun a x => F a.2 (J a.1 x))
    (fun a => {x | x ∈ U a.1 ∧ Function.Surjective (fderiv ℝ (F a.2) (J a.1 x))})
    (fun a => by simpa using hdim a.1) ?_).mono ?_
  · rintro ⟨a, i⟩ x ⟨hxU, hxF⟩ -
    obtain ⟨hd, hsurj⟩ := hJ a x hxU
    have h1 : ContDiffAt ℝ 1 (F i) (J a x) := ((hF i).of_le (by simp)).contDiffAt
    refine ⟨h1.comp x hd, ?_⟩
    show Function.Surjective ((fderiv ℝ (F i ∘ J a) x).comp (ContinuousLinearMap.inl ℝ P (Z a)))
    rw [(((h1.differentiableAt one_ne_zero).hasFDerivAt).comp x
      (hd.differentiableAt one_ne_zero).hasFDerivAt).fderiv, ContinuousLinearMap.comp_assoc]
    exact hxF.comp hsurj
  · intro p hp a z hz hflat
    obtain ⟨i, hi0, hisurj⟩ := hcover _ hflat
    exact hp (a, i) z ⟨hz, hisurj⟩ hi0

end CobordismLow
