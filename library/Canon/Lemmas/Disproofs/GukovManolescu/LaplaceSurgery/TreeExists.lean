import Canon.Lemmas.GukovManolescu.TorusPlumbing.Stage
import Canon.Lemmas.Knot.SphereCable

/-!
# Trees of meridians exist

For every tree and every choice of integers there is a link of unknots in the 3-sphere, one for
each vertex, chained along the edges and framed by the integers.

## Main results

* `Disproofs.GukovManolescu.isMeridianTree_withMeridianLink`
* `Disproofs.GukovManolescu.exists_isMeridianTree`

Lemma-level file: no notion of the library is defined here.
-/

open scoped Manifold ContDiff
open Metric Knot Plumbing

noncomputable section

namespace Disproofs.GukovManolescu

/-- A tree of meridians with one more meridian is a tree of meridians. -/
theorem isMeridianTree_withMeridianLink {n : ℕ}
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {T : Tube L} {par : ℕ → ℕ}
    (h : IsMeridianTree L par) (hT : T.PreservesOrientation (Manifold.sphereOrientation 3))
    {j : Fin n} (hj : par n = j) : IsMeridianTree (T.withMeridianLink j) par := by
  intro i hi
  induction i using Fin.lastCases with
  | last =>
    refine ⟨by rw [Fin.val_last, hj]; exact j.isLt,
      T.copy _ fun a t => T.withMeridianLink_castSucc j a t, hT, fun t => ?_⟩
    rw [T.withMeridianLink_last]
    exact congrArg (fun c => T c (0, Complex.exp (t * Complex.I))) (Fin.ext hj.symm)
  | cast a =>
    obtain ⟨hp, U, hU, hL⟩ := h a hi
    exact ⟨hp, U.copy _ fun c t => T.withMeridianLink_castSucc j ⟨c.val, by omega⟩ t, hU,
      fun t => by rw [T.withMeridianLink_castSucc, hL]; rfl⟩

/-- An oriented tube can be given any framings. -/
theorem exists_tube_framing {n : ℕ}
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (T : Tube L)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) (w : Fin n → ℤ) :
    ∃ T' : Tube L, T'.PreservesOrientation (Manifold.sphereOrientation 3) ∧
      ∀ i, (T'.corePair i).sphereLinkingNumber 0 1 = w i :=
  ⟨T.twist fun i => w i - (T.corePair i).sphereLinkingNumber 0 1,
    fun i => (Tube.twist_preserves_iff _).2 (hT i), fun i => by
      rw [Tube.sphereLinkingNumber_corePair_twist_of_preservesOrientation hT]
      ring⟩

/-- **Trees of meridians exist**, with any framings. -/
theorem exists_isMeridianTree (par : ℕ → ℕ) : ∀ n : ℕ, (∀ i, 0 < i → i ≤ n → par i < i) →
    ∀ w : Fin (n + 1) → ℤ,
    ∃ (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1)) (T : Tube L),
      IsMeridianTree L par ∧ (∀ t, L 0 t = SphereTube.greatCircle 0 t) ∧
        T.PreservesOrientation (Manifold.sphereOrientation 3) ∧
          ∀ i, (T.corePair i).sphereLinkingNumber 0 1 = w i := by
  intro n
  induction n with
  | zero =>
    intro _ w
    obtain ⟨T, hT, hw⟩ := exists_tube_framing (SphereTube.tube 0)
      (SphereTube.preservesOrientation_tube 0) w
    exact ⟨_, T, fun i hi => absurd (by omega) hi, fun t => rfl, hT, hw⟩
  | succ n ih =>
    intro hpar w
    obtain ⟨L, T, h, h0, hT, -⟩ := ih (fun i h1 h2 => hpar i h1 (by omega)) fun _ => 0
    let j : Fin (n + 1) := ⟨par (n + 1), hpar _ (by omega) le_rfl⟩
    obtain ⟨T', hT', hw⟩ := exists_tube_framing (T.splitTube j 0 hT)
      (T.preservesOrientation_splitTube j 0 hT) w
    exact ⟨_, T', isMeridianTree_withMeridianLink h hT rfl,
      fun t => (T.withMeridianLink_castSucc j 0 t).trans (h0 t), hT', hw⟩

end Disproofs.GukovManolescu

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
