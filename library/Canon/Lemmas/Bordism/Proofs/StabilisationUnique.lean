/-
Stabilisations of a connected bordism do not depend on the balls.
-/
import Canon.Bordism.StablyDiffeomorphic.Proofs.SemisimpleInvariance
import Canon.Bordism.StablyDiffeomorphic.Proofs.SurgeryMap
import Canon.Lemmas.Bordism.StableInvariance.SumUnique
import Canon.Lemmas.HandleCalculus.Proofs.Stable.Stabilisation

/-!
# Stabilisations of connected bordisms are unique

By the disc theorem a connected sum of a connected bordism with `S² × S²` does not depend on the
balls along which it is formed.  So `W # n(S² × S²)` is one bordism, up to equivalence, and two
connected bordisms are stably diffeomorphic if and only if these bordisms are equivalent for
some `n`.

## Main results

* `BordismB.IsStabilisation.unique`
* `BordismB.isStablyDiffeomorphic_iff_forall_equiv`
-/

open HandleCalculus

noncomputable section

namespace BordismB

variable {A B : ClosedOrientedManifold 3} {W W' V V' : BordismB A B} {n : ℕ}

/-- A connected sum of a connected bordism with `S² × S²` does not depend on the balls. -/
theorem IsSphereProductSum.unique [ConnectedSpace W.carrier] (h : W.IsSphereProductSum V)
    (h' : W.IsSphereProductSum V') : V.Equiv V' := by
  obtain ⟨S, ψ, hψ, hs⟩ := h
  have := connectedSpace_of_sphereProduct ψ
  obtain ⟨_, _, _, _, hd⟩ := h'.exists_sumData_model ψ hψ
  exact interiorSum_unique hs hd.isInteriorSum

/-- **Stabilisations of a connected bordism are unique**: wherever the sums with `S² × S²` are
formed, the results are equivalent. -/
theorem IsStabilisation.unique [ConnectedSpace W.carrier] (h : IsStabilisation n W V)
    (h' : IsStabilisation n W V') : V.Equiv V' := by
  induction n generalizing V V' with
  | zero => exact h.symm.trans h'
  | succ n ih =>
    obtain ⟨U, hU, hV⟩ := h
    obtain ⟨U', hU', hV'⟩ := h'
    have := IsStabilisation.connectedSpace hU'
    exact (hV.of_equiv_left (ih hU hU')).unique hV'

/-- **Stable diffeomorphism of connected bordisms** does not depend on the balls: for some `n` the
connected sums with `n` copies of `S² × S²`, wherever they are formed, are equivalent. -/
theorem isStablyDiffeomorphic_iff_forall_equiv [ConnectedSpace W.carrier]
    [ConnectedSpace W'.carrier] : W.IsStablyDiffeomorphic W' ↔
      ∃ n, ∀ V V', IsStabilisation n W V → IsStabilisation n W' V' → V.Equiv V' := by
  constructor
  · rintro ⟨n, U, U', hU, hU', h⟩
    exact ⟨n, fun V V' hV hV' => (hV.unique hU).trans (h.trans (hU'.unique hV'))⟩
  · rintro ⟨n, h⟩
    obtain ⟨x, hx⟩ := exists_isInteriorPoint W
    obtain ⟨x', hx'⟩ := exists_isInteriorPoint W'
    obtain ⟨V, hV, -⟩ := exists_stabilisation hx n
    obtain ⟨V', hV', -⟩ := exists_stabilisation hx' n
    exact ⟨n, V, V', hV, hV', h V V' hV hV'⟩

end BordismB

end
