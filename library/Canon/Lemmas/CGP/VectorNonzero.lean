/-
A criterion for the vector of a decorated cobordism to be nonzero.
-/
import Canon.CGP.StateSpace
import Canon.Lemmas.CGP.EmptyGluingRight

/-!
# Nonzero vectors of the universal construction

A pairing with `N` may take, on the decorated cobordisms which have the same values of the
pairing as one given `W`, any one of these values.  So one gluing of `W` with a nonzero value of
`Z` shows that the vector of `W` is not zero.

## Main results

* `CGP.StateSpace.mk_ne_zero_of_isGluing`: a nonzero value on a gluing gives a nonzero vector.
-/

noncomputable section

namespace CGP

variable {r : ℕ} [NeZero r]

/-- If some gluing of `W` with a decorated cobordism `N` to a surface without points has a
nonzero value of `Z`, then the vector `[W]` is not zero. -/
theorem StateSpace.mk_ne_zero_of_isGluing {S E E' : DecoratedSurface r} [IsEmpty E.surface.carrier]
    [IsEmpty E'.surface.carrier] {W : DecoratedCobordism E S} {N : DecoratedCobordism S E'}
    {X : DecoratedCobordism E E'} (hX : W.IsGluing N X) {v : ℂ} (hv : X.IsValue v) (hv0 : v ≠ 0) :
    StateSpace.of W ≠ 0 := by
  classical
  intro h0
  set W' : Filling S := ⟨⟨E, inferInstance⟩, W⟩ with hW'
  have hv' : v ∈ pairingValues N W' :=
    ⟨W, X, DecoratedCobordism.IsDiffeomorphic.refl W, hX, hv⟩
  have hg : ∀ s : Set ℂ, ∃ c, c ∈ s ∨ s = ∅ ∧ c = 0 := fun s => by
    rcases s.eq_empty_or_nonempty with hs | ⟨c, hc⟩
    exacts [⟨0, Or.inr ⟨hs, rfl⟩⟩, ⟨c, Or.inl hc⟩]
  choose g hg using hg
  set z : Filling S → ℂ := fun M =>
    if pairingValues N M = pairingValues N W' then v else g (pairingValues N M) with hz
  have hzp : IsPairing N z := by
    refine fun M => ⟨?_, fun M' h => ?_⟩
    · simp only [hz]
      split_ifs with he
      · exact Or.inl (he ▸ hv')
      · exact hg _
    · have he : pairingValues N ⟨M.1, M'⟩ = pairingValues N M :=
        Set.ext fun c => ⟨fun ⟨Y, X', hd, hY, hc⟩ => ⟨Y, X', h.trans hd, hY, hc⟩,
          fun ⟨Y, X', hd, hY, hc⟩ => ⟨Y, X', h.symm.trans hd, hY, hc⟩⟩
      simp only [hz, he]
  have hker : Finsupp.single W' (1 : ℂ) ∈ stateKernel S := (Submodule.Quotient.mk_eq_zero _).1 h0
  simp only [stateKernel, Submodule.mem_iInf, LinearMap.mem_ker] at hker
  have h := hker ⟨E', inferInstance⟩ N ⟨z, hzp⟩
  have h' : z W' = 0 := ((Finsupp.linearCombination_single ℂ (1 : ℂ) W').trans
    (one_smul ℂ (z W'))).symm.trans h
  simp only [hz, if_true] at h'
  exact hv0 h'

end CGP
