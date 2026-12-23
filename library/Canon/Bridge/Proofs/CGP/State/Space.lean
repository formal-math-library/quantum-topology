/-
The vector space of a decorated surface as a state space of the other part of the library.
-/
import Canon.Bridge.Proofs.TQFT.UniversalSpaceQuotient
import Canon.CGP.StateSpace
import Canon.Lemmas.CGP.DiffeomorphicEquivalence
import Canon.Other.Proofs.TQFT.NonSemisimple.StateSpace

/-!
# The vector spaces of decorated surfaces in the two parts of the library

When fillings of a decorated surface and the decorated cobordisms out of it translate into states
and tests of a surface of the other part of the library, with every value of a pairing the number of the
translations, the vector space of the surface is the state space.

## Main results

* `CGP.StateSpace.exists_equiv_other`: the spaces are isomorphic, vector to vector.
-/

noncomputable section

open scoped Manifold ContDiff

namespace CGP

variable {r : ℕ} [NeZero r] [r.AtLeastTwo] {S : DecoratedSurface r}
  {S' : Canon.DecoratedSurface r} (P : Canon.StatePairing r)

omit [r.AtLeastTwo] in
/-- The values of a pairing depend on a filling up to diffeomorphism only. -/
theorem pairingValues_eq_of_isDiffeomorphic {E' : DecoratedSurface r}
    (N : DecoratedCobordism S E') {M : Filling S} {M' : DecoratedCobordism M.1.1 S}
    (h : M.2.IsDiffeomorphic M') : pairingValues N ⟨M.1, M'⟩ = pairingValues N M := by
  ext v
  exact ⟨fun ⟨M'', X, h₁, h₂, h₃⟩ => ⟨M'', X, h.trans h₁, h₂, h₃⟩,
    fun ⟨M'', X, h₁, h₂, h₃⟩ => ⟨M'', X, h.symm.trans h₁, h₂, h₃⟩⟩

namespace StateSpace

/-- The vector space of a decorated surface is the state space of its translation. -/
theorem exists_equiv_other
    (Φ : Filling S → Canon.DecoratedCobordism (Canon.DecoratedSurface.empty r) S')
    (Ψ : ∀ E' : {E' : DecoratedSurface r // IsEmpty E'.surface.carrier},
      DecoratedCobordism S E'.1 →
        Canon.DecoratedCobordism S' (Canon.DecoratedSurface.empty r))
    (hne : ∀ (E' : {E' : DecoratedSurface r // IsEmpty E'.surface.carrier})
      (N : DecoratedCobordism S E'.1) M, (pairingValues N M).Nonempty)
    (hval : ∀ E' (N : DecoratedCobordism S E'.1) M, ∀ v ∈ pairingValues N M,
      v = P S' (Ψ E' N) (Φ M))
    (hΦ : ∀ b, ∃ M, ∀ a, P S' a (Φ M) = P S' a b)
    (hΨ : ∀ a, ∃ E' N, ∀ M, P S' (Ψ E' N) (Φ M) = P S' a (Φ M)) :
    ∃ e : StateSpace r S ≃ₗ[ℂ] Canon.decoratedStateSpace P S',
      ∀ (E : DecoratedSurface r) (hE : IsEmpty E.surface.carrier) (M : DecoratedCobordism E S),
        e (StateSpace.of M) = Canon.universalSpace.vector (P S') (Φ ⟨⟨E, hE⟩, M⟩) := by
  let ι := Σ E' : {E' : DecoratedSurface r // IsEmpty E'.surface.carrier},
    Σ N : DecoratedCobordism S E'.1, {z : Filling S → ℂ // IsPairing N z}
  have hker : stateKernel S = ⨅ i : ι, LinearMap.ker (Finsupp.linearCombination ℂ i.2.2.1) := by
    simp only [stateKernel, ι, iInf_sigma]
  obtain ⟨e, he⟩ := Canon.universalSpace.exists_equiv_iInf_ker (fun i : ι => i.2.2.1) (P S') Φ
    (fun ⟨E', N, z, hz⟩ => ⟨Ψ E' N, fun M => hval E' N M _
      ((hz M).1.resolve_right fun h => (hne E' N M).ne_empty h.1)⟩)
    (fun a => by
      obtain ⟨E', N, h⟩ := hΨ a
      refine ⟨⟨E', N, fun M => P S' (Ψ E' N) (Φ M), fun M => ?_⟩, h⟩
      obtain ⟨v, hv⟩ := hne E' N M
      refine ⟨Or.inl (show P S' (Ψ E' N) (Φ M) ∈ pairingValues N M from
          hval E' N M v hv ▸ hv), fun M' hM' => (hval E' N ⟨M.1, M'⟩ v ?_).symm.trans
        (hval E' N M v hv)⟩
      rwa [pairingValues_eq_of_isDiffeomorphic N hM'])
    hΦ
  exact ⟨(Submodule.quotEquivOfEq _ _ hker).trans e, fun E hE M => he ⟨⟨E, hE⟩, M⟩⟩

end StateSpace

end CGP

end
