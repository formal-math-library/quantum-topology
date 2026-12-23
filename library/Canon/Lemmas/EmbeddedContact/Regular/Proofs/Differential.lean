/-
The differential of embedded contact homology counts the currents of index one.
-/
import Canon.Lemmas.EmbeddedContact.Index.Unique
import Canon.Lemmas.EmbeddedContact.Regular.Generic
import Canon.Lemmas.InstantonFloer.Closed.Proofs.FrameExists
import Canon.Lemmas.MonopoleFloer.Complex.Cancel

/-!
# The differential of embedded contact homology

For a generic almost complex structure there are finitely many currents of index one between two
orbit sets, up to translation, and the differential takes an orbit set to the sum of the others with
these numbers, modulo two, as coefficients.

## Main result

* `EmbeddedContact.exists_isGδ_differential_single`
-/

open Manifold3 Set
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {o : Manifold.Orientation (𝓡 3) M}

/-- The currents of index one from `p` to `m` are those that the library counts, as each current has
exactly one index. -/
theorem unparametrisedModuli_eq {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x} (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (hJ : IsCompatibleStructure α J)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (p m : Set M →₀ ℕ) :
    unparametrisedModuli α J p m =
      {P | ∃ 𝒞, HasECHIndex α J p m 𝒞 1 ∧ P = range fun c : ℝ => translate c 𝒞} := by
  ext P
  constructor
  · rintro ⟨𝒞, ⟨-, h⟩, rfl⟩
    exact ⟨𝒞, (h 1).2 rfl, rfl⟩
  · rintro ⟨𝒞, h, rfl⟩
    have h1 : IsCurrent α J p m 𝒞 := by
      obtain ⟨-, ψ, -, -, u, hu, -⟩ := h
      exact ⟨u, hu⟩
    exact ⟨𝒞, ⟨h1, fun I => ⟨fun hI => (existsUnique_hasECHIndex hα hn hJ he h1).unique hI h,
      fun hI => hI ▸ h⟩⟩, rfl⟩

/-- **The differential counts currents of index one.**  For a generic compatible almost complex
structure the currents of index one from the orbit set `p` to the orbit set `m` are finite in number
up to translation, and this number modulo two is the coefficient of `m` in the image of `p`. -/
theorem exists_isGδ_differential_single (hα : IsContactForm o α) (hn : IsNondegenerateReeb α) :
    ∃ G : Set {J : HeegaardFloer.EndomorphismField (𝓡 3) M // IsCompatibleStructure α J},
      IsGδ G ∧ Dense G ∧ ∀ J ∈ G, ∀ Γ, ∀ p m : Generator α Γ, ∃ S : Finset (Set (Set (ℝ × M) →₀ ℕ)),
        (∀ P, P ∈ S ↔ ∃ 𝒞, HasECHIndex α J.1 p.1 m.1 𝒞 1 ∧ P = range fun c : ℝ => translate c 𝒞) ∧
          differential α J.1 Γ (Finsupp.single p 1) m = (S.card : ZMod 2) := by
  obtain ⟨f⟩ := InstantonFloer.Closed.nonempty_orientedFrame_of_compactSpace o
  obtain ⟨G, hG, hd, h⟩ := exists_isGδ_clauses hα hn f.isFrame
  refine ⟨G, hG, hd, fun J hJ Γ p m => ?_⟩
  have hfin := ((h J hJ).2.2 Γ).1
  refine ⟨((hfin p).2 m).toFinset, fun P => ?_, ?_⟩
  · rw [Finite.mem_toFinset, unparametrisedModuli_eq hα hn J.2 f.isFrame, mem_ofPred_eq]
  · rw [← ncard_eq_toFinset_card _ ((hfin p).2 m)]
    refine MonopoleFloer.matrixEndomorphism_single_apply ((hfin p).1.subset fun y hy => ?_) m
    by_contra h0
    exact hy (by simp [countModTwo, not_nonempty_iff_eq_empty.1 h0])

end EmbeddedContact
