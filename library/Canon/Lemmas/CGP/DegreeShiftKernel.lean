/-
Degree shifts preserve the kernel of the universal construction.
-/
import Canon.CGP.StateSpace
import Canon.Lemmas.CGP.DegreeShiftGluing
import Canon.Lemmas.CGP.DiffeomorphicEquivalence

/-!
# Degree shifts and the kernel of the pairing

A gluing of the degree shift of `M` with `N` is a gluing of `M` with a shift of `N`, and degree
shifts keep diffeomorphisms, so the pairing of `N` with the shift of `M` is the pairing of the
shift of `N` with `M`.  So a formal combination which pairs to zero with all `N` still does after
all its terms are shifted by the same function on the components.

## Main results

* `CGP.DecoratedCobordism.IsDiffeomorphic.degreeShift`: degree shifts keep diffeomorphisms.
* `CGP.pairingValues_degreeShift`: the values of the pairing with a degree shift.
* `CGP.Filling.degreeShift`: the degree shift of a filling.
* `CGP.stateKernel_le_comap_degreeShift`: degree shifts preserve the kernel of the pairing.
-/

open AlgebraicTopology

noncomputable section

namespace CGP

variable {r : ℕ} [NeZero r]

/-- Diffeomorphic decorated cobordisms stay diffeomorphic after the same degree shift. -/
theorem DecoratedCobordism.IsDiffeomorphic.degreeShift {S S' : DecoratedSurface r}
    {M M' : DecoratedCobordism S S'} (h : M.IsDiffeomorphic M')
    (φ : Fin S'.numComponentsB → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    (M.degreeShift φ).IsDiffeomorphic (M'.degreeShift φ) := by
  obtain ⟨ψ, hψ, hfig, ⟨ι, hι, hιψ, hc⟩, hw⟩ := h
  refine ⟨ψ, hψ, hfig, ⟨ι, hι, hιψ, ?_⟩, hw⟩
  refine (map_add _ _ _).trans (congrArg₂ (· + ·) hc
    ((relativeCohomology.map_coboundaryClass ℤ M.graph.eq_of_joined_basePoints _ _ _ _).trans
      (relativeCohomology.coboundaryClass_congr ℤ _ ?_)))
  rintro x (⟨y, -, hy⟩ | ⟨y, -, hy⟩)
  · show M'.outFunction φ (ι x) = M.outFunction φ x
    rw [M.outFunction_inEnd φ hy,
      M'.outFunction_inEnd φ (y := y) (by rw [hιψ, ← hy, hψ.apply_inEnd])]
  · show M'.outFunction φ (ι x) = M.outFunction φ x
    rw [M.outFunction_outEnd φ hy,
      M'.outFunction_outEnd φ (y := y) (by rw [hιψ, ← hy, hψ.apply_outEnd])]

/-- The degree shift of a decorated cobordism to `S` from a surface without points. -/
def Filling.degreeShift {S : DecoratedSurface r}
    (φ : Fin S.numComponentsB → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (W : Filling S) : Filling S :=
  ⟨W.1, DecoratedCobordism.degreeShift W.2 φ⟩

/-- The values of the pairing of `N` with the degree shift of `W` are those of the pairing of
the shift of `N` with `W`. -/
theorem pairingValues_degreeShift {S E' : DecoratedSurface r}
    (φ : Fin S.numComponentsB → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (N : DecoratedCobordism S E') (W : Filling S) :
    pairingValues N (W.degreeShift φ) = pairingValues (N.inShift (-φ)) W := by
  ext v
  constructor
  · rintro ⟨M'', X, hd, hg, hv⟩
    refine ⟨DecoratedCobordism.degreeShift M'' (-φ), X, ?_,
      (DecoratedCobordism.isGluing_degreeShift_iff N φ).1 ?_, hv⟩
    · have hd' := hd.degreeShift (-φ)
      simp only [Filling.degreeShift, DecoratedCobordism.degreeShift_degreeShift, add_neg_cancel,
        DecoratedCobordism.degreeShift_zero] at hd'
      exact hd'
    · have e : DecoratedCobordism.degreeShift (DecoratedCobordism.degreeShift M'' (-φ)) φ =
          M'' := by
        erw [DecoratedCobordism.degreeShift_degreeShift, neg_add_cancel,
          DecoratedCobordism.degreeShift_zero]
      exact e.symm ▸ hg
  · rintro ⟨M', X, hd, hg, hv⟩
    exact ⟨DecoratedCobordism.degreeShift M' φ, X, hd.degreeShift φ,
      (DecoratedCobordism.isGluing_degreeShift_iff N φ).2 hg, hv⟩

/-- Shifting all terms of a formal combination by the same function on the components of `S`
preserves the kernel of the pairing. -/
theorem stateKernel_le_comap_degreeShift (S : DecoratedSurface r)
    (φ : Fin S.numComponentsB → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    stateKernel S ≤ (stateKernel S).comap (Finsupp.lmapDomain ℂ ℂ (Filling.degreeShift φ)) := by
  refine fun a ha => Submodule.mem_comap.2 ?_
  simp only [stateKernel, Submodule.mem_iInf, LinearMap.mem_ker] at ha ⊢
  intro E' N z
  rw [Finsupp.lmapDomain_apply, Finsupp.linearCombination_mapDomain]
  refine ha E' (N.inShift (-φ)) ⟨fun W => z.1 (W.degreeShift φ), fun W => ⟨?_, fun M' h => ?_⟩⟩
  · rw [← pairingValues_degreeShift φ N W]
    exact (z.2 (W.degreeShift φ)).1
  · exact (z.2 (W.degreeShift φ)).2 (M'.degreeShift φ) (h.degreeShift φ)

end CGP
