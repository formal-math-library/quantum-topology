/-
Maps of state spaces of the other part of the library used to compare the graded theories.
-/
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.Monoidal
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.StateMaps

/-!
# Maps of state spaces at a level not divisible by four

Commuting squares of cobordisms give commuting squares of maps, and relabellings give
isomorphisms.

## Main results

* `Canon.IsStatePairing.comp_eq_comp_of_isComposite`.
* `Canon.IsStatePairing.exists_isStateSpaceMap_relabel_equiv`.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon

open DecoratedCobordism DecoratedSurface

variable {r : ℕ} [r.AtLeastTwo] {P : StatePairing r} (hP : IsStatePairing P) (hr : ¬ 4 ∣ r)
  {A B C D S T : DecoratedSurface r}

include hP hr

/-- At a level not divisible by `4` every cobordism has a map of state spaces. -/
theorem IsStatePairing.exists_isStateSpaceMap_of_not_dvd (K : DecoratedCobordism S T) :
    ∃ f, IsStateSpaceMap P K f :=
  hP.exists_isStateSpaceMap (existsUnique_isZValue_of_not_dvd hr)
    (fun _ _ _ _ h h' ↦ h.isDiffeomorphic h')
    (fun _ _ _ _ _ _ _ h₁ h₂ h₃ h₄ ↦
      IsComposite.isDiffeomorphic_assoc (fun h h' ↦ h.isDiffeomorphic h') h₁ h₂ h₃ h₄) K

/-- At a level not divisible by `4` composites induce composites. -/
theorem IsStatePairing.isStateSpaceMap_comp_of_not_dvd {K : DecoratedCobordism A B}
    {K' : DecoratedCobordism B C} {K'' : DecoratedCobordism A C} {f g h}
    (hc : IsComposite K K' K'') (hf : IsStateSpaceMap P K f) (hg : IsStateSpaceMap P K' g)
    (hh : IsStateSpaceMap P K'' h) : h = g ∘ₗ f :=
  hP.isStateSpaceMap_comp (existsUnique_isZValue_of_not_dvd hr)
    (fun _ _ _ _ _ _ _ h₁ h₂ h₃ h₄ ↦
      IsComposite.isDiffeomorphic_assoc (fun h h' ↦ h.isDiffeomorphic h') h₁ h₂ h₃ h₄) hc hf hg hh

/-- Two ways round a square of cobordisms with diffeomorphic composites give one map. -/
theorem IsStatePairing.comp_eq_comp_of_isComposite
    {K : DecoratedCobordism A B} {K' : DecoratedCobordism B D} {L : DecoratedCobordism A C}
    {L' : DecoratedCobordism C D} {U V : DecoratedCobordism A D}
    (hK : IsComposite K K' U) (hL : IsComposite L L' V) (h : U.IsDiffeomorphic V) {f f' g g'}
    (hf : IsStateSpaceMap P K f) (hf' : IsStateSpaceMap P K' f')
    (hg : IsStateSpaceMap P L g) (hg' : IsStateSpaceMap P L' g') : f' ∘ₗ f = g' ∘ₗ g := by
  obtain ⟨u, hu⟩ := hP.exists_isStateSpaceMap_of_not_dvd hr U
  obtain ⟨v, hv⟩ := hP.exists_isStateSpaceMap_of_not_dvd hr V
  rw [← hP.isStateSpaceMap_comp_of_not_dvd hr hK hf hf' hu,
    ← hP.isStateSpaceMap_comp_of_not_dvd hr hL hg hg' hv]
  exact IsStatePairing.isStateSpaceMap_unique h hu hv

/-- The cylinder of a relabelling induces an isomorphism of state spaces, which relabels the
states. -/
theorem IsStatePairing.exists_isStateSpaceMap_relabel_equiv (L : Relabelling S T) :
    ∃ e : decoratedStateSpace P S ≃ₗ[ℂ] decoratedStateSpace P T,
      IsStateSpaceMap P (S.identityCylinder.relabel L) e.toLinearMap ∧
        ∀ W, e (universalSpace.vector (P S) W) = universalSpace.vector (P T) (W.relabel L) := by
  have hZ := existsUnique_isZValue_of_not_dvd hr
  obtain ⟨f, hf, hfW⟩ := hP.exists_isStateSpaceMap_relabel hZ
    (fun _ _ _ _ _ _ h h' ↦ h.isDiffeomorphic h') L
  obtain ⟨e, he⟩ := hP.exists_linearEquiv_relabel (fun _ _ _ _ h h' ↦ h.isDiffeomorphic h') hZ L
  obtain rfl : f = e.toLinearMap :=
    LinearMap.ext_on_range universalSpace.span_vector fun W ↦ (hfW W).trans (he W).symm
  exact ⟨e, hf, he⟩

end Canon

end
