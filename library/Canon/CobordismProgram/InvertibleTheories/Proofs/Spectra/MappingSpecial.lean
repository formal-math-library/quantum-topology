import Canon.CobordismProgram.InvertibleTheories.Proofs.Spectra.GammaAdjunction
import Canon.CobordismProgram.InvertibleTheories.Proofs.Spectra.RepresentableWedge
import Canon.Lemmas.HigherCat.WeakEquivalence
import Canon.Lemmas.InfinityCat.PiLift

/-!
# The Segal maps of the Γ-space of maps into a spectrum

The space of maps out of the spectrum of `m` copies of the maps out of `⟨1⟩` is the product of `m`
spaces of maps out of the spectrum of one, so the Segal map of the Γ-space of maps into a spectrum
is restriction along the inclusion of the wedge.

## Main results

* `CobordismProgram.isIso_lift_restriction_copies`: maps out of the copies are tuples.
* `CobordismProgram.isWeakEquivalence_segal_mappingGamma_of_restriction`: the Segal maps are weak
  equivalences when restriction along the wedge is one.
-/

open CategoryTheory Limits MonoidalCategory Simplicial Opposite HigherCat

noncomputable section

namespace CobordismProgram

open CoherentSpectrumMap

variable (K : SSet.Spectrum.{0})

/-- The map of spectra of the inclusion of a copy. -/
abbrev copySpectrumMap (m : ℕ) (β : Fin m) :
    representableSpectrum (1 : ℕ) ⟶ deloopingSpectrumSSet (representableCopies m) :=
  deloopingSpectrumSSet.map (copyNat m β)

/-- A tuple of maps out of the maps out of `⟨1⟩`, as one map out of the copies. -/
def copiesDesc {m : ℕ} {L : SSet.{0}}
    (φ : Fin m → (representableGamma (1 : ℕ) ⊗ (Functor.const SegalGamma).obj L ⟶
      mappingGamma.obj K)) :
    representableCopies m ⊗ (Functor.const SegalGamma).obj L ⟶ mappingGamma.obj K where
  app r :=
    { app := fun k => ↾fun p : (Fin m × @Quiver.Hom SegalGamma _ (1 : ℕ) r) × L.obj k =>
        ((φ p.1.1).app r).app k (p.1.2, p.2)
      naturality := fun k _ θ => ConcreteCategory.hom_ext _ _ fun p =>
        NatTrans.naturality_apply ((φ p.1.1).app r) θ
          ((p.1.2, p.2) : ((representableGamma (1 : ℕ)).obj r ⊗ L).obj k) }
  naturality r _ g := SSet.hom_ext fun k => ConcreteCategory.hom_ext _ _ fun p =>
    congrArg (fun α => α.app k ((p.1.2, p.2) : ((representableGamma (1 : ℕ)).obj r ⊗ L).obj k))
      ((φ p.1.1).naturality g)

/-- The maps out of the copies are the tuples of maps out of one. -/
theorem bijective_copies {m : ℕ} (L : SSet.{0}) :
    Function.Bijective fun (c : CoherentSpectrumMap
        (deloopingSpectrumSSet (representableCopies m)) K L) (β : Fin m) =>
      source (copySpectrumMap m β) c := by
  let e := gammaAdjunctionEquiv (representableCopies m) K L
  let e₁ := gammaAdjunctionEquiv (representableGamma (1 : ℕ)) K L
  have hs : ∀ ψ β, source (copySpectrumMap m β) (e ψ) =
      e₁ (copyNat m β ▷ (Functor.const SegalGamma).obj L ≫ ψ) :=
    fun ψ β => (ofMapping_source (copyNat m β) ψ).symm
  refine ⟨fun c c' h => ?_, fun z => ⟨e (copiesDesc K fun β => e₁.symm (z β)), funext fun β => ?_⟩⟩
  · obtain ⟨ψ, rfl⟩ := e.surjective c
    obtain ⟨ψ', rfl⟩ := e.surjective c'
    refine congrArg e (NatTrans.ext (funext fun r => SSet.hom_ext fun k =>
      ConcreteCategory.hom_ext _ _ fun p => ?_))
    obtain ⟨⟨β, f⟩, κ⟩ := p
    exact congrArg (fun α => (α.app r).app k (f, κ))
      (e₁.injective (((hs ψ β).symm.trans (congrFun h β)).trans (hs ψ' β)))
  · refine (hs _ β).trans (Eq.trans (congrArg e₁ ?_) (e₁.apply_symm_apply (z β)))
    exact NatTrans.ext (funext fun r => SSet.hom_ext fun k =>
      ConcreteCategory.hom_ext _ _ fun _ => rfl)

/-- The maps out of the copies are the product of the maps out of one. -/
theorem isIso_lift_restriction_copies (m : ℕ) :
    IsIso (Pi.lift fun β : Fin m =>
      coherentMapsSpace.restriction (copySpectrumMap m β) K) :=
  InfinityCat.isIso_pi_lift_of_bijective _ _
    (fun k _ _ h => (bijective_copies K (SSet.stdSimplex.obj k.unop)).1 (funext h))
    fun k z => by
      obtain ⟨c, hc⟩ := (bijective_copies K (SSet.stdSimplex.obj k.unop)).2 z
      exact ⟨c, congrFun hc⟩

/-- A Segal map is restriction along the wedge, followed by the identification of the maps out of
the copies. -/
theorem lift_segal_mappingGamma (m : ℕ) :
    (Pi.lift fun β : Fin m => (mappingGamma.obj K).map (SegalGamma.segalMorphism m β)) =
      coherentMapsSpace.restriction (segalWedgeMap m) K ≫
        Pi.lift fun β : Fin m =>
          coherentMapsSpace.restriction (copySpectrumMap m β) K := by
  refine Pi.hom_ext _ _ fun β => (Pi.lift_π _ β).trans (Eq.trans ?_
    ((Category.assoc _ _ _).trans
      (congrArg (coherentMapsSpace.restriction (segalWedgeMap m) K ≫ ·)
        (Pi.lift_π (fun β : Fin m =>
          coherentMapsSpace.restriction (copySpectrumMap m β) K) β))).symm)
  refine Eq.trans ?_ (coherentMapsSpace.restriction_comp
    (copySpectrumMap m β) (segalWedgeMap m) K)
  refine congrArg (fun g => coherentMapsSpace.restriction g K) ?_
  exact (congrArg deloopingSpectrumSSetFunctor.map (copyNat_segalWedgeNat m β)).symm.trans
    (deloopingSpectrumSSetFunctor.map_comp _ _)

/-- **The Segal maps of the Γ-space of maps into a spectrum** are weak equivalences when
restriction along the wedges is. -/
theorem isWeakEquivalence_segal_mappingGamma_of_restriction (m : ℕ)
    (h : IsWeakEquivalence (coherentMapsSpace.restriction (segalWedgeMap m) K)) :
    IsWeakEquivalence
      (Pi.lift fun β : Fin m => (mappingGamma.obj K).map (SegalGamma.segalMorphism m β)) := by
  have := isIso_lift_restriction_copies K m
  rw [lift_segal_mappingGamma]
  exact h.comp (@isWeakEquivalence_of_isIso _ _ _ this)

end CobordismProgram
