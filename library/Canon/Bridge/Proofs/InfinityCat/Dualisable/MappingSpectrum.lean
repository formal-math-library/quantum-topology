import Canon.Bridge.Proofs.InfinityCat.Dualisable.MappingSpaceExact
import Canon.Bridge.Proofs.InfinityCat.Presheaves.Limits
import Canon.Bridge.Proofs.InfinityCat.Presheaves.YonedaExistence
import Canon.InfinityCat.MappingSpectrum
import Canon.Lemmas.InfinityCat.Stable.ExactLiftSpectra

/-!
# The mapping spectrum functor of a small stable ∞-category exists

The mapping spaces of a small stable `∞`-category preserve finite limits in each variable, so they
lift along `Ω^∞` to a functor that preserves finite colimits in each variable, as soon as spectra
form a stable `∞`-category.

See more: Gaitsgory–Rozenblyum, Chapter 1, §7.2; Lurie, *Higher algebra*, Corollary 1.4.2.23.

## Main result

* `InfinityCat.exists_isMappingSpectrumFunctor`
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

open InfinityFoundations (spectra)

/-- **A small stable ∞-category has a mapping spectrum functor.** -/
theorem exists_isMappingSpectrumFunctor {C : SSet.{w + 1}} [∀ n, Small.{w} (C.obj n)]
    (hC : IsStableCategory C) (hSp : IsStableCategory spectra.{w}) :
    ∃ m : C.op ⊗ C ⟶ spectra.{w}, IsMappingSpectrumFunctor m := by
  have := hC.quasicategory
  have : Quasicategory C.op := SSet.JoyalHorn.quasicategory_op
  have : Quasicategory kanComplexNerve.{w} := quasicategory_kanComplexNerve
  have hCop : IsStableCategory C.op := isStableCategory_op hC
  obtain ⟨j, hj⟩ := InfinityFoundations.exists_isYonedaEmbedding C
  obtain ⟨m, hm, hmW, hmT⟩ := InfinityFoundations.exists_exactLift_spectrumObjects
    (fun p => exists_isFinalCone_kanComplexNerve (fun n => Countable.toSmall _) p) hSp hCop hC
    (InfinityFoundations.adjointFunctor j)
    (fun t z hz => by
      have h := isHomTerminal_app_of_isLeftExact
        (InfinityFoundations.isLeftExact_adjointFunctor_right hj t) hz.2
      rwa [show (lift (SSet.const (X := C) t) (𝟙 C) ≫
        InfinityFoundations.adjointFunctor j).app _ z =
          (InfinityFoundations.adjointFunctor j).app _ ((SSet.const (X := C) t).app _ z, z) from rfl,
        SSet.const_app_vertex] at h)
    (fun t z => isPullbackSquare_comp_of_isLeftExact
      (InfinityFoundations.isLeftExact_adjointFunctor_right hj t) z)
    (fun z d hz => by
      have h := isHomTerminal_app_of_isLeftExact
        (InfinityFoundations.isLeftExact_adjointFunctor_left hj d) hz.2
      rwa [show (lift (𝟙 C.op) (SSet.const (X := C.op) d) ≫
        InfinityFoundations.adjointFunctor j).app _ z =
          (InfinityFoundations.adjointFunctor j).app _ (z, (SSet.const (X := C.op) d).app _ z)
            from rfl,
        SSet.const_app_vertex] at h)
    fun d z => isPullbackSquare_comp_of_isLeftExact
      (InfinityFoundations.isLeftExact_adjointFunctor_left hj d) z
  refine ⟨m, fun y => hmT y, fun x => hmW x, hC, ?_⟩
  exact (show m ≫ InfinityFoundations.omegaInfinity.{w} = InfinityFoundations.adjointFunctor j
    from hm) ▸ hj

end InfinityCat
