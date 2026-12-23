/-
Uniqueness of the cabling functor of a tube.
-/
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Unique.Shells
import Canon.Lemmas.FoamCategories.Kirby.KirbyValue.Comparison
import Canon.Lemmas.FoamCategories.Kirby.KirbyValue.GeneratorUniqueness

/-!
# Uniqueness of the cabling functor of a tube

An algebra that gives all shells of each kind of generator between the same cables one map
determines the functor up to a natural isomorphism which respects the identifications with the
homologies of the cables, and with it the Kirby-coloured homology along the tube.

## Main results

* `FoamCat.KirbyColour.IsCablingFunctor.exists_natIso`: two cabling functors are isomorphic,
  compatibly with their identifications.
* `FoamCat.KirbyColour.IsCablingFunctor.nonempty_kirbyIso`: so are their values at the Kirby
  colour.
-/

noncomputable section

open CategoryTheory
open scoped DirectSum Manifold

attribute [local instance] PrTensorLemmas.gradedObjectPreadditive
  PrTensorLemmas.gradedObjectLinear

namespace FoamCat.KirbyColour

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {k : Type} [Field k] [CharZero k]

variable {A : Lasagna.Theory.{0} k 2} {T : Knot.Tube L} {Φ Φ' : MultilinearFunctor k n}
  {d : (Fin n → ZMod 2) → ℤ × ℤ}

/-- **A cabling functor is unique**: two of them along one tube with one regrading are naturally
isomorphic, by an isomorphism that carries the identifications with the homologies of the cables
to one another. -/
theorem IsCablingFunctor.exists_natIso (hA : HasUniqueGeneratorShells A T)
    (hΦ : IsCablingFunctor A T Φ d) (hΦ' : IsCablingFunctor A T Φ' d) :
    ∃ (α : Φ.toFunctor ≅ Φ'.toFunctor)
      (η : ∀ t m p, Φ.toFunctor.obj (powers k t m) p ≃ₗ[k]
        A.space (framedCable T m) (cableDegree t m p d))
      (η' : ∀ t m p, Φ'.toFunctor.obj (powers k t m) p ≃ₗ[k]
        A.space (framedCable T m) (cableDegree t m p d)),
      ∀ t m p x, η' t m p ((α.hom.app (powers k t m) p).hom x) = η t m p x := by
  obtain ⟨η, hu, ha, hh⟩ := hΦ.exists_cableIso
  obtain ⟨η', hu', ha', hh'⟩ := hΦ'.exists_cableIso
  let e (t : Fin n → ℤ) (m : Fin n → ℕ) :
      Φ.toFunctor.obj (powers k t m) ≅ Φ'.toFunctor.obj (powers k t m) :=
    GradedObject.isoMk _ _ fun p => ((η t m p).trans (η' t m p).symm).toModuleIso
  have square : ∀ {t t' : Fin n → ℤ} {m m' : Fin n → ℕ} (f : powers k t m ⟶ powers k t' m'),
      (∀ p x, η t' m' p ((Φ.toFunctor.map f p).hom x) =
        η' t' m' p ((Φ'.toFunctor.map f p).hom ((η' t m p).symm (η t m p x)))) →
      Φ.toFunctor.map f ≫ (e t' m').hom = (e t m).hom ≫ Φ'.toFunctor.map f := fun f h =>
    funext fun p => ModuleCat.hom_ext (LinearMap.ext fun x =>
      (LinearEquiv.symm_apply_eq _).2 (h p x))
  suffices h : ∃ α : Φ.toFunctor ≅ Φ'.toFunctor,
      ∀ t m, α.hom.app (powers k t m) = (e t m).hom by
    obtain ⟨α, hα⟩ := h
    refine ⟨α, η, η', fun t m p x => ?_⟩
    rw [hα]
    exact (η' t m p).apply_symm_apply _
  refine MultilinearFunctor.exists_iso_of_generatorMaps e
    (fun t m i j hj => square _ fun p x => ?_) (fun t m i j hj => square _ fun p x => ?_)
    fun t m a => square _ fun p x => ?_
  · obtain ⟨S, E, hS, hE, hx⟩ := hu t m i j hj
    obtain ⟨S', E', hS', hE', hx'⟩ := hu' t m i j hj
    have h' := hx' p ((η' t m p).symm (η t m p x))
    rw [LinearEquiv.apply_symm_apply] at h'
    exact (hx p x).eq_of_totalMap_eq (hA.birth m i j S S' E E' hS hE hS' hE') h'
  · obtain ⟨S, E, hS, hE, hx⟩ := ha t m i j hj
    obtain ⟨S', E', hS', hE', hx'⟩ := ha' t m i j hj
    have h' := hx' p ((η' t (addPair m i) p).symm (η t (addPair m i) p x))
    rw [LinearEquiv.apply_symm_apply] at h'
    exact (hx p x).eq_of_totalMap_eq (hA.death m i j S S' E E' hS hE hS' hE') h'
  · obtain ⟨S, E, hS, hE, hx⟩ := hh t m a
    obtain ⟨S', E', hS', hE', hx'⟩ := hh' t m a
    have h' := hx' p ((η' t m p).symm (η t m p x))
    rw [LinearEquiv.apply_symm_apply] at h'
    exact smul_right_injective _ (two_ne_zero : (2 : k) ≠ 0)
      ((hx p x).eq_of_totalMap_eq (hA.handle m a S S' E E' hS hE hS' hE') h')

/-- **The Kirby-coloured homology along a tube is unique**: the values at the Kirby colour of two
cabling functors are isomorphic, bidegree by bidegree. -/
theorem IsCablingFunctor.nonempty_kirbyIso (hA : HasUniqueGeneratorShells A T)
    (hΦ : IsCablingFunctor A T Φ d) (hΦ' : IsCablingFunctor A T Φ' d)
    {Ψ Ψ' : (Fin n → AnnularColour k) ⥤ GradedObject (ℤ × ℤ) (ModuleCat.{0} k)}
    (hΨ : IsColourExtension Φ.toFunctor Ψ) (hΨ' : IsColourExtension Φ'.toFunctor Ψ')
    {H H' : GradedObject (ℤ × ℤ) (ModuleCat.{0} k)}
    (hH : ∀ p, Nonempty (H p ≅ Ψ.obj (fun _ => kirbyColour k) p))
    (hH' : ∀ p, Nonempty (H' p ≅ Ψ'.obj (fun _ => kirbyColour k) p)) (p : ℤ × ℤ) :
    Nonempty (H p ≅ H' p) :=
  let ⟨α, _⟩ := hΦ.exists_natIso hA hΦ'
  nonempty_iso_of_natIso hΨ hΨ' hH hH' α p

end FoamCat.KirbyColour

end
