import Canon.Lemmas.Algebra.Homology.SemifreeResolutionMap

/-!
# The semifree resolution as a functor

## Main definitions and results

* `CochainComplex.SemifreeResolution.functor R`, with the augmentation
  `CochainComplex.SemifreeResolution.augmentation R`.
* `CochainComplex.SemifreeResolution.quasiIso_augmentation_app`.
-/

universe u

open CategoryTheory

noncomputable section

namespace CochainComplex.SemifreeResolution

variable (R : Type u) [Ring R]

/-- The semifree resolution, as a functor on cochain complexes. -/
def functor : CochainComplex (ModuleCat.{u} R) ℤ ⥤ CochainComplex (ModuleCat.{u} R) ℤ where
  obj L := complex L
  map {L L'} φ :=
    { f := fun n => ModuleCat.ofHom (map (RingHom.id R) (fun m => (φ.f m).hom)
        (fun m x => congr($(φ.comm m (m + 1)) x).symm) n)
      comm' := by
        rintro n m (rfl : n + 1 = m)
        rw [complex_d, complex_d]
        ext x
        exact congr($(dTot_map (RingHom.id R) (fun m => (φ.f m).hom) _ n _)) }
  map_id L := HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun x =>
    map_id (L := L) _ (fun _ _ => rfl) (fun _ _ => rfl) n x)
  map_comp {L L' L''} φ ψ := HomologicalComplex.hom_ext _ _ fun n =>
    ModuleCat.hom_ext (LinearMap.ext fun x =>
      (map_comp (RingHom.id R) (fun m => (φ.f m).hom) _ (RingHom.id R) (fun m => (ψ.f m).hom) _
        (fun m => ((φ ≫ ψ).f m).hom) (fun m y => congr($((φ ≫ ψ).comm m (m + 1)) y).symm)
        (fun _ _ => rfl) n x).symm)

/-- The augmentation of the resolutions, as a natural transformation. -/
def augmentation : functor R ⟶ 𝟭 (CochainComplex (ModuleCat.{u} R) ℤ) where
  app L := π L
  naturality L L' φ := HomologicalComplex.hom_ext _ _ fun n =>
    ModuleCat.hom_ext (LinearMap.ext fun x => fTot_map (RingHom.id R) (fun m => (φ.f m).hom)
      (fun m y => congr($(φ.comm m (m + 1)) y).symm) n x)

/-- The augmentations are quasi-isomorphisms. -/
theorem quasiIso_augmentation_app (L : CochainComplex (ModuleCat.{u} R) ℤ) :
    QuasiIso ((augmentation R).app L) :=
  quasiIso_π L

end CochainComplex.SemifreeResolution
