import Canon.Lemmas.ComplementaryLemmas.FilteredSpectrum.SpectralObject
import Canon.Lemmas.StableHomotopy.FiberLift
import Canon.Lemmas.StableHomotopy.HomotopyGroupCommGrp
import Mathlib.Algebra.Category.Grp.EquivalenceGroupAddGroup

/-!
# The spectral sequence of a tower of spectra

The homotopy groups and the homotopy fibres of spectra, as functors with their long exact sequences.
A tower `⋯ → T(1) → T(0) → T(-1) → ⋯` of spectra therefore has a spectral sequence that starts with
`E₁^{s,t} = π_{t-s} F(T(s) ⟶ T(s-1))`.
-/

universe v' u' u

open CategoryTheory SequentialSpectrum Opposite

namespace ComplementaryLemmas.SequentialTower

/-- The homotopy group `π_n` as a functor from spectra to abelian groups, written additively. -/
noncomputable def group (n : ℤ) : SequentialSpectrum.{u} ⥤ AddCommGrpCat.{u} :=
  homotopyGroupCommGrp n ⋙ CommGrpCat.toAddCommGrp

/-- The homotopy fibre as a functor on maps of spectra. -/
noncomputable def fiberFunctor : Arrow SequentialSpectrum.{u} ⥤ SequentialSpectrum.{u} where
  obj a := fiber a.hom
  map φ := fiberMap φ.left φ.right φ.w.symm
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The projection of the homotopy fibre to the source. -/
noncomputable def proj : fiberFunctor.{u} ⟶ Arrow.leftFunc where
  app a := fiberProj a.hom
  naturality _ _ _ := rfl

/-- The connecting homomorphism `π_k Y → π_{k'} F(f)` of the homotopy fibre of `f : X ⟶ Y`, for
`k = 1 + k'`. -/
noncomputable def boundary (k k' : ℤ) (h : 1 + k' = k) (a : Arrow SequentialSpectrum.{u}) :
    (group k).obj a.right ⟶ (group k').obj (fiberFunctor.obj a) :=
  eqToHom (congrArg (fun n => (group n).obj a.right) (show k = k' + 1 by omega)) ≫
    AddCommGrpCat.ofHom (fiberBoundary a.hom k').toAdditive

/-- In degree `k + 1` the connecting homomorphism is the one of the homotopy fibre. -/
theorem boundary_succ (k : ℤ) (h : 1 + k = k + 1) (a : Arrow SequentialSpectrum.{u}) :
    boundary (k + 1) k h a = AddCommGrpCat.ofHom (fiberBoundary a.hom k).toAdditive :=
  Category.id_comp _

/-- The homotopy groups of spectra with the homotopy fibres of spectra. -/
noncomputable def fibers : Tower.FiberTheory.{u} SequentialSpectrum.{u} where
  group := group
  fiber := fiberFunctor
  proj := proj
  boundary k k' h :=
    { app := boundary k k' h
      naturality a b φ := by
        obtain rfl : k = k' + 1 := by omega
        rw [boundary_succ, boundary_succ]
        ext w
        exact (homotopyGroupMap_fiberMap_fiberBoundary k' φ.left φ.right φ.w.symm w).symm }
  exact_proj k a x := ⟨exists_homotopyGroupMap_fiberProj_eq a.hom k x,
    fun ⟨z, hz⟩ => hz ▸ homotopyGroupMap_fiberProj_comp a.hom k z⟩
  exact_boundary k k' h a x := by
    obtain rfl : k = k' + 1 := by omega
    dsimp only
    rw [boundary_succ]
    exact ⟨exists_homotopyGroupMap_eq_of_fiberBoundary a.hom k' x,
      fun ⟨z, hz⟩ => hz ▸ fiberBoundary_homotopyGroupMap a.hom k' z⟩
  exact_boundary_proj k k' h a x := by
    obtain rfl : k = k' + 1 := by omega
    dsimp only
    rw [boundary_succ]
    exact ⟨exists_fiberBoundary_eq a.hom k' x,
      fun ⟨z, hz⟩ => hz ▸ homotopyGroupMap_fiberProj_fiberBoundary a.hom k' z⟩

/-- The spectral object of a diagram `T : ι ⥤ SequentialSpectrum` of spectra:
`H^n(i ⟶ j) = π_{-n} F(T(i) ⟶ T(j))`. -/
noncomputable abbrev spectralObject {ι : Type u'} [Category.{v'} ι]
    (T : ι ⥤ SequentialSpectrum.{u}) : Abelian.SpectralObject AddCommGrpCat.{u} ι :=
  Tower.spectralObject fibers T

variable (T : ℤᵒᵖ ⥤ SequentialSpectrum.{u})

/-- The spectral sequence of a tower `⋯ → T(1) → T(0) → T(-1) → ⋯` of spectra, as a cohomological
spectral sequence from page `1` on, with `(p, q) = (s, -t)`. -/
noncomputable abbrev spectralSequence : CohomologicalSpectralSequence AddCommGrpCat.{u} 1 :=
  Tower.towerSpectralSequence fibers T

end ComplementaryLemmas.SequentialTower
