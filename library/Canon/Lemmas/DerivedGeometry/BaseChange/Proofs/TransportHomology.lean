import Canon.Lemmas.DerivedGeometry.BaseChange.TransportAdjoints
import Canon.Lemmas.DerivedGeometry.DGModule.UnitHomology
import Canon.Lemmas.InfinityCat.HomotopyCategoryAdjunction
import Canon.Lemmas.InfinityCat.Stable.Additive.Preadditive

/-!
# Restriction of scalars keeps homology

Transport of modules along a map `φ : R ⟶ S` of semifree algebras carries the shifts of `R` to the
shifts of `S`, so for its right adjoint `G` the maps from the shifts of `R` into `G N` are the
maps from the shifts of `S` into `N`: the homology of `G N` vanishes exactly where that of `N`
does.

## Main results

* `DerivedGeometry.homologyVanishes_fibreModule_iff`: homology as maps out of shifts, in fibres.
* `DerivedGeometry.homologyVanishes_rightAdjoint_iff`: right adjoints of transports keep it.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [Field k] [CharZero k] {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- The homology of a module of a fibre vanishes in degree `n` exactly when at most one homotopy
class of maps goes into it from the shift by `n` of the algebra. -/
theorem homologyVanishes_fibreModule_iff
    (x : (InfinityCat.fibre (moduleOneProj k) (algebraVertex R) : SSet.{u + 1}) _⦋0⦌) (n : ℤ) :
    (fibreModule x).toDGModule.HomologyVanishes n ↔
      Subsingleton (SSet.hoObj (fibreObject ((SemifreeModule.unit R.1.obj).shift n)) ⟶
        SSet.hoObj x) := by
  obtain ⟨M, rfl⟩ : ∃ M, x = fibreObject M := by
    obtain ⟨M, hM⟩ := exists_eq_moduleObject ((moduleFibreIso (algebraVertex R)).hom.app _ x)
    exact ⟨M, by rw [fibreObject, ← hM, Iso.hom_inv_id_app_apply]⟩
  let : Preadditive (hoFunctor.obj (moduleCategory R)) :=
    hoPreadditive (StableSheaves.isStableCategory_moduleCategory R)
  rw [fibreModule_fibreObject, ← forall_hom_shift_unit_eq_zero_iff R n M]
  let e := Cat.equivOfIso (hoFunctor.mapIso (moduleFibreIso (algebraVertex R)).symm)
  let a : hoFunctor.obj (moduleCategory R) :=
    SSet.hoObj (moduleObject R ((SemifreeModule.unit R.1.obj).shift n))
  let b : hoFunctor.obj (moduleCategory R) := SSet.hoObj (moduleObject R M)
  refine Iff.trans ?_ (e.fullyFaithfulFunctor.homEquiv (X := a) (Y := b)).subsingleton_congr
  exact ⟨fun h => ⟨fun f g => (h f).trans (h g).symm⟩, fun h f => Subsingleton.elim _ _⟩

/-- **A right adjoint of a transport keeps the vanishing of homology**: restriction of scalars
does not change the homology. -/
theorem homologyVanishes_rightAdjoint_iff {φ : R.1 ⟶ S.1}
    {hR : Quasicategory (InfinityCat.fibre (moduleOneProj k) (algebraVertex R) : SSet.{u + 1})}
    {hS : Quasicategory (InfinityCat.fibre (moduleOneProj k) (algebraVertex S) : SSet.{u + 1})}
    {F : (⟨_, hR⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hS⟩} {G : (⟨_, hS⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hR⟩}
    (hF : IsAssociatedFunctor (moduleOneProj k) (algebraEdge φ) F.hom)
    (adj : InfinityCat.Adjunction F G)
    (N : (InfinityCat.fibre (moduleOneProj k) (algebraVertex S) : SSet.{u + 1}) _⦋0⦌) (n : ℤ) :
    (fibreModule (G.hom.app _ N)).toDGModule.HomologyVanishes n ↔
      (fibreModule N).toDGModule.HomologyVanishes n := by
  rw [homologyVanishes_fibreModule_iff, homologyVanishes_fibreModule_iff]
  obtain ⟨i⟩ := nonempty_hoObj_iso_transport (φ := φ) rfl hF
    (fibreObject ((SemifreeModule.unit R.1.obj).shift n))
  rw [fibreModule_fibreObject, SemifreeModule.baseChange_shift_unit] at i
  exact ((adj.homotopyCategoryAdjunction.homEquiv (SSet.hoObj _) (SSet.hoObj N)).symm.trans
    (i.homFromEquiv (Z := SSet.hoObj N))).subsingleton_congr

end DerivedGeometry

end
