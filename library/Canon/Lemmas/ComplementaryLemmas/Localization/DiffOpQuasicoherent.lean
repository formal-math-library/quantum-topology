import Canon.AlgebraicGeometry.DModule.Quasicoherent
import Canon.Lemmas.ComplementaryLemmas.Localization.DiffOpAffine
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Category
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType

/-!
# The sheaf of differential operators is quasi-coherent

Let `X` be a locally noetherian scheme with a map from a ring `k` to its functions, such that the
functions on every affine open subset are of finite type over `k`.  Then the sheaf `D_X` of
differential operators is quasi-coherent over the functions.  This applies to every scheme locally
of finite type over a noetherian ring.

## Main results

* `ComplementaryLemmas.Localization.isQuasicoherent_diffOpSheaf`: the sheaf is quasi-coherent.
* `ComplementaryLemmas.Localization.finiteType_functionsOver`: the condition holds for a scheme locally of
  finite type over `k`.
-/

universe u

noncomputable section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry Scheme

set_option backward.isDefEq.respectTransparency false

namespace ComplementaryLemmas.Localization

variable {k : Type u} [CommRing k] {X : Scheme.{u}} {ι : k →+* Γ(X, ⊤)}

variable (X ι) in
/-- The sheaf of differential operators as a module over the functions. -/
abbrev diffOpSheafModule : X.Modules :=
  (SheafOfModules.restrictScalars (toDiffOpSheaf X ι)).obj (SheafOfModules.unit (diffOpSheaf X ι))

variable (X ι) in
/-- The map from the presheaf of differential operators to the sheaf, as a map of modules over the
functions. -/
def toSheafModule : diffOpModules X ι ⟶
    (PresheafOfModules.restrictScalars (𝟙 X.ringCatSheaf.obj)).obj
      ((SheafOfModules.forget _).obj (diffOpSheafModule X ι)) :=
  PresheafOfModules.homMk
    (Functor.whiskerRight (toSheafify (Opens.grothendieckTopology X) (diffOpPresheaf X ι))
      (forget₂ RingCat AddCommGrpCat)) fun U r m ↦
        map_mul ((toSheafify (Opens.grothendieckTopology X) (diffOpPresheaf X ι)).app U).hom
          (((toDiffOpPresheaf X ι).app U).hom r) m

variable (X ι) in
/-- The sheaf of modules associated with the presheaf of differential operators maps to the sheaf of
differential operators. -/
def toDiffOpSheafModule :
    Modules.sheafificationModules (diffOpModules X ι) ⟶ diffOpSheafModule X ι :=
  (PresheafOfModules.sheafificationHomEquiv (𝟙 X.ringCatSheaf.obj)).symm (toSheafModule X ι)

instance : Presheaf.IsLocallyInjective (Opens.grothendieckTopology X)
    ((PresheafOfModules.toPresheaf _).map (toSheafModule X ι)) :=
  ⟨fun x y h ↦ Presheaf.equalizerSieve_mem (Opens.grothendieckTopology X)
    (toSheafify (Opens.grothendieckTopology X) (diffOpPresheaf X ι)) x y h⟩

instance : Presheaf.IsLocallySurjective (Opens.grothendieckTopology X)
    ((PresheafOfModules.toPresheaf _).map (toSheafModule X ι)) :=
  ⟨fun y ↦ Presheaf.imageSieve_mem (Opens.grothendieckTopology X)
    (toSheafify (Opens.grothendieckTopology X) (diffOpPresheaf X ι)) y⟩

instance : IsIso (toDiffOpSheafModule X ι) := by
  rw [← isIso_iff_of_reflects_iso _ (SheafOfModules.toSheaf.{u} X.ringCatSheaf),
    toDiffOpSheafModule, PresheafOfModules.toSheaf_map_sheafificationHomEquiv_symm]
  have := (Opens.grothendieckTopology X).W_of_isLocallyBijective
    ((PresheafOfModules.toPresheaf _).map (toSheafModule X ι))
  rw [GrothendieckTopology.W_iff] at this
  rw [Adjunction.homEquiv_counit]
  infer_instance

/-- The sheaf of differential operators is quasi-coherent over the functions. -/
theorem isQuasicoherent_diffOpSheaf [IsLocallyNoetherian X]
    (hι : ∀ U : X.Opens, IsAffineOpen U → ((restrict (le_top : U ≤ ⊤)).comp ι).FiniteType) :
    isQuasicoherentDModule (toDiffOpSheaf X ι) (SheafOfModules.unit (diffOpSheaf X ι)) :=
  (Modules.qcProp X).prop_of_iso (asIso (toDiffOpSheafModule X ι))
    (Modules.isQuasicoherent_sheafification (isLocalizingPresheaf_diffOpModules hι))

/-- The map from the ring `k` to the functions on a scheme over `k`. -/
abbrev functionsOver (f : X ⟶ Spec (.of k)) : k →+* Γ(X, ⊤) :=
  ((ΓSpecIso (.of k)).inv ≫ f.appTop).hom

/-- The functions on an affine open subset of a scheme locally of finite type over `k` are of finite
type over `k`. -/
theorem finiteType_functionsOver (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (U : X.Opens)
    (hU : IsAffineOpen U) :
    ((restrict (le_top : U ≤ ⊤)).comp (functionsOver f)).FiniteType := by
  have := HasRingHomProperty.appLE @LocallyOfFiniteType f inferInstance ⟨⊤, isAffineOpen_top _⟩
    ⟨U, hU⟩ le_top
  have h : RingHom.FiniteType (ΓSpecIso (.of k)).inv.hom := .of_surjective _
    (ConcreteCategory.bijective_of_isIso (ΓSpecIso (.of k)).inv).2
  convert this.comp h using 1
  ext c
  simp [Hom.appLE]

/-- The sheaf of differential operators on a scheme locally of finite type over a noetherian ring is
quasi-coherent. -/
theorem isQuasicoherent_diffOpSheaf_functionsOver [IsNoetherianRing k] (f : X ⟶ Spec (.of k))
    [LocallyOfFiniteType f] : isQuasicoherentDModule (toDiffOpSheaf X (functionsOver f))
      (SheafOfModules.unit (diffOpSheaf X (functionsOver f))) :=
  have := LocallyOfFiniteType.isLocallyNoetherian f
  isQuasicoherent_diffOpSheaf (finiteType_functionsOver f)

end ComplementaryLemmas.Localization
