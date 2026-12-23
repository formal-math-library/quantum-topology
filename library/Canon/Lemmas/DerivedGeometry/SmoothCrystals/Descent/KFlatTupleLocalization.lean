import Canon.DerivedGeometry.CrystalComparison
import Canon.Lemmas.ClassicalLanglands.KFlatFamily.Family
import Canon.Lemmas.ClassicalLanglands.KFlatFamily.Slots
import Canon.Lemmas.DerivedGeometry.FamilyTupleLocalization

/-!
# Families localise tuples of K-flat complexes if they localise K-flat complexes

The quasi-isomorphisms of tuples over identities are the tuples of quasi-isomorphisms, and the
tuples on a scheme over `{*, 1, …, n}` are the `n`-th power of the K-flat complexes.  So the
functor of a family of categories of tuples on a scheme is a localisation at the quasi-isomorphisms
as soon as it is one on tuples of length one.

## Main results

* `AlgebraicGeometry.Scheme.KFlatTuple.verticalPart_quasiIso`;
* `DerivedGeometry.isLocalization_of_isFamilyOver_kFlatTuple`: the criterion.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  AlgebraicGeometry InfinityCat.RelativeLocalization

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace AlgebraicGeometry.Scheme.KFlatTuple

variable {S : Scheme.{u}} {P : ObjectProperty (Over S)}

instance respectsIso_quasiIso : (quasiIso P).RespectsIso :=
  MorphismProperty.RespectsIso.of_respects_arrow_iso _ fun f g e hf => by
    obtain ⟨X, n, K, L, φ, hφ, ⟨i⟩⟩ := hf
    exact ⟨X, n, K, L, φ, hφ, ⟨e.symm ≪≫ i⟩⟩

/-- A quasi-isomorphism in the fibres projects to an isomorphism. -/
theorem isIso_map_proj_of_quasiIso {A B : KFlatTuple P} {f : A ⟶ B} (hf : quasiIso P f) :
    IsIso ((proj.{u} (P := P)).map f) := by
  obtain ⟨X, n, K, L, φ, -, ⟨i⟩⟩ := hf
  have h₁ : IsIso ((proj.{u} (P := P)).map (ofHoms φ)) :=
    inferInstanceAs (IsIso (𝟙 ((proj.{u} (P := P)).obj ⟨X, n, K⟩)))
  exact ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff
    ((proj.{u} (P := P)).mapArrow.mapIso i)).2 h₁

/-- The quasi-isomorphisms over identities are the tuples of quasi-isomorphisms. -/
theorem verticalPart_quasiIso :
    DerivedGeometry.verticalPart (proj.{u} (P := P)) (quasiIso P) = verticalQuasiIso P := by
  ext A B f
  refine ⟨fun ⟨hv, hq⟩ => ?_,
    fun h => ⟨isHomLift_of_verticalQuasiIso h, quasiIso_of_verticalQuasiIso h⟩⟩
  obtain ⟨X, n, K, L, φ, hφ, ⟨i⟩⟩ := hq
  let p := proj.{u} (P := P)
  have hb : p.obj B = p.obj A := IsHomLift.codomain_eq p (𝟙 (p.obj A)) f
  have : IsIso i.inv.left := ((Arrow.leftFunc).mapIso i).symm.isIso_hom
  have : IsIso i.inv.right := ((Arrow.rightFunc).mapIso i).symm.isIso_hom
  have hsq : i.inv.left ≫ f = ofHoms φ ≫ i.inv.right := Arrow.w i.inv
  have hw : p.map (ofHoms φ) = 𝟙 (p.obj ⟨X, n, K⟩) := rfl
  have hlift : p.IsHomLift (p.map i.inv.left) i.inv.right := by
    refine IsHomLift.of_fac' _ _ _ rfl hb ?_
    have e := congrArg (fun t => p.map t) hsq
    have hv' := IsHomLift.fac' p (𝟙 (p.obj A)) f
    simp only [Functor.map_comp, hw, hv'] at e
    simp only [Category.id_comp, eqToHom_refl] at e ⊢
    exact (Eq.trans e (Category.id_comp _)).symm
  exact isStableVertical_verticalQuasiIso.transport (p.map i.inv.left) i.inv.left i.inv.right
    (ofHoms φ) f inferInstance
    (DerivedGeometry.isStronglyCocartesian_of_isHomLift_of_self inferInstance hlift) hv hsq
    (verticalQuasiIso.of_quasiIso X n K L φ hφ)

end AlgebraicGeometry.Scheme.KFlatTuple

namespace DerivedGeometry

open Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k]
  {P : ObjectProperty (Over (Spec (CommRingCat.of k)))} {F : P.FullSubcategory ⥤ Prestack k}
  {Φ : qcohPairs F ⟶ moduleFamily k}
  {Λ : ∀ X : P.FullSubcategory, kFlatFibre X ⟶ QCohTensor (F.obj X)}

/-- **A family localises tuples of K-flat complexes if it localises K-flat complexes.** -/
theorem isLocalization_of_isFamilyOver_kFlatTuple
    (h : IsFamilyOver Scheme.KFlatTuple.proj F Φ Λ) (X : P.FullSubcategory)
    {s : nerve (Scheme.isKFlatQuasicoherent X.obj.left).FullSubcategory ⟶ kFlatFibre X}
    (hs : s ≫ (operatorFibre (Scheme.KFlatTuple.proj (P := P)) X).ι =
      nerveMap (Scheme.KFlatTuple.single X))
    {l : nerve (Scheme.isKFlatQuasicoherent X.obj.left).FullSubcategory ⟶
      (fibre (qcohProj (F.obj X)) (NFin.pt 1) : SSet.{u + 1})}
    (hlι : l ≫ (fibre (qcohProj (F.obj X)) (NFin.pt 1)).ι = s ≫ Λ X)
    (hl : IsLocalizationAt (nerveEdges ((HomologicalComplex.quasiIso X.obj.left.Modules
      (ComplexShape.up ℤ)).inverseImage (Scheme.isKFlatQuasicoherent X.obj.left).ι)) l) :
    InfinityCat.IsLocalization (Λ X)
      {e | Scheme.KFlatTuple.quasiIso P (show ComposableArrows _ 1 from e.1).hom} := by
  refine h.isLocalization_of_fibre_powers
    (fun A i g => Scheme.KFlatTuple.exists_isStronglyCocartesian A g)
    (Scheme.KFlatTuple.quasiIso P) (fun _ _ _ hf => Scheme.KFlatTuple.isIso_map_proj_of_quasiIso hf)
    ?_ (fun n => Scheme.KFlatTuple.tupleFunctor X n) inferInstance
    (fun n a =>
      { app := fun K => Scheme.KFlatTuple.slot K a
        naturality := fun _ _ φ => Scheme.KFlatTuple.ofHoms_slot φ a })
    (fun n a K => Scheme.KFlatTuple.isStronglyCocartesian_slot K a) (fun n K L f => ?_)
    rfl hs hlι hl
  · rw [Scheme.KFlatTuple.verticalPart_quasiIso]
    exact Scheme.KFlatTuple.isStableVertical_verticalQuasiIso
  · rw [Scheme.KFlatTuple.verticalPart_quasiIso]
    exact (Scheme.KFlatTuple.verticalQuasiIso_ofHoms_iff f).trans
      (forall_congr' fun a => (HomologicalComplex.mem_quasiIso_iff _).symm)

end DerivedGeometry
