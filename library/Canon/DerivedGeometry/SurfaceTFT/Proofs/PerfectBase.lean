import Canon.Bridge.Proofs.DerivedGeometry.FibreProductArtin
import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransforms.PerfectStackInputs
import Canon.Lemmas.DerivedGeometry.AffineMorphism.Diagonal
import Canon.Lemmas.DerivedGeometry.AffineOpenPoints
import Canon.Lemmas.InfinityCat.Operators.DualisableEquivalence

/-!
# Affine prestacks are perfect stacks over every commutative ring

An affine prestack has affine diagonal, as animated algebras have pushouts and an initial object.
Its quasi-coherent sheaves are the sheaves of the descended family of modules over its points,
and the identity point is initial among these, so they are equivalent, as a symmetric monoidal
infinity-category, to the modules over a simplicial algebra that presents the ring.  These are
compactly generated with the dualisable objects as compact ones.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Section 3.1.

## Main results

* `FieldTheoryResults.SurfaceTFT.hasAffineDiagonal_spec`
* `FieldTheoryResults.SurfaceTFT.exists_isEquivalence_qc_spec`
* `FieldTheoryResults.SurfaceTFT.isPerfectQC_spec`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open DerivedGeometry DerivedGeometry.Prestack
open InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.Operators
open scoped Cardinal

noncomputable section

namespace FieldTheoryResults.SurfaceTFT

variable {k : Type u} [CommRing k]

/-- Affine prestacks over any commutative ring have affine diagonal. -/
theorem hasAffineDiagonal_spec (A : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌) :
    HasAffineDiagonal (Spec A).proj := by
  have := animatedAlgebras.quasicategory k
  have hpush := animatedAlgebras.hasPushouts k
  have hid : leftFibrations (𝟙 (animatedAlgebras k : SSet.{u + 1})) :=
    MorphismProperty.id_mem leftHornInclusions.{u + 1}.rlp _
  refine (hasAffineDiagonal_iff (Spec A).property).2 (isAffineMorphism_diagonal_of_affine hpush hid
    (Spec A).property (isAffineMorphism_of_isStronglyInitial hpush _ hid ?_
      ⟨_, AffineOpenPoints.isStronglyInitial_identityPoint A⟩
      (animatedAlgebras.exists_isStronglyInitial k)))
  rw [Category.comp_id]
  exact (Spec A).property

/-- The sheaves on an affine prestack are equivalent over pointed finite sets to the modules
over a simplicial algebra. -/
theorem exists_isEquivalence_qc_spec (A : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌) :
    ∃ (B : SimplicialObject (CommAlgCat.{u} k))
      (E : (QCTensor (Spec A) : SSet.{u + 1}) ⟶
        (InfinityCat.fibre (simplicialModuleFamilyProj k ≫ fst _ NFin.{u + 1})
          (nerveEquiv.symm B) : SSet.{u + 1})),
      InfinityCat.IsEquivalence E ∧
        E ≫ familyFibreProj (simplicialModuleFamilyProj k) (nerveEquiv.symm B) =
          qcProj (Spec A) := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have := quasicategory_tensorObj (animatedAlgebras k) NFin.{u + 1}
  have hp := isCoCartesianFamily_simplicialModuleFamilyProj k
  obtain ⟨M, _, q₂, t, r, Ψ, D, hq₂, sq, hΨ, hD, -, -, -⟩ :=
    exists_descendedModuleFamily (k := k)
  -- evaluation at the identity point
  let g := (Spec A).proj ▷ NFin.{u + 1}
  have hg : lift (SSet.const (Spec.identityPoint A)) (𝟙 NFin.{u + 1}) ≫ g =
      lift (SSet.const A) (𝟙 _) := by
    rw [lift_whiskerRight, const_comp, Spec.proj_identityPoint]
  obtain ⟨e, heπ, -, he⟩ :=
    hq₂.1.exists_evaluation_trivialFibration_of_isStronglyInitial
      (AffineOpenPoints.isStronglyInitial_identityPoint A) (g := g)
      (by rw [hg]; exact isPullback_familyFibre q₂ A)
  -- the members at isomorphic parameters
  obtain ⟨a, ⟨i⟩⟩ := exists_vertexIso_of_isLocalizationAt
    (isLocalizationAt_ofSimplicialAlgebraFunctor k) A
  obtain ⟨f, hf⟩ := TwoCells.exists_homMk_eq i.inv
  have hfi : (animatedAlgebras k).IsInvertibleEdge f.edge :=
    (isInvertibleEdge_iff_isIso_homMk f).2
      (by rw [hf]; exact ⟨i.hom, i.inv_hom_id, i.hom_inv_id⟩)
  obtain ⟨e₀, he₀, heq₀⟩ := hq₂.exists_equivalence_member_of_invertible f hfi
  obtain ⟨e₁, he₁⟩ := exists_iso_member_of_isPullback sq a
  have hr : IsCoCartesianFibration r := hq₂.1.of_isPullback sq
  obtain ⟨e', -, he'⟩ := hΨ.exists_baseChange hr hp.1 (isPullback_familyFibre r a)
    (isPullback_familyFibre (simplicialModuleFamilyProj k) a)
  have := (hr.of_isPullback (isPullback_familyFibre r a)).1
  have := (hp.2 a).isCoCartesianFibration.1
  have := (hq₂.2 A).isCoCartesianFibration.1
  have := (hq₂.2 ((animatedAlgebras.ofSimplicialAlgebraFunctor k).app _ a)).isCoCartesianFibration.1
  have : Quasicategory (InfinityCat.fibre (r ≫ fst _ NFin.{u + 1}) a : SSet.{u + 1}) :=
    quasicategory_of_innerFibration (familyFibreProj r a)
  have : Quasicategory (InfinityCat.fibre (simplicialModuleFamilyProj k ≫ fst _ NFin.{u + 1}) a :
      SSet.{u + 1}) :=
    quasicategory_of_innerFibration (familyFibreProj (simplicialModuleFamilyProj k) a)
  have : Quasicategory (InfinityCat.fibre (q₂ ≫ fst _ NFin.{u + 1})
      ((animatedAlgebras.ofSimplicialAlgebraFunctor k).app _ a) : SSet.{u + 1}) :=
    quasicategory_of_innerFibration
      (familyFibreProj q₂ ((animatedAlgebras.ofSimplicialAlgebraFunctor k).app _ a))
  have : Quasicategory (InfinityCat.fibre (q₂ ≫ fst _ NFin.{u + 1}) A : SSet.{u + 1}) :=
    quasicategory_of_innerFibration (familyFibreProj q₂ A)
  -- an inverse of the comparison of sheaves
  have hs := (hq₂.isSymmetricMonoidal_sections (Spec A).proj).isCoCartesianFibration
  have hqc := (isSymmetricMonoidal_qcProj hp (Spec A)).isCoCartesianFibration
  obtain ⟨hDq, D', hD', hX, hY⟩ := hD (Spec A)
  have hov : IsEquivalenceOver (qcProj (Spec A)) (coCartesianSectionsProj q₂ g) D' :=
    ⟨hD', D (Spec A), hDq, CatTransfer.areNaturallyEquivalentOver_symm hqc hY,
      CatTransfer.areNaturallyEquivalentOver_symm hs hX⟩
  have := hs.1
  have := hqc.1
  have : Quasicategory (coCartesianSections q₂ g : SSet.{u + 1}) :=
    quasicategory_of_innerFibration (coCartesianSectionsProj q₂ g)
  have : Quasicategory (QCTensor (Spec A) : SSet.{u + 1}) :=
    quasicategory_of_innerFibration (qcProj (Spec A))
  have het : InfinityCat.IsEquivalence e := isEquivalence_of_trivialFibration e fun n =>
    he _ (MorphismProperty.monomorphisms.infer_property _)
  obtain ⟨B, rfl⟩ := nerveEquiv.symm.surjective a
  refine ⟨B, D' ≫ e ≫ e₀ ≫ e₁.hom ≫ e',
    hov.isEquivalence.comp (het.comp
      (he₀.comp ((isEquivalence_of_isIso e₁.hom).comp he'.isEquivalence))), ?_⟩
  rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, he'.1, he₁, heq₀, heπ]
  exact hD'

/-- **Affine prestacks are perfect stacks**, over any commutative ring. -/
theorem isPerfectQC_spec (A : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌) :
    IsPerfectQC (Spec A) := by
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  obtain ⟨B, E, hE, hEq⟩ := exists_isEquivalence_qc_spec A
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  obtain ⟨-, hcg, hd⟩ := SimplicialModuleTuple.compactlyGenerated_member B fun K hK =>
    isCompatibleWithColimitsOfShape_familyFibreProj_simplicialModuleFamilyProj _ K hK
  let C : SymmetricMonoidalInfinityCategory.{u + 1} := qcMonoidal hq (Spec A)
  let C' : SymmetricMonoidalInfinityCategory.{u + 1} :=
    ⟨_, familyFibreProj (simplicialModuleFamilyProj k) (nerveEquiv.symm B), hq.2 _⟩
  have hC := C.isSymmetricMonoidal.isCoCartesianFibration
  have hC' := C'.isSymmetricMonoidal.isCoCartesianFibration
  have := hC.1
  have := hC'.1
  have hov : IsEquivalenceOver C.proj C'.proj E := hE.isEquivalenceOver hC hC' hEq
  have hsm : IsSymMonFunctor C.proj C'.proj E :=
    ⟨hEq, (CatTransfer.exists_inverse_preserving hC hC' hov).2.1⟩
  have hu := hov.isEquivalence_underlyingMap
  have := hu.1
  have := hu.2.1
  refine isPerfectQC_iff.2 ⟨hasAffineDiagonal_spec A,
    ⟨hu.1, (hu.isPresentableRelativeTo_iff _).2 hcg.2⟩, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · exact IsEquivalence.isDualisable_of_app (C := C) (D := C') hsm hE
      ((hd _).1 ((hu.isCardinalCompact_iff _ x).2 hx))
  · exact (hu.isCardinalCompact_iff _ x).1 ((hd _).2 (isDualisable_map (C := C) (D := C') hsm hx))

end FieldTheoryResults.SurfaceTFT

end
