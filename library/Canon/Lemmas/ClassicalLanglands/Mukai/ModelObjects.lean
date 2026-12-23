import Canon.DerivedGeometry.DerivedQCohTensor
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.ComplexHomology
import Canon.Lemmas.ClassicalLanglands.Mukai.DerivedAdjunctionModel
import Canon.Lemmas.ClassicalLanglands.Mukai.ModelTransport
import Canon.Lemmas.InfinityCat.InvertibleClass
import Canon.Lemmas.InfinityCat.Monadicity.ComparisonCriterion
import Canon.Lemmas.InfinityCat.RelativeLocalization.Comparison
import Mathlib.Algebra.Homology.DerivedCategory.TStructure

/-!
# Sheaves as objects of a family of derived categories

In a family of derived categories of quasi-coherent sheaves the fibre over a scheme is a
localisation of its K-flat complexes.  So every object of the fibre is represented by a K-flat
complex, and on a quasi-compact separated scheme a quasi-coherent sheaf in a degree is an object
of the fibre, unique up to an invertible edge.

## Main definitions and results

* `AlgebraicGeometry.Scheme.IsDerivedQCohFamily.isRepresentedBy_iff`: representation in terms of
  the localisation of K-flat complexes.
* `AlgebraicGeometry.Scheme.IsDerivedQCohFamily.exists_isRepresentedBy`: every object is
  represented.
* `AlgebraicGeometry.Scheme.IsDerivedQCohFamily.exists_isSheafInDegree`: a quasi-coherent sheaf in
  a degree exists.
* `AlgebraicGeometry.Scheme.IsDerivedQCohFamily.exists_edge_of_isSheafInDegree`: it is unique up
  to an invertible edge.
-/

universe u

open CategoryTheory Limits Opposite Simplicial SSet InfinityCat

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace AlgebraicGeometry.Scheme

open Modules

variable {S : Scheme.{u}} {P : ObjectProperty (Over S)} {E : SSet.{u + 1}}
  {L : nerve (KFlatTuple P) ⟶ E} {q : E ⟶ operatorBase P} (h : IsDerivedQCohFamily P L q)

namespace IsDerivedQCohFamily

/-- Representation is an invertible edge to the value at the complex. -/
theorem isRepresentedBy_iff {X : P.FullSubcategory}
    (x : (familyValue q X : SSet.{u + 1}) _⦋0⦌)
    (K : (isKFlatQuasicoherent X.obj.left).FullSubcategory) :
    IsModelledOn q L x K ↔
      ∃ e : Edge x ((h.modelLocalization X).app (op ⦋0⦌) (nerveEquiv.symm K)),
        InfinityCat.IsInvertibleEdge e := by
  have hv : (((h.modelLocalization X).app (op ⦋0⦌) (nerveEquiv.symm K)) : E _⦋0⦌) =
      L.app (op ⦋0⦌) (nerveEquiv.symm (⟨X, 1, fun _ => K⟩ : KFlatTuple P)) :=
    (congr($(h.modelLocalization_ι X).app (op ⦋0⦌) (nerveEquiv.symm K))).trans
      (congrArg (L.app _) (nerveEquiv.injective rfl))
  refine ⟨fun ⟨y, e, hy, he⟩ => ?_, fun ⟨e, he⟩ => ⟨_, e, hv, he⟩⟩
  obtain rfl : y = (h.modelLocalization X).app (op ⦋0⦌) (nerveEquiv.symm K) :=
    Subtype.ext (hy.trans hv.symm)
  exact ⟨e, he⟩

include h in
/-- Every object of a fibre is represented by a K-flat complex. -/
theorem exists_isRepresentedBy {X : P.FullSubcategory}
    (x : (familyValue q X : SSet.{u + 1}) _⦋0⦌) :
    ∃ K : (isKFlatQuasicoherent X.obj.left).FullSubcategory, IsModelledOn q L x K := by
  have := h.quasicategory_derivedQCoh X
  obtain ⟨a, ⟨i⟩⟩ := exists_vertexIso_of_isLocalizationAt (h.isLocalizationAt_modelLocalization X) x
  obtain ⟨K, rfl⟩ := nerveEquiv.symm.surjective a
  exact ⟨K, (h.isRepresentedBy_iff x K).2 (exists_isInvertibleEdge_of_iso i.symm)⟩

section Derived

variable {X : P.FullSubcategory} [X.obj.left.IsSeparated] [CompactSpace X.obj.left]
  [HasDerivedCategory.{u + 1} (qcProp X.obj.left).FullSubcategory]

/-- K-flat complexes that are isomorphic in the derived category have values joined by an
invertible edge. -/
theorem exists_edge_of_iso_kFlatToDerived
    {K M : (isKFlatQuasicoherent X.obj.left).FullSubcategory}
    (e : (kFlatToDerived X.obj.left).obj K ≅ (kFlatToDerived X.obj.left).obj M) :
    ∃ a : Edge ((h.modelLocalization X).app (op ⦋0⦌) (nerveEquiv.symm K))
      ((h.modelLocalization X).app (op ⦋0⦌) (nerveEquiv.symm M)), InfinityCat.IsInvertibleEdge a := by
  have := h.quasicategory_derivedQCoh X
  have := isLocalization_kFlatToDerived (X := X.obj.left)
  let l := h.modelLocalization X
  let G : (isKFlatQuasicoherent X.obj.left).FullSubcategory ⥤
      ((truncation 2).obj (familyValue q X : SSet.{u + 1})).HomotopyCategory :=
    { obj := fun A => Truncated.HomotopyCategory.mk (l.app _ (nerveEquiv.symm A))
      map := fun f => Truncated.HomotopyCategory.homMk ((nerve.edgeMk f).map l).toTruncated
      map_id := fun A => (congrArg (fun t => Truncated.HomotopyCategory.homMk (Edge.toTruncated t))
        ((congrArg (fun t : Edge _ _ => t.map l) (nerve.edgeMk_id A)).trans
          (Edge.map_id _ _))).trans (Truncated.HomotopyCategory.homMk_id _)
      map_comp := fun f g => (Truncated.HomotopyCategory.homMk_comp_homMk
        (((nerve.nonempty_compStruct_iff f g (f ≫ g)).2 rfl).some.map l).toTruncated).symm }
  have hG : (kFlatQuasiIso X.obj.left).IsInvertedBy G := fun A B f hf =>
    (SSet.isInvertibleEdge_iff_isIso_homMk ((nerve.edgeMk f).map l)).1
      ((h.isLocalizationAt_modelLocalization X).1 (ComposableArrows.mk₁ f) hf)
  exact exists_isInvertibleEdge_of_iso
    ((Localization.fac G hG (kFlatToDerived X.obj.left)).symm.app K ≪≫
      (Localization.lift G hG (kFlatToDerived X.obj.left)).mapIso e ≪≫
        (Localization.fac G hG (kFlatToDerived X.obj.left)).app M)

omit [X.obj.left.IsSeparated] [CompactSpace X.obj.left] in
/-- A K-flat complex with cohomology in one degree is that cohomology in the derived category. -/
theorem nonempty_kFlatToDerived_iso_single {n : ℤ}
    (K : (isKFlatQuasicoherent X.obj.left).FullSubcategory)
    (h₀ : ∀ m : ℤ, m ≠ n → IsZero (K.obj.homology m))
    {M : (qcProp X.obj.left).FullSubcategory} (e : K.obj.homology n ≅ M.obj) :
    Nonempty ((kFlatToDerived X.obj.left).obj K ≅
      (DerivedCategory.singleFunctor (qcProp X.obj.left).FullSubcategory n).obj M) := by
  let A := Scheme.liftQuasicoherent K.obj K.property.1
  have hz : ∀ m : ℤ, m ≠ n →
      IsZero ((DerivedCategory.homologyFunctor _ m).obj (DerivedCategory.Q.obj A)) := fun m hm => by
    refine IsZero.of_iso ?_ ((DerivedCategory.homologyFunctorFactors _ m).app A)
    rw [IsZero.iff_id_eq_zero]
    exact ObjectProperty.hom_ext _
      (((h₀ m hm).of_iso (homologyLiftIso K.obj K.property.1 m)).eq_of_src _ _)
  have : (DerivedCategory.Q.obj A).IsGE n :=
    (DerivedCategory.isGE_iff _ n).2 fun m hm => hz m hm.ne
  have : (DerivedCategory.Q.obj A).IsLE n :=
    (DerivedCategory.isLE_iff _ n).2 fun m hm => hz m hm.ne'
  obtain ⟨N, ⟨eN⟩⟩ :=
    DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE (DerivedCategory.Q.obj A) n
  let i : N ≅ M :=
    ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ n).app N).symm ≪≫
      (DerivedCategory.homologyFunctor _ n).mapIso eN.symm ≪≫
        (DerivedCategory.homologyFunctorFactors _ n).app A ≪≫
          (qcProp X.obj.left).ι.preimageIso (homologyLiftIso K.obj K.property.1 n ≪≫ e)
  exact ⟨eN ≪≫ (DerivedCategory.singleFunctor _ n).mapIso i⟩

end Derived

include h in
/-- A quasi-coherent sheaf in any degree is an object of the fibre over a quasi-compact separated
scheme. -/
theorem exists_isSheafInDegree {X : P.FullSubcategory} [X.obj.left.IsSeparated]
    [CompactSpace X.obj.left] (M : X.obj.left.Modules)
    (hM : SheafOfModules.IsQuasicoherent (R := X.obj.left.ringCatSheaf) M) (n : ℤ) :
    ∃ c, IsPlacedSheaf q L M n c := by
  have := h.quasicategory_derivedQCoh X
  obtain ⟨r, U, hU, hcov⟩ := exists_finite_affine_cover X.obj.left
  let hU' (i : ULift.{u} (Fin r)) : IsAffineOpen (U i.down) := hU i.down
  have hcov' : ⨆ i : ULift.{u} (Fin r), U i.down = ⊤ := Equiv.ulift.iSup_comp.trans hcov
  let M' : (qcProp X.obj.left).FullSubcategory := ⟨M, hM⟩
  let A : CochainComplex (qcProp X.obj.left).FullSubcategory ℤ :=
    (HomologicalComplex.single _ (.up ℤ) n).obj M'
  let B := (kFlatReplacement hU').obj A
  have h₁ := quasiIso_kFlatReplacementToSections hU' A
  have h₂ := quasiIso_toSectionsReplacement hU' hcov' A
  let i (m : ℤ) : B.homology m ≅ A.homology m :=
    isoOfQuasiIsoAt ((kFlatReplacementToSections hU').app A) m ≪≫
      (isoOfQuasiIsoAt ((toSectionsReplacement hU').app A) m).symm
  let K := (toKFlat hU').obj A
  let j (m : ℤ) : K.obj.homology m ≅ (qcProp X.obj.left).ι.obj (A.homology m) :=
    (B.sc m).mapHomologyIso (qcProp X.obj.left).ι ≪≫ (qcProp X.obj.left).ι.mapIso (i m)
  refine ⟨(h.modelLocalization X).app (op ⦋0⦌) (nerveEquiv.symm K), K,
    (h.isRepresentedBy_iff _ K).2 ⟨Edge.id _, isInvertibleEdge_id _⟩, fun m hm => ?_,
    ⟨j n ≪≫ (qcProp X.obj.left).ι.mapIso
      (HomologicalComplex.singleObjHomologySelfIso (.up ℤ) n M')⟩⟩
  exact ((qcProp X.obj.left).ι.map_isZero
    (HomologicalComplex.isZero_single_obj_homology _ _ _ _ hm)).of_iso (j m)

include h in
/-- A sheaf in a degree is unique up to an invertible edge. -/
theorem exists_edge_of_isSheafInDegree {X : P.FullSubcategory} [X.obj.left.IsSeparated]
    [CompactSpace X.obj.left] {M M' : X.obj.left.Modules} (e : M ≅ M') {n : ℤ}
    {c c' : (familyValue q X : SSet.{u + 1}) _⦋0⦌} (hc : IsPlacedSheaf q L M n c)
    (hc' : IsPlacedSheaf q L M' n c') :
    ∃ a : Edge c c', InfinityCat.IsInvertibleEdge a := by
  have := h.quasicategory_derivedQCoh X
  let : HasDerivedCategory.{u + 1} (qcProp X.obj.left).FullSubcategory :=
    HasDerivedCategory.standard _
  obtain ⟨K, hK, hK₀, ⟨eK⟩⟩ := hc
  obtain ⟨K', hK', hK₀', ⟨eK'⟩⟩ := hc'
  obtain ⟨a, ha⟩ := (h.isRepresentedBy_iff c K).1 hK
  obtain ⟨a', ha'⟩ := (h.isRepresentedBy_iff c' K').1 hK'
  let N : (qcProp X.obj.left).FullSubcategory :=
    ⟨M', (qcProp X.obj.left).prop_of_iso eK' (isQuasicoherent_homology K'.obj K'.property.1 n)⟩
  obtain ⟨f⟩ := nonempty_kFlatToDerived_iso_single K hK₀ (M := N) (eK ≪≫ e)
  obtain ⟨f'⟩ := nonempty_kFlatToDerived_iso_single K' hK₀' (M := N) eK'
  obtain ⟨b, hb⟩ := h.exists_edge_of_iso_kFlatToDerived (f ≪≫ f'.symm)
  rw [isInvertibleEdge_iff_edge, SSet.isInvertibleEdge_iff_isIso_homMk] at ha ha' hb
  exact exists_isInvertibleEdge_of_iso
    (asIso (Truncated.HomotopyCategory.homMk a.toTruncated) ≪≫
      asIso (Truncated.HomotopyCategory.homMk b.toTruncated) ≪≫
        (asIso (Truncated.HomotopyCategory.homMk a'.toTruncated)).symm)

end IsDerivedQCohFamily

end AlgebraicGeometry.Scheme
