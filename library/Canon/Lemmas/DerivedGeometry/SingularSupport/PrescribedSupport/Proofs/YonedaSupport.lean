import Canon.Bridge.Proofs.InfinityCat.Presheaves.PointClasses
import Canon.Lemmas.DerivedGeometry.SingularSupport.PrescribedSupport.Proofs.IndCoherentExtension
import Canon.Lemmas.DerivedGeometry.SingularSupport.PrescribedSupport.SupportedAlong

/-!
# Singular supports along the Yoneda embedding

The classes of points of an ind-coherent sheaf at a coherent module are the maps to it from the
image of the module under the Yoneda embedding.  So the singular support of the sheaf is the
smallest conic closed set in which it is supported along that embedding, and a coherent module
represents a sheaf with singular support in `N` exactly when its image is such a sheaf.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves*, 4.1.

## Main results

* `DerivedGeometry.indSingularSupport_eq_sInter`
* `DerivedGeometry.mem_supportedCoherentObjects_iff`
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [Field k] [CharZero k]

omit [CharZero k] in
/-- The inclusion of the ind-coherent sheaves in the presheaves, on homotopy categories. -/
theorem full_and_faithful_indCoherentModules_ι (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
    (mapHomotopyCategory ((truncation 2).map (indCoherentModules R).ι)).Full ∧
      (mapHomotopyCategory ((truncation 2).map (indCoherentModules R).ι)).Faithful := by
  have : Quasicategory kanComplexNerve.{u} := quasicategory_kanComplexNerve
  obtain ⟨P, e, -⟩ := exists_indCategory_eq_fullSubcomplex (C := (coherentModules R : SSet.{u + 1}))
  have h : ∀ S, S = InfinityCat.fullSubcomplex _ P →
      (mapHomotopyCategory ((truncation 2).map S.ι)).Full ∧
        (mapHomotopyCategory ((truncation 2).map S.ι)).Faithful := by
    rintro _ rfl
    exact ⟨full_mapHomotopyCategory_ι P, faithful_mapHomotopyCategory_ι P⟩
  exact h _ e

variable {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  {j : coherentModules R ⟶ (indCoherentModules R : SSet.{u + 1})}
  (hy : InfinityFoundations.IsYonedaEmbedding (j ≫ (indCoherentModules R).ι))

include hy

/-- **Points are maps.** The classes of points of an ind-coherent sheaf correspond to the maps to it
from images of coherent modules, and composites with edges of the coherent modules agree. -/
theorem exists_indCoherent_pointClasses (F : (indCoherentModules R : SSet.{u + 1}) _⦋0⦌) :
    ∃ β : ∀ x : (coherentModules R : SSet.{u + 1}) _⦋0⦌, (hoObj (j.app _ x) ⟶ hoObj F) →
        (hoObj kanComplexNerve.point.{u} ⟶
          hoObj ((presheaves.toHom F.1).app _ (opObjEquiv.symm x))),
      (∀ x, Function.Bijective (β x)) ∧
      ∀ {x' x : (coherentModules R : SSet.{u + 1}) _⦋0⦌} (φ : SSet.Edge x' x)
        (y : hoObj (j.app _ x) ⟶ hoObj F),
        β x' (HomotopyCategory.homMk (φ.map j).toTruncated ≫ y) =
          β x y ≫ HomotopyCategory.homMk ((InfinityCat.opEdge φ).map (presheaves.toHom F.1)).toTruncated := by
  have := quasicategory_moduleCategory R
  have : Quasicategory kanComplexNerve.{u} := quasicategory_kanComplexNerve
  obtain ⟨β, hβ, hnat⟩ := hy.exists_pointClasses (hasSmallSimplices_coherentModules R) F.1
  let I := mapHomotopyCategory ((truncation 2).map (indCoherentModules R).ι)
  obtain ⟨_, _⟩ : I.Full ∧ I.Faithful := full_and_faithful_indCoherentModules_ι R
  refine ⟨fun x y => β x (I.map y), fun x => (hβ x).comp ⟨I.map_injective, I.map_surjective⟩,
    fun φ y => ?_⟩
  exact (congrArg (β _) (I.map_comp _ _)).trans (hnat φ (I.map y))

/-- The singular support of an ind-coherent sheaf is the intersection of the conic closed sets in
which it is supported along the Yoneda embedding. -/
theorem indSingularSupport_eq_sInter (F : (indCoherentModules R : SSet.{u + 1}) _⦋0⦌) :
    indSingularSupport F = ⋂₀ {N | DG.IsConicClosed N ∧ F ∈ supportedAlong j N} := by
  obtain ⟨β, hβ, hnat⟩ := exists_indCoherent_pointClasses hy F
  refine congrArg Set.sInter (Set.ext fun N => and_congr_right fun _ => ?_)
  refine forall₅_congr fun p f _ _ P => forall₂_congr fun x _ => ?_
  refine (hβ x).2.forall.trans (forall_congr' fun y => exists_congr fun e => exists_congr fun x' =>
    exists₂_congr fun φ φ₀ => and_congr_right fun _ => and_congr_right fun _ => ?_)
  rw [← hnat, ← hnat]
  exact (hβ x').1.eq_iff

/-- A coherent module has singular support in `N` exactly when its image under the Yoneda embedding
has. -/
theorem mem_supportedCoherentObjects_iff (N : Set (PrimeSpectrum (DG.SingularityRing R.1)))
    (x : (coherentModules R : SSet.{u + 1}) _⦋0⦌) :
    x ∈ supportedCoherentObjects j hy N ↔ j.app _ x ∈ supportedObjects j hy N := by
  have := quasicategory_moduleCategory R
  have : Quasicategory kanComplexNerve.{u} := quasicategory_kanComplexNerve
  have : Quasicategory (coherentModules R : SSet.{u + 1}).op := JoyalHorn.quasicategory_op
  obtain ⟨el, -, hel⟩ := hy.exists_elements
  obtain ⟨θ, -, hθ⟩ := (hel (opObjEquiv.symm x)).2
  refine ⟨fun ⟨F, hF, η, hη⟩ => ?_, fun h => ⟨_, h, θ, hθ⟩⟩
  obtain ⟨i⟩ := areNaturallyEquivalent_iff_natEquiv.1
    (areNaturallyEquivalent_of_isUniversalArrow_point
      (hasSmallSimplices_coherentModules R).op hη hθ)
  let I := mapHomotopyCategory ((truncation 2).map (indCoherentModules R).ι)
  obtain ⟨_, _⟩ : I.Full ∧ I.Faithful := full_and_faithful_indCoherentModules_ι R
  have i' : I.obj (HomotopyCategory.mk F) ≅ I.obj (HomotopyCategory.mk (j.app _ x)) :=
    eqToIso (congrArg hoObj (diagramVertex_homOfVertex_eq F.1).symm) ≪≫ i ≪≫
      eqToIso (congrArg hoObj (diagramVertex_homOfVertex_eq (j.app _ x).1))
  refine (indSingularSupport_eq_sInter hy _).trans_subset (Set.Subset.trans ?_
    ((indSingularSupport_eq_sInter hy F).symm.trans_subset hF))
  exact Set.sInter_subset_sInter fun N hN =>
    ⟨hN.1, mem_supportedAlong_of_iso (I.preimageIso i') hN.2⟩

end DerivedGeometry

end
