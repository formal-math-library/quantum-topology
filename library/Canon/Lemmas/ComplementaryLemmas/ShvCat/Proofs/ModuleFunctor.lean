import Canon.AlgebraicGeometry.Prestack.ShvCat
import Canon.Bridge.Proofs.InfinityCat.PresentablyMonoidalOfColimits
import Canon.Lemmas.ComplementaryLemmas.ShvCat.Proofs.AlgebraFamilies
import Canon.Lemmas.DerivedGeometry.SimplicialModules.Proofs.BaseChangeColimits
import Canon.Lemmas.DerivedGeometry.SimplicialModules.Proofs.FibreGenerated
import Canon.Lemmas.DerivedGeometry.SimplicialModules.Proofs.TensorColimits
import Canon.Lemmas.InfinityCat.CompactlyGeneratedDualisable

/-!
# The modules over simplicial algebras as a functor to presentable infinity-categories

The modules over the simplicial commutative `k`-algebras form a family of presentably symmetric
monoidal infinity-categories in which base change preserves colimits.  Such a family is classified
by a functor to the commutative algebras among presentable infinity-categories.

See more: Lurie, *Higher algebra*, Remark 4.8.1.9; D. Gaitsgory, *Sheaves of categories and the
notion of 1-affineness*, Section 1.1.

## Main results

* `ComplementaryLemmas.FamilyAlgebras.exists_classifyingAlgebras`: the functor that classifies a family.
* `ComplementaryLemmas.nonempty_moduleFunctor`: the functor of modules over simplicial algebras.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityCat.LocalizationExistence DerivedGeometry

noncomputable section

namespace ComplementaryLemmas

namespace FamilyAlgebras

variable {X K : SSet.{u}} {q : X ⟶ K ⊗ NFin.{u}}

/-- Base change between the underlying infinity-categories of the members preserves colimits if it
does so for the family of these infinity-categories. -/
theorem preservesSmallColimits_memberMap (hq : IsCoCartesianFamily q) {s t : K _⦋0⦌}
    (f : Edge s t)
    (h : ∀ L : SSet.{u}, (∀ n, Small.{w} (L.obj n)) →
      ∃ F, IsAssociatedFunctor (familyAt q (NFin.pt 1)) f F ∧ PreservesColimitsOfShape L F)
    {T : (fibre q (s, NFin.pt 1) : SSet.{u}) ⟶ (fibre q (t, NFin.pt 1) : SSet.{u})}
    (hT : IsAssociatedFunctor q (pairEdge f (Edge.id (NFin.pt 1))) T) :
    SSet.PreservesSmallColimits.{w}
      (memberMap q (x := (s, NFin.pt 1)) (y := (t, NFin.pt 1)) T) := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have := (hq.2 s).isCoCartesianFibration.1
  have := (hq.2 t).isCoCartesianFibration.1
  have : Quasicategory (fibre (familyFibreProj q s) (NFin.pt 1) : SSet.{u}) :=
    quasicategory_fibre _ _
  have : Quasicategory (fibre (familyFibreProj q t) (NFin.pt 1) : SSet.{u}) :=
    quasicategory_fibre _ _
  have sq := isPullback_familyAt q (NFin.pt.{u} 1)
  have hp := hq.1.of_isPullback sq
  let i : ∀ s, (fibre (familyAt q (NFin.pt.{u} 1)) s : SSet.{u}) ≅
      (fibre (familyFibreProj q s) (NFin.pt 1) : SSet.{u}) := fun s =>
    fibreFibreIso (q ≫ fst K NFin.{u}) (q ≫ snd K NFin.{u}) s (NFin.pt 1)
  have hi : ∀ s, (i s ≪≫ memberFibreIso q (s, NFin.pt 1)).hom ≫ (fibre q (s, NFin.pt 1)).ι =
      (fibre (familyAt q (NFin.pt.{u} 1)) s).ι ≫ (fibre (q ≫ snd K NFin.{u}) (NFin.pt 1)).ι :=
    fun s => by
      rw [Iso.trans_hom, Category.assoc]
      exact (congrArg ((i s).hom ≫ ·) (memberFibreIso_hom_ι q (s, NFin.pt 1))).trans
        (fibreFibreIso_hom_ι _ _ _ _)
  refine (preservesSmallColimits_iff _).2 fun L hL => ?_
  obtain ⟨F, hF, hFL⟩ := h L hL
  have := hp.1
  have : Quasicategory (fibre (familyAt q (NFin.pt.{u} 1)) t : SSet.{u}) := quasicategory_fibre _ _
  have hT' := IsAssociatedFunctor.of_isPullback_named sq (v := (s, NFin.pt.{u} 1))
    (v' := (t, NFin.pt.{u} 1)) f (pairEdge f (Edge.id (NFin.pt.{u} 1)))
    (Prod.ext rfl (InfinityCat.const_app_edge (Y := K) (NFin.pt.{u} 1) f.edge))
    (Prod.ext rfl (InfinityCat.const_app_vertex (X := K) (NFin.pt.{u} 1) s))
    (Prod.ext rfl (InfinityCat.const_app_vertex (X := K) (NFin.pt.{u} 1) t)) (hi s) (hi t) hT
  have e := IsAssociatedFunctor.areNaturallyEquivalent hp rfl hF hT'
  have hL' : PreservesColimitsOfShape L ((i s ≪≫ memberFibreIso q (s, NFin.pt 1)).hom ≫ T ≫
      (i t ≪≫ memberFibreIso q (t, NFin.pt 1)).inv) := fun c x hc =>
    (IsColimitCocone.comp_iff_of_areNaturallyEquivalent e hc.1).1 (hFL c x hc)
  have hm := hL'.iso_comp_iso (i s).symm (i t)
  simpa using hm

/-- **A family of presentably symmetric monoidal infinity-categories is classified by a functor to
the commutative algebras among presentable infinity-categories**, if base change between its
members preserves colimits. -/
theorem exists_classifyingAlgebras [Quasicategory K] {hq : IsCoCartesianFamily q}
    (hC : ∀ s, (familyMember hq s).IsPresentablySymmetricMonoidal.{w})
    (hT : ∀ {s t : K _⦋0⦌} (f : Edge s t) (L : SSet.{u}), (∀ n, Small.{w} (L.obj n)) →
      ∃ F, IsAssociatedFunctor (familyAt q (NFin.pt 1)) f F ∧ PreservesColimitsOfShape L F) :
    ∃ (g : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ commutativeAlgebras PrLTensor.proj.{w, u}) (e : _),
      IsClassifyingEquivalence (lift (SSet.uliftFunctor.map (fst K NFin.{u}) ≫ g)
        (SSet.uliftFunctor.map (snd K NFin.{u}) ≫ NFin.ofULift) ≫ algebraEval PrLTensor.proj ≫
          PrLTensor.inclusion ≫ CatInftyTimes.product) q e := by
  obtain ⟨d, c, hc, hd, hdc⟩ := exists_familyDiagram hC fun f => by
    obtain ⟨T, hTf⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hq.1
      (pairEdge f (Edge.id (NFin.pt.{u} 1)))
    exact ⟨T, hTf, preservesSmallColimits_memberMap hq f (hT f) hTf⟩
  obtain ⟨g, rfl⟩ := exists_map_commutativeAlgebras d hd hdc
  have h := Exists.intro c hc
  rw [Category.assoc] at h
  exact ⟨g, h⟩

end FamilyAlgebras

open FamilyAlgebras in
/-- **The functor that takes a simplicial algebra to its modules exists.** -/
theorem nonempty_moduleFunctor (k : Type u) [CommRing k] : Nonempty (ModuleFunctor k) := by
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  have hC : ∀ s, (familyMember hq s).IsPresentablySymmetricMonoidal.{u} := fun s => by
    obtain ⟨A, rfl⟩ := nerveEquiv.symm.surjective s
    have h := isCompatibleWithColimitsOfShape_familyFibreProj_simplicialModuleFamilyProj (k := k)
      (nerveEquiv.symm A)
    have hg : InfinityCat.IsCompactlyGenerated.{u}
        (underlying (familyMember hq (nerveEquiv.symm A)).proj : SSet.{u + 1}) :=
      (SimplicialModuleTuple.compactlyGenerated_member A h).2.1
    have : Quasicategory (underlying (familyMember hq (nerveEquiv.symm A)).proj : SSet.{u + 1}) :=
      hg.1
    exact SymmetricMonoidalInfinityCategory.isPresentablySymmetricMonoidal_of_compatible _
      hg.isPresentable h
  obtain ⟨g, e, h⟩ := exists_classifyingAlgebras hC fun φ L _ =>
    exists_isAssociatedFunctor_preservesColimitsOfShape_simplicialModuleFamilyProj k L φ
  exact ⟨⟨g, e, h⟩⟩

end ComplementaryLemmas
