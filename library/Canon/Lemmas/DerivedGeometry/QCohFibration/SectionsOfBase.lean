import Canon.Lemmas.DerivedGeometry.AnimatedDG.GroundInitial
import Canon.Lemmas.DerivedGeometry.QCohFibration.FamilyLocalization
import Canon.Lemmas.DerivedGeometry.ToDeRham
import Canon.Lemmas.DerivedGeometry.ZeroSheafPoint
import Canon.Lemmas.InfinityCat.FibreLocalization
import Canon.Lemmas.InfinityCat.LocalizationTwoCells
import Canon.Lemmas.InfinityCat.UnitObjects

/-!
# Functors to sheaves that depend on lengths alone

A functor to quasi-coherent sheaves that gives all tuples of one length the same value is no
localisation: the zero sheaf and the structure sheaf differ.

## Main results

* `DerivedGeometry.Prestack.ZeroOnPoint.isEmpty_iso_structureSheaf_zeroSheaf`
* `DerivedGeometry.QCohFibration.not_isLocalization_of_section`
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

/-- An isomorphism of `{*, 1}` is the identity. -/
theorem FinPtd.eq_id_of_isIso (f : FinPtd.of.{u} 1 ⟶ FinPtd.of 1) [IsIso f] : f = 𝟙 _ := by
  funext i
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim _ _
  obtain ⟨j, hj, -⟩ := Option.bind_eq_some_iff.1 (congrFun (IsIso.hom_inv_id f) (0 : Fin 1))
  exact hj.trans (congrArg some (Subsingleton.elim _ _))

/-- Objects over `{*, 1}` that are isomorphic in the total space are so in the fibre. -/
theorem nonempty_iso_underlying {V : SSet.{u}} [Quasicategory V] {q : V ⟶ NFin.{u}}
    [InnerFibration q] {x y : (underlying q : SSet.{u}) _⦋0⦌} (i : hoObj x.1 ≅ hoObj y.1) :
    Nonempty (hoObj x ≅ hoObj y) := by
  obtain ⟨g, hg⟩ := TwoCells.exists_homMk_eq i.hom
  have hg' : IsInvertibleEdge g := (isInvertibleEdge_iff_isIso_class g).2 (hg ▸ i.isIso_hom)
  have hx := (vertex_mem_fibre_iff q (NFin.pt.{u} 1) x.1).1 x.2
  have hy := (vertex_mem_fibre_iff q (NFin.pt.{u} 1) y.1).1 y.2
  let e : Edge (NFin.pt.{u} 1) (NFin.pt 1) := (g.map q).ofEq hx hy
  let f : FinPtd.of.{u} 1 ⟶ FinPtd.of 1 := nerve.homEquiv (C := FinPtd.{u}) e
  have hf : IsIso f :=
    DerivedGeometry.isIso_homEquiv_of_isInvertibleEdge
      (isInvertibleEdge_of_edge_eq (f := g.map q) rfl (hg'.map q))
  have h₁ : e = Edge.id (NFin.pt.{u} 1) := (nerve.homEquiv (C := FinPtd.{u})).injective
    ((FinPtd.eq_id_of_isIso f).trans (nerve.homEquiv_id (C := FinPtd.{u}) (NFin.pt.{u} 1)).symm)
  have hm : g.edge ∈ (underlying q).obj (op ⦋1⦌) :=
    (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨SimplexCategory.σ 0, (congrArg Edge.edge h₁).symm⟩
  let g' : Edge x y := Edge.mk ⟨g.edge, hm⟩ (Subtype.ext g.src_eq) (Subtype.ext g.tgt_eq)
  have : Quasicategory (underlying q : SSet.{u}) := quasicategory_fibre q (NFin.pt 1)
  exact ⟨@asIso _ _ _ _ _
    ((isInvertibleEdge_iff_isIso_class g').1 (isInvertibleEdge_of_map_fibre (p := q) hg'))⟩

namespace TwoCells

/-- The hom-categories of the bicategory of quasicategories. -/
local instance homCategoryQCatAgreement (a b : SSet.QCat.{u}) : Category (a ⟶ b) :=
  Bicategory.homCategory a b

/-- Functors out of a localisation that agree on the source have isomorphic values. -/
theorem nonempty_iso_app_of_isLocalizationAt {A B E : SSet.{u}} [Quasicategory A] [Quasicategory B]
    [Quasicategory E] {i : A ⟶ B} {S : A _⦋1⦌ → Prop} (hi : IsLocalizationAt S i) {f g : B ⟶ E}
    (h : i ≫ f = i ≫ g) (b : B _⦋0⦌) :
    Nonempty (hoObj (f.app _ b) ≅ hoObj (g.app _ b)) := by
  let A' : SSet.QCat.{u} := ⟨A, inferInstance⟩
  let B' : SSet.QCat.{u} := ⟨B, inferInstance⟩
  let E' : SSet.QCat.{u} := ⟨E, inferInstance⟩
  let i' : A' ⟶ B' := ObjectProperty.homMk i
  let f' : B' ⟶ E' := ObjectProperty.homMk f
  let g' : B' ⟶ E' := ObjectProperty.homMk g
  have h' : i' ≫ f' = i' ≫ g' := ObjectProperty.hom_ext _ h
  have hi' : IsLocalizationAt S i'.hom := hi
  obtain ⟨m, hm⟩ := (whiskerLeft_bijective_of_isLocalizationAt hi' f' g').2 (eqToHom h')
  have : IsIso m := isIso_of_isLocalizationAt hi' m fun a => by
    have e := (toHo_whiskerLeft_app i' m a).symm.trans
      ((congrArg (fun t => (toHo.map t).app _) hm).trans (toHo_eqToHom_app h' _))
    exact (congrArg (fun t => IsIso t) e).mpr (instIsIsoEqToHom _)
  exact ⟨(toHo.mapIso (asIso m)).app (Truncated.HomotopyCategory.mk b)⟩

end TwoCells

end InfinityCat

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k]

namespace Prestack.ZeroOnPoint

/-- On a prestack with a point over the ground ring the structure sheaf is not isomorphic to the
zero sheaf. -/
theorem isEmpty_iso_structureSheaf_zeroSheaf [Nontrivial k] {Y : Prestack k} {v : Y.points _⦋0⦌}
    (hv : Y.proj.app _ v = (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (CommAlgCat.of k k))) :
    IsEmpty (hoObj (structureSheaf Y) ≅ hoObj (zeroSheaf Y)) := by
  refine ⟨fun i => not_subsingleton_end_ground (k := k) ?_⟩
  obtain ⟨g⟩ := (isStronglyInitial_ofAlgebraFunctor_ground k).nonempty_edge
    ((toAnimated k).app _ (algebraVertex (groundSemifree k)))
  obtain ⟨w, -, hw, -⟩ := leftFibrations.exists_edge_lift Y.property v
    (g.ofEq hv.symm rfl)
  let R := groundSemifree k
  let y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌ := ⟨(w, algebraVertex R), hw⟩
  obtain ⟨e⟩ := map_iso (underlyingEvaluation _ y) ⟨i⟩
  have : Subsingleton (hoObj ((underlyingEvaluation _ y).app (op ⦋0⦌) (zeroSheaf Y)) ⟶
      hoObj ((underlyingEvaluation _ y).app (op ⦋0⦌) (zeroSheaf Y))) := by
    rw [show (underlyingEvaluation _ y).app (op ⦋0⦌) (zeroSheaf Y) =
      moduleObject R (zeroSemifree R) from Subtype.ext (Subtype.ext
        ((evaluation_zeroSheaf _ y).trans
          ((CoherentNerve.eq_vertexOf_obj (C := (moduleTuples k).Obj) _).trans
            (CoherentNerve.eq_vertexOf_obj (C := (moduleTuples k).Obj)
              (moduleObject R (zeroSemifree R)).1.1).symm)))]
    exact subsingleton_end_zero
  have h := (e.homCongr e).subsingleton
  rwa [show (underlyingEvaluation _ y).app (op ⦋0⦌) (structureSheaf Y) =
      moduleObject R (SemifreeModule.unit R.1.obj) from Subtype.ext (Subtype.ext
      ((evaluation_structureSheaf _ y).trans (unitSection_algebraVertex R)))] at h

end Prestack.ZeroOnPoint

namespace QCohFibration

open Prestack

/-- A functor to sheaves that depends on lengths alone is no localisation. -/
theorem not_isLocalizationAt_of_lengths [Nontrivial k] {Y : Prestack k} {v : Y.points _⦋0⦌}
    (hv : Y.proj.app _ v = (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (CommAlgCat.of k k))) {K : SSet.{u + 1}} [Quasicategory K]
    {L : K ⟶ QCohTensor Y} {s : NFin.{u + 1} ⟶ QCohTensor Y} (hs : L ≫ qcohProj Y ≫ s = L)
    (S : K _⦋1⦌ → Prop) : ¬ IsLocalizationAt S L := fun h => by
  have := quasicategory_QCohTensor Y
  have := quasicategory_dgAlgebra k
  have : InnerFibration (qcohProj Y) := (isSymmetricMonoidal_qcohProj
    (isCoCartesianFamily_moduleFamilyProj k) Y).isCoCartesianFibration.1
  have key (M : (QCoh Y : SSet.{u + 1}) _⦋0⦌) :
      Nonempty (hoObj M.1 ≅ hoObj (s.app _ (NFin.pt.{u + 1} 1))) := by
    have e := TwoCells.nonempty_iso_app_of_isLocalizationAt h (f := 𝟙 _) (g := qcohProj Y ≫ s)
      ((Category.comp_id L).trans hs.symm) M.1
    rwa [show (qcohProj Y ≫ s).app _ M.1 = s.app _ (NFin.pt.{u + 1} 1) from
      congrArg (s.app _) ((vertex_mem_fibre_iff _ _ _).1 M.2)] at e
  obtain ⟨a⟩ := key (structureSheaf Y)
  obtain ⟨b⟩ := key (zeroSheaf Y)
  obtain ⟨c⟩ := nonempty_iso_underlying (a ≪≫ b.symm)
  exact (ZeroOnPoint.isEmpty_iso_structureSheaf_zeroSheaf hv).elim c

variable {C : Type (u + 1)} [Category.{u} C] {T : Type (u + 1)} [Category.{u} T]
  {pr : T ⥤ Cᵒᵖ × FinPtd.{u + 1}} {G : C ⥤ Prestack k}

/-- A functor to the family of the categories `QCoh (G c)` that depends on `Cᵒᵖ × Fin_*` alone is no
localisation over an object `c` such that `G c` has a point over the ground ring. -/
theorem not_isLocalization_of_section [Nontrivial k]
    {s : nerve (Cᵒᵖ × FinPtd.{u + 1}) ⟶ total G} (hs : s ≫ proj G ≫ toPairs C = 𝟙 _) {c : C}
    {v : (G.obj c).points _⦋0⦌}
    (hv : (G.obj c).proj.app _ v = (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (CommAlgCat.of k k)))
    {l : (operatorFibre pr c : SSet.{u + 1}) ⟶ QCohTensor (G.obj c)}
    (hl : l ≫ inclusion G c = (operatorFibre pr c).ι ≫ nerveMap pr ≫ s) (W : Set _) :
    ¬ InfinityCat.IsLocalization l W := fun h => by
  obtain ⟨e, -⟩ := FurtherNotions.NerveFibre.exists_iso_fibre
    (pr ⋙ CategoryTheory.Prod.fst Cᵒᵖ FinPtd.{u + 1}) (op c)
  have : Quasicategory (operatorFibre pr c : SSet.{u + 1}) := quasicategory_of_iso e
  have := quasicategory_QCohTensor (G.obj c)
  have := mono_inclusion (G := G) c
  have hs' : s ≫ proj G = lift (smallBase (𝟭 _)) (operatorToNFin (𝟭 _)) :=
    (cancel_mono (toPairs C)).1 ((Category.assoc _ _ _).trans (hs.trans (lift_toPairs (𝟭 _)).symm))
  obtain ⟨t, ht⟩ := exists_restriction (pr := 𝟭 (Cᵒᵖ × FinPtd.{u + 1})) hs' c
  let J : NFin.{u + 1} ⟶ nerve (Cᵒᵖ × FinPtd.{u + 1}) := lift (SSet.const (nerveEquiv.symm
    (AsSmall.up.{u, u + 1, u + 1}.obj (op c)))) (𝟙 _) ≫ toPairs C
  let j : NFin.{u + 1} ⟶ (operatorFibre (𝟭 (Cᵒᵖ × FinPtd.{u + 1})) c : SSet.{u + 1}) :=
    Subcomplex.lift J (range_le_fibre _ _ _ rfl)
  have hJ : l ≫ qcohProj (G.obj c) ≫ J = (operatorFibre pr c).ι ≫ nerveMap pr := by
    have h₁ : qcohProj (G.obj c) ≫ J = inclusion G c ≫ proj G ≫ toPairs C := rfl
    rw [h₁, reassoc_of% hl, hs, Category.comp_id]
  refine not_isLocalizationAt_of_lengths hv (L := l) (s := j ≫ t) ?_ (· ∈ W)
    (isLocalizationAt_mem_of_isLocalization h)
  refine (cancel_mono (inclusion G c)).1 ?_
  simp only [Category.assoc, ht]
  rw [hl, ← reassoc_of% hJ]
  rfl

end QCohFibration

end DerivedGeometry

end
