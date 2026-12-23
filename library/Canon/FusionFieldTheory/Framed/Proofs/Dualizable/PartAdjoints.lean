/-
Adjoint 1-morphisms of the part on a closed set of classes.
-/
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.ArrowLifts
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.PartReading
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.ReadingSurjective
import Canon.Lemmas.CobordismGeneral.Values.AdjunctionReflect
import Canon.FusionFieldTheory.Proofs.Dualizable.ReadingReflect
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.TensorAdjunction

/-!
# Adjoint lifts in the part on a closed set of 1-morphisms

Every 1-morphism between the objects of two finite tensor categories in the reading in the
truncation is read from a bimodule category. A bimodule category whose class is among those with
adjoints has, in the part on a closed set containing them, a lift with adjoints on both sides by
one and the same 1-morphism.

## Main results

* `FusionFieldTheory.Dualizable.exists_labelReading_one_iso`: the reading is essentially
  surjective on 1-morphisms.
* `FusionFieldTheory.Dualizable.exists_swap_adjunctions_of_mem_adjointEdges`: a partner adjoint
  on both sides, for every bimodule category of the class.
* `FusionFieldTheory.Dualizable.exists_adjoint_lifts`: the lifts in the part.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace (truncation)
open CobordismLow.DimensionTwo.DualPart CobordismLow.DualLink TensorCat
open scoped CategoryTheory.Bicategory

namespace FusionFieldTheory.Dualizable

variable {k : Type} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (P : TCPresentation k A) {C E : FinTensorCat.{0, 0, 1} k}

/-- A composite class is read as a composite. -/
theorem nonempty_oneArr_comp_iso {B : FinTensorCat.{0, 0, 1} k} {M : FinBimodCat k B C}
    {N : FinBimodCat k C E} {Q : FinBimodCat k B E}
    (h : oneClass P Q = oneClass P M ≫ oneClass P N) :
    Nonempty (oneArr P M ≫ oneArr P N ≅ oneArr P Q) := by
  obtain ⟨Q', ⟨c⟩⟩ := FinBimodCat.exists_composite M N
  obtain ⟨i⟩ := (reading P).nonempty_iso_iff.2
    ((oneClass_eq_iff P (M := Q') (N := Q)).1 ((oneClass_comp P c).trans h.symm))
  exact ⟨(reading P).comp c ≪≫ i⟩

/-- Inverse classes are read as an adjunction. -/
theorem nonempty_oneArr_adjunction {u : (hoCat.mk (P.obj C) : hoCat (A.obj (1 : ℕ))) ≅
      hoCat.mk (P.obj E)} {M : FinBimodCat k C E} {N : FinBimodCat k E C}
    (hM : oneClass P M = u.hom) (hN : oneClass P N = u.inv) :
    Nonempty (oneArr P M ⊣ oneArr P N) := by
  obtain ⟨i⟩ := nonempty_oneArr_comp_iso P (Q := FinBimodCat.regular C) (M := M) (N := N)
    (by rw [oneClass_regular, hM, hN, u.hom_inv_id])
  obtain ⟨j⟩ := nonempty_oneArr_comp_iso P (Q := FinBimodCat.regular E) (M := N) (N := M)
    (by rw [oneClass_regular, hM, hN, u.inv_hom_id])
  let e := Bicategory.Equivalence.mkOfAdjointifyCounit (i ≪≫ (reading P).unit C).symm
    (j ≪≫ (reading P).unit E)
  exact ⟨⟨e.unit.hom, e.counit.hom, e.left_triangle_hom, e.right_triangle_hom⟩⟩

/-- **A bimodule category with the class of one with adjoints has a partner adjoint on both
sides**, whose class is again one with adjoints. -/
theorem exists_swap_adjunctions_of_mem_adjointEdges {M : FinBimodCat k C E}
    (hM : labelEdge P M ∈ adjointEdges P) :
    ∃ N : FinBimodCat k E C, labelEdge P N ∈ adjointEdges P ∧
      Nonempty (oneArr P M ⊣ oneArr P N) ∧ Nonempty (oneArr P N ⊣ oneArr P M) := by
  obtain ⟨C', E', M', N', hC, hE, hM', hN', ⟨adj⟩, ⟨adj'⟩, h⟩ := hM
  have inj : Function.Injective (SSet.mapπ₀ (edgeLevelMap (A.obj (1 : ℕ)))) :=
    (isWeakEquivalence_of_isIso
      ((A.obj (1 : ℕ)).map (columnIndex.hom.app ⦋1⦌).op)).bijective_mapπ₀.1
  obtain ⟨u, v, huv⟩ :=
    exists_iso_of_arrowClass_eq P.complete (oneClass P M') (oneClass P M) (inj h)
  obtain ⟨U, hU⟩ := exists_oneClass_eq P u.hom
  obtain ⟨U', hU'⟩ := exists_oneClass_eq P u.inv
  obtain ⟨V, hV⟩ := exists_oneClass_eq P v.hom
  obtain ⟨V', hV'⟩ := exists_oneClass_eq P v.inv
  obtain ⟨Q, ⟨c⟩⟩ := FinBimodCat.exists_composite M' V
  obtain ⟨Q', ⟨c'⟩⟩ := FinBimodCat.exists_composite V' N'
  obtain ⟨N, ⟨d⟩⟩ := FinBimodCat.exists_composite Q' U'
  obtain ⟨i⟩ := nonempty_oneArr_comp_iso P (M := U) (N := Q) (Q := M)
    (by rw [hU, oneClass_comp P c, hV, huv])
  obtain ⟨aU⟩ := nonempty_oneArr_adjunction P hU hU'
  obtain ⟨aV⟩ := nonempty_oneArr_adjunction P hV hV'
  obtain ⟨bU⟩ := nonempty_oneArr_adjunction P (u := u.symm) hU' hU
  obtain ⟨bV⟩ := nonempty_oneArr_adjunction P (u := v.symm) hV' hV
  have hedge : labelEdge P N = labelEdge P N' := by
    have : IsIso (oneClass P V') := hV' ▸ inferInstance
    have : IsIso (oneClass P U') := hU' ▸ inferInstance
    unfold labelEdge
    rw [oneClass_comp P d, edgeClassOf_comp_right, oneClass_comp P c', edgeClassOf_comp_left]
  refine ⟨N, hedge ▸ ⟨E', C', N', M', hE, hC, hN', hM', ⟨adj'⟩, ⟨adj⟩, rfl⟩, ⟨?_⟩, ⟨?_⟩⟩
  · exact Canon.BicatAdjunction.ofIsoLeft (Canon.BicatAdjunction.ofIsoRight
      (aU.comp (Canon.BicatAdjunction.ofIsoRight
        (Canon.BicatAdjunction.ofIsoLeft (adj.comp aV) ((reading P).comp c)) ((reading P).comp c')))
      ((reading P).comp d)) i
  · exact Canon.BicatAdjunction.ofIsoRight (Canon.BicatAdjunction.ofIsoLeft
      ((Canon.BicatAdjunction.ofIsoLeft (Canon.BicatAdjunction.ofIsoRight (bV.comp adj')
        ((reading P).comp c)) ((reading P).comp c')).comp bU)
      ((reading P).comp d)) i

variable (hA₂ : IsSymmetricMonoidalComplete (A ⋙ truncation 2 1))

/-- **The reading in the truncation is essentially surjective on 1-morphisms.** -/
theorem exists_labelReading_one_iso (T : (labelReading P hA₂).pt C ⟶ (labelReading P hA₂).pt E) :
    ∃ M : FinBimodCat k C E, Nonempty ((labelReading P hA₂).one M ≅ T) := by
  have : ((truncationMarkMap P hA₂).homFunctor ((reading P).pt C)
      ((reading P).pt E)).IsEquivalence :=
    isEquivalence_homFunctor_of_isWeakEquivalence _ _ _ _
      (fun i j => isWeakEquivalence_of_isIso (((truncationCells (A.obj (1 : ℕ))).app i).app j).hom) _ _
  let F := (truncationMarkMap P hA₂).homFunctor ((reading P).pt C) ((reading P).pt E)
  obtain ⟨M, ⟨i⟩⟩ := exists_reading_one_iso P (F.objPreimage T)
  exact ⟨M, ⟨F.mapIso i ≪≫ F.objObjPreimageIso T⟩⟩

/-- Adjoint 1-morphisms of bimodule categories are read as adjoint ones in the truncation. -/
theorem nonempty_labelReading_adjunction {M : FinBimodCat k C E} {N : FinBimodCat k E C}
    (adj : oneArr P M ⊣ oneArr P N) :
    Nonempty ((labelReading P hA₂).one M ⊣ (labelReading P hA₂).one N) :=
  ⟨(truncationMarkMap P hA₂).pseudofunctor.mapAdjunction adj⟩

variable {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {F : Set (EdgeClasses A)} {ι : D ⟶ A}
  (hF : IsClosedEdges F)
  (hι : ∀ m K, IsComponentInclusion ((ι.app m).app K) ∧
    ∀ z, z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) ↔ HasEdgesIn F m K z)
  (hD₂ : IsSymmetricMonoidalComplete (D ⋙ truncation 2 1))

include hι in
/-- 1-morphisms of the part with adjoint images are adjoint. -/
theorem nonempty_adjunction_of_targetHom {a b : LabelBicat hA₂ oneLabel}
    {x y : LabelBicat hD₂ oneLabel}
    (hx : (Extension.targetMap hD₂ hA₂ (Functor.whiskerRight ι (truncation 2 1)) oneLabel).obj x =
      a)
    (hy : (Extension.targetMap hD₂ hA₂ (Functor.whiskerRight ι (truncation 2 1)) oneLabel).obj y =
      b) {f : x ⟶ y} {g : y ⟶ x} {u : a ⟶ b} {v : b ⟶ a}
    (hu : (Extension.targetHom (hC := hD₂) (hC' := hA₂) (Functor.whiskerRight ι (truncation 2 1))
      hx hy).obj f = u)
    (hv : (Extension.targetHom (hC := hD₂) (hC' := hA₂) (Functor.whiskerRight ι (truncation 2 1))
      hy hx).obj g = v) (adj : u ⊣ v) : Nonempty (f ⊣ g) := by
  subst hx hy hu hv
  let T := Extension.targetMap hD₂ hA₂ (Functor.whiskerRight ι (truncation 2 1)) oneLabel
  have := fun a b => (full_faithful_targetMap_part hι hD₂ hA₂ a b).1
  have := fun a b => (full_faithful_targetMap_part hι hD₂ hA₂ a b).2
  obtain ⟨adj', -⟩ := CobordismGeneral.Values.exists_adjunction_of_map T (f := f) (g := g) adj
  exact ⟨adj'⟩

include hF hι in
/-- **Lifts with adjoints.** A bimodule category whose class is among those with adjoints has in
the part a lift with adjoints on both sides by one and the same 1-morphism. -/
theorem exists_adjoint_lifts (hGF : adjointEdges P ⊆ F) {M : FinBimodCat k C E}
    (hM : labelEdge P M ∈ adjointEdges P) {x y : LabelBicat hD₂ oneLabel}
    (hx : (Extension.targetMap hD₂ hA₂ (Functor.whiskerRight ι (truncation 2 1)) oneLabel).obj x =
      (labelReading P hA₂).pt C)
    (hy : (Extension.targetMap hD₂ hA₂ (Functor.whiskerRight ι (truncation 2 1)) oneLabel).obj y =
      (labelReading P hA₂).pt E) :
    ∃ (f : x ⟶ y) (g : y ⟶ x), Nonempty (f ⊣ g) ∧ Nonempty (g ⊣ f) ∧
      (Extension.targetHom (hC := hD₂) (hC' := hA₂) (Functor.whiskerRight ι (truncation 2 1))
        hx hy).obj f = (labelReading P hA₂).one M := by
  obtain ⟨N, hN, ⟨adj⟩, ⟨adj'⟩⟩ := exists_swap_adjunctions_of_mem_adjointEdges P hM
  obtain ⟨f, hf⟩ := exists_targetHom_obj_eq_one hF hι hD₂ hA₂ P M (hGF hM) hx hy
  obtain ⟨g, hg⟩ := exists_targetHom_obj_eq_one hF hι hD₂ hA₂ P N (hGF hN) hy hx
  obtain ⟨a⟩ := nonempty_labelReading_adjunction P hA₂ adj
  obtain ⟨a'⟩ := nonempty_labelReading_adjunction P hA₂ adj'
  exact ⟨f, g, nonempty_adjunction_of_targetHom hA₂ hι hD₂ hx hy hf hg a,
    nonempty_adjunction_of_targetHom hA₂ hι hD₂ hy hx hg hf a', hf⟩

end FusionFieldTheory.Dualizable
