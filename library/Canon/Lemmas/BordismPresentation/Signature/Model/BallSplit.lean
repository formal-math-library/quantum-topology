/-
A ball followed by a tensor product of balls has the extension property.
-/
import Canon.Lemmas.BordismPresentation.Signature.Model.BallTrees

/-!
# Balls which split

A space glued of a piece with the extension property and two separate pieces with it, each meeting
the first in a part with it, has the extension property.  So a composite in which a ball is
followed by a tensor product of two balls has it: with a tensor product of balls followed by a
ball, these are the halves of a bubble one of whose legs is cut into a cap and a cup.

## Main results

* `tietzeExtension_hom_comp_tensor`.
* `tietzeExtension_obj_unit_tensor`, `tietzeExtension_obj_tensor_unit`.
* `tietzeExtension_of_isBallBounded`.
-/

open scoped Manifold ContDiff Topology
open Set Function Topology CategoryTheory Bicategory BordismB BordismB.CSig Bordism

noncomputable section

namespace BordismPresentation.Signature

variable {A B : Obj}

/-- The inclusion of the incoming bounding surface in the bounding 3-manifold. -/
theorem isClosedEmbedding_boundaryIncl_inclIn (f : CSig.Hom A B) :
    IsClosedEmbedding fun y : A.bounding.carrier => f.boundaryIncl (f.inclIn y) := by
  refine ((Hom.continuous_incl f).2.comp (Hom.continuous_incl f).1.2.1).isClosedEmbedding
    fun y y' h => ?_
  obtain ⟨G, c₁, c₂, c, hG, hC, hin, -⟩ := f.isClosedUp
  have h' := congrArg Prod.snd (f.bounding.injective_targetCollar h)
  exact hG.injective_left (hC.injective_left
    ((congrFun hin y).symm.trans (h'.trans (congrFun hin y'))))

open Bordism.ComponentwiseSignatureBordismBicategory.IsCirclePseudomonoid in
/-- A bounding 3-manifold which is a ball has the extension property. -/
theorem tietzeExtension_of_isBallBounded {f : CSig.Hom A B} (h : IsBallBounded f) :
    TietzeExtension.{0, 0} f.bounding.carrier := by
  obtain ⟨e⟩ := h
  have := tietzeExtension_closedBall.{0} (n := 3)
  exact TietzeExtension.of_homeo e

section Cells

variable {M : ComponentwiseSignatureBordismBicategory} {a a' b b' c : M.toSymMonBicat.carrier}

/-- A ball followed by a tensor product of two balls has the extension property. -/
theorem tietzeExtension_hom_comp_tensor (g : c ⟶ M.toSymMonBicat.monoidal.tensorObj a a')
    (f : a ⟶ b) (f' : a' ⟶ b') [TietzeExtension.{0, 0} (M.hom g).bounding.carrier]
    [TietzeExtension.{0, 0} (M.hom f).bounding.carrier]
    [TietzeExtension.{0, 0} (M.hom f').bounding.carrier]
    [TietzeExtension.{0, 0} (M.obj a).bounding.carrier]
    [TietzeExtension.{0, 0} (M.obj a').bounding.carrier] :
    TietzeExtension.{0, 0}
      (M.hom (g ≫ M.toSymMonBicat.monoidal.tensorHom f f')).bounding.carrier := by
  set T := M.toSymMonBicat.monoidal.tensorHom f f'
  obtain ⟨-, -, ⟨⟨hk, hk'⟩, hc, ⟨hd, -⟩, hd', -⟩, -, -, hi, hi', -⟩ := M.isTensorUnion.1 f f'
  obtain ⟨es, es', hcs⟩ := isClosedEmbedding_boundSum a a'
  obtain ⟨-, hl, -, -, -, -⟩ := M.bicategoryCells.isGluing g T
  let _ : TopologicalSpace.MetrizableSpace (M.hom (g ≫ T)).bounding.carrier :=
    Manifold.metrizableSpace ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) (M.hom (g ≫ T)).bounding.carrier
  let _ : MetricSpace (M.hom (g ≫ T)).bounding.carrier :=
    TopologicalSpace.metrizableSpaceMetric (M.hom (g ≫ T)).bounding.carrier
  set k₁ := M.bicategoryCells.boundInl g T
  set k₂ := M.bicategoryCells.boundInr g T
  have e₁ : IsClosedEmbedding k₁ := hl.1.1.isClosedEmbedding hl.2.1.1
  have e₂ : IsClosedEmbedding k₂ := hl.1.2.isClosedEmbedding hl.2.1.2
  have el := e₂.comp (hd.contMDiff.continuous.isClosedEmbedding hk)
  have er := e₂.comp (hd'.contMDiff.continuous.isClosedEmbedding hk')
  have ei := e₂.comp (isClosedEmbedding_boundaryIncl_inclIn (M.hom T))
  let P := range (k₂ ∘ M.boundTensorInl f f')
  let R := range (k₂ ∘ M.boundTensorInr f f')
  have hmeet : ∀ z, (k₁ z ∈ P → k₁ z ∈ range ((k₂ ∘ fun y => (M.hom T).boundaryIncl
        ((M.hom T).inclIn y)) ∘ M.boundSumInl a a')) ∧
      (k₁ z ∈ R → k₁ z ∈ range ((k₂ ∘ fun y => (M.hom T).boundaryIncl
        ((M.hom T).inclIn y)) ∘ M.boundSumInr a a')) := fun z => by
    constructor <;> rintro ⟨w, hw⟩ <;>
      obtain ⟨y, -, hy⟩ := (hl.2.2.1.2 _ _).1 hw.symm <;>
      rcases (hcs.sup_eq_top.ge (Set.mem_univ y) :
        y ∈ range (M.boundSumInl a a') ∪ range (M.boundSumInr a a')) with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · exact ⟨p, (congrArg k₂ hy.symm).trans hw⟩
    · exact (Set.disjoint_left.1 hc.disjoint ⟨w, rfl⟩ ⟨_, (hy.trans (hi' _ p)).symm⟩).elim
    · exact (Set.disjoint_left.1 hc.disjoint ⟨_, (hy.trans (hi _ p)).symm⟩ ⟨w, rfl⟩).elim
    · exact ⟨p, (congrArg k₂ hy.symm).trans hw⟩
  have hP : range k₁ ∩ P = range ((k₂ ∘ fun y => (M.hom T).boundaryIncl
      ((M.hom T).inclIn y)) ∘ M.boundSumInl a a') := by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨⟨z, rfl⟩, h⟩
      exact (hmeet z).1 h
    · rintro _ ⟨p, rfl⟩
      exact ⟨⟨_, (hl.2.2.1.2 _ _).2 ⟨_, rfl, rfl⟩⟩, _, congrArg k₂ (hi _ p).symm⟩
  have hPR : Disjoint P R := by
    rw [disjoint_left]
    rintro _ ⟨w, rfl⟩ ⟨w', h⟩
    exact Set.disjoint_left.1 hc.disjoint ⟨w, rfl⟩ ⟨w', e₂.injective h⟩
  have hR : (range k₁ ∪ P) ∩ R = range ((k₂ ∘ fun y => (M.hom T).boundaryIncl
      ((M.hom T).inclIn y)) ∘ M.boundSumInr a a') := by
    rw [union_inter_distrib_right, hPR.inter_eq, union_empty]
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨⟨z, rfl⟩, h⟩
      exact (hmeet z).2 h
    · rintro _ ⟨p, rfl⟩
      exact ⟨⟨_, (hl.2.2.1.2 _ _).2 ⟨_, rfl, rfl⟩⟩, _, congrArg k₂ (hi' _ p).symm⟩
  have := tietzeExtension_range e₁
  have : TietzeExtension.{0, 0} P := tietzeExtension_range el
  have : TietzeExtension.{0, 0} R := tietzeExtension_range er
  have hs := tietzeExtension_range (ei.comp es)
  have hs' := tietzeExtension_range (ei.comp es')
  have := tietzeExtension_union e₁.isClosed_range el.isClosed_range
    (@TietzeExtension.of_homeo _ _ _ _ hs (Homeomorph.setCongr hP))
  have := tietzeExtension_union (e₁.isClosed_range.union el.isClosed_range) er.isClosed_range
    (@TietzeExtension.of_homeo _ _ _ _ hs' (Homeomorph.setCongr hR))
  have hu : range k₁ ∪ P ∪ R = univ := eq_univ_of_forall fun z => by
    rcases hl.2.2.1.1.ge (mem_univ z) with h | ⟨w, rfl⟩
    · exact Or.inl (Or.inl h)
    · rcases (hc.sup_eq_top.ge (Set.mem_univ w) :
          w ∈ range (M.boundTensorInl f f') ∪ range (M.boundTensorInr f f'))
        with ⟨p, rfl⟩ | ⟨p, rfl⟩
      · exact Or.inl (Or.inr ⟨p, rfl⟩)
      · exact Or.inr ⟨p, rfl⟩
  exact TietzeExtension.of_homeo
    ((Homeomorph.Set.univ _).symm.trans (Homeomorph.setCongr hu.symm))

/-- The bounding surface of the unit tensored with an object has the extension property when
that of the object has it. -/
theorem tietzeExtension_obj_unit_tensor [TietzeExtension.{0, 0} (M.obj a).bounding.carrier] :
    TietzeExtension.{0, 0} (M.obj (M.toSymMonBicat.monoidal.tensorObj
      M.toSymMonBicat.monoidal.tensorUnit.unit a)).bounding.carrier := by
  obtain ⟨-, e, hc⟩ := isClosedEmbedding_boundSum M.toSymMonBicat.monoidal.tensorUnit.unit a
  have := isEmpty_bounding_unit M
  have := tietzeExtension_range e
  exact TietzeExtension.of_homeo ((Homeomorph.Set.univ _).symm.trans (Homeomorph.setCongr
    (by simpa [range_eq_empty] using hc.sup_eq_top.symm : univ = range (M.boundSumInr _ a))))

/-- The bounding surface of an object tensored with the unit has the extension property when
that of the object has it. -/
theorem tietzeExtension_obj_tensor_unit [TietzeExtension.{0, 0} (M.obj a).bounding.carrier] :
    TietzeExtension.{0, 0} (M.obj (M.toSymMonBicat.monoidal.tensorObj a
      M.toSymMonBicat.monoidal.tensorUnit.unit)).bounding.carrier := by
  obtain ⟨e, -, hc⟩ := isClosedEmbedding_boundSum a M.toSymMonBicat.monoidal.tensorUnit.unit
  have := isEmpty_bounding_unit M
  have := tietzeExtension_range e
  exact TietzeExtension.of_homeo ((Homeomorph.Set.univ _).symm.trans (Homeomorph.setCongr
    (by simpa [range_eq_empty] using hc.sup_eq_top.symm : univ = range (M.boundSumInl a _))))

end Cells

end BordismPresentation.Signature
