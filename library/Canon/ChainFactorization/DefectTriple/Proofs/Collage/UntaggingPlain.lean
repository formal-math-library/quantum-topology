/-
Functors extended from split unions invert forgetting that plain pieces are split.
-/
import Canon.Bridge.Proofs.InfinityCat.SingularHomotopyEquiv
import Canon.ChainFactorization.DefectTriple.Proofs.Collage.MemberwiseEdges
import Canon.ChainFactorization.DefectTriple.Proofs.Collage.TagAdjunction

/-!
# Plain pieces without their tags

Only plain pieces are embedded in plain ones, so a split union is embedded in a union of plain
split pieces as it is in the same union without tags.  A functor extended by colimits from the
split unions therefore inverts the inclusion of families of plain split unions in the families
without tags (Ayala–Francis–Tanaka, *Factorization homology of stratified spaces*, Lemma 2.17).

## Main results

* `FieldTheoryResults.DefectTriple.isHomeomorph_comp_toUntagged`
* `FieldTheoryResults.DefectTriple.IsExtendedFrom.isInvertibleEdge_app_familyToUntagged`
-/

open CategoryTheory Simplicial Opposite SSet InfinityCat InfinityCat.OperadicNerve
open FactorizationHomology ChainFactorization FactorizationHomology.CubeDeformation

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {d n : ℕ}

/-- Only plain pieces are embedded in plain ones. -/
theorem marked_eq_false_of_target {a b : MarkedCubes d n} (f : a ⟶ b) {c : Fin a.card}
    (h : b.marked (target f.1 c) = false) : a.marked c = false := by
  by_contra hc
  have hmem : ((c, origin) : a.pts) ∈ a.submanifold :=
    ⟨Bool.eq_true_of_not_eq_false hc, fun i _ => rfl⟩
  have := ((f.2.1 _).2 hmem).1
  rw [fst_map_eq_target, h] at this
  exact Bool.false_ne_true this

/-- **A split union is embedded in a union of plain split pieces as in the same union without
tags.** -/
theorem isHomeomorph_comp_toUntagged {a S : TaggedCubes d n} (ha : TaggedCubes.IsSplit a)
    (hS : ∀ c, S.toMarked.marked c = false) :
    IsHomeomorph fun f : a ⟶ S => f ≫ toUntagged S := by
  have hr : ∀ g : a.toMarked ⟶ S.toMarked, TaggedCubes.RespectsTags a S g := fun g c _ =>
    ⟨ha c, (marked_eq_false_of_target g (hS _)).trans (hS _).symm⟩
  let e : (a ⟶ S) ≃ₜ (a.toMarked ⟶ S.toMarked) :=
    { toFun := fun f => f.1
      invFun := fun g => ⟨g, hr g⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_subtype_val
      continuous_invFun := continuous_id.subtype_mk _ }
  have h := (e.trans (TaggedCubes.untaggedHomEquiv a S.toMarked).symm).isHomeomorph
  refine (iff_of_eq (congrArg IsHomeomorph (funext fun f => ?_))).mp h
  exact Subtype.ext (Category.comp_id f.1).symm

/-- **A functor extended from the split unions inverts the inclusion of families of plain split
unions in those without tags.** -/
theorem IsExtendedFrom.isInvertibleEdge_app_familyToUntagged {V : SSet.{1}} {q : V ⟶ NFin.{1}}
    [hq : IsSymmetricMonoidal q] {F : taggedNerve d n ⟶ V}
    (hF : IsExtendedFrom (taggedProj d n) IsSplitFamily q F)
    (hm : IsSymMonFunctor (taggedProj d n) q F) (X : TaggedFam d n)
    (hX : ∀ i c, (X.2 i).toMarked.marked c = false) :
    V.IsInvertibleEdge (F.app _ (edge (familyToUntagged X))) := by
  refine isInvertibleEdge_app_memberwise (U := TaggedCubes.points d n)
    (fun {X Y : TaggedCubes d n} (f : X ⟶ Y) => f.1.1.injective_map) hm (S := X.2) (fun j => toUntagged (X.2 j)) fun j => ?_
  refine hF.isEquivalenceEdge_app_single _
    (fun {X Y : TaggedCubes d n} (f : X ⟶ Y) => f.1.1.injective_map) hq
    (isSymmetricMonoidal_taggedProj d n).isCoCartesianFibration
    exists_isCoCartesianEdge_isSplitFamily TaggedCubes.IsSplit (fun v hv => hv (0 : Fin 1))
    (fun v hv _ => hv) _ fun a ha => ?_
  exact Canon.IsWeakEquivalence.toSSet_map (X := TopCat.of (a ⟶ X.2 j))
    (Y := TopCat.of (a ⟶ (TaggedCubes.untagged d n).obj (X.2 j).toMarked))
    (isHomeomorph_comp_toUntagged ha (hX j)).homeomorph.toHomotopyEquiv

end FieldTheoryResults.DefectTriple

end
