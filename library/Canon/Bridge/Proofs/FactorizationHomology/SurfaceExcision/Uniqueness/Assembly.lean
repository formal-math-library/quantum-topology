/-
Transformations of symmetric monoidal functors on surfaces that are invertible at the surfaces.
-/
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Uniqueness.DecompositionClosed
import Canon.Bridge.Proofs.InfinityCat.Rectification.EquivalentOverNerve
import Canon.FactorizationHomology.SurfaceFinitary
import Canon.Lemmas.FactorizationHomology.SurfaceFinitary
import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.FullSubcomplex

/-!
# Equivalences on the finitary surfaces

A transformation over finite pointed sets between symmetric monoidal functors on surfaces is
invertible at a family as soon as it is at each of the members.  So if it is invertible at the
finitary surfaces, it gives an equivalence over finite pointed sets of the restrictions to the
finitary surfaces.

## Main results

* `FactorizationHomology.Bridge.areNaturallyEquivalentOver_finitary_of_forall_pt`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge

variable {s : Bool} {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}}
  {F G : (Mfld2Op.{u} s).1 ⟶ V} (h : (Mfld2Op.{u} s).1 ⊗ Δ[1] ⟶ V)
  (h₀ : ι₀ ≫ h = F) (h₁ : ι₁ ≫ h = G) (hq : h ≫ q = fst _ _ ≫ (Mfld2Op.{u} s).2)

include h₀ h₁ hq in
/-- A transformation of symmetric monoidal functors on surfaces that is invertible at the finitary
surfaces restricts to an equivalence, in either direction, on the finitary surfaces. -/
theorem areNaturallyEquivalentOver_finitary_of_forall_pt [hV : IsSymmetricMonoidal q]
    (hF : IsSymMonFunctor (Mfld2Op.{u} s).2 q F) (hG : IsSymMonFunctor (Mfld2Op.{u} s).2 q G)
    (hpt : ∀ M : Surface.{u} s, IsFinitaryManifoldWithBoundary 2 M →
      IsEquivalenceEdge_o (Edge.mk' (track h (Mfld2Op.pt M)))) :
    AreNaturallyEquivalentOver q ((Mfld2Op.finitary.{u} s).ι ≫ G)
      ((Mfld2Op.finitary.{u} s).ι ≫ F) := by
  have : InnerFibration q := hV.isCoCartesianFibration.1
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory V := quasicategory_of_innerFibration q
  refine AreNaturallyEquivalentOver.symm_of_nerve (π := q)
    (areNaturallyEquivalentOver_of_transformation (q := q) ((Mfld2Op.finitary.{u} s).ι ▷ Δ[1] ≫ h)
      ?_ ?_ ?_ fun v => ?_)
  · rw [← h₀, SSet.ι₀_comp_assoc]
  · rw [← h₁, SSet.ι₁_comp_assoc]
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hq).trans ?_)
    refine (whiskerRight_fst_assoc _ _ _).trans ?_
    exact congrArg (fst _ _ ≫ ·) ((congrArg (_ ≫ ·) hF.1.symm).trans (Category.assoc _ _ _).symm)
  refine isInvertibleEdge_of_edge_eq
    (f := Edge.mk' (track h (OperadicNerve.vertex (OperadicNerve.family v.1)))) ?_
    ((isInvertibleEdge_iff_isEquivalenceEdge _).2
      (isEquivalenceEdge_track_vertex hF hG h₀ h₁ hq (OperadicNerve.family v.1) fun i =>
        hpt _ ((InfinityCat.vertex_mem_fullSubcomplex_iff v.1).1 v.2 i).isFinitaryManifoldWithBoundary))
  refine (congrArg (track h) (OperadicNerve.vertex_family v.1)).trans ?_
  refine (yonedaEquiv_component_eq_track h v.1).symm.trans ?_
  refine congrArg SSet.yonedaEquiv ?_
  rw [← Category.assoc (lift _ _), lift_whiskerRight, SSet.const_comp]
  rfl

end FactorizationHomology.Bridge
