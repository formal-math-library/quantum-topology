import Canon.FurtherTheorems.NormalTangles.Proofs.FrameLabels
import Canon.TangleGeneral.Assembly.Proofs.AllDimensions
import Canon.TangleGeneral.Descent.Proofs.OpenLabels
import Canon.TangleGeneral.Descent.Proofs.SectionValues

/-!
# The universal property of tangles with trivialised normal bundles

A monoidal functor out of the tangles with trivialised normal bundles is a family of objects over
the space of frames: the functors to a higher category with duals are the sections of a fibration
over the space of frames whose fibre is the space of objects, and the value of a functor at a point
with a frame is the value of the section at this frame.

## Main definitions

* `FurtherTheorems.NormalTangles.Frames k n`: the frames of the normal spaces.

## Main results

* `FurtherTheorems.NormalTangles.exists_isWeakEquivalence_sectionSpace`
-/

open CategoryTheory Simplicial Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen
open HigherCat HigherFusion HigherTangle TangleGeneral TangleGeneral.Labels

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace FurtherTheorems.NormalTangles

/-- The frames that span the normal spaces of the tangles. -/
abbrev Frames (k n : ℕ) : Type :=
  StiefelManifold.opens (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n))) (0 + k)

variable {k n : ℕ} {C : NUpleSimplicialSpace.{0} (k + n)}

/-- **The universal property of tangles with trivialised normal bundles.** Let `C` be a complete
`(k + n)`-fold Segal space with adjoints and `x` an object of `C`. The maps from the tangles with
trivialised normal bundles to `C` that are constant at `x` on the empty tangles are the sections of
a Kan fibration over the space of frames. Its fibre is the space of `k`-endomorphisms of `x`, and
the value of a map at a framed point is the value of the section at the frame. -/
theorem exists_isWeakEquivalence_sectionSpace (hC : IsCompleteNFoldSegal C) (hA : HasAdjoints C)
    (x : C.Obj) :
    ∃ (V : SSet.{0}) (ε : V ⟶ TopCat.toSSet.obj (TopCat.of (Frames k n))) (_ : Fibration ε)
      (w : pointedMapSpace (emptyLabelled (framePlane _ _)) C x ⟶ Glued.sectionSpace ε),
      HigherCat.IsWeakEquivalence w ∧
        ∀ (z : Frames k n) (hz : framePlane _ _ z = basePoint 0 k n),
          ∃ v : pullback ε (SSet.const (X := Δ[0]) (TopCat.toSSetObj₀Equiv.symm z)) ⟶ kEnd k C x,
            HigherCat.IsWeakEquivalence v ∧
              HomotopyClass.mk (w ≫ Glued.sectionEval ε (TopCat.toSSetObj₀Equiv.symm z) ≫ v) =
                HomotopyClass.mk (evLabel (framePlane _ _) z hz C x) := by
  have hK (d) : SSet.KanComplex (C.obj d) := hC.2.1 d.unop
  have hS : IsNUpleSegal C := hC.1.1
  let π : C(Frames k n, Descent.Planes 0 k n) := framePlane _ _
  have hZ := Local.isTarget_replacement hS hK
  have := Descent.fibration_proj 0 (Descent.baseMap C x) hZ
  have := Canon.fibration_pullback_snd (Descent.proj 0 (Descent.baseMap C x)) (Descent.singPlanes π)
  have := Local.kanComplex_pointedMapSpace (emptyLabelled π) hK x
  have := Descent.kanComplex_theories π (Descent.baseMap C x) hZ.fibrant
  let p := Descent.theoriesToPointed C x π ≫
    restrictLabels (a := π) (a' := pathStart π) (constPath π) (fun _ => rfl) C x
  have hp : HigherCat.IsWeakEquivalence p := (Descent.isWeakEquivalence_theoriesToPointed C x π
    hK).comp (isWeakEquivalence_restrictLabels _ _ hK isWeakEquivalence_constPath_framePlane)
  obtain ⟨g, hg, hg'⟩ := hp.exists_homotopyInverse
  refine ⟨_, pullback.snd (Descent.proj 0 (Descent.baseMap C x)) (Descent.singPlanes π),
    inferInstance, g ≫ Descent.reading _ π, ?_, fun z hz => ?_⟩
  · exact (isWeakEquivalence_of_homotopyInverse g p hg' hg).comp
      (Descent.isWeakEquivalence_reading_of_isOpen (StiefelManifold.opens _ _).isOpen π hK hS x)
  obtain ⟨v, hv, e⟩ := Descent.exists_isWeakEquivalence_fibre hK hS
    (Higher.evOriginEquivalence k n C (isTangleTarget_of_isCompleteNFoldSegal hC hA) x)
    (constPath π z) hz
  refine ⟨v, hv, ?_⟩
  have h := (HomotopyClass.mk_comp_congr_right g e).trans (congrArg
    (fun f => HomotopyClass.mk (g ≫ Descent.theoriesToPointed C x π ≫ f))
      (restrictLabels_evLabel (a := π) (a' := pathStart π) (constPath π) (fun _ => rfl) z hz).symm)
  have h' := HomotopyClass.mk_comp_congr_left hg' (evLabel π z hz C x)
  simp only [p, Category.assoc, Category.id_comp] at h h' ⊢
  exact h.trans h'

end FurtherTheorems.NormalTangles
