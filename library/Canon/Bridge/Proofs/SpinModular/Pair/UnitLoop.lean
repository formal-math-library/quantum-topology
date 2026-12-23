import Canon.Bridge.Proofs.SpinModular.Pair.LoopReversal
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationErase
import Canon.Other.Proofs.Lemmas.Skein.RibbonDrawing.Erase
import Canon.Other.Proofs.Lemmas.Skein.RibbonDrawing.LoopColour

/-!
# Loops in the colour of the unit beside a graph of loops

A loop whose colour is isomorphic to the unit does not change the value of a graph of loops: in a
drawing it may be erased.

## Main results

* `Canon.RibbonValue.value_withLoops_unit`
-/

noncomputable section

open CategoryTheory MonoidalCategory Set Function
open scoped Manifold ContDiff

namespace Canon.RibbonValue

open Skein Skein.RibbonLevel SlicedTangle

universe w v u

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C] [RibbonCategory C]
  [HasScalarEnd_o k (𝟙_ C)]

omit [Preadditive C] [BraidedCategory C] [RibbonCategory C] [HasScalarEnd_o k (𝟙_ C)] in
/-- No coupon of a diagram without coupons has an end of a given colour. -/
theorem couponsAvoid_noCoupon {κ : Type*} (δ : κ) (w : List (Slice κ (NoCoupon κ))) :
    CouponsAvoid δ w :=
  fun _ _ _ _ box _ => box.elim

/-- **Loops in the colour of the unit change nothing** beside a graph of loops. -/
theorem value_withLoops_unit (G : ClosedGraph C) (hE : G.1.numEdges = 0)
    (hP : G.1.numCoupons = 0) (D : FramedLink (𝓡 3) E3) {U : C} (e₀ : U ≅ 𝟙_ C)
    (hd : Disjoint D.image G.1.image) :
    value k (withLoops G D (fun _ => U) hd) = value k G := by
  classical
  have hE' : IsEmpty (Fin G.1.numEdges) := by rw [hE]; infer_instance
  have hP' : IsEmpty (Fin G.1.numCoupons) := by rw [hP]; infer_instance
  let κ := Option (Fin G.1.numLoops)
  let σ : κ → C := fun x => x.elim U G.1.loopColour
  let g : ∀ {s t : List (TangleEnd κ)}, NoCoupon κ s t →
      CouponColour C (s.map (Prod.map σ _root_.id)) (t.map (Prod.map σ _root_.id)) :=
    fun b => b.elim
  let W := D.union (loopsOf G) (hd.mono_right (image_loopsOf_subset G))
  let T₀ : ClosedEmbeddedRibbonGraph κ (NoCoupon κ) (𝓡 3) E3 :=
    W.toRibbonGraph (Fin.append (fun _ => none) some)
  -- the two graphs as substitutions
  have hW : (T₀.substitute σ g).IsIsotopic (withLoops G D (fun _ => U) hd) := by
    refine .rel _ _ (ClosedEmbeddedRibbonGraph.IsotopyStep.of_hasPieces
      ⟨Equiv.refl _, finCongr (show 0 = 0 + G.1.numEdges by rw [hE]),
        finCongr (show 0 = 0 + G.1.numCoupons by rw [hP]),
        fun i => ?_, fun i => i.elim0, fun i => i.elim0, fun i t => ?_, fun i => i.elim0,
        fun i => i.elim0⟩)
    · show Fin.append (fun _ => U) G.1.loopColour i =
        σ (Fin.append (fun _ => none) some i)
      change Fin (D.numComponents + G.1.numLoops) at i
      induction i using Fin.addCases <;> simp [σ]
    · rfl
  have hG : ((T₀.eraseColour none).substitute σ g).IsIsotopic G := by
    let f : Fin G.1.numLoops → {i // T₀.1.loopColour i ≠ none} := fun j =>
      ⟨Fin.natAdd D.numComponents j, fun h => Option.some_ne_none j
        ((Fin.append_right (fun _ => none) some j).symm.trans h)⟩
    have hf : Bijective f := by
      refine ⟨fun i j h => Fin.ext (Nat.add_left_cancel
        (congrArg (fun x => (x.1 : Fin (D.numComponents + G.1.numLoops)).val) h)), ?_⟩
      rintro ⟨i, hi⟩
      revert hi
      refine Fin.addCases (m := D.numComponents) (n := G.1.numLoops) (fun j hj => ?_)
        (fun j _ => ⟨j, rfl⟩) i
      exact absurd (Fin.append_left (fun _ => none) some j) hj
    refine Relation.EqvGen.symm _ _ (.rel _ _ (ClosedEmbeddedRibbonGraph.IsotopyStep.of_hasPieces
      ⟨(Equiv.ofBijective f hf).trans (T₀.1.keptLoops none).symm, finCongr hE, finCongr hP,
        fun i => ?_, fun i => isEmptyElim i, fun i => isEmptyElim i, fun i t => ?_,
        fun i => isEmptyElim i, fun i => isEmptyElim i⟩))
    · show σ (T₀.1.loopColour (T₀.1.keptLoops none ((T₀.1.keptLoops none).symm (f i)))) = _
      rw [Equiv.apply_symm_apply]
      exact congrArg σ (Fin.append_right (fun _ => none) some i)
    · show T₀.1.loop (T₀.1.keptLoops none ((T₀.1.keptLoops none).symm (f i))) t = _
      rw [Equiv.apply_symm_apply]
      exact congrFun (Fin.append_right D.band G.1.loop i) t
  -- one drawing serves both
  obtain ⟨T, d, hiso, hdraw, hflat, hq⟩ := RibbonTangle.exists_isIsotopic_isDrawing T₀
  obtain ⟨-, eE, -⟩ := hiso.exists_strandEquiv
  have hav := couponsAvoid_noCoupon (none : κ) d.slices
  let d₁ : SlicedTangle κ (NoCoupon κ) [] [] :=
    ⟨d.slices.filterMap (eraseSlice none), IsPath.erase d.isPath hav⟩
  have hd₁ : IsDrawing (RibbonPicture.ofGraph (T.eraseColour none).1) d₁ :=
    hdraw.eraseColour T.2 hflat hq (fun i => (eE.symm i).elim0) hav
  have hval : ∀ (X : ClosedGraph C) (S : ClosedEmbeddedRibbonGraph κ (NoCoupon κ) (𝓡 3) E3)
      (d' : SlicedTangle κ (NoCoupon κ) [] []), X.IsIsotopic (S.substitute σ g) →
      IsDrawing (RibbonPicture.ofGraph S.1) d' →
      value k X = endScalar k (X := 𝟙_ C) (d'.eval σ (noCouponMap σ)) := by
    intro X S d' hX hS
    have hd' : IsDrawing (RibbonPicture.ofGraph (S.substitute σ g).1) (d'.mapColours σ g) := by
      rw [RibbonPicture.ofGraph_substitute]
      exact hS.mapColours
    rw [value_eq_of_isDrawing hX hd', diagramValue]
    refine congrArg (endScalar k) ?_
    have hmap := evalPath_mapColours (F := _root_.id (α := C)) (σ := σ)
      (fun ⦃_ _⦄ (b : CouponColour C _ _) => b) g d'.isPath
    rw [show pullCoupon (_root_.id (α := C)) σ (fun ⦃_ _⦄ (b : CouponColour C _ _) => b) g =
      noCouponMap σ from funext fun _ => funext fun _ => funext fun b => b.elim] at hmap
    refine (Eq.trans hmap ?_).symm
    erw [eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl
  rw [hval _ T d (.trans _ _ _ (.symm _ _ hW) hiso.substitute) hdraw,
    hval G (T.eraseColour none) d₁
      (.trans _ _ _ (.symm _ _ hG) (hiso.eraseColour none).substitute) hd₁]
  refine congrArg (endScalar k) ?_
  exact (Category.comp_id _).symm.trans ((evalPath_erase (F := σ) (δ := (none : κ)) e₀
    (noCouponMap σ) d.isPath hav d₁.isPath .nil .nil).trans (Category.id_comp _))

end Canon.RibbonValue

end
