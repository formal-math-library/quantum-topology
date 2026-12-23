import Canon.Bridge.Proofs.ShadowStateSum.ShapeValues.Staples
import Canon.Bridge.Proofs.ShadowStateSum.Regions

/-!
# The values of shapes with bundles of two

Maxima on the bundles of two straighten the minima beside them: a theta with a bundle of two on an
outer arc has the value of a theta, and a circle through three of them that of a loop.

## Main results

* `Canon.ShadowRow.eval_thetaMidSlices_closeEnds`
* `Canon.ShadowRow.eval_circleSlices_closeEnds`
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon.ShadowRow

open SlicedTangle TensorCat.Shadow
open ChainMail (closeEnds)

universe v u w

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [RibbonCategory C] {κ : Type w} (F : κ → C)

/-- The maximum that straightens, as the functional of a bundle of two. -/
def revPairFunctional (a : TangleEnd κ) : endsObject F [a.flip, a] ⟶ 𝟙_ C :=
  endObject F a.flip ◁ (ρ_ (endObject F a)).hom ≫ revCap F a

/-- The maximum on a bundle of two is the one that straightens. -/
theorem pairFunctional_flip (a : TangleEnd κ) (h : [a.flip, a] = [a.flip, a.flip.flip]) :
    eqToHom (congrArg (endsObject F) h) ≫ pairFunctional F a.flip = revPairFunctional F a := by
  obtain ⟨c, _ | _⟩ := a <;>
    exact (Category.id_comp _).trans
      (congrArg (_ ≫ ·) (eq_of_heq (capMap_flip_heq_revCap F _)))

/-- The minima of a theta with a bundle of two on an outer arc, evaluated. -/
theorem eval_thetaMidSlices {x y z t : TangleEnd κ}
    (d : SlicedTangle κ (NoCoupon κ) [] ([x, y, z] ++ ([z.flip, t] ++ [t.flip, y.flip, x.flip])))
    (hd : d.slices = thetaMidSlices x y z t) :
    d.eval F (noCouponMap F) = ((cupMap F x ⊗≫ endObject F x ◁ (cupMap F y ⊗≫
        endObject F y ◁ (cupMap F t ⊗≫ cupMap F z ▷ (endObject F t ⊗ endObject F t.flip)) ▷
          endObject F y.flip) ▷ endObject F x.flip ⊗≫
      𝟙 (endObject F x ⊗ (endObject F y ⊗ (endObject F z ⊗ (endObject F z.flip ⊗ (endObject F t ⊗
        (endObject F t.flip ⊗ (endObject F y.flip ⊗ (endObject F x.flip ⊗ 𝟙_ C)))))))) :) :
      endsObject F [] ⟶
        endsObject F ([x, y, z] ++ ([z.flip, t] ++ [t.flip, y.flip, x.flip]))) := by
  obtain ⟨slices, hp⟩ := d
  obtain rfl : slices = _ := hd
  simp only [SlicedTangle.eval, thetaMidSlices, evalPath, Slice.eval, padEnds, Generator.eval,
    Generator.src, Generator.tgt]
  dsimp only [List.cons_append, List.nil_append, Slice.tgt, Slice.src, Generator.tgt,
    Generator.src, tensorListAppendIso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, endsObject, tensorList, List.append, eqToHom_refl]
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv]
  repeat erw [eqToHom_refl]
  monoidal

/-- Three nested minima, evaluated. -/
theorem eval_cupsWord_three {x y z : TangleEnd κ}
    (d : SlicedTangle κ (NoCoupon κ) [] ([x, y, z] ++ [z.flip, y.flip, x.flip]))
    (hd : d.slices = cupsWord [x, y, z]) :
    d.eval F (noCouponMap F) = ((cupMap F x ⊗≫ endObject F x ◁ (cupMap F y ⊗≫
        endObject F y ◁ cupMap F z ▷ endObject F y.flip) ▷ endObject F x.flip ⊗≫
      𝟙 (endObject F x ⊗ (endObject F y ⊗ (endObject F z ⊗ (endObject F z.flip ⊗
        (endObject F y.flip ⊗ (endObject F x.flip ⊗ 𝟙_ C)))))) :) :
      endsObject F [] ⟶ endsObject F ([x, y, z] ++ [z.flip, y.flip, x.flip])) := by
  obtain ⟨slices, hp⟩ := d
  obtain rfl : slices = _ := hd
  simp only [SlicedTangle.eval, cupsWord, List.map, Slice.whisker, evalPath, Slice.eval, padEnds,
    Generator.eval, Generator.src, Generator.tgt]
  dsimp only [List.cons_append, List.nil_append, Slice.tgt, Slice.src, Generator.tgt,
    Generator.src, tensorListAppendIso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, endsObject, tensorList, List.append, eqToHom_refl]
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv]
  repeat erw [eqToHom_refl]
  monoidal

/-- **A theta with a bundle of two on an outer arc** has the value of a theta. -/
theorem eval_thetaMidSlices_closeEnds {x y z : TangleEnd κ}
    (d : SlicedTangle κ (NoCoupon κ) [] ([x, y, z] ++ ([z.flip, z] ++ dualEnds [x, y, z])))
    (hd : d.slices = thetaMidSlices x y z z)
    (φ : endsObject F [x, y, z] ⟶ 𝟙_ C) (f : 𝟙_ C ⟶ endsObject F [x, y, z]) :
    d.eval F (noCouponMap F) ≫ closeEnds F φ (closeEnds F (revPairFunctional F z)
        (mirrorFunctional (Coupon := NoCoupon κ) F (noCouponMap F) f)) = f ≫ φ := by
  refine Eq.trans ?_
    (eval_cupsWord_closeEnds F ⟨cupsWord [x, y, z], isPath_cupsWord _⟩ rfl φ f)
  erw [eval_thetaMidSlices F d hd, eval_cupsWord_three F _ rfl]
  generalize mirrorFunctional (Coupon := NoCoupon κ) F (noCouponMap F) f = ψ
  revert φ ψ
  change ∀ (φ : endObject F x ⊗ (endObject F y ⊗ (endObject F z ⊗ 𝟙_ C)) ⟶ 𝟙_ C)
    (ψ : endObject F z.flip ⊗ (endObject F y.flip ⊗ (endObject F x.flip ⊗ 𝟙_ C)) ⟶ 𝟙_ C), _
  intro φ ψ
  simp only [closeEnds, revPairFunctional]
  dsimp only [tensorListAppendIso, endsObject, tensorList, List.cons_append, List.nil_append,
    dualEnds, List.map, List.reverse, List.reverseAux]
  repeat first | erw [Iso.trans_hom] | erw [whiskerLeftIso_hom] | erw [Iso.symm_hom]
  erw [tensorHom_def' φ, tensorHom_def' φ]
  erw [tensorHom_def]
  calc
    _ = cupMap F x ⊗≫ endObject F x ◁ (cupMap F y ⊗≫ endObject F y ◁ (cupMap F z ⊗≫
          (cupMap F z ▷ endObject F z ⊗≫ endObject F z ◁ revCap F z) ▷ endObject F z.flip ⊗≫
            𝟙 (endObject F z ⊗ endObject F z.flip)) ▷ endObject F y.flip) ▷ endObject F x.flip ⊗≫
        (endObject F x ⊗ (endObject F y ⊗ (endObject F z ⊗ 𝟙_ C))) ◁ ψ ⊗≫ φ := by
      monoidal
    _ = _ := by
      rw [revCap_zigzag_right]
      monoidal

/-- The minima of a circle, evaluated. -/
theorem eval_circleSlices {x y z : TangleEnd κ}
    (d : SlicedTangle κ (NoCoupon κ) [] ([x, y] ++ ([y.flip, z] ++ [z.flip, x.flip])))
    (hd : d.slices = circleSlices x y z) :
    d.eval F (noCouponMap F) = ((cupMap F x ⊗≫ endObject F x ◁ (cupMap F z ⊗≫
        cupMap F y ▷ (endObject F z ⊗ endObject F z.flip)) ▷ endObject F x.flip ⊗≫
      𝟙 (endObject F x ⊗ (endObject F y ⊗ (endObject F y.flip ⊗ (endObject F z ⊗
        (endObject F z.flip ⊗ (endObject F x.flip ⊗ 𝟙_ C)))))) :) :
      endsObject F [] ⟶ endsObject F ([x, y] ++ ([y.flip, z] ++ [z.flip, x.flip]))) := by
  obtain ⟨slices, hp⟩ := d
  obtain rfl : slices = _ := hd
  simp only [SlicedTangle.eval, circleSlices, evalPath, Slice.eval, padEnds, Generator.eval,
    Generator.src, Generator.tgt]
  dsimp only [List.cons_append, List.nil_append, Slice.tgt, Slice.src, Generator.tgt,
    Generator.src, tensorListAppendIso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, endsObject, tensorList, List.append, eqToHom_refl]
  simp only [Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv]
  repeat erw [eqToHom_refl]
  monoidal

/-- **A circle through three bundles of two** has the value of a loop. -/
theorem eval_circleSlices_closeEnds (a : TangleEnd κ)
    (d : SlicedTangle κ (NoCoupon κ) []
      ([a.flip, a] ++ ([a.flip, a] ++ [a.flip, a.flip.flip])))
    (hd : d.slices = circleSlices a.flip a a) :
    d.eval F (noCouponMap F) ≫ closeEnds F (revPairFunctional F a)
        (closeEnds F (revPairFunctional F a) (pairFunctional F a.flip)) =
      cupMap F a.flip ≫ capMap F a.flip := by
  erw [eval_circleSlices F d hd]
  simp only [closeEnds, revPairFunctional, pairFunctional]
  dsimp only [tensorListAppendIso, endsObject, tensorList, List.cons_append, List.nil_append]
  repeat first | erw [Iso.trans_hom] | erw [whiskerLeftIso_hom] | erw [Iso.symm_hom]
  erw [tensorHom_def', tensorHom_def]
  calc
    _ = cupMap F a.flip ⊗≫ endObject F a.flip ◁ (cupMap F a ⊗≫
          (cupMap F a ▷ endObject F a ⊗≫ endObject F a ◁ revCap F a) ▷ endObject F a.flip ⊗≫
            𝟙 (endObject F a ⊗ endObject F a.flip)) ▷ endObject F a.flip.flip ⊗≫
        (endObject F a.flip ⊗ endObject F a) ◁ capMap F a.flip ⊗≫ revCap F a := by
      monoidal
    _ = cupMap F a.flip ⊗≫ (endObject F a.flip ◁ cupMap F a ⊗≫
          revCap F a ▷ endObject F a.flip) ▷ endObject F a.flip.flip ⊗≫ capMap F a.flip := by
      rw [revCap_zigzag_right]
      calc
        _ = cupMap F a.flip ⊗≫ endObject F a.flip ◁ cupMap F a ▷ endObject F a.flip.flip ⊗≫
              ((endObject F a.flip ⊗ endObject F a) ◁ capMap F a.flip ≫ revCap F a ▷ 𝟙_ C) ⊗≫
                𝟙 (𝟙_ C) := by monoidal
        _ = _ := by rw [whisker_exchange]; monoidal
    _ = _ := by rw [revCap_zigzag_left]; monoidal

end Canon.ShadowRow
