import Canon.Bridge.Proofs.ShadowStateSum.ShapeValues.Doubles

/-!
# The value of a cross

A crossing of two neighbouring strands at the right of nested minima slides through the maxima of
the vector there: a cross has the value of a theta at the vector with those two legs crossed.

## Main results

* `Canon.ShadowRow.eval_crossLowSlices_closeEnds`
* `Canon.ShadowRow.eval_crossHighSlices_closeEnds`
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon.ShadowRow

open SlicedTangle TensorCat.Shadow
open ChainMail (closeEnds)

universe v u w

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [RibbonCategory C] {κ : Type w} (F : κ → C)

/-- The last two of three legs crossed. -/
def crossLast (x y z : TangleEnd κ) : endsObject F [x, z, y] ⟶ endsObject F [x, y, z] :=
  (threeIso F x z y).hom ≫ endObject F x ◁ (β_ (endObject F z) (endObject F y)).hom ≫
    (threeIso F x y z).inv

/-- The first two of three legs crossed. -/
def crossFirst (x y z : TangleEnd κ) : endsObject F [y, x, z] ⟶ endsObject F [x, y, z] :=
  (threeIso F y x z).hom ≫ (α_ _ _ _).inv ≫
    (β_ (endObject F y) (endObject F x)).hom ▷ endObject F z ≫ (α_ _ _ _).hom ≫
      (threeIso F x y z).inv

omit [BraidedCategory C] [RibbonCategory C] in
theorem threeIso_inv (x y z : TangleEnd κ) :
    (threeIso F x y z).inv = endObject F x ◁ endObject F y ◁ (ρ_ (endObject F z)).inv := rfl

/-- Three nested minima and a crossing of the two innermost at the right, evaluated. -/
theorem eval_crossLowSlices {x y z : TangleEnd κ}
    (d : SlicedTangle κ (NoCoupon κ) [] ([x, y, z] ++ [y.flip, z.flip, x.flip]))
    (hd : d.slices = crossLowSlices x y z) :
    d.eval F (noCouponMap F) = ((cupMap F x ⊗≫ endObject F x ◁ (cupMap F y ⊗≫
        endObject F y ◁ cupMap F z ▷ endObject F y.flip) ▷ endObject F x.flip ⊗≫
      (endObject F x ⊗ (endObject F y ⊗ endObject F z)) ◁
        (β_ (endObject F z.flip) (endObject F y.flip)).hom ▷ endObject F x.flip ⊗≫
      𝟙 (endObject F x ⊗ (endObject F y ⊗ (endObject F z ⊗ (endObject F y.flip ⊗
        (endObject F z.flip ⊗ (endObject F x.flip ⊗ 𝟙_ C)))))) :) :
      endsObject F [] ⟶ endsObject F ([x, y, z] ++ [y.flip, z.flip, x.flip])) := by
  obtain ⟨slices, hp⟩ := d
  obtain rfl : slices = _ := hd
  simp only [SlicedTangle.eval, crossLowSlices, evalPath, Slice.eval, padEnds, Generator.eval,
    Generator.src, Generator.tgt, crossingMap]
  dsimp only [List.cons_append, List.nil_append, Slice.tgt, Slice.src, Generator.tgt,
    Generator.src, tensorListAppendIso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, endsObject, tensorList, List.append, eqToHom_refl]
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv]
  repeat erw [eqToHom_refl]
  monoidal

/-- Three nested minima and a crossing of the two outermost at the right, evaluated. -/
theorem eval_crossHighSlices {x y z : TangleEnd κ}
    (d : SlicedTangle κ (NoCoupon κ) [] ([x, y, z] ++ [z.flip, x.flip, y.flip]))
    (hd : d.slices = crossHighSlices x y z) :
    d.eval F (noCouponMap F) = ((cupMap F x ⊗≫ endObject F x ◁ (cupMap F y ⊗≫
        endObject F y ◁ cupMap F z ▷ endObject F y.flip) ▷ endObject F x.flip ⊗≫
      (endObject F x ⊗ (endObject F y ⊗ (endObject F z ⊗ endObject F z.flip))) ◁
        (β_ (endObject F y.flip) (endObject F x.flip)).hom ⊗≫
      𝟙 (endObject F x ⊗ (endObject F y ⊗ (endObject F z ⊗ (endObject F z.flip ⊗
        (endObject F x.flip ⊗ (endObject F y.flip ⊗ 𝟙_ C)))))) :) :
      endsObject F [] ⟶ endsObject F ([x, y, z] ++ [z.flip, x.flip, y.flip])) := by
  obtain ⟨slices, hp⟩ := d
  obtain rfl : slices = _ := hd
  simp only [SlicedTangle.eval, crossHighSlices, evalPath, Slice.eval, padEnds, Generator.eval,
    Generator.src, Generator.tgt, crossingMap]
  dsimp only [List.cons_append, List.nil_append, Slice.tgt, Slice.src, Generator.tgt,
    Generator.src, tensorListAppendIso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, endsObject, tensorList, List.append, eqToHom_refl]
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv]
  repeat erw [eqToHom_refl]
  calc
    _ = cupMap F x ⊗≫ endObject F x ◁ cupMap F y ▷ endObject F x.flip ⊗≫
        ((endObject F x ⊗ endObject F y) ◁ 𝟙_ C ◁
            (β_ (endObject F y.flip) (endObject F x.flip)).hom ≫
          (endObject F x ⊗ endObject F y) ◁
            cupMap F z ▷ (endObject F x.flip ⊗ endObject F y.flip)) ⊗≫
        𝟙 (endObject F x ⊗ (endObject F y ⊗ (endObject F z ⊗ (endObject F z.flip ⊗
          (endObject F x.flip ⊗ (endObject F y.flip ⊗ 𝟙_ C)))))) := by monoidal
    _ = _ := by
      rw [← MonoidalCategory.whiskerLeft_comp, whisker_exchange]
      monoidal

/-- The mirror of a vector with its last two legs crossed. -/
theorem crossing_comp_mirrorFunctional_low (x y z : TangleEnd κ)
    (f : 𝟙_ C ⟶ endsObject F [x, z, y]) :
    ((β_ (endObject F z.flip) (endObject F y.flip)).hom ▷ endObject F x.flip ⊗≫
        (threeIso F y.flip z.flip x.flip).inv) ≫
      mirrorFunctional (Coupon := NoCoupon κ) F (noCouponMap F) f =
      (𝟙 ((endObject F z.flip ⊗ endObject F y.flip) ⊗ endObject F x.flip) ⊗≫
        (threeIso F z.flip y.flip x.flip).inv) ≫
        mirrorFunctional (Coupon := NoCoupon κ) F (noCouponMap F) (f ≫ crossLast F x y z) := by
  have hv : ∀ {A A' B B' : C} (u : A ⟶ A') (v : B ⟶ B') (c : A' ⊗ B' ⟶ 𝟙_ C) (w : 𝟙_ C ⟶ A),
      vectorLeft ((u ⊗ₘ v) ≫ c) w = v ≫ vectorLeft c (w ≫ u) := by
    intro A A' B B' u v c w
    simp only [vectorLeft, tensorHom_def, comp_whiskerRight, Category.assoc]
    rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, whisker_exchange_assoc]
  rw [mirrorFunctional_eq_vectorLeft, mirrorFunctional_eq_vectorLeft, lineCap_three,
    lineCap_three]
  erw [hv, hv]
  generalize hg : f ≫ (threeIso F x z y).hom = g
  have e : (f ≫ crossLast F x y z) ≫ (threeIso F x y z).hom =
      g ≫ endObject F x ◁ (β_ (endObject F z) (endObject F y)).hom := by
    subst hg
    simp only [crossLast, threeIso_hom, threeIso_inv]
    monoidal
  erw [e]
  simp only [threeIso_hom, threeIso_inv, vectorLeft, tripleCap]
  calc
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ ((β_ (endObject F z.flip) (endObject F y.flip)).hom ▷ endObject F x.flip) ≫
          g ▷ ((endObject F y.flip ⊗ endObject F z.flip) ⊗ endObject F x.flip)) ⊗≫
        nestCap (capMap F x) (nestCap (capMap F z) (capMap F y)) := by monoidal
    _ = 𝟙 _ ⊗≫ g ▷ ((endObject F z.flip ⊗ endObject F y.flip) ⊗ endObject F x.flip) ⊗≫
          endObject F x ◁ ((endObject F z ⊗ endObject F y) ◁
            (β_ (endObject F z.flip) (endObject F y.flip)).hom ≫
              nestCap (capMap F z) (capMap F y)) ▷ endObject F x.flip ⊗≫ capMap F x := by
      rw [whisker_exchange]
      simp only [nestCap]
      monoidal
    _ = _ := by
      rw [crossing_nestCap]
      simp only [nestCap]
      monoidal

/-- The mirror of a vector with its first two legs crossed. -/
theorem crossing_comp_mirrorFunctional_high (x y z : TangleEnd κ)
    (f : 𝟙_ C ⟶ endsObject F [y, x, z]) :
    (endObject F z.flip ◁ (β_ (endObject F y.flip) (endObject F x.flip)).hom ⊗≫
        (threeIso F z.flip x.flip y.flip).inv) ≫
      mirrorFunctional (Coupon := NoCoupon κ) F (noCouponMap F) f =
      (threeIso F z.flip y.flip x.flip).inv ≫
        mirrorFunctional (Coupon := NoCoupon κ) F (noCouponMap F) (f ≫ crossFirst F x y z) := by
  have hv : ∀ {A A' B B' : C} (u : A ⟶ A') (v : B ⟶ B') (c : A' ⊗ B' ⟶ 𝟙_ C) (w : 𝟙_ C ⟶ A),
      vectorLeft ((u ⊗ₘ v) ≫ c) w = v ≫ vectorLeft c (w ≫ u) := by
    intro A A' B B' u v c w
    simp only [vectorLeft, tensorHom_def, comp_whiskerRight, Category.assoc]
    rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, whisker_exchange_assoc]
  rw [mirrorFunctional_eq_vectorLeft, mirrorFunctional_eq_vectorLeft, lineCap_three,
    lineCap_three]
  erw [hv, hv]
  generalize hg : f ≫ (threeIso F y x z).hom = g
  have e : (f ≫ crossFirst F x y z) ≫ (threeIso F x y z).hom =
      g ⊗≫ (β_ (endObject F y) (endObject F x)).hom ▷ endObject F z ⊗≫
        𝟙 (endObject F x ⊗ (endObject F y ⊗ endObject F z)) := by
    subst hg
    simp only [crossFirst, threeIso_hom, threeIso_inv]
    monoidal
  erw [e]
  simp only [threeIso_hom, threeIso_inv, vectorLeft, tripleCap]
  calc
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ (endObject F z.flip ◁
            (β_ (endObject F y.flip) (endObject F x.flip)).hom) ≫
          g ▷ (endObject F z.flip ⊗ (endObject F x.flip ⊗ endObject F y.flip))) ⊗≫
        nestCap (capMap F y) (nestCap (capMap F x) (capMap F z)) := by monoidal
    _ = 𝟙 _ ⊗≫ g ▷ (endObject F z.flip ⊗ (endObject F y.flip ⊗ endObject F x.flip)) ⊗≫
          (((endObject F y ⊗ endObject F x) ◁ (endObject F z ⊗ endObject F z.flip) ◁
              (β_ (endObject F y.flip) (endObject F x.flip)).hom) ≫
            (endObject F y ⊗ endObject F x) ◁
              capMap F z ▷ (endObject F x.flip ⊗ endObject F y.flip)) ⊗≫
          nestCap (capMap F y) (capMap F x) := by
      rw [whisker_exchange]
      simp only [nestCap]
      monoidal
    _ = 𝟙 _ ⊗≫ g ▷ (endObject F z.flip ⊗ (endObject F y.flip ⊗ endObject F x.flip)) ⊗≫
          (endObject F y ⊗ endObject F x) ◁
              capMap F z ▷ (endObject F y.flip ⊗ endObject F x.flip) ⊗≫
          ((endObject F y ⊗ endObject F x) ◁
              (β_ (endObject F y.flip) (endObject F x.flip)).hom ≫
            nestCap (capMap F y) (capMap F x)) := by
      rw [← MonoidalCategory.whiskerLeft_comp, whisker_exchange]
      monoidal
    _ = 𝟙 _ ⊗≫ g ▷ (endObject F z.flip ⊗ (endObject F y.flip ⊗ endObject F x.flip)) ⊗≫
          ((endObject F y ⊗ endObject F x) ◁
              (capMap F z ▷ (endObject F y.flip ⊗ endObject F x.flip)) ≫
            (β_ (endObject F y) (endObject F x)).hom ▷
              (𝟙_ C ⊗ (endObject F y.flip ⊗ endObject F x.flip))) ⊗≫
          nestCap (capMap F x) (capMap F y) := by
      rw [crossing_nestCap]
      monoidal
    _ = _ := by
      rw [whisker_exchange]
      simp only [nestCap]
      monoidal

/-- **A cross of the two innermost strands has the value of a theta at the vector with
its last two legs crossed.** -/
theorem eval_crossLowSlices_closeEnds {x y z : TangleEnd κ}
    (d : SlicedTangle κ (NoCoupon κ) [] ([x, y, z] ++ dualEnds [x, z, y]))
    (hd : d.slices = crossLowSlices x y z)
    (φ : endsObject F [x, y, z] ⟶ 𝟙_ C) (f : 𝟙_ C ⟶ endsObject F [x, z, y]) :
    d.eval F (noCouponMap F) ≫
        closeEnds F φ (mirrorFunctional (Coupon := NoCoupon κ) F (noCouponMap F) f) =
      (f ≫ crossLast F x y z) ≫ φ := by
  refine Eq.trans ?_
    (eval_cupsWord_closeEnds F ⟨cupsWord [x, y, z], isPath_cupsWord _⟩ rfl φ
      (f ≫ crossLast F x y z))
  erw [eval_crossLowSlices F d hd, eval_cupsWord_three F _ rfl]
  have h := crossing_comp_mirrorFunctional_low F x y z f
  generalize mirrorFunctional (Coupon := NoCoupon κ) F (noCouponMap F) f = ψ at h ⊢
  generalize mirrorFunctional (Coupon := NoCoupon κ) F (noCouponMap F) (f ≫ crossLast F x y z) = ψ'
    at h ⊢
  revert φ ψ ψ'
  change ∀ (φ : endObject F x ⊗ (endObject F y ⊗ (endObject F z ⊗ 𝟙_ C)) ⟶ 𝟙_ C)
    (ψ : endObject F y.flip ⊗ (endObject F z.flip ⊗ (endObject F x.flip ⊗ 𝟙_ C)) ⟶ 𝟙_ C)
    (ψ' : endObject F z.flip ⊗ (endObject F y.flip ⊗ (endObject F x.flip ⊗ 𝟙_ C)) ⟶ 𝟙_ C),
    _ → _
  intro φ ψ ψ' h
  simp only [closeEnds]
  dsimp only [tensorListAppendIso, endsObject, tensorList, List.cons_append, List.nil_append,
    dualEnds, List.map, List.reverse, List.reverseAux]
  repeat first | erw [Iso.trans_hom] | erw [whiskerLeftIso_hom] | erw [Iso.symm_hom]
  erw [tensorHom_def', tensorHom_def']
  simp only [threeIso_inv] at h
  calc
    _ = cupMap F x ⊗≫ endObject F x ◁ (cupMap F y ⊗≫
          endObject F y ◁ cupMap F z ▷ endObject F y.flip) ▷ endObject F x.flip ⊗≫
        (endObject F x ⊗ (endObject F y ⊗ (endObject F z ⊗ 𝟙_ C))) ◁
          (((β_ (endObject F z.flip) (endObject F y.flip)).hom ▷ endObject F x.flip ⊗≫
            endObject F y.flip ◁ endObject F z.flip ◁ (ρ_ (endObject F x.flip)).inv) ≫ ψ) ⊗≫ φ := by
      monoidal
    _ = _ := by
      erw [h]
      monoidal

/-- **A cross of the two outermost strands has the value of a theta at the vector with
its first two legs crossed.** -/
theorem eval_crossHighSlices_closeEnds {x y z : TangleEnd κ}
    (d : SlicedTangle κ (NoCoupon κ) [] ([x, y, z] ++ dualEnds [y, x, z]))
    (hd : d.slices = crossHighSlices x y z)
    (φ : endsObject F [x, y, z] ⟶ 𝟙_ C) (f : 𝟙_ C ⟶ endsObject F [y, x, z]) :
    d.eval F (noCouponMap F) ≫
        closeEnds F φ (mirrorFunctional (Coupon := NoCoupon κ) F (noCouponMap F) f) =
      (f ≫ crossFirst F x y z) ≫ φ := by
  refine Eq.trans ?_
    (eval_cupsWord_closeEnds F ⟨cupsWord [x, y, z], isPath_cupsWord _⟩ rfl φ
      (f ≫ crossFirst F x y z))
  erw [eval_crossHighSlices F d hd, eval_cupsWord_three F _ rfl]
  have h := crossing_comp_mirrorFunctional_high F x y z f
  generalize mirrorFunctional (Coupon := NoCoupon κ) F (noCouponMap F) f = ψ at h ⊢
  generalize mirrorFunctional (Coupon := NoCoupon κ) F (noCouponMap F) (f ≫ crossFirst F x y z) = ψ'
    at h ⊢
  revert φ ψ ψ'
  change ∀ (φ : endObject F x ⊗ (endObject F y ⊗ (endObject F z ⊗ 𝟙_ C)) ⟶ 𝟙_ C)
    (ψ : endObject F z.flip ⊗ (endObject F x.flip ⊗ (endObject F y.flip ⊗ 𝟙_ C)) ⟶ 𝟙_ C)
    (ψ' : endObject F z.flip ⊗ (endObject F y.flip ⊗ (endObject F x.flip ⊗ 𝟙_ C)) ⟶ 𝟙_ C),
    _ → _
  intro φ ψ ψ' h
  simp only [closeEnds]
  dsimp only [tensorListAppendIso, endsObject, tensorList, List.cons_append, List.nil_append,
    dualEnds, List.map, List.reverse, List.reverseAux]
  repeat first | erw [Iso.trans_hom] | erw [whiskerLeftIso_hom] | erw [Iso.symm_hom]
  erw [tensorHom_def', tensorHom_def']
  simp only [threeIso_inv] at h
  calc
    _ = cupMap F x ⊗≫ endObject F x ◁ (cupMap F y ⊗≫
          endObject F y ◁ cupMap F z ▷ endObject F y.flip) ▷ endObject F x.flip ⊗≫
        (endObject F x ⊗ (endObject F y ⊗ (endObject F z ⊗ 𝟙_ C))) ◁
          ((endObject F z.flip ◁ (β_ (endObject F y.flip) (endObject F x.flip)).hom ⊗≫
            endObject F z.flip ◁ endObject F x.flip ◁ (ρ_ (endObject F y.flip)).inv) ≫ ψ) ⊗≫ φ := by
      monoidal
    _ = _ := by
      erw [h]
      monoidal

end Canon.ShadowRow
