import Canon.Bridge.Proofs.ShadowStateSum.ShapeValues.Pairing

/-!
# The value of a shift of four strands

Four nested minima whose outermost strand runs beneath the three others join a bundle of four to
itself with the order moved on by one place.  Closed by a functional and the mirror of a vector,
they give the functional at the vector with its last leg carried beneath to the first place.

## Main definitions

* `Canon.ShadowRow.shiftSlices`: the word of a shift.
* `Canon.ShadowRow.shiftLast`: the last leg of four carried beneath to the first place.

## Main results

* `Canon.ShadowRow.eval_shiftSlices_closeEnds`
* `Canon.ShadowRow.shiftLast_eq_turn`: on legs a shift is a turn in the plane.
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon.ShadowRow

open SlicedTangle TensorCat.Shadow
open ChainMail (closeEnds)

universe v u w w'

variable {κ : Type w} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type w'}

/-- The word of a shift: the three nested strands `x`, `y`, `z` cross over `t` at the right. -/
def shiftSlices (t x y z : TangleEnd κ) : List (Slice κ Coupon) :=
  [⟨[], .cup t, []⟩, ⟨[t], .cup x, [t.flip]⟩, ⟨[t, x], .crossing x.flip t.flip true, []⟩,
    ⟨[t, x], .cup y, [t.flip, x.flip]⟩, ⟨[t, x, y], .crossing y.flip t.flip true, [x.flip]⟩,
    ⟨[t, x, y], .cup z, [t.flip, y.flip, x.flip]⟩,
    ⟨[t, x, y, z], .crossing z.flip t.flip true, [y.flip, x.flip]⟩]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [RibbonCategory C] (F : κ → C)

/-- The last of four legs carried beneath the others to the first place. -/
def shiftLast (t x y z : TangleEnd κ) : endsObject F [x, y, z, t] ⟶ endsObject F [t, x, y, z] :=
  (fourIso F x y z t).hom ⊗≫
    (β_ (endObject F x ⊗ (endObject F y ⊗ endObject F z)) (endObject F t)).hom ≫
      (fourIso F t x y z).inv

omit [BraidedCategory C] [RibbonCategory C] in
theorem fourIso_hom (x y z t : TangleEnd κ) :
    (fourIso F x y z t).hom =
      endObject F x ◁ endObject F y ◁ endObject F z ◁ (ρ_ (endObject F t)).hom := rfl

/-- The word of a shift, evaluated: the crossings are that of the strand and the three others. -/
theorem eval_shiftSlices {t x y z : TangleEnd κ}
    (d : SlicedTangle κ (NoCoupon κ) [] ([t, x, y, z] ++ [t.flip, z.flip, y.flip, x.flip]))
    (hd : d.slices = shiftSlices t x y z) :
    d.eval F (noCouponMap F) = ((cupMap F t ⊗≫ endObject F t ◁ (cupMap F x ⊗≫
        endObject F x ◁ (cupMap F y ⊗≫ endObject F y ◁ cupMap F z ▷ endObject F y.flip) ▷
          endObject F x.flip) ▷ endObject F t.flip ⊗≫
      (endObject F t ⊗ (endObject F x ⊗ (endObject F y ⊗ endObject F z))) ◁
        (β_ (endObject F z.flip ⊗ (endObject F y.flip ⊗ endObject F x.flip))
          (endObject F t.flip)).hom ⊗≫
      𝟙 (endObject F t ⊗ (endObject F x ⊗ (endObject F y ⊗ (endObject F z ⊗ (endObject F t.flip ⊗
        (endObject F z.flip ⊗ (endObject F y.flip ⊗ (endObject F x.flip ⊗ 𝟙_ C)))))))) :) :
      endsObject F [] ⟶
        endsObject F ([t, x, y, z] ++ [t.flip, z.flip, y.flip, x.flip])) := by
  obtain ⟨slices, hp⟩ := d
  obtain rfl : slices = _ := hd
  simp only [SlicedTangle.eval, shiftSlices, evalPath, Slice.eval, padEnds, Generator.eval,
    Generator.src, Generator.tgt, crossingMap]
  dsimp only [List.cons_append, List.nil_append, Slice.tgt, Slice.src, Generator.tgt,
    Generator.src, tensorListAppendIso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, endsObject, tensorList, List.append, eqToHom_refl]
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv]
  repeat erw [eqToHom_refl]
  simp only [BraidedCategory.braiding_tensor_left_hom]
  calc
    _ = cupMap F t ⊗≫ endObject F t ◁ cupMap F x ▷ endObject F t.flip ⊗≫
        ((endObject F t ⊗ endObject F x) ◁ 𝟙_ C ◁
            (β_ (endObject F x.flip) (endObject F t.flip)).hom ≫
          (endObject F t ⊗ endObject F x) ◁
            cupMap F y ▷ (endObject F t.flip ⊗ endObject F x.flip)) ⊗≫
        (endObject F t ⊗ (endObject F x ⊗ endObject F y)) ◁
          (β_ (endObject F y.flip) (endObject F t.flip)).hom ▷ endObject F x.flip ⊗≫
        (endObject F t ⊗ (endObject F x ⊗ endObject F y)) ◁
          cupMap F z ▷ (endObject F t.flip ⊗ (endObject F y.flip ⊗ endObject F x.flip)) ⊗≫
        (endObject F t ⊗ (endObject F x ⊗ (endObject F y ⊗ endObject F z))) ◁
          (β_ (endObject F z.flip) (endObject F t.flip)).hom ▷
            (endObject F y.flip ⊗ endObject F x.flip) ⊗≫
        𝟙 (endObject F t ⊗ (endObject F x ⊗ (endObject F y ⊗ (endObject F z ⊗ (endObject F t.flip ⊗
          (endObject F z.flip ⊗ (endObject F y.flip ⊗ (endObject F x.flip ⊗ 𝟙_ C)))))))) := by
      monoidal
    _ = cupMap F t ⊗≫ endObject F t ◁ cupMap F x ▷ endObject F t.flip ⊗≫
        (endObject F t ⊗ endObject F x) ◁ cupMap F y ▷ (endObject F x.flip ⊗ endObject F t.flip) ⊗≫
        ((endObject F t ⊗ (endObject F x ⊗ endObject F y)) ◁ 𝟙_ C ◁
            (endObject F y.flip ◁ (β_ (endObject F x.flip) (endObject F t.flip)).hom ⊗≫
              (β_ (endObject F y.flip) (endObject F t.flip)).hom ▷ endObject F x.flip ⊗≫
              𝟙 (endObject F t.flip ⊗ (endObject F y.flip ⊗ endObject F x.flip))) ≫
          (endObject F t ⊗ (endObject F x ⊗ endObject F y)) ◁
            cupMap F z ▷ (endObject F t.flip ⊗ (endObject F y.flip ⊗ endObject F x.flip))) ⊗≫
        (endObject F t ⊗ (endObject F x ⊗ (endObject F y ⊗ endObject F z))) ◁
          (β_ (endObject F z.flip) (endObject F t.flip)).hom ▷
            (endObject F y.flip ⊗ endObject F x.flip) ⊗≫
        𝟙 (endObject F t ⊗ (endObject F x ⊗ (endObject F y ⊗ (endObject F z ⊗ (endObject F t.flip ⊗
          (endObject F z.flip ⊗ (endObject F y.flip ⊗ (endObject F x.flip ⊗ 𝟙_ C)))))))) := by
      rw [← MonoidalCategory.whiskerLeft_comp, whisker_exchange]
      monoidal
    _ = _ := by
      rw [← MonoidalCategory.whiskerLeft_comp, whisker_exchange]
      monoidal

/-- The mirror of a vector whose last leg is carried beneath to the first place. -/
theorem crossing_comp_mirrorFunctional_shift (t x y z : TangleEnd κ)
    (f : 𝟙_ C ⟶ endsObject F [x, y, z, t]) :
    ((β_ (endObject F z.flip ⊗ (endObject F y.flip ⊗ endObject F x.flip))
          (endObject F t.flip)).hom ⊗≫ (fourIso F t.flip z.flip y.flip x.flip).inv) ≫
      mirrorFunctional (Coupon := NoCoupon κ) F (noCouponMap F) f =
      (𝟙 ((endObject F z.flip ⊗ (endObject F y.flip ⊗ endObject F x.flip)) ⊗ endObject F t.flip) ⊗≫
        (fourIso F z.flip y.flip x.flip t.flip).inv) ≫
        mirrorFunctional (Coupon := NoCoupon κ) F (noCouponMap F) (f ≫ shiftLast F t x y z) := by
  have hv : ∀ {A A' B B' : C} (u : A ⟶ A') (v : B ⟶ B') (c : A' ⊗ B' ⟶ 𝟙_ C) (w : 𝟙_ C ⟶ A),
      vectorLeft ((u ⊗ₘ v) ≫ c) w = v ≫ vectorLeft c (w ≫ u) := by
    intro A A' B B' u v c w
    simp only [vectorLeft, tensorHom_def, comp_whiskerRight, Category.assoc]
    rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, whisker_exchange_assoc]
  have hc : ∀ a b c d : TangleEnd κ, lineCap F [a, b, c, d] =
      ((fourIso F a b c d).hom ⊗ₘ (fourIso F d.flip c.flip b.flip a.flip).hom) ≫
        quadCap (capMap F a) (capMap F b) (capMap F c) (capMap F d) := by
    intro a b c d
    rw [lineCap, eval_nestedCaps_four]
    dsimp only [tensorListAppendIso, endsObject, tensorList, dualEnds, List.map, List.reverse,
      List.reverseAux, List.cons_append, List.nil_append]
    repeat first | erw [Iso.trans_inv] | erw [whiskerLeftIso_inv] | erw [Iso.symm_inv]
    simp only [fourIso_hom, tensorHom_def]
    monoidal
  rw [mirrorFunctional_eq_vectorLeft, mirrorFunctional_eq_vectorLeft, hc, hc]
  erw [hv, hv]
  generalize hg : f ≫ (fourIso F x y z t).hom = g
  have e : (f ≫ shiftLast F t x y z) ≫ (fourIso F t x y z).hom =
      g ⊗≫ (β_ (endObject F x ⊗ (endObject F y ⊗ endObject F z)) (endObject F t)).hom := by
    subst hg
    simp only [shiftLast, fourIso_hom, fourIso_inv]
    monoidal
  erw [e]
  simp only [fourIso_hom, fourIso_inv, vectorLeft, quadCap]
  have hn := crossing_nestCap (tripleCap (capMap F x) (capMap F y) (capMap F z)) (capMap F t)
  calc
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ (β_ (endObject F z.flip ⊗ (endObject F y.flip ⊗ endObject F x.flip))
            (endObject F t.flip)).hom ≫
          (g ⊗≫ 𝟙 ((endObject F x ⊗ (endObject F y ⊗ endObject F z)) ⊗ endObject F t)) ▷
            (endObject F t.flip ⊗
              (endObject F z.flip ⊗ (endObject F y.flip ⊗ endObject F x.flip)))) ⊗≫
        nestCap (tripleCap (capMap F x) (capMap F y) (capMap F z)) (capMap F t) := by
      simp only [tripleCap, nestCap]
      monoidal
    _ = 𝟙 _ ⊗≫ (g ⊗≫ 𝟙 ((endObject F x ⊗ (endObject F y ⊗ endObject F z)) ⊗ endObject F t)) ▷
          ((endObject F z.flip ⊗ (endObject F y.flip ⊗ endObject F x.flip)) ⊗ endObject F t.flip) ⊗≫
        (((endObject F x ⊗ (endObject F y ⊗ endObject F z)) ⊗ endObject F t) ◁
            (β_ (endObject F z.flip ⊗ (endObject F y.flip ⊗ endObject F x.flip))
              (endObject F t.flip)).hom ≫
          nestCap (tripleCap (capMap F x) (capMap F y) (capMap F z)) (capMap F t)) := by
      rw [whisker_exchange]
      monoidal
    _ = _ := by
      rw [hn]
      simp only [tripleCap, nestCap]
      monoidal

/-- Four nested minima, evaluated. -/
theorem eval_cupsWord_four {t x y z : TangleEnd κ}
    (d : SlicedTangle κ (NoCoupon κ) [] ([t, x, y, z] ++ [z.flip, y.flip, x.flip, t.flip]))
    (hd : d.slices = cupsWord [t, x, y, z]) :
    d.eval F (noCouponMap F) = ((cupMap F t ⊗≫ endObject F t ◁ (cupMap F x ⊗≫
        endObject F x ◁ (cupMap F y ⊗≫ endObject F y ◁ cupMap F z ▷ endObject F y.flip) ▷
          endObject F x.flip) ▷ endObject F t.flip ⊗≫
      𝟙 (endObject F t ⊗ (endObject F x ⊗ (endObject F y ⊗ (endObject F z ⊗ (endObject F z.flip ⊗
        (endObject F y.flip ⊗ (endObject F x.flip ⊗ (endObject F t.flip ⊗ 𝟙_ C)))))))) :) :
      endsObject F [] ⟶
        endsObject F ([t, x, y, z] ++ [z.flip, y.flip, x.flip, t.flip])) := by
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

/-- **A shift has the value of four nested minima at the vector with its last leg carried beneath
to the first place.** -/
theorem eval_shiftSlices_closeEnds {t x y z : TangleEnd κ}
    (d : SlicedTangle κ (NoCoupon κ) [] ([t, x, y, z] ++ dualEnds [x, y, z, t]))
    (hd : d.slices = shiftSlices t x y z)
    (φ : endsObject F [t, x, y, z] ⟶ 𝟙_ C) (f : 𝟙_ C ⟶ endsObject F [x, y, z, t]) :
    d.eval F (noCouponMap F) ≫
        closeEnds F φ (mirrorFunctional (Coupon := NoCoupon κ) F (noCouponMap F) f) =
      (f ≫ shiftLast F t x y z) ≫ φ := by
  refine Eq.trans ?_ (eval_cupsWord_closeEnds F ⟨cupsWord [t, x, y, z], isPath_cupsWord _⟩ rfl φ
    (f ≫ shiftLast F t x y z))
  erw [eval_shiftSlices F d hd, eval_cupsWord_four F _ rfl]
  have h := crossing_comp_mirrorFunctional_shift F t x y z f
  generalize mirrorFunctional (Coupon := NoCoupon κ) F (noCouponMap F) f = ψ at h ⊢
  generalize mirrorFunctional (Coupon := NoCoupon κ) F (noCouponMap F)
    (f ≫ shiftLast F t x y z) = ψ' at h ⊢
  revert φ ψ ψ'
  change ∀ (φ : endObject F t ⊗ (endObject F x ⊗ (endObject F y ⊗ (endObject F z ⊗ 𝟙_ C))) ⟶ 𝟙_ C)
    (ψ : endObject F t.flip ⊗ (endObject F z.flip ⊗ (endObject F y.flip ⊗
      (endObject F x.flip ⊗ 𝟙_ C))) ⟶ 𝟙_ C)
    (ψ' : endObject F z.flip ⊗ (endObject F y.flip ⊗ (endObject F x.flip ⊗
      (endObject F t.flip ⊗ 𝟙_ C))) ⟶ 𝟙_ C), _ → _
  intro φ ψ ψ' h
  simp only [closeEnds]
  dsimp only [tensorListAppendIso, endsObject, tensorList, List.cons_append, List.nil_append,
    dualEnds, List.map, List.reverse, List.reverseAux]
  repeat first | erw [Iso.trans_hom] | erw [whiskerLeftIso_hom] | erw [Iso.symm_hom]
  erw [tensorHom_def', tensorHom_def']
  simp only [fourIso_inv] at h
  calc
    _ = cupMap F t ⊗≫ endObject F t ◁ (cupMap F x ⊗≫
          endObject F x ◁ (cupMap F y ⊗≫ endObject F y ◁ cupMap F z ▷ endObject F y.flip) ▷
            endObject F x.flip) ▷ endObject F t.flip ⊗≫
        (endObject F t ⊗ (endObject F x ⊗ (endObject F y ⊗ (endObject F z ⊗ 𝟙_ C)))) ◁
          (((β_ (endObject F z.flip ⊗ (endObject F y.flip ⊗ endObject F x.flip))
            (endObject F t.flip)).hom ⊗≫
              endObject F t.flip ◁ endObject F z.flip ◁ endObject F y.flip ◁
                (ρ_ (endObject F x.flip)).inv) ≫ ψ) ⊗≫ φ := by
      monoidal
    _ = _ := by
      erw [h]
      monoidal

section Linear

universe s

variable {k : Type s} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] (r : κ → k)

/-- A shift is the turn in the plane of its moved leg over the square of the root of that leg. -/
theorem shiftLast_eq_turn (hθ : TensorCat.IsRibbon (twistIso : 𝟭 C ≅ 𝟭 C))
    (h : ∀ i, (twistIso : 𝟭 C ≅ 𝟭 C).hom.app (F i) = r i ^ 2 • 𝟙 (F i)) (hr : ∀ i, r i ≠ 0)
    (t x y z : TangleEnd κ) (f : 𝟙_ C ⟶ endsObject F [x, y, z, t]) :
    (f ≫ shiftLast F t x y z) ≫ (legsFour F t x y z).hom =
      (r t.1 ^ 2)⁻¹ • turn twistIso ((f ≫ (legsFour F x y z t).hom) ⊗≫
        𝟙 ((TensorCat.legObj F x ⊗ (TensorCat.legObj F y ⊗ TensorCat.legObj F z)) ⊗
          TensorCat.legObj F t)) := by
  have key : ∀ {X Y Z T X' Y' Z' T' : C} (hX : X = X') (hY : Y = Y') (hZ : Z = Z') (hT : T = T')
      (g : 𝟙_ C ⟶ X ⊗ (Y ⊗ (Z ⊗ T))),
      (g ⊗≫ (β_ (X ⊗ (Y ⊗ Z)) T).hom) ≫
          eqToHom (show T ⊗ (X ⊗ (Y ⊗ Z)) = T' ⊗ (X' ⊗ (Y' ⊗ Z')) by rw [hX, hY, hZ, hT]) =
        (g ≫ eqToHom (show X ⊗ (Y ⊗ (Z ⊗ T)) = X' ⊗ (Y' ⊗ (Z' ⊗ T')) by
          rw [hX, hY, hZ, hT])) ⊗≫ (β_ (X' ⊗ (Y' ⊗ Z')) T').hom := by
    intro X Y Z T X' Y' Z' T' hX hY hZ hT g
    subst hX hY hZ hT
    simp
  have ht : ∀ {A : C} (g : 𝟙_ C ⟶ A ⊗ TensorCat.legObj F t), turn twistIso g =
      r t.1 ^ 2 • (g ≫ (β_ A (TensorCat.legObj F t)).hom) := by
    intro A g
    have e := comp_twist_slide hθ g
    dsimp only [Functor.id_obj] at e
    rw [turn, reassoc_of% e, twist_legObj (V := F) (r := r) hθ h t]
    simp
  rw [ht, smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 (hr t.1)), one_smul]
  have hk := key (endObject_eq_legObj F x) (endObject_eq_legObj F y) (endObject_eq_legObj F z)
    (endObject_eq_legObj F t) (f ≫ (fourIso F x y z t).hom)
  simp only [legsFour, shiftLast, Iso.trans_hom, eqToIso.hom, Category.assoc] at hk ⊢
  simp only [monoidalComp, Category.assoc, Category.comp_id, Iso.inv_hom_id_assoc] at hk ⊢
  exact hk

end Linear

end Canon.ShadowRow
