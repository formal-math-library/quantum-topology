import Canon.Bridge.Proofs.ShadowStateSum.Rows.RowSides

/-!
# The letters `H` and the shift of a true vertex on legs

A letter `H` closed by mirrors on two legs triples and a functional in the middle reads the two
vectors joined along the bar, and two joined pairs, one of them turned and shifted, pair to the
tetrahedral symbol over the square of the root of the moved leg.

## Main definitions

* `Canon.ShadowRow.joinedVector`: two vectors of legs joined, as a vector of a bundle of four.

## Main results

* `Canon.ShadowRow.barValue`: a letter `H`.
* `Canon.ShadowRow.endScalar_shift_mirror_joined`: the tetrahedral symbol.
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon.ShadowRow

open SlicedTangle StateSum TensorCat.Shadow
open TensorCat (negLeg legObj legPairing multiplicitySpace normalisedSixJ swapFirst swapLast)
open Geometry.SimplicialComplex (recast recast_self)
open ChainMail (closeRow)

universe w v u z

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C]

/-- Two vectors joined along a leg, as a vector of the bundle of the other four. -/
def joinedVector {a b c d e : SimpleClass C × Bool} (f : multiplicitySpace colourObj a b c)
    (g : multiplicitySpace colourObj (negLeg c) d e) :
    𝟙_ C ⟶ endsObject (fun Z : C => Z) [legEnd a, legEnd b, legEnd d, legEnd e] :=
  mergeEdge (legPairing twistIso colourObj c) f g ≫ (legsFour colourObj a b d e).inv

omit [Abelian C] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The mirror of a vector moved to equal ends. -/
theorem mirrorFunctional_comp_eqToHom {κ : Type*} (F : κ → C) {s t : List (TangleEnd κ)}
    (h : s = t) (f : 𝟙_ C ⟶ endsObject F s) :
    mirrorFunctional (Coupon := NoCoupon κ) F (noCouponMap F)
        (f ≫ eqToHom (congrArg (endsObject F) h)) =
      eqToHom (congrArg (fun l => endsObject F (dualEnds l)) h.symm) ≫
        mirrorFunctional (Coupon := NoCoupon κ) F (noCouponMap F) f := by
  subst h
  simp

section Bar

variable {β : Type z} (ends : β → List (TangleEnd C))
  (φ : ∀ x, endsObject (fun Z : C => Z) (ends x) ⟶ 𝟙_ C) {x y z : β}

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- **A letter `H`**: the functional in the middle at the joined vectors. -/
theorem barValue {a b c d e : SimpleClass C × Bool}
    (w : SlicedTangle C (NoCoupon C) [] ([x, y, z].flatMap ends))
    (hw : w.slices = barSlices (legEnd (negLeg c)) (legEnd (negLeg b)) (legEnd (negLeg a))
      (legEnd d) (legEnd e))
    {f : multiplicitySpace colourObj a b c} (hx : IsLegMirrorAt (k := k) ends φ x f)
    (hy : ends y = [legEnd a, legEnd b, legEnd d, legEnd e])
    {g : multiplicitySpace colourObj (negLeg c) d e} (hz : IsLegMirrorAt (k := k) ends φ z g) :
    w.eval (fun Z => Z) (noCouponMap _) ≫ closeRow (fun Z : C => Z) ends φ [x, y, z] =
      joinedVector f g ≫ eqToHom (congrArg (endsObject fun Z : C => Z) hy.symm) ≫ φ y := by
  let A := a
  let B := b
  let D := c
  obtain ⟨a, _ | _⟩ := a <;> obtain ⟨b, _ | _⟩ := b <;> obtain ⟨c, _ | _⟩ := c <;>
  · refine (closeRow_bar (fun Z : C => Z) ends φ w hw hx hy hz).trans ?_
    refine congrArg (fun (v : 𝟙_ C ⟶ _) => v ≫ _) ?_
    have h := mergeEdge_fourIso_inv_legs colourObj (negLeg D) (negLeg B) (negLeg A)
      d e (legsEquiv k (s := [legEnd A, legEnd B, legEnd D]) rfl f)
      (legsEquiv k (s := [legEnd (negLeg D), legEnd d, legEnd e]) rfl g)
    refine ((Iso.eq_comp_inv _).2 h).trans ?_
    refine congrArg₂ (fun v v' => mergeEdge (legPairing twistIso colourObj D) v v' ≫
      (legsFour colourObj A B d e).inv) (legsEquiv_comp_legsThree f) ?_
    exact (congrArg (_ ≫ ·) (Category.comp_id _)).trans (legsEquiv_comp_legsThree g)

end Bar

variable [IsFiniteSemisimpleSpherical k C] [TensorCat.IsFusion k C]

omit [TensorCat.IsFusion k C] in
/-- Mirrors of vectors on four legs pair. -/
theorem endScalar_comp_mirror_legsFour [TensorCat.IsFusion k C] {a b c d : SimpleClass C × Bool}
    (f : 𝟙_ C ⟶ endsObject colourObj [a, b, c, d])
    (g : 𝟙_ C ⟶ endsObject colourObj [negLeg d, negLeg c, negLeg b, negLeg a]) :
    endScalar k (X := 𝟙_ C) (g ≫ mirrorFunctional (Coupon := NoCoupon C)
        (r := [legEnd a, legEnd b, legEnd c, legEnd d]) (fun Z : C => Z) (noCouponMap _) f) =
      pairForm k (quadCap (legPairing twistIso colourObj a) (legPairing twistIso colourObj b)
          (legPairing twistIso colourObj c) (legPairing twistIso colourObj d))
        (f ≫ (legsFour colourObj a b c d).hom)
        (g ≫ (legsFour colourObj (negLeg d) (negLeg c) (negLeg b) (negLeg a)).hom) := by
  revert f g
  obtain ⟨a, _ | _⟩ := a <;> obtain ⟨b, _ | _⟩ := b <;> obtain ⟨c, _ | _⟩ := c <;>
    obtain ⟨d, _ | _⟩ := d <;>
      exact fun f g => endScalar_comp_mirror_four colourObj _ _ _ _ f g

/-- **The tetrahedral symbol**: two joined vectors against the other two, turned, joined and
shifted. -/
theorem endScalar_shift_mirror_joined {r : SimpleClass C → k}
    (hθ : TensorCat.IsRibbon (twistIso : 𝟭 C ≅ 𝟭 C))
    (htw : ∀ a : SimpleClass C,
      (twistIso : 𝟭 C ≅ 𝟭 C).hom.app a.rep = r a ^ 2 • 𝟙 a.rep)
    (hr : ∀ a, r a ≠ 0) {a b c d e f : SimpleClass C × Bool}
    (f₀ : multiplicitySpace colourObj a b c) (f₁ : multiplicitySpace colourObj (negLeg c) d e)
    (f₂ : multiplicitySpace colourObj (negLeg e) f (negLeg a))
    (f₃ : multiplicitySpace colourObj (negLeg f) (negLeg d) (negLeg b)) :
    endScalar k (X := 𝟙_ C)
        ((joinedVector (swapLast k colourObj r (swapFirst k colourObj r f₃))
            (recast colourObj (swapLast k colourObj r (swapFirst k colourObj r f₂)) :
              multiplicitySpace colourObj (negLeg (negLeg f)) (negLeg a) (negLeg e)) ≫
          shiftLast (fun Z : C => Z) (legEnd (negLeg e)) (legEnd (negLeg d)) (legEnd (negLeg b))
            (legEnd (negLeg a))) ≫
          mirrorFunctional (Coupon := NoCoupon C) (r := [legEnd a, legEnd b, legEnd d, legEnd e])
            (fun Z : C => Z) (noCouponMap _) (joinedVector f₀ f₁)) =
      (r e.1 ^ 2)⁻¹ * normalisedSixJ k twistIso colourObj f₀ f₁ f₂ f₃ := by
  have key : ∀ {a b c d e f : SimpleClass C × Bool}
      (f₀ : multiplicitySpace colourObj a b c) (f₁ : multiplicitySpace colourObj (negLeg c) d e)
      (f₂ : multiplicitySpace colourObj (negLeg e) f (negLeg a))
      (f₃ : multiplicitySpace colourObj (negLeg f) (negLeg d) (negLeg b)),
      pairForm k (quadCap (legPairing twistIso colourObj a) (legPairing twistIso colourObj b)
          (legPairing twistIso colourObj d) (legPairing twistIso colourObj e))
        (mergeEdge (legPairing twistIso colourObj c) f₀ f₁)
        (turn twistIso (mergeEdge (legPairing twistIso colourObj (negLeg f))
            (swapLast k colourObj r (swapFirst k colourObj r f₃))
            (recast colourObj (swapLast k colourObj r (swapFirst k colourObj r f₂)) :
              multiplicitySpace colourObj (negLeg (negLeg f)) (negLeg a) (negLeg e)) ⊗≫
          𝟙 ((legObj colourObj (negLeg d) ⊗ (legObj colourObj (negLeg b) ⊗
            legObj colourObj (negLeg a))) ⊗ legObj colourObj (negLeg e)))) =
        normalisedSixJ k twistIso colourObj f₀ f₁ f₂ f₃ := by
    intro a b c d e f f₀ f₁ f₂ f₃
    rw [← pairForm_mergeEdge_turn colourObj hθ f₀ f₁ f₂ f₃]
    have h3 : swapLast k colourObj r (swapFirst k colourObj r f₃) =
        turn twistIso f₃ ⊗≫ 𝟙 (legObj colourObj (negLeg d) ⊗ (legObj colourObj (negLeg b) ⊗
          legObj colourObj (negLeg f))) := by
      rw [swapLast_swapFirst hθ htw hr]
      simp [monoidalComp]
    have h2 : swapLast k colourObj r (swapFirst k colourObj r f₂) =
        turn twistIso f₂ ⊗≫ 𝟙 (legObj colourObj f ⊗ (legObj colourObj (negLeg a) ⊗
          legObj colourObj (negLeg e))) := by
      rw [swapLast_swapFirst hθ htw hr]
      simp [monoidalComp]
    rw [h3, h2]
    let f' := f
    have hc : HEq (turnCap twistIso (legPairing twistIso colourObj f'))
        (legPairing twistIso colourObj (negLeg f')) := turnCap_legPairing_heq colourObj f'
    obtain ⟨fc, _ | _⟩ := f <;>
    · erw [recast_self]
      erw [← eq_of_heq hc]
      simp [monoidalComp, f']

  have hd2 : ∀ x : SimpleClass C × Bool, negLeg (negLeg x) = x := by
    rintro ⟨_, _ | _⟩ <;> rfl
  have hfour := endScalar_comp_mirror_legsFour (k := k) (joinedVector f₀ f₁)
    (joinedVector (swapLast k colourObj r (swapFirst k colourObj r f₃))
      (recast colourObj (swapLast k colourObj r (swapFirst k colourObj r f₂)) :
              multiplicitySpace colourObj (negLeg (negLeg f)) (negLeg a) (negLeg e)) ≫
      shiftLast (fun Z : C => Z) (legEnd (negLeg e)) (legEnd (negLeg d)) (legEnd (negLeg b))
        (legEnd (negLeg a)))
  refine hfour.trans ?_
  have hs := shiftLast_eq_turn colourObj r hθ htw hr (negLeg e) (negLeg d) (negLeg b) (negLeg a)
    (joinedVector (swapLast k colourObj r (swapFirst k colourObj r f₃))
      (recast colourObj (swapLast k colourObj r (swapFirst k colourObj r f₂)) :
              multiplicitySpace colourObj (negLeg (negLeg f)) (negLeg a) (negLeg e)))
  refine (congrArg₂ (fun v v' => pairForm k _ v v')
    (show joinedVector f₀ f₁ ≫ (legsFour colourObj a b d e).hom = _ from
      (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans
        (Category.comp_id _))) hs).trans ?_
  rw [map_smul, smul_eq_mul]
  refine congrArg ((r e.1 ^ 2)⁻¹ * ·) ?_
  refine Eq.trans ?_ (key f₀ f₁ f₂ f₃)
  have e : ∀ {a b c d e : SimpleClass C × Bool} (g : multiplicitySpace colourObj a b c)
      (g' : multiplicitySpace colourObj (negLeg c) d e),
      joinedVector g g' ≫ (legsFour colourObj a b d e).hom =
        mergeEdge (legPairing twistIso colourObj c) g g' := fun {a b c d e} g g' =>
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (Iso.inv_hom_id (legsFour colourObj a b d e))).trans (Category.comp_id _))
  erw [e]

end Canon.ShadowRow

end
