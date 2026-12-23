import Canon.Bridge.Proofs.ShadowStateSum.ShapeValues.Shift

/-!
# Shapes closed at the sides of their bundles

A block with two or three sides is closed by one functional on each side.  Where the bundles of
the sides are those of a shape and the functionals are mirrors of vectors or maxima, its value is
that of the shape.

## Main definitions

* `Canon.ShadowRow.IsMirrorAt`, `Canon.ShadowRow.IsMaximumAt`: the functional at a side is the
  mirror of a vector, or a maximum.

## Main results

* `Canon.ShadowRow.closeRow_theta`, `Canon.ShadowRow.closeRow_crossLow`,
  `Canon.ShadowRow.closeRow_crossHigh`, `Canon.ShadowRow.closeRow_thetaMid`,
  `Canon.ShadowRow.closeRow_circle`, `Canon.ShadowRow.closeRow_bar`,
  `Canon.ShadowRow.closeRow_shift`: the values of the shapes.
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon.ShadowRow

open SlicedTangle
open ChainMail (closeEnds closeRow)

universe v u w z

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [RibbonCategory C] {κ : Type w} (F : κ → C)

omit [BraidedCategory C] [RibbonCategory C] in
/-- A functional beside that of no strand is the functional. -/
theorem closeEnds_nil_right : ∀ {s : List (TangleEnd κ)} (φ : endsObject F s ⟶ 𝟙_ C),
    closeEnds F φ (𝟙 (endsObject F [])) =
      eqToHom (congrArg (endsObject F) (List.append_nil s)) ≫ φ := by
  intro s φ
  have h : ∀ s : List (TangleEnd κ), (tensorListAppendIso (endObject F) s []).hom ≫
      (ρ_ (endsObject F s)).hom = eqToHom (congrArg (endsObject F) (List.append_nil s)) := by
    intro s
    induction s with
    | nil => exact (by rw [← unitors_equal, Iso.inv_hom_id] :
        (λ_ (𝟙_ C)).inv ≫ (ρ_ (𝟙_ C)).hom = 𝟙 (𝟙_ C))
    | cons a s ih =>
      have key : ∀ {X Y Z : C} (g : Y ⟶ Z ⊗ 𝟙_ C),
          (X ◁ g ≫ (α_ X Z (𝟙_ C)).inv) ≫ (ρ_ (X ⊗ Z)).hom = X ◁ (g ≫ (ρ_ Z).hom) := by
        intros
        simp
      refine (key _).trans ((congrArg (endObject F a ◁ ·) ih).trans ?_)
      have e : ∀ {l l' : List (TangleEnd κ)} (e : l = l'),
          endObject F a ◁ eqToHom (congrArg (endsObject F) e) =
            eqToHom (congrArg (endsObject F) (congrArg (a :: ·) e)) := by
        rintro l _ rfl
        exact MonoidalCategory.whiskerLeft_id _ _
      exact e (List.append_nil s)
  have key : ∀ {X : C} {W : C} (i : W ⟶ X ⊗ 𝟙_ C) (g : X ⟶ 𝟙_ C),
      i ≫ (g ⊗ₘ 𝟙 (𝟙_ C)) ≫ (λ_ (𝟙_ C)).hom = (i ≫ (ρ_ X).hom) ≫ g := fun i g => by
    rw [tensorHom_id, unitors_equal, rightUnitor_naturality, Category.assoc]
  exact (key _ φ).trans (congrArg (· ≫ φ) (h s))

variable {β : Type z} (ends : β → List (TangleEnd κ)) (φ : ∀ x, endsObject F (ends x) ⟶ 𝟙_ C)

/-- The functional at the side `x` is the mirror of the vector `f`. -/
def IsMirrorAt (x : β) {s : List (TangleEnd κ)} (f : 𝟙_ C ⟶ endsObject F s) : Prop :=
  ∃ h : ends x = dualEnds s, φ x =
    eqToHom (congrArg (endsObject F) h) ≫
      mirrorFunctional (Coupon := NoCoupon κ) F (noCouponMap F) f

/-- The functional at the side `x` is the maximum on a strand `a` and the opposite one. -/
def IsMaximumAt (x : β) (a : TangleEnd κ) : Prop :=
  ∃ h : ends x = [a, a.flip],
    φ x = eqToHom (congrArg (endsObject F) h) ≫ pairFunctional F a

/-- A side turned to equal ends. -/
theorem IsMaximumAt.rev {x : β} {a : TangleEnd κ} (h : IsMaximumAt F ends φ x a.flip) :
    ∃ h : ends x = [a.flip, a],
      φ x = eqToHom (congrArg (endsObject F) h) ≫ revPairFunctional F a := by
  obtain ⟨h, e⟩ := h
  have h' : [a.flip, a] = [a.flip, a.flip.flip] := by simp [TangleEnd.flip]
  refine ⟨h.trans h'.symm, e.trans ?_⟩
  rw [← pairFunctional_flip F a h', eqToHom_trans_assoc]

omit [BraidedCategory C] [RibbonCategory C] in
/-- Moving a functional to equal ends and back. -/
theorem cast_cast {s t : List (TangleEnd κ)} (h : s = t) (u : endsObject F s ⟶ 𝟙_ C) :
    u = eqToHom (congrArg (endsObject F) h) ≫ eqToHom (congrArg (endsObject F) h.symm) ≫ u := by
  subst h
  simp

/-- Two sides closed. -/
theorem closeRow_two {a b : β} (d : SlicedTangle κ (NoCoupon κ) [] ([a, b].flatMap ends))
    {la lb : List (TangleEnd κ)} (ha : ends a = la) (hb : ends b = lb)
    {u : endsObject F la ⟶ 𝟙_ C} {u' : endsObject F lb ⟶ 𝟙_ C}
    (hu : φ a = eqToHom (congrArg (endsObject F) ha) ≫ u)
    (hu' : φ b = eqToHom (congrArg (endsObject F) hb) ≫ u') :
    ∃ d' : SlicedTangle κ (NoCoupon κ) [] (la ++ lb), d'.slices = d.slices ∧
      d.eval F (noCouponMap F) ≫ closeRow F ends φ [a, b] =
        d'.eval F (noCouponMap F) ≫ closeEnds F u u' := by
  have h : [a, b].flatMap ends = la ++ lb := by simp [ha, hb]
  refine ⟨d.copy rfl h, rfl, ?_⟩
  have e : closeRow F ends φ [a, b] =
      eqToHom (congrArg (endsObject F) h) ≫ closeEnds F u u' := by
    subst ha hb
    simp only [eqToHom_refl, Category.id_comp] at hu hu'
    subst hu hu'
    simp only [closeRow]
    erw [closeEnds_nil_right, ChainMail.closeEnds_eqToHom F (List.append_nil _)]

  rw [e, eval_copy]
  simp only [Category.assoc]
  exact (Category.id_comp _).symm

/-- Three sides closed. -/
theorem closeRow_three {a b c : β} (d : SlicedTangle κ (NoCoupon κ) [] ([a, b, c].flatMap ends))
    {la lb lc : List (TangleEnd κ)} (ha : ends a = la) (hb : ends b = lb) (hc : ends c = lc)
    {u : endsObject F la ⟶ 𝟙_ C} {u' : endsObject F lb ⟶ 𝟙_ C} {u'' : endsObject F lc ⟶ 𝟙_ C}
    (hu : φ a = eqToHom (congrArg (endsObject F) ha) ≫ u)
    (hu' : φ b = eqToHom (congrArg (endsObject F) hb) ≫ u')
    (hu'' : φ c = eqToHom (congrArg (endsObject F) hc) ≫ u'') :
    ∃ d' : SlicedTangle κ (NoCoupon κ) [] (la ++ (lb ++ lc)), d'.slices = d.slices ∧
      d.eval F (noCouponMap F) ≫ closeRow F ends φ [a, b, c] =
        d'.eval F (noCouponMap F) ≫ closeEnds F u (closeEnds F u' u'') := by
  have h : [a, b, c].flatMap ends = la ++ (lb ++ lc) := by simp [ha, hb, hc]
  refine ⟨d.copy rfl h, rfl, ?_⟩
  have e : closeRow F ends φ [a, b, c] =
      eqToHom (congrArg (endsObject F) h) ≫ closeEnds F u (closeEnds F u' u'') := by
    subst ha hb hc
    simp only [eqToHom_refl, Category.id_comp] at hu hu' hu''
    subst hu hu' hu''
    simp only [closeRow]
    erw [closeEnds_nil_right, ChainMail.closeEnds_eqToHom F (List.append_nil _),
      ChainMail.closeEnds_eqToHom F (congrArg (ends b ++ ·) (List.append_nil _))]

  rw [e, eval_copy]
  simp only [Category.assoc]
  exact (Category.id_comp _).symm

variable {a b c : β}

/-- **The value of a closed theta.** -/
theorem closeRow_theta {x y z : TangleEnd κ}
    (d : SlicedTangle κ (NoCoupon κ) [] ([a, b].flatMap ends))
    (hd : d.slices = cupsWord [x, y, z]) (ha : ends a = [x, y, z])
    {f : 𝟙_ C ⟶ endsObject F [x, y, z]} (hb : IsMirrorAt F ends φ b f) :
    d.eval F (noCouponMap F) ≫ closeRow F ends φ [a, b] =
      f ≫ eqToHom (congrArg (endsObject F) ha.symm) ≫ φ a := by
  obtain ⟨hb, hv⟩ := hb
  obtain ⟨d', hd', e⟩ := closeRow_two F ends φ d ha hb
    (u := eqToHom (congrArg (endsObject F) ha.symm) ≫ φ a) (cast_cast F ha _) hv
  exact e.trans (eval_cupsWord_closeEnds F d' (hd'.trans hd) _ f)

/-- **The value of a closed cross of the two innermost strands.** -/
theorem closeRow_crossLow {x y z : TangleEnd κ}
    (d : SlicedTangle κ (NoCoupon κ) [] ([a, b].flatMap ends))
    (hd : d.slices = crossLowSlices x y z) (ha : ends a = [x, y, z])
    {f : 𝟙_ C ⟶ endsObject F [x, z, y]} (hb : IsMirrorAt F ends φ b f) :
    d.eval F (noCouponMap F) ≫ closeRow F ends φ [a, b] =
      (f ≫ crossLast F x y z) ≫ eqToHom (congrArg (endsObject F) ha.symm) ≫ φ a := by
  obtain ⟨hb, hv⟩ := hb
  obtain ⟨d', hd', e⟩ := closeRow_two F ends φ d ha hb
    (u := eqToHom (congrArg (endsObject F) ha.symm) ≫ φ a) (cast_cast F ha _) hv
  exact e.trans (eval_crossLowSlices_closeEnds F d' (hd'.trans hd) _ f)

/-- **The value of a closed cross of the two outermost strands.** -/
theorem closeRow_crossHigh {x y z : TangleEnd κ}
    (d : SlicedTangle κ (NoCoupon κ) [] ([a, b].flatMap ends))
    (hd : d.slices = crossHighSlices x y z) (ha : ends a = [x, y, z])
    {f : 𝟙_ C ⟶ endsObject F [y, x, z]} (hb : IsMirrorAt F ends φ b f) :
    d.eval F (noCouponMap F) ≫ closeRow F ends φ [a, b] =
      (f ≫ crossFirst F x y z) ≫ eqToHom (congrArg (endsObject F) ha.symm) ≫ φ a := by
  obtain ⟨hb, hv⟩ := hb
  obtain ⟨d', hd', e⟩ := closeRow_two F ends φ d ha hb
    (u := eqToHom (congrArg (endsObject F) ha.symm) ≫ φ a) (cast_cast F ha _) hv
  exact e.trans (eval_crossHighSlices_closeEnds F d' (hd'.trans hd) _ f)

/-- **The value of a closed shift.** -/
theorem closeRow_shift {t x y z : TangleEnd κ}
    (d : SlicedTangle κ (NoCoupon κ) [] ([a, b].flatMap ends))
    (hd : d.slices = shiftSlices t x y z) (ha : ends a = [t, x, y, z])
    {f : 𝟙_ C ⟶ endsObject F [x, y, z, t]} (hb : IsMirrorAt F ends φ b f) :
    d.eval F (noCouponMap F) ≫ closeRow F ends φ [a, b] =
      (f ≫ shiftLast F t x y z) ≫ eqToHom (congrArg (endsObject F) ha.symm) ≫ φ a := by
  obtain ⟨hb, hv⟩ := hb
  obtain ⟨d', hd', e⟩ := closeRow_two F ends φ d ha hb
    (u := eqToHom (congrArg (endsObject F) ha.symm) ≫ φ a) (cast_cast F ha _) hv
  exact e.trans (eval_shiftSlices_closeEnds F d' (hd'.trans hd) _ f)

/-- **The value of a closed theta with a bundle of two on an outer arc.** -/
theorem closeRow_thetaMid {x y z : TangleEnd κ}
    (d : SlicedTangle κ (NoCoupon κ) [] ([a, b, c].flatMap ends))
    (hd : d.slices = thetaMidSlices x y z z) (ha : ends a = [x, y, z])
    (hb : IsMaximumAt F ends φ b z.flip)
    {f : 𝟙_ C ⟶ endsObject F [x, y, z]} (hc : IsMirrorAt F ends φ c f) :
    d.eval F (noCouponMap F) ≫ closeRow F ends φ [a, b, c] =
      f ≫ eqToHom (congrArg (endsObject F) ha.symm) ≫ φ a := by
  obtain ⟨hb, hv⟩ := hb.rev
  obtain ⟨hc, hw⟩ := hc
  obtain ⟨d', hd', e⟩ := closeRow_three F ends φ d ha hb hc
    (u := eqToHom (congrArg (endsObject F) ha.symm) ≫ φ a) (cast_cast F ha _) hv hw
  exact e.trans (eval_thetaMidSlices_closeEnds F d' (hd'.trans hd) _ f)

/-- **The value of a closed circle.** -/
theorem closeRow_circle {x : TangleEnd κ}
    (d : SlicedTangle κ (NoCoupon κ) [] ([a, b, c].flatMap ends))
    (hd : d.slices = circleSlices x.flip x x) (ha : IsMaximumAt F ends φ a x.flip)
    (hb : IsMaximumAt F ends φ b x.flip) (hc : IsMaximumAt F ends φ c x.flip) :
    d.eval F (noCouponMap F) ≫ closeRow F ends φ [a, b, c] = cupMap F x.flip ≫ capMap F x.flip := by
  obtain ⟨ha, hu⟩ := ha.rev
  obtain ⟨hb, hv⟩ := hb.rev
  obtain ⟨hc, hw⟩ := hc
  obtain ⟨d', hd', e⟩ := closeRow_three F ends φ d ha hb hc hu hv hw
  exact e.trans (eval_circleSlices_closeEnds F x d' (hd'.trans hd))

/-- **The value of a closed letter H.** -/
theorem closeRow_bar {m a₁ a₂ b₁ b₂ : TangleEnd κ}
    (d : SlicedTangle κ (NoCoupon κ) [] ([a, b, c].flatMap ends))
    (hd : d.slices = barSlices m a₁ a₂ b₁ b₂)
    {f : 𝟙_ C ⟶ endsObject F [a₂.flip, a₁.flip, m.flip]} (ha : IsMirrorAt F ends φ a f)
    (hb : ends b = [a₂.flip, a₁.flip, b₁, b₂])
    {g : 𝟙_ C ⟶ endsObject F [m, b₁, b₂]} (hc : IsMirrorAt F ends φ c g) :
    d.eval F (noCouponMap F) ≫ closeRow F ends φ [a, b, c] =
      (TensorCat.Shadow.mergeEdge (revCap F m) (f ≫ (threeIso F a₂.flip a₁.flip m.flip).hom)
          (g ≫ (threeIso F m b₁ b₂).hom) ≫ (fourIso F a₂.flip a₁.flip b₁ b₂).inv) ≫
        eqToHom (congrArg (endsObject F) hb.symm) ≫ φ b := by
  obtain ⟨ha, hu⟩ := ha
  obtain ⟨hc, hw⟩ := hc
  have h : [m, a₁, a₂] = dualEnds [a₂.flip, a₁.flip, m.flip] := by
    simp [dualEnds, TangleEnd.flip]
  obtain ⟨d', hd', e⟩ := closeRow_three F ends φ d (ha.trans h.symm) hb hc
    (u := eqToHom (congrArg (endsObject F) h) ≫
      mirrorFunctional (Coupon := NoCoupon κ) F (noCouponMap F) f)
    (u' := eqToHom (congrArg (endsObject F) hb.symm) ≫ φ b)
    (by rw [hu, eqToHom_trans_assoc]) (cast_cast F hb _) hw
  exact e.trans (eval_barSlices_closeEnds F d' (hd'.trans hd) h f g _)

end Canon.ShadowRow
