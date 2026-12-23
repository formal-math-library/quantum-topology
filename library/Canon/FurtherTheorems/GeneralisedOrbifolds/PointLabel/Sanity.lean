import Canon.Lemmas.DefectTQFT.Orbifold.PointedLines
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.SingleStrand
import Canon.FurtherTheorems.GeneralisedOrbifolds.PointLabel

/-!
# Tests for the labels of points

For every datum the point of a tetrahedron without strands has the label `α` or `ᾱ`, a strand beside
both lines changes nothing, a strand that crosses them gives the crossings of `C_A`, and every coupon
has exactly one label.  For the datum on the line `g` of a pointed category the label of any strands
is `α` or `ᾱ`, times the coupon and the braidings of the strands that cross a line.
-/

namespace FurtherTheorems.GeneralisedOrbifolds

open CategoryTheory MonoidalCategory DefectTQFT DefectTQFT.SpecialOrbifoldDatum

universe v u

section Datum

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ}
  [MonoidalCategory D.CrossingObject] [BraidedCategory D.CrossingObject]
  [RightRigidCategory D.CrossingObject] {θ' : 𝟭 D.CrossingObject ≅ 𝟭 D.CrossingObject}
  {L : (CrossingObject.forget D).LaxMonoidal}

/-- Without strands the label of a point is `α` or `ᾱ`, by its sign. -/
theorem label_without_strands (hL : D.IsCanonicalStructure θ' L) (ε : ℤˣ) (a : Arrow C) :
    IsPointLabel L ε (fun _ => none) (Arrow.mk (𝟙 (𝟙_ D.CrossingObject))) a ↔
      a = Arrow.mk (if ε = 1 then D.alpha else D.alphaBar) :=
  isPointLabel_none hL ε a

/-- A coupon `h` on a strand from the line `013` to `023` of a positive tetrahedron lies beside `α`,
without any weight. -/
theorem label_beside (hL : D.IsCanonicalStructure θ' L) {X Y : D.CrossingObject} (h : X ⟶ Y)
    (a : Arrow C) :
    IsPointLabel L 1 ![none, some Y, some X, none] (Arrow.mk h) a ↔
      a = Arrow.mk (contraction X.bimodule.actRight D.bimodule.actLeft ▷ D.T ≫ (α_ _ _ _).hom ≫
        (h.1 ⊗ₘ D.alpha) ≫ (α_ _ _ _).inv) :=
  (isPointLabel_beside hL h a).1

/-- A strand from the line `123` to `012` of a positive tetrahedron crosses the line `013` from its
second sheet and the line `023` onto its first. -/
theorem label_across (hL : D.IsCanonicalStructure θ' L) {X Y : D.CrossingObject} (h : X ⟶ Y)
    (a : Arrow C) :
    let ψ (X : D.CrossingObject) := actRightBy X.bimodule.actRight D.psi.hom
    IsPointLabel L 1 ![some X, none, none, some Y] (Arrow.mk h) a ↔
      a = Arrow.mk ((α_ _ _ _).inv ≫ (D.T ◁ ψ X ≫ X.tauBar 1) ▷ D.T ≫ (α_ _ _ _).hom ≫
        (h.1 ⊗ₘ D.weightLeft ▷ D.T ≫ D.alpha) ≫ (α_ _ _ _).inv ≫ (Y.tau 0 ≫ D.T ◁ ψ Y) ▷ D.T ≫
          (α_ _ _ _).hom) :=
  (isPointLabel_across hL h a).1

/-- A coupon that joins the four strands at a positive point has exactly one label. -/
theorem existsUnique_label_pos (hL : D.IsCanonicalStructure θ' L) {P Q P' Q' : D.CrossingObject}
    (f : P ⊗ Q ⟶ P' ⊗ Q') :
    ∃! a, IsPointLabel L 1 ![some Q, some P', some P, some Q'] (Arrow.mk f) a := by
  have h := (existsUnique_isPointLabel hL ![some Q, some P', some P, some Q']).1 f
  have e : (mergeUnits (some P) (some Q)).inv ≫ f ≫ (mergeUnits (some P') (some Q')).hom = f :=
    (Category.id_comp _).trans (Category.comp_id f)
  rwa [← e]

/-- A coupon that joins the four strands at a negative point has exactly one label. -/
theorem existsUnique_label_neg (hL : D.IsCanonicalStructure θ' L) {P Q P' Q' : D.CrossingObject}
    (f : P ⊗ Q ⟶ P' ⊗ Q') :
    ∃! a, IsPointLabel L (-1) ![some Q', some P, some P', some Q] (Arrow.mk f) a := by
  have h := (existsUnique_isPointLabel hL ![some Q', some P, some P', some Q]).2 f
  have e : (mergeUnits (some P) (some Q)).inv ≫ f ≫ (mergeUnits (some P') (some Q')).hom = f :=
    (Category.id_comp _).trans (Category.comp_id f)
  rwa [← e]

omit [BraidedCategory D.CrossingObject] [RightRigidCategory D.CrossingObject] in
/-- The strands and their lines are balanced above a point: the projectors onto the products
`X ⊗_A T` change nothing there. -/
theorem label_balanced {P Q P' Q' : D.CrossingObject} {f : Arrow D.CrossingObject}
    {a : (P.X ⊗ D.T) ⊗ (Q.X ⊗ D.T) ⟶ (P'.X ⊗ D.T) ⊗ (Q'.X ⊗ D.T)}
    (h : IsPointLabel L 1 ![some Q, some P', some P, some Q'] f (Arrow.mk a) ∨
      IsPointLabel L (-1) ![some Q', some P, some P', some Q] f (Arrow.mk a)) :
    a ≫ (contraction P'.bimodule.actRight D.bimodule.actLeft ⊗ₘ
      contraction Q'.bimodule.actRight D.bimodule.actLeft) = a := by
  have cancel {b c : (P.X ⊗ D.T) ⊗ (Q.X ⊗ D.T) ⟶ (P'.X ⊗ D.T) ⊗ (Q'.X ⊗ D.T)}
      (h : b ≫ (𝟙 _ ⊗ₘ 𝟙 _) = (𝟙 _ ⊗ₘ 𝟙 _) ≫ c) : b = c := by simpa using h
  simp only [IsPointLabel, if_true, if_neg (by decide : (-1 : ℤˣ) ≠ 1)] at h
  rcases h with ⟨f₀, g, a₀, -, hg, ha, h⟩ | ⟨f₀, g, a₀, -, hg, ha, h⟩ <;>
    obtain rfl : a = a₀ := (Arrow.mk_inj _ _).1 ha
  · exact cancel h ▸ crossing_tau_contraction D.alpha_contraction hg.2
  · exact cancel h ▸ crossing_tau_contraction D.alphaBar_contraction hg.2

end Datum

section Lines

open TensorCat TensorCat.Pointed BraidedCategory PointedLines SpecialDatumSanity
open CrossingCategorySanity (lineObject scalar_datum_one scalar_datum_comul scalar_datum_psi
  scalar_datum_actLeft scalar_lineObject_tau_zero scalar_lineObject_tau_one
  scalar_lineObject_tauBar_zero scalar_lineObject_tauBar_one)

attribute [local instance] FrobeniusObj.instTensorUnit PointedLines.monoidal PointedLines.braided
  PointedLines.rigid

variable {G : Type u} [AddCommGroup G] {k : Type v} [Field k] {b : Bicharacter G k} {g : G}
  {c : kˣ}

/-- The scalar of a point is the product of those of the coupon, of the point of the lines and of
the two crossings. -/
theorem scalar_crossing {P Q P' Q' T : Pointed b} (τ : T ⊗ Q ⟶ Q ⊗ T) (p : T ⊗ T ⟶ T ⊗ T)
    (τ' : Q' ⊗ T ⟶ T ⊗ Q') (f : P ⊗ Q ⟶ P' ⊗ Q') :
    scalar (crossing τ p τ' f) = scalar τ * (scalar f * scalar p * scalar τ') := by
  simp [crossing, monoidalComp, MonoidalCoherence.iso]

/-- A strand of the unit colour is added to a line with the scalar `1`. -/
theorem scalar_addStrand : ∀ h : Option G,
    scalar (addStrand lax (h.map (lineObject b g c))) = (1 : k)
  | none => by
    have h1 : scalar (contraction (𝟙_ (Cat b g c)).bimodule.actRight
        (pointedDatum b g c).bimodule.actLeft) = (1 : k) := by
      simp [contraction, scalar_actRight, scalar_datum_one, scalar_datum_comul,
        scalar_datum_actLeft]
    have h2 : scalar (addStrand lax ((none : Option G).map (lineObject b g c))) =
      scalar (λ_ (pointedDatum b g c).T).inv * (1 * scalar (contraction
        (𝟙_ (Cat b g c)).bimodule.actRight (pointedDatum b g c).bimodule.actLeft)) := rfl
    rw [h2, h1, scalar_leftUnitor_inv, _root_.mul_one, _root_.mul_one]
  | some h => rfl

/-- Missing strands are left out of a product with the scalar `1`. -/
theorem scalar_mergeUnits : ∀ x y : Option (Cat b g c), scalar (mergeUnits x y).hom.1 = (1 : k) ∧
    scalar (mergeUnits x y).inv.1 = (1 : k)
  | some _, some _ => ⟨rfl, rfl⟩
  | some _, none => ⟨rfl, show ((1⁻¹ : kˣ) : k) = 1 by simp⟩
  | none, some _ => ⟨rfl, show ((1⁻¹ : kˣ) : k) = 1 by simp⟩
  | none, none => ⟨rfl, show ((1⁻¹ : kˣ) : k) = 1 by simp⟩

theorem deg_strand (h : Option G) :
    ((h.map (lineObject b g c)).getD (𝟙_ _)).X.deg = h.getD 0 := by
  cases h <;> rfl

/-- The weights of a point cancel those of the two crossings. -/
theorem scalar_meet {x y x' y' : Option G} {i j : Fin 2}
    {p : (pointedDatum b g c).T ⊗ (pointedDatum b g c).T ⟶
      (pointedDatum b g c).T ⊗ (pointedDatum b g c).T}
    {f : ((x.map (lineObject b g c)).getD (𝟙_ _)) ⊗ ((y.map (lineObject b g c)).getD (𝟙_ _)) ⟶
      ((x'.map (lineObject b g c)).getD (𝟙_ _)) ⊗ ((y'.map (lineObject b g c)).getD (𝟙_ _))}
    {s : ((x.map (lineObject b g c)).getD (𝟙_ _)).X ⊗ ((y.map (lineObject b g c)).getD (𝟙_ _)).X ⟶
      ((x'.map (lineObject b g c)).getD (𝟙_ _)).X ⊗ ((y'.map (lineObject b g c)).getD (𝟙_ _)).X}
    {a : lineWith (x.map (lineObject b g c)) ⊗ lineWith (y.map (lineObject b g c)) ⟶
      lineWith (x'.map (lineObject b g c)) ⊗ lineWith (y'.map (lineObject b g c))}
    (hs : Represents lax f s)
    (h : a ≫ (addStrand lax (x'.map (lineObject b g c)) ⊗ₘ
        addStrand lax (y'.map (lineObject b g c))) =
      (addStrand lax (x.map (lineObject b g c)) ⊗ₘ addStrand lax (y.map (lineObject b g c))) ≫
        crossing ((pointedDatum b g c).T ◁
            actRightBy ((y.map (lineObject b g c)).getD (𝟙_ _)).bimodule.actRight
              (pointedDatum b g c).psi.hom ≫ ((y.map (lineObject b g c)).getD (𝟙_ _)).tauBar i)
          ((pointedDatum b g c).weightLeft ▷ (pointedDatum b g c).T ≫ p)
          (((y'.map (lineObject b g c)).getD (𝟙_ _)).tau j ≫ (pointedDatum b g c).T ◁
            actRightBy ((y'.map (lineObject b g c)).getD (𝟙_ _)).bimodule.actRight
              (pointedDatum b g c).psi.hom) s) :
    scalar a = scalar f.1 * scalar p * (c ^ 4 * scalar ((lineObject b g c (y.getD 0)).tauBar i) *
      scalar ((lineObject b g c (y'.getD 0)).tau j)) := by
  have e1 : scalar s = scalar f.1 := by
    have h2 : scalar s * 1 = 1 * scalar f.1 := congrArg scalar hs.1
    simpa using h2
  have hψ (X : Cat b g c) :
      scalar (actRightBy X.bimodule.actRight (pointedDatum b g c).psi.hom) = (c : k) := by
    simp [actRightBy, scalar_datum_one, scalar_datum_psi, scalar_actRight]
  have hw : scalar (pointedDatum b g c).weightLeft = (c : k) ^ 2 := by
    simp [weightLeft, actLeftBy, scalar_datum_one, scalar_datum_psi, scalar_datum_actLeft, sq]
  have e := congrArg scalar h
  simp only [scalar_comp, scalar_tensorHom, scalar_addStrand, scalar_crossing,
    scalar_whiskerLeft, scalar_whiskerRight, hψ, hw, e1] at e
  rw [(scalar_tau _ i).2, (scalar_tau _ j).1, deg_strand, deg_strand] at e
  linear_combination e

/-- The label of a positive point: the strand of `123` crosses the line `013` and the strand of
`012` crosses the line `023`, and the weights cancel. -/
theorem scalar_label_pos {x : Fin 4 → Option G} {f : Arrow (Cat b g c)} {a : Arrow (Pointed b)}
    (h : IsPointLabel lax 1 (fun i => (x i).map (lineObject b g c)) f a) :
    scalar a.hom = scalar f.hom.1 * scalar (pointedDatum b g c).alpha *
      (((b.toFun ((x 0).getD 0) g * b.toFun g ((x 3).getD 0))⁻¹ : kˣ) : k) := by
  simp only [IsPointLabel, if_true] at h
  obtain ⟨f₀, s, a₀, rfl, hs, rfl, h1⟩ := h
  have e := scalar_meet hs h1
  rw [scalar_lineObject_tau_zero, scalar_lineObject_tauBar_one] at e
  simp only [Arrow.mk_hom, scalar_comp', (scalar_mergeUnits _ _).2, (scalar_mergeUnits _ _).1]
  rw [e]
  have h1 := (b.toFun ((x 0).getD 0) g).ne_zero
  have h2 := (b.toFun g ((x 3).getD 0)).ne_zero
  have h3 := c.ne_zero
  simp only [Units.val_inv_eq_inv_val, Units.val_mul, Units.val_pow_eq_pow_val]
  field_simp

/-- The label of a negative point: the same strands cross the same lines the other way. -/
theorem scalar_label_neg {x : Fin 4 → Option G} {f : Arrow (Cat b g c)} {a : Arrow (Pointed b)}
    (h : IsPointLabel lax (-1) (fun i => (x i).map (lineObject b g c)) f a) :
    scalar a.hom = scalar f.hom.1 * scalar (pointedDatum b g c).alphaBar *
      (b.toFun ((x 0).getD 0) g * b.toFun g ((x 3).getD 0) : k) := by
  simp only [IsPointLabel, if_neg (show (-1 : ℤˣ) ≠ 1 by decide)] at h
  obtain ⟨f₀, s, a₀, rfl, hs, rfl, h1⟩ := h
  have e := scalar_meet hs h1
  rw [scalar_lineObject_tau_one, scalar_lineObject_tauBar_zero] at e
  simp only [Arrow.mk_hom, scalar_comp', (scalar_mergeUnits _ _).2, (scalar_mergeUnits _ _).1]
  rw [e]
  have h3 := c.ne_zero
  simp only [Units.val_inv_eq_inv_val, Units.val_mul, Units.val_pow_eq_pow_val]
  field_simp

/-- Opposite points with the same strands cancel up to the weight `ψ⁻⁴`, as `α` and `ᾱ` do. -/
theorem scalar_label_cancel {x : Fin 4 → Option G} {f f' : Arrow (Cat b g c)}
    {a a' : Arrow (Pointed b)}
    (h : IsPointLabel lax 1 (fun i => (x i).map (lineObject b g c)) f a)
    (h' : IsPointLabel lax (-1) (fun i => (x i).map (lineObject b g c)) f' a') :
    scalar a.hom * scalar a'.hom = scalar f.hom.1 * scalar f'.hom.1 * ((c ^ 4)⁻¹ : kˣ) := by
  have h1 := (b.toFun ((x 0).getD 0) g).ne_zero
  have h2 := (b.toFun g ((x 3).getD 0)).ne_zero
  have h3 := (b.toFun g g).ne_zero
  have h4 := c.ne_zero
  have h5 : scalar (pointedDatum b g c).alphaBar = ((b.toFun g g * (c ^ 2)⁻¹ : kˣ) : k) := rfl
  rw [scalar_label_pos h, scalar_label_neg h', CrossingCategorySanity.scalar_datum_alpha, h5]
  simp only [Units.val_inv_eq_inv_val, Units.val_mul, Units.val_pow_eq_pow_val]
  field_simp

attribute [local instance] Pointed.fact_prime_seven

/-- Over `ℤ/7`, with `b(1, 1) = 2` and trivial weights, four strands `1` at a positive point with the
identity as coupon have the label `1 = α / 4`. -/
theorem isPointLabel_seven :
    IsPointLabel lax 1 (fun _ => some (lineObject bicharThree 1 1 1))
      (Arrow.mk (𝟙 (lineObject bicharThree 1 1 1 ⊗ lineObject bicharThree 1 1 1)))
      (Arrow.mk (ofScalar 1 rfl : lineWith (some (lineObject bicharThree 1 1 1)) ⊗
        lineWith (some (lineObject bicharThree 1 1 1)) ⟶ _)) :=
  ⟨𝟙 _, 𝟙 _, ofScalar 1 rfl,
    congrArg Arrow.mk ((Category.id_comp _).trans (Category.comp_id (𝟙 _))).symm,
    ⟨hom_ext (by decide), hom_ext (by decide)⟩, rfl, hom_ext (by decide)⟩

/-- The label of a positive point without strands is not `ᾱ`. -/
theorem not_isPointLabel_alphaBar :
    ¬ IsPointLabel lax 1 (fun _ => none) (Arrow.mk (𝟙 (𝟙_ (Cat bicharThree 1 1))))
      (Arrow.mk (pointedDatum bicharThree 1 1).alphaBar) := by
  intro h
  have h1 := congrArg scalar ((Arrow.mk_inj _ _).1 ((isPointLabel_none canonical _ _).1 h))
  revert h1
  decide

/-- A coupon on a strand that is not there has no label. -/
theorem not_isPointLabel_of_missing (a : Arrow (Pointed bicharThree)) :
    ¬ IsPointLabel lax 1 (fun _ => none) (Arrow.mk (𝟙 (lineObject bicharThree 1 1 1))) a := by
  rintro ⟨f, -, -, hf, -⟩
  have h1 : (1 : ZMod 3) = 0 := congrArg (fun f => f.left.X.deg) hf
  revert h1
  decide

end Lines

end FurtherTheorems.GeneralisedOrbifolds
