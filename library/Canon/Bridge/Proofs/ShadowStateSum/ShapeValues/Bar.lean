import Canon.Bridge.Proofs.ShadowStateSum.ShapeValues.Caps
import Canon.Bridge.Proofs.ShadowStateSum.ShapeValues.Theta
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationMoves

/-!
# The value of a letter H

The five minima of a letter H, closed on the two bundles of three by vectors, give the two vectors
joined along the bar, at the functional of the bundle of four. The minimum with left end `a` is
paired with the maximum whose left end is `a.flip`, as in `Canon.SlicedTangle.endPairing`.

## Main definitions

* `Canon.ShadowRow.revCap`: the maximum that straightens a minimum.
* `Canon.ShadowRow.barSlices`: the minima of a letter H.

## Main results

* `Canon.ShadowRow.eval_barSlices_closeEnds`
-/

noncomputable section

open CategoryTheory MonoidalCategory ExactPairing

namespace Canon.ShadowRow

open SlicedTangle TensorCat.Shadow
open ChainMail (closeEnds)

universe v u w w'

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [RibbonCategory C] {κ : Type w} (F : κ → C)

/-- The maximum that straightens the minimum with left end `a`. -/
def revCap (a : TangleEnd κ) : endObject F a.flip ⊗ endObject F a ⟶ 𝟙_ C :=
  @evaluation _ _ _ (endObject F a) (endObject F a.flip) (endPairing F a)

/-- The maximum of `a.flip` is the maximum that straightens the minimum of `a`. -/
theorem capMap_flip_heq_revCap (a : TangleEnd κ) : HEq (capMap F a.flip) (revCap F a) :=
  capMap_flip_eq F a

/-- The straightening at the left. -/
theorem revCap_zigzag_left (a : TangleEnd κ) :
    endObject F a.flip ◁ cupMap F a ⊗≫ revCap F a ▷ endObject F a.flip =
      𝟙 _ ⊗≫ 𝟙 (endObject F a.flip) ⊗≫ 𝟙 _ := by
  let := endPairing F a
  rw [cupMap_eq, revCap, coevaluation_evaluation'']
  monoidal

/-- The straightening at the right. -/
theorem revCap_zigzag_right (a : TangleEnd κ) :
    cupMap F a ▷ endObject F a ⊗≫ endObject F a ◁ revCap F a =
      𝟙 _ ⊗≫ 𝟙 (endObject F a) ⊗≫ 𝟙 _ := by
  let := endPairing F a
  rw [cupMap_eq, revCap, evaluation_coevaluation'']
  monoidal

/-- Two nested minima, as a morphism. -/
def cupTwo (a b : TangleEnd κ) :
    𝟙_ C ⟶ (endObject F a ⊗ endObject F b) ⊗ (endObject F b.flip ⊗ endObject F a.flip) :=
  cupMap F a ⊗≫ (endObject F a ◁ cupMap F b) ▷ endObject F a.flip ⊗≫ 𝟙 _

/-- The maxima that straighten two nested minima. -/
def revCapTwo (a b : TangleEnd κ) :
    (endObject F b.flip ⊗ endObject F a.flip) ⊗ (endObject F a ⊗ endObject F b) ⟶ 𝟙_ C :=
  nestCap (revCap F b) (revCap F a)

/-- The straightening of two at the left. -/
theorem revCapTwo_zigzag_left (a b : TangleEnd κ) :
    (endObject F b.flip ⊗ endObject F a.flip) ◁ cupTwo F a b ⊗≫
        revCapTwo F a b ▷ (endObject F b.flip ⊗ endObject F a.flip) =
      𝟙 _ ⊗≫ 𝟙 (endObject F b.flip ⊗ endObject F a.flip) ⊗≫ 𝟙 _ := by
  let := endPairing F a
  let := endPairing F b
  calc
    _ = (endObject F b.flip ⊗ endObject F a.flip) ◁
          η_ (endObject F a ⊗ endObject F b) (endObject F b.flip ⊗ endObject F a.flip) ≫
        (α_ _ _ _).inv ≫
        ε_ (endObject F a ⊗ endObject F b) (endObject F b.flip ⊗ endObject F a.flip) ▷
          (endObject F b.flip ⊗ endObject F a.flip) := by
      simp only [cupTwo, revCapTwo, nestCap, revCap, cupMap_eq, tensor_coevaluation]
      rw [ExactPairing.tensor_evaluation]
      monoidal
    _ = _ := by rw [coevaluation_evaluation]; monoidal

/-- The straightening of two at the right. -/
theorem revCapTwo_zigzag_right (a b : TangleEnd κ) :
    cupTwo F a b ▷ (endObject F a ⊗ endObject F b) ⊗≫
        (endObject F a ⊗ endObject F b) ◁ revCapTwo F a b =
      𝟙 _ ⊗≫ 𝟙 (endObject F a ⊗ endObject F b) ⊗≫ 𝟙 _ := by
  let := endPairing F a
  let := endPairing F b
  calc
    _ = η_ (endObject F a ⊗ endObject F b) (endObject F b.flip ⊗ endObject F a.flip) ▷
          (endObject F a ⊗ endObject F b) ≫
        (α_ _ _ _).hom ≫
        (endObject F a ⊗ endObject F b) ◁
          ε_ (endObject F a ⊗ endObject F b) (endObject F b.flip ⊗ endObject F a.flip) := by
      simp only [cupTwo, revCapTwo, nestCap, revCap, cupMap_eq, tensor_coevaluation]
      rw [ExactPairing.tensor_evaluation]
      monoidal
    _ = _ := by rw [evaluation_coevaluation]; monoidal

variable {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type w'}

/-- The minima of a letter H, as the staples are put in: the bar, then the two outer and the two
inner ones, each time the right one first. -/
def barSlices (m a₁ a₂ b₁ b₂ : TangleEnd κ) : List (Slice κ Coupon) :=
  [⟨[], .cup m, []⟩, ⟨[m], .cup b₁, [m.flip]⟩, ⟨[m], .cup a₁, [b₁, b₁.flip, m.flip]⟩,
    ⟨[m, a₁, a₁.flip, b₁], .cup b₂, [b₁.flip, m.flip]⟩,
    ⟨[m, a₁], .cup a₂, [a₁.flip, b₁, b₂, b₂.flip, b₁.flip, m.flip]⟩]

variable (G : ∀ ⦃s t : List (TangleEnd κ)⦄, Coupon s t → (endsObject F s ⟶ endsObject F t))

/-- The minima of a letter H, evaluated. -/
theorem eval_barSlices {m a₁ a₂ b₁ b₂ : TangleEnd κ}
    (d : SlicedTangle κ Coupon []
      ([m, a₁, a₂] ++ ([a₂.flip, a₁.flip, b₁, b₂] ++ [b₂.flip, b₁.flip, m.flip])))
    (hd : d.slices = barSlices m a₁ a₂ b₁ b₂) :
    d.eval F G = ((cupMap F m ⊗≫ endObject F m ◁ ((λ_ (𝟙_ C)).inv ≫
        (cupTwo F a₁ a₂ ⊗ₘ cupTwo F b₁ b₂)) ▷ endObject F m.flip ⊗≫
      𝟙 (endObject F m ⊗ (endObject F a₁ ⊗ (endObject F a₂ ⊗ (endObject F a₂.flip ⊗
        (endObject F a₁.flip ⊗ (endObject F b₁ ⊗ (endObject F b₂ ⊗ (endObject F b₂.flip ⊗
          (endObject F b₁.flip ⊗ (endObject F m.flip ⊗ 𝟙_ C)))))))))) :) :
      endsObject F [] ⟶ endsObject F
        ([m, a₁, a₂] ++ ([a₂.flip, a₁.flip, b₁, b₂] ++ [b₂.flip, b₁.flip, m.flip]))) := by
  obtain ⟨slices, hp⟩ := d
  obtain rfl : slices = _ := hd
  simp only [SlicedTangle.eval, barSlices, evalPath, Slice.eval, padEnds, Generator.eval,
    Generator.src, Generator.tgt]
  dsimp only [List.cons_append, List.nil_append, Slice.tgt, Slice.src, Generator.tgt,
    Generator.src, tensorListAppendIso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, endsObject, tensorList, List.append, eqToHom_refl]
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv, cupTwo]
  repeat erw [eqToHom_refl]
  rw [tensorHom_def']
  calc
    _ = cupMap F m ⊗≫ endObject F m ◁ (cupMap F b₁ ⊗≫
          (cupMap F a₁ ▷ ((endObject F b₁ ⊗ 𝟙_ C) ⊗ endObject F b₁.flip) ≫
            (endObject F a₁ ⊗ endObject F a₁.flip) ◁
              ((endObject F b₁ ◁ cupMap F b₂) ▷ endObject F b₁.flip)) ⊗≫
          ((endObject F a₁ ◁ cupMap F a₂) ▷ endObject F a₁.flip) ▷
            ((endObject F b₁ ⊗ (endObject F b₂ ⊗ endObject F b₂.flip)) ⊗ endObject F b₁.flip) ⊗≫
          𝟙 ((endObject F a₁ ⊗ (endObject F a₂ ⊗ endObject F a₂.flip) ⊗ endObject F a₁.flip) ⊗
            ((endObject F b₁ ⊗ (endObject F b₂ ⊗ endObject F b₂.flip)) ⊗ endObject F b₁.flip))) ▷
          endObject F m.flip ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by
      rw [← whisker_exchange]
      monoidal

omit [BraidedCategory C] [RibbonCategory C] in
theorem threeIso_hom (x y z : TangleEnd κ) :
    (threeIso F x y z).hom = endObject F x ◁ endObject F y ◁ (ρ_ (endObject F z)).hom := rfl

omit [BraidedCategory C] [RibbonCategory C] in
theorem fourIso_inv (x y z t : TangleEnd κ) :
    (fourIso F x y z t).inv =
      endObject F x ◁ endObject F y ◁ endObject F z ◁ (ρ_ (endObject F t)).inv := rfl

/-- The cap of nested maxima of a bundle of three. -/
theorem lineCap_three (x y z : TangleEnd κ) :
    lineCap F [x, y, z] = ((threeIso F x y z).hom ⊗ₘ (threeIso F z.flip y.flip x.flip).hom) ≫
      tripleCap (capMap F x) (capMap F y) (capMap F z) := by
  rw [lineCap, eval_nestedCaps_three]
  dsimp only [tensorListAppendIso, endsObject, tensorList, dualEnds, List.map, List.reverse,
    List.reverseAux, List.cons_append, List.nil_append]
  repeat first | erw [Iso.trans_inv] | erw [whiskerLeftIso_inv] | erw [Iso.symm_inv]
  simp only [threeIso_hom, tensorHom_def]
  monoidal

/-- The cap that straightens nested minima of a bundle of three. -/
theorem lineEvaluation_three (x y z : TangleEnd κ) :
    lineEvaluation F (⟨[x, y, z]⟩ : DiagramCategory κ (NoCoupon κ)) =
      ((threeIso F z.flip y.flip x.flip).hom ⊗ₘ (threeIso F x y z).hom) ≫
        tripleCap (revCap F z) (revCap F y) (revCap F x) := by
  have e := lineCap_three F z.flip y.flip x.flip
  have key : ∀ {A A' B B' D D' : C} {cA cA' : A ⊗ A' ⟶ 𝟙_ C} {cB cB' : B ⊗ B' ⟶ 𝟙_ C}
      {cD cD' : D ⊗ D' ⟶ 𝟙_ C}, cA = cA' → cB = cB' → cD = cD' →
        tripleCap cA cB cD = tripleCap cA' cB' cD' := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ hA hB hD; rw [hA, hB, hD]
  obtain ⟨cx, _ | _⟩ := x <;> obtain ⟨cy, _ | _⟩ := y <;> obtain ⟨cz, _ | _⟩ := z <;>
    exact e.trans (congrArg (_ ≫ ·) (key (eq_of_heq (capMap_flip_heq_revCap F _))
      (eq_of_heq (capMap_flip_heq_revCap F _)) (eq_of_heq (capMap_flip_heq_revCap F _))))

/-- The mirror of a vector at the left, by the cap that straightens. -/
theorem mirrorFunctional_flip (x y z : TangleEnd κ)
    (h : [x, y, z] = dualEnds [z.flip, y.flip, x.flip])
    (f : 𝟙_ C ⟶ endsObject F [z.flip, y.flip, x.flip]) :
    eqToHom (congrArg (endsObject F) h) ≫
        mirrorFunctional (Coupon := NoCoupon κ) F (noCouponMap F) f =
      (vectorLeft (lineEvaluation F (⟨[x, y, z]⟩ : DiagramCategory κ (NoCoupon κ))) f :) := by
  obtain ⟨cx, _ | _⟩ := x <;> obtain ⟨cy, _ | _⟩ := y <;> obtain ⟨cz, _ | _⟩ := z <;>
    exact Category.id_comp _

/-- **The value of a letter H**: closed by vectors on its bundles of three and a functional on that
of four, it is the functional at the two vectors joined along the bar. -/
theorem eval_barSlices_closeEnds {m a₁ a₂ b₁ b₂ : TangleEnd κ}
    (d : SlicedTangle κ (NoCoupon κ) []
      ([m, a₁, a₂] ++ ([a₂.flip, a₁.flip, b₁, b₂] ++ [b₂.flip, b₁.flip, m.flip])))
    (hd : d.slices = barSlices m a₁ a₂ b₁ b₂)
    (h : [m, a₁, a₂] = dualEnds [a₂.flip, a₁.flip, m.flip])
    (f : 𝟙_ C ⟶ endsObject F [a₂.flip, a₁.flip, m.flip])
    (g : 𝟙_ C ⟶ endsObject F [m, b₁, b₂])
    (ψ : endsObject F [a₂.flip, a₁.flip, b₁, b₂] ⟶ 𝟙_ C) :
    d.eval F (noCouponMap F) ≫
        closeEnds F (eqToHom (congrArg (endsObject F) h) ≫
            mirrorFunctional (Coupon := NoCoupon κ) F (noCouponMap F) f)
          (closeEnds F ψ (mirrorFunctional (Coupon := NoCoupon κ) F (noCouponMap F) g)) =
      (mergeEdge (revCap F m) (f ≫ (threeIso F a₂.flip a₁.flip m.flip).hom)
          (g ≫ (threeIso F m b₁ b₂).hom) ≫ (fourIso F a₂.flip a₁.flip b₁ b₂).inv) ≫ ψ := by
  have hl : ∀ {A A' B B' : C} (u : A ⟶ A') (v : B ⟶ B') (c : A' ⊗ B' ⟶ 𝟙_ C) (w : 𝟙_ C ⟶ A),
      vectorLeft ((u ⊗ₘ v) ≫ c) w = v ≫ vectorLeft c (w ≫ u) := by
    intro A A' B B' u v c w
    simp only [vectorLeft, tensorHom_def, comp_whiskerRight, Category.assoc]
    rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, whisker_exchange_assoc]
  have hr : ∀ {A A' B B' : C} (u : A ⟶ A') (v : B ⟶ B') (c : A' ⊗ B' ⟶ 𝟙_ C) (w : 𝟙_ C ⟶ B),
      vectorRight ((u ⊗ₘ v) ≫ c) w = u ≫ vectorRight c (w ≫ v) := by
    intro A A' B B' u v c w
    simp only [vectorRight, tensorHom_def', MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, ← whisker_exchange_assoc]
  rw [mirrorFunctional_flip F m a₁ a₂ h f, mirrorFunctional_eq_vectorRight,
    lineEvaluation_three, lineEvaluation_three, eval_barSlices F (noCouponMap F) d hd]
  erw [hl, hr]
  set f' := f ≫ (threeIso F a₂.flip a₁.flip m.flip).hom
  set g' := g ≫ (threeIso F m b₁ b₂).hom
  have e := bar_comp_vectors (cupMap F m) (cupTwo F a₁ a₂) (cupTwo F b₁ b₂) (revCap F m)
    (revCapTwo F a₁ a₂) (revCapTwo F b₁ b₂) (revCap_zigzag_left F m)
    (Eq.trans (by monoidal) ((revCapTwo_zigzag_left F a₁ a₂).trans (by monoidal)))
    (Eq.trans (by monoidal) ((revCapTwo_zigzag_right F b₁ b₂).trans (by monoidal)))
    (f' ≫ (α_ _ _ _).inv) g'
  calc
    _ = (cupMap F m ⊗≫ endObject F m ◁ ((λ_ (𝟙_ C)).inv ≫
          (cupTwo F a₁ a₂ ⊗ₘ cupTwo F b₁ b₂)) ▷ endObject F m.flip ⊗≫
        (vectorLeft (nestCap (revCapTwo F a₁ a₂) (revCap F m)) (f' ≫ (α_ _ _ _).inv) ⊗ₘ
          (((endObject F a₂.flip ⊗ endObject F a₁.flip) ⊗ (endObject F b₁ ⊗ endObject F b₂)) ◁
            vectorRight (nestCap (revCapTwo F b₁ b₂) (revCap F m)) g' ≫
              (ρ_ _).hom)) ⊗≫
          𝟙 ((endObject F a₂.flip ⊗ endObject F a₁.flip) ⊗ (endObject F b₁ ⊗ endObject F b₂))) ⊗≫
        (fourIso F a₂.flip a₁.flip b₁ b₂).inv ≫ ψ := by
      simp only [closeEnds, vectorLeft, vectorRight, tripleCap, nestCap, revCapTwo,
        threeIso_hom, fourIso_inv, f', g']
      erw [tensorHom_def' ψ]
      simp only [tensorHom_def]
      dsimp only [tensorListAppendIso, endsObject, tensorList, List.cons_append, List.nil_append]
      repeat first | erw [Iso.trans_hom] | erw [whiskerLeftIso_hom] | erw [Iso.symm_hom]
      monoidal
    _ = _ := by
      refine (congrArg (· ⊗≫ _) (Eq.trans (by simp only [tensorHom_def]; monoidal) e)).trans ?_
      simp only [mergeEdge, fourIso_inv, tensorHom_def]
      monoidal

end Canon.ShadowRow
