import Canon.Bridge.Proofs.ShadowStateSum.ShapeValues.Cross
import Canon.Bridge.Proofs.TensorCat.Pivotal
import Canon.Other.Proofs.Lemmas.Category.Pivotal.UnitTrace
import Canon.Other.Proofs.Lemmas.StateSum.PairingContraction

/-!
# Shapes as pairings of vectors on legs

The values of closed shapes are pairings of vectors against nested caps of legs: of two vectors
for a theta, of the two vectors joined along the bar with one on four legs for a letter H.

## Main definitions

* `Canon.ShadowRow.legsThree`, `Canon.ShadowRow.legsFour`: bundles as legs.

## Main results

* `Canon.ShadowRow.endScalar_comp_mirror_three`, `Canon.ShadowRow.endScalar_comp_mirror_four`:
  mirrors pair.
* `Canon.ShadowRow.traceDual_eq_mirror_three`: dual functionals are mirrors of dual vectors.
* `Canon.ShadowRow.mergeEdge_fourIso_inv_legs`, `Canon.ShadowRow.crossLast_eq_swapLast`,
  `Canon.ShadowRow.endScalar_loop`: the values of the other shapes on legs.
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon.ShadowRow

open SlicedTangle TensorCat.Shadow
open TensorCat (negLeg legObj legPairing)
open ChainMail (closeEnds)

universe v u w w' s

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [RibbonCategory C] {κ : Type w} (F : κ → C)

/-- A bundle of three as three legs. -/
def legsThree (x y z : TangleEnd κ) :
    endsObject F [x, y, z] ≅ legObj F x ⊗ (legObj F y ⊗ legObj F z) :=
  threeIso F x y z ≪≫
    eqToIso (by rw [endObject_eq_legObj, endObject_eq_legObj, endObject_eq_legObj])

/-- A bundle of four as four legs. -/
def legsFour (x y z t : TangleEnd κ) :
    endsObject F [x, y, z, t] ≅
      legObj F x ⊗ (legObj F y ⊗ (legObj F z ⊗ legObj F t)) :=
  fourIso F x y z t ≪≫ eqToIso (by
    rw [endObject_eq_legObj, endObject_eq_legObj, endObject_eq_legObj, endObject_eq_legObj])

section Transport

variable {X X' Y Y' Z Z' U U' A A' B B' D D' E E' : C}

omit [RightRigidCategory C] [BraidedCategory C] [RibbonCategory C] in
/-- Equal caps on equal objects pair equally, three nested. -/
theorem pairVectors_tripleCap_eqToHom {cX : X ⊗ X' ⟶ 𝟙_ C} {cY : Y ⊗ Y' ⟶ 𝟙_ C}
    {cZ : Z ⊗ Z' ⟶ 𝟙_ C} {cA : A ⊗ A' ⟶ 𝟙_ C} {cB : B ⊗ B' ⟶ 𝟙_ C} {cD : D ⊗ D' ⟶ 𝟙_ C}
    (h₁ : X = A) (h₁' : X' = A') (h₂ : Y = B) (h₂' : Y' = B') (h₃ : Z = D) (h₃' : Z' = D')
    (e₁ : HEq cX cA) (e₂ : HEq cY cB) (e₃ : HEq cZ cD) (f : 𝟙_ C ⟶ X ⊗ (Y ⊗ Z))
    (g : 𝟙_ C ⟶ Z' ⊗ (Y' ⊗ X')) :
    pairVectors (tripleCap cX cY cZ) f g = pairVectors (tripleCap cA cB cD)
      (f ≫ eqToHom (by rw [h₁, h₂, h₃])) (g ≫ eqToHom (by rw [h₁', h₂', h₃'])) := by
  subst h₁ h₁' h₂ h₂' h₃ h₃'
  obtain rfl := eq_of_heq e₁
  obtain rfl := eq_of_heq e₂
  obtain rfl := eq_of_heq e₃
  simp

omit [RightRigidCategory C] [BraidedCategory C] [RibbonCategory C] in
/-- Equal caps on equal objects pair equally, four nested. -/
theorem pairVectors_quadCap_eqToHom {cX : X ⊗ X' ⟶ 𝟙_ C} {cY : Y ⊗ Y' ⟶ 𝟙_ C}
    {cZ : Z ⊗ Z' ⟶ 𝟙_ C} {cU : U ⊗ U' ⟶ 𝟙_ C} {cA : A ⊗ A' ⟶ 𝟙_ C} {cB : B ⊗ B' ⟶ 𝟙_ C}
    {cD : D ⊗ D' ⟶ 𝟙_ C} {cE : E ⊗ E' ⟶ 𝟙_ C} (h₁ : X = A) (h₁' : X' = A') (h₂ : Y = B)
    (h₂' : Y' = B') (h₃ : Z = D) (h₃' : Z' = D') (h₄ : U = E) (h₄' : U' = E') (e₁ : HEq cX cA)
    (e₂ : HEq cY cB) (e₃ : HEq cZ cD) (e₄ : HEq cU cE) (f : 𝟙_ C ⟶ X ⊗ (Y ⊗ (Z ⊗ U)))
    (g : 𝟙_ C ⟶ U' ⊗ (Z' ⊗ (Y' ⊗ X'))) :
    pairVectors (quadCap cX cY cZ cU) f g = pairVectors (quadCap cA cB cD cE)
      (f ≫ eqToHom (by rw [h₁, h₂, h₃, h₄]))
      (g ≫ eqToHom (by rw [h₁', h₂', h₃', h₄'])) := by
  subst h₁ h₁' h₂ h₂' h₃ h₃' h₄ h₄'
  obtain rfl := eq_of_heq e₁
  obtain rfl := eq_of_heq e₂
  obtain rfl := eq_of_heq e₃
  obtain rfl := eq_of_heq e₄
  simp

end Transport

/-- A vector against the mirror of another is their pairing against three caps of legs. -/
theorem comp_mirror_three_eq_legs (x y z : TangleEnd κ)
    (f : 𝟙_ C ⟶ endsObject F [x, y, z]) (g : 𝟙_ C ⟶ endsObject F [z.flip, y.flip, x.flip]) :
    g ≫ mirrorFunctional (Coupon := NoCoupon κ) F (noCouponMap F) f =
      pairVectors (tripleCap (legPairing twistIso F x) (legPairing twistIso F y)
          (legPairing twistIso F z))
        (f ≫ (legsThree F x y z).hom) (g ≫ (legsThree F z.flip y.flip x.flip).hom) := by
  rw [comp_mirrorFunctional_three, pairVectors_tripleCap_eqToHom (endObject_eq_legObj F x)
    (endObject_eq_legObj F x.flip) (endObject_eq_legObj F y) (endObject_eq_legObj F y.flip)
    (endObject_eq_legObj F z) (endObject_eq_legObj F z.flip) (capMap_eq_legPairing F x)
    (capMap_eq_legPairing F y) (capMap_eq_legPairing F z)]
  simp only [legsThree, Iso.trans_hom, eqToIso.hom, Category.assoc]
  rfl

/-- A vector against the mirror of one on the opposite bundle is their pairing against three caps
of legs. -/
theorem comp_mirror_flip_three_eq_legs (x y z : TangleEnd κ)
    (h : [x, y, z] = dualEnds [z.flip, y.flip, x.flip])
    (f : 𝟙_ C ⟶ endsObject F [x, y, z]) (g : 𝟙_ C ⟶ endsObject F [z.flip, y.flip, x.flip]) :
    f ≫ eqToHom (congrArg (endsObject F) h) ≫
        mirrorFunctional (Coupon := NoCoupon κ) F (noCouponMap F) g =
      pairVectors (tripleCap (legPairing twistIso F x) (legPairing twistIso F y)
          (legPairing twistIso F z))
        (f ≫ (legsThree F x y z).hom) (g ≫ (legsThree F z.flip y.flip x.flip).hom) := by
  rw [← comp_mirror_three_eq_legs, mirrorFunctional_eq_vectorRight,
    mirrorFunctional_eq_vectorLeft]
  refine Eq.trans ?_ (comp_vectorLeft (lineCap F [x, y, z]) f g).symm
  have hR : ∀ {A B : C} (c : A ⊗ B ⟶ 𝟙_ C) (f : 𝟙_ C ⟶ A) (g : 𝟙_ C ⟶ B),
      f ≫ vectorRight c g = pairVectors c f g := by
    intro A B c f g
    simp only [vectorRight, pairVectors, tensorHom_def]
    rw [rightUnitor_inv_naturality_assoc, unitors_inv_equal, Category.assoc]
  obtain ⟨cx, _ | _⟩ := x <;> obtain ⟨cy, _ | _⟩ := y <;> obtain ⟨cz, _ | _⟩ := z <;>
  · refine (congrArg (f ≫ ·) (Category.id_comp _)).trans ?_
    exact hR _ f g

/-- A vector of four against the mirror of another is their pairing against four caps of legs. -/
theorem comp_mirror_four_eq_legs (x y z t : TangleEnd κ)
    (f : 𝟙_ C ⟶ endsObject F [x, y, z, t])
    (g : 𝟙_ C ⟶ endsObject F [t.flip, z.flip, y.flip, x.flip]) :
    g ≫ mirrorFunctional (Coupon := NoCoupon κ) F (noCouponMap F) f =
      pairVectors (quadCap (legPairing twistIso F x) (legPairing twistIso F y)
          (legPairing twistIso F z) (legPairing twistIso F t))
        (f ≫ (legsFour F x y z t).hom)
        (g ≫ (legsFour F t.flip z.flip y.flip x.flip).hom) := by
  have key : ∀ {X X' Y Y' Z Z' U U' : C}
      (c : (X ⊗ (Y ⊗ (Z ⊗ U))) ⊗ (U' ⊗ (Z' ⊗ (Y' ⊗ X'))) ⟶ 𝟙_ C)
      (f : 𝟙_ C ⟶ X ⊗ (Y ⊗ (Z ⊗ (U ⊗ 𝟙_ C)))) (g : 𝟙_ C ⟶ U' ⊗ (Z' ⊗ (Y' ⊗ (X' ⊗ 𝟙_ C)))),
      g ≫ (λ_ _).inv ≫ f ▷ _ ≫ (𝟙 _ ⊗≫
        (𝟙 (X ⊗ (Y ⊗ (Z ⊗ (U ⊗ (U' ⊗ (Z' ⊗ (Y' ⊗ (X' ⊗ 𝟙_ C)))))))) ⊗≫ c)) =
        pairVectors c (f ≫ X ◁ Y ◁ Z ◁ (ρ_ U).hom) (g ≫ U' ◁ Z' ◁ Y' ◁ (ρ_ X').hom) := by
    intro X X' Y Y' Z Z' U U' c f g
    simp only [pairVectors, tensorHom_def]
    calc
      _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ g ≫ f ▷ (U' ⊗ (Z' ⊗ (Y' ⊗ (X' ⊗ 𝟙_ C))))) ⊗≫ c := by monoidal
      _ = _ := by
        rw [whisker_exchange]; monoidal
  have hm : g ≫ mirrorFunctional (Coupon := NoCoupon κ) F (noCouponMap F) f =
      pairVectors (quadCap (capMap F x) (capMap F y) (capMap F z) (capMap F t))
        (f ≫ (fourIso F x y z t).hom) (g ≫ (fourIso F t.flip z.flip y.flip x.flip).hom) := by
    rw [mirrorFunctional, eval_nestedCaps_four]
    refine Eq.trans ?_ (key _ f g)
    dsimp only [tensorListAppendIso, dualEnds, List.map, List.reverse, List.reverseAux,
      endsObject, tensorList, List.cons_append, List.nil_append, Iso.trans_inv, Iso.symm_inv,
      whiskerLeftIso_inv]
    refine congrArg (fun m => g ≫ (λ_ _).inv ≫ f ▷ _ ≫ m) ?_
    repeat first | erw [Iso.trans_inv] | erw [whiskerLeftIso_inv] | erw [Iso.symm_inv]
    monoidal
  rw [hm, pairVectors_quadCap_eqToHom (endObject_eq_legObj F x)
    (endObject_eq_legObj F x.flip) (endObject_eq_legObj F y) (endObject_eq_legObj F y.flip)
    (endObject_eq_legObj F z) (endObject_eq_legObj F z.flip) (endObject_eq_legObj F t)
    (endObject_eq_legObj F t.flip) (capMap_eq_legPairing F x) (capMap_eq_legPairing F y)
    (capMap_eq_legPairing F z) (capMap_eq_legPairing F t)]
  simp only [legsFour, Iso.trans_hom, eqToIso.hom, Category.assoc]
  rfl

/-- The cap that straightens, as the cap of a leg. -/
theorem revCap_eq_legPairing (m : TangleEnd κ) :
    HEq (revCap F m) (legPairing twistIso F m.flip) :=
  (capMap_flip_heq_revCap F m).symm.trans (capMap_eq_legPairing F m.flip)

omit [BraidedCategory C] [RibbonCategory C] [RightRigidCategory C] in
/-- Equal caps on equal objects join equally. -/
theorem mergeEdge_eqToHom {X X' Y Y' M M' N N' P P' Q Q' : C} {c : M ⊗ N ⟶ 𝟙_ C}
    {c' : M' ⊗ N' ⟶ 𝟙_ C} (h₁ : X = X') (h₂ : Y = Y') (h₃ : M = M') (h₃' : N = N')
    (h₄ : P = P') (h₅ : Q = Q') (e : HEq c c') (f : 𝟙_ C ⟶ X ⊗ (Y ⊗ M))
    (g : 𝟙_ C ⟶ N ⊗ (P ⊗ Q)) :
    mergeEdge c f g ≫ eqToHom (by rw [h₁, h₂, h₄, h₅]) =
      mergeEdge c' (f ≫ eqToHom (by rw [h₁, h₂, h₃])) (g ≫ eqToHom (by rw [h₃', h₄, h₅])) := by
  subst h₁ h₂ h₃ h₃' h₄ h₅
  obtain rfl := eq_of_heq e
  simp

/-- The two vectors of a letter H, on legs, joined along the leg of the bar. -/
theorem mergeEdge_fourIso_inv_legs (m a₁ a₂ b₁ b₂ : TangleEnd κ)
    (f : 𝟙_ C ⟶ endsObject F [a₂.flip, a₁.flip, m.flip])
    (g : 𝟙_ C ⟶ endsObject F [m, b₁, b₂]) :
    (mergeEdge (revCap F m) (f ≫ (threeIso F a₂.flip a₁.flip m.flip).hom)
        (g ≫ (threeIso F m b₁ b₂).hom) ≫ (fourIso F a₂.flip a₁.flip b₁ b₂).inv) ≫
          (legsFour F a₂.flip a₁.flip b₁ b₂).hom =
      mergeEdge (legPairing twistIso F m.flip) (f ≫ (legsThree F a₂.flip a₁.flip m.flip).hom)
        (g ≫ ((legsThree F m b₁ b₂).hom ≫
          eqToHom (by obtain ⟨c, _ | _⟩ := m <;> rfl))) := by
  simp only [legsFour, legsThree, Iso.trans_hom, eqToIso.hom, Category.assoc,
    Iso.inv_hom_id_assoc, eqToHom_trans]
  rw [mergeEdge_eqToHom (endObject_eq_legObj F a₂.flip) (endObject_eq_legObj F a₁.flip)
    (endObject_eq_legObj F m.flip)
    (show endObject F m = legObj F (negLeg m.flip) by obtain ⟨c, _ | _⟩ := m <;> rfl)
    (endObject_eq_legObj F b₁) (endObject_eq_legObj F b₂) (revCap_eq_legPairing F m)]
  simp only [Category.assoc]

section Linear

variable {k : Type s} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] (r : κ → k)

omit [RibbonCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- A crossing of the last two legs is their transposition up to the roots of the twists. -/
theorem crossLast_eq_swapLast (hr : ∀ i, r i ≠ 0) (x y z : TangleEnd κ)
    (f : 𝟙_ C ⟶ endsObject F [x, z, y]) :
    (f ≫ crossLast F x y z) ≫ (legsThree F x y z).hom =
      (r x.1 / (r z.1 * r y.1)) •
        TensorCat.swapLast k F r (f ≫ (legsThree F x z y).hom) := by
  have key : ∀ {X Y Z X' Y' Z' : C} (hX : X = X') (hY : Y = Y') (hZ : Z = Z')
      (f : 𝟙_ C ⟶ X ⊗ (Z ⊗ Y)),
      (f ≫ X ◁ (β_ Z Y).hom) ≫ eqToHom (by rw [hX, hY, hZ]) =
        (f ≫ eqToHom (by rw [hX, hY, hZ])) ≫ X' ◁ (β_ Z' Y').hom := by
    intro X Y Z X' Y' Z' hX hY hZ f
    subst hX hY hZ
    simp
  rw [TensorCat.swapLast, smul_smul, show r x.1 / (r z.1 * r y.1) * (r z.1 * r y.1 / r x.1) = 1
    from by have := hr x.1; have := hr y.1; have := hr z.1; field_simp, one_smul]
  simp only [legsThree, crossLast, Iso.trans_hom, eqToIso.hom, Category.assoc,
    Iso.inv_hom_id_assoc]
  simpa only [Category.assoc] using key (endObject_eq_legObj F x) (endObject_eq_legObj F y)
    (endObject_eq_legObj F z) (f ≫ (threeIso F x z y).hom)

omit [RibbonCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- A crossing of the first two legs is their transposition up to the roots of the twists. -/
theorem crossFirst_eq_swapFirst (hr : ∀ i, r i ≠ 0) (x y z : TangleEnd κ)
    (f : 𝟙_ C ⟶ endsObject F [y, x, z]) :
    (f ≫ crossFirst F x y z) ≫ (legsThree F x y z).hom =
      (r z.1 / (r y.1 * r x.1)) •
        TensorCat.swapFirst k F r (f ≫ (legsThree F y x z).hom) := by
  have key : ∀ {X Y Z X' Y' Z' : C} (hX : X = X') (hY : Y = Y') (hZ : Z = Z')
      (f : 𝟙_ C ⟶ Y ⊗ (X ⊗ Z)),
      (f ≫ (α_ Y X Z).inv ≫ (β_ Y X).hom ▷ Z ≫ (α_ X Y Z).hom) ≫
          eqToHom (by rw [hX, hY, hZ]) =
        (f ≫ eqToHom (by rw [hX, hY, hZ])) ≫ (α_ Y' X' Z').inv ≫ (β_ Y' X').hom ▷ Z' ≫
          (α_ X' Y' Z').hom := by
    intro X Y Z X' Y' Z' hX hY hZ f
    subst hX hY hZ
    simp
  rw [TensorCat.swapFirst, smul_smul, show r z.1 / (r y.1 * r x.1) * (r y.1 * r x.1 / r z.1) = 1
    from by have := hr x.1; have := hr y.1; have := hr z.1; field_simp, one_smul]
  simp only [legsThree, crossFirst, Iso.trans_hom, eqToIso.hom, Category.assoc,
    Iso.inv_hom_id_assoc]
  simpa only [Category.assoc] using key (endObject_eq_legObj F x) (endObject_eq_legObj F y)
    (endObject_eq_legObj F z) (f ≫ (threeIso F y x z).hom)

variable [IsFiniteSemisimpleSpherical k C] [TensorCat.IsFusion k C]

/-- **Mirrors pair**: the number of a vector closed by the mirror of another on legs. -/
theorem endScalar_comp_mirror_three (x y z : TangleEnd κ)
    (f : 𝟙_ C ⟶ endsObject F [x, y, z]) (g : 𝟙_ C ⟶ endsObject F [z.flip, y.flip, x.flip]) :
    endScalar k (g ≫ mirrorFunctional (Coupon := NoCoupon κ) F (noCouponMap F) f) =
      pairForm k (tripleCap (legPairing twistIso F x) (legPairing twistIso F y)
          (legPairing twistIso F z))
        (f ≫ (legsThree F x y z).hom) (g ≫ (legsThree F z.flip y.flip x.flip).hom) := by
  rw [pairForm_apply, ← comp_mirror_three_eq_legs, TensorCat.otherEndScalar_eq]

/-- The same with the mirror on the first bundle. -/
theorem endScalar_comp_mirror_flip_three (x y z : TangleEnd κ)
    (h : [x, y, z] = dualEnds [z.flip, y.flip, x.flip])
    (f : 𝟙_ C ⟶ endsObject F [x, y, z]) (g : 𝟙_ C ⟶ endsObject F [z.flip, y.flip, x.flip]) :
    endScalar k (f ≫ eqToHom (congrArg (endsObject F) h) ≫
        mirrorFunctional (Coupon := NoCoupon κ) F (noCouponMap F) g) =
      pairForm k (tripleCap (legPairing twistIso F x) (legPairing twistIso F y)
          (legPairing twistIso F z))
        (f ≫ (legsThree F x y z).hom) (g ≫ (legsThree F z.flip y.flip x.flip).hom) := by
  rw [pairForm_apply, ← comp_mirror_flip_three_eq_legs F x y z h, TensorCat.otherEndScalar_eq]

/-- Four strands: mirrors pair. -/
theorem endScalar_comp_mirror_four (x y z t : TangleEnd κ)
    (f : 𝟙_ C ⟶ endsObject F [x, y, z, t])
    (g : 𝟙_ C ⟶ endsObject F [t.flip, z.flip, y.flip, x.flip]) :
    endScalar k (g ≫ mirrorFunctional (Coupon := NoCoupon κ) F (noCouponMap F) f) =
      pairForm k (quadCap (legPairing twistIso F x) (legPairing twistIso F y)
          (legPairing twistIso F z) (legPairing twistIso F t))
        (f ≫ (legsFour F x y z t).hom)
        (g ≫ (legsFour F t.flip z.flip y.flip x.flip).hom) := by
  rw [pairForm_apply, ← comp_mirror_four_eq_legs, TensorCat.otherEndScalar_eq]

open StateSum in
/-- **A dual functional is the mirror of the dual vector.** -/
theorem traceDual_eq_mirror_three (x y z : TangleEnd κ)
    (h : [x, y, z] = dualEnds [z.flip, y.flip, x.flip]) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι k (𝟙_ C ⟶ endsObject F [x, y, z])) (i : ι)
    (g : 𝟙_ C ⟶ endsObject F [z.flip, y.flip, x.flip])
    (hg : ∀ j, pairForm k (tripleCap (legPairing twistIso F x) (legPairing twistIso F y)
        (legPairing twistIso F z)) (b j ≫ (legsThree F x y z).hom)
          (g ≫ (legsThree F z.flip y.flip x.flip).hom) = if j = i then 1 else 0) :
    traceDual b i = eqToHom (congrArg (endsObject F) h) ≫
        mirrorFunctional (Coupon := NoCoupon κ) F (noCouponMap F) g := by
  refine (eq_pairingDualBasis _ _ b i _ fun j => ?_).symm
  rw [homTracePairing_apply, traceScalar_apply, catTrace_unit,
    endScalar_comp_mirror_flip_three F x y z h, hg]

omit [TensorCat.IsFusion k C] in
/-- The number of a loop is the dimension. -/
theorem endScalar_loop (a : TangleEnd κ) :
    endScalar k (cupMap F a ≫ capMap F a) = qdim k (F a.1) := by
  refine congrArg (endScalar k) (Eq.trans ?_ (pairVector_comp_pairFunctional F a))
  simp [pairVector, pairFunctional]

end Linear

end Canon.ShadowRow
