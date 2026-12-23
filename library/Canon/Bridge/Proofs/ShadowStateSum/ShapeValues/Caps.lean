import Canon.Bridge.Proofs.ShadowStateSum.RowEvaluation
import Canon.Lemmas.TensorCat.Shadow.Contraction
import Canon.Lemmas.TensorCat.Shadow.Symmetry

/-!
# Nested maxima and minima as nested caps

The maximum on a strand is the cap of a leg for the twist of the category, and nested maxima and
minima of a bundle evaluate to nested caps and cups.

## Main results

* `Canon.ShadowRow.capMap_eq_legPairing`.
* `Canon.ShadowRow.eval_nestedCaps_three`, `Canon.ShadowRow.eval_nestedCaps_four`.
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon.ShadowRow

open SlicedTangle RibbonCategory TensorCat.Shadow

universe v u w w'

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [RibbonCategory C] {κ : Type w} (F : κ → C)

/-- The twist of a ribbon category as an automorphism of the identity functor. -/
def twistIso : 𝟭 C ≅ 𝟭 C :=
  NatIso.ofComponents twist fun f => twist_naturality f

omit [BraidedCategory C] [RibbonCategory C] in
/-- The object of an end is that of a leg. -/
theorem endObject_eq_legObj (x : TangleEnd κ) : endObject F x = TensorCat.legObj F x := by
  obtain ⟨c, _ | _⟩ := x <;> rfl

/-- A maximum is the cap of a leg. -/
theorem capMap_eq_legPairing (x : TangleEnd κ) :
    HEq (capMap F x) (TensorCat.legPairing twistIso F x) := by
  obtain ⟨c, _ | _⟩ := x <;> rfl

variable {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type w'}
  (G : ∀ ⦃s t : List (TangleEnd κ)⦄, Coupon s t → (endsObject F s ⟶ endsObject F t))

/-- Nested maxima are the cap of the outer strand round the others. -/
theorem eval_nestedCaps_cons (a : TangleEnd κ) (s : List (TangleEnd κ)) :
    (nestedCaps (Coupon := Coupon) (a :: s)).eval F G =
      eqToHom (congrArg (endsObject F) (show (a :: s) ++ dualEnds (a :: s) =
        [a] ++ ((s ++ dualEnds s) ++ [a.flip]) by simp [dualEnds])) ≫
      padEnds F [a] [a.flip] ((nestedCaps (Coupon := Coupon) s).eval F G) ≫
      (endObject F a ◁ (ρ_ (endObject F a.flip)).hom ≫ capMap F a) := by
  let body : SlicedTangle κ Coupon ([a] ++ ((s ++ dualEnds s) ++ [a.flip])) [a, a.flip] :=
    ⟨(capsWord s).map (Slice.whisker · [a] [a.flip]), by
      simpa using (isPath_capsWord (Coupon := Coupon) s).whisker [a] [a.flip]⟩
  let d : SlicedTangle κ Coupon ((a :: s) ++ dualEnds (a :: s)) [] :=
    (body.copy (by simp [dualEnds]) rfl).comp (ofGenerator (.cap a))
  have hd : nestedCaps (Coupon := Coupon) (a :: s) = d := by
    apply SlicedTangle.ext
    simp [nestedCaps, d, body, capsWord, SlicedTangle.comp, SlicedTangle.copy,
      SlicedTangle.ofGenerator]
  have hb : body.eval F G = padEnds F [a] [a.flip] ((nestedCaps (Coupon := Coupon) s).eval F G) :=
    evalPath_whisker F G [a] [a.flip] (isPath_capsWord s) body.isPath
  rw [hd]
  refine (eval_comp F G _ _).trans ?_
  rw [eval_copy, hb, eqToHom_refl, Category.comp_id, Category.assoc]
  exact congrArg (_ ≫ _ ≫ ·) (eval_ofGenerator F G (.cap a))

/-- Nested maxima of no strand. -/
theorem eval_nestedCaps_nil :
    (nestedCaps (Coupon := Coupon) ([] : List (TangleEnd κ))).eval F G = 𝟙 _ := rfl

/-- Three nested maxima are three nested caps. -/
theorem eval_nestedCaps_three (x y z : TangleEnd κ) :
    (nestedCaps (Coupon := Coupon) [x, y, z]).eval F G =
      ((𝟙 (endObject F x ⊗ (endObject F y ⊗ (endObject F z ⊗ (endObject F z.flip ⊗
          (endObject F y.flip ⊗ (endObject F x.flip ⊗ 𝟙_ C)))))) ⊗≫
        tripleCap (capMap F x) (capMap F y) (capMap F z) :) :
          endsObject F ([x, y, z] ++ dualEnds [x, y, z]) ⟶ 𝟙_ C) := by
  simp only [eval_nestedCaps_cons, eval_nestedCaps_nil, padEnds]
  dsimp only [List.cons_append, List.nil_append, tensorListAppendIso, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, dualEnds, List.map,
    List.reverse, List.reverseAux, List.append, List.reverse_cons, endsObject, tensorList,
    eqToHom_refl]
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv, tripleCap, nestCap]
  repeat erw [eqToHom_refl]
  monoidal

/-- Four nested maxima are four nested caps. -/
theorem eval_nestedCaps_four (x y z t : TangleEnd κ) :
    (nestedCaps (Coupon := Coupon) [x, y, z, t]).eval F G =
      ((𝟙 (endObject F x ⊗ (endObject F y ⊗ (endObject F z ⊗ (endObject F t ⊗
          (endObject F t.flip ⊗ (endObject F z.flip ⊗
            (endObject F y.flip ⊗ (endObject F x.flip ⊗ 𝟙_ C)))))))) ⊗≫
        quadCap (capMap F x) (capMap F y) (capMap F z) (capMap F t) :) :
          endsObject F ([x, y, z, t] ++ dualEnds [x, y, z, t]) ⟶ 𝟙_ C) := by
  simp only [eval_nestedCaps_cons, eval_nestedCaps_nil, padEnds]
  dsimp only [List.cons_append, List.nil_append, tensorListAppendIso, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, dualEnds, List.map,
    List.reverse, List.reverseAux, List.append, List.reverse_cons, endsObject, tensorList,
    eqToHom_refl]
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv, quadCap, nestCap]
  repeat erw [eqToHom_refl]
  monoidal

/-- The unit at the end of a bundle of three taken away. -/
def threeIso (x y z : TangleEnd κ) :
    endsObject F [x, y, z] ≅ endObject F x ⊗ (endObject F y ⊗ endObject F z) :=
  whiskerLeftIso (endObject F x) (whiskerLeftIso (endObject F y) (ρ_ (endObject F z)))

/-- The unit at the end of a bundle of four taken away. -/
def fourIso (x y z t : TangleEnd κ) :
    endsObject F [x, y, z, t] ≅
      endObject F x ⊗ (endObject F y ⊗ (endObject F z ⊗ endObject F t)) :=
  whiskerLeftIso (endObject F x)
    (whiskerLeftIso (endObject F y) (whiskerLeftIso (endObject F z) (ρ_ (endObject F t))))

/-- The mirror of a vector of a bundle of three pairs vectors by three nested caps. -/
theorem comp_mirrorFunctional_three (x y z : TangleEnd κ)
    (f : 𝟙_ C ⟶ endsObject F [x, y, z]) (g : 𝟙_ C ⟶ endsObject F [z.flip, y.flip, x.flip]) :
    g ≫ mirrorFunctional F G f =
      pairVectors (tripleCap (capMap F x) (capMap F y) (capMap F z))
        (f ≫ (threeIso F x y z).hom) (g ≫ (threeIso F z.flip y.flip x.flip).hom) := by
  have key : ∀ {X X' Y Y' Z Z' : C} (c : (X ⊗ (Y ⊗ Z)) ⊗ (Z' ⊗ (Y' ⊗ X')) ⟶ 𝟙_ C)
      (f : 𝟙_ C ⟶ X ⊗ (Y ⊗ (Z ⊗ 𝟙_ C))) (g : 𝟙_ C ⟶ Z' ⊗ (Y' ⊗ (X' ⊗ 𝟙_ C))),
      g ≫ (λ_ _).inv ≫ f ▷ _ ≫ (𝟙 _ ⊗≫
        (𝟙 (X ⊗ (Y ⊗ (Z ⊗ (Z' ⊗ (Y' ⊗ (X' ⊗ 𝟙_ C)))))) ⊗≫ c)) =
        pairVectors c (f ≫ X ◁ Y ◁ (ρ_ Z).hom) (g ≫ Z' ◁ Y' ◁ (ρ_ X').hom) := by
    intro X X' Y Y' Z Z' c f g
    simp only [pairVectors, tensorHom_def]
    calc
      _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ g ≫ f ▷ (Z' ⊗ (Y' ⊗ (X' ⊗ 𝟙_ C)))) ⊗≫ c := by monoidal
      _ = _ := by
        rw [whisker_exchange]; monoidal
  rw [mirrorFunctional, eval_nestedCaps_three]
  refine Eq.trans ?_ (key _ f g)
  dsimp only [tensorListAppendIso, dualEnds, List.map, List.reverse, List.reverseAux, endsObject,
    tensorList, List.cons_append, List.nil_append, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv]
  refine congrArg (fun m => g ≫ (λ_ _).inv ≫ f ▷ _ ≫ m) ?_
  repeat first | erw [Iso.trans_inv] | erw [whiskerLeftIso_inv] | erw [Iso.symm_inv]
  monoidal

end Canon.ShadowRow
