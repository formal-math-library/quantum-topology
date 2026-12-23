import Canon.Lemmas.EtaleDuality.PushComp
import Canon.Lemmas.GeometricCanonicalBasis.BaseChange

/-!
# Base change maps

A commutative square of schemes has a base change map `g^* f_* K ⟶ f'_* g'^* K`. We relate the base
change map of a square that is composed of two squares to the base change maps of these squares.

## Main definitions

* `EtaleComplex.baseChange`: the base change map.

## Main results

* `EtaleComplex.baseChange_comp`: the base change map of two squares next to each other.
* `EtaleComplex.baseChange_trans`: the base change map of two squares on top of each other.
-/

universe u

open CategoryTheory AlgebraicGeometry ComparisonTheorems.GeometricCanonicalBasis

noncomputable section

attribute [local instance] EtaleDuality.hasDerivedCategory

namespace EtaleDuality

namespace EtaleComplex

variable {κ : Type u} [CommRing κ] {X Y Z W X' Y' Z' X'' Y'' : Scheme.{u}}

/-- The direct images along the two sides of a commutative square. -/
def pushSquareIso {g' : Y' ⟶ Y} {f : Y ⟶ X} {f' : Y' ⟶ X'} {g : X' ⟶ X}
    (w : g' ≫ f = f' ≫ g) : push κ g' ⋙ push κ f ≅ push κ f' ⋙ push κ g :=
  pushComp w ≪≫ (pushComp rfl).symm

/-- The base change map `g^* f_* K ⟶ f'_* g'^* K` of a commutative square. -/
def baseChange {g' : Y' ⟶ Y} {f : Y ⟶ X} {f' : Y' ⟶ X'} {g : X' ⟶ X}
    (w : g' ≫ f = f' ≫ g) : push κ f ⋙ pull κ g ⟶ pull κ g' ⋙ push κ f' :=
  mate (pullPushAdj κ g') (pullPushAdj κ g) (pushSquareIso w).hom

/-- The base change map is the mate of the isomorphism between the two direct images. -/
theorem baseChange_eq {g' : Y' ⟶ Y} {f : Y ⟶ X} {f' : Y' ⟶ X'} {g : X' ⟶ X}
    (w : g' ≫ f = f' ≫ g) :
    baseChange w = mate (pullPushAdj κ g') (pullPushAdj κ g) (pushSquareIso w).hom :=
  rfl

section Comp

variable {f₁ : Z ⟶ Y} {f₂ : Y ⟶ X} {f : Z ⟶ X} {f₁' : Z' ⟶ Y'} {f₂' : Y' ⟶ X'} {f' : Z' ⟶ X'}
  {g'' : Z' ⟶ Z} {g' : Y' ⟶ Y} {g : X' ⟶ X} (h : f₁ ≫ f₂ = f) (h' : f₁' ≫ f₂' = f')
  (w₁ : g'' ≫ f₁ = f₁' ≫ g') (w₂ : g' ≫ f₂ = f₂' ≫ g) (w : g'' ≫ f = f' ≫ g)

/-- The isomorphism between the direct images for two squares next to each other. -/
theorem pushSquareIso_comp (K : EtaleComplex κ Z') :
    (push κ f₂).map ((pushSquareIso w₁).hom.app K) ≫
        (pushSquareIso w₂).hom.app ((push κ f₁').obj K) ≫
          (push κ g).map ((pushComp h').hom.app K) =
      (pushComp h).hom.app ((push κ g'').obj K) ≫
        (pushSquareIso w).hom.app K := by
  have w₃ : (f₁' ≫ g') ≫ f₂ = f' ≫ g := by rw [← w₁, ← w, Category.assoc, h]
  have w₄ : f₁' ≫ f₂' ≫ g = f' ≫ g := by rw [← h', Category.assoc]
  have h₁ := pushComp_assoc w₁ h w₃ w K
  have h₂ := pushComp_assoc rfl w₂ w₃ w₄ K
  have h₃ := pushComp_assoc h' (rfl : f₂' ≫ g = _) rfl w₄ K
  rw [pushSquareIso, Iso.trans_hom, NatTrans.comp_app, Functor.map_comp]
  exact comp_inv_comp_comp_inv_comp
    (b := (push κ f₂).mapIso ((pushComp (rfl : f₁' ≫ g' = _)).app K))
    (d := (pushComp (rfl : f₂' ≫ g = _)).app ((push κ f₁').obj K))
    (z := (pushComp (rfl : f' ≫ g = _)).app K) h₁ h₂ h₃

/-- The base change map of two squares next to each other. -/
theorem baseChange_comp (K : EtaleComplex κ Z) :
    (pull κ g).map ((pushComp h).hom.app K) ≫ (baseChange w).app K =
      (baseChange w₂).app ((push κ f₁).obj K) ≫
        (push κ f₂').map ((baseChange w₁).app K) ≫
          (pushComp h').hom.app ((pull κ g'').obj K) := by
  rw [baseChange_eq, baseChange_eq, baseChange_eq]
  exact mate_comp _ _ _ (pushSquareIso_comp h h' w₁ w₂ w) K

include h h' in
/-- The base change map of two squares next to each other is invertible if and only if the one of
the second square is, provided that the one of the first square is. -/
theorem isIso_baseChange_comp_iff (K : EtaleComplex κ Z) [IsIso ((baseChange w₁).app K)] :
    IsIso ((baseChange w).app K) ↔ IsIso ((baseChange w₂).app ((push κ f₁).obj K)) := by
  have := baseChange_comp h h' w₁ w₂ w K
  rw [← isIso_comp_left_iff ((pull κ g).map ((pushComp h).hom.app K)), this,
    isIso_comp_right_iff]

end Comp

section Trans

variable {f : Y ⟶ X} {f' : Y' ⟶ X'} {f'' : Y'' ⟶ X''} {g₁' : Y' ⟶ Y} {g₁ : X' ⟶ X}
  {g₂' : Y'' ⟶ Y'} {g₂ : X'' ⟶ X'} {g' : Y'' ⟶ Y} {g : X'' ⟶ X} (h' : g₂' ≫ g₁' = g')
  (h : g₂ ≫ g₁ = g) (w₁ : g₁' ≫ f = f' ≫ g₁) (w₂ : g₂' ≫ f' = f'' ≫ g₂) (w : g' ≫ f = f'' ≫ g)

/-- The isomorphism between the direct images for two squares on top of each other. -/
theorem pushSquareIso_trans (K : EtaleComplex κ Y'') :
    (pushSquareIso w₁).hom.app ((push κ g₂').obj K) ≫
        (push κ g₁).map ((pushSquareIso w₂).hom.app K) ≫
          (pushComp h).hom.app ((push κ f'').obj K) =
      (push κ f).map ((pushComp h').hom.app K) ≫
        (pushSquareIso w).hom.app K := by
  have w₃ : (f'' ≫ g₂) ≫ g₁ = f'' ≫ g := by rw [← h, Category.assoc]
  have w₄ : g₂' ≫ f' ≫ g₁ = f'' ≫ g := by rw [← w, ← h', Category.assoc, w₁]
  have h₁ := pushComp_assoc h' w₁ w w₄ K
  have h₂ := pushComp_assoc w₂ (rfl : f' ≫ g₁ = _) w₃ w₄ K
  have h₃ := pushComp_assoc (rfl : f'' ≫ g₂ = _) h w₃ rfl K
  rw [pushSquareIso, pushSquareIso, Iso.trans_hom, Iso.trans_hom, NatTrans.comp_app,
    NatTrans.comp_app, Functor.map_comp]
  exact comp_inv_comp_comp_inv_comp
    (b := (pushComp (rfl : f' ≫ g₁ = _)).app ((push κ g₂').obj K))
    (d := (push κ g₁).mapIso ((pushComp (rfl : f'' ≫ g₂ = _)).app K))
    (z := (pushComp (rfl : f'' ≫ g = _)).app K) h₁.symm h₂.symm h₃.symm

/-- The inverse image along a composition `k` of `g` and `f` is the composition of the inverse
images. -/
def pullComp {g : Z ⟶ Y} {f : Y ⟶ X} {k : Z ⟶ X} (w : g ≫ f = k) :
    pull κ k ≅ pull κ f ⋙ pull κ g :=
  (conjugateIsoEquiv ((pullPushAdj κ f).comp (pullPushAdj κ g))
    (pullPushAdj κ k)).symm (pushComp w)

/-- The isomorphism of the inverse images is conjugate to the one of the direct images. -/
theorem pullComp_hom {g : Z ⟶ Y} {f : Y ⟶ X} {k : Z ⟶ X} (w : g ≫ f = k) :
    (pullComp (κ := κ) w).hom = (conjugateEquiv ((pullPushAdj κ f).comp
      (pullPushAdj κ g)) (pullPushAdj κ k)).symm
        (pushComp w).hom :=
  rfl

/-- The base change map of two squares on top of each other. -/
theorem baseChange_trans (K : EtaleComplex κ Y) :
    (baseChange w).app K ≫ (push κ f'').map ((pullComp h').hom.app K) =
      (pullComp h).hom.app ((push κ f).obj K) ≫
        (pull κ g₂).map ((baseChange w₁).app K) ≫
          (baseChange w₂).app ((pull κ g₁').obj K) := by
  rw [baseChange_eq, baseChange_eq, baseChange_eq, pullComp_hom, pullComp_hom]
  exact mate_trans _ _ _ _ _ _ (pushSquareIso_trans h' h w₁ w₂ w) K

include h h' in
/-- The base change map of two squares on top of each other is invertible if and only if the inverse
image of the one of the first square is, provided that the one of the second square is. -/
theorem isIso_baseChange_trans_iff (K : EtaleComplex κ Y)
    [IsIso ((baseChange w₂).app ((pull κ g₁').obj K))] :
    IsIso ((baseChange w).app K) ↔ IsIso ((pull κ g₂).map ((baseChange w₁).app K)) := by
  have := baseChange_trans h' h w₁ w₂ w K
  rw [← isIso_comp_right_iff _ ((push κ f'').map ((pullComp h').hom.app K)), this,
    isIso_comp_left_iff, isIso_comp_right_iff]

end Trans

end EtaleComplex

end EtaleDuality
