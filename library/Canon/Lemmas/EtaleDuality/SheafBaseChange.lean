import Canon.Lemmas.EtaleDuality.PushComp
import Canon.Lemmas.GeometricCanonicalBasis.BaseChange

/-!
# Base change maps of étale sheaves

A commutative square of schemes has a base change map `g^* f_* F ⟶ f'_* g'^* F` of étale sheaves.

## Main results

* `EtaleDuality.EtaleSheaf.baseChange_trans`: the base change map of two squares on top of each
  other.
-/

universe u

open CategoryTheory AlgebraicGeometry ComparisonTheorems.GeometricCanonicalBasis

noncomputable section

namespace EtaleDuality.EtaleSheaf

variable {κ : Type u} [CommRing κ] {X X' X'' Y Y' Y'' : Scheme.{u}}

section

variable {g' : Y' ⟶ Y} {f : Y ⟶ X} {f' : Y' ⟶ X'} {g : X' ⟶ X} (w : g' ≫ f = f' ≫ g)

/-- The direct images of sheaves along the two sides of a commutative square. -/
def pushSquareIso : push κ g' ⋙ push κ f ≅ push κ f' ⋙ push κ g :=
  pushComp w ≪≫ (pushComp rfl).symm

/-- The base change map `g^* f_* F ⟶ f'_* g'^* F` of a commutative square. -/
def baseChange : push κ f ⋙ pull κ g ⟶ pull κ g' ⋙ push κ f' :=
  mate (pullPushAdj κ g') (pullPushAdj κ g) (pushSquareIso w).hom

end

/-- The inverse image along a composition `k` of `g` and `f` is the composition of the inverse
images. -/
def pullComp {g : Y'' ⟶ Y'} {f : Y' ⟶ Y} {k : Y'' ⟶ Y} (w : g ≫ f = k) :
    pull κ k ≅ pull κ f ⋙ pull κ g :=
  (conjugateIsoEquiv ((pullPushAdj κ f).comp (pullPushAdj κ g)) (pullPushAdj κ k)).symm (pushComp w)

variable {f : Y ⟶ X} {f' : Y' ⟶ X'} {f'' : Y'' ⟶ X''} {g₁' : Y' ⟶ Y} {g₁ : X' ⟶ X}
  {g₂' : Y'' ⟶ Y'} {g₂ : X'' ⟶ X'} {g' : Y'' ⟶ Y} {g : X'' ⟶ X} (h' : g₂' ≫ g₁' = g')
  (h : g₂ ≫ g₁ = g) (w₁ : g₁' ≫ f = f' ≫ g₁) (w₂ : g₂' ≫ f' = f'' ≫ g₂) (w : g' ≫ f = f'' ≫ g)

/-- The isomorphism between the direct images for two squares on top of each other. -/
theorem pushSquareIso_trans (F : EtaleSheaf κ Y'') :
    (pushSquareIso w₁).hom.app ((push κ g₂').obj F) ≫
        (push κ g₁).map ((pushSquareIso w₂).hom.app F) ≫
          (pushComp h).hom.app ((push κ f'').obj F) =
      (push κ f).map ((pushComp h').hom.app F) ≫ (pushSquareIso w).hom.app F := by
  have w₃ : (f'' ≫ g₂) ≫ g₁ = f'' ≫ g := by rw [← h, Category.assoc]
  have w₄ : g₂' ≫ f' ≫ g₁ = f'' ≫ g := by rw [← w, ← h', Category.assoc, w₁]
  have h₁ := pushComp_assoc h' w₁ w w₄ F
  have h₂ := pushComp_assoc w₂ (rfl : f' ≫ g₁ = _) w₃ w₄ F
  have h₃ := pushComp_assoc (rfl : f'' ≫ g₂ = _) h w₃ rfl F
  rw [pushSquareIso, pushSquareIso, Iso.trans_hom, Iso.trans_hom, NatTrans.comp_app,
    NatTrans.comp_app, Functor.map_comp]
  exact comp_inv_comp_comp_inv_comp
    (b := (pushComp (rfl : f' ≫ g₁ = _)).app ((push κ g₂').obj F))
    (d := (push κ g₁).mapIso ((pushComp (rfl : f'' ≫ g₂ = _)).app F))
    (z := (pushComp (rfl : f'' ≫ g = _)).app F) h₁.symm h₂.symm h₃.symm

/-- The base change map of two squares on top of each other. -/
theorem baseChange_trans (F : EtaleSheaf κ Y) :
    (baseChange w).app F ≫ (push κ f'').map ((pullComp h').hom.app F) =
      (pullComp h).hom.app ((push κ f).obj F) ≫
        (pull κ g₂).map ((baseChange w₁).app F) ≫ (baseChange w₂).app ((pull κ g₁').obj F) :=
  mate_trans _ _ _ _ _ _ (pushSquareIso_trans h' h w₁ w₂ w) F

end EtaleDuality.EtaleSheaf
