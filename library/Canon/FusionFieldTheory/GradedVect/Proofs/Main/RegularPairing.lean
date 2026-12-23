/-
The squares of the circle at the lift of the regular boundary.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Main.RegularImage
import Canon.FusionFieldTheory.Proofs.Boundary.RegularPairingSquares
import Canon.Lemmas.FusionFieldTheory.Boundary.TranslationInverse

/-!
# The squares of the circle at the lift of the regular boundary

In the models let a map of targets carry a 1-morphism to the regular boundary of `Vec_G^ω` between
invertible 1-morphisms, the image of the source of the unit being the unit of a conjugated reading
with squares of zigzag the identity. Endomorphisms of the boundary of the opposite category have
two-sided inverses, so the halves of a circle at the image of the 1-morphism go to these squares.

## Main results

* `FusionFieldTheory.exists_regularPairingSquares`: **the squares of the circle at the lift.**
-/

open CategoryTheory HigherCat
open TensorCat hiding IsInvertible
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Local (model)
open FusionFieldTheory.Extension (targetMap modelMap toModel)
open FusionFieldTheory.Dualizable FusionFieldTheory.Boundary
open FusionFieldTheory.BicatCoslice (IsStrong homMk)
open scoped CategoryTheory.Bicategory

noncomputable section

namespace FusionFieldTheory

open TensorCat.FinTensorCat (vect)

variable {C C' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {hC : IsSymmetricMonoidalComplete C}
  {hC' : IsSymmetricMonoidalComplete C'}
  {hM : IsSymmetricMonoidalComplete (Functor.curry.obj (model C))}
  {hM' : IsSymmetricMonoidalComplete (Functor.curry.obj (model C'))}
  {k : Type} [Field k] (F : C ⟶ C') (R : TCReading k (LabelBicat hC' oneLabel))
  {G : Type} [Group G] [Finite G] {ω : groupCohomology.mulCocycles₃ G kˣ}
  {E : FinTensorCat.{0, 0, 1} k}

set_option maxHeartbeats 800000 in
/-- **The squares of the circle at the lift of the regular boundary.** With the exports of the
selected cap at the unit which is the image of the source, the halves of a circle at the image of
a lift of the regular boundary are carried, up to strong arrows, to its two squares. -/
theorem exists_regularPairingSquares
    {a a' : LabelBicat hC oneLabel} {f : a ⟶ a'}
    {i : (targetMap hC hC' F oneLabel).obj a ⟶ R.pt (vect k)}
    {j : R.pt (VecG.finTensorCat k ω) ⟶ (targetMap hC hC' F oneLabel).obj a'}
    (hi : IsInvertible i) (hj : IsInvertible j)
    (hf : Nonempty ((targetMap hC hC' F oneLabel).map f ≅
      i ≫ R.one (vectRegular (VecG.finTensorCat k ω)) ≫ j))
    {x : FinTensorCat.{0, 0, 1} k → LabelBicat hM' oneLabel}
    {e : ∀ D, Bicategory.Equivalence ((toModelReading hM' R).pt D) (x D)}
    {o : LabelBicat hM' noLabel} (ux : ∀ D, TensorObj hM' (x D) (x (vect k)) (x D))
    {zu : TripleObj hM' (x (vect k)) (x (vect k)) (x (vect k))} {t : LabelBicat hM' oneLabel}
    {wm : TensorObj hM' (x (VecG.finTensorCat k ω)) (x (VecG.finTensorCat k ω).mop) (x E)}
    {wt : TensorObj hM' (x E) (x (VecG.finTensorCat k ω)) t}
    {wt' : TensorObj hM' (x (VecG.finTensorCat k ω)) (x E) t}
    {zt : TripleObj hM' (x (VecG.finTensorCat k ω)) (x (VecG.finTensorCat k ω).mop)
      (x (VecG.finTensorCat k ω))}
    (hu : TripleObj.Bracketing zu (ux (vect k)) (ux (vect k)) (ux (vect k)) (ux (vect k)))
    (ht : TripleObj.Bracketing zt wm wt wm.swap wt')
    (hv : (labelMap hM' (SegalGamma.unitHom oneLabel)).obj o = x (vect k))
    (hue : (labelMap hM' (SegalGamma.unitHom twoLabel)).obj o = (ux (vect k)).pair)
    (hzu : (labelMap hM' (SegalGamma.unitHom threeLabel)).obj o = zu.triple)
    (hx : ∀ D, (labelMap hM' (gammaToZero 1)).obj (x D) = o ∧
      (labelMap hM' inlLabel).obj (x D) = (ux D).pair ∧
      (labelMap hM' inrLabel).obj (x D) = (ux D).swap.pair)
    {u : x (vect k) ⟶ x (VecG.finTensorCat k ω)}
    (hu₁ : u = ((toModelReading hM' R).conj e).one (vectRegular (VecG.finTensorCat k ω)))
    {v : x (vect k) ⟶ x (VecG.finTensorCat k ω).mop}
    (hv₁ : v = ((toModelReading hM' R).conj e).one (vectRegular (VecG.finTensorCat k ω).mop))
    {c : x (vect k) ⟶ x E} {ev : x E ⟶ x (vect k)} (hev : IsEvaluation wm.swap ev)
    (adj : Bicategory.Adjunction
      ((TensorObj.bendBefore (ux (VecG.finTensorCat k ω)).swap wm.swap ev).obj v) u)
    (β : c ⟶ (TensorObj.tensor (ux (vect k)) wm.swap).obj (v, u))
    (ε : (TensorObj.tensor (ux (vect k)) wm).obj (u, v) ≫ ev ⟶ 𝟙 (x (vect k)))
    (h : homMk (X := (⟨x (VecG.finTensorCat k ω), u⟩ : BicatCoslice (x (vect k))))
        (Y := ⟨t, (TensorObj.tensor (ux (vect k)) wt).obj
          ((TensorObj.tensor (ux (vect k)) wm).obj (u, v), u)⟩)
        ((TensorObj.tensor (ux (VecG.finTensorCat k ω)) wt').obj (𝟙 _, c))
        (bracketedCell hu ht (TensorObj.unitRightIso (ux (vect k)) (ux (VecG.finTensorCat k ω))
          (hx _).2.1 (hx _).2.1 (hx _).1 (hx _).1 hv) β u) ≫
      homMk (Y := ⟨x (VecG.finTensorCat k ω), u⟩)
        (evBesideSelf wt (ux (VecG.finTensorCat k ω)).swap ev)
        (closedCell wt (TensorObj.unitLeftIso (ux (vect k)) (ux (VecG.finTensorCat k ω)).swap
          ((hx _).2.2.trans (congrArg TensorObj.pair (swap_eq_self (ux (vect k)) o hue)))
          (hx _).2.2 (hx _).1 (hx _).1 hv) ε u) =
      𝟙 (⟨x (VecG.finTensorCat k ω), u⟩ : BicatCoslice (x (vect k))))
    {U₀ : ∀ m : SegalGamma, LabelBicat hM m}
    (hU₀ : ∀ {m m' : SegalGamma} (g : m ⟶ m'), (labelMap hM g).obj (U₀ m) = U₀ m')
    (hT : (targetMap hC hM (toModel C) oneLabel).obj a = U₀ oneLabel)
    (hF : (targetMap hM hM' (modelMap F) oneLabel).obj (U₀ oneLabel) = x (vect k))
    {B : gammaLevel (UnderUnits.diagram hU₀) 1}
    (p : ExactPairing (show gammaLevel (UnderUnits.diagram hU₀) 1 from
      (BicatCoslice.map (targetMap hC hM (toModel C) oneLabel) hT).obj ⟨a', f⟩) B)
    {G₀ G₁ G₂ : gammaLevel (UnderUnits.diagram hU₀) 1} (r : G₀ ⟶ G₁) (s : G₁ ⟶ G₂)
    (a₀ : G₀ ≅ MonoidalCategoryStruct.tensorUnit _)
    (n : G₁ ≅ MonoidalCategoryStruct.tensorObj (show gammaLevel (UnderUnits.diagram hU₀) 1 from
      (BicatCoslice.map (targetMap hC hM (toModel C) oneLabel) hT).obj ⟨a', f⟩) B)
    (a₁ : G₂ ≅ MonoidalCategoryStruct.tensorUnit _)
    (hr : r ≫ n.hom = a₀.hom ≫ p.coevaluation')
    (hs : s ≫ a₁.hom =
      n.hom ≫ ((UnderUnits.segalDiagram hU₀).braidIso _ B).hom ≫ p.evaluation') :
    ∃ (k₀ : (BicatCoslice.map (targetMap hM hM' (modelMap F) oneLabel) hF).obj G₀ ⟶
        (⟨x (vect k), 𝟙 _⟩ : BicatCoslice (x (vect k))))
      (k₁ : (BicatCoslice.map (targetMap hM hM' (modelMap F) oneLabel) hF).obj G₁ ⟶
        (⟨x E, (TensorObj.tensor (ux (vect k)) wm.swap).obj (v, u)⟩ : BicatCoslice (x (vect k))))
      (k₂ : (BicatCoslice.map (targetMap hM hM' (modelMap F) oneLabel) hF).obj G₂ ⟶
        (⟨x (vect k), 𝟙 _⟩ : BicatCoslice (x (vect k)))),
      IsStrong k₀ ∧ IsStrong k₁ ∧ IsStrong k₂ ∧
        (BicatCoslice.map (targetMap hM hM' (modelMap F) oneLabel) hF).map r ≫ k₁ =
          k₀ ≫ homMk (X := ⟨x (vect k), 𝟙 _⟩)
            (Y := ⟨x E, (TensorObj.tensor (ux (vect k)) wm.swap).obj (v, u)⟩) c
            ((λ_ c).hom ≫ β) ∧
        (BicatCoslice.map (targetMap hM hM' (modelMap F) oneLabel) hF).map s ≫ k₂ =
          k₁ ≫ homMk (X := ⟨x E, (TensorObj.tensor (ux (vect k)) wm.swap).obj (v, u)⟩)
            (Y := ⟨x (vect k), 𝟙 _⟩) ev
            ((exchangeIso (wm := wm) (swap_eq_self (ux (vect k)) o hue) rfl).hom.app (v, u) ▷ ev ≫
              ε) := by
  have hs' := (hx (vect k)).2.2.trans (congrArg TensorObj.pair (swap_eq_self (ux (vect k)) o hue))
  have himage : ∀ {p : LabelBicat hM oneLabel}
      (hT : (targetMap hC hM (toModel C) oneLabel).obj a = p)
      (hF : (targetMap hM hM' (modelMap F) oneLabel).obj p = x (vect k)),
      Nonempty ((BicatCoslice.map (targetMap hM hM' (modelMap F) oneLabel) hF).obj
          ((BicatCoslice.map (targetMap hC hM (toModel C) oneLabel) hT).obj ⟨a', f⟩) ≅
        ⟨x (VecG.finTensorCat k ω), u⟩) := by
    rintro _ rfl hF
    exact nonempty_regularImage_iso F R hi hj hf e hu₁ (ux _) (ux _).swap
      (TensorObj.unitRightIso (ux _) (ux _) (hx _).2.1 (hx _).2.1 (hx _).1 (hx _).1 hv)
      (TensorObj.unitLeftIso (ux (vect k)) (ux (VecG.finTensorCat k ω)).swap hs' (hx _).2.2
        (hx _).1 (hx _).1 hv) hF
  obtain ⟨κ⟩ := himage hT hF
  refine exists_pairingSquares (modelMap F) hU₀ hv (hx _).1 hue hzu (hx _).2.1 (hx _).2.2
    hu ht (hx _).2.1 hs' (hx _).1 (swap_eq_self (ux (vect k)) o hue) hev adj ?_ β ε h hF p κ r s
    a₀ n a₁ hr hs
  intro s r hs hsr
  exact triangle_comp_eq_id_symm ((toModelReading hM' R).conj e)
    (fun {X Y} t => nonempty_tensor_iso_unit_swap_mop t) (eqToIso hv₁) hs hsr

end FusionFieldTheory
