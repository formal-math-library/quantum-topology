/-
The Modularity laws hold for good data of the circle.
-/
import Canon.Lemmas.BordismPresentation.Signature.Model.Proofs.BubbleAnomaly
import Canon.Lemmas.BordismPresentation.Signature.Model.Proofs.RibbonClasses
import Canon.Lemmas.BordismPresentation.Signature.Model.TorusComposite

/-!
# Modularity

The bubble with the twist on one leg and the inverse twist on the other meets in a torus, on
which the class of one map to the circle comes from both sides, the change by the two twists
being zero.  So it has weight zero, as `μ†` followed by `μ` has, and the two, having one class of
bordisms, are equal.

## Main results

* `BordismPresentation.Signature.IsGoodData.hasZeroSignature_bubble`.
* `BordismPresentation.Signature.IsGoodData.modularityLaw`: both equations.
-/

open CategoryTheory Bicategory Bordism BordismB BordismB.CSig
open AlgebraicTopology
open scoped Manifold ContDiff
open BordismPresentation.Model BordismPresentation.SignatureLayer
open Oriented Oriented.CobBicat

noncomputable section

namespace BordismPresentation.Signature

open BordismB.TwoBordism (Class)

variable {B : ComponentwiseSignatureBordismBicategory} {D : ModularObjectData B.toSymMonBicat}
  {I : BuildInput} {hx : (B.obj D.obj).manifold = circleObj}
  {em : B.cells.bord (B.cells.obj_tensor_eq hx hx) hx D.mul ≅ I.data.mul}
  {ec : B.cells.bord hx (B.cells.obj_tensor_eq hx hx) D.comul ≅ I.data.comul}
  {eu : B.cells.bord B.cells.obj_unit_eq hx D.unit ≅ I.data.unit}
  {ee : B.cells.bord hx B.cells.obj_unit_eq D.counit ≅ I.data.counit}

/-- **A bubble with opposite turns on its legs has weight zero.** -/
theorem IsGoodData.hasZeroSignature_bubble (hD : IsGoodData D) (hI : I.IsCircleInput)
    (hF : ForwardsData B.cells D I hx em ec eu ee) (hc : AreDiffeoComparisons D I hx em ec eu ee)
    (hdet : ∀ a b : B.toSymMonBicat.carrier, WeightsDetermine (B.obj a) (B.obj b))
    (hgood : HasGoodStructureCells B) {G : ℝ → ℝ} (hG : Continuous G) {ρ : ℝ} (hρ : 1 / 12 ≤ ρ)
    (hG₀ : ∀ r ≤ ρ, G r = 0) (hG₁ : ∀ r, legRadius 1 ≤ r → G r = 1) {i j : ℤ} (hij : i + j = 0)
    {px py : CollarDiffeo (BordismB.cylinder circle) (BordismB.cylinder circle)}
    (hpx : ∀ (u : Set.Icc (0 : ℝ) 1) (w : Circle),
      px ((cylinderDiffeomorph circle).symm (u, w)) =
        (cylinderDiffeomorph circle).symm
          (u, Circle.exp (2 * Real.pi * i * G (legRadius u)) * w))
    (hpy : ∀ (u : Set.Icc (0 : ℝ) 1) (w : Circle),
      py ((cylinderDiffeomorph circle).symm (u, w)) =
        (cylinderDiffeomorph circle).symm
          (u, Circle.exp (2 * Real.pi * j * G (legRadius u)) * w))
    {x y : 𝟙 D.obj ⟶ 𝟙 D.obj} (hxz : IsGoodZero (B := B) x) (hyz : IsGoodZero (B := B) y)
    (hxf : B.cells.Forwards hx hx (B.cells.idIso hx) (B.cells.idIso hx) x (Class.ofDiffeo px))
    (hyf : B.cells.Forwards hx hx (B.cells.idIso hx) (B.cells.idIso hx) y (Class.ofDiffeo py)) :
    (B.hom₂ (D.bubble x y)).HasZeroSignature := by
  obtain ⟨⟨φm, hm⟩, ⟨φc, hcc⟩, -⟩ := hc
  obtain ⟨T⟩ := hD.nonempty_homeomorph_torus hI φm φc
  obtain ⟨q, q', a, hqq, ha, hval, hX, hY⟩ :=
    exists_bubble_sides hF hI hm hcc hG hρ hG₀ hG₁ hpx hpy hxf hyf
  have hqq' : circleClass q' = circleClass q := by
    rw [hqq, hij]
    simp
  rw [bubble_eq_comp]
  refine hasZeroSignature_comp_of_torus hD.epsilonDagger.1
    (hD.isGoodZero_bubbleTail hdet hgood hxz hyz).1 T hqq'.symm ha ?_ hX hY
  intro σ hσ hσ0 C hC
  rw [hqq']
  exact hval hσ hσ0 hC

/-- **The Modularity laws hold** for good data forwarded to an input of the circle, where
weights determine and the structure cells are good. -/
theorem IsGoodData.modularityLaw (hD : IsGoodData D) (hI : I.IsCircleInput)
    (hF : ForwardsData B.cells D I hx em ec eu ee) (hc : AreDiffeoComparisons D I hx em ec eu ee)
    (hdet : ∀ a b : B.toSymMonBicat.carrier, WeightsDetermine (B.obj a) (B.obj b))
    (hgood : HasGoodStructureCells B) : D.ModularityLaw := by
  obtain ⟨G, ρ, P, Q, hG, hρ, hG₀, hG₁, hP, hQ, hPu, hQu⟩ := exists_twist_profile hI
  have hw : ∀ {b : 𝟙 D.obj ⟶ 𝟙 D.obj}, SameBordismClass (B := B) b (D.muDagger ≫ D.mu) →
      (B.hom₂ b).HasZeroSignature → b = D.muDagger ≫ D.mu := fun h hz =>
    h.eq (hdet _ _) hz hD.hasZeroSignature_muDagger_comp_mu
  obtain ⟨hL, hR⟩ := hF.bordismClass_modularity hI
  exact ⟨hw hL (hD.hasZeroSignature_bubble hI hF hc hdet hgood hG hρ hG₀ hG₁
      (by norm_num) hPu hQu hD.twist.1 hD.twist.2 (hP ▸ hF.twist) (hQ ▸ hF.twist.inv)),
    hw hR (hD.hasZeroSignature_bubble hI hF hc hdet hgood hG hρ hG₀ hG₁
      (by norm_num) hQu hPu hD.twist.2 hD.twist.1 (hQ ▸ hF.twist.inv) (hP ▸ hF.twist))⟩

end BordismPresentation.Signature
