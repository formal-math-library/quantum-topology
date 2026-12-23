/-
The triangle law of the circle.
-/
import Canon.Bordism.BordismBicatCells
import Canon.Lemmas.BordismPresentation.Model.Build
import Canon.Lemmas.BordismPresentation.Model.Hexagon
import Canon.Lemmas.BordismPresentation.Model.AxialRigidity
import Canon.Lemmas.BordismPresentation.Model.RealTriangle

/-!
# The triangle law of the circle

In standard models of the pair of pants and of the disc the real points are the fixed points of
the reflections, and the associator and the unitor classes of the circle keep them.  The common
target of the two sides of the triangle equation is a pair of pants read through a diffeomorphism
of its legs, on which only the class of the cylinder keeps the real points.

## Main results

* `BordismPresentation.Model.triangleLaw_of_isCircleCells`: the triangle law.
* `BordismPresentation.Model.BuildInput.IsCircleInput.triangle`: the law for the built data.
-/

open scoped Manifold ContDiff
open CategoryTheory Bicategory Set
open BordismB BordismB.TwoBordism Oriented Oriented.CobBicat
open Manifold (halfLineCoord halfLineMk)

noncomputable section

namespace BordismPresentation.Model

/-- The real points of the circle. -/
def circleReal : Set circle.carrier :=
  ({w : Circle | (w : ℂ).im = 0} : Set Circle)

/-- A point on the ray from a real centre through a point `w` of the circle is real exactly when
`w` is real. -/
theorem real_radial {z c : ℂ} {r : ℝ} {w : Circle} (e : z = c + (r : ℂ) * (w : ℂ))
    (hc : c.im = 0) (hr : r ≠ 0) : z.im = 0 ↔ (w : ℂ).im = 0 := by
  rw [e, Complex.add_im, hc, zero_add, Complex.im_ofReal_mul, mul_eq_zero, or_iff_right hr]

/-- The radius of a collar is positive. -/
theorem collarRadius_pos (t : ℝ) :
    0 < 1 + Real.arctan t / Real.pi ∧ 0 < 1 - Real.arctan t / Real.pi := by
  have hp := Real.pi_pos
  have h1 : Real.arctan t / Real.pi < 1 := by
    rw [div_lt_one hp]; linarith [Real.arctan_lt_pi_div_two t]
  have h2 : -1 < Real.arctan t / Real.pi := by
    rw [lt_div_iff₀ hp]; linarith [Real.neg_pi_div_two_lt_arctan t]
  constructor <;> linarith

/-- In a standard pair of pants the real points are over those of the three circles. -/
theorem isRealSet_pants {W : BordismB (circle.sum circle) circle} {ι : W.carrier → ℂ}
    (h : IsStandardPants W ι) :
    IsRealSet (endSum circleReal circleReal) circleReal W {p | (ι p).im = 0} where
  inCollar_mem t x := by
    rcases x with x | x
    · exact real_radial (h.2.2.1 (t, x)) (by norm_num)
        (div_pos (collarRadius_pos (t.1 0)).1 (by norm_num)).ne'
    · exact real_radial (h.2.2.2.1 (t, x)) (by norm_num)
        (div_pos (collarRadius_pos (t.1 0)).1 (by norm_num)).ne'
  outCollar_mem t y :=
    real_radial ((h.2.2.2.2 (t, y)).trans (zero_add _).symm) Complex.zero_im
      (collarRadius_pos (t.1 0)).2.ne'

/-- In a standard disc the real points are over those of the circle. -/
theorem isRealSet_disc {W : BordismB (ClosedOrientedManifold.empty 1) circle}
    {κ : W.carrier → ℂ} (h : IsStandardDisc W κ) :
    IsRealSet (∅ : Set (ClosedOrientedManifold.empty 1).carrier) circleReal W
      {p | (κ p).im = 0} where
  inCollar_mem _ x := isEmptyElim x
  outCollar_mem t y :=
    real_radial ((h.2.2 (t, y)).trans (zero_add _).symm) Complex.zero_im
      (collarRadius_pos (t.1 0)).2.ne'

/-- The fixed points of a reflection in a planar model are the real points. -/
theorem fixed_reflection {M N : ClosedOrientedManifold 1} {W : BordismB M N} {ι : W.carrier → ℂ}
    (hι : Function.Injective ι) {σ : W.carrier → W.carrier}
    (hσ : ∀ p, ι (σ p) = starRingEnd ℂ (ι p)) (p : W.carrier) :
    σ p = p ↔ p ∈ {p | (ι p).im = 0} := by
  rw [← hι.eq_iff, hσ, mem_ofPred_eq, Complex.conj_eq_iff_im]

variable {μ : (CobBicat.of circle).sum (CobBicat.of circle) ⟶ CobBicat.of circle}
  {ι : BordismB.carrier μ → ℂ}

/-- Only one class keeps the real points of a pair of pants with a companion in front. -/
theorem eq_of_keeps_pants (hι : IsStandardPants μ ι)
    {S : ((CobBicat.of circle).sum (emptyObj 1)).sum (CobBicat.of circle) ⟶ CobBicat.of circle}
    {RS : Set (BordismB.carrier S)}
    {a b : S ⟶
      homSum (companion (Tight.sumEmpty (CobBicat.of circle))) (𝟙 (CobBicat.of circle)) ≫ μ}
    (ha : Keeps RS (glueSet (sumSet (companionSet (Tight.sumEmpty (CobBicat.of circle))
      (endSum circleReal ∅)) (segmentSet circleReal)) {p | (ι p).im = 0}) a)
    (hb : Keeps RS (glueSet (sumSet (companionSet (Tight.sumEmpty (CobBicat.of circle))
      (endSum circleReal ∅)) (segmentSet circleReal)) {p | (ι p).im = 0}) b) : a = b := by
  let A := CobBicat.of circle
  let φ : Tight ((A.sum (emptyObj 1)).sum A) (A.sum A) :=
    (Tight.sumEmpty A).sum (Tight.refl A)
  have hφ : ∀ x, φ.1 x ∈ endSum circleReal circleReal ↔
      x ∈ endSum (endSum circleReal ∅) circleReal := fun x => by
    rcases x with (x | x) | x
    · rfl
    · exact isEmptyElim x
    · rfl
  have hs : IsRealSet (endSum (endSum circleReal ∅) circleReal) (endSum circleReal circleReal)
      (homSum (companion (Tight.sumEmpty A)) (𝟙 A))
      (sumSet (companionSet (Tight.sumEmpty A) (endSum circleReal ∅)) (segmentSet circleReal)) :=
    (isRealSet_companion _ (sumEmpty_mem circleReal)).sum (isRealSet_segmentSet circleReal)
  have hμ := isRealSet_pants hι
  refine (keeps_comp (keeps_whiskerRight hs (isRealSet_companion φ hφ) hμ
    (keeps_companionSum (endSum circleReal ∅) circleReal (Tight.sumEmpty A) (Tight.refl A)))
    (keeps_inUnit φ hφ hμ)).eq_of_rigid (fun p hp => ?_) ha hb
  exact ofDiffeo_eq_id_of_real (isAxialModel_readIn hι.isAxialModel φ) p fun x hx => (hp x).2 hx

/-- **The triangle law.** The associator and the unitors of cells of the circle satisfy the
triangle equation. -/
theorem triangleLaw_of_isCircleCells {u : emptyObj 1 ⟶ CobBicat.of circle}
    {κ : BordismB.carrier u → ℂ} (hι : IsStandardPants μ ι) (hκ : IsStandardDisc u κ)
    (α : homSum μ (𝟙 (CobBicat.of circle)) ≫ μ ≅ companion (Tight.sumAssoc (CobBicat.of circle)
      (CobBicat.of circle) (CobBicat.of circle)) ≫ homSum (𝟙 (CobBicat.of circle)) μ ≫ μ)
    (l : homSum u (𝟙 (CobBicat.of circle)) ≫ μ ≅ companion (Tight.emptySum (CobBicat.of circle)))
    (r : homSum (𝟙 (CobBicat.of circle)) u ≫ μ ≅ companion (Tight.sumEmpty (CobBicat.of circle)))
    {β : μ ⟶ (BordismBicat 1).symmetric.braiding.bApp (CobBicat.of circle) (CobBicat.of circle) ≫ μ}
    {θ : 𝟙 (CobBicat.of circle) ⟶ 𝟙 (CobBicat.of circle)}
    (h : (BordismBicat.monoidalCells 1).IsCircleCells μ ι κ α.hom l.hom r.hom β θ) :
    Pseudomonoid.TriangleLaw (BordismBicat 1).monoidal.twoUnitors μ u α l r := by
  obtain ⟨-, -, σ, δ, hσ, hδ, ⟨τ, τ', hτ, hX, hZ⟩, ⟨τl, τl', hτl, hXl, hLl⟩,
    ⟨τr, τr', hτr, hXr, hLr⟩, -⟩ := h
  have hμ := isRealSet_pants hι
  have hu := isRealSet_disc hκ
  have hid : IsRealSet circleReal circleReal (BordismB.cylinder circle) (segmentSet circleReal) :=
    isRealSet_segmentSet circleReal
  have fσ := fixed_reflection hι.1.1 hσ
  have fδ := fixed_reflection hκ.1.1 hδ
  refine triangleLaw_of_keeps hμ hu α l r
    (keeps_of_isEquivariant hτ (fixed_sum_cylinder_glue hμ hμ fσ fσ hX)
      (fixed_companion_glue (sumAssoc_mem circleReal circleReal circleReal)
        ((hid.sum hμ).glue hμ)
        (fun f hf => fixed_cylinder_sum_glue hμ hμ fσ fσ hf) hZ))
    (keeps_of_isEquivariant_companion hτl ((hu.sum hid).glue hμ) (emptySum_mem circleReal)
      (fixed_sum_cylinder_glue hu hμ fδ fσ hXl) hLl)
    (keeps_of_isEquivariant_companion hτr ((hid.sum hu).glue hμ) (sumEmpty_mem circleReal)
      (fixed_cylinder_sum_glue hu hμ fδ fσ ?_) hLr)
    fun S RS a b ha hb => eq_of_keeps_pants hι ha hb
  obtain ⟨τ₁, τ₂, ⟨τd, τc, e₁, e₂, f₁, f₂⟩, g₂, g₁', g₂'⟩ := hXr
  exact ⟨τ₁, τ₂, ⟨τc, τd, e₂, e₁, f₂, f₁⟩, g₂, g₁', g₂'⟩

namespace BuildInput.IsCircleInput

variable {I : BuildInput} (hI : I.IsCircleInput)
include hI

/-- The built data satisfy the triangle law. -/
theorem triangle : Pseudomonoid.TriangleLaw (BordismBicat 1).monoidal.twoUnitors I.mul I.unit
    I.assoc I.leftUnit I.rightUnit := by
  obtain ⟨ι, κ, h⟩ := hI.circleCells
  obtain ⟨⟨-, -, W, ι₀, hW, hWW, hιι⟩, ⟨-, -, D, κ₀, hD, hDD, hκκ⟩, -⟩ := id h
  obtain rfl := eq_of_heq hWW
  obtain rfl := eq_of_heq hιι
  obtain rfl := eq_of_heq hDD
  obtain rfl := eq_of_heq hκκ
  exact triangleLaw_of_isCircleCells hW hD I.assoc I.leftUnit I.rightUnit h

end BuildInput.IsCircleInput

end BordismPresentation.Model
