/-
Lemmas only: the standard tube, a neighbourhood of an annulus between two solid tori.
-/
import Canon.Homfly.AnnulusClosure
import Canon.Homfly.FramedAnnulus.SkeinCount.FourChain
import Canon.Homfly.SkeinPushMap
import Canon.Lemmas.BareCurves.Family

/-!
# The standard tube

The standard tube is a neighbourhood of the annulus `1 ≤ ‖z 0‖ ≤ 2`, `z 1 = z 2 = 0`, in `ℂ³`.  The
annulus has its boundary on two Lagrangian solid tori: the part `‖z 0‖ = 1` with `z 1`, `z 2` real,
and the part `‖z 0‖ = 2` with `z 1`, `z 2` imaginary.  A curve near a covering of the annulus bounds
a closed braid in each of them.

## Main definitions

* `BareCurves.productStructure l ρ`, `BareCurves.IsProductForm c c'`: almost complex structures and
  symplectic forms on open parts of `ℂ³`.
* `BareCurves.tube`: the tube.
* `BareCurves.tubeBrane`: the two solid tori, as a thickened surface.
* `BareCurves.HasBraids u β β'`: the boundary of the curve `u` consists of two closed braids.
* `BareCurves.areaClass σ a`: the classes of area `a`.

This file contains definitions for lemmas only.
-/

open AlgebraicTopology Manifold Set SkeinCount TopologicalSpace
open Homfly hiding thickening
open scoped ComplexConjugate ContDiff

noncomputable section

namespace BareCurves

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The **standard tube** about the annulus `1 ≤ ‖z 0‖ ≤ 2`, `z 1 = z 2 = 0`. -/
def tube : Opens (Fin 3 → ℂ) :=
  ⟨{z | ‖z 0‖ ∈ Ioo (1 / 2) 4 ∧ ‖z 1‖ < 1 ∧ ‖z 2‖ < 1},
    (isOpen_Ioo.preimage (continuous_apply 0).norm).inter
      ((isOpen_lt (continuous_apply 1).norm continuous_const).inter
        (isOpen_lt (continuous_apply 2).norm continuous_const))⟩

/-- The almost complex structures `1 ↦ l i` of the plane; for `l = 1` it is multiplication by
`i`. -/
def stretch (l : ℝ) : ℂ →L[ℝ] ℂ :=
  Complex.reCLM.smulRight (l * Complex.I) - Complex.imCLM.smulRight ((l⁻¹ : ℝ) : ℂ)

section Product

variable {U : Opens (Fin 3 → ℂ)}

/-- The almost complex structure `∂_p ↦ l ∂_θ`, `∂_x ↦ -ρ ∂_y`, where `z 0 = exp (p + i θ)` and
`z k = xₖ - i yₖ`; the number `ρ` depends on `‖z 0‖`. -/
def productStructure (l : ℝ) (ρ : ℝ → ℝ) : EndoField (Fin 3 → ℂ) U := fun z =>
  (ContinuousLinearMap.pi fun j => if j = 0 then z.1 0 • (stretch l).comp ((z.1 0)⁻¹ • .proj 0)
    else (stretch (ρ ‖z.1 0‖)).comp (.proj j) : (Fin 3 → ℂ) →L[ℝ] Fin 3 → ℂ)

/-- The form `c dp ∧ dθ + c' (dy₁ ∧ dx₁ + dy₂ ∧ dx₂)`, where `z 0 = exp (p + i θ)` and
`z k = xₖ - i yₖ`. -/
def IsProductForm (c c' : ℝ) (σ : SymplecticForm 𝓘(ℝ, Fin 3 → ℂ) U) : Prop :=
  0 < c ∧ 0 < c' ∧ ∀ (z : U) (v w : Fin 3 → ℂ), σ.toFun z ![v, w] =
    c * ((conj (v 0) * w 0).im / ‖z.1 0‖ ^ 2) +
      c' * ((conj (v 1) * w 1).im + (conj (v 2) * w 2).im)

end Product

/-- Two rings. -/
def tubeRegion : Set ℂ :=
  {w | ‖w‖ ∈ Ioo (1 / 4) (1 / 2) ∪ Ioo 1 2}

/-- The two solid tori in the tube.  The angle of the ring is the angle of `z 0`, run backwards in
the first torus; the height and the radius are the other coordinates. -/
def tubeBrane (m : thickening tubeRegion) : tube :=
  let w := shadow m.1
  let h := m.1 2 / √(1 + m.1 2 ^ 2)
  ⟨if ‖w‖ < 3 / 4 then ![conj w / ‖w‖, h, (8 * ‖w‖ - 3 : ℝ)]
    else ![2 * w / ‖w‖, -Complex.I * h, -Complex.I * (2 * ‖w‖ - 3 : ℝ)], by
    have hw : w ∈ tubeRegion := interior_subset m.2
    replace hw : ‖w‖ ∈ Ioo (1 / 4) (1 / 2) ∪ Ioo 1 2 := hw
    have hh : |h| < 1 := by
      have h0 : 0 < √(1 + m.1 2 ^ 2) := Real.sqrt_pos.2 (by positivity)
      rw [abs_div, abs_of_pos h0, div_lt_one h0]
      exact Real.lt_sqrt_of_sq_lt (by rw [sq_abs]; linarith)
    have h0 : 0 < ‖w‖ := by rcases hw with h | h <;> linarith [h.1]
    have hd : ‖(‖w‖ : ℂ)‖ = ‖w‖ := by simp
    split_ifs with h1
    · have h2 : ‖w‖ ∈ Ioo (1 / 4) (1 / 2) := hw.resolve_right fun h => by linarith [h.1]
      refine ⟨?_, ?_, ?_⟩
      · simp [h0.ne']
        norm_num
      · simpa using hh
      · exact (Complex.norm_real _).trans_lt (abs_lt.2 ⟨by linarith [h2.1], by linarith [h2.2]⟩)
    · have h2 : ‖w‖ ∈ Ioo 1 2 := hw.resolve_left fun h => by linarith [h.2]
      refine ⟨?_, ?_, ?_⟩
      · simp [h0.ne']
        norm_num
      · simpa using hh
      · refine (norm_mul _ _).trans_lt ?_
        rw [norm_neg, Complex.norm_I, one_mul, Complex.norm_real]
        exact abs_lt.2 ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩

/-- The embeddings of the thickened annulus in the two parts of the thickened surface. -/
def tubePart (k : Fin 2) (p : R3) : R3 :=
  if k = 0 then !₂[p 0 / 4, p 1 / 4, p 2] else p

/-- The curve `u` lies between the two solid tori, all its components have a boundary, and this
consists of the closed braid `β` in the first torus and the closed braid `β'` in the second one. -/
def HasBraids {k : ℕ} (u : BareMap (range tubeBrane)) (β β' : Braid.BraidGroup k) : Prop :=
  (∀ p ∈ (𝓡∂ 2).interior u.carrier, ‖(u.toFun p).1 0‖ ∈ Ioo 1 2) ∧
    (∀ p, (connectedComponent p ∩ (𝓡∂ 2).boundary u.carrier).Nonempty) ∧
    ∃ (D : Fin 2 → ClosedLink Annulus.region) (L : ClosedLink tubeRegion),
      Quot.mk _ (D 0) = Annulus.closureClass β ∧ Quot.mk _ (D 1) = Annulus.closureClass β' ∧
        L.1.points = (pushUnion tubePart fun j => (D j).1).points ∧
        IsBoundaryLink tubeBrane (fun _ => vertical) u.toFun L

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- The classes of smooth bare maps of area `a`. -/
def areaClass {L : Set X} (σ : SymplecticForm 𝓘(ℝ, E) X) (a : ℝ) :
    Set (relativeHomology ℤ (univ : Set X) L (subset_univ L) 2) :=
  {A | ∀ u : BareMap L, ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun → HasClass L u.toFun A → area u σ = a}

end BareCurves
