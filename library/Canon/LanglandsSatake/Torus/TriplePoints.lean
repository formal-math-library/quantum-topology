import Canon.LanglandsSatake.Torus.TripleQuotient
import Canon.LanglandsSatake.Torus.TwistedPoints

/-!
# The bracketings of the threefold convolution Grassmannian of a torus

The rational points of `LT ×^{L⁺T} LT ×^{L⁺T} Gr_T` map to those of the twofold product in four
ways, which give the two bracketings of a triple convolution.

## Main definitions

* `LanglandsSatake.Torus.TriplePoints.convolutionMap`: the threefold convolution map.
-/

noncomputable section

universe u

open AlgebraicGeometry LanglandsStatement

namespace LanglandsSatake.Torus

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M]

namespace TriplePoints

/-- The map `(g₁, g₂, z) ↦ (g₁ g₂, z)`: the outer product in the bracketing `(· ⋆ ·) ⋆ ·`. -/
def leftOuter : TriplePoints k M → TwistedPoints k M :=
  Quotient.lift (fun p => TwistedPoints.mk (p.1 * p.2.1) p.2.2) fun p q h => by
    obtain ⟨h₁, -, h₂, hh₂, e₁, e₂, e₃⟩ := h
    have he : q.1 * q.2.1 = p.1 * p.2.1 * h₂ := by
      rw [e₁, e₂]
      simp [mul_assoc]
    rw [he, e₃, TwistedPoints.mk_mul_arc hh₂, translate_translate, mul_inv_cancel,
      translate_of_mem (one_mem _)]

/-- The map `(g₁, g₂, z) ↦ (g₁, g₂ L⁺T)`: the inner product in the bracketing
`(· ⋆ ·) ⋆ ·`. -/
def leftInner : TriplePoints k M → TwistedPoints k M :=
  Quotient.lift (fun p => TwistedPoints.mk p.1 (loopClass p.2.1)) fun p q h => by
    obtain ⟨h₁, hh₁, h₂, hh₂, e₁, e₂, -⟩ := h
    refine TwistedPoints.ext ?_ ?_
    · change loopClass p.1 = loopClass q.1
      rw [e₁, loopClass_mul_of_mem hh₁]
    · change loopClass p.2.1 = loopClass q.2.1
      rw [e₂, mul_assoc, mul_comm, mul_assoc, loopClass_mul_of_mem (mul_mem hh₂ (inv_mem hh₁))]

/-- The map `(g₁, g₂, z) ↦ (g₁, g₂ z)`: the outer product in the bracketing `· ⋆ (· ⋆ ·)`. -/
def rightOuter : TriplePoints k M → TwistedPoints k M :=
  Quotient.lift (fun p => TwistedPoints.mk p.1 (translate p.2.1 p.2.2)) fun p q h => by
    obtain ⟨h₁, hh₁, h₂, -, e₁, e₂, e₃⟩ := h
    rw [e₁, e₂, e₃, translate_translate, mul_inv_cancel_right, TwistedPoints.mk_mul_arc hh₁,
      translate_translate, mul_inv_cancel_left]

/-- The map `(g₁, g₂, z) ↦ (g₂, z)`: the inner product in the bracketing `· ⋆ (· ⋆ ·)`.  It is
well defined as the arcs fix every point. -/
def rightInner : TriplePoints k M → TwistedPoints k M :=
  Quotient.lift (fun p => TwistedPoints.mk p.2.1 p.2.2) fun p q h => by
    obtain ⟨h₁, hh₁, h₂, hh₂, -, e₂, e₃⟩ := h
    refine TwistedPoints.ext ?_ ?_
    · change loopClass p.2.1 = loopClass q.2.1
      rw [e₂, mul_assoc, mul_comm, mul_assoc, loopClass_mul_of_mem (mul_mem hh₂ (inv_mem hh₁))]
    · change p.2.2 = q.2.2
      rw [e₃, translate_of_mem (inv_mem hh₂)]

/-- The threefold convolution map `(g₁, g₂, z) ↦ g₁ g₂ z`. -/
def convolutionMap (t : TriplePoints k M) : TorusGrassmannianPoints k M :=
  TwistedPoints.convolutionMap (leftOuter t)

/-- The first coordinate `g₁ L⁺T`. -/
def first (t : TriplePoints k M) : TorusGrassmannianPoints k M :=
  TwistedPoints.basePoint (leftInner t)

/-- The second coordinate `g₂ L⁺T`. -/
def second (t : TriplePoints k M) : TorusGrassmannianPoints k M :=
  TwistedPoints.fibrePoint (leftInner t)

/-- The third coordinate `z`. -/
def third (t : TriplePoints k M) : TorusGrassmannianPoints k M :=
  TwistedPoints.fibrePoint (leftOuter t)

theorem basePoint_leftOuter (t : TriplePoints k M) :
    TwistedPoints.basePoint (leftOuter t) = TwistedPoints.convolutionMap (leftInner t) :=
  Quotient.inductionOn t fun p => (translate_eq_add p.1 (loopClass p.2.1)).symm

theorem basePoint_rightOuter (t : TriplePoints k M) :
    TwistedPoints.basePoint (rightOuter t) = first t :=
  Quotient.inductionOn t fun _ => rfl

theorem basePoint_rightInner (t : TriplePoints k M) :
    TwistedPoints.basePoint (rightInner t) = second t :=
  Quotient.inductionOn t fun _ => rfl

theorem fibrePoint_rightInner (t : TriplePoints k M) :
    TwistedPoints.fibrePoint (rightInner t) = third t :=
  Quotient.inductionOn t fun _ => rfl

theorem fibrePoint_rightOuter (t : TriplePoints k M) :
    TwistedPoints.fibrePoint (rightOuter t) =
      TwistedPoints.convolutionMap (rightInner t) :=
  Quotient.inductionOn t fun _ => rfl

theorem convolutionMap_rightOuter (t : TriplePoints k M) :
    TwistedPoints.convolutionMap (rightOuter t) = convolutionMap t :=
  Quotient.inductionOn t fun p => translate_translate p.1 p.2.1 p.2.2

/-- The threefold convolution map is the sum of the three coordinates. -/
theorem convolutionMap_eq (t : TriplePoints k M) :
    convolutionMap t = first t + second t + third t := by
  rw [convolutionMap, TwistedPoints.convolutionMap_eq, basePoint_leftOuter,
    TwistedPoints.convolutionMap_eq]
  rfl

/-- The point with three given coordinates. -/
def ofTriple (a b c : TorusGrassmannianPoints k M) : TriplePoints k M :=
  Quotient.liftOn₂' (Additive.toMul a) (Additive.toMul b) (fun g₁ g₂ => mk g₁ g₂ c)
    fun g₁ g₂ g₁' g₂' h h' => by
      have hh₁ : g₁⁻¹ * g₁' ∈ arcs k M := QuotientGroup.leftRel_apply.1 h
      have hh₂ : g₂⁻¹ * g₂' ∈ arcs k M := QuotientGroup.leftRel_apply.1 h'
      refine Quotient.sound ⟨g₁⁻¹ * g₁', hh₁, (g₁⁻¹ * g₁') * (g₂⁻¹ * g₂'), mul_mem hh₁ hh₂,
        (mul_inv_cancel_left _ _).symm, ?_,
        (translate_of_mem (inv_mem (mul_mem hh₁ hh₂)) _).symm⟩
      change g₂' = (g₁⁻¹ * g₁')⁻¹ * g₂ * (g₁⁻¹ * g₁' * (g₂⁻¹ * g₂'))
      rw [mul_comm _ g₂, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left]

theorem coordinates_ofTriple (a b c : TorusGrassmannianPoints k M) :
    TriplePoints.first (ofTriple a b c) = a ∧ second (ofTriple a b c) = b ∧ third (ofTriple a b c) = c := by
  induction a using Additive.rec with
  | ofMul a =>
    induction a using QuotientGroup.induction_on with
    | H g₁ =>
      induction b using Additive.rec with
      | ofMul b =>
        induction b using QuotientGroup.induction_on with
        | H g₂ => exact ⟨rfl, rfl, rfl⟩

/-- A point of the threefold product is given by its three coordinates. -/
theorem ofTriple_coordinates (t : TriplePoints k M) :
    (ofTriple (first t) (second t) (third t) : TriplePoints k M) = t :=
  Quotient.inductionOn t fun _ => rfl

end TriplePoints

end LanglandsSatake.Torus

end
