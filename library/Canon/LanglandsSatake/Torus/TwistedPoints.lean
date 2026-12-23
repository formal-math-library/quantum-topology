import Canon.LanglandsSatake.Torus.TwistedQuotient

/-!
# The projections and the convolution map of the convolution Grassmannian of a torus

The classes of pairs of a loop `g` and a point `y` have two projections, which determine them,
and the convolution map sends the class of `(g, y)` to `g y`.

## Main definitions

* `LanglandsSatake.Torus.TwistedPoints.convolutionMap`: the map `(g, y) ↦ g y`.
-/

noncomputable section

universe u

open AlgebraicGeometry LanglandsStatement

namespace LanglandsSatake.Torus

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M]

namespace TwistedPoints

/-- The projection `(g, y) ↦ g L⁺T` to the first factor. -/
def basePoint : TwistedPoints k M → TorusGrassmannianPoints k M :=
  Quotient.lift (fun p => loopClass p.1) fun p q ⟨h, hh, h₁, _⟩ => by
    rw [h₁, loopClass_mul_of_mem hh]

/-- The coordinate `y` of the class of `(g, y)`.  It is well defined as the arcs fix every point,
the loop group being commutative. -/
def fibrePoint : TwistedPoints k M → TorusGrassmannianPoints k M :=
  Quotient.lift (fun p => p.2) fun p q ⟨h, hh, _, h₂⟩ => by
    rw [h₂, translate_of_mem (inv_mem hh)]

/-- The convolution map `(g, y) ↦ g y` on rational points.

See more: zhu-intro-affine-grassmannians p.13
Convention: it is formed on rational points alone, which determine it on the reduced ind-schemes, these being discrete for a torus. -/
def convolutionMap : TwistedPoints k M → TorusGrassmannianPoints k M :=
  Quotient.lift (fun p => translate p.1 p.2) fun p q ⟨h, hh, h₁, h₂⟩ => by
    rw [h₁, h₂, translate_translate, mul_inv_cancel_right]

theorem basePoint_mk (g : Loop k M) (y : TorusGrassmannianPoints k M) :
    basePoint (mk g y) = loopClass g :=
  rfl

/-- The convolution map is the sum of the two projections. -/
theorem convolutionMap_eq (q : TwistedPoints k M) :
    convolutionMap q = basePoint q + fibrePoint q :=
  Quotient.inductionOn q fun p => translate_eq_add p.1 p.2

/-- A point of the twisted product is given by its two projections. -/
theorem ext {q q' : TwistedPoints k M} (h₁ : basePoint q = basePoint q')
    (h₂ : fibrePoint q = fibrePoint q') : q = q' := by
  induction q using TwistedPoints.induction with
  | h g y =>
    induction q' using TwistedPoints.induction with
    | h g' y' =>
      obtain rfl : y = y' := h₂
      have hh : g⁻¹ * g' ∈ arcs k M := QuotientGroup.eq.1 (congrArg Additive.toMul h₁)
      calc mk g y = mk g (translate (g⁻¹ * g') y) := by rw [translate_of_mem hh]
        _ = mk g' y := by rw [← mk_mul_arc hh, mul_inv_cancel_left]

/-- The point with the two given projections. -/
def ofPair (a b : TorusGrassmannianPoints k M) : TwistedPoints k M :=
  Quotient.liftOn' (Additive.toMul a) (fun g => mk g b) fun g g' hg => by
    have hh : g⁻¹ * g' ∈ arcs k M := QuotientGroup.leftRel_apply.1 hg
    refine ext ?_ rfl
    change loopClass g = loopClass g'
    rw [← loopClass_mul_of_mem hh g, mul_inv_cancel_left]

theorem basePoint_ofPair (a b : TorusGrassmannianPoints k M) : basePoint (ofPair a b) = a := by
  induction a using Additive.rec with
  | ofMul a =>
    induction a using QuotientGroup.induction_on with
    | H g => rfl

theorem fibrePoint_ofPair (a b : TorusGrassmannianPoints k M) :
    TwistedPoints.fibrePoint (ofPair a b) = b := by
  induction a using Additive.rec with
  | ofMul a =>
    induction a using QuotientGroup.induction_on with
    | H g => rfl

theorem convolutionMap_ofPair (a b : TorusGrassmannianPoints k M) :
    TwistedPoints.convolutionMap (ofPair a b) = a + b := by
  rw [convolutionMap_eq, basePoint_ofPair, fibrePoint_ofPair]

end TwistedPoints

end LanglandsSatake.Torus

end
