import Canon.Bridge.Proofs.SpinModular.Link.WeightedValue
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationColourIso
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Modular.LinkValue

/-!
# Values of framed links with a degree on each component

Each component of a framed link is coloured by the part of the Kirby colour in a given degree.
The values over all choices of degrees sum to the number of the link.

## Main definitions

* `Canon.SpinModular.degreeWeight`: the dimensions in one degree.
* `Canon.SpinModular.gradedValue`: the normalised value.

## Main results

* `Canon.SpinModular.sum_gradedValue`
* `Canon.SpinModular.gradedValue_eq_sum_eval`
-/

noncomputable section

open CategoryTheory MonoidalCategory Function
open scoped Manifold ContDiff

namespace Canon.RibbonValue

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C] [RibbonCategory C]
  [HasScalarEnd_o k (𝟙_ C)]

end Canon.RibbonValue

namespace Canon.SpinModular

universe w v u g

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsFusionCategory k C]
  [∀ s : SimpleClass C, HasScalarEnd_o k s.rep] [Fintype (SimpleClass C)] {G : Type g}

variable (k) in
open scoped Classical in
/-- The weight of a class in the part of the Kirby colour of degree `g`: its dimension if the
class has that degree, and zero otherwise. -/
def degreeWeight (deg : SimpleClass C → G) (g : G) (s : SimpleClass C) : k :=
  if deg s = g then qdim k s.rep else 0

variable (k) in
/-- The number of a framed link whose component `i` carries the part of the Kirby colour of
degree `v i`, normalised as the formula of Reshetikhin and Turaev is. -/
def gradedValue (D : k) (deg : SimpleClass C → G) (L : SpatialFramedLink)
    (v : Fin L.numComponents → G) : k :=
  (D ^ (L.numComponents + 1))⁻¹ * (gaussSumInv k C / D) ^ ((L.sigmaPos : ℤ) - L.sigmaNeg) *
    RibbonValue.weightedValue k L (fun s : SimpleClass C => s.rep)
      fun i => degreeWeight k deg (v i)

variable {D : k} {deg : SimpleClass C → G} {L : SpatialFramedLink}

/-- The graded number from the evaluations of a numbered diagram. -/
theorem gradedValue_eq_sum_eval
    {d : SlicedTangle (Fin L.numComponents) (SlicedTangle.NoCoupon (Fin L.numComponents)) [] []}
    (hd : d.IsNumberedDiagram) (v : Fin L.numComponents → G) :
    gradedValue k D deg L v =
      (D ^ (L.numComponents + 1))⁻¹ * (gaussSumInv k C / D) ^ ((L.sigmaPos : ℤ) - L.sigmaNeg) *
        ∑ f : Fin L.numComponents → SimpleClass C, (∏ i, degreeWeight k deg (v i) (f i)) *
          endScalar k (X := 𝟙_ C)
            (d.eval (fun i => (f i).rep) (SlicedTangle.noCouponMap fun i => (f i).rep)) := by
  rw [gradedValue, RibbonValue.weightedValue_eq_sum_eval L hd]
  rfl

/-- **The numbers in all degrees sum to the number of the link.** -/
theorem sum_gradedValue [Fintype G] (D : k) (deg : SimpleClass C → G) (L : SpatialFramedLink) :
    ∑ v : Fin L.numComponents → G, gradedValue k D deg L v = Modular.linkValue k C D L := by
  classical
  obtain ⟨d, hd⟩ := L.exists_isNumberedDiagram
  rw [Modular.linkValue_eq D hd.isComponentLabelled hd.representsFramed, reshetikhinTuraevFormula,
    colouringSum]
  simp only [gradedValue_eq_sum_eval hd, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun f _ => ?_).trans (Finset.sum_congr (by ext; simp) fun _ _ => rfl)
  rw [← Finset.sum_mul, Fintype.sum_eq_single (deg ∘ f) fun v hv => ?_]
  · exact congrArg (· * _) (Finset.prod_congr rfl fun i _ => if_pos rfl)
  · obtain ⟨i, hi⟩ := ne_iff.1 hv
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg fun h => hi h.symm)

end Canon.SpinModular

end
