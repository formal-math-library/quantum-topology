import Canon.Bridge.Proofs.ShadowStateSum.ShapeValues.Shift
import Canon.Lemmas.TensorCat.Shadow.Bending

/-!
# A true vertex: two letters H and a shift

Summed over bases at the two joints of four, a letter H, a shift and a second letter H have the
value of the first pair of joined vectors against the second pair shifted.  On legs this is the
tetrahedral symbol of the four vectors, over the square of the root of the moved leg.

## Main results

* `Canon.ShadowRow.sum_sum_traceDual_mirror`: the two joints of four.
* `Canon.ShadowRow.pairForm_mergeEdge_turn`: the tetrahedral symbol.
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon.ShadowRow

open SlicedTangle TensorCat.Shadow
open TensorCat (negLeg legObj legPairing multiplicitySpace normalisedSixJ)

universe v u w s t t'

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [RibbonCategory C] {κ : Type w} (F : κ → C)
  {k : Type s} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

omit [Preadditive C] [MonoidalPreadditive C] in
/-- The cap of a leg, turned, is that of the opposite leg. -/
theorem turnCap_legPairing_heq (x : TangleEnd κ) :
    HEq (turnCap twistIso (legPairing twistIso F x)) (legPairing twistIso F (negLeg x)) := by
  obtain ⟨c, _ | _⟩ := x
  · exact heq_of_eq (turnCap_legPairing_false (θ := twistIso) F c)
  · exact heq_of_eq (turnCap_legPairing_true F isTwist_twistIso c)

variable [IsFiniteSemisimpleSpherical k C]

open StateSum in
/-- The sum over bases at two joints substitutes the vectors on their other sides. -/
theorem sum_sum_traceDual_mirror {ι : Type t} [Fintype ι] [DecidableEq ι] {ι' : Type t'}
    [Fintype ι'] [DecidableEq ι'] {P P' : List (TangleEnd κ)}
    (b : Module.Basis ι k (𝟙_ C ⟶ endsObject F P)) (b' : Module.Basis ι' k (𝟙_ C ⟶ endsObject F P'))
    (S : endsObject F P' ⟶ endsObject F (dualEnds P)) (h : 𝟙_ C ⟶ endsObject F P)
    (h' : 𝟙_ C ⟶ endsObject F P') :
    ∑ i, ∑ j, endScalar k (h ≫ traceDual b i) *
        endScalar k ((b' j ≫ S) ≫ mirrorFunctional (Coupon := NoCoupon κ) F (noCouponMap F) (b i)) *
          endScalar k (h' ≫ traceDual b' j) =
      endScalar k ((h' ≫ S) ≫ mirrorFunctional (Coupon := NoCoupon κ) F (noCouponMap F) h) := by
  let M := mirrorFunctional (Coupon := NoCoupon κ) F (noCouponMap F) (r := P)
  let L : (𝟙_ C ⟶ endsObject F P) →ₗ[k] k :=
    { toFun := fun v => endScalar k ((h' ≫ S) ≫ M v)
      map_add' := fun v v' => by
        simp only [M, mirrorFunctional, MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp,
          Preadditive.comp_add]
        exact endScalar_add _ _
      map_smul' := fun a v => by
        simp only [M, mirrorFunctional, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
          Linear.comp_smul]
        exact endScalar_smul _ _ }
  let L' : ι → (𝟙_ C ⟶ endsObject F P') →ₗ[k] k := fun i =>
    { toFun := fun v => endScalar k ((v ≫ S) ≫ M (b i))
      map_add' := fun v v' => by
        simp only [Preadditive.add_comp]
        exact endScalar_add _ _
      map_smul' := fun a v => by
        simp only [Linear.smul_comp]
        exact endScalar_smul _ _ }
  have ht : ∀ f : 𝟙_ C ⟶ 𝟙_ C, traceScalar k (𝟙_ C) f = endScalar k f := fun f => by
    rw [traceScalar_apply, catTrace_unit]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (sum_apply_mul_traceScalar b L h)
  refine Eq.trans ?_ (congrArg (· * _) (sum_apply_mul_traceScalar b' (L' i) h'))
  rw [Finset.sum_mul, ht]
  exact Finset.sum_congr rfl fun j _ => by rw [ht]; exact mul_rotate _ _ _

variable [TensorCat.IsFusion k C]

omit [IsFiniteSemisimpleSpherical k C] in
/-- **The tetrahedral symbol**: two vectors joined along a bar against the other two joined along
a turned bar and turned in the plane. -/
theorem pairForm_mergeEdge_turn (hθ : TensorCat.IsRibbon (twistIso : 𝟭 C ≅ 𝟭 C))
    {a b c d e f : TangleEnd κ} (f₀ : multiplicitySpace F a b c)
    (f₁ : multiplicitySpace F (negLeg c) d e)
    (f₂ : multiplicitySpace F (negLeg e) f (negLeg a))
    (f₃ : multiplicitySpace F (negLeg f) (negLeg d) (negLeg b)) :
    pairForm k (quadCap (legPairing twistIso F a) (legPairing twistIso F b)
        (legPairing twistIso F d) (legPairing twistIso F e))
      (mergeEdge (legPairing twistIso F c) f₀ f₁)
      (turn twistIso (mergeEdge (turnCap twistIso (legPairing twistIso F f))
          (turn twistIso f₃ ⊗≫ 𝟙 (legObj F (negLeg d) ⊗ (legObj F (negLeg b) ⊗
            legObj F (negLeg f))))
          (turn twistIso f₂ ⊗≫ 𝟙 (legObj F f ⊗ (legObj F (negLeg a) ⊗ legObj F (negLeg e)))) ⊗≫
        𝟙 ((legObj F (negLeg d) ⊗ (legObj F (negLeg b) ⊗ legObj F (negLeg a))) ⊗
          legObj F (negLeg e))) ⊗≫
        𝟙 (legObj F (negLeg e) ⊗ (legObj F (negLeg d) ⊗ (legObj F (negLeg b) ⊗
          legObj F (negLeg a))))) =
      normalisedSixJ k twistIso F f₀ f₁ f₂ f₃ := by
  rw [turn_mergeEdge_turn hθ.1 (isBalancedCap_legPairing F hθ f),
    normalisedSixJ_eq_pairVectors, pairForm_apply]

end Canon.ShadowRow
