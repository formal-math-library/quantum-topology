/-
The tube trace formula: the trace, in the centre, of an endomorphism of an induced object.
-/
import Canon.Lemmas.Center.Coloop
import Canon.Lemmas.DrinfeldCenter.FusionPivotal

/-!
# The tube trace formula

Let `X` be a split semisimple family of objects of a linear monoidal category, with duals
`X' i`, and let `indObj X X' P = ⨁ᵢ X' i ⊗ P ⊗ X i` be the object underlying the induction of `P`
to the centre, with its canonical morphisms `iota Z Z' : Z' ⊗ P ⊗ Z ⟶ indObj X X' P` of
`Canon.Lemmas.Center.Coend` and the tube operators `tubeOp`, `tubeEnd` of
`Canon.Lemmas.Center.Coloop`.

An endomorphism `r` of the induction is determined by its restriction to the summand `P` of
the unit object, which factors as some `c : P ⟶ Z' ⊗ P ⊗ Z` followed by `iota Z Z'`.  This file
computes the trace of `r` from `c`:

* `CenterInduction.slotWrap c W W'` applies `c` to the middle strand of `W' ⊗ P ⊗ W`, and
  `CenterInduction.adjComp_comp_iota` identifies with it the restriction of `r` to the summand
  `W' ⊗ P ⊗ W`;
* `CenterInduction.rightTrace_slotWrap_dmap` evaluates the closed diagram that such a restriction
  contributes for one inclusion and one projection of a summand of `Z ⊗ A` of type `A`, through
  the element `CenterInduction.tubeElt` that `CenterInduction.rightMate_tubeOp` shows to be the
  mate of the tube operator;
* `CenterInduction.rightTrace_slotWrap_iota_prj` sums these contributions over a decomposition
  of `Z ⊗ X j`: the block of `r` on the summand `j` has trace
  `tr (tubeEnd c) * dim (X j)` times the dimension of `X j`;
* `TensorCat.DrinfeldCenter.scalarTrace_induction_eq_mul_trace_tubeEnd`: in a spherical
  category, the trace of `r` is `∑ i, (dim (X i))²` times the trace of the tube operator of `c` on
  the morphisms `Z ⟶ 𝟙`.

`CenterInduction.IsSplitSemisimple.finite_hom` records that the spaces of morphisms of such a
category are finite-dimensional.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Pivotal
open CategoryTheory.Semisimple

universe w v u

namespace CenterInduction

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Wrap

/-- From `c : P ⟶ Z' ⊗ P ⊗ Z`, the morphism `W' ⊗ P ⊗ W ⟶ (W' ⊗ Z') ⊗ P ⊗ (Z ⊗ W)` that applies
`c` to the strand `P` between two bystanders. -/
def slotWrap {P Z Z' : C} (c : P ⟶ Z' ⊗ P ⊗ Z) (W W' : C) :
    W' ⊗ P ⊗ W ⟶ (W' ⊗ Z') ⊗ P ⊗ (Z ⊗ W) :=
  W' ◁ c ▷ W ⊗≫ 𝟙 _

/-- Inserting the coevaluation of `W` next to `W'` and evaluating: a zigzag. -/
theorem whiskerLeft_pushR_comp_evaluation (P W W' Z Z' : C) [ExactPairing W W'] :
    W' ◁ pushR P W W' Z' Z W ≫ (α_ W' W ((W' ⊗ Z') ⊗ P ⊗ (Z ⊗ W))).inv ≫
        ε_ W W' ▷ ((W' ⊗ Z') ⊗ P ⊗ (Z ⊗ W)) ≫ (λ_ ((W' ⊗ Z') ⊗ P ⊗ (Z ⊗ W))).hom =
      (𝟙 _ ⊗≫ 𝟙 _ : W' ⊗ ((Z' ⊗ P ⊗ Z) ⊗ W) ⟶ (W' ⊗ Z') ⊗ P ⊗ (Z ⊗ W)) := by
  dsimp only [pushR]
  calc
    _ = 𝟙 _ ⊗≫ (W' ◁ η_ W W' ⊗≫ ε_ W W' ▷ W') ▷ ((Z' ⊗ P ⊗ Z) ⊗ W) ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by
      rw [ExactPairing.coevaluation_evaluation'']; monoidal

end Wrap

section Adj

variable [Preadditive C] [MonoidalPreadditive C]
variable {k : Type*} [Semiring k] [Linear k C] [MonoidalLinear k C]
variable {ι : Type w} [Fintype ι] {X : ι → C} (X' : ι → C) [∀ i, ExactPairing (X i) (X' i)]
variable (P : C) [HasBiproduct (summand X X' P)] (h : IsSplitSemisimple k X) [RigidCategory C]

/-- The component on `W' ⊗ P ⊗ W` of the morphism out of the induced object that corresponds to
`c` followed by the canonical morphism of `Z`: apply `c` to the strand `P`, then the canonical
morphism of `Z ⊗ W`. -/
theorem adjComp_comp_iota {Z Z' : C} [ExactPairing Z Z'] (c : P ⟶ Z' ⊗ P ⊗ Z) (W W' : C)
    [ExactPairing W W'] :
    adjComp (halfBraiding X' P h) (c ≫ iota X' P h Z Z') W W' =
      slotWrap c W W' ≫ iota X' P h (Z ⊗ W) (W' ⊗ Z') := by
  have hβ : ((halfBraiding X' P h).β W).hom = sigma X' P h W W' :=
    induction_β_hom X' P h W W'
  have h1 : (c ≫ iota X' P h Z Z') ▷ W ≫ ((halfBraiding X' P h).β W).hom =
      c ▷ W ≫ pushR P W W' Z' Z W ≫ W ◁ iota X' P h (Z ⊗ W) (W' ⊗ Z') := by
    rw [hβ, comp_whiskerRight, Category.assoc, iota_whiskerRight_sigma, braidComp]
  dsimp only [adjComp]
  rw [h1]
  calc
    _ = W' ◁ c ▷ W ≫ (W' ◁ pushR P W W' Z' Z W ≫ (α_ W' W ((W' ⊗ Z') ⊗ P ⊗ (Z ⊗ W))).inv ≫
          ε_ W W' ▷ ((W' ⊗ Z') ⊗ P ⊗ (Z ⊗ W)) ≫ (λ_ ((W' ⊗ Z') ⊗ P ⊗ (Z ⊗ W))).hom) ≫
          iota X' P h (Z ⊗ W) (W' ⊗ Z') := by
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc,
        associator_inv_naturality_right_assoc]
      rw [whisker_exchange_assoc, leftUnitor_naturality]
    _ = _ := by
      rw [whiskerLeft_pushR_comp_evaluation]
      dsimp only [slotWrap]
      monoidal

end Adj

section Closed

variable (A A' P P' Z Z' : C) [ExactPairing A A'] [ExactPairing A' A] [ExactPairing P P']
  [ExactPairing P' P] [ExactPairing Z Z']

/-- The element `𝟙 ⟶ Z'` obtained from `c : P ⟶ Z' ⊗ P ⊗ Z` and `γ : Z ⟶ 𝟙` by applying `γ` to
the strand `Z` and closing the strand `P` on the right. -/
def tubeElt (c : P ⟶ Z' ⊗ P ⊗ Z) (γ : Z ⟶ 𝟙_ C) : 𝟙_ C ⟶ Z' :=
  rightPartialTrace P P' ((λ_ P).hom ≫ c ≫ Z' ◁ P ◁ γ ≫ Z' ◁ (ρ_ P).hom)

omit [ExactPairing A A'] [ExactPairing A' A] [ExactPairing Z Z'] in
/-- The right partial trace over `P` of a morphism `u : P ⟶ Z' ⊗ P` applied next to a bystander
`Q` is the bystander whiskered with the partial trace `𝟙 ⟶ Z'` of `u`. -/
theorem rightPartialTrace_whiskerLeft_associator_inv (Q : C) (u : P ⟶ Z' ⊗ P) :
    rightPartialTrace P P' (Q ◁ u ≫ (α_ Q Z' P).inv) =
      (ρ_ Q).inv ≫ Q ◁ rightPartialTrace P P' ((λ_ P).hom ≫ u) := by
  dsimp only [rightPartialTrace]
  monoidal

/-- **A closed diagram for the tube.** Apply `c : P ⟶ Z' ⊗ P ⊗ Z` to the middle strand of
`A' ⊗ P ⊗ A`, then the mate of `a : A ⟶ Z ⊗ A` to `A' ⊗ Z'` and `b : Z ⊗ A ⟶ A` to `Z ⊗ A`. The
right trace of this endomorphism of `A' ⊗ P ⊗ A` is the left trace of the endomorphism of `A`
given by `a` followed by the morphism `g : Z ⟶ 𝟙` whose mate is the element `𝟙 ⟶ Z'` obtained
from `c` and the partial trace `Z ⟶ 𝟙` of `b` by closing the strand `P`. -/
theorem rightTrace_slotWrap_dmap (a : A ⟶ Z ⊗ A) (b : Z ⊗ A ⟶ A) (c : P ⟶ Z' ⊗ P ⊗ Z)
    (g : Z ⟶ 𝟙_ C)
    (hg : rightMate Z Z' (𝟙_ C) (𝟙_ C) g =
      tubeElt P P' Z Z' c (rightPartialTrace A A' (b ≫ (λ_ A).inv))) :
    rightTrace (A' ⊗ P ⊗ A) ((A' ⊗ P') ⊗ A)
        (slotWrap c A A' ≫ dmap P (rightMate A A' (Z ⊗ A) (A' ⊗ Z') a) b) =
      leftTrace A A' (a ≫ g ▷ A ≫ (λ_ A).hom) := by
  have hM : (α_ A' P A).hom ≫
      (slotWrap c A A' ≫ dmap P (rightMate A A' (Z ⊗ A) (A' ⊗ Z') a) b) ≫ (α_ A' P A).inv =
      (A' ◁ c ⊗≫ rightMate A A' (Z ⊗ A) (A' ⊗ Z') a ▷ (P ⊗ Z) ⊗≫ 𝟙 _ :
          A' ⊗ P ⟶ (A' ⊗ P) ⊗ Z) ▷ A ≫
        (α_ (A' ⊗ P) Z A).hom ≫ (A' ⊗ P) ◁ b := by
    dsimp only [slotWrap, dmap]
    monoidal
  have hR : (A' ◁ c ⊗≫ rightMate A A' (Z ⊗ A) (A' ⊗ Z') a ▷ (P ⊗ Z) ⊗≫ 𝟙 _ :
        A' ⊗ P ⟶ (A' ⊗ P) ⊗ Z) ≫
      (A' ⊗ P) ◁ rightPartialTrace A A' (b ≫ (λ_ A).inv) ≫ (ρ_ (A' ⊗ P)).hom =
      (A' ◁ (c ≫ Z' ◁ P ◁ rightPartialTrace A A' (b ≫ (λ_ A).inv) ≫ Z' ◁ (ρ_ P).hom) ≫
        (α_ A' Z' P).inv) ≫ rightMate A A' (Z ⊗ A) (A' ⊗ Z') a ▷ P := by
    calc
      _ = A' ◁ c ⊗≫ (rightMate A A' (Z ⊗ A) (A' ⊗ Z') a ▷ (P ⊗ Z) ≫
            A' ◁ (P ◁ rightPartialTrace A A' (b ≫ (λ_ A).inv))) ⊗≫ 𝟙 _ := by
        monoidal
      _ = A' ◁ c ⊗≫ ((A' ⊗ Z') ◁ (P ◁ rightPartialTrace A A' (b ≫ (λ_ A).inv)) ≫
            rightMate A A' (Z ⊗ A) (A' ⊗ Z') a ▷ (P ⊗ 𝟙_ C)) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
      _ = _ := by
        monoidal
  have hmate : rightMate A A' A A' (a ≫ g ▷ A ≫ (λ_ A).hom) =
      (ρ_ A').inv ≫ A' ◁ rightMate Z Z' (𝟙_ C) (𝟙_ C) g ≫
        rightMate A A' (Z ⊗ A) (A' ⊗ Z') a := by
    rw [rightMate_comp (Y' := A' ⊗ Z') a, rightMate_comp (Y' := A' ⊗ 𝟙_ C) (g ▷ A),
      rightMate_whiskerRight, rightMate_leftUnitor_hom, Category.assoc]
  rw [rightTrace_tensor (P ⊗ A) (A' ⊗ P') (V := A') (V' := A),
    rightPartialTrace_tensor P P' A A', hM, rightPartialTrace_comp_left,
    rightPartialTrace_associator_whiskerLeft, hR, rightPartialTrace_comp_right,
    rightPartialTrace_whiskerLeft_associator_inv, ← rightTrace_rightMate, hmate, hg, tubeElt,
    Category.assoc]

variable [ExactPairing Z' Z]

omit [ExactPairing A A'] [ExactPairing A' A] in
/-- The mate of the tube operator. If the two mates of `tubeOp c γ : Z ⟶ 𝟙` agree, its mate
`𝟙 ⟶ Z'` is the element obtained from `c` and `γ` by closing the strand `P`. -/
theorem rightMate_tubeOp (c : P ⟶ Z' ⊗ P ⊗ Z) (γ : Z ⟶ 𝟙_ C)
    (hagree : MatesAgree Z Z' (𝟙_ C) (𝟙_ C) (tubeOp Z Z' P P' c γ)) :
    rightMate Z Z' (𝟙_ C) (𝟙_ C) (tubeOp Z Z' P P' c γ) = tubeElt P P' Z Z' c γ := by
  have hε : ε_ (𝟙_ C) (𝟙_ C) = (ρ_ (𝟙_ C)).hom := rfl
  rw [hagree]
  dsimp only [leftMate, tubeOp, tubeElt, rightPartialTrace]
  rw [hε]
  calc
    _ = 𝟙 _ ⊗≫ (η_ Z' Z ▷ 𝟙_ C ≫ (Z' ⊗ Z) ◁ (η_ P P' ≫ c ▷ P')) ⊗≫
          Z' ◁ ε_ Z' Z ▷ (P ⊗ Z ⊗ P') ⊗≫ Z' ◁ P ◁ γ ▷ P' ⊗≫ Z' ◁ ε_ P' P ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ (η_ P P' ≫ c ▷ P') ≫ η_ Z' Z ▷ ((Z' ⊗ P ⊗ Z) ⊗ P')) ⊗≫
          Z' ◁ ε_ Z' Z ▷ (P ⊗ Z ⊗ P') ⊗≫ Z' ◁ P ◁ γ ▷ P' ⊗≫ Z' ◁ ε_ P' P ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ (η_ P P' ≫ c ▷ P') ⊗≫ (η_ Z' Z ▷ Z' ⊗≫ Z' ◁ ε_ Z' Z) ▷ (P ⊗ Z ⊗ P') ⊗≫
          Z' ◁ P ◁ γ ▷ P' ⊗≫ Z' ◁ ε_ P' P ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by
      rw [ExactPairing.evaluation_coevaluation'']; monoidal

end Closed

section Finite

variable [Preadditive C] [MonoidalPreadditive C]
variable {k : Type*} [Field k] [Linear k C] [MonoidalLinear k C]
variable {ι : Type w} {X : ι → C}

omit [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- In a category with a split semisimple family of nonzero objects, all spaces of morphisms
are finite-dimensional. -/
theorem IsSplitSemisimple.finite_hom (o : HomOrthogonal X)
    (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i)) (h0 : ∀ i, 𝟙 (X i) ≠ 0) {A B : C}
    (D : Decomposition X A) (E : Decomposition X B) : Module.Finite k (A ⟶ B) := by
  classical
  have hfin : ∀ j : Fin E.n, Module.Finite k (A ⟶ X (E.idx j)) := fun j =>
    Module.Finite.equiv (D.projEquiv o hs h0 (E.idx j))
  let Φ : (A ⟶ B) →ₗ[k] (∀ j : Fin E.n, A ⟶ X (E.idx j)) :=
    { toFun := fun f j => f ≫ E.π j
      map_add' := fun f g => funext fun j => Preadditive.add_comp _ _ _ _ _ _
      map_smul' := fun a f => funext fun j => Linear.smul_comp _ _ _ _ _ _ }
  refine Module.Finite.of_injective Φ fun f g hfg => ?_
  have hj : ∀ j, f ≫ E.π j = g ≫ E.π j := fun j => congrFun hfg j
  calc f = f ≫ ∑ j, E.π j ≫ E.ι j := by rw [E.total, Category.comp_id]
    _ = g ≫ ∑ j, E.π j ≫ E.ι j := by
      rw [Preadditive.comp_sum, Preadditive.comp_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [← Category.assoc, hj j, Category.assoc]
    _ = g := by rw [E.total, Category.comp_id]

end Finite

section Summand

variable [Preadditive C] [MonoidalPreadditive C]
variable {k : Type*} [Field k] [Linear k C] [MonoidalLinear k C]
variable {ι : Type w} [Fintype ι] {X : ι → C} (X' : ι → C) [∀ i, ExactPairing (X i) (X' i)]
  [∀ i, ExactPairing (X' i) (X i)]
variable (P P' Z Z' : C) [ExactPairing P P'] [ExactPairing P' P] [ExactPairing Z Z']
  [ExactPairing Z' Z]
variable [HasBiproduct (summand X X' P)] (h : IsSplitSemisimple k X)

omit [Fintype ι] in
/-- **The trace of a block.** Apply `c : P ⟶ Z' ⊗ P ⊗ Z` to the middle strand of the summand
`X' j ⊗ P ⊗ X j`, then the canonical morphism of `Z ⊗ X j` and the projection back to the
summand `j`. The right trace of this endomorphism is the trace of the tube operator of `c` on
the morphisms `Z ⟶ 𝟙`, times the right dimension of `X j`, times the left dimension of `X j`. -/
theorem rightTrace_slotWrap_iota_prj [Module.Finite k (Z ⟶ 𝟙_ C)] (h0 : ∀ i, 𝟙 (X i) ≠ 0)
    (c : P ⟶ Z' ⊗ P ⊗ Z)
    (hagree : ∀ γ : Z ⟶ 𝟙_ C, MatesAgree Z Z' (𝟙_ C) (𝟙_ C) (tubeOp Z Z' P P' c γ))
    (j : ι) (d : k) (hR : rightTrace (X j) (X' j) (𝟙 (X j)) = d • 𝟙 (𝟙_ C)) :
    rightTrace (X' j ⊗ P ⊗ X j) ((X' j ⊗ P') ⊗ X j)
        (slotWrap c (X j) (X' j) ≫ iota X' P h (Z ⊗ X j) (X' j ⊗ Z') ≫ prj X X' P j) =
      (LinearMap.trace k (Z ⟶ 𝟙_ C) (tubeEnd k Z Z' P P' c) * d) •
        leftTrace (X j) (X' j) (𝟙 (X j)) := by
  classical
  obtain ⟨D⟩ := h.decomp (Z ⊗ X j)
  have : Module.Finite k (Z ⊗ X j ⟶ X j) :=
    Module.Finite.equiv (D.projEquiv h.orth h.scalar h0 j)
  have step : ∀ t : {l : Fin D.n // D.idx l = j},
      rightTrace (X' j ⊗ P ⊗ X j) ((X' j ⊗ P') ⊗ X j)
        (slotWrap c (X j) (X' j) ≫
          dmap P (rightMate (X j) (X' j) (Z ⊗ X j) (X' j ⊗ Z') (D.incl j t)) (D.proj j t)) =
      leftTrace (X j) (X' j)
        (D.incl j t ≫ (openIn k (X j) Z ∘ₗ tubeEnd k Z Z' P P' c ∘ₗ closeIn k (X j) (X' j) Z)
          (D.proj j t)) :=
    fun t => rightTrace_slotWrap_dmap (X j) (X' j) P P' Z Z' (D.incl j t) (D.proj j t) c _
      (rightMate_tubeOp P P' Z Z' c _ (hagree _))
  have htr : LinearMap.trace k (Z ⊗ X j ⟶ X j)
      (openIn k (X j) Z ∘ₗ tubeEnd k Z Z' P P' c ∘ₗ closeIn k (X j) (X' j) Z) =
      LinearMap.trace k (Z ⟶ 𝟙_ C) (tubeEnd k Z Z' P P' c) * d := by
    rw [LinearMap.trace_comp_comm', LinearMap.comp_assoc,
      closeIn_comp_openIn k (X j) (X' j) Z d hR, LinearMap.comp_smul, LinearMap.comp_id,
      map_smul, smul_eq_mul, mul_comm]
  rw [iota_prj X' P h (Z ⊗ X j) (X' j ⊗ Z') D j, Preadditive.comp_sum, rightTrace_sum,
    Finset.sum_congr rfl fun t _ => step t, ← leftTrace_sum,
    D.sum_incl_comp_apply_proj h.orth h.scalar h0 j, leftTrace_smul, htr]

end Summand

end CenterInduction

namespace TensorCat

namespace DrinfeldCenter

section Tube

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [HasFiniteBiproducts C] [PivotalCategoryB C] [IsSpherical C]
  {ι : Type*} [Fintype ι] {X : ι → C}

attribute [local instance] PivotalCategoryB.leftDualPairing

/-- (TT) The tube trace formula.  Let `r` be an endomorphism, in the centre, of the induction
of `P`, whose restriction along the unit of the induction factors as `c` followed by the
canonical morphism of `Z`.  Then the trace of `r` is `dim C` times the trace of the tube
operator of `c` on `Hom(Z, 𝟙)`. -/
theorem scalarTrace_induction_eq_mul_trace_tubeEnd
    (hunit : Function.Bijective (algebraMap k (End (𝟙_ C))))
    (h : CenterInduction.IsSplitSemisimple k X) (h0 : ∀ i, 𝟙 (X i) ≠ 0) (P Z Z' : C)
    [ExactPairing Z Z'] [ExactPairing Z' Z] (hZ : Pivotal.MatesAgree Z Z' Z (Zᘁ : C) (𝟙 Z))
    (c : P ⟶ Z' ⊗ P ⊗ Z) (r : induction h P ⟶ induction h P)
    (hr : CenterInduction.inductionUnit (fun i => ((X i)ᘁ : C)) P h ≫ (forget C).map r =
      c ≫ CenterInduction.iota (fun i => ((X i)ᘁ : C)) P h Z Z') :
    PivotalCategoryB.scalarTrace k r =
      (∑ i, PivotalCategoryB.scalarDim k (X i) ^ 2) *
        LinearMap.trace k (Z ⟶ 𝟙_ C) (CenterInduction.tubeEnd k Z Z' P (Pᘁ : C) c) := by
  classical
  have hfin : Module.Finite k (Z ⟶ 𝟙_ C) :=
    CenterInduction.IsSplitSemisimple.finite_hom h.orth h.scalar h0 (h.decomp Z).some
      (h.decomp (𝟙_ C)).some
  have hagree : ∀ γ : Z ⟶ 𝟙_ C, Pivotal.MatesAgree Z Z' (𝟙_ C) (𝟙_ C)
      (CenterInduction.tubeOp Z Z' P (Pᘁ : C) c γ) := fun γ =>
    PivotalCategoryB.matesAgree_of_matesAgree_id hZ PivotalCategoryB.matesAgree_id_unit _
  obtain ⟨ρ, hρ⟩ : ∃ ρ : CenterInduction.indObj X (fun i => ((X i)ᘁ : C)) P ⟶
      CenterInduction.indObj X (fun i => ((X i)ᘁ : C)) P, ρ = (forget C).map r := ⟨_, rfl⟩
  have hr' : CenterInduction.inductionUnit (fun i => ((X i)ᘁ : C)) P h ≫ ρ =
      c ≫ CenterInduction.iota (fun i => ((X i)ᘁ : C)) P h Z Z' := by
    rw [hρ]
    exact hr
  have hcomm : ∀ i, ρ ▷ X i ≫
      ((CenterInduction.halfBraiding (fun i => ((X i)ᘁ : C)) P h).β (X i)).hom =
      CenterInduction.sigma (fun i => ((X i)ᘁ : C)) P h (X i) ((X i)ᘁ : C) ≫ X i ◁ ρ := by
    intro i
    rw [← CenterInduction.induction_β_hom (fun i => ((X i)ᘁ : C)) P h (X i) ((X i)ᘁ : C), hρ]
    exact halfBraiding_comm r (X i)
  have hιρ : ∀ j, CenterInduction.inj X (fun i => ((X i)ᘁ : C)) P j ≫ ρ =
      CenterInduction.slotWrap c (X j) ((X j)ᘁ : C) ≫
        CenterInduction.iota (fun i => ((X i)ᘁ : C)) P h (Z ⊗ X j) (((X j)ᘁ : C) ⊗ Z') := by
    intro j
    rw [← CenterInduction.iota_family (fun i => ((X i)ᘁ : C)) P h j,
      ← CenterInduction.adjHom_inductionUnit (fun i => ((X i)ᘁ : C)) h
        (CenterInduction.halfBraiding (fun i => ((X i)ᘁ : C)) P h) ρ hcomm,
      CenterInduction.iota_adjHom, hr', CenterInduction.adjComp_comp_iota]
  have hterm : ∀ j, Pivotal.rightTrace (((X j)ᘁ : C) ⊗ P ⊗ X j) ((((X j)ᘁ : C) ⊗ (Pᘁ : C)) ⊗ X j)
      (CenterInduction.inj X (fun i => ((X i)ᘁ : C)) P j ≫ ρ ≫
        CenterInduction.prj X (fun i => ((X i)ᘁ : C)) P j) =
      (LinearMap.trace k (Z ⟶ 𝟙_ C) (CenterInduction.tubeEnd k Z Z' P (Pᘁ : C) c) *
        PivotalCategoryB.scalarDim k (X j)) •
          Pivotal.leftTrace (X j) ((X j)ᘁ : C) (𝟙 (X j)) := by
    intro j
    rw [← Category.assoc, hιρ j, Category.assoc]
    exact CenterInduction.rightTrace_slotWrap_iota_prj (fun i => ((X i)ᘁ : C)) P (Pᘁ : C) Z Z' h
      h0 c hagree j _ (PivotalCategoryB.rightTrace_leftDualPairing_id_of_isSpherical k hunit (X j))
  have key : Pivotal.rightTrace (CenterInduction.indObj X (fun i => ((X i)ᘁ : C)) P)
      ((CenterInduction.indObj X (fun i => ((X i)ᘁ : C)) P)ᘁ : C) ρ =
      ((∑ i, PivotalCategoryB.scalarDim k (X i) ^ 2) *
        LinearMap.trace k (Z ⟶ 𝟙_ C) (CenterInduction.tubeEnd k Z Z' P (Pᘁ : C) c)) •
          𝟙 (𝟙_ C) := by
    rw [Pivotal.rightTrace_eq_sum_of_decomposition
      (CenterInduction.indObj X (fun i => ((X i)ᘁ : C)) P)
      ((CenterInduction.indObj X (fun i => ((X i)ᘁ : C)) P)ᘁ : C) Finset.univ
      (fun j => ((X j)ᘁ : C) ⊗ P ⊗ X j) (fun j => (((X j)ᘁ : C) ⊗ (Pᘁ : C)) ⊗ X j)
      (CenterInduction.prj X (fun i => ((X i)ᘁ : C)) P)
      (CenterInduction.inj X (fun i => ((X i)ᘁ : C)) P)
      (fun j => CenterInduction.matesAgree_prj X P j)
      (CenterInduction.prj_inj_total (fun i => ((X i)ᘁ : C)) P),
      Finset.sum_congr rfl fun j _ => hterm j, sum_smul_leftTrace_id k X hunit, mul_comm]
  rw [scalarTrace_eq_forget, PivotalCategoryB.scalarTrace, IsSpherical.leftTrace_eq_rightTrace,
    PivotalCategoryB.rightTrace_eq]
  subst hρ
  refine Eq.trans (congrArg (endScalar k) key) ?_
  exact endScalar_smul_id k (id_ne_zero_of_bijective_algebraMap hunit) _

end Tube

end DrinfeldCenter

end TensorCat
