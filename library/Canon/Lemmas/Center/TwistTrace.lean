/-
The traces of the two kinks of the half-braiding of the induced object.
-/
import Canon.Lemmas.Center.TwistCoend
import Canon.Lemmas.Pivotal.CyclicTrace
import Canon.Lemmas.Pivotal.Rotation
import Canon.Lemmas.Semisimple.TraceTrick

/-!
# The traces of the kinks of `⨁ᵢ X'ᵢ ⊗ V ⊗ Xᵢ`

In the setting of `Canon.Lemmas.Center.TwistCoend`, let `T = indObj X X' V` be the object
`⨁ᵢ X' i ⊗ V ⊗ X i` over a Hom-orthogonal family `X` of nonzero objects with scalar
endomorphisms and two-sided duals `X' i`, in a linear monoidal category over a field `k` in
which every object is a finite direct sum of members of the family. Let `V'` and `T'` be
two-sided duals of `V` and `T`, the mates of the inclusions and projections of the summands of
`T` agreeing. Closing one strand of the half-braiding `sigma : T ⊗ T ⟶ T ⊗ T`, or of its inverse
`tau`, gives an endomorphism of `T`; this file computes its trace. With `d j` the right dimension
of `X j`:

* `rightTrace_leftPartialTrace_sigma`, `leftTrace_rightPartialTrace_sigma`: the kinks of the
  half-braiding have trace `∑ j, (dim (V ⟶ 𝟙) * d j) • leftTrace (𝟙 (X j))`;
* `leftTrace_rightPartialTrace_tau`, `rightTrace_leftPartialTrace_tau`: the kinks of the inverse
  half-braiding have trace `∑ j, (dim (𝟙 ⟶ V') * d j) • leftTrace (𝟙 (X j))`.

The proof evaluates, summand by summand, a closed diagram containing one inclusion and one
projection of each summand of `V ⊗ X j` (respectively `V' ⊗ X j`) of type `X j`
(`rightTrace_insertLeft_dmap`, `leftTrace_insertRight_dmap`), and recognises the sum over these
summands as the trace of a linear endomorphism of a morphism space
(`Decomposition.sum_incl_comp_apply_proj`), which factors through the morphisms `V ⟶ 𝟙`
(respectively `𝟙 ⟶ V'`).
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Pivotal
open CategoryTheory.Semisimple

universe v u w

namespace CenterInduction

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Closed

variable (A A' B B' : C) [ExactPairing A A'] [ExactPairing A' A] [ExactPairing B B']
  [ExactPairing B' B]

omit [ExactPairing B B'] [ExactPairing B' B] in
/-- The right partial trace over `A` of a morphism `b : B ⊗ A ⟶ A` applied next to a bystander
`Z` is the bystander whiskered with the partial trace `B ⟶ 𝟙` of `b`. -/
theorem rightPartialTrace_associator_whiskerLeft (Z : C) (b : B ⊗ A ⟶ A) :
    rightPartialTrace A A' ((α_ Z B A).hom ≫ Z ◁ b) =
      Z ◁ rightPartialTrace A A' (b ≫ (λ_ A).inv) ≫ (ρ_ Z).hom := by
  dsimp only [rightPartialTrace]
  monoidal

omit [ExactPairing A A'] [ExactPairing A' A] in
/-- Inserting the coevaluation `𝟙 ⟶ B' ⊗ B`, applying `u` to the strand `B'`, and closing the
strand `B` on the right against `γ : B ⟶ 𝟙` amounts to applying `u` to the mate `𝟙 ⟶ B'` of
`γ`: a zigzag. -/
theorem coevaluation_comp_rightPartialTrace {P Q : C} (u : P ⊗ B' ⟶ Q) (γ : B ⟶ 𝟙_ C) :
    ((ρ_ P).inv ≫ P ◁ η_ B' B ≫ (α_ P B' B).inv ≫ u ▷ B) ≫
        rightPartialTrace B B' ((Q ⊗ B) ◁ γ ≫ (ρ_ (Q ⊗ B)).hom) =
      (ρ_ P).inv ≫ P ◁ rightMate B B' (𝟙_ C) (𝟙_ C) γ ≫ u := by
  have hε : ε_ (𝟙_ C) (𝟙_ C) = (ρ_ (𝟙_ C)).hom := rfl
  dsimp only [rightPartialTrace, rightMate]
  rw [hε]
  calc
    _ = 𝟙 _ ⊗≫ P ◁ η_ B' B ⊗≫
          (u ▷ (B ⊗ 𝟙_ C) ≫
            Q ◁ (B ◁ (η_ B B' ≫ γ ▷ B' ≫ (λ_ B').hom) ≫ ε_ B' B)) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ P ◁ η_ B' B ⊗≫
          ((P ⊗ B') ◁ (B ◁ (η_ B B' ≫ γ ▷ B' ≫ (λ_ B').hom) ≫ ε_ B' B) ≫
            u ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ P ◁ ((η_ B' B ▷ 𝟙_ C ≫ (B' ⊗ B) ◁ (η_ B B' ≫ γ ▷ B' ≫ (λ_ B').hom)) ⊗≫
          B' ◁ ε_ B' B) ⊗≫ u := by
      monoidal
    _ = 𝟙 _ ⊗≫ P ◁ ((𝟙_ C ◁ (η_ B B' ≫ γ ▷ B' ≫ (λ_ B').hom) ≫ η_ B' B ▷ B') ⊗≫
          B' ◁ ε_ B' B) ⊗≫ u := by
      rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ P ◁ ((η_ B B' ≫ γ ▷ B' ≫ (λ_ B').hom) ⊗≫
          (η_ B' B ▷ B' ⊗≫ B' ◁ ε_ B' B)) ⊗≫ u := by
      monoidal
    _ = _ := by
      rw [ExactPairing.evaluation_coevaluation'']; monoidal

/-- **A closed diagram for the left kink.** Insert the coevaluation `𝟙 ⟶ B' ⊗ B` on the left of
`B` in `A' ⊗ B ⊗ A`, apply the mate of `a : A ⟶ B ⊗ A` to `A' ⊗ B'` and `b : B ⊗ A ⟶ A` to the
old strand `B` and `A`. The right trace of this endomorphism of `A' ⊗ B ⊗ A` is the left trace
of the endomorphism of `A` given by `a` followed by the partial trace `B ⟶ 𝟙` of `b`. -/
theorem rightTrace_insertLeft_dmap (a : A ⟶ B ⊗ A) (b : B ⊗ A ⟶ A) :
    rightTrace (A' ⊗ B ⊗ A) ((A' ⊗ B') ⊗ A)
        (insertLeft A A' B B' ≫ dmap B (rightMate A A' (B ⊗ A) (A' ⊗ B') a) b) =
      leftTrace A A' (a ≫ rightPartialTrace A A' (b ≫ (λ_ A).inv) ▷ A ≫ (λ_ A).hom) := by
  have hM : (α_ A' B A).hom ≫
      (insertLeft A A' B B' ≫ dmap B (rightMate A A' (B ⊗ A) (A' ⊗ B') a) b) ≫
        (α_ A' B A).inv =
      (((ρ_ A').inv ≫ A' ◁ η_ B' B ≫ (α_ A' B' B).inv ≫
        rightMate A A' (B ⊗ A) (A' ⊗ B') a ▷ B) ▷ B) ▷ A ≫
          (α_ (A' ⊗ B) B A).hom ≫ (A' ⊗ B) ◁ b := by
    dsimp only [insertLeft, dmap]
    monoidal
  have hmate : rightMate A A' A A'
      (a ≫ rightPartialTrace A A' (b ≫ (λ_ A).inv) ▷ A ≫ (λ_ A).hom) =
      (ρ_ A').inv ≫ A' ◁ rightMate B B' (𝟙_ C) (𝟙_ C)
        (rightPartialTrace A A' (b ≫ (λ_ A).inv)) ≫
          rightMate A A' (B ⊗ A) (A' ⊗ B') a := by
    rw [rightMate_comp (Y' := A' ⊗ B') a,
      rightMate_comp (Y' := A' ⊗ 𝟙_ C) (rightPartialTrace A A' (b ≫ (λ_ A).inv) ▷ A),
      rightMate_whiskerRight, rightMate_leftUnitor_hom, Category.assoc]
  rw [rightTrace_tensor (B ⊗ A) (A' ⊗ B') (V := A') (V' := A),
    rightPartialTrace_tensor B B' A A', hM, rightPartialTrace_comp_left,
    rightPartialTrace_associator_whiskerLeft, rightPartialTrace_comp_left,
    coevaluation_comp_rightPartialTrace, ← rightTrace_rightMate, hmate]

omit [ExactPairing B B'] [ExactPairing B' B] in
/-- The left partial trace over `A'` of a morphism `u : A' ⊗ B ⟶ A'` applied next to a
bystander `Z` is the partial trace `B ⟶ 𝟙` of `u` whiskered with the bystander. -/
theorem leftPartialTrace_associator_whiskerRight (Z : C) (u : A' ⊗ B ⟶ A') :
    leftPartialTrace A' A ((α_ A' B Z).inv ≫ u ▷ Z) =
      leftPartialTrace A' A (u ≫ (ρ_ A').inv) ▷ Z ≫ (λ_ Z).hom := by
  dsimp only [leftPartialTrace]
  monoidal

omit [ExactPairing A A'] [ExactPairing A' A] in
/-- Closing the strand `B` on the left against `ω : B ⟶ 𝟙`, after inserting the coevaluation
`𝟙 ⟶ B ⊗ B'` and applying `b` to the strand `B'`, amounts to applying `b` to the element
`𝟙 ⟶ B'` obtained from `ω` and the coevaluation `𝟙 ⟶ B' ⊗ B`: a zigzag. -/
theorem leftPartialTrace_comp_coevaluation {P Q : C} (ω : B ⟶ 𝟙_ C) (b : B' ⊗ P ⟶ Q) :
    leftPartialTrace B B'
        (ω ▷ P ≫ (λ_ P).hom ≫ (λ_ P).inv ≫ η_ B B' ▷ P ≫ (α_ B B' P).hom ≫ B ◁ b) =
      (λ_ P).inv ≫ (η_ B' B ≫ B' ◁ ω ≫ (ρ_ B').hom) ▷ P ≫ b := by
  dsimp only [leftPartialTrace]
  calc
    _ = 𝟙 _ ⊗≫ η_ B' B ▷ P ⊗≫ B' ◁ ω ▷ P ⊗≫ B' ◁ η_ B B' ▷ P ⊗≫
          ((B' ⊗ B) ◁ b ≫ ε_ B B' ▷ Q) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ η_ B' B ▷ P ⊗≫ B' ◁ ω ▷ P ⊗≫ B' ◁ η_ B B' ▷ P ⊗≫
          (ε_ B B' ▷ (B' ⊗ P) ≫ 𝟙_ C ◁ b) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (η_ B' B ≫ B' ◁ ω ≫ (ρ_ B').hom) ▷ P ⊗≫
          (B' ◁ η_ B B' ⊗≫ ε_ B B' ▷ B') ▷ P ⊗≫ b := by
      monoidal
    _ = _ := by
      rw [ExactPairing.coevaluation_evaluation'']; monoidal

omit [ExactPairing B B'] in
/-- The element `𝟙 ⟶ B'` obtained by closing the strand `A'` of the mate of `a : A ⟶ B' ⊗ A`
and bending `B` with the coevaluation `𝟙 ⟶ B' ⊗ B` is the partial trace of `a` over `A`. -/
theorem coevaluation_leftPartialTrace_rightMate (a : A ⟶ B' ⊗ A) :
    η_ B' B ≫ B' ◁ leftPartialTrace A' A
        (rightMate A A' (B' ⊗ A) (A' ⊗ B) a ≫ (ρ_ A').inv) ≫ (ρ_ B').hom =
      rightPartialTrace A A' ((λ_ A).hom ≫ a) := by
  calc
    _ = (η_ (B' ⊗ A) (A' ⊗ B) ≫ (B' ⊗ A) ◁ rightMate A A' (B' ⊗ A) (A' ⊗ B) a) ⊗≫
          B' ◁ ε_ A' A ⊗≫ 𝟙 _ := by
      dsimp only [leftPartialTrace]
      rw [ExactPairing.tensor_coevaluation (X₁ := B') (X₂ := A) (Y₁ := B) (Y₂ := A')]
      monoidal
    _ = (η_ A A' ≫ a ▷ A') ⊗≫ B' ◁ ε_ A' A ⊗≫ 𝟙 _ := by
      rw [coevaluation_rightMate]
    _ = _ := by
      dsimp only [rightPartialTrace]
      monoidal

/-- **A closed diagram for the right kink.** Insert the coevaluation `𝟙 ⟶ B ⊗ B'` on the right
of `B` in `A' ⊗ B ⊗ A`, apply the mate of `a : A ⟶ B' ⊗ A` to `A'` and the old strand `B`, and
`b : B' ⊗ A ⟶ A` to `B' ⊗ A`. The left trace of this endomorphism of `A' ⊗ B ⊗ A` is the left
trace of the endomorphism of `A` given by the partial trace `𝟙 ⟶ B'` of `a` followed by `b`. -/
theorem leftTrace_insertRight_dmap (a : A ⟶ B' ⊗ A) (b : B' ⊗ A ⟶ A) :
    leftTrace (A' ⊗ B ⊗ A) ((A' ⊗ B') ⊗ A)
        (insertRight A A' B B' ≫ dmap B (rightMate A A' (B' ⊗ A) (A' ⊗ B) a) b) =
      leftTrace A A' ((λ_ A).inv ≫ rightPartialTrace A A' ((λ_ A).hom ≫ a) ▷ A ≫ b) := by
  have hM : insertRight A A' B B' ≫ dmap B (rightMate A A' (B' ⊗ A) (A' ⊗ B) a) b =
      ((α_ A' B A).inv ≫ rightMate A A' (B' ⊗ A) (A' ⊗ B) a ▷ A) ≫
        A' ◁ ((λ_ A).inv ≫ η_ B B' ▷ A ≫ (α_ B B' A).hom ≫ B ◁ b) := by
    dsimp only [insertRight, dmap]
    calc
      _ = 𝟙 _ ⊗≫ ((A' ⊗ B) ◁ ((λ_ A).inv ≫ η_ B B' ▷ A ≫ (α_ B B' A).hom) ≫
            rightMate A A' (B' ⊗ A) (A' ⊗ B) a ▷ (B ⊗ (B' ⊗ A))) ⊗≫ A' ◁ B ◁ b := by
        monoidal
      _ = 𝟙 _ ⊗≫ (rightMate A A' (B' ⊗ A) (A' ⊗ B) a ▷ A ≫
            A' ◁ ((λ_ A).inv ≫ η_ B B' ▷ A ≫ (α_ B B' A).hom)) ⊗≫ A' ◁ B ◁ b := by
        rw [whisker_exchange]
      _ = _ := by
        monoidal
  rw [leftTrace_tensor A' A (V := B ⊗ A) (V' := A' ⊗ B'),
    leftTrace_tensor B B' (V := A) (V' := A'), hM, leftPartialTrace_comp_right,
    leftPartialTrace_associator_whiskerRight, Category.assoc,
    leftPartialTrace_comp_coevaluation, coevaluation_leftPartialTrace_rightMate]

end Closed

section Maps

variable [Preadditive C] [MonoidalPreadditive C]
variable (k : Type*) [Field k] [Linear k C] [MonoidalLinear k C]
variable (A A' B : C) [ExactPairing A A'] [ExactPairing A' A]

/-- Closing the strand `A` of a morphism `B ⊗ A ⟶ A` on the right, as a linear map to the
morphisms `B ⟶ 𝟙`. -/
def closeIn : (B ⊗ A ⟶ A) →ₗ[k] (B ⟶ 𝟙_ C) where
  toFun b := rightPartialTrace A A' (b ≫ (λ_ A).inv)
  map_add' b b' := by rw [Preadditive.add_comp, rightPartialTrace_add]
  map_smul' c b := by rw [Linear.smul_comp, rightPartialTrace_smul, RingHom.id_apply]

omit [ExactPairing A A'] [ExactPairing A' A] in
/-- Tensoring a morphism `B ⟶ 𝟙` with the strand `A`, as a linear map to the morphisms
`B ⊗ A ⟶ A`. -/
def openIn : (B ⟶ 𝟙_ C) →ₗ[k] (B ⊗ A ⟶ A) where
  toFun γ := γ ▷ A ≫ (λ_ A).hom
  map_add' γ γ' := by rw [MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp]
  map_smul' c γ := by
    rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, RingHom.id_apply]

/-- Closing the strand `A` of a morphism `A ⟶ B ⊗ A` on the right, as a linear map to the
morphisms `𝟙 ⟶ B`. -/
def closeOut : (A ⟶ B ⊗ A) →ₗ[k] (𝟙_ C ⟶ B) where
  toFun a := rightPartialTrace A A' ((λ_ A).hom ≫ a)
  map_add' a a' := by rw [Preadditive.comp_add, rightPartialTrace_add]
  map_smul' c a := by rw [Linear.comp_smul, rightPartialTrace_smul, RingHom.id_apply]

omit [ExactPairing A A'] [ExactPairing A' A] in
/-- Tensoring a morphism `𝟙 ⟶ B` with the strand `A`, as a linear map to the morphisms
`A ⟶ B ⊗ A`. -/
def openOut : (𝟙_ C ⟶ B) →ₗ[k] (A ⟶ B ⊗ A) where
  toFun α := (λ_ A).inv ≫ α ▷ A
  map_add' α α' := by rw [MonoidalPreadditive.add_whiskerRight, Preadditive.comp_add]
  map_smul' c α := by
    rw [MonoidalLinear.smul_whiskerRight, Linear.comp_smul, RingHom.id_apply]

/-- Tensoring with `A` and then closing `A` multiplies a morphism `B ⟶ 𝟙` by the right
dimension of `A`. -/
theorem closeIn_comp_openIn (d : k) (hR : rightTrace A A' (𝟙 A) = d • 𝟙 (𝟙_ C)) :
    closeIn k A A' B ∘ₗ openIn k A B = d • LinearMap.id := by
  ext γ
  change rightPartialTrace A A' ((γ ▷ A ≫ (λ_ A).hom) ≫ (λ_ A).inv) = d • γ
  rw [Category.assoc, Iso.hom_inv_id, rightPartialTrace_comp_left, rightPartialTrace_id_unit,
    hR, Linear.comp_smul, Category.comp_id]

/-- Tensoring with `A` and then closing `A` multiplies a morphism `𝟙 ⟶ B` by the right
dimension of `A`. -/
theorem closeOut_comp_openOut (d : k) (hR : rightTrace A A' (𝟙 A) = d • 𝟙 (𝟙_ C)) :
    closeOut k A A' B ∘ₗ openOut k A B = d • LinearMap.id := by
  ext α
  change rightPartialTrace A A' ((λ_ A).hom ≫ (λ_ A).inv ≫ α ▷ A) = d • α
  rw [Iso.hom_inv_id_assoc, ← Category.id_comp (α ▷ A), rightPartialTrace_comp_right,
    rightPartialTrace_id_unit, hR, Linear.smul_comp, Category.id_comp]

/-- The trace of closing the strand `A` of a morphism `B ⊗ A ⟶ A` and tensoring again with `A`
is the dimension of the space of morphisms `B ⟶ 𝟙` times the right dimension of `A`. -/
theorem trace_openIn_comp_closeIn [Module.Finite k (B ⊗ A ⟶ A)] [Module.Finite k (B ⟶ 𝟙_ C)]
    (d : k) (hR : rightTrace A A' (𝟙 A) = d • 𝟙 (𝟙_ C)) :
    LinearMap.trace k (B ⊗ A ⟶ A) (openIn k A B ∘ₗ closeIn k A A' B) =
      (Module.finrank k (B ⟶ 𝟙_ C) : k) * d := by
  rw [LinearMap.trace_comp_comm', closeIn_comp_openIn k A A' B d hR, map_smul,
    LinearMap.trace_id, smul_eq_mul, mul_comm]

/-- The trace of closing the strand `A` of a morphism `A ⟶ B ⊗ A` and tensoring again with `A`
is the dimension of the space of morphisms `𝟙 ⟶ B` times the right dimension of `A`. -/
theorem trace_openOut_comp_closeOut [Module.Finite k (A ⟶ B ⊗ A)] [Module.Finite k (𝟙_ C ⟶ B)]
    (d : k) (hR : rightTrace A A' (𝟙 A) = d • 𝟙 (𝟙_ C)) :
    LinearMap.trace k (A ⟶ B ⊗ A) (openOut k A B ∘ₗ closeOut k A A' B) =
      (Module.finrank k (𝟙_ C ⟶ B) : k) * d := by
  rw [LinearMap.trace_comp_comm', closeOut_comp_openOut k A A' B d hR, map_smul,
    LinearMap.trace_id, smul_eq_mul, mul_comm]

end Maps

section Component

variable [Preadditive C] [MonoidalPreadditive C]
variable {k : Type*} [Semiring k] [Linear k C] [MonoidalLinear k C]
variable {ι : Type w} [Fintype ι] {X : ι → C} (X' : ι → C) [∀ i, ExactPairing (X i) (X' i)]
variable (V : C) [HasBiproduct (summand X X' V)] (h : IsSplitSemisimple k X)

omit [Fintype ι] in
/-- The component at the summand `i` of the canonical morphism of `Z`: the sum, over the
summands of type `i` of a decomposition of `Z`, of the mate of the inclusion and the
projection. -/
theorem iota_prj [DecidableEq ι] (Z Z' : C) [ExactPairing Z Z'] (D : Decomposition X Z)
    (i : ι) :
    iota X' V h Z Z' ≫ prj X X' V i =
      ∑ t : {l : Fin D.n // D.idx l = i},
        dmap V (rightMate (X i) (X' i) Z Z' (D.incl i t)) (D.proj i t) := by
  rw [iota_eq_iotaOf X' V h D Z', iotaOf, Preadditive.sum_comp]
  calc
    _ = ∑ l ∈ Finset.univ.filter fun l => D.idx l = i,
          (dmap V (rightMate (X (D.idx l)) (X' (D.idx l)) Z Z' (D.ι l)) (D.π l) ≫
            inj X X' V (D.idx l)) ≫ prj X X' V i := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun l _ => ?_
      split_ifs with hl
      · rfl
      · rw [Category.assoc, biproduct.ι_π_ne _ hl, comp_zero]
    _ = ∑ t : {l : Fin D.n // D.idx l = i},
          (dmap V (rightMate (X (D.idx t.1)) (X' (D.idx t.1)) Z Z' (D.ι t.1)) (D.π t.1) ≫
            inj X X' V (D.idx t.1)) ≫ prj X X' V i :=
      Finset.sum_subtype _ (by simp) _
    _ = _ := by
      refine Finset.sum_congr rfl fun t _ => ?_
      obtain ⟨l, rfl⟩ := t
      simp [Decomposition.incl, Decomposition.proj]

end Component

section Trace

variable [Preadditive C] [MonoidalPreadditive C]
variable {k : Type*} [Field k] [Linear k C] [MonoidalLinear k C]
variable {ι : Type w} [Fintype ι] {X : ι → C} (X' : ι → C) [∀ i, ExactPairing (X i) (X' i)]
  [∀ i, ExactPairing (X' i) (X i)]
variable (V V' : C) [ExactPairing V V'] [ExactPairing V' V]
variable [HasBiproduct (summand X X' V)] (h : IsSplitSemisimple k X)

omit [Fintype ι] in
/-- The right trace of the left kink on the summand `j`: the number of independent morphisms
`V ⟶ 𝟙` times the right dimension of `X j`, times the left dimension of `X j`. -/
theorem rightTrace_insertLeft_iota_prj [Module.Finite k (V ⟶ 𝟙_ C)] (h0 : ∀ i, 𝟙 (X i) ≠ 0)
    (j : ι) (d : k) (hR : rightTrace (X j) (X' j) (𝟙 (X j)) = d • 𝟙 (𝟙_ C)) :
    rightTrace (X' j ⊗ V ⊗ X j) ((X' j ⊗ V') ⊗ X j)
        (insertLeft (X j) (X' j) V V' ≫ iota X' V h (V ⊗ X j) (X' j ⊗ V') ≫ prj X X' V j) =
      ((Module.finrank k (V ⟶ 𝟙_ C) : k) * d) • leftTrace (X j) (X' j) (𝟙 (X j)) := by
  classical
  obtain ⟨D⟩ := h.decomp (V ⊗ X j)
  have : Module.Finite k (V ⊗ X j ⟶ X j) :=
    Module.Finite.equiv (D.projEquiv h.orth h.scalar h0 j)
  have step : ∀ t : {l : Fin D.n // D.idx l = j},
      rightTrace (X' j ⊗ V ⊗ X j) ((X' j ⊗ V') ⊗ X j)
        (insertLeft (X j) (X' j) V V' ≫
          dmap V (rightMate (X j) (X' j) (V ⊗ X j) (X' j ⊗ V') (D.incl j t)) (D.proj j t)) =
      leftTrace (X j) (X' j)
        (D.incl j t ≫ (openIn k (X j) V ∘ₗ closeIn k (X j) (X' j) V) (D.proj j t)) :=
    fun t => rightTrace_insertLeft_dmap (X j) (X' j) V V' (D.incl j t) (D.proj j t)
  rw [iota_prj X' V h (V ⊗ X j) (X' j ⊗ V') D j, Preadditive.comp_sum, rightTrace_sum,
    Finset.sum_congr rfl fun t _ => step t, ← leftTrace_sum,
    D.sum_incl_comp_apply_proj h.orth h.scalar h0 j, leftTrace_smul,
    trace_openIn_comp_closeIn k (X j) (X' j) V d hR]

omit [Fintype ι] in
/-- The left trace of the right kink on the summand `j`: the number of independent morphisms
`𝟙 ⟶ V'` times the right dimension of `X j`, times the left dimension of `X j`. -/
theorem leftTrace_insertRight_iota_prj [Module.Finite k (𝟙_ C ⟶ V')] (h0 : ∀ i, 𝟙 (X i) ≠ 0)
    (j : ι) (d : k) (hR : rightTrace (X j) (X' j) (𝟙 (X j)) = d • 𝟙 (𝟙_ C)) :
    leftTrace (X' j ⊗ V ⊗ X j) ((X' j ⊗ V') ⊗ X j)
        (insertRight (X j) (X' j) V V' ≫ iota X' V h (V' ⊗ X j) (X' j ⊗ V) ≫ prj X X' V j) =
      ((Module.finrank k (𝟙_ C ⟶ V') : k) * d) • leftTrace (X j) (X' j) (𝟙 (X j)) := by
  classical
  obtain ⟨D⟩ := h.decomp (V' ⊗ X j)
  have : Module.Finite k (X j ⟶ V' ⊗ X j) :=
    Module.Finite.equiv (D.inclEquiv h.orth h.scalar h0 j)
  have step : ∀ t : {l : Fin D.n // D.idx l = j},
      leftTrace (X' j ⊗ V ⊗ X j) ((X' j ⊗ V') ⊗ X j)
        (insertRight (X j) (X' j) V V' ≫
          dmap V (rightMate (X j) (X' j) (V' ⊗ X j) (X' j ⊗ V) (D.incl j t)) (D.proj j t)) =
      leftTrace (X j) (X' j)
        ((openOut k (X j) V' ∘ₗ closeOut k (X j) (X' j) V') (D.incl j t) ≫ D.proj j t) := by
    intro t
    rw [leftTrace_insertRight_dmap (X j) (X' j) V V' (D.incl j t) (D.proj j t)]
    simp only [LinearMap.comp_apply, openOut, closeOut, LinearMap.coe_mk, AddHom.coe_mk,
      Category.assoc]
  rw [iota_prj X' V h (V' ⊗ X j) (X' j ⊗ V) D j, Preadditive.comp_sum, leftTrace_sum,
    Finset.sum_congr rfl fun t _ => step t, ← leftTrace_sum,
    D.sum_apply_incl_comp_proj h.orth h.scalar h0 j, leftTrace_smul,
    trace_openOut_comp_closeOut k (X j) (X' j) V' d hR]

variable (T' : C) [ExactPairing (indObj X X' V) T'] [ExactPairing T' (indObj X X' V)]

/-- **The trace of the left kink.** Let `T = ⨁ᵢ X' i ⊗ V ⊗ X i` have a two-sided dual `T'` for
which the mates of the inclusions and projections of the summands agree. The right trace of the
left partial trace of the half-braiding `T ⊗ T ⟶ T ⊗ T` is the number of independent morphisms
`V ⟶ 𝟙` times the sum over the family of the products of the right and left dimensions. -/
theorem rightTrace_leftPartialTrace_sigma [Module.Finite k (V ⟶ 𝟙_ C)] (h0 : ∀ i, 𝟙 (X i) ≠ 0)
    (hinj : ∀ j, MatesAgree (X' j ⊗ V ⊗ X j) ((X' j ⊗ V') ⊗ X j) (indObj X X' V) T'
      (inj X X' V j))
    (hprj : ∀ j, MatesAgree (indObj X X' V) T' (X' j ⊗ V ⊗ X j) ((X' j ⊗ V') ⊗ X j)
      (prj X X' V j))
    (d : ι → k) (hR : ∀ j, rightTrace (X j) (X' j) (𝟙 (X j)) = d j • 𝟙 (𝟙_ C)) :
    rightTrace (indObj X X' V) T'
        (leftPartialTrace (indObj X X' V) T' (sigma X' V h (indObj X X' V) T')) =
      ∑ j, ((Module.finrank k (V ⟶ 𝟙_ C) : k) * d j) • leftTrace (X j) (X' j) (𝟙 (X j)) := by
  rw [rightTrace_eq_sum_of_decomposition (indObj X X' V) T' Finset.univ
    (fun j => X' j ⊗ V ⊗ X j) (fun j => (X' j ⊗ V') ⊗ X j) (prj X X' V) (inj X X' V) hprj
    (prj_inj_total X' V)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Category.assoc, inj_leftPartialTrace_sigma_eq X' V V' h T' j (hinj j), Category.assoc]
  exact rightTrace_insertLeft_iota_prj X' V V' h h0 j (d j) (hR j)

/-- **The trace of the right kink.** Let `T = ⨁ᵢ X' i ⊗ V ⊗ X i` have a two-sided dual `T'` for
which the mates of the inclusions and projections of the summands agree. The left trace of the
right partial trace of the inverse half-braiding `T ⊗ T ⟶ T ⊗ T` is the number of independent
morphisms `𝟙 ⟶ V'` times the sum over the family of the products of the right and left
dimensions. -/
theorem leftTrace_rightPartialTrace_tau [Module.Finite k (𝟙_ C ⟶ V')] (h0 : ∀ i, 𝟙 (X i) ≠ 0)
    (hinj : ∀ j, MatesAgree (X' j ⊗ V ⊗ X j) ((X' j ⊗ V') ⊗ X j) (indObj X X' V) T'
      (inj X X' V j))
    (hprj : ∀ j, MatesAgree (indObj X X' V) T' (X' j ⊗ V ⊗ X j) ((X' j ⊗ V') ⊗ X j)
      (prj X X' V j))
    (d : ι → k) (hR : ∀ j, rightTrace (X j) (X' j) (𝟙 (X j)) = d j • 𝟙 (𝟙_ C)) :
    leftTrace (indObj X X' V) T'
        (rightPartialTrace (indObj X X' V) T' (tau X' V h T' (indObj X X' V))) =
      ∑ j, ((Module.finrank k (𝟙_ C ⟶ V') : k) * d j) • leftTrace (X j) (X' j) (𝟙 (X j)) := by
  rw [leftTrace_eq_sum_of_decomposition (indObj X X' V) T' Finset.univ
    (fun j => X' j ⊗ V ⊗ X j) (fun j => (X' j ⊗ V') ⊗ X j) (prj X X' V) (inj X X' V) hprj
    (prj_inj_total X' V)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Category.assoc, inj_rightPartialTrace_tau_eq X' V V' h T' j (hinj j), Category.assoc]
  exact leftTrace_insertRight_iota_prj X' V V' h h0 j (d j) (hR j)

/-- The left trace of the right partial trace of the half-braiding of `T`: the same value as
for the left kink, by exchanging the order in which the two strands are closed. -/
theorem leftTrace_rightPartialTrace_sigma [Module.Finite k (V ⟶ 𝟙_ C)] (h0 : ∀ i, 𝟙 (X i) ≠ 0)
    (hinj : ∀ j, MatesAgree (X' j ⊗ V ⊗ X j) ((X' j ⊗ V') ⊗ X j) (indObj X X' V) T'
      (inj X X' V j))
    (hprj : ∀ j, MatesAgree (indObj X X' V) T' (X' j ⊗ V ⊗ X j) ((X' j ⊗ V') ⊗ X j)
      (prj X X' V j))
    (d : ι → k) (hR : ∀ j, rightTrace (X j) (X' j) (𝟙 (X j)) = d j • 𝟙 (𝟙_ C)) :
    leftTrace (indObj X X' V) T'
        (rightPartialTrace (indObj X X' V) T' (sigma X' V h (indObj X X' V) T')) =
      ∑ j, ((Module.finrank k (V ⟶ 𝟙_ C) : k) * d j) • leftTrace (X j) (X' j) (𝟙 (X j)) := by
  rw [← rightTrace_leftPartialTrace]
  exact rightTrace_leftPartialTrace_sigma X' V V' h T' h0 hinj hprj d hR

/-- The right trace of the left partial trace of the inverse half-braiding of `T`: the same
value as for the right kink, by exchanging the order in which the two strands are closed. -/
theorem rightTrace_leftPartialTrace_tau [Module.Finite k (𝟙_ C ⟶ V')] (h0 : ∀ i, 𝟙 (X i) ≠ 0)
    (hinj : ∀ j, MatesAgree (X' j ⊗ V ⊗ X j) ((X' j ⊗ V') ⊗ X j) (indObj X X' V) T'
      (inj X X' V j))
    (hprj : ∀ j, MatesAgree (indObj X X' V) T' (X' j ⊗ V ⊗ X j) ((X' j ⊗ V') ⊗ X j)
      (prj X X' V j))
    (d : ι → k) (hR : ∀ j, rightTrace (X j) (X' j) (𝟙 (X j)) = d j • 𝟙 (𝟙_ C)) :
    rightTrace (indObj X X' V) T'
        (leftPartialTrace (indObj X X' V) T' (tau X' V h T' (indObj X X' V))) =
      ∑ j, ((Module.finrank k (𝟙_ C ⟶ V') : k) * d j) • leftTrace (X j) (X' j) (𝟙 (X j)) := by
  rw [rightTrace_leftPartialTrace]
  exact leftTrace_rightPartialTrace_tau X' V V' h T' h0 hinj hprj d hR

end Trace

end CenterInduction
