/-
Loops around an object with a half-braiding, on morphisms out of it and into it.
-/
import Canon.Lemmas.FrobeniusSchur.CenterTurn
import Canon.Lemmas.Pivotal.Linear

/-!
# Loops around an object with a half-braiding: the four kinds

Let `b` be a half-braiding on an object `X` of a monoidal category and `S` an object with a
two-sided dual `S'`.  `Canon.Lemmas.FrobeniusSchur.CenterTurn` defines the loop
`HalfBraiding.loop` of `S` around `X`, closed on the left, on morphisms `X ⟶ T`.  This file adds
its mirror image and the two loops on morphisms `T ⟶ X`:

* `HalfBraiding.rloop b S S' g f : X ⟶ T`, for `f : X ⟶ T` and `g : S ⊗ T ⟶ T ⊗ S`: the strand
  `S` is created on the right of `X`, crosses `X` by the half-braiding, passes `T` through `g`
  above `f`, and is closed by the right partial trace.
* `HalfBraiding.coloop b S S' g h : T ⟶ X`, for `h : T ⟶ X` and `g : S ⊗ T ⟶ T ⊗ S`: the strand
  `S` is created on the left of `T`, passes `T` through `g` below `h`, crosses `X` back by the
  half-braiding, and is closed by the left partial trace.
* `HalfBraiding.rcoloop b S S' g h : T ⟶ X`, for `h : T ⟶ X` and `g : T ⊗ S ⟶ S ⊗ T`: the mirror
  image, with the inverse half-braiding and the right partial trace.

In a category with a cyclic trace, `coloop` is the transpose of `rloop` and `rcoloop` is the
transpose of `loop` for the pairing `(f, h) ↦ tr (f ≫ h)` of `Hom(X, T)` with `Hom(T, X)`.

All four are additive and linear in the morphism; `HalfBraiding.coloopEnd` and
`HalfBraiding.rcoloopEnd` are the linear endomorphisms of `Hom(T, X)`, and
`HalfBraiding.loopEnd`, `HalfBraiding.rloopEnd` those of `Hom(X, T)`.

The loops closed on the right compose as those closed on the left do
(`HalfBraiding.rloop_coupleLeft`, `HalfBraiding.rloop_unit`,
`HalfBraiding.rloop_eq_of_matesAgree`), and in a pivotal category the reverse rotation of the
generalized Frobenius–Schur indicators is such a loop
(`FrobeniusSchur.genIndicator.rotateInv_eq_rloop`), whose `l`-th iterate is the loop of
`V^{⊗l}` through `FrobeniusSchur.regroup V l m` (`FrobeniusSchur.genIndicator.rloop_regroup`).

Two further constructions serve the loops around an induced object `⨁ᵢ Xᵢ' ⊗ P ⊗ Xᵢ`, whose
canonical morphisms `Z' ⊗ P ⊗ Z ⟶ ⨁ᵢ Xᵢ' ⊗ P ⊗ Xᵢ` are those of `Canon.Lemmas.Center.Coend`:

* `CenterInduction.slotStep S S' g c`: from `c : P ⟶ Z' ⊗ P ⊗ Z` and a crossing
  `g : S ⊗ P ⟶ P ⊗ S`, the morphism `P ⟶ (S' ⊗ Z') ⊗ P ⊗ (Z ⊗ S)` that creates `S' ⊗ S` on the
  left of `P`, carries `S` across `P` by `g`, and then applies `c`.
* `CenterInduction.tubeOp Z Z' P P' c`, `CenterInduction.tubeEnd`: the operator on `Hom(Z, 𝟙)`
  that sends `γ` to the closure over `P` of `c` with its `Z'` leg bent down and `γ` applied to
  its `Z` leg.
-/

open CategoryTheory MonoidalCategory

universe w v u

namespace CategoryTheory

namespace HalfBraiding

section Defs

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X : C} (b : HalfBraiding X)

/-- The morphism `X ⟶ T` obtained from `f : X ⟶ T` by letting a strand `S`, closed on the right
with a two-sided dual `S'`, run once around `X` below `f`: it crosses `X` by the half-braiding
`X ⊗ S ⟶ S ⊗ X` and crosses `T` through `g : S ⊗ T ⟶ T ⊗ S`. -/
def rloop (S S' : C) [ExactPairing S S'] [ExactPairing S' S] {T : C} (g : S ⊗ T ⟶ T ⊗ S)
    (f : X ⟶ T) : X ⟶ T :=
  Pivotal.rightPartialTrace S S' ((b.β S).hom ≫ S ◁ f ≫ g)

/-- The morphism `T ⟶ X` obtained from `h : T ⟶ X` by letting a strand `S`, closed on the left
with a two-sided dual `S'`, run once around `X` above `h`: it crosses `T` through
`g : S ⊗ T ⟶ T ⊗ S` and crosses `X` back by the half-braiding `X ⊗ S ⟶ S ⊗ X`. -/
def coloop (S S' : C) [ExactPairing S S'] [ExactPairing S' S] {T : C} (g : S ⊗ T ⟶ T ⊗ S)
    (h : T ⟶ X) : T ⟶ X :=
  Pivotal.leftPartialTrace S S' (g ≫ h ▷ S ≫ (b.β S).hom)

/-- The morphism `T ⟶ X` obtained from `h : T ⟶ X` by letting a strand `S`, closed on the right
with a two-sided dual `S'`, run once around `X` above `h`: it crosses `T` through
`g : T ⊗ S ⟶ S ⊗ T` and crosses `X` back by the inverse half-braiding `S ⊗ X ⟶ X ⊗ S`. -/
def rcoloop (S S' : C) [ExactPairing S S'] [ExactPairing S' S] {T : C} (g : T ⊗ S ⟶ S ⊗ T)
    (h : T ⟶ X) : T ⟶ X :=
  Pivotal.rightPartialTrace S S' (g ≫ S ◁ h ≫ (b.β S).inv)

end Defs

section Linear

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] {X : C} (b : HalfBraiding X)
  (S S' : C) [ExactPairing S S'] [ExactPairing S' S] {T : C}

/-- `HalfBraiding.loop` as a linear endomorphism of `Hom(X, T)`. -/
def loopEnd (g : T ⊗ S ⟶ S ⊗ T) : Module.End k (X ⟶ T) where
  toFun := b.loop S S' g
  map_add' f f' := by
    simp [loop, loopCore, Pivotal.leftPartialTrace_add]
  map_smul' a f := by
    simp [loop, loopCore, Pivotal.leftPartialTrace_smul]

/-- `HalfBraiding.rloop` as a linear endomorphism of `Hom(X, T)`. -/
def rloopEnd (g : S ⊗ T ⟶ T ⊗ S) : Module.End k (X ⟶ T) where
  toFun := b.rloop S S' g
  map_add' f f' := by
    simp [rloop, Pivotal.rightPartialTrace_add]
  map_smul' a f := by
    simp [rloop, Pivotal.rightPartialTrace_smul]

/-- `HalfBraiding.coloop` as a linear endomorphism of `Hom(T, X)`. -/
def coloopEnd (g : S ⊗ T ⟶ T ⊗ S) : Module.End k (T ⟶ X) where
  toFun := b.coloop S S' g
  map_add' f f' := by
    simp [coloop, Pivotal.leftPartialTrace_add]
  map_smul' a f := by
    simp [coloop, Pivotal.leftPartialTrace_smul]

/-- `HalfBraiding.rcoloop` as a linear endomorphism of `Hom(T, X)`. -/
def rcoloopEnd (g : T ⊗ S ⟶ S ⊗ T) : Module.End k (T ⟶ X) where
  toFun := b.rcoloop S S' g
  map_add' f f' := by
    simp [rcoloop, Pivotal.rightPartialTrace_add]
  map_smul' a f := by
    simp [rcoloop, Pivotal.rightPartialTrace_smul]

end Linear

end HalfBraiding

end CategoryTheory

namespace CenterInduction

section Slot

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- From `c : P ⟶ Z' ⊗ P ⊗ Z` and a crossing `g : S ⊗ P ⟶ P ⊗ S`, the morphism
`P ⟶ (S' ⊗ Z') ⊗ P ⊗ (Z ⊗ S)` that creates `S' ⊗ S` on the left of `P` by the coevaluation,
carries `S` across `P` by `g`, and applies `c` to `P`. -/
def slotStep (S S' : C) [ExactPairing S' S] {P Z Z' : C} (g : S ⊗ P ⟶ P ⊗ S)
    (c : P ⟶ Z' ⊗ P ⊗ Z) : P ⟶ (S' ⊗ Z') ⊗ P ⊗ (Z ⊗ S) :=
  (λ_ P).inv ≫ η_ S' S ▷ P ≫ (α_ S' S P).hom ≫ S' ◁ (g ≫ c ▷ S) ⊗≫ 𝟙 _

/-- The operator on `Hom(Z, 𝟙)` attached to `c : P ⟶ Z' ⊗ P ⊗ Z`: a morphism `γ : Z ⟶ 𝟙` is
sent to the composite `Z ⟶ Z ⊗ P ⊗ P' ⟶ Z ⊗ (Z' ⊗ P ⊗ Z) ⊗ P' ⟶ P ⊗ Z ⊗ P' ⟶ P ⊗ P' ⟶ 𝟙` of the
coevaluation of `P`, the morphism `c`, the evaluation `Z ⊗ Z' ⟶ 𝟙`, the morphism `γ`, and the
evaluation `P ⊗ P' ⟶ 𝟙`. -/
def tubeOp (Z Z' P P' : C) [ExactPairing Z' Z] [ExactPairing P P'] [ExactPairing P' P]
    (c : P ⟶ Z' ⊗ P ⊗ Z) (γ : Z ⟶ 𝟙_ C) : Z ⟶ 𝟙_ C :=
  (ρ_ Z).inv ≫ Z ◁ η_ P P' ≫ Z ◁ c ▷ P' ⊗≫ ε_ Z' Z ▷ (P ⊗ Z ⊗ P') ⊗≫ P ◁ γ ▷ P' ⊗≫ ε_ P' P

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- `CenterInduction.tubeOp` as a linear endomorphism of `Hom(Z, 𝟙)`. -/
def tubeEnd (Z Z' P P' : C) [ExactPairing Z' Z] [ExactPairing P P'] [ExactPairing P' P]
    (c : P ⟶ Z' ⊗ P ⊗ Z) : Module.End k (Z ⟶ 𝟙_ C) where
  toFun := tubeOp Z Z' P P' c
  map_add' γ γ' := by
    simp [tubeOp, monoidalComp]
  map_smul' a γ := by
    simp [tubeOp, monoidalComp]

end Slot

end CenterInduction

namespace CategoryTheory

namespace HalfBraiding

section Compose

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X : C} (b : HalfBraiding X)

/-- Composition of loops closed on the right: the loop of `L₁ ⊗ L₂` through
`Pivotal.coupleLeft g₁ g₂`, closed with the tensor pairings, is the loop of `L₂` through `g₂`
followed by the loop of `L₁` through `g₁`. -/
theorem rloop_coupleLeft {P : C} (L₁ L₁' L₂ L₂' : C) [ExactPairing L₁ L₁'] [ExactPairing L₁' L₁]
    [ExactPairing L₂ L₂'] [ExactPairing L₂' L₂] (g₁ : L₁ ⊗ P ⟶ P ⊗ L₁) (g₂ : L₂ ⊗ P ⟶ P ⊗ L₂)
    (f : X ⟶ P) :
    b.rloop (L₁ ⊗ L₂) (L₂' ⊗ L₁') (Pivotal.coupleLeft g₁ g₂) f =
      b.rloop L₁ L₁' g₁ (b.rloop L₂ L₂' g₂ f) := by
  have key : (α_ X L₁ L₂).hom ≫ ((b.β (L₁ ⊗ L₂)).hom ≫ (L₁ ⊗ L₂) ◁ f ≫
        Pivotal.coupleLeft g₁ g₂) ≫ (α_ P L₁ L₂).inv =
      (b.β L₁).hom ▷ L₂ ≫ ((α_ L₁ X L₂).hom ≫ L₁ ◁ ((b.β L₂).hom ≫ L₂ ◁ f ≫ g₂) ≫
        (α_ L₁ P L₂).inv) ≫ g₁ ▷ L₂ := by
    dsimp only [Pivotal.coupleLeft]
    rw [b.monoidal]
    monoidal
  dsimp only [rloop]
  rw [Pivotal.rightPartialTrace_tensor, key, Pivotal.rightPartialTrace_comp_left,
    Pivotal.rightPartialTrace_comp_right, Pivotal.rightPartialTrace_whiskerLeft]

/-- The loop closed on the right does not depend on the two-sided dual that closes it: two
duals for which the two mates of the identity agree give the same loop. -/
theorem rloop_eq_of_matesAgree (L L' L'' : C) [ExactPairing L L'] [ExactPairing L' L]
    [ExactPairing L L''] [ExactPairing L'' L] (h : Pivotal.MatesAgree L L' L L'' (𝟙 L)) {P : C}
    (g : L ⊗ P ⟶ P ⊗ L) (f : X ⟶ P) : b.rloop L L' g f = b.rloop L L'' g f :=
  Pivotal.rightPartialTrace_eq_of_matesAgree L L' L'' h _

/-- The loop of the unit object, as its own dual and closed on the right, through the unitors
does nothing. -/
theorem rloop_unit {P : C} (f : X ⟶ P) :
    b.rloop (𝟙_ C) (𝟙_ C) ((λ_ P).hom ≫ (ρ_ P).inv) f = f := by
  have hη : η_ (𝟙_ C) (𝟙_ C) = (ρ_ (𝟙_ C)).inv := rfl
  have hε : ε_ (𝟙_ C) (𝟙_ C) = (ρ_ (𝟙_ C)).hom := rfl
  dsimp only [rloop, Pivotal.rightPartialTrace]
  rw [b.β_unit_hom, hη, hε]
  monoidal

end Compose

end HalfBraiding

end CategoryTheory

namespace FrobeniusSchur

namespace genIndicator

open BraidRep

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

attribute [local instance] PivotalCategoryB.leftDualPairing

/-- The reverse rotation of the generalized Frobenius–Schur indicators is the loop of `V`
around `X`, closed on the right with the two-sided dual `Vᘁ` that the pivotal structure gives,
through the reassociation `V ⊗ V^{⊗m} ≅ V^{⊗m} ⊗ V`. -/
theorem rotateInv_eq_rloop (X : Center C) (V : C) (m : ℕ) (f : X.1 ⟶ tensorPow V m) :
    rotateInv X V m f = X.2.rloop V (Vᘁ : C) (tensorPowShift V m).inv f := by
  unfold rotateInv
  dsimp only [HalfBraiding.rloop, Pivotal.rightPartialTrace]
  rw [PivotalCategoryB.leftDualPairing_evaluation]

/-- The `l`-th iterate of the reverse rotation on `Hom(X, V^{⊗m})` is the loop of `V^{⊗l}`
around `X`, closed on the right, through the reassociation
`V^{⊗l} ⊗ V^{⊗m} ≅ V^{⊗m} ⊗ V^{⊗l}`. -/
theorem rloop_regroup (X : Center C) (V : C) (m l : ℕ) (f : X.1 ⟶ tensorPow V m) :
    X.2.rloop (tensorPow V l) ((tensorPow V l)ᘁ : C) (regroup V l m) f =
      (rotateInv X V m)^[l] f := by
  induction l generalizing f with
  | zero =>
    rw [regroup_zero_left, Function.iterate_zero_apply]
    exact (@HalfBraiding.rloop_eq_of_matesAgree C _ _ X.1 X.2 (𝟙_ C) (𝟙_ C) _ _ _
      (RightRigidCategory.rightDual (𝟙_ C)).exact (PivotalCategoryB.leftDualPairing (𝟙_ C))
      PivotalCategoryB.matesAgree_id_unit _ _ f).symm.trans (X.2.rloop_unit f)
  | succ l ih =>
    rw [regroup_succ_left, Function.iterate_succ_apply', ← ih, rotateInv_eq_rloop]
    have h := PivotalCategoryB.matesAgree_id_tensor
      (CenterInduction.matesAgree_id V (Vᘁ : C))
      (CenterInduction.matesAgree_id (tensorPow V l) ((tensorPow V l)ᘁ : C))
    exact (X.2.rloop_eq_of_matesAgree (V ⊗ tensorPow V l) (((tensorPow V l)ᘁ : C) ⊗ (Vᘁ : C))
      ((V ⊗ tensorPow V l)ᘁ : C) h _ f).symm.trans
      (X.2.rloop_coupleLeft V (Vᘁ : C) (tensorPow V l) ((tensorPow V l)ᘁ : C) _ _ f)

end genIndicator

end FrobeniusSchur
