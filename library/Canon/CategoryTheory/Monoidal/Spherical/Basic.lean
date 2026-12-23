import Canon.CategoryTheory.Monoidal.Graphical.Pivotal
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.SesquilinearForm.Basic


/-!
# Traces, dimensions and sphericity in a pivotal category

In a left rigid monoidal category `C` with a pivotal structure `pivot A : A ≅ ᘁᘁA`, an
endomorphism `f` of an object `A` closes up to an endomorphism of the unit object in two ways,
according to the side on which the returning strand passes.

## Main definitions

* `PivotalCategory.leftTrace f` is the composite `𝟙 ⟶ ᘁA ⊗ A ⟶ ᘁA ⊗ ᘁᘁA ⟶ 𝟙`, and
  `PivotalCategory.rightTrace f` is the composite `𝟙 ⟶ ᘁᘁA ⊗ ᘁA ⟶ A ⊗ ᘁA ⟶ 𝟙`. The letters
  are those of Barrett and Westbury; Müger letters the two traces the other way round.
* `PivotalCategory.leftDim A` and `PivotalCategory.rightDim A` are the two traces of `𝟙 A`.
* `PivotalCategory.IsSpherical C` says that the two traces of every endomorphism agree.
* `PivotalCategory.tracePairing k A B` is the pairing `(f, g) ↦ leftTrace (f ≫ g)` of
  `A ⟶ B` with `B ⟶ A`, for `C` linear over a commutative semiring `k`.
* `PivotalCategory.IsAdditiveSpherical C k` adds to sphericity that `End (𝟙_ C)` is `k` and
  that the spaces of morphisms are finite dimensional, and
  `PivotalCategory.IsNondegenerateSpherical C k` adds that every trace pairing is
  nondegenerate.
* `AutonomousSignature.evalPath v β p` is the value in `C` of a pivotal diagram `p`, a path
  of layers of caps, cups and boxes, for a colouring `v` of the wires and values `β` of the
  boxes.
* `ObjectProperty.IsSphericalSubcategory P` says that the class `P` of objects is closed under
  binary products, tensor products and duals.
-/

noncomputable section

namespace CategoryTheory

open MonoidalCategory PivotalCategory

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [LeftRigidCategory C]
  [PivotalCategory C]

namespace PivotalCategory

/-- The left trace of an endomorphism `f` of an object `A` of a pivotal category: the
endomorphism `𝟙 ⟶ ᘁA ⊗ A ⟶ ᘁA ⊗ ᘁᘁA ⟶ 𝟙` of the unit object that closes `f`, followed by
the pivotal isomorphism, into a loop whose returning strand `ᘁA` stands on the left of `f`.

See more: muger-subfactors-categories-i p.9
See more: muger-subfactors-categories-i p.8
See more: barrett-westbury-pl-invariants p.5
See more: barrett-westbury-pl-invariants p.5
Convention: the letters L and R follow Barrett–Westbury, Definition 2.4, where tr_L is `e → â ⊗ a → â ⊗ a → e` with `f` on the right factor; Müger letters the traces the other way, and his tr_L, with `s` on the left factor of `X ⊗ X̄`, is `rightTrace`. -/
def leftTrace {A : C} (f : A ⟶ A) : 𝟙_ C ⟶ 𝟙_ C :=
  η_ (ᘁA) A ≫ (ᘁA) ◁ (f ≫ (pivot A).hom) ≫ ε_ (ᘁ(ᘁA)) (ᘁA)

/-- The right trace of an endomorphism `f` of an object `A` of a pivotal category: the
endomorphism `𝟙 ⟶ ᘁᘁA ⊗ ᘁA ⟶ A ⊗ ᘁA ⟶ 𝟙` of the unit object that closes `f`, preceded by
the inverse of the pivotal isomorphism, into a loop whose returning strand `ᘁA` stands on the
right of `f`.

See more: egno-tensor-categories p.237 -/
def rightTrace {A : C} (f : A ⟶ A) : 𝟙_ C ⟶ 𝟙_ C :=
  η_ (ᘁ(ᘁA)) (ᘁA) ≫ ((pivot A).inv ≫ f) ▷ (ᘁA) ≫ ε_ (ᘁA) A

/-- The left dimension of an object `A` of a pivotal category: the left trace of its identity.
In a spherical category it is the quantum dimension of `A`.

See more: barrett-westbury-pl-invariants p.6 -/
def leftDim (A : C) : 𝟙_ C ⟶ 𝟙_ C := leftTrace (𝟙 A)

/-- The right dimension of an object `A` of a pivotal category: the right trace of its
identity. In a spherical category it is equal to `leftDim A`, the quantum dimension of `A`.

See more: barrett-westbury-pl-invariants p.6
Convention: the source defines the quantum dimension in a spherical category, where this is its `dim_q(a) = tr_L(1_a)` because the two traces agree; in a pivotal category that is not spherical, outside the source's setting, the value is the right trace of the identity. -/
def rightDim (A : C) : 𝟙_ C ⟶ 𝟙_ C := rightTrace (𝟙 A)

variable (C) in
/-- A pivotal category is spherical if the left and the right trace of every endomorphism
agree. For the identity of an object `A` this says that `A` and its dual `ᘁA` have the same
dimension.

See more: egno-tensor-categories p.92
See more: egno-tensor-categories p.92
Convention: sphericity is asked in the form of Barrett–Westbury, Definition 2.5, `tr_L(f) = tr_R(f)` for every endomorphism `f`; for `f = 1` it is the source's `dim(V) = dim(V*)`, and by EGNO, Theorem 4.7.15, a spherical structure on a tensor category satisfies it for every `f`. -/
class IsSpherical : Prop where
  leftTrace_eq_rightTrace {A : C} (f : A ⟶ A) : leftTrace f = rightTrace f

section Linear

variable (k : Type w) [CommSemiring k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- The trace pairing of the morphisms `A ⟶ B` with the morphisms `B ⟶ A` in a pivotal
category with a bi-additive tensor product: the map `(f, g) ↦ leftTrace (f ≫ g)` with values
in the endomorphisms of the unit object, bilinear over a commutative semiring `k` of scalars.

See more: barrett-westbury-pl-invariants p.7
Convention: the scalars `k` are any commutative semiring over which the category and its tensor product are linear, the integers always being one; the source's field `F = End (𝟙)` is such a `k` in an additive spherical category, by `c ↦ c • 𝟙`. -/
def tracePairing (A B : C) : (A ⟶ B) →ₗ[k] (B ⟶ A) →ₗ[k] (𝟙_ C ⟶ 𝟙_ C) :=
  LinearMap.mk₂ k (fun f g => leftTrace (f ≫ g))
    (by intros; simp only [leftTrace, Preadditive.add_comp, Category.assoc,
      MonoidalPreadditive.whiskerLeft_add, whiskerLeft_comp, Preadditive.comp_add])
    (by intros; simp only [leftTrace, Linear.smul_comp, Category.assoc,
      MonoidalLinear.whiskerLeft_smul, whiskerLeft_comp, Linear.comp_smul])
    (by intros; simp only [leftTrace, Preadditive.comp_add, Preadditive.add_comp, Category.assoc,
      MonoidalPreadditive.whiskerLeft_add, whiskerLeft_comp])
    (by intros; simp only [leftTrace, Linear.comp_smul, Linear.smul_comp, Category.assoc,
      MonoidalLinear.whiskerLeft_smul, whiskerLeft_comp])

end Linear

section Linear

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

variable (C) in
/-- A pivotal category `C` that is linear over a field `k`, with a bilinear tensor product, is
an additive spherical category over `k` if it is spherical, every endomorphism of the unit
object is a unique multiple `c • 𝟙` of the identity with `c` in `k`, and all spaces of
morphisms are finite dimensional over `k`.

See more: barrett-westbury-pl-invariants p.6
See more: barrett-westbury-pl-invariants p.5 -/
class IsAdditiveSpherical [MonoidalPreadditive C] [MonoidalLinear k C] : Prop
    extends IsSpherical C where
  bijective_smul_id : Function.Bijective fun c : k => c • 𝟙 (𝟙_ C)
  finiteDimensional_hom (X Y : C) : FiniteDimensional k (X ⟶ Y)

variable (C) in
/-- An additive spherical category over `k` is nondegenerate if the trace pairing of `A ⟶ B`
with `B ⟶ A` is nondegenerate for all objects `A` and `B`: a morphism on either side that
pairs to zero with every morphism on the other side is zero.

See more: barrett-westbury-pl-invariants p.7 -/
class IsNondegenerateSpherical : Prop extends IsAdditiveSpherical C k where
  nondegenerate (A B : C) : (tracePairing k A B).Nondegenerate

end Linear

/-- The object carried by a wire of colour `a` and parity `n`: the object `a` for the parity
`0` and its left dual `ᘁa` for the parity `1`. -/
def wireObj (a : C) (n : ZMod 2) : C := if n = 0 then a else ᘁa

/-- The exact pairing of the wire of colour `a` and parity `n + 1` with the wire of parity
`n`: the pairing of `ᘁa` with `a` for `n = 0`, and for `n = 1` the pairing of `a` with `ᘁa`
that the pivotal isomorphism `a ≅ ᘁᘁa` gives. -/
@[instance_reducible]
def wirePairing (a : C) (n : ZMod 2) : ExactPairing (wireObj a (n + 1)) (wireObj a n) :=
  if h : n = 0 then
    have e₁ : wireObj a (n + 1) = ᘁa := by subst h; exact if_neg (by decide)
    exactPairingCongr (eqToIso e₁) (eqToIso (if_pos h : wireObj a n = a))
  else
    have e₁ : wireObj a (n + 1) = a := if_pos (by revert n; decide)
    letI := exactPairingCongrLeft (Y := ᘁa) (pivot a)
    exactPairingCongr (eqToIso e₁) (eqToIso (if_neg h : wireObj a n = ᘁa))

/-- The object of a word of wires, for a colouring `v` of the labels by objects of `C`: the
tensor product of the objects of its wires, bracketed to the right and ending in the unit
object. -/
def wordObj {X : Type*} (v : X → C) : List (X × ZMod 2) → C
  | [] => 𝟙_ C
  | w :: l => wireObj (v w.1) w.2 ⊗ wordObj v l

/-- The object of a concatenation of two words of wires is isomorphic to the tensor product of
the objects of the two words. -/
def wordObjAppendIso {X : Type*} (v : X → C) :
    (l₁ l₂ : List (X × ZMod 2)) → wordObj v (l₁ ++ l₂) ≅ wordObj v l₁ ⊗ wordObj v l₂
  | [], _ => (λ_ _).symm
  | _ :: l₁, l₂ => whiskerLeftIso _ (wordObjAppendIso v l₁ l₂) ≪≫ (α_ _ _ _).symm

end PivotalCategory

namespace AutonomousSignature

variable {S : AutonomousSignature.{w}} (v : S.Obj → C)
  (β : ∀ h : S.Hom, wordObj v (S.dom h).pivotalLabels ⟶ wordObj v (S.cod h).pivotalLabels)

/-- The value of a generator of pivotal diagrams in `C`, for a colouring `v` of the wires and
values `β` of the boxes: a box has its value `β`, a cap is the coevaluation and a cup is the
evaluation of the pairing `wirePairing` of its two wires. -/
def evalGenerator : (g : S.Generator (ZMod 2)) →
    wordObj v (g.dom AutonomousObjTerm.pivotalLabels) ⟶
      wordObj v (g.cod AutonomousObjTerm.pivotalLabels)
  | .box h => β h
  | .cap x n => (wirePairing (v x) n).coevaluation' ≫ _ ◁ (ρ_ _).inv
  | .cup x n => _ ◁ (ρ_ _).hom ≫ (wirePairing (v x) n).evaluation'

/-- The value of a layer of a pivotal diagram in `C`: the value of its generator, tensored
with the identities of the words of wires below and above it. -/
def evalLayer {x y : S.LabelledBoundary AutonomousObjTerm.pivotalLabels}
    (ℓ : S.LabelledLayer AutonomousObjTerm.pivotalLabels x y) :
    wordObj v x.word ⟶ wordObj v y.word :=
  eqToHom (congrArg (wordObj v) ℓ.src) ≫ (wordObjAppendIso v _ ℓ.above).hom ≫
    (wordObjAppendIso v ℓ.below _).hom ▷ _ ≫ (_ ◁ evalGenerator v β ℓ.gen) ▷ _ ≫
    (wordObjAppendIso v ℓ.below _).inv ▷ _ ≫ (wordObjAppendIso v _ ℓ.above).inv ≫
    eqToHom (congrArg (wordObj v) ℓ.tgt.symm)

/-- The value of a pivotal diagram in `C`, for a colouring `v` of the wires and values `β` of
the boxes: the composite of the values of its layers. -/
def evalPath {x : S.LabelledBoundary AutonomousObjTerm.pivotalLabels} :
    {y : S.LabelledBoundary AutonomousObjTerm.pivotalLabels} → Quiver.Path x y →
      (wordObj v x.word ⟶ wordObj v y.word)
  | _, .nil => 𝟙 _
  | _, .cons p ℓ => evalPath p ≫ evalLayer v β ℓ

end AutonomousSignature

/-- A class `P` of objects of a pivotal category is a spherical subcategory if it is closed
under binary products, under tensor products and under left duals.

See more: standard textbooks -/
structure ObjectProperty.IsSphericalSubcategory (P : ObjectProperty C) : Prop where
  isClosedUnderBinaryProducts : P.IsClosedUnderBinaryProducts
  tensorLE : P.TensorLE P P
  leftDual_mem {X : C} : P X → P (ᘁX)

end CategoryTheory
