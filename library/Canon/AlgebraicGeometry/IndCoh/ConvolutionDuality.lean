import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
import Mathlib.CategoryTheory.Monoidal.Cartesian.Comon_
import Mathlib.CategoryTheory.Monoidal.CommMon_
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

universe v u v₂ u₂

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite

namespace AlgebraicGeometry

/-- `QCoh` on a cartesian category `C` of affine DG schemes with values in the braided
monoidal category `𝒟`: `QCoh_*`, `f ↦ f_*`, and `QCoh^*`, `f ↦ f^*`, with the same values
`S ↦ QCoh(S)`, both lax monoidal by the same external product
`⊠ : QCoh(S) ⊗ QCoh(T) → QCoh(S × T)` and the same unit `k → QCoh(pt)` (10.5), `QCoh^*` lax
braided (`⊠` commutes with the swap `S × T ≅ T × S`).
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §10.3.2, unnumbered.
Catalogue: rt-def-qcoh-conv-qcoh-ptw. -/
structure QCohPushPull (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C]
    [BraidedCategory C] (𝒟 : Type u₂) [Category.{v₂} 𝒟] [MonoidalCategory 𝒟]
    [BraidedCategory 𝒟] where
  /-- `QCoh_*`: `S ↦ QCoh(S)`, `f ↦ f_*`. -/
  push : C ⥤ 𝒟
  [pushLaxMonoidal : push.LaxMonoidal]
  /-- `QCoh^*`: `S ↦ QCoh(S)`, `f ↦ f^*`. -/
  pull : Cᵒᵖ ⥤ 𝒟
  [pullLaxBraided : pull.LaxBraided]
  pull_obj (S : C) : pull.obj (op S) = push.obj S
  /-- Both have the same unit `k → QCoh(pt)`. -/
  ε_pull : Functor.LaxMonoidal.ε pull =
    Functor.LaxMonoidal.ε push ≫ eqToHom (pull_obj (𝟙_ C)).symm
  /-- Both are monoidal by the same `⊠`. -/
  μ_pull (S T : C) : Functor.LaxMonoidal.μ pull (op S) (op T) =
    eqToHom (congrArg₂ (· ⊗ ·) (pull_obj S) (pull_obj T)) ≫ Functor.LaxMonoidal.μ push S T ≫
      eqToHom (pull_obj (S ⊗ T)).symm

attribute [instance] QCohPushPull.pushLaxMonoidal QCohPushPull.pullLaxBraided

namespace QCohPushPull

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {𝒟 : Type u₂} [Category.{v₂} 𝒟] [MonoidalCategory 𝒟] [BraidedCategory 𝒟]
  (Q : QCohPushPull C 𝒟)

/-- `QCoh(G)_conv`: `QCoh(G)` with the convolution monoidal structure of an algebra object `G` of
affine DG schemes, the image of `G` under the monoidal `QCoh_*`: `F ⋆ F' = m_*(F ⊠ F')`, unit
`e_* k`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §10.3.2, unnumbered.
Catalogue: rt-def-qcoh-conv-qcoh-ptw. -/
noncomputable def convolution (G : C) [MonObj G] : Mon 𝒟 :=
  Q.push.mapMon.obj (Mon.mk G)

/-- `QCoh(S)_ptw`: `QCoh(S)` with the pointwise symmetric monoidal structure,
`F ⊗ F' = Δ^*(F ⊠ F')`, unit `O_S = p^* k`: the image under the lax braided `QCoh^*` of `S` with
its diagonal comonoid structure, a commutative monoid of `Cᵒᵖ` (the diagonal is cocommutative).
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §10.3.2, unnumbered.
Catalogue: rt-def-qcoh-conv-qcoh-ptw. -/
noncomputable def pointwise (S : C) : CommMon 𝒟 :=
  letI : MonObj (op S) := Comon.ComonToMonOpOpObjMon ((cartesianComon C).obj S)
  letI : IsCommMonObj (op S) := ⟨Quiver.Hom.unop_inj (by
    change lift (𝟙 S) (𝟙 S) ≫ (β_ S S).hom = lift (𝟙 S) (𝟙 S)
    simp only [lift_braiding_hom])⟩
  Q.pull.mapCommMon.obj (CommMon.mk (op S))

end QCohPushPull

end AlgebraicGeometry

namespace CategoryTheory

variable {𝒟 : Type u₂} [Category.{v₂} 𝒟] [MonoidalCategory 𝒟]

/-- The pairing `c ∘ mult : A ⊗ A ⟶ 𝟙` of a monoid object `A` with a functional
`c : A ⟶ 𝟙`; for `c = 𝟙_A^R = Hom_A(𝟙_A, -)`, `(a, b) ↦ Hom_A(𝟙_A, a ⊗ b)`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture III, §1.4.2–1.4.3,
unnumbered.
Catalogue: rt-def-two-canonical-self-dualities-l-r-rigid-monoidal-category-l-r. -/
def MonObj.counitPairing (A : 𝒟) [MonObj A] (c : A ⟶ 𝟙_ 𝒟) : A ⊗ A ⟶ 𝟙_ 𝒟 :=
  MonObj.mul ≫ c

/-- A Frobenius-type self-duality of a monoid object `A`: any `u : 𝟙 ⟶ A ⊗ A` and
`c : A ⟶ 𝟙` with the zig-zag identities exhibiting `A` as its own dual with unit `u` and counit
`c ∘ mult` (a Frobenius form on `A`). It is a chosen datum, not a property: it implies no
rigidity, and it is not unique (e.g. `(r⁻¹ u, r c)` for an invertible scalar `r`). For a rigid
monoidal DG category `A` the source's datum is `(mult^R(𝟙_A), 𝟙_A^R)`, which this structure
does not single out.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture III, §1.4.2–1.4.3,
unnumbered.
Catalogue: rt-def-two-canonical-self-dualities-l-r-rigid-monoidal-category-l-r. -/
structure MonObj.FrobeniusSelfDuality (A : 𝒟) [MonObj A] where
  /-- The unit `u ∈ A ⊗ A` (`mult^R(𝟙_A)` in the source's setting). -/
  unit : 𝟙_ 𝒟 ⟶ A ⊗ A
  /-- The functional `c : A → 𝟙` (`𝟙_A^R = Hom_A(𝟙_A, -)` in the source's setting). -/
  counit : A ⟶ 𝟙_ 𝒟
  coevaluation_evaluation : A ◁ unit ≫ (α_ A A A).inv ≫ MonObj.counitPairing A counit ▷ A =
    (ρ_ A).hom ≫ (λ_ A).inv
  evaluation_coevaluation : unit ▷ A ≫ (α_ A A A).hom ≫ A ◁ MonObj.counitPairing A counit =
    (λ_ A).hom ≫ (ρ_ A).inv

/-- The former name of `MonObj.FrobeniusSelfDuality`, which claimed a rigidity the
structure does not carry.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture III, §1.4.2–1.4.3,
unnumbered.
Catalogue: rt-def-two-canonical-self-dualities-l-r-rigid-monoidal-category-l-r. -/
@[deprecated MonObj.FrobeniusSelfDuality (since := "2026-11-05")]
alias MonObj.RigidSelfDuality := MonObj.FrobeniusSelfDuality

namespace MonObj.FrobeniusSelfDuality

variable {A : 𝒟} [MonObj A] (R : FrobeniusSelfDuality A)

/-- A Frobenius self-duality as an exact pairing of `A` with itself.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture III, §1.4.2–1.4.3,
unnumbered.
Catalogue: rt-def-two-canonical-self-dualities-l-r-rigid-monoidal-category-l-r. -/
@[instance_reducible]
def toExactPairing : ExactPairing A A where
  coevaluation' := R.unit
  evaluation' := MonObj.counitPairing A R.counit
  coevaluation_evaluation' := R.coevaluation_evaluation
  evaluation_coevaluation' := R.evaluation_coevaluation

/-- The Frobenius comultiplication `A ⟶ A ⊗ A`, `a ↦ u₁ ⊗ u₂ a` (`mult^R` in the
source's setting), with counit `c`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture III, §1.4.2–1.4.3,
unnumbered.
Catalogue: rt-def-two-canonical-self-dualities-l-r-rigid-monoidal-category-l-r. -/
def comul : A ⟶ A ⊗ A :=
  (λ_ A).inv ≫ R.unit ▷ A ≫ (α_ A A A).hom ≫ A ◁ MonObj.mul

/-- The multiplication of `A^∨` dual to the Frobenius comultiplication: the right adjoint mate
of `comul : A ⟶ A ⊗ A`, the right dual of `A ⊗ A` being `A^∨ ⊗ A^∨` by `ExactPairing.tensor`.
Its monoid laws (with `dualOne`) are not proved here.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture III, §1.4.2–1.4.3,
unnumbered.
Catalogue: rt-def-two-canonical-self-dualities-l-r-rigid-monoidal-category-l-r. -/
def dualMul {D : 𝒟} (p : ExactPairing A D) : D ⊗ D ⟶ D :=
  letI : HasRightDual A := ⟨D⟩
  letI : HasRightDual (A ⊗ A) := ⟨D ⊗ D⟩
  R.comulᘁ

/-- The unit of `A^∨` dual to the Frobenius counit: the right adjoint mate of `c : A ⟶ 𝟙`, the
right dual of `𝟙` being `𝟙`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture III, §1.4.2–1.4.3,
unnumbered.
Catalogue: rt-def-two-canonical-self-dualities-l-r-rigid-monoidal-category-l-r. -/
def dualOne {D : 𝒟} (p : ExactPairing A D) : 𝟙_ 𝒟 ⟶ D :=
  letI : HasRightDual A := ⟨D⟩
  R.counitᘁ

/-- `ψ^r : A ≅ A^∨` relative to the datum `(u, c)`, for a dual `A^∨` with unit in `A ⊗ A^∨`:
the identification for which `(id ⊗ ψ^r)(u)` is the duality unit (uniqueness of right duals).
It is the source's `ψ^r` only for the source's datum `u = mult^R(𝟙_A)`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture III, §1.4.2–1.4.3,
unnumbered.
Catalogue: rt-def-two-canonical-self-dualities-l-r-rigid-monoidal-category-l-r. -/
def psiRight {D : 𝒟} (p : ExactPairing A D) : A ≅ D :=
  rightDualIso R.toExactPairing p

variable [SymmetricCategory 𝒟]

/-- `ψ^l : A ≅ A^∨` relative to the datum `(u, c)`, in a symmetric `𝒟`: the identification for
which `(ψ^l ⊗ id)(u)` is the duality unit of `A^∨ ⊗ A` (the unit of `A ⊗ A^∨` braided;
uniqueness of left duals). It is the source's `ψ^l` only for the source's datum
`u = mult^R(𝟙_A)`. The symmetry is needed: for a non-symmetric braiding `ψ^l` is not
multiplicative.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture III, §1.4.2–1.4.3,
unnumbered.
Catalogue: rt-def-two-canonical-self-dualities-l-r-rigid-monoidal-category-l-r. -/
def psiLeft {D : 𝒟} (p : ExactPairing A D) : A ≅ D :=
  leftDualIso R.toExactPairing (BraidedCategory.exactPairing_swap A D)

/-- `ψ^{l→r} = (ψ^r)⁻¹ ∘ ψ^l`, a self-equivalence of `A`, relative to the datum `(u, c)`, in a
symmetric `𝒟` (for a non-symmetric braiding it is not a monoid automorphism).
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture III, §1.4.2–1.4.3,
unnumbered.
Catalogue: rt-def-two-canonical-self-dualities-l-r-rigid-monoidal-category-l-r. -/
def psiLeftRight {D : 𝒟} (p : ExactPairing A D) : A ≅ A :=
  R.psiLeft p ≪≫ (R.psiRight p).symm

end MonObj.FrobeniusSelfDuality

/-- For `X` with a right dual `Xᘁ` carrying a monoid structure and a Frobenius
self-duality `R`, `X` with the monoid structure of `Xᘁ` transported along `ψ^l : Xᘁ ≅ X`
relative to `R` (the comparison of `Xᘁ`, left dual of itself by `R`, with `X`, left dual of `Xᘁ`
by the given unit of `X ⊗ Xᘁ`). `QCoh(G)_convL` is this for `X = QCoh(G)`, once the monoid
structure of `QCoh(G)^∨` dual to `m^*` is available; the monoid structure and `R` are
parameters here, not derived.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §11.1.1, unnumbered.
Catalogue: rt-def-qcoh-convl. -/
noncomputable def MonObj.FrobeniusSelfDuality.leftDualMon {X : 𝒟} [HasRightDual X] [MonObj Xᘁ]
    (R : FrobeniusSelfDuality Xᘁ) : Mon 𝒟 :=
  letI := MonObj.ofIso (leftDualIso R.toExactPairing (inferInstance : ExactPairing X Xᘁ))
  Mon.mk X

end CategoryTheory
