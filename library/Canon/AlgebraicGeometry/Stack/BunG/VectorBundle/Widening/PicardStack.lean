import Canon.AlgebraicGeometry.Stack.BunG.VectorBundle
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.Proper

noncomputable section

open CategoryTheory Limits
open MonoidalCategory AlgebraicGeometry
open Pseudofunctor

namespace AlgebraicGeometry
namespace Pic.WideningProbe

attribute [-instance]
  CoGrothendieck.categoryStruct

/-- The field `ℚ`, bundled as an object of `CommRingCat`.

Catalogue: rt-con-picard-stack. -/
abbrev ringQ :
    CommRingCat.{0} :=
  .of ℚ

/-- The polynomial ring `ℚ[x]`, whose spectrum is the affine line.

Catalogue: rt-con-picard-stack. -/
abbrev ringA1 :
    CommRingCat.{0} :=
  .of (Polynomial ℚ)

/-- The structure morphism `𝔸¹_ℚ → Spec ℚ` of the affine line.

Catalogue: rt-con-picard-stack. -/
abbrev affineLine :
    Spec ringA1 ⟶ Spec ringQ :=
  Spec.map <| CommRingCat.ofHom <| algebraMap ℚ (Polynomial ℚ)

/-- `Spec ℚ` over itself, used as the test scheme `T`.

Catalogue: rt-con-picard-stack. -/
abbrev baseT :
    Over (Spec ringQ) :=
  Over.mk (𝟙 _)

/-- The fibre product `X ×_S T`, here a copy of `𝔸¹_ℚ`.

Catalogue: rt-con-picard-stack. -/
abbrev curveT :
    Over (Spec ringA1) :=
  Over.pullback affineLine |>.obj baseT

section Trivial

open scoped MonObj
open CartesianMonoidalCategory

variable {D : Type*} [Category D]
  [CartesianMonoidalCategory D]
variable (H P : D) [GrpObj H]

/-- The action of `H` on `H ⊗ P` that multiplies the `H`-coordinate on the left and
leaves `P` alone.

Catalogue: rt-con-picard-stack. -/
abbrev leftModObj :
    ModObj H (H ⊗ P) where
  smul := (α_ H H P).inv ≫ μ ▷ P
  one_smul := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [MonObj.mul_eq_mul, MonObj.comp_mul, MonObj.one_eq_one, MonObj.comp_one,
        leftUnitor_hom]
  mul_smul := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [MonObj.mul_eq_mul, MonObj.comp_mul, mul_assoc]

attribute [local instance]
  leftModObj

/-- The formula defining the left action.

Catalogue: rt-con-picard-stack. -/
lemma left_smul :
    ModObj.smul (M := H) (X := H ⊗ P) =
      (α_ H H P).inv ≫ μ ▷ P :=
  rfl

/-- Acting by `H` does not change the `P`-coordinate.

Catalogue: rt-con-picard-stack. -/
lemma left_smul_snd :
    ModObj.smul (M := H) (X := H ⊗ P) ≫ snd H P =
      snd H (H ⊗ P) ≫ snd H P := by
  rw [left_smul H P]
  simp

/-- The shear `(g, h, y) ↦ ((g h, y), (h, y))` is invertible; the inverse recovers `g` as
the quotient of the two `H`-coordinates.

Catalogue: rt-con-picard-stack. -/
lemma isIso_left_shear
    [HasPullbacks D] : IsIso
      (pullback.lift (ModObj.smul (M := H) (X := H ⊗ P))
        (snd H (H ⊗ P)) (left_smul_snd H P)) := by
  refine ⟨⟨lift
    ((pullback.fst (snd H P) (snd H P) ≫ fst H P) *
      (pullback.snd (snd H P) (snd H P) ≫ fst H P)⁻¹)
    (pullback.snd _ _), ?_, ?_⟩⟩
  · apply CartesianMonoidalCategory.hom_ext; swap
    · simp only [Category.assoc, lift_snd, pullback.lift_snd, Category.id_comp]
    · simp only [Category.assoc, lift_fst, MonObj.comp_mul, GrpObj.comp_inv,
        pullback.lift_fst_assoc, pullback.lift_snd_assoc, Category.id_comp]
      simp [MonObj.comp_mul, MonObj.mul_eq_mul, left_smul]
  · apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst, Category.id_comp]
      apply CartesianMonoidalCategory.hom_ext; swap
      · simp [pullback.condition, left_smul]
      · simp [MonObj.comp_mul, MonObj.mul_eq_mul, left_smul]
    · simp only [Category.assoc, pullback.lift_snd, lift_snd, Category.id_comp]

variable {B : Scheme.{0}}
variable (K V : Over B) [GrpObj K]

/-- The projection `K ×_B V → V` is surjective, since the unit of `K` gives a section.

Catalogue: rt-con-picard-stack. -/
lemma surjective_snd :
    Surjective (snd K V).left := by
  rw [Over.snd_left]
  obtain ⟨e, he⟩ : ∃ e : V.left ⟶ pullback K.hom V.hom,
      e ≫ pullback.snd K.hom V.hom = 𝟙 V.left :=
    ⟨pullback.lift (V.hom ≫ (η[K]).left) (𝟙 V.left) (by simp), pullback.lift_snd _ _ _⟩
  have hcomp : Surjective (e ≫ pullback.snd K.hom V.hom) := by
    rw [he]
    infer_instance
  exact Surjective.of_comp e _

/-- For `K` flat and locally of finite presentation, `K ×_B V → V` as a `K`-torsor, the
trivial one.

Catalogue: rt-con-picard-stack. -/
def trivialTorsor
    [Flat K.hom] [LocallyOfFinitePresentation K.hom] :
    Scheme.Torsor K V where
  tot := K ⊗ V
  proj := snd K V
  smul_proj := left_smul_snd K V
  isIso_act := isIso_left_shear K V
  flat := by
    rw [Over.snd_left]
    infer_instance
  surjective := surjective_snd K V
  locallyOfFinitePresentation := by
    rw [Over.snd_left]
    infer_instance

end Trivial

/-- The structure morphism of `𝔾_m = torusScheme ℚ ℤ` over `Spec ℚ`.

Catalogue: rt-con-picard-stack. -/
abbrev gmHom :
    torusScheme ringQ ℤ ⟶ Spec ringQ :=
  torusScheme ringQ ℤ ↘ Spec ringQ

/-- `𝔾_m` over `ℚ` as a group object, with the instance of this module.

Catalogue: rt-con-picard-stack. -/
instance :
    GrpObj (Over.mk gmHom) :=
  instGrpObjMultiplicativeGroup ringQ

/-- Flatness of `𝔾_m` over `Spec ℚ`.

Catalogue: rt-con-picard-stack. -/
instance : Flat gmHom := by
  change Flat <| Spec.map <| CommRingCat.ofHom <|
    algebraMap ℚ (AddMonoidAlgebra ℚ ℤ)
  have hflat : Module.Flat ℚ (AddMonoidAlgebra ℚ ℤ) := inferInstance
  rw [Flat.SpecMap_iff]
  exact RingHom.flat_algebraMap_iff.mpr hflat

/-- `𝔾_m` is locally of finite presentation over `Spec ℚ`.

Catalogue: rt-con-picard-stack. -/
instance :
    LocallyOfFinitePresentation gmHom := by
  change LocallyOfFinitePresentation <| Spec.map <| CommRingCat.ofHom <|
    algebraMap ℚ (AddMonoidAlgebra ℚ ℤ)
  have hfp : Algebra.FinitePresentation ℚ (AddMonoidAlgebra ℚ ℤ) :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  rw [LocallyOfFinitePresentation.SpecMap_iff, CommRingCat.hom_ofHom]
  exact RingHom.finitePresentation_algebraMap.mpr hfp

/-- `𝔾_m` pulled back to the affine line, `𝔾_m × 𝔸¹ → 𝔸¹`; this is the group whose torsors
`Pic` of `𝔸¹_ℚ` classifies.

Catalogue: rt-con-picard-stack. -/
abbrev gmA1 :
    Over (Spec ringA1) :=
  Over.mk (pullback.snd gmHom affineLine)

/-- The group structure which `𝔾_m × 𝔸¹` inherits over `𝔸¹` from `𝔾_m`.

Catalogue: rt-con-picard-stack. -/
instance :
    GrpObj gmA1 :=
  Over.grpObjMkPullbackSnd

/-- Flatness of `𝔾_m × 𝔸¹` over `𝔸¹`.

Catalogue: rt-con-picard-stack. -/
instance : Flat gmA1.hom := by
  change Flat (pullback.snd gmHom affineLine)
  infer_instance

/-- `𝔾_m × 𝔸¹` is locally of finite presentation over `𝔸¹`.

Catalogue: rt-con-picard-stack. -/
instance : LocallyOfFinitePresentation gmA1.hom := by
  change LocallyOfFinitePresentation (pullback.snd gmHom affineLine)
  infer_instance

/-- `𝔾_m × 𝔸¹`, seen as the trivial `𝔾_m`-torsor over `X ×_S T = 𝔸¹_ℚ`.

Catalogue: rt-con-picard-stack. -/
abbrev trivialGm :
    Scheme.Torsor gmA1 curveT :=
  trivialTorsor gmA1 curveT

/-- The point of `Pic(𝔸¹_ℚ)` over `T = Spec ℚ` given by the trivial line bundle, that is, by the
trivial `𝔾_m`-torsor `𝔾_m × 𝔸¹` on `X ×_S T = 𝔸¹_ℚ`.
See more: gaitsgory-rozenblyum-vol1, §2.6, Example (II), pdf p. 17.
Catalogue: rt-con-picard-stack. -/
def trivialPic :
    Pic affineLine :=
  ⟨baseT, trivialGm⟩

/-- The affine line over `ℚ` is not proper, hence not a complete curve. Indeed, a proper affine
morphism is finite, so properness would make `ℚ[x]` a finite `ℚ`-module and `x` integral over `ℚ`;
but a monic polynomial `q` killing `x` in `ℚ[x]` satisfies `q = q(x) = 0`, which is absurd.
See more: gaitsgory-rozenblyum-vol1, §2.6, Example (II), pdf p. 17.
Catalogue: rt-con-picard-stack. -/
theorem not_isProper_affineLine :
    ¬ IsProper affineLine := by
  intro hproper
  have hfinite : IsFinite affineLine :=
    IsFinite.iff_isProper_and_isAffineHom.mpr ⟨hproper, inferInstance⟩
  rw [IsFinite.SpecMap_iff, CommRingCat.hom_ofHom, RingHom.finite_algebraMap] at hfinite
  have hint : _root_.IsIntegral ℚ (Polynomial.X : Polynomial ℚ) :=
    (Algebra.IsIntegral.of_finite ℚ (Polynomial ℚ)).isIntegral _
  obtain ⟨q, hmonic, hroot⟩ := hint
  rw [Polynomial.algebraMap_eq, Polynomial.eval₂_C_X] at hroot
  exact hmonic.ne_zero hroot

/-- How `Pic` is wider than in the sources: they take `X` to be a complete curve, whereas here `Pic`
is formed for `𝔸¹_ℚ → Spec ℚ`, which is not proper, and it still has a point.
See more: gaitsgory-rozenblyum-vol1, §2.6, Example (II), pdf p. 17.
Catalogue: rt-con-picard-stack. -/
theorem pic_affineLine_not_complete :
    Nonempty (Pic affineLine) ∧
      ¬ IsProper affineLine :=
  ⟨⟨trivialPic⟩, not_isProper_affineLine⟩

/-- How `instGrpObjMultiplicativeGroup` is wider than in the sources: they work over a field `k`,
whereas the instance also elaborates over `R = ℤ`, which is not a field, and gives a group structure
on `𝔾_m = Spec R[ℤ]` there. Only the existence of the instance is checked: the statement would hold
whatever its body, and nothing is tested about the group law.
See more: gaitsgory-recent-progress-bourbaki, §1.1.1, unnumbered, pdf p. 1.
Catalogue: rt-con-picard-stack. -/
theorem grpObj_multiplicativeGroup_int : Nonempty (GrpObj <| Over.mk <|
      torusScheme (CommRingCat.of ℤ) ℤ ↘ Spec (CommRingCat.of ℤ)) ∧
    ¬ IsField ℤ :=
  ⟨⟨instGrpObjMultiplicativeGroup (CommRingCat.of ℤ)⟩, Int.not_isField⟩

end Pic.WideningProbe
end AlgebraicGeometry
