import Canon.AlgebraicGeometry.Stack.BunG.VectorBundle
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.Topology.KrullDimension

noncomputable section

open CategoryTheory Limits
open MonoidalCategory AlgebraicGeometry Pseudofunctor

namespace AlgebraicGeometry.Bun
namespace Induction.WideningProbe

attribute [-instance]
  CoGrothendieck.categoryStruct

/-- The field `ℚ`, regarded as an object of the category of commutative rings.

Catalogue: rt-def-forgetful-maps-pp-qp-bunp. -/
abbrev ringQ : CommRingCat.{0} :=
  .of ℚ

/-- The scheme `Spec ℚ`, a single point.

Catalogue: rt-def-forgetful-maps-pp-qp-bunp. -/
abbrev pt : Scheme.{0} :=
  Spec ringQ

/-- `Spec ℚ` with its identity map, serving as the test scheme `T` over `S = Spec ℚ`.

Catalogue: rt-def-forgetful-maps-pp-qp-bunp. -/
abbrev baseT : Over pt :=
  .mk (𝟙 pt)

/-- The base change `X ×_S T` as a scheme over `X = Spec ℚ`. Since `T = Spec ℚ` is pulled
back along the identity, it is again isomorphic to `Spec ℚ`.

Catalogue: rt-def-forgetful-maps-pp-qp-bunp. -/
abbrev curveT : Over pt :=
  (Over.pullback <| 𝟙 pt).obj baseT

section Trivial

open scoped MonObj
open CartesianMonoidalCategory

variable {D : Type*} [Category D]
  [CartesianMonoidalCategory D] (H P : D) [GrpObj H]

/-- The action of `H` on the product `H ⊗ P` that multiplies the `H`-coordinate on the left
and leaves `P` alone.

Catalogue: rt-def-forgetful-maps-pp-qp-bunp. -/
abbrev leftModObj : ModObj H (H ⊗ P) where
  smul := (α_ H H P).inv ≫ μ ▷ P
  one_smul := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [leftUnitor_hom, MonObj.one_eq_one, MonObj.comp_one, MonObj.mul_eq_mul,
        MonObj.comp_mul]
  mul_smul := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [mul_assoc, MonObj.mul_eq_mul, MonObj.comp_mul]

attribute [local instance]
  leftModObj

/-- The formula defining the left action on `H ⊗ P`.

Catalogue: rt-def-forgetful-maps-pp-qp-bunp. -/
lemma left_smul :
    ModObj.smul (M := H) (X := H ⊗ P) = (α_ H H P).inv ≫ μ ▷ P := rfl

/-- Acting on the left does not change the `P`-coordinate.

Catalogue: rt-def-forgetful-maps-pp-qp-bunp. -/
lemma left_smul_snd :
    ModObj.smul (M := H) (X := H ⊗ P) ≫ snd H P = snd H (H ⊗ P) ≫ snd H P := by
  simp [left_smul]

/-- Invertibility of the shear map `(g, h, y) ↦ ((g h, y), (h, y))`; the inverse recovers
`g` as the quotient of the two `H`-coordinates.

Catalogue: rt-def-forgetful-maps-pp-qp-bunp. -/
lemma isIso_left_shear [HasPullbacks D] :
    IsIso (pullback.lift (ModObj.smul (M := H) (X := H ⊗ P)) (snd H (H ⊗ P))
      (left_smul_snd H P)) := by
  refine ⟨⟨lift ((pullback.fst (snd H P) (snd H P) ≫ fst H P) *
      (pullback.snd (snd H P) (snd H P) ≫ fst H P)⁻¹) (pullback.snd _ _), ?_, ?_⟩⟩
  · apply CartesianMonoidalCategory.hom_ext; swap
    · simp only [Category.assoc, lift_snd, pullback.lift_snd, Category.id_comp]
    · simp only [Category.assoc, lift_fst, MonObj.comp_mul, GrpObj.comp_inv,
        pullback.lift_fst_assoc, pullback.lift_snd_assoc, Category.id_comp]
      simp [MonObj.mul_eq_mul, MonObj.comp_mul, left_smul]
  · apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst, Category.id_comp]
      apply CartesianMonoidalCategory.hom_ext; swap
      · simp [pullback.condition, left_smul]
      · simp [MonObj.mul_eq_mul, MonObj.comp_mul, left_smul]
    · simp only [Category.assoc, pullback.lift_snd, lift_snd, Category.id_comp]

variable {B : Scheme.{0}} (K V : Over B) [GrpObj K]

/-- The projection `K ×_B V → V` is surjective, because the unit of `K` gives a section.

Catalogue: rt-def-forgetful-maps-pp-qp-bunp. -/
lemma surjective_snd : Surjective (snd K V).left := by
  rw [Over.snd_left]
  let s : V.left ⟶ pullback K.hom V.hom :=
    pullback.lift (V.hom ≫ (η[K]).left) (𝟙 V.left) (by simp)
  have hs : s ≫ pullback.snd K.hom V.hom = 𝟙 V.left := pullback.lift_snd _ _ _
  have : Surjective (s ≫ pullback.snd K.hom V.hom) := by
    rw [hs]
    infer_instance
  exact Surjective.of_comp s _

/-- For `K` flat and locally of finite presentation, the projection `K ×_B V → V` as a
`K`-torsor, the trivial one.

Catalogue: rt-def-forgetful-maps-pp-qp-bunp. -/
def trivialTorsor [Flat K.hom] [LocallyOfFinitePresentation K.hom] :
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

/-- The structure map to `Spec ℚ` of `𝔾_m`, realised as `torusScheme ℚ ℤ`.

Catalogue: rt-def-forgetful-maps-pp-qp-bunp. -/
abbrev gmHom :
    torusScheme ringQ ℤ ⟶ pt :=
  torusScheme ringQ ℤ ↘ Spec ringQ

/-- The multiplicative group `𝔾_m` as an object over `X = Spec ℚ`.

Catalogue: rt-def-forgetful-maps-pp-qp-bunp. -/
abbrev gm : Over pt :=
  .mk gmHom

/-- `𝔾_m` over `ℚ` is a group object, by the instance already in the imported module.

Catalogue: rt-def-forgetful-maps-pp-qp-bunp. -/
instance : GrpObj gm :=
  instGrpObjMultiplicativeGroup ringQ

/-- The group `𝔾_m` is commutative, as the Hopf algebra `ℚ[ℤ]` is cocommutative.

Catalogue: rt-def-forgetful-maps-pp-qp-bunp. -/
instance : IsCommMonObj gm :=
  inferInstanceAs
    (IsCommMonObj ((Spec (.of (AddMonoidAlgebra ℚ ℤ))).asOver
      (Spec ringQ)))

/-- Flatness of `𝔾_m` over `Spec ℚ`.

Catalogue: rt-def-forgetful-maps-pp-qp-bunp. -/
instance :
    Flat gm.hom := by
  change Flat (Spec.map
    (CommRingCat.ofHom (algebraMap ℚ (AddMonoidAlgebra ℚ ℤ))))
  rw [Flat.SpecMap_iff]
  refine RingHom.flat_algebraMap_iff.mpr ?_
  infer_instance

/-- `𝔾_m` is locally of finite presentation over `Spec ℚ`.

Catalogue: rt-def-forgetful-maps-pp-qp-bunp. -/
instance :
    LocallyOfFinitePresentation gm.hom := by
  change LocallyOfFinitePresentation (Spec.map
    (CommRingCat.ofHom (algebraMap ℚ (AddMonoidAlgebra ℚ ℤ))))
  simp only [LocallyOfFinitePresentation.SpecMap_iff, CommRingCat.hom_ofHom]
  refine RingHom.finitePresentation_algebraMap.mpr ?_
  exact Algebra.FinitePresentation.of_finiteType.mp inferInstance

/-- The trivial torsor under `𝔾_m` over `X ×_S T`, which is a copy of `Spec ℚ`.

Catalogue: rt-def-forgetful-maps-pp-qp-bunp. -/
abbrev trivialGm : Scheme.Torsor gm curveT :=
  trivialTorsor gm curveT

section Induction

open scoped MonObj
open CartesianMonoidalCategory

attribute [local instance]
  leftModObj

/-- The endomorphism `g ↦ g²` of `𝔾_m`.

Catalogue: rt-def-forgetful-maps-pp-qp-bunp. -/
abbrev sqGm : gm ⟶ gm :=
  lift (𝟙 gm) (𝟙 gm) ≫ μ

/-- The self-map `φ(g, x) = (g², x)` of the total space of the trivial `𝔾_m`-torsor.

Catalogue: rt-def-forgetful-maps-pp-qp-bunp. -/
abbrev sqMap : gm ⊗ curveT ⟶ gm ⊗ curveT :=
  sqGm ▷ curveT

/-- `φ` is equivariant along squaring, that is, `φ(h · (g, x)) = h² · φ(g, x)`.

Catalogue: rt-def-forgetful-maps-pp-qp-bunp. -/
lemma smul_sqMap :
    ModObj.smul (M := gm) (X := gm ⊗ curveT) ≫ sqMap =
      (sqGm ⊗ₘ sqMap) ≫
        ModObj.smul (M := gm) (X := gm ⊗ curveT) := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [left_smul,
    MonObj.mul_eq_mul, MonObj.comp_mul]
  -- What is left is `(h g)(h g) = (h h)(g g)` in the commutative group of points of `𝔾_m`.
  rw [sqGm, ← Category.assoc, comp_lift]
  rw [Category.comp_id, ← Hom.mul_def]
  apply mul_mul_mul_comm

/-- A point of `Bun.Induction` for the squaring map `g ↦ g²` of `𝔾_m`, with `X`, `S` and `T` all
equal to `Spec ℚ`: both torsors `E` and `F` are the trivial `𝔾_m`-torsor, and the map between them
is `φ(g) = g²`.
See more: gaitsgory-outline-gl2, §6.2.1, pdf p. 54.
Catalogue: rt-def-forgetful-maps-pp-qp-bunp. -/
def sqInductionPt :
    Bun.Induction (𝟙 pt) sqGm where
  base := baseT
  torsor := trivialGm
  induced := trivialGm
  map := sqMap
  map_proj := whiskerRight_snd _ _
  smul_map := smul_sqMap

end Induction

/-- The topological Krull dimension of `Spec ℚ` is zero.

Catalogue: rt-def-forgetful-maps-pp-qp-bunp. -/
lemma topologicalKrullDim_pt :
    topologicalKrullDim pt = 0 := by
  change topologicalKrullDim (PrimeSpectrum ℚ) = 0
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  exact ringKrullDim_eq_zero_of_field ℚ

/-- `Bun.Induction` is wider than in the source, where `X` is a curve: here `X = Spec ℚ` over
`S = Spec ℚ` has dimension zero, and for the squaring map of `𝔾_m` there is still a point. Both
`toSource` and `toTarget` send that point to the trivial `𝔾_m`-torsor.
See more: gaitsgory-outline-gl2, §6.2.1, pdf p. 54.
Catalogue: rt-def-forgetful-maps-pp-qp-bunp. -/
theorem bunInduction_pt :
    ((toSource (𝟙 pt)).obj sqInductionPt).torsor =
        trivialGm ∧
      ((toTarget (𝟙 pt)).obj sqInductionPt).torsor =
        trivialGm ∧ topologicalKrullDim pt = 0 :=
  ⟨rfl, rfl, topologicalKrullDim_pt⟩

end Induction.WideningProbe
end AlgebraicGeometry.Bun
