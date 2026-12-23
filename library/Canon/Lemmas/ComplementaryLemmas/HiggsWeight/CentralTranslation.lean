import Canon.AlgebraicGeometry.Group.Algebraic.Structure
import Canon.AlgebraicGeometry.Stack.BunG
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod

/-!
# Translations of a torsor by sections of the centre

A section `z` of the centre of a group scheme `𝒢` over `Y` acts on every `𝒢`-torsor `π : P → Y` by
the translation `x ↦ z(π(x)) x`, an automorphism of the torsor. Different sections have different
translations.

## Main results

* `ComplementaryLemmas.HiggsWeight.isModHom_translation`: translations by central sections are equivariant
* `ComplementaryLemmas.HiggsWeight.translation_injective`: a section is determined by its translation
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite
open scoped MonObj

namespace ComplementaryLemmas.HiggsWeight

open AlgebraicGeometry

section Points

variable {C : Type*} [Category C] [CartesianMonoidalCategory C] {G P Y : C} [GrpObj G] [ModObj G P]

/-- The action on points is the action map. -/
theorem fst_smul_snd : fst G P • snd G P = ModObj.smul (M := G) (X := P) := by
  rw [Hom.smul_def, lift_fst_snd, Category.id_comp]

end Points

variable {X : Scheme.{u}} {𝒢 Y : Over X} [GrpObj 𝒢]

variable (𝒢 Y) in
/-- The sections over `Y` of the centre of `𝒢`. -/
def centreSections : Subgroup (Y ⟶ 𝒢) where
  carrier := (GroupScheme.center 𝒢).obj (op Y)
  mul_mem' {z w} hz hw T f h := by
    rw [MonObj.comp_mul]
    exact (hz f h).mul_left (hw f h)
  one_mem' T f h := by
    rw [MonObj.comp_one]
    exact Commute.one_left _
  inv_mem' {z} hz T f h := by
    rw [GrpObj.comp_inv]
    exact (hz f h).inv_left

/-- A section of the centre commutes with every point. -/
theorem commute_of_mem {z : Y ⟶ 𝒢} (hz : z ∈ centreSections 𝒢 Y) {T : Over X} (f : T ⟶ Y)
    (g : T ⟶ 𝒢) : (f ≫ z) * g = g * (f ≫ z) := by
  have h := hz f g
  rw [Category.comp_id] at h
  exact h

/-- Sections of the centre pull back. -/
theorem comp_mem_centreSections {T : Over X} (f : T ⟶ Y) {z : Y ⟶ 𝒢}
    (hz : z ∈ centreSections 𝒢 Y) : f ≫ z ∈ centreSections 𝒢 T :=
  (GroupScheme.center 𝒢).map f.op hz

variable (P : Scheme.Torsor 𝒢 Y)

/-- The translation `x ↦ z(π(x)) x` of a torsor `π : P → Y` by a section `z`. -/
def translation (z : Y ⟶ 𝒢) : P.tot ⟶ P.tot := (P.proj ≫ z) • 𝟙 P.tot

/-- The action preserves the fibres of a torsor. -/
theorem smul_comp_proj {T : Over X} (g : T ⟶ 𝒢) (x : T ⟶ P.tot) :
    (g • x) ≫ P.proj = x ≫ P.proj := by
  rw [Hom.smul_def, Category.assoc, P.smul_proj, lift_snd_assoc]

/-- A translation on points. -/
theorem comp_translation (z : Y ⟶ 𝒢) {T : Over X} (x : T ⟶ P.tot) :
    x ≫ translation P z = (x ≫ P.proj ≫ z) • x := by
  rw [translation, ModObj.comp_smul, Category.comp_id]

/-- A translation lies over the identity. -/
theorem translation_proj (z : Y ⟶ 𝒢) : translation P z ≫ P.proj = P.proj :=
  (smul_comp_proj P _ _).trans (Category.id_comp _)

/-- The translation by a central section is equivariant. -/
theorem isModHom_translation {z : Y ⟶ 𝒢} (hz : z ∈ centreSections 𝒢 Y) :
    IsModHom 𝒢 (translation P z) where
  smul_hom := by
    have h : 𝒢 ◁ translation P z ≫ ModObj.smul (M := 𝒢) (X := P.tot) =
        fst 𝒢 P.tot • (snd 𝒢 P.tot ≫ translation P z) := by
      rw [Hom.smul_def]
      congr 1
    refine Eq.trans ?_ h.symm
    rw [comp_translation, comp_translation, ← Category.assoc, P.smul_proj, Category.assoc,
      ← fst_smul_snd, ← mul_smul, ← mul_smul, ← Category.assoc, commute_of_mem hz]

/-- The translation by `1` is the identity. -/
theorem translation_one : translation P (1 : Y ⟶ 𝒢) = 𝟙 P.tot := by
  rw [translation, MonObj.comp_one, one_smul]

/-- The composite of two translations. -/
theorem translation_comp (z w : Y ⟶ 𝒢) :
    translation P z ≫ translation P w = translation P (w * z) := by
  rw [comp_translation, ← Category.assoc, translation_proj, translation, translation, ← mul_smul,
    MonObj.comp_mul]

/-- Translations are isomorphisms. -/
instance isIso_translation (z : Y ⟶ 𝒢) : IsIso (translation P z) :=
  ⟨translation P z⁻¹, by rw [translation_comp, inv_mul_cancel, translation_one],
    by rw [translation_comp, mul_inv_cancel, translation_one]⟩

/-- A section is determined by its translation. -/
theorem translation_injective : Function.Injective (translation P) := by
  intro z w h
  have := P.isIso_act
  have := P.flat
  have := P.surjective
  have := P.locallyOfFinitePresentation
  have : Epi P.proj := Over.epi_of_epi_left P.proj
  have h1 : lift (P.proj ≫ z) (𝟙 P.tot) = lift (P.proj ≫ w) (𝟙 P.tot) := by
    rw [← cancel_mono (pullback.lift (ModObj.smul (M := 𝒢) (X := P.tot)) (snd 𝒢 P.tot) P.smul_proj)]
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, pullback.lift_fst]
      exact h
    · rw [Category.assoc, Category.assoc, pullback.lift_snd, lift_snd, lift_snd]
  have h2 := congrArg (· ≫ fst 𝒢 P.tot) h1
  simp only [lift_fst] at h2
  exact (cancel_epi P.proj).1 h2

end ComplementaryLemmas.HiggsWeight
