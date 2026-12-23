/-
Homomorphisms to the dual abelian variety from classes of line bundles.
-/
import Canon.Lemmas.ClassicalLanglands.Mukai.Dual.PoincareBundle
import Canon.Lemmas.FurtherNotions.AbelianVariety.Properties

/-!
# Homomorphisms to the dual abelian variety

Let `(B, P)` be the dual of an abelian variety `A` over an algebraically closed field of
characteristic zero. A class of line bundles on `A × Y`, for an abelian variety `Y`, which is
trivial on `0 × Y` and on `A × 0` is the inverse image of `P` under one homomorphism `Y → B`. So a
class `Λ` on `A` gives the homomorphism `φ_Λ : A → B` with `φ_Λ(y) = t_y^*Λ ⊗ Λ⁻¹`.

## Main results

* `ComplementaryLemmas.NeronSeveri.existsUnique_hom`: the homomorphism of a class on `A × Y`.
* `ComplementaryLemmas.NeronSeveri.polarizationMap`: the homomorphism `φ_Λ`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj
open AlgebraicGeometry Scheme LineClass Autoduality

noncomputable section

namespace ComplementaryLemmas.NeronSeveri

variable {k : Type u} [Field k] {A B Y : Over (Spec (CommRingCat.of k))} [GrpObj A]

/-- The class `Λ(x + y) - Λ(x) - Λ(y)` is trivial where one of the points is the origin. -/
theorem pairing_one_right (Λ : A.left.LineClass) {S : Over (Spec (CommRingCat.of k))} (a : S ⟶ A) :
    pairing Λ a 1 = 1 := by
  rw [pairing, _root_.mul_one, Hom.one_def, along_toUnit_comp, _root_.mul_one, div_self']

theorem pairing_one_left (Λ : A.left.LineClass) {S : Over (Spec (CommRingCat.of k))} (a : S ⟶ A) :
    pairing Λ 1 a = 1 := by
  rw [pairing, _root_.one_mul, Hom.one_def, along_toUnit_comp, _root_.one_mul, div_self']

variable [IsAlgClosed k] [CharZero k] [IsAbelianVariety A] [GrpObj B] [IsAbelianVariety B]
  [GrpObj Y] [IsAbelianVariety Y] {P : RigidifiedLineBundle η[A] B}
  (hP : IsDualAbelianVariety A B P) (hT : P.IsTensorLaw)

include hP hT in
/-- A class on `A × Y` that is trivial on both axes is the inverse image of the Poincaré bundle
under one homomorphism. -/
theorem existsUnique_hom {c : (A ⊗ Y).left.LineClass} (h₁ : along (sectionAlong η[A] Y) c = 1)
    (h₂ : along (A ◁ η[Y]) c = 1) :
    ∃! f : Y ⟶ B, IsMonHom f ∧ classAt P (fst A Y) (snd A Y ≫ f) = c := by
  obtain ⟨N, hN, rfl⟩ := mk_surjective c
  obtain ⟨ρ⟩ := mk_eq_one_iff.1 h₁
  obtain ⟨f, ⟨e, -⟩, -⟩ := hP.universal Y ⟨⟨N, hN⟩, ρ⟩
    (ClassicalLanglands.hasPicZeroFibres_of_trivial_fibre (IsAbelianVariety.bijective_appTop Y) hN
      η[Y] (mk_eq_one_iff.1 h₂))
  have hf : classAt P (fst A Y) (snd A Y ≫ f) = LineClass.mk N hN := by
    rw [← mk_pullback_bundle]
    exact mk_eq_mk_iff.2 ⟨e⟩
  refine ⟨f, ⟨FurtherNotions.AbelianVariety.isMonHom (hP.eq_of_classAt_eq hT ?_), hf⟩, fun g hg =>
    hP.eq_of_classAt_eq hT (hg.2.trans hf.symm)⟩
  have h := congrArg (along (A ◁ η[Y])) hf
  rw [h₂, along_classAt, whiskerLeft_fst, whiskerLeft_snd_assoc] at h
  rw [h, toUnit_unique (snd A (𝟙_ _)) (toUnit _), ← Hom.one_def, hT.classAt_one_right]

include hP hT in
theorem existsUnique_polarizationMap (Λ : A.left.LineClass) : ∃! f : A ⟶ B, IsMonHom f ∧
    classAt P (fst A A) (snd A A ≫ f) = pairing Λ (fst A A) (snd A A) :=
  existsUnique_hom hP hT
    (by rw [along_pairing, sectionAlong, lift_fst, ← Hom.one_def, pairing_one_left])
    (by rw [along_pairing, whiskerLeft_snd, toUnit_unique (snd A (𝟙_ _)) (toUnit _), ← Hom.one_def,
      pairing_one_right])

/-- The homomorphism `φ_Λ : A → B` of a class `Λ` on `A` to the dual. -/
def polarizationMap (Λ : A.left.LineClass) : A ⟶ B := (existsUnique_polarizationMap hP hT Λ).choose

instance isMonHom_polarizationMap (Λ : A.left.LineClass) : IsMonHom (polarizationMap hP hT Λ) :=
  (existsUnique_polarizationMap hP hT Λ).choose_spec.1.1

theorem classAt_polarizationMap (Λ : A.left.LineClass) {S : Over (Spec (CommRingCat.of k))}
    (a b : S ⟶ A) : classAt P a (b ≫ polarizationMap hP hT Λ) = pairing Λ a b := by
  have h := congrArg (along (lift a b)) (existsUnique_polarizationMap hP hT Λ).choose_spec.1.2
  rwa [along_classAt, along_pairing, lift_fst, lift_snd, lift_snd_assoc] at h

/-- The tensor product of line bundles goes to the sum of the homomorphisms. -/
theorem polarizationMap_mul (Λ Λ' : A.left.LineClass) :
    polarizationMap hP hT (Λ * Λ') = polarizationMap hP hT Λ * polarizationMap hP hT Λ' := by
  refine hP.eq_of_classAt_eq hT ?_
  rw [comp_mul, hT.classAt_mul_right, classAt_polarizationMap, classAt_polarizationMap,
    classAt_polarizationMap, pairing, pairing, pairing, along_mul, along_mul, along_mul,
    _root_.mul_mul_mul_comm, mul_div_mul_comm]

end ComplementaryLemmas.NeronSeveri

end
