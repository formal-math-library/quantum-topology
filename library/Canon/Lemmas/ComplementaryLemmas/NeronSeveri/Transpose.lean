/-
The transpose of a homomorphism of abelian varieties.
-/
import Canon.Lemmas.ComplementaryLemmas.NeronSeveri.ClassifyingMap

/-!
# The transpose of a homomorphism of abelian varieties

Let `(B, P)` and `(B', P')` be the duals of abelian varieties `A` and `A'` over an algebraically
closed field of characteristic zero. A homomorphism `u : A → A'` has a transpose `u^∨ : B' → B`, the
inverse image of line bundles. The transpose is additive in `u` and reverses composites.

## Main results

* `ComplementaryLemmas.NeronSeveri.transpose`: the transpose.
* `ComplementaryLemmas.NeronSeveri.classAt_transpose`: its defining property.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj
open AlgebraicGeometry Scheme LineClass Autoduality

noncomputable section

namespace ComplementaryLemmas.NeronSeveri

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {A A' A'' B B' B'' : Over (Spec (CommRingCat.of k))} [GrpObj A] [IsAbelianVariety A] [GrpObj A']
  [IsAbelianVariety A'] [GrpObj A''] [IsAbelianVariety A''] [GrpObj B] [IsAbelianVariety B]
  [GrpObj B'] [IsAbelianVariety B'] [GrpObj B''] [IsAbelianVariety B'']
  {P : RigidifiedLineBundle η[A] B} {P' : RigidifiedLineBundle η[A'] B'}
  {P'' : RigidifiedLineBundle η[A''] B''} (hP : IsDualAbelianVariety A B P) (hT : P.IsTensorLaw)
  (hP' : IsDualAbelianVariety A' B' P') (hT' : P'.IsTensorLaw)
  (hP'' : IsDualAbelianVariety A'' B'' P'') (hT'' : P''.IsTensorLaw)

omit [IsAbelianVariety A'] in
include hP hT hT' in
theorem existsUnique_transpose (u : A ⟶ A') [IsMonHom u] : ∃! v : B' ⟶ B, IsMonHom v ∧
    classAt P (fst A B') (snd A B' ≫ v) = classAt P' (fst A B' ≫ u) (snd A B') := by
  refine existsUnique_hom hP hT ?_ ?_
  · rw [along_classAt, sectionAlong, lift_fst_assoc, Category.assoc, IsMonHom.one_hom,
      ← Hom.one_def, classAt_one_left]
  · rw [along_classAt, whiskerLeft_snd, toUnit_unique (snd A (𝟙_ _)) (toUnit _), ← Hom.one_def,
      hT'.classAt_one_right]

/-- The transpose `u^∨ : B' → B` of a homomorphism `u : A → A'`. -/
def transpose (u : A ⟶ A') [IsMonHom u] : B' ⟶ B := (existsUnique_transpose hP hT hT' u).choose

instance isMonHom_transpose (u : A ⟶ A') [IsMonHom u] : IsMonHom (transpose hP hT hT' u) :=
  (existsUnique_transpose hP hT hT' u).choose_spec.1.1

omit [IsAbelianVariety A'] in
theorem classAt_transpose (u : A ⟶ A') [IsMonHom u] {S : Over (Spec (CommRingCat.of k))} (a : S ⟶ A)
    (b : S ⟶ B') : classAt P a (b ≫ transpose hP hT hT' u) = classAt P' (a ≫ u) b := by
  have h := congrArg (along (lift a b)) (existsUnique_transpose hP hT hT' u).choose_spec.1.2
  rwa [along_classAt, along_classAt, lift_fst, lift_snd, lift_snd_assoc, lift_fst_assoc] at h

include hP' in
theorem transpose_mul (u v : A ⟶ A') [IsMonHom u] [IsMonHom v] [IsMonHom (u * v)] :
    transpose hP hT hT' (u * v) = transpose hP hT hT' u * transpose hP hT hT' v := by
  refine hP.eq_of_classAt_eq hT ?_
  rw [comp_mul, hT.classAt_mul_right, classAt_transpose, classAt_transpose, classAt_transpose,
    comp_mul, hP'.classAt_mul_left hT']

omit [IsAbelianVariety A''] in
theorem transpose_comp (u : A ⟶ A') (v : A' ⟶ A'') [IsMonHom u] [IsMonHom v] :
    transpose hP hT hT'' (u ≫ v) = transpose hP' hT' hT'' v ≫ transpose hP hT hT' u := by
  refine hP.eq_of_classAt_eq hT ?_
  rw [← Category.assoc (snd A B''), classAt_transpose, classAt_transpose, classAt_transpose,
    Category.assoc]

theorem transpose_id : transpose hP hT hT (𝟙 A) = 𝟙 B := by
  refine hP.eq_of_classAt_eq hT ?_
  rw [classAt_transpose, Category.comp_id, Category.comp_id]

end ComplementaryLemmas.NeronSeveri

end
