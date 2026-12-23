/-
The Poincaré bundle on the graph of the homomorphism of an ample line bundle is ample.
-/
import Canon.Lemmas.ComplementaryLemmas.AmpleSheaf.Tensor
import Canon.Lemmas.ComplementaryLemmas.NeronSeveri.ClassifyingMap
import Canon.Lemmas.ClassicalLanglands.Mukai.Rigidity
import Canon.Lemmas.StatementNotions.AmpleGenerator.AmplePullback

/-!
# The sign of the homomorphism of an ample line bundle

Let `P` be the Poincaré bundle on `A × B` and `φ_L : A → B` the homomorphism of a line bundle `L`,
so that `(1 × φ_L)^*P ⊗ p^*L ⊗ q^*L` is the inverse image of `L` under the group law. Then
`(1, φ_L)^*P` is `L ⊗ (-1)^*L`. If `L` is ample, it is ample too, and `(1, -φ_L)^*P` is not unless
`A` is a point. So `L` and the map `φ_L` with the other sign do not belong together.

## Main results

* `ComplementaryLemmas.NeronSeveri.classAt_id_eq_mul`: `(1, φ_L)^*P` is `L ⊗ (-1)^*L`.
* `ComplementaryLemmas.NeronSeveri.isAmple_pullback_lift`: it is ample for `L` ample.
* `ComplementaryLemmas.NeronSeveri.subsingleton_of_isAmple_pullback_lift_inv`: the other sign.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj
open AlgebraicGeometry Scheme LineClass Autoduality

namespace ComplementaryLemmas.NeronSeveri

variable {k : Type u} [Field k] {A B : Over (Spec (CommRingCat.of k))} [GrpObj A] [GrpObj B]
  {P : RigidifiedLineBundle η[A] B} (hT : P.IsTensorLaw) {L : A.left.Modules}
  (hL : L.IsInvertible) {φ : A ⟶ B} [IsMonHom φ]
  (h : Nonempty ((Scheme.Modules.pullback μ[A].left).obj L ≅
    Scheme.Modules.tensorObj ((Scheme.Modules.pullback (A ◁ φ).left).obj P.bundle.1)
      (Scheme.Modules.tensorObj ((Scheme.Modules.pullback (fst A A).left).obj L)
        ((Scheme.Modules.pullback (snd A A).left).obj L))))

include hT h

/-- The inverse image `(1, φ_L)^*P` of the Poincaré bundle has the class of `L ⊗ (-1)^*L`. -/
theorem classAt_id_eq_mul :
    classAt P (𝟙 A) φ = LineClass.mk L hL * along (GrpObj.inv (X := A)) (LineClass.mk L hL) := by
  set Λ := LineClass.mk L hL
  have h0 : along μ[A] Λ =
      classAt P (fst A A) (snd A A ≫ φ) * (along (fst A A) Λ * along (snd A A) Λ) := by
    rw [← mk_pullback_bundle]
    exact mk_eq_mk_iff.2 h
  have hc (b : A ⟶ A) : classAt P (𝟙 A) (b ≫ φ) = pairing Λ (𝟙 A) b := by
    have := congrArg (along (lift (𝟙 A) b)) h0
    rw [along_mul, along_mul, along_along, along_along, along_along, along_classAt, lift_fst,
      lift_snd, lift_snd_assoc, ← Hom.mul_def] at this
    rw [pairing, this, mul_div_cancel_right]
  have h1 := hT.classAt_mul_right (𝟙 A) (𝟙 A ≫ φ) ((𝟙 A)⁻¹ ≫ φ)
  rw [← MonObj.mul_comp, mul_inv_cancel, MonObj.one_comp, hT.classAt_one_right, hc, hc] at h1
  have h2 : pairing Λ (𝟙 A) (𝟙 A)⁻¹ = (Λ * along (GrpObj.inv (X := A)) Λ)⁻¹ := by
    rw [pairing, mul_inv_cancel, Hom.one_def, along_toUnit_comp, one_div, Hom.inv_def,
      Category.id_comp]
    exact congrArg (fun c => (c * _)⁻¹) (LineClass.pullback_id Λ)
  have h3 := hc (𝟙 A)
  rw [Category.id_comp] at h3
  rw [h3, eq_inv_of_mul_eq_one_left h1.symm, h2, _root_.inv_inv]

/-- **For `L` ample the inverse image of the Poincaré bundle under `(1, φ_L)` is ample.** -/
theorem isAmple_pullback_lift (hL : StatementNotions.IsAmple L) :
    StatementNotions.IsAmple ((Scheme.Modules.pullback (lift (𝟙 A) φ).left).obj P.bundle.1) := by
  have : IsIso (GrpObj.inv (X := A)).left :=
    inferInstanceAs (IsIso ((Over.forget _).map (GrpObj.inv (X := A))))
  have hL' := hL.pullback (GrpObj.inv (X := A)).left
  obtain ⟨e⟩ := mk_eq_mk_iff.1 ((classAt_id_eq_mul hT hL.1 h).trans (mk_mul_mk hL.1 hL'.1)).symm
  exact StatementNotions.isAmple_of_iso (AmpleSheaf.isAmple_tensorObj hL hL') e

/-- **For `L` ample the inverse image under `(1, -φ_L)` is ample only if `A` is a point.** -/
theorem subsingleton_of_isAmple_pullback_lift_inv [IsIntegral A.left] [IsProper A.hom]
    (hL : StatementNotions.IsAmple L) (h' : StatementNotions.IsAmple
      ((Scheme.Modules.pullback (lift (𝟙 A) φ⁻¹).left).obj P.bundle.1)) :
    Subsingleton A.left := by
  have h1 := isAmple_pullback_lift hT h hL
  have h2 : classAt P (𝟙 A) φ⁻¹ = (classAt P (𝟙 A) φ)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← hT.classAt_mul_right, inv_mul_cancel, hT.classAt_one_right])
  obtain ⟨e⟩ := mk_eq_mk_iff.1 (h2.trans (inv_mk h1.1))
  have : IsAffine A.left := StatementNotions.isAffine_of_isAmple_dual
    (isField_of_universallyClosed k A.hom) h1 (StatementNotions.isAmple_of_iso h' e)
  exact ⟨fun x y => apply_eq_of_isAffine_of_universallyClosed A.hom (𝟙 A.left) x y⟩

end ComplementaryLemmas.NeronSeveri
