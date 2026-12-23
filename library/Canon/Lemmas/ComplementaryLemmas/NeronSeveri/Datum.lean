/-
Every abelian variety over an algebraically closed field of characteristic zero has a Néron–Severi
datum.
-/
import Canon.AlgebraicGeometry.AbelianVariety.Polarization
import Canon.Lemmas.ComplementaryLemmas.NeronSeveri.HomGroup

/-!
# Existence of Néron–Severi data

Over an algebraically closed field of characteristic zero every abelian variety `A` has a dual `B`
with a Poincaré bundle. The group `NS(A)` is the image of `L ↦ φ_L` in `Hom(A, B)`.

## Main results

* `ComplementaryLemmas.NeronSeveri.nonempty_neronSeveri`: the Néron–Severi datum.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj
open AlgebraicGeometry Scheme LineClass Autoduality
open scoped TensorProduct

noncomputable section

namespace ComplementaryLemmas.NeronSeveri

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {A B : IsogenyCategory k ℚ}
  {P : RigidifiedLineBundle η[A.toOver] B.toOver}

/-- The Néron–Severi datum of a dual abelian variety. -/
def datum (hP : IsDualAbelianVariety A.toOver B.toOver P) (hT : P.IsTensorLaw) :
    AlgebraicGeometry.NeronSeveri A where
  dual := B
  poincare := P
  isDual := hP
  isTensorLaw := hT
  carrier := (polarizationHom hP hT).range
  classOf := Quotient.lift
    (fun L => (polarizationHom hP hT).rangeRestrict (.ofMul (.mk L.obj L.property)))
    fun L M ⟨e⟩ => congrArg (fun Λ => (polarizationHom hP hT).rangeRestrict (.ofMul Λ))
      (mk_eq_mk_iff.2 ⟨(ObjectProperty.ι _).mapIso e⟩)
  classOf_surjective := by
    rintro ⟨_, Λ, rfl⟩
    obtain ⟨L, hL, rfl⟩ := mk_surjective Λ
    exact ⟨.mk L hL, rfl⟩
  classOf_tensorObj L M hL hM hLM := by
    change (polarizationHom hP hT).rangeRestrict (.ofMul (LineClass.mk _ hLM)) =
      (polarizationHom hP hT).rangeRestrict (.ofMul (LineClass.mk L hL)) +
        (polarizationHom hP hT).rangeRestrict (.ofMul (LineClass.mk M hM))
    rw [← mk_mul_mk hL hM, ofMul_mul, map_add]
  toHom := (polarizationHom hP hT).range.subtype
  isPolarizationHom L hL := by
    have h := classAt_polarizationMap hP hT (.mk L hL) (fst A.toOver A.toOver)
      (snd A.toOver A.toOver)
    rw [← mk_pullback_bundle, pairing, eq_div_iff_mul_eq', ← mul_eq_mul] at h
    exact mk_eq_mk_iff.1 h.symm
  toHom_injective := Subtype.val_injective
  isIso_toHom L hL hL' := isIso_polarizationHom hP hT hL hL'
  dualEnd := transposeAlgHom hP hT
  exists_isTranspose u := by
    have e : lift (fst A.toOver B.toOver ≫ u.hom) (snd _ _) = u.hom ▷ B.toOver :=
      CartesianMonoidalCategory.hom_ext _ _ (by rw [lift_fst, whiskerRight_fst])
        (by rw [lift_snd, whiskerRight_snd])
    have h := classAt_transpose hP hT hT u.hom (fst A.toOver B.toOver) (snd A.toOver B.toOver)
    rw [← mk_pullback_bundle, classAt, e] at h
    exact ⟨transposeHom hP hT u, (mk_eq_mk_iff (hM := P.bundle.2.pullback _)).1 h, rfl⟩

/-- **Every abelian variety has a Néron–Severi datum.** -/
theorem nonempty_neronSeveri (A : IsogenyCategory k ℚ) :
    Nonempty (AlgebraicGeometry.NeronSeveri A) := by
  have : Nonempty A.toOver.left := (IsAbelianVariety.connectedSpace (A := A.toOver)).toNonempty
  obtain ⟨g, hg⟩ := FurtherNotions.DualAbelianVariety.exists_topologicalKrullDim_eq A.toOver.hom
  obtain ⟨B, _, P, hP, hT, hB, -⟩ := exists_isDualAbelianVariety hg
  have := FurtherNotions.AbelianVariety.geometricallyIntegral_of_isAbelianVariety B
  exact ⟨datum (B := ⟨B⟩) hP hT⟩

end ComplementaryLemmas.NeronSeveri

end
