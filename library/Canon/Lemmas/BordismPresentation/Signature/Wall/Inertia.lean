/-
The signature of a possibly degenerate form on a subspace and on its orthogonal.
-/
import Canon.Lemmas.BordismPresentation.Signature.FormSignature
import Mathlib.LinearAlgebra.Quotient.Bilinear

/-!
# A subspace and its orthogonal

For a symmetric form, possibly degenerate, the signatures on a subspace and on its orthogonal add
up to the signature of the form: modulo the radical the two together contain their orthogonal.

## Main result

* `BordismPresentation.SignatureLayer.sigPos_sub_sigNeg_add_orthogonal`.
-/

open Module QuadraticMap QuadraticForm

namespace BordismPresentation.SignatureLayer

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  {V : Type*} [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]

/-- **The signature splits along every subspace and its orthogonal.** -/
theorem sigPos_sub_sigNeg_add_orthogonal (B : LinearMap.BilinForm 𝕜 V) (hB : B.IsSymm)
    (C : Submodule 𝕜 V) :
    ((sigPos (B.toQuadraticMap.restrict C) : ℤ) - sigNeg (B.toQuadraticMap.restrict C)) +
      ((sigPos (B.toQuadraticMap.restrict (B.orthogonal C)) : ℤ) -
        sigNeg (B.toQuadraticMap.restrict (B.orthogonal C))) =
      sigPos B.toQuadraticMap - sigNeg B.toQuadraticMap := by
  let N := LinearMap.ker B
  have hN' : N ≤ LinearMap.ker B.flip := fun x hx => by
    refine LinearMap.mem_ker.2 (LinearMap.ext fun y => ?_)
    show B y x = 0
    rw [hB.eq y x, show B x = 0 from hx, LinearMap.zero_apply]
  let B' : LinearMap.BilinForm 𝕜 (V ⧸ N) := B.liftQ₂ N N le_rfl hN'
  have hval : ∀ x y, B' (N.mkQ x) (N.mkQ y) = B x y := fun x y => rfl
  have hsymm : B'.IsSymm := ⟨fun a b => by
    obtain ⟨x, rfl⟩ := N.mkQ_surjective a
    obtain ⟨y, rfl⟩ := N.mkQ_surjective b
    exact hB.eq x y⟩
  have hnd : B'.Nondegenerate :=
    (LinearMap.IsRefl.nondegenerate_iff_separatingLeft hsymm.isRefl).2 fun a ha => by
      obtain ⟨x, rfl⟩ := N.mkQ_surjective a
      exact (Submodule.Quotient.mk_eq_zero N).2
        (LinearMap.mem_ker.2 (LinearMap.ext fun y => ha (N.mkQ y)))
  let D := B.orthogonal C
  let C' := C.map N.mkQ
  have hD : B'.orthogonal C' = D.map N.mkQ := by
    ext a
    obtain ⟨x, rfl⟩ := N.mkQ_surjective a
    constructor
    · intro ha
      exact ⟨x, fun c hc => ha _ ⟨c, hc, rfl⟩, rfl⟩
    · rintro ⟨y, hy, hyx⟩ _ ⟨c, hc, rfl⟩
      rw [← hyx]
      exact hy c hc
  have key : ∀ A : Submodule 𝕜 V,
      (sigPos (B.toQuadraticMap.restrict A) : ℤ) - sigNeg (B.toQuadraticMap.restrict A) =
        sigPos (B'.toQuadraticMap.restrict (A.map N.mkQ)) -
          sigNeg (B'.toQuadraticMap.restrict (A.map N.mkQ)) := fun A => by
    refine sigPos_sub_sigNeg_eq_of_surjective (r := (N.mkQ.comp A.subtype).codRestrict _
      fun x => ⟨x, x.2, rfl⟩) ?_ fun x => rfl
    rintro ⟨_, a, ha, rfl⟩
    exact ⟨⟨a, ha⟩, rfl⟩
  have htop := sigPos_sub_sigNeg_eq_of_surjective (Q := B.toQuadraticMap)
    (Q' := B'.toQuadraticMap) N.mkQ_surjective fun x => rfl
  have horth : B'.orthogonal (C' ⊔ B'.orthogonal C') ≤ C' ⊔ B'.orthogonal C' := fun p hp =>
    Submodule.mem_sup_right fun c hc => hp c (Submodule.mem_sup_left hc)
  obtain ⟨hp, hn⟩ := LinearMap.BilinForm.sigPos_restrict_sup B' hsymm C' (B'.orthogonal C')
    fun x hx y hy => hy x hx
  have h := sigPos_sub_sigNeg_restrict_eq B' hsymm hnd _ horth
  rw [hp, hn] at h
  rw [key C, key D, htop, ← hD, ← h]
  push_cast
  ring

end BordismPresentation.SignatureLayer
