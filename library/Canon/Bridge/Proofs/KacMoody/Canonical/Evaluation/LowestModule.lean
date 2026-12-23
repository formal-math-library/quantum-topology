/-
The left ideal of an idempotent with scalar corner as a base module.
-/
import Canon.Bridge.Proofs.KacMoody.Canonical.Evaluation.Compare
import Canon.Bridge.Proofs.KacMoody.Canonical.Evaluation.Divisible
import Canon.Bridge.Proofs.KacMoody.Canonical.Evaluation.Projective

/-!
# The left ideal of an idempotent as a base module

When the roots are independent, the left ideal of an idempotent of the component of a content is
free on it among the modules of its weight and projective among them. If the corner of the
idempotent is scalar, the endomorphisms of the ideal are scalars, so none of nonzero degree is
nonzero.

* `Canon.Stendhal.Components.isFreeOn_idealModule`: it is free on the idempotent.
* `Canon.Stendhal.Components.isProjectiveOfWeight_idealModule`: it is projective of its weight.
* `Canon.Stendhal.Components.exists_eq_smul_id_idealModule`: its endomorphisms are scalars.
* `Canon.Stendhal.Components.eq_zero_of_isHomogeneous_idealModule`: none of nonzero degree.
-/

noncomputable section

open CategoryTheory
open scoped ModuleCat.Algebra

namespace Canon.Stendhal.Components

open TensorProductAlgebra (degreePiece)
open KacMoody.ActionBridge (IsProjectiveOfWeight)
open Canon.TwoKacMoody.Tower.Grading (IsHomogeneous)

universe u v w

open scoped Classical

variable {I : Type u} {C : QuantumGroup.CartanDatum I} {k : Type v} [Field k] {ℓ : ℕ}
  {P : KLRParameters C.toOther k} {lam : Fin ℓ → I → ℕ} {ν : I →₀ ℕ}
  {ε : TensorProductAlgebra P lam ν}

/-- The left ideal of an idempotent is spanned by it. -/
theorem single_idealIncl_smul_idealGen (hε : IsIdempotentElem ε) (m : idealModule ε) :
    (Pi.single ν (idealIncl ε m) : Components P lam) • idealGen ε = m :=
  idealIncl_injective ε (by
    rw [idealIncl_smul, Pi.single_eq_same]
    exact idealIncl_mul_self hε m)

section Free

variable {X : Type w} [AddCommGroup X] {α : I → X} {h : I → X →+ ℤ} {Λ : X} {x : X}
  {hw : IsHighestWeight C lam α h Λ}

/-- **The left ideal of an idempotent is free on it** among the modules of its weight. -/
theorem isFreeOn_idealModule (hroot : LinearIndependent ℤ α) (hε : IsIdempotentElem ε)
    (hd : ε ∈ degreePiece P lam ν 0) (hx : generalWeight α Λ (contentBlock ν) = x) :
    IsFreeOn (toWeightObj (⟨idealModule ε, idealPiece ε, isWeightGraded_idealModule hε hd hx⟩ :
      (gradedLift (P := P) hw).Modules x)) (Pi.single ν ε) (idealGen ε) := by
  refine ⟨single_idealIncl_smul_idealGen hε (idealGen ε),
    fun {L} f f' hff => ModuleCat.hom_ext (LinearMap.ext fun m => ?_), fun {L} n hn => ?_⟩
  · have key : ∀ φ : idealModule ε ⟶ L.module,
        φ.hom m = (Pi.single ν (idealIncl ε m) : Components P lam) • φ.hom (idealGen ε) := fun φ =>
      (congrArg φ.hom (single_idealIncl_smul_idealGen hε m).symm).trans (map_smul φ.hom _ _)
    exact (key f).trans ((congrArg (_ • ·) hff).trans (key f').symm)
  · refine ⟨ModuleCat.ofHom (X := idealModule ε)
      { toFun := fun m => (Pi.single ν (idealIncl ε m) : Components P lam) • n
        map_add' := fun m m' => by rw [map_add, Pi.single_add, add_smul]
        map_smul' := fun b m => ?_ }, hn⟩
    refine (congrArg (fun z => (Pi.single ν z : Components P lam) • n)
      (idealIncl_smul ε b m)).trans ?_
    refine (congrArg (· • n) (Pi.single_mul ν (b ν) (idealIncl ε m))).trans ?_
    exact (mul_smul _ _ n).trans (single_smul_of_inWeight hroot hx L.isGraded.1 b _)

/-- The left ideal of an idempotent is projective among the modules of its weight. -/
theorem isProjectiveOfWeight_idealModule (hroot : LinearIndependent ℤ α)
    (hε : IsIdempotentElem ε) (hx : generalWeight α Λ (contentBlock ν) = x) :
    IsProjectiveOfWeight (InWeight P lam α Λ) (idealModule ε) x :=
  have := projective_span_singleton hε
  isProjectiveOfWeight_restrictScalars hroot hx
    (ModuleCat.of _ (Submodule.span (TensorProductAlgebra P lam ν) {ε}))

end Free

variable (hε : IsIdempotentElem ε) (hend : ∀ a, ε * a * ε = a → ∃ r : k, a = r • ε)
include hε hend

/-- The endomorphisms of the left ideal of an idempotent with scalar corner are scalars. -/
theorem exists_eq_smul_id_idealModule (f : idealModule ε ⟶ idealModule ε) :
    ∃ r : k, f = r • 𝟙 (idealModule ε) := by
  have hfix : (Pi.single ν ε : Components P lam) • idealGen ε = idealGen ε :=
    single_idealIncl_smul_idealGen hε (idealGen ε)
  have hl : ε * idealIncl ε (f.hom (idealGen ε)) = idealIncl ε (f.hom (idealGen ε)) := by
    conv_rhs => rw [← hfix]
    rw [map_smul, idealIncl_smul, Pi.single_eq_same]
  obtain ⟨r, hr⟩ := hend (idealIncl ε (f.hom (idealGen ε))) (by
    rw [hl, idealIncl_mul_self hε])
  have hg : f.hom (idealGen ε) = r • idealGen ε :=
    idealIncl_injective ε (hr.trans (idealIncl_smul_scalar ε r (idealGen ε)).symm)
  refine ⟨r, ModuleCat.hom_ext (LinearMap.ext fun m => ?_)⟩
  show f.hom m = r • m
  rw [← single_idealIncl_smul_idealGen hε m, map_smul, hg, smul_comm]

/-- The left ideal of an idempotent of degree zero with scalar corner has no endomorphism of
nonzero degree but zero. -/
theorem eq_zero_of_isHomogeneous_idealModule (hd : ε ∈ degreePiece P lam ν 0) {n : ℤ}
    (hn : n ≠ 0) (f : idealModule ε ⟶ idealModule ε)
    (hf : IsHomogeneous (idealPiece ε) (idealPiece ε) n f) : f = 0 := by
  obtain ⟨r, rfl⟩ := exists_eq_smul_id_idealModule hε hend f
  have h0 := hf 0 (idealGen ε) hd
  rw [zero_add] at h0
  have hr : r • ε = 0 := Submodule.disjoint_def.1
    ((Stendhal.isInternal_quotient_degreePiece P lam ν).submodule_iSupIndep.pairwiseDisjoint
      hn.symm) _ (Submodule.smul_mem _ r hd) ((idealIncl_smul_scalar ε r (idealGen ε)) ▸ h0)
  have hg : r • idealGen ε = 0 :=
    idealIncl_injective ε ((idealIncl_smul_scalar ε r _).trans (hr.trans (map_zero _).symm))
  refine ModuleCat.hom_ext (LinearMap.ext fun m => ?_)
  show r • m = 0
  rw [← single_idealIncl_smul_idealGen hε m, smul_comm, hg, smul_zero]

end Canon.Stendhal.Components

end
