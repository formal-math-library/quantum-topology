/-
The rational homology of the base change of a complex abelian variety along the identity.
-/
import Canon.Lemmas.ComplementaryLemmas.RationalHomology.IdentityFiber
import Canon.Lemmas.ComplementaryLemmas.RationalHomology.Naturality

/-!
# The complex fibre for the identity of `ℂ`

* `ComplementaryLemmas.Homology.exists_homology_baseChange`: `H₁(A_τ, ℚ) ≅ H₁(A, ℚ)` for `τ : ℂ → ℂ` the
  identity, compatibly with the base change `V_f A → V_f A_τ`.
-/

open CategoryTheory MonObj AlgebraicGeometry
open scoped TensorProduct

noncomputable section

namespace ComplementaryLemmas.Homology

open RationalHomology

variable (A : IsogenyCategory ℂ ℚ)

/-- The isomorphism `A_τ ≅ A` for `τ` the identity. -/
abbrev fiberIso : baseChange (RingHom.id ℂ) A.toOver ≅ A.toOver := asIso (baseChangeFst A.toOver)

instance : IsMonHom (fiberIso A).hom := isMonHom_baseChangeFst A.toOver

instance : IsMonHom (fiberIso A).symm.hom := inferInstanceAs (IsMonHom (fiberIso A).inv)

variable {A} (H : A.HodgeStructureH1) [IsProper (baseChange (RingHom.id ℂ) A.toOver).hom]
  [GeometricallyIntegral (baseChange (RingHom.id ℂ) A.toOver).hom]

/-- The homology of the base change `A_τ` of `A` along the identity `τ` of `ℂ` is that of `A`. -/
theorem exists_homology_baseChange :
    ∃ (H' : IsogenyCategory.HodgeStructureH1 ⟨baseChange (RingHom.id ℂ) A.toOver⟩)
      (j : H'.H1 ≃ₗ[ℚ] H.H1), ∀ h x,
        rationalAdelicTateModule.baseChange (RingHom.id ℂ) (algebraicClosureLift _)
          (algebraicClosureLift_comp_algebraMap _) A.toOver x = H'.comparison h ↔
            x = H.comparison (j h) := by
  let B : IsogenyCategory ℂ ℚ := ⟨baseChange (RingHom.id ℂ) A.toOver⟩
  have : IsAbelianVariety (baseChange (RingHom.id ℂ) A.toOver) :=
    isAbelianVariety_toOver B
  let i : B ≅ A := isogenyIso (A := B) (fiberIso A)
  let E := H.uniformization
  let E' : ExponentialUniformization B.toOver := transport E (fiberIso A).symm
  have hβ (x : rationalAdelicTateModule A.toOver) : IsogenyCategory.tateMap i.hom
      (rationalAdelicTateModule.baseChange (RingHom.id ℂ) (algebraicClosureLift _)
        (algebraicClosureLift_comp_algebraMap _) A.toOver x) = x := by
    have h : HomGroup.tateMap (HomGroup.mk (fiberIso A).hom) ∘ₗ
        rationalAdelicTateModule.baseChange (RingHom.id ℂ) (algebraicClosureLift _)
          (algebraicClosureLift_comp_algebraMap _) A.toOver = LinearMap.id :=
      TensorProduct.AlgebraTensorModule.ext fun q t => congrArg (q ⊗ₜ[ℤ] ·) (Subtype.ext (funext
        fun n => pointsBaseChange_comp_baseChangeFst A.toOver (t.toMul.1 n)))
    exact (one_smul ℚ _).trans (DFunLike.congr_fun h x)
  have hE (B C : IsogenyCategory ℂ ℚ) (F : ExponentialUniformization B.toOver)
      (G : ExponentialUniformization C.toOver) (i : B ≅ C) :
      homologyMap G F i.inv ∘ₗ homologyMap F G i.hom = LinearMap.id := by
    rw [← homologyMap_comp, i.hom_inv_id, homologyMap_id]
  refine ⟨hodgeStructureH1 E', .ofLinearMap (homologyMap E' E i.hom) (homologyMap E E' i.inv)
    (hE _ _ E E' i.symm) (hE _ _ E' E i), fun h x => ?_⟩
  have hj : H.comparison (homologyMap E' E i.hom h) = IsogenyCategory.tateMap i.hom
      ((hodgeStructureH1 E').comparison h) := comparison_homologyMap E' E i.hom h
  refine (WeilPairing.bijective_tateMap i.hom).1.eq_iff.symm.trans ?_
  rw [hβ, ← hj]
  rfl

end ComplementaryLemmas.Homology
