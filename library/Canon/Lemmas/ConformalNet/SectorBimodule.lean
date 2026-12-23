import Canon.ConformalNet.Sector

/-!
# The bimodule of a sector over the opposite of the algebra of the lower half

The source takes a `D`-`E`-sector as a bimodule over `D(S¹_⊤)` and `E(S¹_⊥)ᵒᵖ`.  The reflection
makes the latter the algebra of the upper half.

## Main results

* `ConformalNet.Sector.exists_bijective_toBimodule_right`
-/

open VonNeumannAlgebra

noncomputable section

namespace ConformalNet.Sector

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

open BiInterval

variable {A B : Net} {D E : BicolouredNet A B}

/-- **The bimodule of a sector is that of the source.**  Let `R` be a von Neumann algebra and `φ` an
isomorphism of `R` with the opposite of the algebra `E(S¹_⊥)` of the lower half.  Then `R` is
isomorphic to the algebra `E(S¹_⊤)` that acts on `H.toBimodule` from the right, and along this
isomorphism the right action of `R` is the action of `E(S¹_⊥)` on the sector. -/
theorem exists_bijective_toBimodule_right (H : Sector D E) {R : VonNeumannAlgCat.{0}}
    {φ : R.Elements →ₗ[ℂ] (E.alg standard.reverse).Elements} (hφ : IsOrientedHom False φ)
    (hb : Function.Bijective φ) :
    ∃ σ : NormalStarAlgHom R.alg (E.alg standard).alg, Function.Bijective σ ∧
      ∀ r, (H.toBimodule.right (σ r)).unop = H.lower _ isLower_standard_reverse (φ r) := by
  obtain ⟨g, hn, h1, h2⟩ : ∃ g : Emb standard.reverse standard, ¬ g.IsPreserving ∧
      (∀ z, E.map standard.flip (E.map g z) = z) ∧ ∀ z, E.map g (E.map standard.flip z) = z :=
    ⟨standard.reverse.flip, standard.reverse.not_isPreserving_flip,
      fun z => (E.map_comp _ _ z).symm.trans (E.map_id _ z),
      fun z => (E.map_comp _ _ z).symm.trans (E.map_id _ z)⟩
  have hg := E.map_oriented g
  let σ : R.Elements →⋆ₐ[ℂ] (E.alg standard).Elements :=
    { toFun := fun r => E.map g (φ r)
      map_one' := by rw [hφ.map_one, hg.map_one]
      map_mul' := fun r s => by rw [hφ.map_mul_rev id, hg.map_mul_rev hn]
      map_zero' := by rw [map_zero, map_zero]
      map_add' := fun r s => by rw [map_add, map_add]
      commutes' := fun c => by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul, map_smul,
          hφ.map_one, hg.map_one]
      map_star' := fun r => by rw [hφ.map_star, hg.map_star] }
  refine ⟨⟨σ, isNormalMap_comp (φ := fun r => φ r) (π := fun z =>
    ((E.map g z : (E.alg standard).Elements) :
      (E.alg standard).space →L[ℂ] (E.alg standard).space)) hφ.normal hg.normal⟩,
    ⟨(E.map_injective g).comp hb.injective, fun z => ?_⟩, fun r =>
      congrArg (H.lower _ isLower_standard_reverse) (h1 (φ r))⟩
  obtain ⟨r, hr⟩ := hb.surjective (E.map standard.flip z)
  exact ⟨r, (congrArg (E.map g) hr).trans (h2 z)⟩

end ConformalNet.Sector
