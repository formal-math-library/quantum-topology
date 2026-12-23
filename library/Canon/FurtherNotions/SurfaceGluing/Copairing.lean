import Canon.ModifiedTrace
import Canon.TensorCat.Modular

/-!
# The morphism dual to a pairing

An isomorphism `U ≅ U'ᘁ` is a pairing `λ : U ⊗ U' ⟶ 𝟙`.  In a ribbon category it has a dual
morphism `λ̄ : 𝟙 ⟶ U ⊗ U'`, and `λ ∘ λ̄` is the identity of the unit object.

## Main definitions

* `FurtherNotions.SurfaceGluing.copairing k θ e`: the morphism `λ̄`, for `e : U ≅ U'ᘁ`.
-/

open CategoryTheory MonoidalCategory

noncomputable section

universe w v u

namespace FurtherNotions.SurfaceGluing

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

/-- The morphism `λ̄ : 𝟙 ⟶ U ⊗ U'` **dual** to `λ : U ⊗ U' ⟶ 𝟙`, which is given by `e : U ≅ U'ᘁ`:
for simple objects the only one with `λ ∘ λ̄ = 1`
(`FurtherNotions.SurfaceGluing.eq_copairing_iff_comp_pairing_eq_id`).  It is the coevaluation
`𝟙 ⟶ U'ᘁ ⊗ U'` of the duality on the other side, followed by `e⁻¹` and divided by the dimension of
`U'`; where this is not `0`, it satisfies `λ ∘ λ̄ = 1`.

See more: ffrs-tft-construction-rcft p.14
See more: frs-tft-construction-rcft p.18
See more: frs-tft-construction-rcft p.19
Convention: `λ` is `e ⊗ U'` followed by the evaluation, so `λ̄` has the whole factor `(dim U_k)⁻¹`; the source's `U`, `U'` are simple and dual, so that `λ ∘ λ̄ = 1` determines `λ̄`; any objects and any `θ`, in the source the twist; in dimension `0`, which is not in the source, it is `0`. -/
def copairing (θ : 𝟭 C ≅ 𝟭 C) {U U' : C} (e : U ≅ U'ᘁ) : 𝟙_ C ⟶ U ⊗ U' :=
  (TensorCat.ribbonScalarDim k θ U')⁻¹ • (ModifiedTrace.twistedCoevaluation θ U' ≫ e.inv ▷ U')

end FurtherNotions.SurfaceGluing

end
