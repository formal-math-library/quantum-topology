/-
The complex conjugation of the forms on a closed complex manifold over a space.
-/
import Canon.Lemmas.DeligneWeight.Purity.Closed

/-!
# Conjugation of forms on a complex manifold over a space

The complex conjugation of the forms on the complement of a divisor corresponds, on the residues
along `m` branches, to `(-1)^m` times the complex conjugation, as `dz / z` has the conjugate
`-dz / z` up to an exact form.

## Main definitions

* `FurtherNotions.DeligneWeight.formsOver.conjHom d π χ m`: the conjugation, with this sign.
-/

open TopologicalSpace
open scoped ContDiff Manifold

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.DeligneWeight

universe u v

variable {d : ℕ} {N : Type v} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin (2 * d))) N] [IsManifold (𝓡 (2 * d)) ∞ N]
  {G : Type*} [Group G] [MulAction G N] [IsHolomorphicAction d G N] {X : Type u} {π : N → X}
  {χ : G →* ℤˣ} {m : ℕ}

/-- The conjugate of a form that changes by signs changes by the same signs. -/
theorem conj_mem_signForms {α : openForms (𝓡 (2 * d)) (⊤ : Opens N)} (h : α ∈ signForms d χ) :
    openForms.conj ⊤ α ∈ signForms d χ := fun g => by
  have h1 : smulForm d g (openForms.conj ⊤ α) = openForms.conj ⊤ (smulForm d g α) := rfl
  rw [h1, h g, map_smulₛₗ, map_intCast]

variable (d π χ m) in
/-- The **complex conjugation** of the complex of smooth forms in weight `m`, with the sign
`(-1)^m`. -/
def formsOver.conjHom : (formsOver d π χ m).Hom (formsOver d π χ m) where
  f :=
    { toFun α := ⟨(-1 : ℂ) ^ m • openForms.conj ⊤ α.1,
        Submodule.smul_mem _ _ (conj_mem_signForms α.2)⟩
      map_zero' := Subtype.ext (by simp)
      map_add' α β := Subtype.ext (by simp) }
  f_d α := Subtype.ext <| (congrArg ((-1 : ℂ) ^ m • ·) (openForms.deriv_conj α.1).symm).trans
    (map_smul (openForms.deriv ⊤) _ _).symm
  f_mem {V n k α} h := ⟨Submodule.smul_mem _ _ (openForms.conj_mem_ofDegree h.1), fun hk =>
    Submodule.smul_mem _ _ (openForms.conj_mem_vanishing (h.2 hk))⟩

end FurtherNotions.DeligneWeight
