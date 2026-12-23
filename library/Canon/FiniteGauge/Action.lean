/-
The partition function of a finite gauge theory twisted by a group cocycle.
-/
import Canon.FiniteGauge.CharClass
import Canon.GroupCohomology.Cocycle
import Canon.Lemmas.FiniteGauge.CharClass
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.CategoryTheory.Conj
import Mathlib.CategoryTheory.IsomorphismClasses

/-!
# The twisted partition function of a finite gauge theory

Let `Γ` be a group and `ω` a cocycle of degree `n = d + 1` of `Γ` with values in the circle
group.  On a closed oriented `n`-manifold `X`, the gauge theory twisted by `ω` gives every
principal `Γ`-bundle `P` over `X` its action `⟨P^* ω, [X]⟩`, the value of the class `P^* ω` on
the fundamental class (`FiniteGauge.PrincipalBundleB.action`), and its partition function is the
sum of the phases `⟨P^* ω, [X]⟩ / #Aut P` over the isomorphism classes of bundles.

* `FiniteGauge.twistedPartitionFunction ω hω o`: the partition function.

The oriented manifold is a space with a triangulation and an orientation `o` of it.
-/

universe u v

namespace FiniteGauge

open CategoryTheory

variable {Γ : Type v} [Group Γ] {X : Type u} [TopologicalSpace X]

/-- The partition function of the gauge theory with group `Γ` twisted by a circle-valued
cocycle `ω` of degree `n = d + 1`, on a closed oriented `n`-manifold `X`: the sum, over the
isomorphism classes of principal `Γ`-bundles `P` over `X`, of `e^{2πi S_X(P)} / #Aut P`, where
`e^{2πi S_X(P)}` is the exponentiated action of `P`, the value `⟨P^* ω, [X]⟩` of its
characteristic class on the fundamental class, and `Aut P` is the group of automorphisms of `P`
over the identity of `X`.  The oriented manifold is given as a space `X` with a triangulation
`T` and an orientation `o` of `T`.  A bundle with infinitely many automorphisms contributes `0`,
and the sum is `0` when infinitely many classes contribute; neither happens for a finite group
`Γ`.

See more: freed-quinn-finite-gauge-group p.11 ; freed-quinn-finite-gauge-group p.9
Convention: for every `n = d + 1`; the closed oriented `n`-manifold is a space with an oriented triangulation `o`; `Γ` is any group: outside the source's finite groups a bundle with infinitely many automorphisms counts `0`, and the sum is `0` if infinitely many classes count, never for a finite group. -/
noncomputable def twistedPartitionFunction {n : ℕ} (ω : (Fin n → Γ) → Circle)
    (hω : groupCohomology.IsMulCocycleOf (1 : Γ →* MulAut Circle) ω) {T : TriangulationB X}
    (o : T.Orientation n) : ℂ :=
  ∑ᶠ c : Quotient (isIsomorphicSetoid (PrincipalBundleB Γ X)),
    Quotient.lift
      (fun P : PrincipalBundleB Γ X => (P.action ω hω o : ℂ) / (Nat.card (Aut P) : ℂ))
      (fun P Q (h : IsIsomorphic P Q) => h.elim fun e => by
        rw [PrincipalBundleB.action, PrincipalBundleB.charNumber,
          PrincipalBundleB.charClass_eq_of_hom e.hom hω, Nat.card_congr e.conjAut.toEquiv]
        rfl) c

end FiniteGauge
