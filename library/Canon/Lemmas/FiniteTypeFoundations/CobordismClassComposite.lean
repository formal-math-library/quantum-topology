/-
Which cobordisms represent a composite or an identity.
-/
import Canon.FiniteTypeFoundations.Cobordism.Composition

/-!
# Representatives of composites and identities

The composite of two classes of cobordisms is represented by exactly the cobordisms that are glued
from representatives of the two, and the identity class by exactly the cobordisms that are
homeomorphic to the product, compatibly with the parametrisations.

## Main results

* `FiniteTypeFoundations.CobordismClass.comp_mk_eq_iff`.
* `FiniteTypeFoundations.CobordismClass.mk_eq_mk_identity_iff`.
-/

open Set

namespace FiniteTypeFoundations

variable {g h f : ℕ}

/-- A cobordism equivalent to a composite of two cobordisms is a composite of them. -/
theorem Cobordism.IsComposite.of_equivalent {M : Cobordism g h} {N : Cobordism h f}
    {P P' : Cobordism g f} (hP : IsComposite M N P) (e : P.Equivalent P') :
    IsComposite M N P' := by
  obtain ⟨i, j, hi, hj, hc, hm, ht, hb, hu, hd⟩ := hP
  obtain ⟨F, hF, -⟩ := e
  let F' : C(P.carrier, P'.carrier) := ⟨F, F.continuous⟩
  refine ⟨F'.comp i, F'.comp j, F.isEmbedding.comp hi, F.isEmbedding.comp hj, ?_,
    fun a b => F.injective.eq_iff.trans (hm a b),
    fun x => (hF _).symm.trans (congrArg F (ht x)), fun x => (hF _).symm.trans (congrArg F (hb x)),
    fun p q h₀ h₁ h₂ => (hF _).symm.trans (congrArg F (hu p q h₀ h₁ h₂)),
    fun p q h₀ h₁ h₂ => (hF _).symm.trans (congrArg F (hd p q h₀ h₁ h₂))⟩
  rw [ContinuousMap.coe_comp, ContinuousMap.coe_comp, range_comp, range_comp, ← image_union, hc,
    image_univ]
  exact F.range_coe

namespace CobordismClass

/-- **The composite of two classes** is represented by exactly the composites of the two
representatives. -/
theorem comp_mk_eq_iff {M : Cobordism g h} {N : Cobordism h f} {P : Cobordism g f} :
    comp (mk M) (mk N) = mk P ↔ Cobordism.IsComposite M N P := by
  refine ⟨fun e => ?_, comp_mk⟩
  obtain ⟨P₀, h₀⟩ := Cobordism.exists_isComposite M N
  exact h₀.of_equivalent (Cobordism.equivalent_of_mk_eq ((comp_mk h₀).symm.trans e))

/-- **The identity class** is represented by exactly the cobordisms that a homeomorphism onto the
product `F_g × [-1, 1]` carries to its parametrisation. -/
theorem mk_eq_mk_identity_iff {M : Cobordism g g} :
    mk M = mk (Cobordism.identity g) ↔
      ∃ F : M.carrier ≃ₜ standardSurface g × Icc (-1 : ℝ) 1,
        ∀ p, F (M.param p) = productParam g p :=
  ⟨fun e => (Cobordism.equivalent_of_mk_eq e).imp fun _ h => h.1,
    fun ⟨F, hF⟩ => Quot.sound (Cobordism.equivalent_of_homeomorph F hF)⟩

end CobordismClass

end FiniteTypeFoundations
