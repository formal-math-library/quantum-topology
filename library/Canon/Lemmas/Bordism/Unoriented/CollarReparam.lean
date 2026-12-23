/-
Reparametrising a collar of a bordism by a diffeomorphism of the end.
-/
import Canon.Bordism.Unoriented.Basic

/-!
# Reparametrising a collar

A collar of an end `A` of a bordism is a map `c : [0, ∞) × A → X`.  If `e : B ≃ A` is a
diffeomorphism of closed manifolds, then `c ∘ (id × e)` is a collar parametrised by `B`, with
the same properties as `c`: it is an injective local diffeomorphism with the same range and the
same image of the boundary `{0} × B`.  These are the facts behind the relabelling operations
`Unoriented.BordismB.relabelIn` and `Unoriented.BordismB.relabelOut`.
-/

namespace Unoriented

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace BordismB

variable {m : ℕ} {A B : ClosedManifold m}
  (e : B.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ A.carrier)

section Sets

variable {X : Type*} {c : EuclideanHalfSpace 1 × A.carrier → X}

/-- An injective collar stays injective after reparametrising its end by a diffeomorphism. -/
theorem injective_comp_prodMap_id (hc : Injective c) : Injective (c ∘ Prod.map id e) :=
  hc.comp (injective_id.prodMap e.injective)

/-- Reparametrising the end of a collar by a diffeomorphism does not change its range. -/
theorem range_comp_prodMap_id : range (c ∘ Prod.map id e) = range c :=
  (surjective_id.prodMap e.surjective).range_comp c

/-- Reparametrising the end of a collar by a diffeomorphism does not change the image of the
boundary of the half-line. -/
theorem image_comp_prodMap_id :
    (c ∘ Prod.map id e) '' {p | p.1.1 0 = 0} = c '' {p | p.1.1 0 = 0} := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨Prod.map id e p, hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨(p.1, e.symm p.2), hp, by simp⟩

end Sets

/-- The product of the identity of the half-line with a diffeomorphism is a local
diffeomorphism. -/
theorem isLocalDiffeomorph_prodMap_id :
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) ((𝓡∂ 1).prod (𝓡 m)) ∞
      (Prod.map (id : EuclideanHalfSpace 1 → EuclideanHalfSpace 1) e) :=
  ((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).prodCongr e).isLocalDiffeomorph

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (m + 1)) X]
  {c : EuclideanHalfSpace 1 × A.carrier → X}

/-- A collar which is a local diffeomorphism stays one after reparametrising its end by a
diffeomorphism. -/
theorem isLocalDiffeomorph_comp_prodMap_id
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c) :
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ (c ∘ Prod.map id e) :=
  fun p => (isLocalDiffeomorph_prodMap_id e p).comp _ _ (hc _)

end BordismB

end

end Unoriented
