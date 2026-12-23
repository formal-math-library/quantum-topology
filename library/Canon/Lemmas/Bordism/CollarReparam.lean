/-
Reparametrising a collar of a bordism by a diffeomorphism of the end.
-/
import Canon.Bordism.Basic
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.OrientationPreserves

/-!
# Reparametrising a collar

A collar of an end `A` of a bordism is a map `c : [0, ∞) × A → X`.  If `e : B ≃ A` is an
orientation-preserving diffeomorphism of closed oriented manifolds, then `c ∘ (id × e)` is a
collar parametrised by `B`, with the same properties as `c`: it is an injective local
diffeomorphism with the same range and the same image of the boundary `{0} × B`, and it
preserves (or reverses) orientation when `c` does.  These are the facts behind the relabelling
operations `BordismB.relabelIn` and `BordismB.relabelOut`.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace BordismB

variable {m : ℕ} {A B : ClosedOrientedManifold m}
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

/-- The inverse of an orientation-preserving diffeomorphism preserves orientation. -/
theorem preserves_symm (he : B.orientation.Preserves A.orientation e) :
    A.orientation.Preserves B.orientation e.symm :=
  he.of_inverse e.apply_symm_apply (e.mdifferentiable (by simp)) (e.symm.mdifferentiable (by simp))

/-- The product of the identity of the half-line with an orientation-preserving diffeomorphism
preserves the product orientations. -/
theorem preserves_prodMap_id (he : B.orientation.Preserves A.orientation e) :
    (halfLine.prod B.orientation).Preserves (halfLine.prod A.orientation) (Prod.map id e) :=
  Manifold.Orientation.Preserves.prodMap (Manifold.Orientation.Preserves.id halfLine) he
    mdifferentiable_id (e.mdifferentiable (by simp))

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (m + 1)) X]
  {c : EuclideanHalfSpace 1 × A.carrier → X}

/-- A collar which is a local diffeomorphism stays one after reparametrising its end by a
diffeomorphism. -/
theorem isLocalDiffeomorph_comp_prodMap_id
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c) :
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ (c ∘ Prod.map id e) :=
  fun p => (isLocalDiffeomorph_prodMap_id e p).comp _ _ (hc _)

variable [IsManifold (𝓡∂ (m + 1)) ∞ X]

/-- An orientation-preserving collar stays orientation preserving after reparametrising its end
by an orientation-preserving diffeomorphism.  With the reversed orientation of `X` this is the
same statement for orientation-reversing collars. -/
theorem preserves_comp_prodMap_id {o : Manifold.Orientation (𝓡∂ (m + 1)) X}
    (he : B.orientation.Preserves A.orientation e)
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c)
    (hco : (halfLine.prod A.orientation).Preserves o c) :
    (halfLine.prod B.orientation).Preserves o (c ∘ Prod.map id e) :=
  fun p => (hco _).comp (preserves_prodMap_id e he p) ((hc _).mdifferentiableAt (by simp))
    ((isLocalDiffeomorph_prodMap_id e p).mdifferentiableAt (by simp))

section Diffeomorph

variable {M N P : ClosedOrientedManifold m}

/-- The identity diffeomorphism of a closed oriented manifold preserves its orientation. -/
theorem preserves_refl (M : ClosedOrientedManifold m) :
    M.orientation.Preserves M.orientation (Diffeomorph.refl (𝓡 m) M.carrier ∞) :=
  Manifold.Orientation.Preserves.id _

/-- The composite of two orientation-preserving diffeomorphisms of closed oriented manifolds
preserves orientation. -/
theorem preserves_trans {f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier}
    {g : N.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ P.carrier} (hf : M.orientation.Preserves N.orientation f)
    (hg : N.orientation.Preserves P.orientation g) :
    M.orientation.Preserves P.orientation (f.trans g) :=
  Manifold.Orientation.Preserves.comp (f := g) (g := f) hg hf (g.mdifferentiable (by simp))
    (f.mdifferentiable (by simp))

end Diffeomorph

end BordismB
