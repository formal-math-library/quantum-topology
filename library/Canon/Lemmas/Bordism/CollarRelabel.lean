/-
Reparametrising a collar of a manifold with corners through a diffeomorphism of the face.
-/
import Canon.Bordism.HalfLine
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.Orientation.Prod
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Reparametrising a collar: faces with boundary

A collar of a face `A` of a manifold `X` is a map `c : [0, ∞) × A → X`.  If `e : B ≃ A` is a
diffeomorphism, then `c ∘ (id × e)` is a collar parametrised by `B`: it is injective or a local
diffeomorphism when `c` is, it has the same range and the same image of `{0} × B`, and it
preserves orientation when `c` and `e` do.  Here `A`, `B` and `X` are manifolds over arbitrary
models, so that the face may itself have a boundary; `Canon.Lemmas.Bordism.CollarReparam` has the
same facts for closed faces.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace BordismB

section Sets

variable {A B X : Type*} (e : B ≃ A) {c : EuclideanHalfSpace 1 × A → X}

/-- An injective collar stays injective after reparametrising its face by a bijection. -/
theorem injective_collar_comp (hc : Injective c) : Injective (c ∘ Prod.map id e) :=
  hc.comp (injective_id.prodMap e.injective)

/-- Reparametrising the face of a collar by a bijection does not change its range. -/
theorem range_collar_comp : range (c ∘ Prod.map id e) = range c :=
  (surjective_id.prodMap e.surjective).range_comp c

/-- Reparametrising the face of a collar by a bijection does not change the image of the points
with half-line coordinate `0`. -/
theorem image_collar_comp :
    (c ∘ Prod.map id e) '' {p | p.1.1 0 = 0} = c '' {p | p.1.1 0 = 0} := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨Prod.map id e p, hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨(p.1, e.symm p.2), hp, by simp⟩

end Sets

section Smooth

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {A : Type*} [TopologicalSpace A] [ChartedSpace G A]
  {B : Type*} [TopologicalSpace B] [ChartedSpace G B]
  (e : B ≃ₘ^∞⟮J, J⟯ A)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  {c : EuclideanHalfSpace 1 × A → X}

omit [FiniteDimensional ℝ F] in
/-- The product of the identity of the half line with a diffeomorphism is a local
diffeomorphism. -/
theorem isLocalDiffeomorph_prodMap_id_diffeomorph :
    IsLocalDiffeomorph ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞
      (Prod.map (id : EuclideanHalfSpace 1 → EuclideanHalfSpace 1) e) :=
  ((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).prodCongr e).isLocalDiffeomorph

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ E] in
/-- A collar which is a local diffeomorphism stays one after reparametrising its face by a
diffeomorphism. -/
theorem isLocalDiffeomorph_collar_comp (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ c) :
    IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ (c ∘ Prod.map id e) :=
  fun p => (isLocalDiffeomorph_prodMap_id_diffeomorph e p).comp _ _ (hc _)

variable [IsManifold J 1 A] [IsManifold J 1 B] [IsManifold I 1 X]

omit [FiniteDimensional ℝ E] in
/-- An orientation-preserving collar stays orientation preserving after reparametrising its
face by an orientation-preserving diffeomorphism.  With the reversed orientation of `X` this is
the same statement for orientation-reversing collars. -/
theorem preserves_collar_comp {oA : Manifold.Orientation J A} {oB : Manifold.Orientation J B}
    {o : Manifold.Orientation I X} (he : oB.Preserves oA e)
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ c) (hco : (halfLine.prod oA).Preserves o c) :
    (halfLine.prod oB).Preserves o (c ∘ Prod.map id e) := by
  have h1 : (∞ : WithTop ℕ∞) ≠ 0 := by decide
  have he' : (halfLine.prod oB).Preserves (halfLine.prod oA) (Prod.map id e) :=
    Manifold.Orientation.Preserves.prodMap (Manifold.Orientation.Preserves.id halfLine) he
      mdifferentiable_id (e.mdifferentiable h1)
  exact fun p => (hco _).comp (he' p) ((hc _).mdifferentiableAt h1)
    ((isLocalDiffeomorph_prodMap_id_diffeomorph e p).mdifferentiableAt h1)

end Smooth

end BordismB
