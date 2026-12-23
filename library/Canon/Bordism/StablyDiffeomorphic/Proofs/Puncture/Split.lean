/-
Gluings along the empty manifold as split sources.
-/
import Canon.Bordism.StablyDiffeomorphic.Proofs.Puncture.TubeBordism
import Canon.Lemmas.Bordism.BoundarylessEnds
import Canon.Lemmas.Bordism.Oriented.TwoClassAssoc

/-!
# Gluings along the empty manifold as split sources

A gluing along the empty manifold is the disjoint union of the two pieces.

## Main definitions

* `BordismB.HandleCalculus.glueSum`: the diffeomorphism from the disjoint union to the gluing.
* `BordismB.TwoBordism.HandleCalculus.SourceSplit.left`, `right`, `closed`: split gluings.
-/

open Set Function Manifold
open scoped Manifold ContDiff

noncomputable section

namespace BordismB

variable {m : ℕ} {M N P : ClosedOrientedManifold m}

namespace HandleCalculus

/-- The two pieces together map bijectively and as a local diffeomorphism to a gluing along the
empty manifold, preserving orientation. -/
theorem glueSum_spec [IsEmpty N.carrier] (W₁ : BordismB M N) (W₂ : BordismB N P) :
    IsLocalDiffeomorph (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ (Sum.elim (glueL W₁ W₂) (glueR W₁ W₂)) ∧
      Bijective (Sum.elim (glueL W₁ W₂) (glueR W₁ W₂)) ∧
      (W₁.orientation.sum W₂.orientation).Preserves (glue W₁ W₂).orientation
        (Sum.elim (glueL W₁ W₂) (glueR W₁ W₂)) := by
  have h₁ : ∀ w, w ∉ W₁.outCollar '' {p | p.1.1 0 = 0} := fun w ⟨p, _, _⟩ => isEmptyElim p.2
  have h₂ : ∀ w, w ∉ W₂.inCollar '' {p | p.1.1 0 = 0} := fun w ⟨p, _, _⟩ => isEmptyElim p.2
  have hne : ∀ w₁ w₂, glueL W₁ W₂ w₁ ≠ glueR W₁ W₂ w₂ := fun w₁ w₂ e => by
    obtain ⟨z, -, -⟩ := (glueInl_eq_glueInr_iff W₁ W₂ w₁ w₂).1 e
    exact isEmptyElim z
  refine ⟨?_, ⟨?_, fun x => ?_⟩, ?_⟩
  · rintro (w | w)
    · exact (isLocalDiffeomorphAt_comp_inl_iff
        (f := Sum.elim (glueL W₁ W₂) (glueR W₁ W₂)) (x := w)).1
          (isLocalDiffeomorphAt_glueInl W₁ W₂ w (h₁ w))
    · exact (isLocalDiffeomorphAt_comp_inr_iff
        (f := Sum.elim (glueL W₁ W₂) (glueR W₁ W₂)) (x := w)).1
          (isLocalDiffeomorphAt_glueInr W₁ W₂ w (h₂ w))
  · exact (injective_glueInl W₁ W₂).sumElim (injective_glueInr W₁ W₂) hne
  · rcases glue_cases W₁ W₂ x with ⟨w, rfl⟩ | ⟨w, rfl⟩
    exacts [⟨Sum.inl w, rfl⟩, ⟨Sum.inr w, rfl⟩]
  · exact (Orientation.preserves_sum_iff _ _ _ _).2
      ⟨fun w => preservesAt_glueInl W₁ W₂ w (h₁ w),
        fun w => preservesAt_glueInr W₁ W₂ w (h₂ w)⟩

/-- The diffeomorphism from the disjoint union of two bordisms to their gluing along the empty
manifold. -/
def glueSum [IsEmpty N.carrier] (W₁ : BordismB M N) (W₂ : BordismB N P) :
    (W₁.carrier ⊕ W₂.carrier) ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ (glue W₁ W₂).carrier :=
  (glueSum_spec W₁ W₂).1.diffeomorphOfBijective (glueSum_spec W₁ W₂).2.1

end HandleCalculus

open HandleCalculus

namespace TwoBordism

namespace HandleCalculus.SourceSplit

/-- A closed bordism glued before a bordism from the empty manifold. -/
def left (y : BordismB (ClosedOrientedManifold.empty m) (ClosedOrientedManifold.empty m))
    (S : BordismB (ClosedOrientedManifold.empty m) N) : HandleCalculus.SourceSplit y S (glue y S)
        where
  toDiffeomorph := glueSum y S
  preserves := (glueSum_spec y S).2.2
  inCollar_eq q := isEmptyElim q.2
  outCollar_eq _ := rfl

/-- A closed bordism glued after a bordism to the empty manifold. -/
def right (y : BordismB (ClosedOrientedManifold.empty m) (ClosedOrientedManifold.empty m))
    (S : BordismB M (ClosedOrientedManifold.empty m)) : HandleCalculus.SourceSplit y S (glue S y)
        where
  toDiffeomorph := (Diffeomorph.sumComm (𝓡∂ (m + 1)) y.carrier ∞ S.carrier).trans (glueSum S y)
  preserves := by
    refine (Orientation.preserves_sum_iff _ _ _ _).2 ⟨fun w => ?_, fun w => ?_⟩
    · exact preservesAt_glueInr S y w fun ⟨p, _, _⟩ => isEmptyElim p.2
    · exact preservesAt_glueInl S y w fun ⟨p, _, _⟩ => isEmptyElim p.2
  inCollar_eq _ := rfl
  outCollar_eq q := isEmptyElim q.2

/-- A split read through an isomorphism, for closed bordisms. -/
def closed {y S S' S'' : BordismB (ClosedOrientedManifold.empty m)
      (ClosedOrientedManifold.empty m)} (Φ : HandleCalculus.SourceSplit y S S')
    (φ : S'.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ S''.carrier)
    (hφ : S'.orientation.Preserves S''.orientation φ) : HandleCalculus.SourceSplit y S S'' where
  toDiffeomorph := Φ.toDiffeomorph.trans φ
  preserves := hφ.comp Φ.preserves (φ.mdifferentiable (by simp))
    (Φ.toDiffeomorph.mdifferentiable (by simp))
  inCollar_eq q := isEmptyElim q.2
  outCollar_eq q := isEmptyElim q.2

end HandleCalculus.SourceSplit

end TwoBordism

end BordismB
