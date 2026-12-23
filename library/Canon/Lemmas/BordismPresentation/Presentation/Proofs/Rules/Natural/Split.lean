/-
Diffeomorphisms of two surfaces beside each other which keep a circle of the first one.
-/
import Canon.Lemmas.BordismPresentation.Generation.MappingClass.Components
import Canon.Lemmas.BordismPresentation.Generation.Translation.Surface
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.StandardAction.Homotopy
import Canon.Lemmas.BordismPresentation.Presentation.Surgery.Pieces

/-!
# Diffeomorphisms which keep the first of two surfaces

A diffeomorphism between closed surfaces, each made of a connected one and a rest, which takes a
circle of the first surface to a circle of the first surface, up to homotopy and direction, is
glued from diffeomorphisms of the two parts, and its first part takes the one circle to the other.

## Main definitions

* `BordismPresentation.StandardPiece.inFirst`: the first surface in the closed surface of both.

## Main results

* `BordismPresentation.StandardPiece.exists_lift_first`: circles in the first surface.
* `BordismPresentation.StandardPiece.exists_split_of_sameCircle`: the splitting.
-/

open scoped Manifold ContDiff
open Set BordismB

noncomputable section

namespace BordismPresentation.StandardPiece

open Generation Surgery

variable {M N P : ClosedOrientedManifold 1} [IsEmpty M.carrier] [IsEmpty N.carrier]
  [IsEmpty P.carrier]

/-- The first surface inside the closed surface of both. -/
def inFirst (S : BordismB M N) (S' : BordismB N P) :
    C(S.carrier, (toSurface (glue S S')).carrier) :=
  ⟨fun w => surfaceEquiv _ (glueL S S' w),
    (surfaceEquiv _).continuous.comp (isLocalDiffeomorph_glueL S S').contMDiff.continuous⟩

/-- It is an embedding. -/
theorem isEmbedding_inFirst (S : BordismB M N) (S' : BordismB N P) :
    Topology.IsEmbedding (inFirst S S') :=
  ((inFirst S S').continuous.isClosedEmbedding
    ((surfaceEquiv _).injective.comp (injective_glueInl S S'))).isEmbedding

/-- Its image is open and closed. -/
theorem isClopen_range_inFirst (S : BordismB M N) (S' : BordismB N P) :
    IsClopen (range (inFirst S S')) := by
  have h := (isClopen_range_glueL S S').preimage (surfaceEquiv (glue S S')).symm.continuous
  convert h using 1
  ext z
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨w, ((surfaceEquiv (glue S S')).symm_apply_apply _).symm⟩
  · rintro ⟨w, hw⟩
    exact ⟨w, (congrArg (surfaceEquiv (glue S S')) hw).trans
      ((surfaceEquiv (glue S S')).apply_symm_apply z)⟩

variable {S T : BordismB M N} {S' T' : BordismB N P}

/-- A circle in the first surface is a circle of it. -/
theorem exists_lift_first {γ : C(Circle, (toSurface (glue S S')).carrier)}
    (h : ∀ u, γ u ∈ range (inFirst S S')) :
    ∃ γ₀ : C(Circle, S.carrier), γ = (inFirst S S').comp γ₀ := by
  choose g hg using h
  refine ⟨⟨g, (isEmbedding_inFirst S S').isInducing.continuous_iff.2 ?_⟩,
    ContinuousMap.ext fun u => (hg u).symm⟩
  exact γ.continuous.congr fun u => (hg u).symm

/-- Circles of the first surface which are the same in the whole are the same in it. -/
theorem sameCircle_of_inFirst {γ γ' : C(Circle, S.carrier)}
    (h : SameCircle ((inFirst S S').comp γ) ((inFirst S S').comp γ')) : SameCircle γ γ' := by
  rcases h with h | h
  · exact .inl (homotopic_of_comp_embedding (isEmbedding_inFirst S S')
      (isClopen_range_inFirst S S') h)
  · rw [ContinuousMap.comp_assoc] at h
    exact .inr (homotopic_of_comp_embedding (isEmbedding_inFirst S S')
      (isClopen_range_inFirst S S') h)

/-- **A diffeomorphism which keeps a circle of the first surface splits.** -/
theorem exists_split_of_sameCircle [PreconnectedSpace S.carrier] [PreconnectedSpace T.carrier]
    (f : (toSurface (glue S S')).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (toSurface (glue T T')).carrier)
    (hf : (toSurface (glue S S')).orientation.Preserves (toSurface (glue T T')).orientation f)
    (γ : C(Circle, S.carrier)) (γ' : C(Circle, T.carrier))
    (h : SameCircle ((f.toHomeomorph : C((toSurface (glue S S')).carrier,
      (toSurface (glue T T')).carrier)).comp ((inFirst S S').comp γ)) ((inFirst T T').comp γ')) :
    ∃ a b, collarDiffeo f hf = glueDiffeo a b ∧
      SameCircle ((a.toDiffeomorph.toHomeomorph : C(S.carrier, T.carrier)).comp γ) γ' := by
  have hmem : f (inFirst S S' (γ 1)) ∈ range (inFirst T T') := by
    rcases h with h | h
    · exact mem_of_homotopic h.symm (isClopen_range_inFirst T T') (z := (1 : Circle))
        (mem_range_self _)
    · exact mem_of_homotopic h.symm (isClopen_range_inFirst T T') (z := (1 : Circle))
        (mem_range_self _)
  obtain ⟨v, hv⟩ := hmem
  have hfirst : collarDiffeo f hf (glueL S S' (γ 1)) = glueL T T' v :=
    (congrArg (surfaceEquiv _).symm hv.symm).trans ((surfaceEquiv _).symm_apply_apply _)
  obtain ⟨hl, hr⟩ := mem_range_of_preconnected (collarDiffeo f hf) hfirst
  obtain ⟨a, b, hab⟩ := exists_eq_glueDiffeo (collarDiffeo f hf) hl hr
  refine ⟨a, b, hab, ?_⟩
  have hfw : ∀ w, f (inFirst S S' w) = inFirst T T' (a w) := fun w => by
    have e : collarDiffeo f hf (glueL S S' w) = glueL T T' (a w) :=
      (congrArg (fun p : CollarDiffeo _ _ => p (glueL S S' w)) hab).trans (glueDiffeo_glueL a b w)
    exact ((surfaceEquiv (glue T T')).apply_symm_apply (f (inFirst S S' w))).symm.trans
      (congrArg (surfaceEquiv (glue T T')) e)
  refine sameCircle_of_inFirst (S' := T') ?_
  rw [← ContinuousMap.comp_assoc] at h ⊢
  convert h using 2
  exact ContinuousMap.ext fun w => (hfw w).symm

end BordismPresentation.StandardPiece
