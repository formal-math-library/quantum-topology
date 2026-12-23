/-
Isomorphisms of gluings along manifolds without points split into their pieces.
-/
import Canon.Lemmas.Bordism.Cut
import Canon.Lemmas.Bordism.Oriented.TwoClassAssoc
import Canon.Lemmas.Manifold.DiffeomorphOfInterior

/-!
# Isomorphisms of disjoint gluings

A gluing along a manifold without points is a disjoint union of its two pieces.  An isomorphism of
two such gluings which carries each piece into the piece in the same position is glued from
isomorphisms of the pieces.

## Main results

* `isClopen_range_glueL`: the first piece is open and closed.
* `exists_eq_glueDiffeo`: the splitting.
-/

open scoped Manifold ContDiff
open Set BordismB

noncomputable section

namespace BordismPresentation.Generation

section Embeddings

variable {n : ℕ} {M N P : ClosedOrientedManifold n} [IsEmpty N.carrier] (S : BordismB M N)
  (S' : BordismB N P)

/-- The inclusion of the first piece is a local diffeomorphism. -/
theorem isLocalDiffeomorph_glueL :
    IsLocalDiffeomorph (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ (glueL S S') := fun w =>
  isLocalDiffeomorphAt_glueInl S S' w fun ⟨q, _⟩ => isEmptyElim q.2

/-- The inclusion of the second piece is a local diffeomorphism. -/
theorem isLocalDiffeomorph_glueR :
    IsLocalDiffeomorph (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ (glueR S S') := fun w =>
  isLocalDiffeomorphAt_glueInr S S' w fun ⟨q, _⟩ => isEmptyElim q.2

/-- The inclusion of the first piece preserves orientation. -/
theorem preserves_glueL : S.orientation.Preserves (BordismB.glue S S').orientation (glueL S S') :=
  fun w => preservesAt_glueInl S S' w fun ⟨q, _⟩ => isEmptyElim q.2

/-- The inclusion of the second piece preserves orientation. -/
theorem preserves_glueR :
    S'.orientation.Preserves (BordismB.glue S S').orientation (glueR S S') :=
  fun w => preservesAt_glueInr S S' w fun ⟨q, _⟩ => isEmptyElim q.2

/-- The two pieces are disjoint. -/
theorem glueL_ne_glueR (w : S.carrier) (v : S'.carrier) : glueL S S' w ≠ glueR S S' v := fun h => by
  obtain ⟨y, -⟩ := (glueInl_eq_glueInr_iff S S' w v).1 h
  exact isEmptyElim y

/-- The first piece is open and closed. -/
theorem isClopen_range_glueL : IsClopen (range (glueL S S')) :=
  ⟨(isCompact_range (isLocalDiffeomorph_glueL S S').contMDiff.continuous).isClosed,
    (isLocalDiffeomorph_glueL S S').isOpenMap.isOpen_range⟩

end Embeddings

section Split

variable {n : ℕ} {M N M' N' M'' N'' : ClosedOrientedManifold n}

/-- An isomorphism carrying an embedded bordism without ends onto another restricts to an
isomorphism of the two. -/
theorem exists_collarDiffeo_restrict [IsEmpty M.carrier] [IsEmpty N.carrier] {X Y : BordismB M N}
    {A B : BordismB M' N'} {i : X.carrier → A.carrier} {j : Y.carrier → B.carrier}
    (hi : IsLocalDiffeomorph (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ i)
    (hj : IsLocalDiffeomorph (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ j)
    (hi' : Function.Injective i) (hj' : Function.Injective j)
    (hio : X.orientation.Preserves A.orientation i) (hjo : Y.orientation.Preserves B.orientation j)
    (p : CollarDiffeo A B) (h : ∀ w, p (i w) ∈ range j) (h' : ∀ v, ∃ w, p (i w) = j v) :
    ∃ a : CollarDiffeo X Y, ∀ w, p (i w) = j (a w) := by
  choose a ha using h
  have hcj : Continuous j := hj.contMDiff.continuous
  have hca : Continuous a :=
    (hcj.isClosedEmbedding hj').isInducing.continuous_iff.2
      ((p.toDiffeomorph.continuous.comp hi.contMDiff.continuous).congr fun w => (ha w).symm)
  have hpi : IsLocalDiffeomorph (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ (p.toDiffeomorph ∘ i) := fun w =>
    IsLocalDiffeomorphAt.comp _ _ (hi w) (p.toDiffeomorph.isLocalDiffeomorph (i w))
  have hloc : IsLocalDiffeomorph (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ a := fun w =>
    Manifold.isLocalDiffeomorphAt_of_comp_of_continuousAt (hj (a w))
      ((show j ∘ a = p.toDiffeomorph ∘ i from funext ha).symm ▸ hpi w) hca.continuousAt
  have hbij : Function.Bijective a := by
    refine ⟨fun w w' e => hi' (p.toDiffeomorph.injective ?_), fun v => ?_⟩
    · exact (ha w).symm.trans ((congrArg j e).trans (ha w'))
    · obtain ⟨w, hw⟩ := h' v
      exact ⟨w, hj' ((ha w).trans hw)⟩
  refine ⟨⟨hloc.diffeomorphOfBijective hbij, ?_, ⟨1, one_pos, fun q => isEmptyElim q.2⟩,
    ⟨1, one_pos, fun q => isEmptyElim q.2⟩⟩, fun w => (ha w).symm⟩
  exact Manifold.Orientation.preserves_of_comp_eq hio hjo p.preserves
    (hi.contMDiff.mdifferentiable (by simp)) (hj.contMDiff.mdifferentiable (by simp))
    (p.toDiffeomorph.contMDiff.mdifferentiable (by simp))
    (hloc.contMDiff.mdifferentiable (by simp)) ha

variable {P : ClosedOrientedManifold n} [IsEmpty M.carrier] [IsEmpty N.carrier] [IsEmpty P.carrier]
  {S T : BordismB M N} {S' T' : BordismB N P}

/-- An isomorphism of gluings which carries each piece into the piece in the same position is
glued from isomorphisms of the pieces. -/
theorem exists_eq_glueDiffeo (p : CollarDiffeo (BordismB.glue S S') (BordismB.glue T T'))
    (hl : ∀ w, p (glueL S S' w) ∈ range (glueL T T'))
    (hr : ∀ w, p (glueR S S' w) ∈ range (glueR T T')) :
    ∃ a b, p = glueDiffeo a b := by
  obtain ⟨a, ha⟩ := exists_collarDiffeo_restrict (isLocalDiffeomorph_glueL S S')
    (isLocalDiffeomorph_glueL T T') (injective_glueInl S S') (injective_glueInl T T')
    (preserves_glueL S S') (preserves_glueL T T') p hl fun v => by
      obtain ⟨z, hz⟩ := p.toDiffeomorph.surjective (glueL T T' v)
      rcases glue_cases S S' z with ⟨w, rfl⟩ | ⟨w, rfl⟩
      · exact ⟨w, hz⟩
      · obtain ⟨u, hu⟩ := hr w
        exact absurd (hu.trans hz).symm (glueL_ne_glueR T T' v u)
  obtain ⟨b, hb⟩ := exists_collarDiffeo_restrict (isLocalDiffeomorph_glueR S S')
    (isLocalDiffeomorph_glueR T T') (injective_glueInr S S') (injective_glueInr T T')
    (preserves_glueR S S') (preserves_glueR T T') p hr fun v => by
      obtain ⟨z, hz⟩ := p.toDiffeomorph.surjective (glueR T T' v)
      rcases glue_cases S S' z with ⟨w, rfl⟩ | ⟨w, rfl⟩
      · obtain ⟨u, hu⟩ := hl w
        exact absurd (hu.trans hz) (glueL_ne_glueR T T' u v)
      · exact ⟨w, hz⟩
  exact ⟨a, b, (isGluing_glueL_glueR S S').collarDiffeo_ext
    (fun w => (ha w).trans (glueDiffeo_glueL a b w).symm)
    fun w => (hb w).trans (glueDiffeo_glueR a b w).symm⟩

end Split

end BordismPresentation.Generation
