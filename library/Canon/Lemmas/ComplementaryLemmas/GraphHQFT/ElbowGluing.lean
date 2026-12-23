/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ComplementaryLemmas.GraphHQFT.TurnedFilling
import Canon.Lemmas.Supplements.GraphHQFT.Identity.ManifoldGluing
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Unique.Gluing

/-!
# A closed manifold with an elbow along a surface

A closed manifold is glued from two pieces along a surface.  It is also glued from the disjoint
union of both and from an elbow over the surface, which is a part of a collar in the first piece.

## Main results

* `ComplementaryLemmas.SurgeryQuotient.exists_elbowGluing`: the gluing with the elbow.
-/

open Set Function CategoryTheory MonoidalCategory TensorCat HQFT Manifold FieldTheoryResults.HQFTUnique
open FurtherTheory.GraphHQFT
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace ComplementaryLemmas.SurgeryQuotient

/-- Empty surfaces are homeomorphic. -/
def emptyHomeomorph {Y : Type*} [TopologicalSpace Y] {y : Y} {n : ℕ} {M N : XManifold.{0} Y y n}
    (hM : IsEmpty M.M) (hN : IsEmpty N.M) : M.XHomeomorph N where
  toDiffeomorph :=
    { toEquiv := .equivOfIsEmpty _ _
      contMDiff_toFun := fun m => hM.elim m
      contMDiff_invFun := fun m => hN.elim m }
  isPreserving m := hM.elim m
  image_basepoints := Set.ext fun m => hN.elim m
  charMap_comp m := hM.elim m

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G] {k : Type w} [Field k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {L M N : XManifold.{0} X x 2} {P : ColouredCobordism (.ofXManifold S φ L) (.ofXManifold S φ M)}
  {R : ColouredCobordism (.ofXManifold S φ M) (.ofXManifold S φ N)}
  {Q : ColouredCobordism (.ofXManifold S φ L) (.ofXManifold S φ N)}

/-- **The elbow in a collar**: the manifold of `Q`, which is glued from those of `P` and `R` along
the surface `M`, is glued from the disjoint union of both and the elbow over `M`. -/
theorem exists_elbowGluing (hL : IsEmpty L.M) (hN : IsEmpty N.M)
    (D : XCobordism.Gluing P.bare R.bare Q.bare
      ⟨P.target.toDiffeomorph.symm.trans R.source.toDiffeomorph, P.isPreserving_seam R,
        P.image_basepoints_seam R, fun _ => rfl⟩)
    {q : (ColouredSurface.ofXManifold S φ M).marks → ℝ × ℝ → M.M} {c : P.target.Collar q}
    (E : c.Push) {P' : ColouredFilling S φ (reverseManifold M)} (T : Turned R P')
    (s : (sumCobordism P.bare P'.toXGraph.bare).xBase₁.XHomeomorph
      ((cap M.cylinderCobordism).map (ContinuousMap.const X PUnit.unit) rfl).xBase₀)
    (hs₀ : ∀ m, s.toDiffeomorph (.inl (P.target.toDiffeomorph m)) = .inl m)
    (hs₁ : ∀ m, s.toDiffeomorph (.inr (P'.target.toDiffeomorph m)) = .inr m) :
    ∃ G : XCobordism.Gluing (sumCobordism P.bare P'.toXGraph.bare)
        ((cap M.cylinderCobordism).map (ContinuousMap.const X PUnit.unit) rfl) Q.bare s,
      (∀ w, G.j₀ (.inl w) = D.j₀ (E.toFun w)) ∧ (∀ w, G.j₀ (.inr w) = D.j₁ (T.toDiffeomorph w)) ∧
        ∀ t m, G.j₁ (M.slice t m) = D.j₀ (c.map (halfLineMk (1 - t), m)) := by
  obtain ⟨j, hj, hji, hjp, hjs⟩ := P.target.isEnd.exists_cylinder_map (L := M)
    c.isLocalDiffeomorph c.injective c.map_zero
  replace hjs : ∀ t m, j (M.slice t m) = c.map (halfLineMk (1 - t), m) := hjs
  obtain ⟨hinter, hunion⟩ := range_pushOffCollar E.range_toFun
    (fun m => (congrArg E.toFun (c.map_zero m)).trans (E.toFun_toFun m))
    (M.range_cylinder_map (e := fun t => 1 - t) (fun _ => sub_sub_self _ _)
      (fun t ht => ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩) hjs)
  have hbot (m) : j (M.slice ⊥ m) = E.toFun (P.target.toFun m) := (hjs ⊥ m).trans
    ((congrArg (fun t => c.map (halfLineMk t, m)) (sub_zero 1)).trans (E.toFun_toFun m).symm)
  have htop (m) : j (M.slice ⊤ m) = P.target.toFun m := (hjs ⊤ m).trans
    ((congrArg (fun t => c.map (halfLineMk t, m)) (sub_self 1)).trans (c.map_zero m))
  have hseam (m) : D.j₀ (P.target.toFun m) = D.j₁ (R.source.toFun m) :=
    (D.glue (P.target.toDiffeomorph m)).trans (congrArg (fun m => D.j₁ (R.source.toFun m))
      (P.target.toDiffeomorph.symm_apply_apply m))
  have hincl (m) : P.space.incl₁ m = P.target.toFun (P.target.toDiffeomorph.symm m) :=
    (congrArg P.space.incl₁ (P.target.toDiffeomorph.apply_symm_apply m)).symm
  have hmem {w v} (h : D.j₀ w = D.j₁ v) : ∃ m, w = P.target.toFun m ∧ v = R.source.toFun m := by
    obtain ⟨m, hm⟩ := D.range_inter.subset ⟨⟨w, rfl⟩, ⟨v, h.symm⟩⟩
    have hw := (D.isClosedEmbedding₀.injective hm).symm.trans (hincl m)
    exact ⟨_, hw, D.isClosedEmbedding₁.injective
      (h.symm.trans ((congrArg D.j₀ hw).trans (hseam _)))⟩
  have hdis (w v) : D.j₀ (E.toFun w) ≠ D.j₁ v := fun h => by
    obtain ⟨m, hm, -⟩ := hmem h
    refine E.range_toFun.subset ⟨w, rfl⟩ ⟨(halfLineMk 0, m), ?_, (c.map_zero m).trans hm.symm⟩
    exact (halfLineCoord_mk_of_nonneg le_rfl).trans_lt one_pos
  have hsmooth : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞
      (Sum.elim (D.j₀ ∘ E.toFun) (D.j₁ ∘ T.toDiffeomorph)) :=
    (D.contMDiff₀.comp E.contMDiff).sumElim (D.contMDiff₁.comp T.toDiffeomorph.contMDiff)
  have hglue (m : (sumCobordism P.bare P'.toXGraph.bare).base₁.M) :
      Sum.elim (D.j₀ ∘ E.toFun) (D.j₁ ∘ T.toDiffeomorph)
        ((sumCobordism P.bare P'.toXGraph.bare).incl₁ m) =
          D.j₀ (j ((cap M.cylinderCobordism).incl₀ (s.toDiffeomorph m))) := by
    rcases m with m | m
    · obtain ⟨m, rfl⟩ := P.target.toDiffeomorph.surjective m
      exact congrArg D.j₀ ((hbot m).symm.trans
        (congrArg (fun m => j ((cap M.cylinderCobordism).incl₀ m)) (hs₀ m).symm))
    · obtain ⟨m, rfl⟩ := P'.target.toDiffeomorph.surjective m
      refine (congrArg D.j₁ (T.apply_target m)).trans ((hseam m).symm.trans (congrArg D.j₀ ?_))
      exact (htop m).symm.trans
        (congrArg (fun m => j ((cap M.cylinderCobordism).incl₀ m)) (hs₁ m).symm)
  have h₀ : IsEmpty (sumCobordism P.bare P'.toXGraph.bare).xBase₀.M := isEmpty_sum.2
    ⟨P.source.toDiffeomorph.symm.toEquiv.isEmpty_congr.2 hL, P'.isFilling.1⟩
  have h₁ : IsEmpty (cap M.cylinderCobordism).base₁.M := inferInstanceAs (IsEmpty PEmpty)
  refine ⟨{
    j₀ := Sum.elim (D.j₀ ∘ E.toFun) (D.j₁ ∘ T.toDiffeomorph)
    j₁ := D.j₀ ∘ j
    isClosedEmbedding₀ := hsmooth.continuous.isClosedEmbedding
      ((D.isClosedEmbedding₀.injective.comp E.injective).sumElim
        (D.isClosedEmbedding₁.injective.comp T.toDiffeomorph.injective) fun w v => hdis w _)
    isClosedEmbedding₁ := D.isClosedEmbedding₀.comp (hj.continuous.isClosedEmbedding hji)
    contMDiff₀ := hsmooth
    contMDiff₁ := D.contMDiff₀.comp hj
    isPreserving₀ := isPreserving_sumElim (fun y => (hsmooth y).mdifferentiableAt (by simp))
      (D.isPreserving₀.comp E.isPreserving (fun y => (D.contMDiff₀ y).mdifferentiableAt (by simp))
        fun y => (E.contMDiff y).mdifferentiableAt (by simp))
      (D.isPreserving₁.comp T.embedding.isPreserving
        (fun y => (D.contMDiff₁ y).mdifferentiableAt (by simp))
        fun y => (T.toDiffeomorph.contMDiff y).mdifferentiableAt (by simp))
    isPreserving₁ := D.isPreserving₀.comp hjp
      (fun y => (D.contMDiff₀ y).mdifferentiableAt (by simp))
      fun y => (hj y).mdifferentiableAt (by simp)
    glue := hglue
    range_inter := ?_
    range_union := ?_
    base₀ := emptyHomeomorph h₀ (Q.source.toDiffeomorph.symm.toEquiv.isEmpty_congr.2 hL)
    base₁ := emptyHomeomorph h₁ (Q.target.toDiffeomorph.symm.toEquiv.isEmpty_congr.2 hN)
    incl₀_comp := fun m => h₀.elim m
    incl₁_comp := fun m => h₁.elim m
    charMap₀ := fun _ => rfl
    charMap₁ := fun _ => rfl }, fun _ => rfl, fun _ => rfl, fun t m => congrArg D.j₀ (hjs t m)⟩
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨w | v, rfl⟩, ⟨z, hz⟩⟩
      · obtain ⟨m, hm⟩ := hinter.subset ⟨⟨w, rfl⟩, ⟨z, D.isClosedEmbedding₀.injective hz⟩⟩
        refine ⟨.inl (P.target.toDiffeomorph m), congrArg (fun w => D.j₀ w) ?_⟩
        exact (congrArg E.toFun (c.map_zero m)).symm.trans hm
      · obtain ⟨m, -, hm⟩ := hmem hz
        exact ⟨.inr (P'.target.toDiffeomorph m),
          congrArg (fun v => D.j₁ v) ((T.apply_target m).trans hm.symm)⟩
    · rintro _ ⟨m, rfl⟩
      exact ⟨⟨_, rfl⟩, ⟨_, (hglue m).symm⟩⟩
  · refine eq_univ_of_forall fun y => ?_
    obtain ⟨w, rfl⟩ | ⟨v, rfl⟩ := D.range_union.superset (mem_univ y)
    · obtain ⟨w, rfl⟩ | ⟨z, rfl⟩ := hunion.superset (mem_univ w)
      · exact .inl ⟨.inl w, rfl⟩
      · exact .inr ⟨z, rfl⟩
    · obtain ⟨v, rfl⟩ := T.toDiffeomorph.surjective v
      exact .inl ⟨.inr v, rfl⟩

end ComplementaryLemmas.SurgeryQuotient

end
