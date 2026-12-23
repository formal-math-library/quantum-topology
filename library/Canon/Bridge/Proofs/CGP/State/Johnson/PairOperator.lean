/-
Operators of the powers of Johnson's generators.
-/
import Canon.Bridge.Proofs.CGP.State.Cylinder.Decorations
import Canon.Bridge.Proofs.CGP.State.Johnson.PairTorelli
import Canon.CGP.MappingClassAction
import Canon.Lemmas.CGP.MappingCylinderOperator
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.PairCylinder

/-!
# Operators of powers of bounding pair maps

A bounding pair map off the base point of a connected decorated surface carries the whole
decoration to itself, and so do its powers.  So every power of a Johnson generator has an
operator on the graded vector space.

## Main results

* `CGP.DecoratedSurface.exists_relabelling_pow`
* `CGP.DecoratedSurface.exists_isDiffeomorphismOperator_pow`
-/

noncomputable section

open Set Function AlgebraicTopology BordismB
open scoped Manifold ContDiff

namespace CGP.DecoratedSurface

variable {r : ℕ} [r.AtLeastTwo] (S : DecoratedSurface r) [ConnectedSpace S.surface.carrier]

/-- The powers of a Johnson generator are classes of relabellings of the image that fix the marks
and the base points. -/
theorem exists_relabelling_pow {a b : Set S.surface.carrier}
    (h : Surface.IsGenusOneBoundingPair (MarkedPoint.pt '' S.marks) a b)
    {φa φb : Surface.Mod S.surface.orientation (MarkedPoint.pt '' S.marks)}
    (ha : Surface.IsDehnTwist S.surface.orientation (MarkedPoint.pt '' S.marks) a φa)
    (hb : Surface.IsDehnTwist S.surface.orientation (MarkedPoint.pt '' S.marks) b φb) (n : ℕ) :
    ∃ (K : Canon.DecoratedSurface.Relabelling S.toOther S.toOther)
      (hK : K.toDiffeomorph.toHomeomorph ∈
        Surface.diffeoGroup S.surface.orientation (MarkedPoint.pt '' S.marks)),
      (∀ p ∈ S.marks, K.toDiffeomorph p.pt = p.pt) ∧ (∀ i, K.toDiffeomorph (S.base i) = S.base i) ∧
      (QuotientGroup.mk ⟨K.toDiffeomorph.toHomeomorph, hK⟩ :
        Surface.Mod S.surface.orientation (MarkedPoint.pt '' S.marks)) = (φa * φb⁻¹) ^ n := by
  obtain ⟨ea, eb, hab, hea, heb, f, hf, hφ⟩ := S.exists_isBoundingPair h ha hb
  have hab' : Canon.IsBoundingPair S.toOther.surface.orientation
      (range fun i => (S.toOther.point i).proj) 1 ea eb := by
    rwa [show (range fun i => (S.toOther.point i).proj) = MarkedPoint.pt '' S.marks from
      S.range_mark_pt]
  obtain ⟨L, hL⟩ := Canon.IsBoundingPair.exists_relabelling (S := S.toOther) hab' hea heb
  have hLf : ∀ x, L.toDiffeomorph x = (f : S.surface.carrier ≃ₜ S.surface.carrier) x := fun x => by
    rw [hL, hf]
    rfl
  have hfix : ∀ x, x ∉ range ea → x ∉ range eb → L.toDiffeomorph x = x := fun x hxa hxb =>
    (hL x).trans (hab'.eventuallyEq_id hxa hxb).self_of_nhds
  induction n with
  | zero =>
    refine ⟨Canon.DecoratedSurface.Relabelling.refl S.toOther, one_mem _, fun _ _ => rfl,
      fun _ => rfl, ?_⟩
    rw [pow_zero]
    rfl
  | succ n ih =>
    obtain ⟨K, hK, hKp, hKb, hKφ⟩ := ih
    have he : (K.trans L).toDiffeomorph.toHomeomorph =
        ((f : S.surface.carrier ≃ₜ S.surface.carrier) * K.toDiffeomorph.toHomeomorph) :=
      Homeomorph.ext fun x => hLf (K.toDiffeomorph x)
    refine ⟨K.trans L, he ▸ mul_mem f.2 hK, fun p hp => ?_, fun i => ?_, ?_⟩
    · show L.toDiffeomorph (K.toDiffeomorph p.pt) = p.pt
      rw [hKp p hp]
      exact hfix _ (disjoint_right.1 hab.disjoint_left_marked (mem_image_of_mem _ hp))
        (disjoint_right.1 hab.disjoint_right_marked (mem_image_of_mem _ hp))
    · show L.toDiffeomorph (K.toDiffeomorph (S.base i)) = S.base i
      rw [hKb i]
      exact hfix _ (disjoint_right.1 hea ⟨i, rfl⟩) (disjoint_right.1 heb ⟨i, rfl⟩)
    · rw [pow_succ', ← hKφ, ← hφ, ← QuotientGroup.mk_mul]
      exact congrArg QuotientGroup.mk (Subtype.ext he)

/-- **Every power of a Johnson generator has an operator on the graded vector space.** -/
theorem exists_isDiffeomorphismOperator_pow [NeZero r] {a b : Set S.surface.carrier}
    (h : Surface.IsGenusOneBoundingPair (MarkedPoint.pt '' S.marks) a b)
    {φa φb : Surface.Mod S.surface.orientation (MarkedPoint.pt '' S.marks)}
    (ha : Surface.IsDehnTwist S.surface.orientation (MarkedPoint.pt '' S.marks) a φa)
    (hb : Surface.IsDehnTwist S.surface.orientation (MarkedPoint.pt '' S.marks) b φb) (n : ℕ) :
    ∃ (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier)
      (hf : f.toHomeomorph ∈
        Surface.diffeoGroup S.surface.orientation (MarkedPoint.pt '' S.marks)),
      QuotientGroup.mk ⟨f.toHomeomorph, hf⟩ = (φa * φb⁻¹) ^ n ∧
        ∃ L, IsDiffeomorphismOperator S f L := by
  obtain ⟨K, hK, hKp, -, hKφ⟩ := S.exists_relabelling_pow h ha hb n
  have hdeg : ∀ p ∈ S.marks, ∃ p' ∈ S.marks,
      p'.pt = K.toDiffeomorph p.pt ∧ p'.degree = p.degree :=
    fun p hp => ⟨p, hp, (hKp p hp).symm, rfl⟩
  obtain ⟨M, hM⟩ := DecoratedCobordism.exists_isMappingCylinder_of_relabelling K hdeg
  have hlag : S.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1
      ⟨K.toDiffeomorph, K.toDiffeomorph.continuous⟩) = S.lagrangian := by
    refine Submodule.ext fun c => ?_
    have e := SetLike.ext_iff.1 K.lagrangian_eq (otherRealCohomologyEquiv S.surface.carrier c)
    erw [Submodule.mem_comap, ← otherRealCohomologyEquiv_map] at e
    rw [Submodule.mem_comap]
    have hmem : ∀ d, otherRealCohomologyEquiv S.surface.carrier d ∈ S.toOther.lagrangian ↔
        d ∈ S.lagrangian := fun d => by
      rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]
    exact ((hmem _).symm.trans e.symm).trans (hmem c)
  obtain ⟨L, hL⟩ := exists_isGradedStateMap_mappingCylinder hM
    ((Manifold.Orientation.preserves_toOther_iff _ _ _).1 K.preserves)
    (map_image_marks_of_relabelling K hdeg) (base_mem_range_of_relabelling K)
    (isPullbackOn_of_relabelling K) hlag
  exact ⟨K.toDiffeomorph, hK, hKφ, L, M, hM, hL⟩

end CGP.DecoratedSurface
