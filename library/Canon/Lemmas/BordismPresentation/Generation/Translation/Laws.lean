/-
The translation of bordisms of closed surfaces respects composition, reversal and diffeomorphisms.
-/
import Canon.Bordism.Dual
import Canon.Lemmas.Bordism.Category
import Canon.Lemmas.BordismPresentation.Generation.Translation.Cobordism
import Canon.Lemmas.BordismPresentation.Model.TimeReverse

/-!
# The laws of the translation

The translation of a gluing of bordisms of closed surfaces is a vertical gluing, that of a
reversed bordism is the time-reversal, and that of the bordism of a diffeomorphism of closed
surfaces is the mapping cylinder of the corresponding isomorphism of bordisms.

## Main results

* `BordismPresentation.Generation.toClass_comp`: composites go to vertical composites.
* `BordismPresentation.Generation.toClass_ofDiffeo`, `BordismPresentation.Generation.toClass_id`.
* `BordismPresentation.Generation.toClass_reverse`: reverses go to time-reversals.
-/

open scoped Manifold ContDiff
open Set Function Manifold BordismB

noncomputable section

namespace BordismPresentation

namespace Generation

variable {M N : ClosedOrientedManifold 1} [IsEmpty M.carrier] [IsEmpty N.carrier]
  {S T U : BordismB M N}

/-- A local diffeomorphism between bordisms of surfaces which preserves orientation at a point
does so between their translations. -/
theorem preservesAt_translated {L L' K K' : ClosedOrientedManifold 2} {W : BordismB L L'}
    {X : BordismB K K'} {j : W.carrier → X.carrier} {w : TwoCarrier W}
    (hj : IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j ((twoCarrierEquiv W).symm w))
    (ho : W.orientation.PreservesAt X.orientation j ((twoCarrierEquiv W).symm w)) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ∞
        (twoCarrierEquiv X ∘ j ∘ (twoCarrierEquiv W).symm) w ∧
      (twoOrientation W).PreservesAt (twoOrientation X)
        (twoCarrierEquiv X ∘ j ∘ (twoCarrierEquiv W).symm) w :=
  ⟨(((twoCarrierEquiv W).symm.isLocalDiffeomorph w).comp _ _ hj).comp _ _
      ((twoCarrierEquiv X).isLocalDiffeomorph _),
    Manifold.Orientation.PreservesAt.comp (g := twoCarrierEquiv X)
      (f := j ∘ (twoCarrierEquiv W).symm) (preserves_twoCarrierEquiv X _)
      (Manifold.Orientation.PreservesAt.comp (g := j) (f := (twoCarrierEquiv W).symm) ho
        (preserves_twoCarrierEquiv_symm W w) (hj.mdifferentiableAt (by simp))
        ((twoCarrierEquiv W).symm.mdifferentiable (by simp) _))
      ((twoCarrierEquiv X).mdifferentiable (by simp) _)
      ((hj.mdifferentiableAt (by simp)).comp w
        ((twoCarrierEquiv W).symm.mdifferentiable (by simp) w))⟩

/-- **The translation of a gluing is a vertical gluing.** -/
theorem isVerticalGluing_toTwo {W₁ : BordismB (toSurface S) (toSurface T)}
    {W₂ : BordismB (toSurface T) (toSurface U)} {X : BordismB (toSurface S) (toSurface U)}
    {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}
    (h : BordismB.IsGluing W₁ W₂ X j₁ j₂) :
    TwoBordism.IsVerticalGluing (toTwo W₁) (toTwo W₂) (toTwo X)
      (twoCarrierEquiv X ∘ j₁ ∘ (twoCarrierEquiv W₁).symm)
      (twoCarrierEquiv X ∘ j₂ ∘ (twoCarrierEquiv W₂).symm) := by
  have := isEmpty_cylinder_carrier M
  have := isEmpty_cylinder_carrier N
  obtain ⟨⟨hc₁, hc₂⟩, ⟨hi₁, hi₂⟩, ⟨hu, heq⟩, hl₁, hl₂, hb, ⟨ε₁, hε₁, hs⟩, ε₂, hε₂, ht⟩ := h
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, fun a b => ?_⟩, fun a ha => ?_, fun b hb' => ?_, fun y => ?_,
    isFaceCollar_of_compactSpace (isLocalDiffeomorph_twoCollar W₁.isLocalDiffeomorph_outCollar)
      (injective_twoCollar W₁.injective_outCollar),
    isFaceCollar_of_compactSpace (isLocalDiffeomorph_twoCollar W₂.isLocalDiffeomorph_inCollar)
      (injective_twoCollar W₂.injective_inCollar)⟩,
    ⟨ε₁, hε₁, fun p hp => congrArg (twoCarrierEquiv X) ?_⟩,
    ⟨ε₂, hε₂, fun p hp => congrArg (twoCarrierEquiv X) ?_⟩,
    id, id, 1, one_pos, fun _ _ x => isEmptyElim x, fun _ _ x => isEmptyElim x⟩
  · exact (twoCarrierEquiv X).continuous.comp (hc₁.comp (twoCarrierEquiv W₁).symm.continuous)
  · exact (twoCarrierEquiv X).continuous.comp (hc₂.comp (twoCarrierEquiv W₂).symm.continuous)
  · exact (twoCarrierEquiv X).injective.comp (hi₁.comp (twoCarrierEquiv W₁).symm.injective)
  · exact (twoCarrierEquiv X).injective.comp (hi₂.comp (twoCarrierEquiv W₂).symm.injective)
  · refine eq_univ_of_forall fun x => ?_
    rcases (hu.symm ▸ mem_univ ((twoCarrierEquiv X).symm x) :
        (twoCarrierEquiv X).symm x ∈ range j₁ ∪ range j₂) with ⟨a, ha⟩ | ⟨b, hb'⟩
    · exact Or.inl ⟨twoCarrierEquiv W₁ a,
        (congrArg (twoCarrierEquiv X) ha).trans ((twoCarrierEquiv X).apply_symm_apply x)⟩
    · exact Or.inr ⟨twoCarrierEquiv W₂ b,
        (congrArg (twoCarrierEquiv X) hb').trans ((twoCarrierEquiv X).apply_symm_apply x)⟩
  · constructor
    · intro hab
      obtain ⟨y, hy₁, hy₂⟩ := (heq _ _).1 ((twoCarrierEquiv X).injective hab)
      exact ⟨(surfaceEquiv T).symm y, hy₁, hy₂⟩
    · rintro ⟨y, rfl, rfl⟩
      exact congrArg (twoCarrierEquiv X) ((heq _ _).2 ⟨surfaceEquiv T y, rfl, rfl⟩)
  · have hw : (twoCarrierEquiv W₁).symm a ∉ W₁.outCollar '' {p | p.1.1 0 = 0} := fun hm => ha <| by
      show a ∈ twoCollar W₁ T W₁.outCollar '' _
      rw [image_twoCollar]
      exact ⟨_, hm, (twoCarrierEquiv W₁).apply_symm_apply a⟩
    exact preservesAt_translated (hl₁ _ hw).1 (hl₁ _ hw).2
  · have hw : (twoCarrierEquiv W₂).symm b ∉ W₂.inCollar '' {p | p.1.1 0 = 0} := fun hm => hb' <| by
      show b ∈ twoCollar W₂ T W₂.inCollar '' _
      rw [image_twoCollar]
      exact ⟨_, hm, (twoCarrierEquiv W₂).apply_symm_apply b⟩
    exact preservesAt_translated (hl₂ _ hw).1 (hl₂ _ hw).2
  · have h' : seamBicollar (twoCollar W₁ T W₁.outCollar) (twoCollar W₂ T W₂.inCollar)
        (twoCarrierEquiv X ∘ j₁ ∘ (twoCarrierEquiv W₁).symm)
        (twoCarrierEquiv X ∘ j₂ ∘ (twoCarrierEquiv W₂).symm) =
        twoCarrierEquiv X ∘ bicollar W₁ W₂ j₁ j₂ ∘
          prodCongrDiffeomorph (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞) (surfaceEquiv T) := by
      funext p
      rcases p with ⟨s, q⟩
      by_cases hle : s ≤ 0
      · exact ((if_pos hle).trans rfl).trans (congrArg (twoCarrierEquiv X) (if_pos hle).symm)
      · exact ((if_neg hle).trans rfl).trans (congrArg (twoCarrierEquiv X) (if_neg hle).symm)
    exact isLocalDiffeomorphAt_congr_of_eventuallyEq
      ((((prodCongrDiffeomorph (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞)
        (surfaceEquiv T)).isLocalDiffeomorph _).comp _ _ (hb _)).comp _ _
          ((twoCarrierEquiv X).isLocalDiffeomorph _))
      (Filter.EventuallyEq.of_eq h'.symm)
  · exact hs (collarEquiv S p) hp
  · exact ht (collarEquiv U p) hp

/-- **Composites go to vertical composites.** -/
theorem toClass_comp (x : BordismB.Hom (toSurface S) (toSurface T))
    (y : BordismB.Hom (toSurface T) (toSurface U)) :
    toClass (x.comp y) = TwoBordism.Class.vcomp (toClass x) (toClass y) := by
  obtain ⟨W₁, W₂, X, j₁, j₂, h₁, h₂, h₃, h⟩ := BordismB.Hom.isComp_comp x y
  rw [← h₁, ← h₂, ← h₁, ← h₂] at *
  exact TwoBordism.Class.IsVComp.eq_vcomp
    ⟨toTwo W₁, toTwo W₂, toTwo X, _, _, rfl, rfl, (congrArg toClass h₃ :), isVerticalGluing_toTwo h⟩

/-- **The bordism of a diffeomorphism of closed surfaces goes to the mapping cylinder** of the
isomorphism of bordisms with the same values. -/
theorem toClass_ofDiffeo
    (f : (toSurface S).carrier ≃ₘ^∞⟮𝓡 (1 + 1), 𝓡 (1 + 1)⟯ (toSurface T).carrier)
    (hf : (toSurface S).orientation.Preserves (toSurface T).orientation f) :
    toClass (BordismB.Hom.ofDiffeo f hf) = TwoBordism.Class.ofDiffeo (collarDiffeo f hf) := by
  have := isEmpty_cylinder_carrier M
  have := isEmpty_cylinder_carrier N
  let e : (BordismB.cylinder (toSurface S)).carrier ≃ₘ^∞⟮𝓡∂ (1 + 1 + 1),
      (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯ Icc (0 : ℝ) 1 × S.carrier :=
    (cylinderDiffeomorph (toSurface S)).trans
      (prodCongrDiffeomorph (Diffeomorph.refl (𝓡∂ 1) (Icc (0 : ℝ) 1) ∞) (surfaceEquiv S).symm)
  have he : (BordismB.cylinder (toSurface S)).orientation.Preserves
      ((Manifold.Orientation.icc 0 1).prod S.orientation) e :=
    fun x => Manifold.Orientation.PreservesAt.comp
      (g := prodCongrDiffeomorph (Diffeomorph.refl (𝓡∂ 1) (Icc (0 : ℝ) 1) ∞) (surfaceEquiv S).symm)
      (f := cylinderDiffeomorph (toSurface S))
      (Manifold.Orientation.Preserves.prodMap
        (Manifold.Orientation.preserves_diffeomorph_refl _) (preserves_surfaceEquiv_symm S)
        ((Diffeomorph.refl (𝓡∂ 1) (Icc (0 : ℝ) 1) ∞).mdifferentiable (by simp))
        ((surfaceEquiv S).symm.mdifferentiable (by simp)) _)
      (preserves_cylinderDiffeomorph (toSurface S) x)
      ((prodCongrDiffeomorph (Diffeomorph.refl (𝓡∂ 1) (Icc (0 : ℝ) 1) ∞)
        (surfaceEquiv S).symm).mdifferentiable (by simp) _)
      ((cylinderDiffeomorph (toSurface S)).mdifferentiable (by simp) _)
  let ψ : TwoCarrier (BordismB.cylinder (toSurface S)) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)),
      (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯ Icc (0 : ℝ) 1 × S.carrier :=
    (twoCarrierEquiv (BordismB.cylinder (toSurface S))).symm.trans e
  have hψ : (twoOrientation (BordismB.cylinder (toSurface S))).Preserves
      ((Manifold.Orientation.icc 0 1).prod S.orientation) ψ := fun x =>
    Manifold.Orientation.PreservesAt.comp (g := e)
      (f := (twoCarrierEquiv (BordismB.cylinder (toSurface S))).symm) (he _)
      (preserves_twoCarrierEquiv_symm _ x) (e.mdifferentiable (by simp) _)
      ((twoCarrierEquiv (BordismB.cylinder (toSurface S))).symm.mdifferentiable (by simp) _)
  rw [BordismB.Hom.ofDiffeo_eq_mk, toClass_mk]
  exact TwoBordism.Class.mk_eq_mk_iff.2 ⟨ψ, hψ, 1, one_pos, fun p _ => rfl, fun p _ => rfl,
    fun p => isEmptyElim p.2, fun p => isEmptyElim p.2⟩

/-- The identity goes to the class of the cylinder. -/
theorem toClass_id : toClass (BordismB.Hom.id (toSurface S)) = TwoBordism.Class.id S := by
  rw [← BordismB.Hom.ofDiffeo_refl, toClass_ofDiffeo, ← TwoBordism.Class.ofDiffeo_refl]
  exact congrArg TwoBordism.Class.ofDiffeo
    (CollarDiffeo.ext fun x => (surfaceEquiv S).symm_apply_apply x)

/-- **Reverses go to time-reversals.** -/
theorem toClass_reverse (x : BordismB.Hom (toSurface S) (toSurface T)) :
    toClass (BordismB.Hom.reverse x) = classTimeReverse (toClass x) := by
  have := isEmpty_cylinder_carrier M
  have := isEmpty_cylinder_carrier N
  obtain ⟨W, rfl⟩ := x.exists_rep
  refine TwoBordism.Class.mk_eq_mk_iff.2 ⟨Diffeomorph.refl _ (TwoCarrier W) ∞, ?_, 1, one_pos,
    fun p _ => rfl, fun p _ => rfl, fun p => isEmptyElim p.2, fun p => isEmptyElim p.2⟩
  show (twoOrientation W.reverse).Preserves (-twoOrientation W) id
  rw [show twoOrientation W.reverse = -twoOrientation W from
    ModelChange.orientation_neg _ _ W.orientation]
  exact Manifold.Orientation.Preserves.id _

end Generation

end BordismPresentation
