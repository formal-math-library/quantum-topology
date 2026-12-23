/-
Gluings of surface bordisms in the two parts of the library.
-/
import Canon.Bridge.Proofs.Bordism.CollarModel
import Canon.Bordism.Gluing
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Bordism.GluingUnique

/-!
# Gluings of bordisms in the two parts of the library

A gluing of two bordisms of surfaces, in the sense of the recognition principle of this library,
is diffeomorphic to the composite formed in the other part of the library from the same two bordisms, by a
map which carries the two pieces to the two pieces and the collars to the collars.

## Main results

* `BordismB.IsGluing.exists_toOtherDiffeomorph`: the comparison with the composite.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace BordismB

/-- A point of a bordism as a point of the same bordism in the other part of the library. -/
def toOtherPoint {S T : ClosedOrientedManifold 2} (W : BordismB S T) :
    W.carrier ≃ W.toOther.carrier :=
  Manifold.ModelChange.equiv collarHomeomorph.symm.toOpenPartialHomeomorph W.carrier
    (chartAt_mem_collarHomeomorph_source W.carrier)

/-- The points of the half line with one coordinate are the same in both parts of the library. -/
theorem halfLineMk_eq (t : ℝ) : Manifold.halfLineMk t = Canon.Manifold.halfLineMk t :=
  EuclideanHalfSpace.ext _ _ <| PiLp.ext fun i => by
    rw [Fin.fin_one_eq_zero i]
    simp [Manifold.halfLineMk, Canon.Manifold.halfLineMk]

/-- The end point of the half line is the point with coordinate `0`. -/
theorem halfLineMk_zero : Manifold.halfLineMk 0 = (0 : EuclideanHalfSpace 1) :=
  (halfLineMk_eq 0).trans (Canon.Manifold.halfLineMk_of_nonpos le_rfl)

/-- Off the outgoing boundary, in the two ways of writing it. -/
theorem notMem_outSeam_iff {S T : ClosedOrientedManifold 2} (W : BordismB S T) (w : W.carrier) :
    w ∉ W.outCollar '' {p | p.1.1 0 = 0} ↔
      W.toOtherPoint w ∉ range fun y => W.toOther.outCollar (y, 0) := by
  rw [IsGluing.mem_outSeam_iff]
  simp only [mem_range, comp_apply, Prod.swap, halfLineMk_zero]
  exact not_congr (exists_congr fun y => ⟨fun h => congrArg _ h.symm,
    fun h => ((W.toOtherPoint).injective h).symm⟩)

/-- Off the incoming boundary, in the two ways of writing it. -/
theorem notMem_inSeam_iff {S T : ClosedOrientedManifold 2} (W : BordismB S T) (w : W.carrier) :
    w ∉ W.inCollar '' {p | p.1.1 0 = 0} ↔
      W.toOtherPoint w ∉ range fun y => W.toOther.inCollar (y, 0) := by
  rw [IsGluing.mem_inSeam_iff]
  simp only [mem_range, comp_apply, Prod.swap, halfLineMk_zero]
  exact not_congr (exists_congr fun y => ⟨fun h => congrArg _ h.symm,
    fun h => ((W.toOtherPoint).injective h).symm⟩)

namespace IsGluing

variable {S T U : ClosedOrientedManifold 2} {W₁ : BordismB S T} {W₂ : BordismB T U}
  {X : BordismB S U} {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}

/-- The map from the composite of the other part of the library to a gluing. -/
def otherDesc (h : IsGluing W₁ W₂ X j₁ j₂) :
    (W₁.toOther.gluing W₂.toOther).Space → X.toOther.carrier :=
  (W₁.toOther.gluing W₂.toOther).desc (fun w => X.toOtherPoint
      (j₁ ((W₁.toOtherPoint).symm w)))
    (fun w => X.toOtherPoint
      (j₂ ((W₂.toOtherPoint).symm w)))
    fun y => congrArg _ ((h.eq_iff _ _).2 ⟨y, by rw [halfLineMk_zero]; rfl,
      by rw [halfLineMk_zero]; rfl⟩)

variable (h : IsGluing W₁ W₂ X j₁ j₂)
include h

/-- On the first piece the comparison map is `j₁`. -/
@[simp] theorem otherDesc_inl (w : W₁.carrier) :
    h.otherDesc ((W₁.toOther.gluing W₂.toOther).inl (W₁.toOtherPoint w)) =
      X.toOtherPoint (j₁ w) :=
  rfl

/-- On the second piece the comparison map is `j₂`. -/
@[simp] theorem otherDesc_inr (w : W₂.carrier) :
    h.otherDesc ((W₁.toOther.gluing W₂.toOther).inr (W₂.toOtherPoint w)) =
      X.toOtherPoint (j₂ w) :=
  rfl

/-- The comparison map is bijective. -/
theorem bijective_otherDesc : Bijective h.otherDesc := by
  refine ⟨fun a b hab => ?_, fun x => ?_⟩
  · obtain (⟨a, rfl⟩ | ⟨a, rfl⟩) := (W₁.toOther.gluing W₂.toOther).exists_inl_or_inr a <;>
      obtain (⟨b, rfl⟩ | ⟨b, rfl⟩) := (W₁.toOther.gluing W₂.toOther).exists_inl_or_inr b <;>
      replace hab := (X.toOtherPoint).injective hab
    · exact congrArg _ ((W₁.toOtherPoint).symm.injective
        (h.injective_left hab))
    · obtain ⟨y, ha, hb⟩ := (h.eq_iff _ _).1 hab
      rw [halfLineMk_zero] at ha hb
      refine (W₁.toOther.gluing W₂.toOther).inl_eq_inr_iff.2 ⟨y, ?_, ?_⟩
      exacts [(Equiv.symm_apply_eq _).1 ha, (Equiv.symm_apply_eq _).1 hb]
    · obtain ⟨y, hb, ha⟩ := (h.eq_iff _ _).1 hab.symm
      rw [halfLineMk_zero] at ha hb
      refine ((W₁.toOther.gluing W₂.toOther).inl_eq_inr_iff.2 ⟨y, ?_, ?_⟩).symm
      exacts [(Equiv.symm_apply_eq _).1 hb, (Equiv.symm_apply_eq _).1 ha]
    · exact congrArg _ ((W₂.toOtherPoint).symm.injective
        (h.injective_right hab))
  · obtain ⟨x, rfl⟩ := (X.toOtherPoint).surjective x
    obtain (⟨w, rfl⟩ | ⟨w, rfl⟩) := h.exists_eq x
    exacts [⟨_, h.otherDesc_inl w⟩, ⟨_, h.otherDesc_inr w⟩]

/-- The comparison map carries the seam to the bicollar. -/
theorem otherDesc_seam (q : T.carrier × ℝ) :
    h.otherDesc ((W₁.toOther.gluing W₂.toOther).seam q) =
      X.toOtherPoint (bicollar W₁ W₂ j₁ j₂ q.swap) := by
  unfold Canon.Manifold.CollarGluing.seam bicollar
  simp only [Prod.fst_swap, Prod.snd_swap, halfLineMk_eq]
  split_ifs <;> rfl

/-- The comparison map is a local diffeomorphism. -/
theorem isLocalDiffeomorph_otherDesc :
    IsLocalDiffeomorph (Canon.collarModel 2) (Canon.collarModel 2) ∞ h.otherDesc := by
  have eX := (OverCollarModel.diffeomorph X.carrier).isLocalDiffeomorph
  set G := W₁.toOther.gluing W₂.toOther
  have hseam : ∀ y, IsLocalDiffeomorphAt (Canon.collarModel 2) (Canon.collarModel 2) ∞
      h.otherDesc (G.seam (y, 0)) := fun y => by
    refine Manifold.isLocalDiffeomorphAt_of_comp_right (G.isLocalDiffeomorph_seam (y, 0)) ?_
    rw [show h.otherDesc ∘ G.seam =
      X.toOtherPoint ∘ bicollar W₁ W₂ j₁ j₂ ∘ Prod.swap from
      funext h.otherDesc_seam]
    exact (((Diffeomorph.prodComm (𝓡 2) 𝓘(ℝ) T.carrier ℝ ∞).isLocalDiffeomorph _).comp _ _
      (h.isLocalDiffeomorphAt_bicollar y)).comp _ _ (eX _)
  intro p
  obtain (⟨w, rfl⟩ | ⟨w, rfl⟩) := G.exists_inl_or_inr p
  · by_cases hw : w ∈ G.away₁
    · obtain ⟨w, rfl⟩ := (W₁.toOtherPoint).surjective w
      refine Manifold.isLocalDiffeomorphAt_of_comp_right (G.isLocalDiffeomorphAt_inl hw) ?_
      exact ((OverCollarModel.diffeomorph W₁.carrier).symm.isLocalDiffeomorph _).comp _ _
        ((h.isLocalDiffeomorphAt_left w ((notMem_outSeam_iff W₁ w).2 hw)).comp _ _ (eX _))
    · obtain ⟨y, rfl⟩ := not_not.1 hw
      simpa [G.inl_collar₁] using hseam y
  · by_cases hw : w ∈ G.away₂
    · obtain ⟨w, rfl⟩ := (W₂.toOtherPoint).surjective w
      refine Manifold.isLocalDiffeomorphAt_of_comp_right (G.isLocalDiffeomorphAt_inr hw) ?_
      exact ((OverCollarModel.diffeomorph W₂.carrier).symm.isLocalDiffeomorph _).comp _ _
        ((h.isLocalDiffeomorphAt_right w ((notMem_inSeam_iff W₂ w).2 hw)).comp _ _ (eX _))
    · obtain ⟨y, rfl⟩ := not_not.1 hw
      simpa [G.inr_collar₂] using hseam y

omit h in
/-- A map of 3-manifolds over the half-space that preserves orientations does so over
`ℝ² × [0, ∞)`. -/
theorem preservesOrientationAt_toOtherPoint {A B : ClosedOrientedManifold 2} {W : BordismB A B}
    {C D : ClosedOrientedManifold 2} {Z : BordismB C D} {f : W.carrier → Z.carrier} {w : W.carrier}
    (hd : MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) f w)
    (hf : W.orientation.PreservesAt Z.orientation f w) :
    Canon.PreservesOrientationAt W.toOther.orientation Z.toOther.orientation
      (Z.toOtherPoint ∘ f ∘ W.toOtherPoint.symm) (W.toOtherPoint w) := by
  refine (Manifold.Orientation.preservesAt_iff_other
    (OverCollarModel.orientation W.carrier W.orientation)
    (OverCollarModel.orientation Z.carrier Z.orientation) _ _).1 ?_
  exact Manifold.Orientation.PreservesAt.comp (o' := W.orientation)
    (g := fun y => Z.toOtherPoint (f y)) (f := W.toOtherPoint.symm)
    ((Manifold.ModelChange.preservesAt_equiv_comp_iff (oX := W.orientation)
      (o := Z.orientation) (h := chartAt_mem_collarHomeomorph_source Z.carrier)
      (contMDiffOn_collarHomeomorph_symm 1) (contMDiffOn_collarHomeomorph_symm_symm 1) hd).2 hf)
    (Manifold.ModelChange.preserves_equiv_symm (contMDiffOn_collarHomeomorph_symm 1)
      (contMDiffOn_collarHomeomorph_symm_symm 1) W.orientation _)
    (((OverCollarModel.diffeomorph Z.carrier).mdifferentiable (by simp) _).comp w hd)
    ((OverCollarModel.diffeomorph W.carrier).symm.mdifferentiable (by simp) _)

/-- The comparison map preserves the orientations. -/
theorem isOrientationPreserving_otherDesc :
    Canon.IsOrientationPreserving (W₁.toOther.comp W₂.toOther).orientation X.toOther.orientation
      h.otherDesc := by
  refine (W₁.toOther.gluing W₂.toOther).isOrientationPreserving_of_away
    (hc₁ := W₁.toOther.isOrientationPreserving_gluing₁ W₂.toOther)
    (hc₂ := W₁.toOther.isOrientationReversing_gluing₂ W₂.toOther)
    h.isLocalDiffeomorph_otherDesc (fun w hw => ?_) (fun w hw => ?_)
  · obtain ⟨w, rfl⟩ := W₁.toOtherPoint.surjective w
    have hw' := (notMem_outSeam_iff W₁ w).2 hw
    exact preservesOrientationAt_toOtherPoint
      ((h.isLocalDiffeomorphAt_left w hw').mdifferentiableAt (by simp)) (h.preservesAt_left w hw')
  · obtain ⟨w, rfl⟩ := W₂.toOtherPoint.surjective w
    have hw' := (notMem_inSeam_iff W₂ w).2 hw
    exact preservesOrientationAt_toOtherPoint
      ((h.isLocalDiffeomorphAt_right w hw').mdifferentiableAt (by simp))
      (h.preservesAt_right w hw')

/-- **Gluings in the two parts of the library.**  A gluing is diffeomorphic to the composite of the other
part of the library, preserving orientations, pieces and, near the ends, collars. -/
theorem exists_toOtherDiffeomorph :
    ∃ φ : (W₁.toOther.comp W₂.toOther).carrier ≃ₘ^∞⟮Canon.collarModel 2, Canon.collarModel 2⟯
        X.toOther.carrier,
      Canon.IsOrientationPreserving (W₁.toOther.comp W₂.toOther).orientation
          X.toOther.orientation φ ∧
        (∀ x, φ ∘ (W₁.toOther.comp W₂.toOther).inCollar =ᶠ[𝓝 (x, 0)] X.toOther.inCollar) ∧
        (∀ y, φ ∘ (W₁.toOther.comp W₂.toOther).outCollar =ᶠ[𝓝 (y, 0)] X.toOther.outCollar) ∧
        (∀ w, φ ((W₁.toOther.gluing W₂.toOther).inl (W₁.toOtherPoint w)) =
          X.toOtherPoint (j₁ w)) ∧
        ∀ w, φ ((W₁.toOther.gluing W₂.toOther).inr (W₂.toOtherPoint w)) =
          X.toOtherPoint (j₂ w) := by
  have hc : ∀ {A : Type} [TopologicalSpace A] (x : A) {ε : ℝ}, 0 < ε →
      ∀ᶠ p in 𝓝 (x, (0 : EuclideanHalfSpace 1)), p.swap.1.1 0 < ε := fun x ε hε =>
    (Canon.Manifold.continuous_halfLineCoord.comp continuous_snd).continuousAt.eventually_lt
      continuousAt_const (by simpa using hε)
  refine ⟨h.isLocalDiffeomorph_otherDesc.diffeomorphOfBijective h.bijective_otherDesc,
    h.isOrientationPreserving_otherDesc, fun x => ?_, fun y => ?_, fun w => rfl, fun w => rfl⟩
  · obtain ⟨ε, hε, he⟩ := h.exists_inCollar
    filter_upwards [hc x hε] with p hp
    exact congrArg X.toOtherPoint (he p.swap hp)
  · obtain ⟨ε, hε, he⟩ := h.exists_outCollar
    filter_upwards [hc y hε] with p hp
    exact congrArg X.toOtherPoint (he p.swap hp)

end IsGluing

end BordismB
