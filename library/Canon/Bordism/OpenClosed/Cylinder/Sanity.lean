/-
Tests for the cylinder over a compact oriented one-manifold.
-/
import Canon.Bordism.OpenClosed.Cylinder
import Canon.Bordism.OpenClosed.Relabel
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.OpenClosedBordism.CylinderUnit
import Canon.Lemmas.OpenClosedBordism.TensorLaws

/-!
# Tests for the cylinder

The ends of the cylinder are the two copies of the curve at the parameters `0` and `1`; over a
circle it is an annulus with no free boundary, over an interval a square with two free sides.
The cylinder is a unit for gluing, on both sides, and it has no component away from its ends.
Read through a rearrangement of the components it gives the source's example of a permutation.
-/

noncomputable section

namespace OpenClosedBordism.CylinderSanity

open scoped Manifold ContDiff
open Set Manifold

theorem inEnd_cylinder (X : CompactOrientedCurve) (x : X.carrier) :
    (cylinder X).inEnd x = ((⟨0, by simp⟩, x) : Icc (0 : ℝ) 1 × X.carrier) :=
  Prod.ext (Subtype.ext ((BordismB.cylinderInCollar_fst_eq_zero_iff _).2 (by simp))) rfl

theorem outEnd_cylinder (X : CompactOrientedCurve) (x : X.carrier) :
    (cylinder X).outEnd x = ((⟨1, by simp⟩, x) : Icc (0 : ℝ) 1 × X.carrier) :=
  Prod.ext (Subtype.ext ((BordismB.cylinderOutCollar_fst_eq_one_iff _).2 (by simp))) rfl

theorem joined_inEnd_outEnd (X : CompactOrientedCurve) (x : X.carrier) :
    Joined ((cylinder X).inEnd x) ((cylinder X).outEnd x) := by
  rw [inEnd_cylinder, outEnd_cylinder]
  have h : PathConnectedSpace (Icc (0 : ℝ) 1) :=
    isPathConnected_iff_pathConnectedSpace.1 ((convex_Icc 0 1).isPathConnected ⟨0, by simp⟩)
  exact ⟨(PathConnectedSpace.joined _ _).somePath.prod (Path.refl x)⟩

theorem inEnd_ne_outEnd (X : CompactOrientedCurve) (x y : X.carrier) :
    (cylinder X).inEnd x ≠ (cylinder X).outEnd y := by
  rw [inEnd_cylinder, outEnd_cylinder]
  intro h
  exact zero_ne_one (congrArg (fun p => ((p : Icc (0 : ℝ) 1 × X.carrier).1 : ℝ)) h)

theorem freeBoundary_cylinder (X : CompactOrientedCurve) :
    (cylinder X).freeBoundary =
      {p : Icc (0 : ℝ) 1 × X.carrier | p.2 ∈ (𝓡∂ 1).boundary X.carrier} := by
  refine Set.ext fun (p : Icc (0 : ℝ) 1 × X.carrier) => ⟨fun hp => ?_, fun hp => ⟨?_, ?_⟩⟩
  · by_contra hx
    have hi : p.2 ∈ (𝓡∂ 1).interior X.carrier := by
      rw [← ModelWithCorners.compl_boundary]
      exact hx
    have hb : p ∈ quarterPlane.boundary (Icc (0 : ℝ) 1 × X.carrier) := hp.1
    rw [ModelWithCorners.boundary_prod] at hb
    rcases hb with ⟨-, h⟩ | ⟨h, -⟩
    · exact hx h
    · rw [boundary_Icc] at h
      rcases h with h | h
      · exact hp.2 (Or.inl ⟨p.2, hi, (inEnd_cylinder X p.2).trans (Prod.ext h.symm rfl)⟩)
      · exact hp.2 (Or.inr ⟨p.2, hi, (outEnd_cylinder X p.2).trans (Prod.ext h.symm rfl)⟩)
  · show p ∈ quarterPlane.boundary (Icc (0 : ℝ) 1 × X.carrier)
    rw [ModelWithCorners.boundary_prod]
    exact Or.inl ⟨mem_univ _, hp⟩
  · rintro (⟨x, hx, e⟩ | ⟨x, hx, e⟩)
    · have e2 : x = p.2 := congrArg Prod.snd ((inEnd_cylinder X x).symm.trans e)
      rw [e2] at hx
      exact Set.disjoint_left.1
        (ModelWithCorners.disjoint_interior_boundary (I := 𝓡∂ 1) (M := X.carrier)) hx hp
    · have e2 : x = p.2 := congrArg Prod.snd ((outEnd_cylinder X x).symm.trans e)
      rw [e2] at hx
      exact Set.disjoint_left.1
        (ModelWithCorners.disjoint_interior_boundary (I := 𝓡∂ 1) (M := X.carrier)) hx hp

theorem freeBoundary_annulus : (cylinder CompactOrientedCurve.circle).freeBoundary = ∅ := by
  rw [freeBoundary_cylinder]
  refine Set.eq_empty_of_forall_notMem fun p hp => ?_
  have he : (𝓡∂ 1).boundary (Manifold.OverHalfSpace 1 Circle) = ∅ :=
    ModelWithCorners.Boundaryless.boundary_eq_empty
  exact (Set.mem_empty_iff_false _).1 (he ▸ hp)

theorem freeBoundary_strip (p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) :
    p ∈ (cylinder CompactOrientedCurve.interval).freeBoundary ↔
      (p.2 : ℝ) = 0 ∨ (p.2 : ℝ) = 1 := by
  rw [freeBoundary_cylinder]
  show p.2 ∈ (𝓡∂ 1).boundary (Icc (0 : ℝ) 1) ↔ _
  rw [boundary_Icc]
  exact or_congr Subtype.ext_iff Subtype.ext_iff

/-- The cylinder is a unit for gluing, on both sides. -/
theorem exists_isGluing_cylinder {X Y : CompactOrientedCurve} (W : OpenClosedBordism X Y) :
    (∃ j₁ j₂, IsGluing (cylinder X) W W j₁ j₂) ∧ ∃ j₁ j₂, IsGluing W (cylinder Y) W j₁ j₂ :=
  ⟨exists_isGluing_cylinder_self W, exists_isGluing_self_cylinder W⟩

/-- The cylinder over the empty one-manifold is empty. -/
theorem isEmpty_cylinder_empty : IsEmpty (cylinder CompactOrientedCurve.empty).carrier :=
  ⟨fun p : Icc (0 : ℝ) 1 × CompactOrientedCurve.empty.carrier => isEmptyElim p.2⟩

/-- The cylinder over a connected one-manifold is connected. -/
theorem connected_cylinder (X : CompactOrientedCurve) [PreconnectedSpace X.carrier] :
    PreconnectedSpace (cylinder X).carrier := by
  have : PreconnectedSpace (Icc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
  exact inferInstanceAs (PreconnectedSpace (Icc (0 : ℝ) 1 × X.carrier))

open CompactOrientedCurve in
/-- The source's example: the permutation `(234)` of an interval, two circles and an interval is
the cylinder with its target read through the rearrangement. Each component runs from its place
in `(1, 0, 0, 1)` to its new place in `(1, 1, 0, 0)`, and the first to no other. -/
theorem permutation_example :
    ∃ (f : (ofSeq [1, 0, 0, 1]).carrier ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ (ofSeq [1, 1, 0, 0]).carrier)
      (hf : (ofSeq [1, 0, 0, 1]).orientation.Preserves (ofSeq [1, 1, 0, 0]).orientation f),
      (∀ a : interval.carrier, Joined (((cylinder (ofSeq [1, 0, 0, 1])).relabelOut f hf).inEnd (Sum.inl a))
          (((cylinder (ofSeq [1, 0, 0, 1])).relabelOut f hf).outEnd (Sum.inl a))) ∧
      (∀ c : circle.carrier, Joined (((cylinder (ofSeq [1, 0, 0, 1])).relabelOut f hf).inEnd (Sum.inr (Sum.inl c)))
          (((cylinder (ofSeq [1, 0, 0, 1])).relabelOut f hf).outEnd (Sum.inr (Sum.inr (Sum.inl c))))) ∧
      (∀ c : circle.carrier, Joined (((cylinder (ofSeq [1, 0, 0, 1])).relabelOut f hf).inEnd (Sum.inr (Sum.inr (Sum.inl c))))
          (((cylinder (ofSeq [1, 0, 0, 1])).relabelOut f hf).outEnd (Sum.inr (Sum.inr (Sum.inr (Sum.inl c)))))) ∧
      (∀ a : interval.carrier,
        Joined (((cylinder (ofSeq [1, 0, 0, 1])).relabelOut f hf).inEnd (Sum.inr (Sum.inr (Sum.inr (Sum.inl a)))))
          (((cylinder (ofSeq [1, 0, 0, 1])).relabelOut f hf).outEnd (Sum.inr (Sum.inl a)))) ∧
      ∀ a b : interval.carrier, ¬ Joined (((cylinder (ofSeq [1, 0, 0, 1])).relabelOut f hf).inEnd (Sum.inl a))
          (((cylinder (ofSeq [1, 0, 0, 1])).relabelOut f hf).outEnd (Sum.inr (Sum.inl b))) := by
  let P := circle.sum circle
  let h : (circle.sum (circle.sum (interval.sum CompactOrientedCurve.empty))).carrier ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯
      (interval.sum (circle.sum (circle.sum CompactOrientedCurve.empty))).carrier :=
    (sumAssoc circle circle (interval.sum CompactOrientedCurve.empty)).symm.trans
      ((sumAssoc P interval CompactOrientedCurve.empty).symm.trans
        ((sumCongr (sumComm P interval) (Diffeomorph.refl _ _ _)).trans
          ((sumAssoc interval P CompactOrientedCurve.empty).trans
            (sumCongr (Diffeomorph.refl _ _ _) (sumAssoc circle circle CompactOrientedCurve.empty)))))
  have hh : (circle.sum (circle.sum (interval.sum CompactOrientedCurve.empty))).orientation.Preserves
      (interval.sum (circle.sum (circle.sum CompactOrientedCurve.empty))).orientation h :=
    (preserves_sumAssoc_symm _ _ _).diffeomorph_trans
      ((preserves_sumAssoc_symm _ _ _).diffeomorph_trans
        ((preserves_sumCongr (preserves_sumComm _ _)
          (Manifold.Orientation.preserves_diffeomorph_refl _)).diffeomorph_trans
          ((preserves_sumAssoc _ _ _).diffeomorph_trans
            (preserves_sumCongr (Manifold.Orientation.preserves_diffeomorph_refl _)
              (preserves_sumAssoc _ _ _)))))
  let f : (ofSeq [1, 0, 0, 1]).carrier ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ (ofSeq [1, 1, 0, 0]).carrier :=
    sumCongr (Diffeomorph.refl _ interval.carrier _) h
  have hf : (ofSeq [1, 0, 0, 1]).orientation.Preserves (ofSeq [1, 1, 0, 0]).orientation f :=
    preserves_sumCongr (Manifold.Orientation.preserves_diffeomorph_refl _) hh
  have key : ∀ x, Joined (((cylinder (ofSeq [1, 0, 0, 1])).relabelOut f hf).inEnd x) (((cylinder (ofSeq [1, 0, 0, 1])).relabelOut f hf).outEnd (f x)) := fun x => by
    have e : ((cylinder (ofSeq [1, 0, 0, 1])).relabelOut f hf).outEnd (f x) = (cylinder (ofSeq [1, 0, 0, 1])).outEnd x :=
      congrArg (cylinder (ofSeq [1, 0, 0, 1])).outEnd (f.symm_apply_apply x)
    rw [e]
    exact joined_inEnd_outEnd (ofSeq [1, 0, 0, 1]) x
  refine ⟨f, hf, fun a => key _, fun c => key _, fun c => key _, fun a => key _, fun a b j => ?_⟩
  have e : (f.symm (Sum.inr (Sum.inl b)) : (ofSeq [1, 0, 0, 1]).carrier) =
      Sum.inr (Sum.inr (Sum.inr (Sum.inl b))) := f.symm_apply_apply (Sum.inr (Sum.inr (Sum.inr (Sum.inl b))))
  have j' : Joined ((cylinder (ofSeq [1, 0, 0, 1])).inEnd (Sum.inl a))
      ((cylinder (ofSeq [1, 0, 0, 1])).outEnd (Sum.inr (Sum.inr (Sum.inr (Sum.inl b))))) := e ▸ j
  erw [inEnd_cylinder, outEnd_cylinder] at j'
  obtain ⟨γ⟩ := j'
  obtain ⟨u, hu⟩ := (isPreconnected_range (continuous_snd.comp γ.continuous)).subset_isClopen
    (⟨isClosed_range_inl, isOpen_range_inl⟩ : IsClopen (range (Sum.inl : interval.carrier →
      interval.carrier ⊕ (ofSeq [0, 0, 1]).carrier)))
    ⟨Sum.inl a, ⟨0, congrArg Prod.snd γ.source⟩, a, rfl⟩ ⟨1, congrArg Prod.snd γ.target⟩
  exact Sum.inl_ne_inr hu

end OpenClosedBordism.CylinderSanity

end
