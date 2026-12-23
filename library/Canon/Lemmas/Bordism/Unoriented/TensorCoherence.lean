/-
Coherence of the disjoint union with the gluing of bordisms.
-/
import Canon.Lemmas.Bordism.Unoriented.TwoClassSum
import Canon.Bordism.Unoriented.CobBicat

/-!
# Coherence of the disjoint union with the gluing of bordisms

The disjoint union is compatible with the composition of the bordism bicategory: the isomorphism
`Unoriented.BordismB.sumGlueDiffeo` between the gluing of two disjoint unions and the disjoint
union of the two gluings is natural, is compatible with the reassociations, and, with the
isomorphism `Unoriented.BordismB.cylinderSumIso` of cylinders, with the squeezes.  These are the
laws of a homomorphism of bicategories for the disjoint union.

## Main results

* `Unoriented.BordismB.hglue_sum_vcomp_sumGlueDiffeo`: naturality.
* `Unoriented.BordismB.sum_reassociation`: compatibility with the associator.
* `Unoriented.BordismB.sum_squeezeIn`, `Unoriented.BordismB.sum_squeezeOut`: compatibility with
  the two unitors.
-/

open scoped Manifold ContDiff
open Set Function Manifold

namespace Unoriented

noncomputable section

open Unoriented.BordismB Unoriented.BordismB.TwoBordism

namespace BordismB

variable {m : ℕ} {M N P Q M' N' P' Q' : ClosedManifold m}

/-- The isomorphism between the gluing of two disjoint unions and the disjoint union of the two
gluings is natural in the four classes. -/
theorem hglue_sum_vcomp_sumGlueDiffeo {S T : BordismB M N} {S₂ T₂ : BordismB N P}
    {S' T' : BordismB M' N'} {S₂' T₂' : BordismB N' P'} (f : Class S T) (g : Class S₂ T₂)
    (f' : Class S' T') (g' : Class S₂' T₂') :
    Class.vcomp (Class.hglue (Class.sum f f') (Class.sum g g'))
        (Class.ofDiffeo (sumGlueDiffeo T T' T₂ T₂')) =
      Class.vcomp (Class.ofDiffeo (sumGlueDiffeo S S' S₂ S₂'))
        (Class.sum (Class.hglue f g) (Class.hglue f' g')) := by
  have h := Class.hcomp_comm_ofDiffeo (isGluing_glueL_glueR (S.sum S') (S₂.sum S₂'))
    (isGluing_glueL_glueR (T.sum T') (T₂.sum T₂'))
    ((isGluing_glueL_glueR S S₂).sum (isGluing_glueL_glueR S' S₂'))
    ((isGluing_glueL_glueR T T₂).sum (isGluing_glueL_glueR T' T₂'))
    (sumGlueDiffeo S S' S₂ S₂') (sumGlueDiffeo_glueL S S' S₂ S₂')
    (sumGlueDiffeo_glueR S S' S₂ S₂') (sumGlueDiffeo T T' T₂ T₂')
    (sumGlueDiffeo_glueL T T' T₂ T₂') (sumGlueDiffeo_glueR T T' T₂ T₂')
    (Class.sum f f') (Class.sum g g')
  rw [Class.hcomp_sum] at h
  exact h

/-- The disjoint union of two horizontal composites is the horizontal composite of the disjoint
unions, conjugated by the isomorphisms between the gluings. -/
theorem sum_hglue {S T : BordismB M N} {S₂ T₂ : BordismB N P} {S' T' : BordismB M' N'}
    {S₂' T₂' : BordismB N' P'} (f : Class S T) (g : Class S₂ T₂) (f' : Class S' T')
    (g' : Class S₂' T₂') :
    Class.sum (Class.hglue f g) (Class.hglue f' g') =
      Class.vcomp (Class.ofDiffeo (sumGlueDiffeo S S' S₂ S₂').symm)
        (Class.vcomp (Class.hglue (Class.sum f f') (Class.sum g g'))
          (Class.ofDiffeo (sumGlueDiffeo T T' T₂ T₂'))) :=
  Class.eq_ofDiffeo_symm_vcomp_vcomp (hglue_sum_vcomp_sumGlueDiffeo f g f' g')

/-- Gluing the inverses of two isomorphisms undoes gluing the isomorphisms. -/
theorem glueDiffeo_symm_apply_glueDiffeo {S T : BordismB M N} {S₂ T₂ : BordismB N P}
    (φ : CollarDiffeo S T) (φ' : CollarDiffeo S₂ T₂) (x : (glue S S₂).carrier) :
    glueDiffeo φ.symm φ'.symm (glueDiffeo φ φ' x) = x := by
  rcases glue_cases S S₂ x with ⟨w, rfl⟩ | ⟨w, rfl⟩ <;> simp

/-- The inverse of the identity of a bordism is the identity. -/
theorem CollarDiffeo.symm_refl (S : BordismB M N) :
    (CollarDiffeo.refl S).symm = CollarDiffeo.refl S :=
  rfl

/-- On isomorphisms: the disjoint union of two reassociations is the reassociation of the
disjoint unions between the isomorphisms of the gluings. -/
theorem assocDiffeo_sum (f : BordismB M N) (f' : BordismB M' N') (g : BordismB N P)
    (g' : BordismB N' P') (h : BordismB P Q) (h' : BordismB P' Q') :
    ((glueDiffeo (sumGlueDiffeo f f' g g') (CollarDiffeo.refl (h.sum h'))).trans
        (sumGlueDiffeo (glue f g) (glue f' g') h h')).trans
      ((assocDiffeo f g h).sum (assocDiffeo f' g' h')) =
    ((assocDiffeo (f.sum f') (g.sum g') (h.sum h')).trans
        (glueDiffeo (CollarDiffeo.refl (f.sum f')) (sumGlueDiffeo g g' h h'))).trans
      (sumGlueDiffeo f f' (glue g h) (glue g' h')) := by
  refine (isGluing_glueL_glueR _ _).collarDiffeo_ext (fun x => ?_) fun x => ?_
  · rcases glue_cases (f.sum f') (g.sum g') x with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · simp only [CollarDiffeo.trans_apply, glueDiffeo_glueL, sumGlueDiffeo_glueL,
        assocDiffeo_left, CollarDiffeo.refl_apply]
      rcases w with w | w
      · exact (congrArg _ (sumGlueDiffeo_glueL_inl (glue f g) (glue f' g') h h' _)).trans
          (congrArg Sum.inl (assocDiffeo_left f g h w))
      · exact (congrArg _ (sumGlueDiffeo_glueL_inr (glue f g) (glue f' g') h h' _)).trans
          (congrArg Sum.inr (assocDiffeo_left f' g' h' w))
    · simp only [CollarDiffeo.trans_apply, glueDiffeo_glueL, glueDiffeo_glueR,
        sumGlueDiffeo_glueR, assocDiffeo_middle, sumGlueDiffeo_glueL]
      rcases w with w | w
      · exact (congrArg _ (sumGlueDiffeo_glueL_inl (glue f g) (glue f' g') h h' _)).trans
          ((congrArg Sum.inl (assocDiffeo_middle f g h w)).trans
            (sumGlueDiffeo_glueR_inl f f' (glue g h) (glue g' h') _).symm)
      · exact (congrArg _ (sumGlueDiffeo_glueL_inr (glue f g) (glue f' g') h h' _)).trans
          ((congrArg Sum.inr (assocDiffeo_middle f' g' h' w)).trans
            (sumGlueDiffeo_glueR_inr f f' (glue g h) (glue g' h') _).symm)
  · simp only [CollarDiffeo.trans_apply, glueDiffeo_glueR, sumGlueDiffeo_glueR,
      assocDiffeo_right, CollarDiffeo.refl_apply]
    rcases x with w | w
    · exact (congrArg Sum.inl (assocDiffeo_right f g h w)).trans
        (sumGlueDiffeo_glueR_inl f f' (glue g h) (glue g' h') _).symm
    · exact (congrArg Sum.inr (assocDiffeo_right f' g' h' w)).trans
        (sumGlueDiffeo_glueR_inr f f' (glue g h) (glue g' h') _).symm

/-- **Compatibility with the associator.**  The disjoint union of two associators is the
associator of the disjoint unions between the classes of the isomorphisms of the gluings. -/
theorem sum_reassociation (f : BordismB M N) (f' : BordismB M' N') (g : BordismB N P)
    (g' : BordismB N' P') (h : BordismB P Q) (h' : BordismB P' Q') :
    Class.sum (Class.ofDiffeo (reassociation f g h)) (Class.ofDiffeo (reassociation f' g' h')) =
      Class.vcomp (Class.ofDiffeo (sumGlueDiffeo (glue f g) (glue f' g') h h').symm)
        (Class.vcomp
          (Class.hglue (Class.ofDiffeo (sumGlueDiffeo f f' g g').symm) (Class.id (h.sum h')))
          (Class.vcomp (Class.ofDiffeo (reassociation (f.sum f') (g.sum g') (h.sum h')))
            (Class.vcomp
              (Class.hglue (Class.id (f.sum f')) (Class.ofDiffeo (sumGlueDiffeo g g' h h')))
              (Class.ofDiffeo (sumGlueDiffeo f f' (glue g h) (glue g' h')))))) := by
  simp only [reassociation_eq, ← Class.ofDiffeo_refl, Class.hglue_ofDiffeo, Class.sum_ofDiffeo,
    Class.vcomp_ofDiffeo]
  refine congrArg Class.ofDiffeo (CollarDiffeo.ext fun x => ?_)
  obtain ⟨y, rfl⟩ : ∃ y, ((glueDiffeo (sumGlueDiffeo f f' g g')
      (CollarDiffeo.refl (h.sum h'))).trans (sumGlueDiffeo (glue f g) (glue f' g') h h')) y = x :=
    CollarDiffeo.toDiffeomorph _ |>.surjective x
  have e := congrArg
    (fun p : CollarDiffeo (glue (glue (f.sum f') (g.sum g')) (h.sum h'))
      ((glue f (glue g h)).sum (glue f' (glue g' h'))) => p y) (assocDiffeo_sum f f' g g' h h')
  simp only [CollarDiffeo.trans_apply] at e ⊢
  have c := glueDiffeo_symm_apply_glueDiffeo (sumGlueDiffeo f f' g g')
    (CollarDiffeo.refl (h.sum h')) y
  rw [CollarDiffeo.symm_refl] at c
  rw [CollarDiffeo.symm_apply_apply, c]
  exact e

/-- The map of the half line by which the squeeze of width `δ` moves the lines of a collar. -/
def squeezeShift (δ : ℝ) (t : EuclideanHalfSpace 1) : EuclideanHalfSpace 1 :=
  open scoped Classical in
  if h : ∃ t₀, halfLineMap (SmoothReparam.shrink δ) t₀ = t then
    halfLineMap (SmoothReparam.shrink δ) (halfLineMap stdShift h.choose)
  else t

/-- The twist of a collar cut down to the width `δ` moves every line of the collar by
`squeezeShift δ`, whatever the collar. -/
theorem collarTwist_shrunkCollar_apply {X Y : Type*} {c : EuclideanHalfSpace 1 × X → Y}
    (hinj : Injective c) {δ : ℝ} (hδ : 0 < δ) (t : EuclideanHalfSpace 1) (x : X) :
    collarTwist (shrunkCollar c δ) stdShift (c (t, x)) = c (squeezeShift δ t, x) := by
  unfold squeezeShift
  split_ifs with h
  · conv_lhs => rw [← h.choose_spec]
    exact collarTwist_apply (injective_shrunkCollar hinj hδ) stdShift (h.choose, x)
  · exact collarTwist_of_notMem_range
      (fun hy => h (exists_halfLineMap_shrink_eq_of_mem_range_shrunkCollar hinj hy)) stdShift

/-- The disjoint union of the squeezes of width one into the incoming collars, read on the gluing
of the cylinder over the disjoint union, is a squeeze. -/
theorem isSqueezeIn_sum (f : BordismB M N) (f' : BordismB M' N') :
    IsSqueezeIn (f.sum f')
      (((glueDiffeo (cylinderSumIso M M').symm (CollarDiffeo.refl (f.sum f'))).trans
        (sumGlueDiffeo (cylinder M) (cylinder M') f f')).trans
          ((leftUnitDiffeo f 1 one_pos).sum (leftUnitDiffeo f' 1 one_pos))) := by
  refine ⟨squeezeShift 1, fun u => halfLineMap (SmoothReparam.shrink 1)
    (halfLineMk (stdReparam u)), 1, ?_, ?_, ?_⟩
  · intro s x
    simp only [CollarDiffeo.trans_apply]
    rcases x with x | x
    · have e : (cylinderSumIso M M').symm ((cylinderDiffeomorph (M.sum M')).symm
          (s, Sum.inl x)) = Sum.inl ((cylinderDiffeomorph M).symm (s, x)) :=
        ((cylinderSumIso M M').toDiffeomorph.symm_apply_eq).2 rfl
      refine (congrArg _ (congrArg _ (glueDiffeo_glueL _ _ _))).trans ?_
      refine (congrArg _ (congrArg _ (congrArg _ e))).trans ?_
      refine (congrArg _ (sumGlueDiffeo_glueL_inl (cylinder M) (cylinder M') f f' _)).trans ?_
      exact congrArg Sum.inl (leftUnitDiffeo_glueL f one_pos _)
    · have e : (cylinderSumIso M M').symm ((cylinderDiffeomorph (M.sum M')).symm
          (s, Sum.inr x)) = Sum.inr ((cylinderDiffeomorph M').symm (s, x)) :=
        ((cylinderSumIso M M').toDiffeomorph.symm_apply_eq).2 rfl
      refine (congrArg _ (congrArg _ (glueDiffeo_glueL _ _ _))).trans ?_
      refine (congrArg _ (congrArg _ (congrArg _ e))).trans ?_
      refine (congrArg _ (sumGlueDiffeo_glueL_inr (cylinder M) (cylinder M') f f' _)).trans ?_
      exact congrArg Sum.inr (leftUnitDiffeo_glueL f' one_pos _)
  · intro t x
    rcases x with x | x
    · simp only [CollarDiffeo.trans_apply, glueDiffeo_glueR, CollarDiffeo.refl_apply]
      refine (congrArg _ (sumGlueDiffeo_glueR_inl (cylinder M) (cylinder M') f f'
        (f.inCollar (t, x)))).trans ?_
      exact congrArg Sum.inl ((leftUnitDiffeo_glueR f one_pos _).trans
        (collarTwist_shrunkCollar_apply f.injective_inCollar one_pos t x))
    · simp only [CollarDiffeo.trans_apply, glueDiffeo_glueR, CollarDiffeo.refl_apply]
      refine (congrArg _ (sumGlueDiffeo_glueR_inr (cylinder M) (cylinder M') f f'
        (f'.inCollar (t, x)))).trans ?_
      exact congrArg Sum.inr ((leftUnitDiffeo_glueR f' one_pos _).trans
        (collarTwist_shrunkCollar_apply f'.injective_inCollar one_pos t x))
  · intro w hw
    simp only [CollarDiffeo.trans_apply, glueDiffeo_glueR, CollarDiffeo.refl_apply]
    rcases w with w | w
    · refine (congrArg _ (sumGlueDiffeo_glueR_inl _ _ _ _ _)).trans (congrArg Sum.inl ?_)
      refine (leftUnitDiffeo_glueR f one_pos _).trans (collarTwist_of_notMem_range ?_ _)
      rintro ⟨q, rfl⟩
      obtain ⟨⟨t, x⟩, ht, e⟩ := shrunkCollar_mem_image f.inCollar one_pos q
      exact hw ⟨(t, Sum.inl x), ht, congrArg Sum.inl e⟩
    · refine (congrArg _ (sumGlueDiffeo_glueR_inr _ _ _ _ _)).trans (congrArg Sum.inr ?_)
      refine (leftUnitDiffeo_glueR f' one_pos _).trans (collarTwist_of_notMem_range ?_ _)
      rintro ⟨q, rfl⟩
      obtain ⟨⟨t, x⟩, ht, e⟩ := shrunkCollar_mem_image f'.inCollar one_pos q
      exact hw ⟨(t, Sum.inr x), ht, congrArg Sum.inr e⟩

/-- The disjoint union of the squeezes of width one into the outgoing collars, read on the gluing
of the cylinder over the disjoint union, is a squeeze. -/
theorem isSqueezeOut_sum (f : BordismB M N) (f' : BordismB M' N') :
    IsSqueezeOut (f.sum f')
      (((glueDiffeo (CollarDiffeo.refl (f.sum f')) (cylinderSumIso N N').symm).trans
        (sumGlueDiffeo f f' (cylinder N) (cylinder N'))).trans
          ((rightUnitDiffeo f 1 one_pos).sum (rightUnitDiffeo f' 1 one_pos))) := by
  refine ⟨squeezeShift 1, fun u => halfLineMap (SmoothReparam.shrink 1)
    (halfLineMk (1 - stdReparam u)), 1, ?_, ?_, ?_⟩
  · intro s x
    simp only [CollarDiffeo.trans_apply]
    rcases x with x | x
    · have e : (cylinderSumIso N N').symm ((cylinderDiffeomorph (N.sum N')).symm
          (s, Sum.inl x)) = Sum.inl ((cylinderDiffeomorph N).symm (s, x)) :=
        ((cylinderSumIso N N').toDiffeomorph.symm_apply_eq).2 rfl
      refine (congrArg _ (congrArg _ (glueDiffeo_glueR _ _ _))).trans ?_
      refine (congrArg _ (congrArg _ (congrArg _ e))).trans ?_
      refine (congrArg _ (sumGlueDiffeo_glueR_inl f f' (cylinder N) (cylinder N') _)).trans ?_
      exact congrArg Sum.inl (rightUnitDiffeo_glueR f one_pos _)
    · have e : (cylinderSumIso N N').symm ((cylinderDiffeomorph (N.sum N')).symm
          (s, Sum.inr x)) = Sum.inr ((cylinderDiffeomorph N').symm (s, x)) :=
        ((cylinderSumIso N N').toDiffeomorph.symm_apply_eq).2 rfl
      refine (congrArg _ (congrArg _ (glueDiffeo_glueR _ _ _))).trans ?_
      refine (congrArg _ (congrArg _ (congrArg _ e))).trans ?_
      refine (congrArg _ (sumGlueDiffeo_glueR_inr f f' (cylinder N) (cylinder N') _)).trans ?_
      exact congrArg Sum.inr (rightUnitDiffeo_glueR f' one_pos _)
  · intro t x
    rcases x with x | x
    · simp only [CollarDiffeo.trans_apply, glueDiffeo_glueL, CollarDiffeo.refl_apply]
      refine (congrArg _ (sumGlueDiffeo_glueL_inl f f' (cylinder N) (cylinder N')
        (f.outCollar (t, x)))).trans ?_
      exact congrArg Sum.inl ((rightUnitDiffeo_glueL f one_pos _).trans
        (collarTwist_shrunkCollar_apply f.injective_outCollar one_pos t x))
    · simp only [CollarDiffeo.trans_apply, glueDiffeo_glueL, CollarDiffeo.refl_apply]
      refine (congrArg _ (sumGlueDiffeo_glueL_inr f f' (cylinder N) (cylinder N')
        (f'.outCollar (t, x)))).trans ?_
      exact congrArg Sum.inr ((rightUnitDiffeo_glueL f' one_pos _).trans
        (collarTwist_shrunkCollar_apply f'.injective_outCollar one_pos t x))
  · intro w hw
    simp only [CollarDiffeo.trans_apply, glueDiffeo_glueL, CollarDiffeo.refl_apply]
    rcases w with w | w
    · refine (congrArg _ (sumGlueDiffeo_glueL_inl _ _ _ _ _)).trans (congrArg Sum.inl ?_)
      refine (rightUnitDiffeo_glueL f one_pos _).trans (collarTwist_of_notMem_range ?_ _)
      rintro ⟨q, rfl⟩
      obtain ⟨⟨t, x⟩, ht, e⟩ := shrunkCollar_mem_image f.outCollar one_pos q
      exact hw ⟨(t, Sum.inl x), ht, congrArg Sum.inl e⟩
    · refine (congrArg _ (sumGlueDiffeo_glueL_inr _ _ _ _ _)).trans (congrArg Sum.inr ?_)
      refine (rightUnitDiffeo_glueL f' one_pos _).trans (collarTwist_of_notMem_range ?_ _)
      rintro ⟨q, rfl⟩
      obtain ⟨⟨t, x⟩, ht, e⟩ := shrunkCollar_mem_image f'.outCollar one_pos q
      exact hw ⟨(t, Sum.inr x), ht, congrArg Sum.inr e⟩

/-- **Compatibility with the left unitor.** -/
theorem sum_squeezeIn (f : BordismB M N) (f' : BordismB M' N') :
    Class.sum (Class.ofDiffeo (squeezeIn f)) (Class.ofDiffeo (squeezeIn f')) =
      Class.vcomp (Class.ofDiffeo (sumGlueDiffeo (cylinder M) (cylinder M') f f').symm)
        (Class.vcomp (Class.hglue (Class.ofDiffeo (cylinderSumIso M M')) (Class.id (f.sum f')))
          (Class.ofDiffeo (squeezeIn (f.sum f')))) := by
  rw [ofDiffeo_squeezeIn f one_pos, ofDiffeo_squeezeIn f' one_pos,
    (isSqueezeIn_squeezeIn (f.sum f')).ofDiffeo_eq (isSqueezeIn_sum f f')]
  simp only [← Class.ofDiffeo_refl, Class.hglue_ofDiffeo, Class.sum_ofDiffeo,
    Class.vcomp_ofDiffeo]
  refine congrArg Class.ofDiffeo (CollarDiffeo.ext fun x => ?_)
  obtain ⟨y, rfl⟩ : ∃ y, sumGlueDiffeo (cylinder M) (cylinder M') f f' y = x :=
    CollarDiffeo.toDiffeomorph _ |>.surjective x
  obtain ⟨z, rfl⟩ : ∃ z, (glueDiffeo (cylinderSumIso M M') (CollarDiffeo.refl (f.sum f'))).symm z =
      y :=
    CollarDiffeo.toDiffeomorph _ |>.surjective y
  simp only [CollarDiffeo.trans_apply, CollarDiffeo.symm_apply_apply,
    CollarDiffeo.apply_symm_apply]
  have c := glueDiffeo_symm_apply_glueDiffeo (cylinderSumIso M M') (CollarDiffeo.refl (f.sum f'))
    ((glueDiffeo (cylinderSumIso M M') (CollarDiffeo.refl (f.sum f'))).symm z)
  rw [CollarDiffeo.symm_refl, CollarDiffeo.apply_symm_apply] at c
  rw [c]

/-- **Compatibility with the right unitor.** -/
theorem sum_squeezeOut (f : BordismB M N) (f' : BordismB M' N') :
    Class.sum (Class.ofDiffeo (squeezeOut f)) (Class.ofDiffeo (squeezeOut f')) =
      Class.vcomp (Class.ofDiffeo (sumGlueDiffeo f f' (cylinder N) (cylinder N')).symm)
        (Class.vcomp (Class.hglue (Class.id (f.sum f')) (Class.ofDiffeo (cylinderSumIso N N')))
          (Class.ofDiffeo (squeezeOut (f.sum f')))) := by
  rw [ofDiffeo_squeezeOut f one_pos, ofDiffeo_squeezeOut f' one_pos,
    (isSqueezeOut_squeezeOut (f.sum f')).ofDiffeo_eq (isSqueezeOut_sum f f')]
  simp only [← Class.ofDiffeo_refl, Class.hglue_ofDiffeo, Class.sum_ofDiffeo,
    Class.vcomp_ofDiffeo]
  refine congrArg Class.ofDiffeo (CollarDiffeo.ext fun x => ?_)
  obtain ⟨y, rfl⟩ : ∃ y, sumGlueDiffeo f f' (cylinder N) (cylinder N') y = x :=
    CollarDiffeo.toDiffeomorph _ |>.surjective x
  obtain ⟨z, rfl⟩ : ∃ z, (glueDiffeo (CollarDiffeo.refl (f.sum f')) (cylinderSumIso N N')).symm z =
      y :=
    CollarDiffeo.toDiffeomorph _ |>.surjective y
  simp only [CollarDiffeo.trans_apply, CollarDiffeo.symm_apply_apply,
    CollarDiffeo.apply_symm_apply]
  have c := glueDiffeo_symm_apply_glueDiffeo (CollarDiffeo.refl (f.sum f')) (cylinderSumIso N N')
    ((glueDiffeo (CollarDiffeo.refl (f.sum f')) (cylinderSumIso N N')).symm z)
  rw [CollarDiffeo.symm_refl, CollarDiffeo.apply_symm_apply] at c
  rw [c]

end BordismB

end

end Unoriented
