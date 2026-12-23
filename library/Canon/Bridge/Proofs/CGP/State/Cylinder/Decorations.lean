/-
The canonical diffeomorphisms of disjoint unions as relabellings of the images.
-/
import Canon.Bridge.Proofs.CGP.State.SurfaceSum
import Canon.CGP.GradedStateSpace
import Canon.Lemmas.CGP.SumCylinder
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.MappingCylinderUnique

/-!
# Reorderings of disjoint unions in the two parts of the library

A relabelling of the images of two decorated surfaces carries the base points and the class, and
the marked points as soon as it keeps their degrees; so its diffeomorphism has a mapping cylinder
in this library.  The associator, the unitors and the exchange of the middle two of four summands
are relabellings of the images, composed from those of the other part of the library and `toOtherSum`.

## Main definitions

* `CGP.DecoratedSurface.toOtherAssoc`, `CGP.DecoratedSurface.toOtherSumEmptySurface`,
  `CGP.DecoratedSurface.toOtherEmptySurfaceSum`, `CGP.DecoratedSurface.toOtherMiddleSwap`: the
  relabellings.

## Main results

* `CGP.DecoratedSurface.isPullbackOn_of_relabelling`,
  `CGP.DecoratedSurface.map_image_marks_of_relabelling`: what a relabelling carries.
* `CGP.DecoratedCobordism.exists_isMappingCylinder_sumMiddleSwap`: the exchange of the middle two
  of four summands has a mapping cylinder.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB Set

noncomputable section

namespace CGP

variable {r : ℕ} [r.AtLeastTwo]

namespace DecoratedSurface

variable {S S' : DecoratedSurface r}
  (K : Canon.DecoratedSurface.Relabelling S.toOther S'.toOther)

/-- A relabelling of the images carries base points to base points. -/
theorem base_mem_range_of_relabelling (i : Fin S.numComponentsB) :
    K.toDiffeomorph (S.base i) ∈ range S'.base :=
  K.range_basePoint.subset (mem_image_of_mem _ ⟨i, rfl⟩)

/-- A relabelling of the images pulls the class back to the class. -/
theorem isPullbackOn_of_relabelling :
    relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 K.toDiffeomorph
      S.cohomologyClass S'.cohomologyClass := by
  rw [relativeCohomology.isPullbackOn_iff_equivOther]
  have himg : K.toDiffeomorph '' (MarkedPoint.pt '' S.marks) = MarkedPoint.pt '' S'.marks := by
    rw [← S.points_toOther, ← S'.points_toOther]
    exact K.image_points
  let ι : C(↥(MarkedPoint.pt '' S.marks)ᶜ, ↥(MarkedPoint.pt '' S'.marks)ᶜ) :=
    ⟨fun x => ⟨K.toDiffeomorph x.1, fun h =>
      x.2 (K.toDiffeomorph.injective.mem_set_image.1 (himg.superset h))⟩,
      (K.toDiffeomorph.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hι : MapsTo ι (Subtype.val ⁻¹' range S.base) (Subtype.val ⁻¹' range S'.base) :=
    fun x hx => K.range_basePoint.subset (mem_image_of_mem _ hx)
  let k : C(↥(MarkedPoint.pt '' S.marks)ᶜ, S'.toOther.Punctured) :=
    ⟨fun x => ⟨K.toDiffeomorph x.1, fun h => (ι x).2 (S'.range_mark_pt.subset h)⟩,
      (K.toDiffeomorph.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hk : MapsTo k (Subtype.val ⁻¹' range S.base) S'.toOther.baseSet :=
    fun x hx => hι hx
  refine ⟨ι, hι, fun _ => rfl, ?_⟩
  have e := congrArg (Canon.RelativeCohomologyOne.map k hk)
    (K.omega_eq K.punctured K.mapsTo_punctured fun _ => rfl)
  rw [map_neg, map_neg, map_neg] at e
  replace e := (AddEquiv.neg (Canon.RelativeCohomologyOne ↥(MarkedPoint.pt '' S.marks)ᶜ
    (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (Subtype.val ⁻¹' range S.base))).injective e
  rw [Canon.RelativeCohomologyOne.map_map,
    Canon.RelativeCohomologyOne.map_map, Canon.RelativeCohomologyOne.map_map] at e
  refine (Canon.RelativeCohomologyOne.map_congr (ContinuousMap.ext fun x => Subtype.ext rfl) _ _
    _).trans (e.symm.trans ?_)
  refine (Canon.RelativeCohomologyOne.map_congr (g := ContinuousMap.id _)
    (ContinuousMap.ext fun x => Subtype.ext (K.toDiffeomorph.symm_apply_apply x.1)) _
    (mapsTo_id _) _).trans (Canon.RelativeCohomologyOne.map_id _)

/-- A relabelling of the images carries the marked points onto the marked points, once it keeps
their degrees. -/
theorem map_image_marks_of_relabelling
    (hdeg : ∀ p ∈ S.marks, ∃ p' ∈ S'.marks,
      p'.pt = K.toDiffeomorph p.pt ∧ p'.degree = p.degree) :
    MarkedPoint.map K.toDiffeomorph '' S.marks = S'.marks := by
  have key : ∀ i, MarkedPoint.map K.toDiffeomorph (S.mark i) = S'.mark (K.pointEquiv i) := by
    intro i
    obtain ⟨p', hp', hpt, hd⟩ := hdeg _ (S.mark_mem i)
    have hproj : (S'.mark (K.pointEquiv i)).pt = K.toDiffeomorph (S.mark i).pt :=
      congrArg Bundle.TotalSpace.proj (K.point_eq i)
    obtain rfl : p' = S'.mark (K.pointEquiv i) :=
      S'.injOn_pt hp' (S'.mark_mem _) (hpt.trans hproj.symm)
    have hsign : (S'.mark (K.pointEquiv i)).positive = (S.mark i).positive :=
      Bool.not_inj (K.sign_eq i)
    have hcol : (S'.mark (K.pointEquiv i)).colour = (S.mark i).colour := by
      rw [← Bridge.ofOtherObj_toOtherObj (S'.mark _).colour,
        ← Bridge.ofOtherObj_toOtherObj (S.mark i).colour]
      exact congrArg _ (K.colour_eq i)
    let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      mfderiv (𝓡 2) (𝓡 2) K.toDiffeomorph (S.mark i).pt
    have hv : ∀ (s : Bool) (v v' : EuclideanSpace ℝ (Fin 2)),
        (if s then v' else -v') = L (if s then v else -v) → v' = L v := by
      intro s v v' h
      cases s
      · simp only [Bool.false_eq_true, if_false, map_neg] at h
        exact neg_inj.1 h
      · exact h
    have hvec : ((S'.mark (K.pointEquiv i)).vec : EuclideanSpace ℝ (Fin 2)) = L (S.mark i).vec := by
      refine hv (S.mark i).positive _ _ ?_
      have h := congrArg (fun q : TangentBundle (𝓡 2) S'.surface.carrier =>
        (q.2 : EuclideanSpace ℝ (Fin 2))) (K.point_eq i)
      refine Eq.trans ?_ h
      show (if (S.mark i).positive then (S'.mark (K.pointEquiv i)).vec
        else -(S'.mark (K.pointEquiv i)).vec) = _
      rw [← hsign]
    exact MarkedPoint.ext_of hproj.symm hsign.symm (heq_of_eq hvec.symm) hcol.symm hd.symm
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨i, rfl⟩ := S.exists_mark_eq hp
    exact key i ▸ S'.mark_mem _
  · intro hq
    obtain ⟨j, rfl⟩ := S'.exists_mark_eq hq
    exact ⟨S.mark (K.pointEquiv.symm j), S.mark_mem _,
      (key _).trans (congrArg S'.mark (K.pointEquiv.apply_symm_apply j))⟩

variable (S S' : DecoratedSurface r) (T U A B : DecoratedSurface r)

open Canon.DecoratedSurface (Relabelling)

/-- The associator as a relabelling of the images. -/
def toOtherAssoc :
    Relabelling ((S.sum T).sum U).toOther (S.sum (T.sum U)).toOther :=
  (((S.sum T).toOtherSum U).trans ((S.toOtherSum T).sum (Relabelling.refl U.toOther))).trans
    ((Relabelling.sumAssoc S.toOther T.toOther U.toOther).trans
      (((Relabelling.refl S.toOther).sum (T.toOtherSum U).symm).trans
        (S.toOtherSum (T.sum U)).symm))

/-- Its diffeomorphism is the associativity diffeomorphism. -/
theorem toOtherAssoc_toDiffeomorph :
    (S.toOtherAssoc T U).toDiffeomorph =
      ClosedOrientedManifold.sumAssoc S.surface T.surface U.surface :=
  Diffeomorph.ext fun
    | Sum.inl (Sum.inl _) => rfl
    | Sum.inl (Sum.inr _) => rfl
    | Sum.inr _ => rfl

/-- The right unitor as a relabelling of the images. -/
def toOtherSumEmptySurface : Relabelling (S.sum (empty r)).toOther S.toOther :=
  haveI : IsEmpty (empty r).toOther.surface.carrier := inferInstanceAs (IsEmpty Empty)
  (S.toOtherSum (empty r)).trans (Relabelling.sumEmpty S.toOther (empty r).toOther)

/-- Its diffeomorphism is the right unit diffeomorphism. -/
theorem toOtherSumEmptySurface_toDiffeomorph :
    S.toOtherSumEmptySurface.toDiffeomorph = ClosedOrientedManifold.sumEmpty S.surface :=
  Diffeomorph.ext fun
    | Sum.inl _ => rfl
    | Sum.inr x => Empty.elim x

/-- The left unitor as a relabelling of the images. -/
def toOtherEmptySurfaceSum : Relabelling ((empty r).sum S).toOther S.toOther :=
  haveI : IsEmpty (empty r).toOther.surface.carrier := inferInstanceAs (IsEmpty Empty)
  ((empty r).toOtherSum S).trans ((Relabelling.sumComm (empty r).toOther S.toOther).trans
    (Relabelling.sumEmpty S.toOther (empty r).toOther))

/-- Its diffeomorphism is the left unit diffeomorphism. -/
theorem toOtherEmptySurfaceSum_toDiffeomorph :
    S.toOtherEmptySurfaceSum.toDiffeomorph = ClosedOrientedManifold.emptySum S.surface :=
  Diffeomorph.ext fun
    | Sum.inl x => Empty.elim x
    | Sum.inr _ => rfl

/-- The exchange of the middle two of four summands as a relabelling of the images. -/
def toOtherMiddleSwap :
    Relabelling ((S.sum A).sum (T.sum B)).toOther ((S.sum T).sum (A.sum B)).toOther :=
  (((S.sum A).toOtherSum (T.sum B)).trans ((S.toOtherSum A).sum (T.toOtherSum B))).trans
    ((Relabelling.sumFour S.toOther T.toOther A.toOther B.toOther).trans
      (((S.toOtherSum T).symm.sum (A.toOtherSum B).symm).trans
        ((S.sum T).toOtherSum (A.sum B)).symm))

/-- Its diffeomorphism is the exchange. -/
theorem toOtherMiddleSwap_toDiffeomorph :
    (S.toOtherMiddleSwap T A B).toDiffeomorph = sumMiddleSwap S A T B :=
  Diffeomorph.ext fun
    | Sum.inl (Sum.inl _) => rfl
    | Sum.inl (Sum.inr _) => rfl
    | Sum.inr (Sum.inl _) => rfl
    | Sum.inr (Sum.inr _) => rfl

end DecoratedSurface

namespace DecoratedCobordism

variable [NeZero r]

/-- A relabelling of the images which keeps the degrees has a mapping cylinder. -/
theorem exists_isMappingCylinder_of_relabelling {S S' : DecoratedSurface r}
    (K : Canon.DecoratedSurface.Relabelling S.toOther S'.toOther)
    (hdeg : ∀ p ∈ S.marks, ∃ p' ∈ S'.marks,
      p'.pt = K.toDiffeomorph p.pt ∧ p'.degree = p.degree) :
    ∃ M : DecoratedCobordism S S', M.IsMappingCylinder K.toDiffeomorph :=
  exists_isMappingCylinder _ ((Manifold.Orientation.preserves_toOther_iff _ _ _).1 K.preserves)
    (DecoratedSurface.base_mem_range_of_relabelling K)
    (DecoratedSurface.map_image_marks_of_relabelling K hdeg)
    (DecoratedSurface.isPullbackOn_of_relabelling K)

/-- **The exchange of the middle two of four summands has a mapping cylinder.** -/
theorem exists_isMappingCylinder_sumMiddleSwap (S A T B : DecoratedSurface r) :
    ∃ R : DecoratedCobordism ((S.sum A).sum (T.sum B)) ((S.sum T).sum (A.sum B)),
      R.IsMappingCylinder (sumMiddleSwap S A T B) := by
  rw [← DecoratedSurface.toOtherMiddleSwap_toDiffeomorph]
  refine exists_isMappingCylinder_of_relabelling _ ?_
  rintro _ (⟨p, ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩, rfl⟩ | ⟨p, ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩, rfl⟩)
  · exact ⟨q.inl.inl, Or.inl ⟨_, Or.inl ⟨q, hq, rfl⟩, rfl⟩, rfl, rfl⟩
  · exact ⟨q.inl.inr, Or.inr ⟨_, Or.inl ⟨q, hq, rfl⟩, rfl⟩, rfl, rfl⟩
  · exact ⟨q.inr.inl, Or.inl ⟨_, Or.inr ⟨q, hq, rfl⟩, rfl⟩, rfl, rfl⟩
  · exact ⟨q.inr.inr, Or.inr ⟨_, Or.inr ⟨q, hq, rfl⟩, rfl⟩, rfl, rfl⟩

end DecoratedCobordism

end CGP

end
