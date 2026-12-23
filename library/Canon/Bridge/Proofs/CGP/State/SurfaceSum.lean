/-
Disjoint unions of decorated surfaces in the two parts of the library.
-/
import Canon.Bridge.Proofs.CGP.State.Surface
import Canon.Bridge.Proofs.Manifold.OrientationConstructions
import Canon.Lemmas.CGP.IdentityUnion
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.EmptyParts

/-!
# Disjoint unions and empty surfaces in the two parts of the library

The image of a disjoint union of decorated surfaces is the disjoint union of the images with the
marked points numbered differently, and the image of a surface without points is an empty surface
of the other part of the library.

## Main definitions

* `CGP.DecoratedSurface.toOtherSum`: the relabelling from the image of a union to the union of
  the images, by the identity.
* `CGP.DecoratedSurface.toOtherEmpty`: the relabelling from the image of a surface without points
  to the empty surface.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB Set

noncomputable section

namespace CGP.DecoratedSurface

variable {r : ℕ} [r.AtLeastTwo] (S T : DecoratedSurface r)

/-- The marked point of a union with the given place among the points of the two parts. -/
private def sumMark : Fin (Nat.card S.marks) ⊕ Fin (Nat.card T.marks) → (S.sum T).marks :=
  Sum.elim (fun a => ⟨(S.mark a).inl, Or.inl ⟨_, S.mark_mem a, rfl⟩⟩)
    (fun b => ⟨(T.mark b).inr, Or.inr ⟨_, T.mark_mem b, rfl⟩⟩)

omit [r.AtLeastTwo] in
private theorem bijective_sumMark : Function.Bijective (S.sumMark T) := by
  refine ⟨?_, ?_⟩
  · have hpt : ∀ x, (S.sumMark T x).1.pt =
        Sum.map (fun a => (S.mark a).pt) (fun b => (T.mark b).pt) x := by
      rintro (a | b) <;> rfl
    intro x y h
    refine Sum.map_injective.2
      ⟨fun i j hij => ?_, fun i j hij => ?_⟩
      ((hpt x).symm.trans ((congrArg (·.1.pt) h).trans (hpt y)))
    · exact S.markEquiv.injective (Subtype.ext (S.injOn_pt (S.mark_mem i) (S.mark_mem j) hij))
    · exact T.markEquiv.injective (Subtype.ext (T.injOn_pt (T.mark_mem i) (T.mark_mem j) hij))
  · rintro ⟨q, ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩⟩
    · obtain ⟨a, rfl⟩ := S.exists_mark_eq hp
      exact ⟨Sum.inl a, rfl⟩
    · obtain ⟨b, rfl⟩ := T.exists_mark_eq hp
      exact ⟨Sum.inr b, rfl⟩

/-- The numbers of the points of a union against those of the two parts. -/
def sumPointEquiv :
    Fin (Nat.card (S.sum T).marks) ≃ Fin (Nat.card S.marks + Nat.card T.marks) :=
  (S.sum T).markEquiv.trans
    ((Equiv.ofBijective _ (S.bijective_sumMark T)).symm.trans finSumFinEquiv)

omit [r.AtLeastTwo] in
/-- Every point of a union is a point of one of the parts, with the same data. -/
theorem mark_sum (p : Fin (Nat.card (S.sum T).marks)) :
    (∃ a, S.sumPointEquiv T p = finSumFinEquiv (Sum.inl a) ∧
        (S.sum T).mark p = (S.mark a).inl) ∨
      ∃ b, S.sumPointEquiv T p = finSumFinEquiv (Sum.inr b) ∧
        (S.sum T).mark p = (T.mark b).inr := by
  obtain ⟨x, hx⟩ : ∃ x, (Equiv.ofBijective _ (S.bijective_sumMark T)).symm
      ((S.sum T).markEquiv p) = x := ⟨_, rfl⟩
  have hp : S.sumPointEquiv T p = finSumFinEquiv x := congrArg finSumFinEquiv hx
  have hm : (S.sum T).mark p = (S.sumMark T x).1 :=
    congrArg Subtype.val ((Equiv.symm_apply_eq _).1 hx)
  rcases x with a | b
  · exact Or.inl ⟨a, hp, hm⟩
  · exact Or.inr ⟨b, hp, hm⟩

open Canon in
/-- **The image of a union is the union of the images**, with the points numbered differently. -/
def toOtherSum :
    Canon.DecoratedSurface.Relabelling (S.sum T).toOther (S.toOther.disjointUnion T.toOther) where
  toDiffeomorph := Diffeomorph.refl (𝓡 2) (S.surface.carrier ⊕ T.surface.carrier) ∞
  preserves := by
    show IsOrientationPreserving (S.surface.orientation.sum T.surface.orientation).toOther
      (S.surface.orientation.toOther.sum T.surface.orientation.toOther) id
    rw [Manifold.Orientation.toOther_sum]
    exact isOrientationPreserving_id _
  pointEquiv := S.sumPointEquiv T
  range_basePoint := by
    show id '' range (S.sumBase T) = range (S.toOther.sumBasePoint T.toOther)
    rw [image_id, Canon.DecoratedSurface.range_sumBasePoint]
    ext (x | x)
    · exact (S.inl_mem_range_sumBase T x).trans
        ⟨fun h => Or.inl (mem_image_of_mem _ h), fun h => h.elim
          (fun ⟨_, ha, e⟩ => Sum.inl_injective e ▸ ha) fun ⟨_, _, e⟩ => (Sum.inr_ne_inl e).elim⟩
    · exact (S.inr_mem_range_sumBase T x).trans
        ⟨fun h => Or.inr (mem_image_of_mem _ h), fun h => h.elim
          (fun ⟨_, _, e⟩ => (Sum.inl_ne_inr e).elim) fun ⟨_, ha, e⟩ => Sum.inr_injective e ▸ ha⟩
  point_eq p := by
    rcases S.mark_sum T p with ⟨a, hp, hm⟩ | ⟨b, hp, hm⟩
    · have key : (S.sum T).toOther.point p =
          (⟨Sum.inl (S.toOther.point a).proj, (S.toOther.point a).2⟩ :
            TangentBundle (𝓡 2) (S.surface.carrier ⊕ T.surface.carrier)) := by
        show (⟨((S.sum T).mark p).pt, if ((S.sum T).mark p).positive then ((S.sum T).mark p).vec
          else -((S.sum T).mark p).vec⟩ : TangentBundle (𝓡 2) (S.sum T).surface.carrier) = _
        rw [hm]
        rfl
      refine (congrArg (S.toOther.disjointUnion T.toOther).point hp).trans
        ((DecoratedSurface.disjointUnion_point_inl (S := S.toOther) (T := T.toOther) a).trans
          (key.symm.trans ?_))
      exact Bundle.TotalSpace.ext rfl (heq_of_eq (DFunLike.congr_fun (mfderiv_id (I := 𝓡 2)
        (x := ((S.sum T).toOther.point p).proj)) ((S.sum T).toOther.point p).2).symm)
    · have key : (S.sum T).toOther.point p =
          (⟨Sum.inr (T.toOther.point b).proj, (T.toOther.point b).2⟩ :
            TangentBundle (𝓡 2) (S.surface.carrier ⊕ T.surface.carrier)) := by
        show (⟨((S.sum T).mark p).pt, if ((S.sum T).mark p).positive then ((S.sum T).mark p).vec
          else -((S.sum T).mark p).vec⟩ : TangentBundle (𝓡 2) (S.sum T).surface.carrier) = _
        rw [hm]
        rfl
      refine (congrArg (S.toOther.disjointUnion T.toOther).point hp).trans
        ((DecoratedSurface.disjointUnion_point_inr (S := S.toOther) (T := T.toOther) b).trans
          (key.symm.trans ?_))
      exact Bundle.TotalSpace.ext rfl (heq_of_eq (DFunLike.congr_fun (mfderiv_id (I := 𝓡 2)
        (x := ((S.sum T).toOther.point p).proj)) ((S.sum T).toOther.point p).2).symm)
  sign_eq p := by
    rcases S.mark_sum T p with ⟨a, hp, hm⟩ | ⟨b, hp, hm⟩
    · refine (congrArg (S.toOther.disjointUnion T.toOther).sign hp).trans
        ((DecoratedSurface.disjointUnion_sign (S := S.toOther) (T := T.toOther) _).trans ?_)
      show (!(S.mark a).positive) = !((S.sum T).mark p).positive
      rw [hm]
      rfl
    · refine (congrArg (S.toOther.disjointUnion T.toOther).sign hp).trans
        ((DecoratedSurface.disjointUnion_sign (S := S.toOther) (T := T.toOther) _).trans ?_)
      show (!(T.mark b).positive) = !((S.sum T).mark p).positive
      rw [hm]
      rfl
  colour_eq p := by
    rcases S.mark_sum T p with ⟨a, hp, hm⟩ | ⟨b, hp, hm⟩
    · refine (congrArg (S.toOther.disjointUnion T.toOther).colour hp).trans
        ((DecoratedSurface.disjointUnion_colour (S := S.toOther) (T := T.toOther) _).trans ?_)
      show Bridge.toOtherObj (S.mark a).colour = Bridge.toOtherObj ((S.sum T).mark p).colour
      rw [hm]
      rfl
    · refine (congrArg (S.toOther.disjointUnion T.toOther).colour hp).trans
        ((DecoratedSurface.disjointUnion_colour (S := S.toOther) (T := T.toOther) _).trans ?_)
      show Bridge.toOtherObj (T.mark b).colour = Bridge.toOtherObj ((S.sum T).mark p).colour
      rw [hm]
      rfl
  omega_eq g h hg := by
    refine DecoratedSurface.map_eq_disjointUnion_omega _ g h (fun k hk e => ?_)
      fun k hk e => ?_
    · rw [map_neg, RelativeCohomologyOne.map_map]
      refine congrArg Neg.neg ?_
      have hk' : ∀ z, (k z).1 = Sum.inl z.1 := fun z => by
        obtain ⟨hz, ez⟩ := e z
        rw [ez, hg]
        rfl
      refine (RelativeCohomologyOne.map_congr (g := (S.sumInl T).comp S.markCompl)
        (ContinuousMap.ext fun z => Subtype.ext (hk' z)) _
        (fun z hz => S.mapsTo_sumInl T (S.mapsTo_markCompl hz)) _).trans ?_
      refine (RelativeCohomologyOne.map_map _ S.mapsTo_markCompl _
        (S.mapsTo_sumInl T) _).symm.trans (congrArg _ ?_)
      exact (relativeCohomology.equivOther_map _ _ _).symm.trans
        (congrArg _ (S.map_sumInl_cohomologyClass T))
    · rw [map_neg, RelativeCohomologyOne.map_map]
      refine congrArg Neg.neg ?_
      have hk' : ∀ z, (k z).1 = Sum.inr z.1 := fun z => by
        obtain ⟨hz, ez⟩ := e z
        rw [ez, hg]
        rfl
      refine (RelativeCohomologyOne.map_congr (g := (S.sumInr T).comp T.markCompl)
        (ContinuousMap.ext fun z => Subtype.ext (hk' z)) _
        (fun z hz => S.mapsTo_sumInr T (T.mapsTo_markCompl hz)) _).trans ?_
      refine (RelativeCohomologyOne.map_map _ T.mapsTo_markCompl _
        (S.mapsTo_sumInr T) _).symm.trans (congrArg _ ?_)
      exact (relativeCohomology.equivOther_map _ _ _).symm.trans
        (congrArg _ (S.map_sumInr_cohomologyClass T))
  lagrangian_eq := by
    refine (ExtendedSurface.map_sumLagrangian S.toExtendedSurface T.toExtendedSurface).symm.trans ?_
    refine Submodule.ext fun u => Iff.of_eq
      (congrArg (fun v => v ∈ (S.sum T).toExtendedSurface.toOther.lagrangian) ?_)
    exact AddMonoidHom.ext fun a => (congrArg u (singularHomologyMap_id a)).symm

open Canon in
/-- **The image of a surface without points is an empty surface.** -/
def toOtherEmpty (E : DecoratedSurface r) [IsEmpty E.surface.carrier] :
    Canon.DecoratedSurface.Relabelling E.toOther (Canon.DecoratedSurface.empty r) :=
  haveI : IsEmpty (Canon.DecoratedSurface.empty r).surface.carrier :=
    inferInstanceAs (IsEmpty Empty)
  haveI : IsEmpty (Fin E.toOther.numPoints) := ⟨fun i => isEmptyElim (E.mark i).pt⟩
  { toDiffeomorph :=
      { toEquiv := Equiv.equivOfIsEmpty _ _
        contMDiff_toFun := fun x => isEmptyElim x
        contMDiff_invFun := fun x => isEmptyElim x }
    preserves := fun x => isEmptyElim x
    pointEquiv := Equiv.equivOfIsEmpty _ (Fin 0)
    range_basePoint := Subsingleton.elim _ _
    point_eq := fun p => isEmptyElim p
    sign_eq := fun p => isEmptyElim p
    colour_eq := fun p => isEmptyElim p
    omega_eq := fun _ _ _ =>
      haveI : IsEmpty (Canon.DecoratedSurface.empty r).Punctured := ⟨fun x => isEmptyElim x.1⟩
      (RelativeCohomologyOne.eq_zero_of_isEmpty _).trans
        (RelativeCohomologyOne.eq_zero_of_isEmpty _).symm
    lagrangian_eq := Subsingleton.elim _ _ }

end CGP.DecoratedSurface

end
