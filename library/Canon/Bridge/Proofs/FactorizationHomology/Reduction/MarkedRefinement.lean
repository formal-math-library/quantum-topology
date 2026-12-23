/-
Germs at the members that cocones do not see form refinements.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.Refinement
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedKeep

/-!
# Refinements by germs

* `MemberGerms.exists_lift_source`: after germs at the source, a morphism factors through germs at
  the target.
* `FamPseudoOn.LegsSee p H`: the legs of a cocone at a family are functors of the members sent
  to members with the property.
* `FamPseudoOn.markedRefinement`: for two such cocones the germs are a refinement along the
  germs of the family.
-/

open CategoryTheory InfinityCat InfinityCat.OperadicNerve Set TopologicalSpace

noncomputable section

namespace FactorizationHomology.Bridge

universe u w

/-- The members sent to a member with the property. -/
abbrev coveredProp {D X : coveringClass.{u}.Wide} (f : D ⟶ X) (p : Fin X.fam.1 → Prop)
    (i : Fin D.fam.1) : Prop :=
  ∃ l, Fam.Hom.index f.1 i = some l ∧ p l

namespace MemberGerms

variable {X : coveringClass.{u}.Wide} {p : Fin X.fam.1 → Prop}

/-- The germs at a family of marked discs form one. -/
def discs {D : coveringClass.{w + 1}.In MarkedPointSurface.IsDiskUnion} {q : Fin D.1.fam.1 → Prop}
    (U : MemberGerms D.1 q) : coveringClass.{w + 1}.In MarkedPointSurface.IsDiskUnion :=
  ⟨U.fam, fun i => by
    by_cases hq : q i
    · obtain ⟨e, -⟩ := U.eq_of i hq
      exact (congrArg MarkedPointSurface.IsDiskUnion e).mpr (D.2 i)
    · exact U.isDiskUnion_of_not i hq⟩

/-- After germs at the source a morphism factors through germs at the target. -/
theorem exists_lift_source (W : MemberGerms X p) {D : coveringClass.{u}.Wide} (f : D ⟶ X)
    (q : Fin D.fam.1 → Prop) (hq : ∀ i j, Fam.Hom.index f.1 i = some j → q i → p j) :
    ∃ (U : MemberGerms D q) (l : U.fam ⟶ W.fam), l ≫ W.hom = U.hom ≫ f := by
  let O (i : Fin D.fam.1) : Opens (D.fam.2 i).surface :=
    ⟨⋂ j : Fin X.fam.1, ⋂ h : Fam.Hom.index f.1 i = some j,
      MarkedPointSurface.forget.map (slot f.1 h) ⁻¹'
        range (MarkedPointSurface.forget.map (W.incl j)),
      isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun h =>
        ((Surface.Hom.isOpenEmbedding (W.incl j).1).isOpen_range).preimage
          (Surface.Hom.toContinuousMap (slot f.1 h).1).continuous⟩
  obtain ⟨U, hU⟩ := MemberGerms.exists_subset q O fun i x hx => mem_iInter.2 fun j =>
    mem_iInter.2 fun h => W.mem_range j _ (((slot f.1 h).2 x).2 hx)
  refine ⟨U, W.exists_lift (U.hom ≫ f) fun i j h => ?_⟩
  have hi := congrFun U.index_hom i
  obtain ⟨_, hi', hj⟩ := Option.bind_eq_some_iff.1 ((Fam.Hom.index_comp U.hom.1 f.1 i).symm.trans h)
  obtain rfl := Option.some_injective _ (hi.symm.trans hi')
  rw [show slot (U.hom ≫ f).1 h = _ from slot_comp U.hom.1 f.1 hi hj h, U.slot_hom]
  rintro _ ⟨x, rfl⟩
  by_cases hqi : q i
  · rw [W.range_incl_of (hq i j hj hqi)]
    trivial
  · exact mem_iInter.1 (mem_iInter.1 (hU i hqi ⟨x, rfl⟩) j) hj

end MemberGerms

namespace FamPseudoOn

open PrTensor

variable {k : Type w} [CommRing k]
  {V : FamPseudoOn k coveringClass.{w + 1} MarkedPointSurface.IsDiskUnion}
  {X : coveringClass.{w + 1}.Wide} {E : Pr.{w, w, w + 1} k}

/-- The legs of a cocone are functors of the members sent to members with the property. -/
def LegsSee (p : Fin X.fam.1 → Prop) (H : V.diskFunctor.SliceCocone X E.carrier) : Prop :=
  ∀ (D : coveringClass.{w + 1}.In MarkedPointSurface.IsDiskUnion) (f : D.1 ⟶ X),
    IsMultiOn (coveredProp f p) (H.leg D f)

theorem LegsSee.of_iso {p : Fin X.fam.1 → Prop} {H H' : V.diskFunctor.PathCocone X E.carrier}
    (h : LegsSee p H.cocone) (e : H ≅ H') : LegsSee p H'.cocone := fun D f =>
  (h D f).of_iso (DiskFunctor.PathCocone.appIso e D f)

variable {p : Fin X.fam.1 → Prop} (W : MemberGerms X p)

/-- Cocones that see some members still do over the germs. -/
theorem LegsSee.precomp {H : V.diskFunctor.SliceCocone X E.carrier} (h : LegsSee p H) :
    LegsSee (X := W.fam) p (DiskFunctor.PathCocone.precompCocone H W.hom) := fun D f =>
  (h D (f ≫ W.hom)).congr fun i => by
    simp only [coveredProp]
    rw [W.index_comp_hom f i]

variable (hV : V.HasMarkedProjections) {H H' : V.diskFunctor.SliceCocone X E.carrier}
  (hH : LegsSee p H) (hH' : LegsSee p H')

include hV hH hH' in
/-- The germs are a refinement for two cocones that see some members. -/
def markedRefinement : DiskFunctor.SliceCocone.Refinement H H' W.hom :=
  let hex (D : coveringClass.{w + 1}.In MarkedPointSurface.IsDiskUnion) (f : D.1 ⟶ X) :=
    W.exists_lift_source f (coveredProp f p) fun i j h ⟨l, hl, hp⟩ =>
      Option.some_injective _ (h.symm.trans hl) ▸ hp
  { src := fun D f => (hex D f).choose.discs
    map := fun D f => (hex D f).choose.hom
    lift := fun D f => (hex D f).choose_spec.choose
    map_comp := fun D f => (hex D f).choose_spec.choose_spec.symm
    bijective := fun D f => bijective_whiskerLeft_keep hV (D' := (hex D f).choose.discs) _
      (hex D f).choose.keepsMembers_hom (hH D f) (hH' D f)
    exists_common := fun {D D'} b f' f w => by
      let U := (hex D f).choose
      obtain ⟨U₂, l, hl⟩ := (hex D' f').choose.exists_lift_source (U.hom ≫ b)
        (coveredProp (U.hom ≫ f) p) fun i j h ⟨x, hx, hp⟩ => by
          have hw : (U.hom ≫ b) ≫ f' = U.hom ≫ f := by rw [Category.assoc, w]
          have hx' : Fam.Hom.index ((U.hom ≫ b) ≫ f').1 i = some x :=
            (congrArg (fun F : U.fam ⟶ X => Fam.Hom.index F.1 i) hw).trans hx
          refine ⟨x, ?_, hp⟩
          exact ((congrArg (fun o => Option.bind o (Fam.Hom.index f'.1)) h).symm.trans
            (Fam.Hom.index_comp (U.hom ≫ b).1 f'.1 i).symm).trans hx'
      refine ⟨MemberGerms.discs (D := U.discs) U₂, U₂.hom, l, hl, ?_⟩
      exact (bijective_whiskerLeft_keep hV (D' := MemberGerms.discs (D := U.discs) U₂)
        (U₂.hom ≫ U.hom) (U₂.keepsMembers_hom.comp U.keepsMembers_hom fun i' i h ⟨x, hx, hp⟩ =>
          ⟨x, (Fam.Hom.index_comp U.hom.1 f.1 i').trans
            ((congrArg (fun o => Option.bind o (Fam.Hom.index f.1)) h).trans hx), hp⟩)
        (hH D f) (hH' D f)).1 }

end FamPseudoOn

end FactorizationHomology.Bridge

end
