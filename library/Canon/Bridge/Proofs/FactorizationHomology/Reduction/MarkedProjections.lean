/-
The members of families of marked surfaces and the functors of the morphisms to them.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.Coordinates
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedSingles
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedShrink

/-!
# Projections to the members

* `inertTo X i`: the covering morphism that keeps the member `i` of a family.
* `FamPseudoOn.HasMarkedProjections`: coherent data on families of marked discs send these
  morphisms to projections.
* `FamPseudoOn.memberCoord`, `memberCoord_comp`: a morphism that sends only one member to a member
  acts there as its component does.
-/

open CategoryTheory InfinityCat InfinityCat.OperadicNerve Set

noncomputable section

namespace FactorizationHomology.Bridge

universe u w

/-- A member of a family of marked surfaces. -/
abbrev memberSurface (X : coveringClass.{w + 1}.Wide) (i : Fin X.fam.1) :
    CoveredSurface.{w + 1} :=
  ⟨X.fam.2 i⟩

theorem exists_inertTo (X : coveringClass.{w + 1}.Wide) (i : Fin X.fam.1) :
    ∃ p : X ⟶ coveredSingle.obj (memberSurface X i),
      Fam.Hom.index p.1 = (fun l => if l = i then some (0 : Fin 1) else none) ∧
        ∀ h, slot p.1 (i := i) (j := (0 : Fin 1)) h = 𝟙 (X.fam.2 i) := by
  have hi : ∀ {l : Fin X.fam.1} {j : Fin 1}, (if l = i then some (0 : Fin 1) else none) = some j →
      l = i := fun {l j} h => by
    by_contra hne
    exact Option.some_ne_none j ((if_neg hne).symm.trans h).symm
  obtain ⟨F, hF, hs⟩ := exists_hom_of_slots (X := X.fam)
    (Y := (coveredSingle.obj (memberSurface X i)).fam) (fun l => if l = i then some (0 : Fin 1) else none)
    (fun l j h => eqToHom (congrArg X.fam.2 (hi h)))
    (fun l j h => injective_markedForget_map _)
    (fun l l' hne j h h' => absurd ((hi h).trans (hi h').symm) hne)
  have hii : Fam.Hom.index F i = some (0 : Fin 1) := (congrFun hF i).trans (if_pos rfl)
  refine ⟨⟨F, fun j q hq => ?_⟩, hF, fun h => (hs i (0 : Fin 1) (if_pos rfl) h).trans
    (eqToHom_refl _ _)⟩
  obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  refine ⟨i, _, slot_spec F hii, q, ?_⟩
  exact (congrArg (fun g : X.fam.2 i ⟶ X.fam.2 i => MarkedPointSurface.forget.map g q)
    ((hs i (0 : Fin 1) (if_pos rfl) hii).trans (eqToHom_refl _ _))).trans
      (MarkedPointSurface.forget.map_id_apply _ _)

/-- The covering morphism that keeps one member. -/
def inertTo (X : coveringClass.{w + 1}.Wide) (i : Fin X.fam.1) :
    X ⟶ coveredSingle.obj (memberSurface X i) :=
  (exists_inertTo X i).choose

theorem index_inertTo (X : coveringClass.{w + 1}.Wide) (i : Fin X.fam.1) :
    Fam.Hom.index (inertTo X i).1 = fun l => if l = i then some (0 : Fin 1) else none :=
  (exists_inertTo X i).choose_spec.1

theorem index_inertTo_eq_some {X : coveringClass.{w + 1}.Wide} {i l : Fin X.fam.1} {j : Fin 1} :
    Fam.Hom.index (inertTo X i).1 l = some j ↔ l = i := by
  rw [congrFun (index_inertTo X i) l]
  refine ⟨fun h => by_contra fun hne => Option.some_ne_none j ((if_neg hne).symm.trans h).symm,
    fun h => (if_pos h).trans (congrArg some (Subsingleton.elim _ _))⟩

theorem slot_inertTo (X : coveringClass.{w + 1}.Wide) (i : Fin X.fam.1)
    (h : Fam.Hom.index (inertTo X i).1 i = some (0 : Fin 1)) :
    slot (inertTo X i).1 h = 𝟙 (X.fam.2 i) :=
  (exists_inertTo X i).choose_spec.2 h

section Natural

variable {X Y : coveringClass.{w + 1}.Wide} (a : X ⟶ Y) {i : Fin X.fam.1} {j : Fin Y.fam.1}
  (h : Fam.Hom.index a.1 i = some j) (hu : ∀ l, Fam.Hom.index a.1 l = some j → l = i)

include hu in
/-- The component of a covering morphism at a member whose only source it is covers the marks. -/
theorem exists_memberMap : ∃ q : memberSurface X i ⟶ memberSurface Y j, q.1 = slot a.1 h :=
  ⟨⟨slot a.1 h, fun q hq => by
    obtain ⟨l, g, hg, hx⟩ := a.2 j q hq
    have hl := Fam.Hom.index_of_eq_inr a.1 hg
    obtain rfl := hu l hl
    rwa [slot_eq a.1 h hg]⟩, rfl⟩

include hu in
/-- Keeping the target member is keeping the source member. -/
theorem comp_inertTo (q : memberSurface X i ⟶ memberSurface Y j) (hq : q.1 = slot a.1 h) :
    a ≫ inertTo Y j = inertTo X i ≫ coveredSingle.map q := by
  have hidx : Fam.Hom.index (a ≫ inertTo Y j).1 =
      Fam.Hom.index (inertTo X i ≫ coveredSingle.map q).1 := funext fun l => Option.ext fun o => by
    refine Iff.trans ?_ (Iff.of_eq (congrArg (· = some o)
      (Fam.Hom.index_comp (inertTo X i).1 (coveredSingle.map q).1 l).symm))
    rw [show Fam.Hom.index (a ≫ inertTo Y j).1 l = _ from Fam.Hom.index_comp a.1 (inertTo Y j).1 l]
    simp only [Option.bind_eq_some_iff]
    constructor
    · rintro ⟨j', hj', hj⟩
      obtain rfl := index_inertTo_eq_some.1 hj
      refine ⟨(0 : Fin 1), index_inertTo_eq_some.2 (hu l hj'), ?_⟩
      exact (index_coveredSingle_map' q).trans (congrArg some (Subsingleton.elim _ _))
    · rintro ⟨z, hz, -⟩
      obtain rfl := index_inertTo_eq_some.1 hz
      exact ⟨j, h, index_inertTo_eq_some.2 rfl⟩
  refine FamClass.wide_ext (hom_ext_slots hidx fun l o hF hG => ?_)
  obtain rfl : o = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  obtain ⟨j', hj', hj⟩ := Option.bind_eq_some_iff.1
    ((Fam.Hom.index_comp a.1 (inertTo Y j).1 l).symm.trans hF)
  obtain rfl := index_inertTo_eq_some.1 hj
  obtain rfl := hu l hj'
  rw [show slot (a ≫ inertTo Y j').1 hF = _ from slot_comp a.1 (inertTo Y j').1 hj' hj hF,
    show slot (inertTo X l ≫ coveredSingle.map q).1 hG = _ from
      slot_comp (inertTo X l).1 (coveredSingle.map q).1 (index_inertTo_eq_some.2 rfl)
        (index_coveredSingle_map' q) hG, slot_inertTo X l]
  refine (congrArg (slot a.1 hj' ≫ ·) (slot_inertTo Y j' hj)).trans ?_
  refine (Category.comp_id _).trans (hq.symm.trans (?_ : q.1 = _))
  exact (congrArg (𝟙 _ ≫ ·) (slot_eq (coveredSingle.map q).1 (index_coveredSingle_map' q) rfl)).trans
    (Category.id_comp _) |>.symm
where
  index_coveredSingle_map' {K K' : CoveredSurface.{w + 1}} (q : K ⟶ K') :
      Fam.Hom.index (coveredSingle.map q).1 (0 : Fin 1) = some (0 : Fin 1) :=
    Fam.Hom.index_ofCopies (fun _ => (0 : Fin 1)) (fun _ : Fin 1 => q.1)
      (fun _ => injective_markedForget_map q.1) (fun l l' h => absurd (Subsingleton.elim l l') h)
      (0 : Fin 1)

end Natural

namespace FamPseudoOn

open PrTensor PrTensor.PrOp.Fam

variable {k : Type w} [CommRing k]
  (V : FamPseudoOn k coveringClass.{w + 1} MarkedPointSurface.IsDiskUnion)

/-- A member of a family of marked discs. -/
abbrev discMember (D : coveringClass.{w + 1}.In MarkedPointSurface.IsDiskUnion)
    (i : Fin D.1.fam.1) : {X : CoveredSurface.{w + 1} // IsMarkedDiscs X} :=
  ⟨memberSurface D.1 i, D.2 i⟩

/-- A union of marked discs as a family of one member. -/
abbrev discSingle (K : {X : CoveredSurface.{w + 1} // IsMarkedDiscs X}) :
    coveringClass.{w + 1}.In MarkedPointSurface.IsDiskUnion :=
  ⟨coveredSingle.obj K.1, fun _ => K.2⟩

/-- The functor on unions of marked discs of the data. -/
abbrev discsFunctor : DiskFunctor.{w, w + 1} (C := CoveredSurface.{w + 1})
    CoveredSurface.continuous_comp IsMarkedDiscs :=
  V.markedFunctor (R := IsMarkedDiscs) fun _ h => h

/-- The identification of the value at a one-member family. -/
abbrev discEval (K : {X : CoveredSurface.{w + 1} // IsMarkedDiscs X}) :
    (V.obj (discSingle K)).total ⥤ (V.discsFunctor).obj K :=
  oneEval (V.obj_coveredSingle (R := IsMarkedDiscs) (fun _ h => h) K)

/-- The morphisms that keep one member act by projections. -/
def HasMarkedProjections : Prop :=
  ∀ (D : coveringClass.{w + 1}.In MarkedPointSurface.IsDiskUnion) (i : Fin D.1.fam.1),
    Nonempty ((V.diskFunctor.map D (discSingle (discMember D i))).obj ⟨inertTo D.1 i⟩ ⋙
      V.discEval (discMember D i) ≅ Pi.eval (fun i => (V.obj D).cat i) i)

variable {V} (hV : V.HasMarkedProjections)
  {D D' D'' : coveringClass.{w + 1}.In MarkedPointSurface.IsDiskUnion}

/-- A choice of the isomorphism with the projection. -/
def markedProjIso (D : coveringClass.{w + 1}.In MarkedPointSurface.IsDiskUnion)
    (i : Fin D.1.fam.1) :
    (V.diskFunctor.map D (discSingle (discMember D i))).obj ⟨inertTo D.1 i⟩ ⋙
      V.discEval (discMember D i) ≅ Pi.eval (fun i => (V.obj D).cat i) i :=
  (hV D i).some

theorem discEval_comp_incl (K : {X : CoveredSurface.{w + 1} // IsMarkedDiscs X}) :
    V.discEval K ⋙ oneIncl (V.obj_coveredSingle (R := IsMarkedDiscs) (fun _ h => h) K) = 𝟭 _ :=
  oneEval_comp_oneIncl _

/-- A coordinate of a morphism at a member that receives one member only. -/
def memberCoord (a : D.1 ⟶ D'.1) {i : Fin D.1.fam.1} {j : Fin D'.1.fam.1}
    (q : memberSurface D.1 i ⟶ memberSurface D'.1 j)
    (w : a ≫ inertTo D'.1 j = inertTo D.1 i ≫ coveredSingle.map q) :
    (V.diskFunctor.map D D').obj ⟨a⟩ ⋙ Pi.eval (fun j => (V.obj D').cat j) j ≅
      Pi.eval (fun i => (V.obj D).cat i) i ⋙
        ((V.discsFunctor).map (discMember D i) (discMember D' j)).obj ⟨q⟩ :=
  V.diskFunctor.coordinate (discEval_comp_incl _) (markedProjIso hV D i) (markedProjIso hV D' j)
    a (coveredSingle.map q) w

/-- These coordinates are compatible with composition. -/
theorem memberCoord_comp (a : D.1 ⟶ D'.1) (a' : D'.1 ⟶ D''.1) (c : D.1 ⟶ D''.1)
    (hc : a ≫ a' = c) {i : Fin D.1.fam.1} {j : Fin D'.1.fam.1} {l : Fin D''.1.fam.1}
    (q : memberSurface D.1 i ⟶ memberSurface D'.1 j)
    (q' : memberSurface D'.1 j ⟶ memberSurface D''.1 l)
    (d : memberSurface D.1 i ⟶ memberSurface D''.1 l) (hd : q ≫ q' = d)
    (w : a ≫ inertTo D'.1 j = inertTo D.1 i ≫ coveredSingle.map q)
    (w' : a' ≫ inertTo D''.1 l = inertTo D'.1 j ≫ coveredSingle.map q')
    (w'' : c ≫ inertTo D''.1 l = inertTo D.1 i ≫ coveredSingle.map d) (x : (V.obj D).total) :
    (V.diskFunctor.mapComp a a' c hc).hom.app x l ≫
        (memberCoord hV a' q' w').hom.app (((V.diskFunctor.map D D').obj ⟨a⟩).obj x) ≫
          (((V.discsFunctor).map (discMember D' j) (discMember D'' l)).obj ⟨q'⟩).map
            ((memberCoord hV a q w).hom.app x) =
      (memberCoord hV c d w'').hom.app x ≫
        ((V.discsFunctor).mapComp (D := discMember D i) (D' := discMember D' j)
          (D'' := discMember D'' l) q q' d hd).hom.app (x i) :=
  V.diskFunctor.coordinate_comp (discEval_comp_incl _) (discEval_comp_incl _)
    (markedProjIso hV D i) (markedProjIso hV D' j) (markedProjIso hV D'' l) a a' c hc
    (coveredSingle.map q) (coveredSingle.map q') (coveredSingle.map d)
    (by rw [← Functor.map_comp, hd]) w w' w'' x

end FamPseudoOn

end FactorizationHomology.Bridge

end
