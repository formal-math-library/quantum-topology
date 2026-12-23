/-
The values at small members classify the cocones that only see these members.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.Determines
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedColimit
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedRefinement

/-!
# Cocones that see some small members

* `FamPseudoOn.ClassifiesSeen s`: cocones that see some members factor through the product of
  given cocones at these members, with unique comparisons.
* `FamPseudoOn.classifiesSeen_seenData`: the values at the members do, whenever these members are
  small, by replacing the other members with germs around their marks.
-/

open CategoryTheory InfinityCat InfinityCat.OperadicNerve Set
open scoped CategoryTheory.Pseudofunctor.StrongTrans

noncomputable section

namespace FactorizationHomology.Bridge

universe w

open PrTensor PrTensor.PrOp.Fam

variable {k : Type w} [CommRing k]

namespace FamPseudoOn

variable {V : FamPseudoOn k coveringClass.{w + 1} MarkedPointSurface.IsDiskUnion}
  {X : coveringClass.{w + 1}.Wide} {p : Fin X.fam.1 → Prop} {E : Pr.{w, w, w + 1} k}

variable (V X p) in
/-- A category with a cocone at every member with the property. -/
abbrev SeenData : Type _ :=
  ∀ i : {i // p i}, Σ D : Canon.PresentableLinearCategory.{w, w, w + 1} k,
    V.diskFunctor.PathCocone (coveredSingle.obj (memberSurface X i.1)) D.carrier

/-- The product of the cocones. -/
abbrev seenPi (s : SeenData V X p) :
    V.diskFunctor.PathCocone X (∀ i : {i // p i}, (s i).1.carrier) :=
  DiskFunctor.PathCocone.pi fun i => (s i).2.precomp (inertTo X i.1)

/-- Cocones that see the members with the property factor through the product, with unique
comparisons. -/
structure ClassifiesSeen (s : SeenData V X p) : Prop where
  exists_factor : ∀ {E : Pr.{w, w, w + 1} k} (H : V.diskFunctor.PathCocone X E.carrier),
    LegsSee p H.cocone → ∃ Φ : (∀ i : {i // p i}, (s i).1.carrier) ⥤ E.carrier,
      IsCocontinuousMultilinear k (C := fun i => (toPr (s i).1).carrier) Φ ∧
        Nonempty ((seenPi s).postcomp Φ ≅ H)
  determines : ∀ {E : Pr.{w, w, w + 1} k}
    {Φ Φ' : (∀ i : {i // p i}, (s i).1.carrier) ⥤ E.carrier},
    IsCocontinuousMultilinear k (C := fun i => (toPr (s i).1).carrier) Φ →
      IsCocontinuousMultilinear k (C := fun i => (toPr (s i).1).carrier) Φ' →
        (seenPi s).Determines Φ Φ'

/-- It passes along isomorphic cocones at the members. -/
theorem ClassifiesSeen.congr {D : {i // p i} → Canon.PresentableLinearCategory.{w, w, w + 1} k}
    {L L' : ∀ i : {i // p i},
      V.diskFunctor.PathCocone (coveredSingle.obj (memberSurface X i.1)) (D i).carrier}
    (h : ClassifiesSeen fun i => ⟨D i, L i⟩) (e : ∀ i, L' i ≅ L i) :
    ClassifiesSeen fun i => ⟨D i, L' i⟩ :=
  let i : seenPi (fun i => ⟨D i, L' i⟩) ≅ seenPi (fun i => ⟨D i, L i⟩) :=
    DiskFunctor.PathCocone.piIso fun l => DiskFunctor.PathCocone.piEval _ l ≪≫
      DiskFunctor.PathCocone.precompMapIso (e l) _
  { exists_factor := fun H hH =>
      let ⟨Φ, hΦ, ⟨j⟩⟩ := h.exists_factor H hH
      ⟨Φ, hΦ, ⟨DiskFunctor.PathCocone.postcompMapIso i Φ ≪≫ j⟩⟩
    determines := fun hΦ hΦ' => (h.determines hΦ hΦ').congr i }

variable (m : ∀ j, V.MarkedMember (memberSurface X j))

/-- The values at the members with the property. -/
abbrev seenData (p : Fin X.fam.1 → Prop) : SeenData V X p :=
  fun i => ⟨(m i.1).vertex, (m i.1).lift⟩

/-- A coordinate of the cocone of the members sees what is sent to the member. -/
theorem isMultiOn_markedCocone (D : coveringClass.{w + 1}.In MarkedPointSurface.IsDiskUnion)
    (f : D.1 ⟶ X) (j : Fin X.fam.1) :
    IsMultiOn (fun i => Fam.Hom.index f.1 i = some j)
      ((markedCocone m).cocone.leg D f ⋙ Pi.eval (fun j => (markedValues m).cat j) j) :=
  ((m j).isMultiOn D (f ≫ inertTo X j)).congr fun i => by
    rw [show Fam.Hom.index (f ≫ inertTo X j).1 i = _ from
      Fam.Hom.index_comp f.1 (inertTo X j).1 i]
    refine Option.bind_eq_some_iff.trans ?_
    exact ⟨fun ⟨l, hl, h⟩ => index_inertTo_eq_some.1 h ▸ hl,
      fun h => ⟨j, h, index_inertTo_eq_some.2 rfl⟩⟩

/-- After a functor of some members the cocone of the members sees them. -/
theorem legsSee_markedCocone_postcomp {G : (markedValues m).total ⥤ E.carrier}
    (hG : IsMultiOn p G) : LegsSee p ((markedCocone m).postcomp G).cocone := fun D f => by
  obtain ⟨g, hi, ⟨e⟩⟩ := exists_iso_functor (A := V.obj D) (T := markedValues m)
    (OperadicNerve.Fam.Hom.index (X := D.1.fam) (Y := X.fam) f.1)
    ((markedCocone m).cocone.leg D f) (isMultiOn_markedCocone m D f)
  exact (hG.comp g fun i => (iff_of_eq rfl).trans
    (exists_congr fun l => and_congr_left fun _ => iff_of_eq (congrArg (· = some l)
      (congrFun hi i).symm))).of_iso (Functor.isoWhiskerRight e G)

/-- The product over some members is the cocone of the members on these coordinates. -/
def seenPiIso (p : Fin X.fam.1 → Prop) :
    seenPi (seenData m p) ≅ (markedCocone m).postcomp (seenValues m p) :=
  (DiskFunctor.PathCocone.piIso fun i =>
    DiskFunctor.PathCocone.postcompComp _ (seenValues m p) (Pi.eval _ i) ≪≫
      DiskFunctor.PathCocone.whiskerIso (markedCocone m)
        (NatIso.ofComponents (fun _ => Iso.refl _)
          fun _ => (Category.comp_id _).trans (Category.id_comp _).symm :
            seenValues m p ⋙ Pi.eval _ i ≅ Pi.eval _ i.1) ≪≫
      DiskFunctor.PathCocone.piEval _ i.1).symm

/-- After a functor of the members with the property the product sees them. -/
theorem legsSee_seenPi_postcomp {Φ : (∀ i : {i // p i}, (m i.1).vertex.carrier) ⥤ E.carrier}
    [DecidableEq {i // p i}]
    (hΦ : IsCocontinuousMultilinear k (C := fun i : {i // p i} => (m i.1).value.carrier) Φ) :
    LegsSee p ((seenPi (seenData m p)).postcomp Φ).cocone :=
  (legsSee_markedCocone_postcomp m (isMultiOn_comap_comp (A := markedValues m) Φ hΦ)).of_iso
    ((DiskFunctor.PathCocone.postcompMapIso (seenPiIso m p) Φ ≪≫
      DiskFunctor.PathCocone.postcompComp _ _ _).symm)

variable (hV : V.HasMarkedProjections)

include hV in
/-- At a family of small marked surfaces the values at the members classify. -/
theorem classifiesSeen_of_small [∀ j, Small.{w} (memberSurface X j).marked.surface]
    (p : Fin X.fam.1 → Prop) : ClassifiesSeen (seenData m p) where
  exists_factor H hH := by
    classical
    obtain ⟨G, hG, ⟨e⟩⟩ := exists_factor_marked m hV H hH
    obtain ⟨Φ, hΦ, ⟨i⟩⟩ := exists_multi_of_isMultiOn (A := markedValues m) hG
    exact ⟨Φ, hΦ, ⟨DiskFunctor.PathCocone.postcompMapIso (seenPiIso m p) Φ ≪≫
      DiskFunctor.PathCocone.postcompComp _ _ _ ≪≫
      DiskFunctor.PathCocone.whiskerIso _ i ≪≫ e⟩⟩
  determines := fun {E Φ Φ'} hΦ hΦ' => by
    classical
    have : (seenValues m p).Full := full_comap Subtype.val_injective
    refine DiskFunctor.PathCocone.Determines.congr ?_ (seenPiIso m p)
    exact DiskFunctor.PathCocone.Determines.postcomp
      (surjective_comap Subtype.val_injective fun j => nonempty_carrier (m j).value)
      (existsUnique_markedHom m hV (isMultiOn_comap_comp (A := markedValues m) Φ hΦ)
        (isMultiOn_comap_comp (A := markedValues m) Φ' hΦ'))

/-- A value at an identified marked surface. -/
theorem exists_member_along {K M : CoveredSurface.{w + 1}} (q : K ⟶ M) (e : K.marked = M.marked)
    (hq : q.1 = eqToHom e) (m : V.MarkedMember M) :
    ∃ (m' : V.MarkedMember K) (L : V.diskFunctor.PathCocone (coveredSingle.obj K) m.vertex.carrier),
      (⟨m'.vertex, m'.lift⟩ : Σ D : Canon.PresentableLinearCategory.{w, w, w + 1} k,
        V.diskFunctor.PathCocone (coveredSingle.obj K) D.carrier) = ⟨m.vertex, L⟩ ∧
        Nonempty (L ≅ m.lift.precomp (coveredSingle.map q)) := by
  obtain ⟨A⟩ := K
  obtain ⟨B⟩ := M
  cases e
  obtain rfl : q = 𝟙 _ := Subtype.ext hq
  exact ⟨m, m.lift, rfl, ⟨(DiskFunctor.PathCocone.precompId m.lift).symm ≪≫
    eqToIso (congrArg m.lift.precomp (coveredSingle.map_id _).symm)⟩⟩

include hV in
/-- Cocones that see some small members factor through their values, with unique comparisons,
whatever the other members are. -/
theorem classifiesSeen_seenData (p : Fin X.fam.1 → Prop)
    (hp : ∀ j, p j → Small.{w} (memberSurface X j).marked.surface) :
    ClassifiesSeen (seenData m p) := by
  classical
  obtain ⟨W⟩ := MemberGerms.nonempty (X := X) p
  have := W.mono_hom
  have : ∀ j, Small.{w} (memberSurface W.fam j).marked.surface := fun j => by
    by_cases hj : p j
    · obtain ⟨e, -⟩ := W.eq_of j hj
      have := hp j hj
      exact (congrArg (fun K : MarkedPointSurface.{w + 1} => Small.{w} K.surface) e).mpr this
    · exact small_of_markedDiscs (W.isDiskUnion_of_not j hj)
  have hidx (j : Fin X.fam.1) := congrFun W.index_hom j
  have huniq : ∀ j l, Fam.Hom.index W.hom.1 l = some j → l = j := fun j l h =>
    Option.some_injective _ ((hidx l).symm.trans h)
  choose q hq using fun j => exists_memberMap W.hom (hidx j) (huniq j)
  have hm' : ∀ j, ∃ m' : V.MarkedMember (memberSurface W.fam j), p j →
      ∃ L : V.diskFunctor.PathCocone (coveredSingle.obj (memberSurface W.fam j))
          (m j).vertex.carrier,
        (⟨m'.vertex, m'.lift⟩ : Σ D : Canon.PresentableLinearCategory.{w, w, w + 1} k,
          V.diskFunctor.PathCocone (coveredSingle.obj (memberSurface W.fam j)) D.carrier) =
            ⟨(m j).vertex, L⟩ ∧ Nonempty (L ≅ (m j).lift.precomp (coveredSingle.map (q j))) :=
    fun j => by
    by_cases hj : p j
    · obtain ⟨e, he⟩ := W.eq_of j hj
      obtain ⟨m', hm'⟩ := exists_member_along (q j) e
        ((hq j).trans ((W.slot_hom j _).trans he)) (m j)
      exact ⟨m', fun _ => hm'⟩
    · obtain ⟨m'⟩ := exists_markedMember V (memberSurface W.fam j)
      exact ⟨m', fun h => absurd h hj⟩
  choose m' hm' using hm'
  choose L hL eL using fun i : {i // p i} => hm' i.1 i.2
  have h₁ : ClassifiesSeen (X := W.fam) (p := p) fun i : {i : Fin X.fam.1 // p i} =>
      ⟨(m i.1).vertex, (m i.1).lift.precomp (coveredSingle.map (q i.1))⟩ := by
    refine ClassifiesSeen.congr (X := W.fam) (p := p) (L := L) ?_ fun i => (eL i).some.symm
    rw [← show seenData (X := W.fam) m' p = fun i => ⟨(m i.1).vertex, L i⟩ from funext hL]
    exact classifiesSeen_of_small (X := W.fam) m' hV p
  let ι : (seenPi (seenData m p)).precomp W.hom ≅ seenPi (X := W.fam) (p := p)
      fun i : {i : Fin X.fam.1 // p i} =>
        ⟨(m i.1).vertex, (m i.1).lift.precomp (coveredSingle.map (q i.1))⟩ :=
    DiskFunctor.PathCocone.piIso fun i =>
      (DiskFunctor.PathCocone.postcompPrecomp _ _ _).symm ≪≫
      DiskFunctor.PathCocone.precompMapIso (DiskFunctor.PathCocone.piEval _ i) W.hom ≪≫
      (DiskFunctor.PathCocone.precompComp (m i.1).lift W.hom (inertTo X i.1) _
        (comp_inertTo W.hom (hidx i.1) (huniq i.1) (q i.1) (hq i.1))).symm ≪≫
      DiskFunctor.PathCocone.precompComp (m i.1).lift (inertTo W.fam i.1)
        (coveredSingle.map (q i.1)) _ rfl
  refine ⟨fun {E} H hH => ?_, fun {E Φ Φ'} hΦ hΦ' => ?_⟩
  · obtain ⟨Φ, hΦ, ⟨e⟩⟩ := h₁.exists_factor (H.precomp W.hom) (hH.precomp W)
    refine ⟨Φ, hΦ, exists_iso_of_precomp W hV (legsSee_seenPi_postcomp m hΦ) hH ?_⟩
    exact DiskFunctor.PathCocone.postcompPrecomp _ _ _ ≪≫
      DiskFunctor.PathCocone.postcompMapIso ι Φ ≪≫ e
  · exact DiskFunctor.PathCocone.Determines.of_refinement
      ((h₁.determines hΦ hΦ').congr ι)
      (markedRefinement W hV (legsSee_seenPi_postcomp m hΦ) (legsSee_seenPi_postcomp m hΦ'))
where
  exists_iso_of_precomp {E : Pr.{w, w, w + 1} k} {H H' : V.diskFunctor.PathCocone X E.carrier}
      {p : Fin X.fam.1 → Prop} (W : MemberGerms X p) (hV : V.HasMarkedProjections)
      (hH : LegsSee p H.cocone) (hH' : LegsSee p H'.cocone)
      (e : H.precomp W.hom ≅ H'.precomp W.hom) : Nonempty (H ≅ H') := by
    have := W.mono_hom
    obtain ⟨a, ha, -⟩ := (markedRefinement W hV hH hH').existsUnique_extend e.hom.hom
    obtain ⟨b, hb, -⟩ := (markedRefinement W hV hH' hH).existsUnique_extend e.inv.hom
    obtain ⟨_, -, h₁⟩ := (markedRefinement W hV hH hH).existsUnique_extend (e.hom ≫ e.inv).hom
    obtain ⟨_, -, h₂⟩ := (markedRefinement W hV hH' hH').existsUnique_extend (e.inv ≫ e.hom).hom
    refine ⟨V.pathCoconeIso ⟨a, b, ?_, ?_⟩⟩
    · exact (h₁ _ fun D f => by rw [DiskFunctor.SliceCocone.comp_app, ha, hb]; rfl).trans
        (h₁ _ fun D f => by rw [e.hom_inv_id]; rfl).symm
    · exact (h₂ _ fun D f => by rw [DiskFunctor.SliceCocone.comp_app, ha, hb]; rfl).trans
        (h₂ _ fun D f => by rw [e.inv_hom_id]; rfl).symm

end FamPseudoOn

end FactorizationHomology.Bridge

end
