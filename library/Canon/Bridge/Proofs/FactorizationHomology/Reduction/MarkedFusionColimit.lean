/-
A covered marked surface carries the universal multilinear functor of the values at its parts.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Families.FusionColimit
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.Determines
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedColimit
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedSeen
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedUnionRepresentatives

/-!
# The value at a covered marked surface

Suppose coherent data on families of marked discs send fusions to morphisms with universal
coordinates.  Then, for small marked surfaces covering a marked surface, a multilinear functor of
their values that is compatible with the cocones is universal.

* `FamPseudoOn.IsMarkedFusing`: the condition on the data.
* `FamPseudoOn.exists_factor_markedMember`, `determines_markedMember`: the one-member family.
* `FamPseudoOn.isUniversal_of_markedCover`: the universal functor.
-/

open CategoryTheory InfinityCat InfinityCat.OperadicNerve Set

noncomputable section

namespace FactorizationHomology.Bridge

universe w

open PrTensor PrTensor.PrOp.Fam DiskFunctor.PathCocone

namespace FamPseudoOn

variable {k : Type w} [CommRing k]

/-- Fusions of families of marked discs have values with universal coordinates. -/
def IsMarkedFusing (V : FamPseudoOn k coveringClass.{w + 1} MarkedPointSurface.IsDiskUnion) :
    Prop :=
  ∀ {X Y : coveringClass.{w + 1}.In MarkedPointSurface.IsDiskUnion} (F : X.1 ⟶ Y.1),
    IsFusion F.1 → IsUniversalHom ((V.val X Y).obj ⟨F⟩)

variable {V : FamPseudoOn k coveringClass.{w + 1} MarkedPointSurface.IsDiskUnion}

section OneMember

variable {U : CoveredSurface.{w + 1}} (mU : V.MarkedMember U)

theorem inertTo_coveredSingle_self :
    inertTo (coveredSingle.obj U) (0 : Fin 1) = 𝟙 (coveredSingle.obj U) := by
  refine FamClass.wide_ext (hom_ext_slots (funext (β := fun _ => Option (Fin 1)) fun i => ?_)
    fun i j hF hG => ?_)
  · obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact (index_inertTo_eq_some (X := coveredSingle.obj U) (i := (0 : Fin 1)) (l := (0 : Fin 1))
      (j := (0 : Fin 1))).2 rfl
  · obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact (slot_inertTo (coveredSingle.obj U) (0 : Fin 1) hF).trans (slot_id hG).symm

/-- The value at a member as the product over the one-member family. -/
abbrev markedDiag : mU.value.carrier ⥤
    (markedValues (X := coveredSingle.obj U) fun _ => mU).total :=
  Functor.pi' fun _ => 𝟭 _

/-- The only coordinate. -/
abbrev markedEval :
    (markedValues (X := coveredSingle.obj U) fun _ => mU).total ⥤ mU.value.carrier :=
  Pi.eval (fun i => (markedValues (X := coveredSingle.obj U) fun _ => mU).cat i) (0 : Fin 1)

/-- The cocone of the one-member family, in its only coordinate, is that of the member. -/
def memberCoconeSingleIso :
    (markedCocone (X := coveredSingle.obj U) fun _ => mU).postcomp (markedEval mU) ≅ mU.lift :=
  piEval (fun _ : Fin 1 => mU.lift.precomp (inertTo (coveredSingle.obj U) _)) 0 ≪≫
    eqToIso (congrArg mU.lift.precomp inertTo_coveredSingle_self) ≪≫ precompId mU.lift

variable (hV : V.HasMarkedProjections) [Small.{w} U.marked.surface] {E : Pr.{w, w, w + 1} k}

include hV in
/-- Cocones with legs linear in every member factor through the member. -/
theorem exists_factor_markedMember
    (S : V.diskFunctor.SliceCocone (coveredSingle.obj U) E.carrier)
    (hS : ∀ (D : coveringClass.{w + 1}.In MarkedPointSurface.IsDiskUnion)
      (f : D.1 ⟶ coveredSingle.obj U),
      IsMultiOn (fun i => Fam.Hom.index f.1 i = some (0 : Fin 1)) (S.leg D f)) :
    ∃ G : mU.value.carrier ⥤ E.carrier, Canon.IsCocontinuousLinear k G ∧
      Nonempty (postcompCocone mU.lift.cocone G ≅ S) := by
  have : ∀ j, Small.{w} (memberSurface (coveredSingle.obj U) j).marked.surface :=
    fun _ => inferInstanceAs (Small.{w} U.marked.surface)
  obtain ⟨G, hG, ⟨i⟩⟩ := exists_factor_markedCocone (X := coveredSingle.obj U) (fun _ => mU) hV
    (p := fun _ => True) S fun D f => (hS D f).congr fun i =>
      ⟨fun h => ⟨_, h, trivial⟩, fun ⟨l, hl, _⟩ => hl.trans
        (congrArg some (Subsingleton.elim (α := Fin 1) l 0))⟩
  obtain ⟨x⟩ : Nonempty (markedValues (X := coveredSingle.obj U) fun _ => mU).total :=
    ⟨fun _ => (nonempty_carrier mU.value).some⟩
  have hd : markedDiag mU = single x (0 : Fin 1) := Functor.pi_ext _ _ fun i => by
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact (single_comp_eval_self x _).symm
  obtain ⟨h₁, h₂, h₃⟩ := hG.isCocontinuousMultilinear (fun _ => trivial) (0 : Fin 1) x
  refine ⟨markedDiag mU ⋙ G, hd ▸ ⟨h₁, h₂, h₃⟩,
    ⟨coconeIso (G := mU.lift.postcomp (markedDiag mU ⋙ G))
    (G' := (markedCocone (X := coveredSingle.obj U) fun _ => mU).postcomp G) ?_ ≪≫ i⟩⟩
  let θ : markedEval mU ⋙ markedDiag mU ≅ 𝟭 _ := eqToIso (Functor.pi_ext _ _ fun i => by
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rfl)
  exact postcompMapIso (memberCoconeSingleIso mU).symm (markedDiag mU ⋙ G) ≪≫
    postcompComp _ _ _ ≪≫ whiskerIso _ ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight θ G ≪≫ Functor.leftUnitor G)

include hV in
/-- The cocone of the member determines cocontinuous linear functors. -/
theorem determines_markedMember {G G' : mU.value.carrier ⥤ E.carrier}
    (hG : Canon.IsCocontinuousLinear k G) (hG' : Canon.IsCocontinuousLinear k G') :
    mU.lift.Determines G G' := by
  have : ∀ j, Small.{w} (memberSurface (coveredSingle.obj U) j).marked.surface :=
    fun _ => inferInstanceAs (Small.{w} U.marked.surface)
  have : (markedEval mU).Full := ⟨fun {x y} f =>
    ⟨fun i => eqToHom (by obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _; rfl) ≫
      f ≫ eqToHom (by obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _; rfl),
      (Category.id_comp _).trans (Category.comp_id _)⟩⟩
  have hm : ∀ {Φ : mU.value.carrier ⥤ E.carrier}, Canon.IsCocontinuousLinear k Φ →
      IsMultiOn (A := markedValues (X := coveredSingle.obj U) fun _ => mU) (fun _ => True)
        (markedEval mU ⋙ Φ) := fun {Φ} h => .of_isCocontinuousMultilinear
    (PrOp.Fam.isCocontinuousMultilinear_eval_comp Φ ⟨h.additive, h.linear, h.preservesColimits⟩)
  exact ((show (markedCocone (X := coveredSingle.obj U) fun _ => mU).Determines
      (markedEval mU ⋙ G) (markedEval mU ⋙ G') from
    existsUnique_markedHom (X := coveredSingle.obj U) (fun _ => mU) hV (hm hG) (hm hG')).postcomp
      (fun a => ⟨fun _ => a, rfl⟩)).congr (memberCoconeSingleIso mU).symm

end OneMember

variable (hV : V.HasMarkedProjections) (hF : V.IsMarkedFusing) {W : coveringClass.{w + 1}.Wide}
  [∀ l, Small.{w} (memberSurface W l).marked.surface] {U : CoveredSurface.{w + 1}}
  [Small.{w} U.marked.surface] {Φ : W ⟶ coveredSingle.obj U}
  (hi : ∀ l, Fam.Hom.index Φ.1 l = some (0 : Fin 1))
  (hc : IsCover fun l => (slot Φ.1 (hi l)).1) {E : Pr.{w, w, w + 1} k}

include hF in
theorem bijective_markedUnionHom (t : ∀ l, MemberDiscs W l)
    {B B' : (V.obj ((markedUnionReps hi hc).obj t)).total ⥤ E.carrier}
    (h : IsMultiOn (fun _ => True) B) (h' : IsMultiOn (fun _ => True) B') :
    Function.Bijective fun η : B ⟶ B' =>
      Functor.whiskerLeft ((markedUnionRefinement hi hc).homMap V.diskFunctor t) η := by
  obtain ⟨g, hg, ⟨b⟩⟩ := h
  obtain ⟨g', hg', ⟨b'⟩⟩ := h'
  exact bijective_whiskerLeft_congr b b'
    ((hF ((markedUnionRefinement hi hc).hom t) (isFusion_markedUnionRefinement hi hc t)
      ).bijective_whiskerLeft_multi g g'
        (funext fun i => ((hg i).2 trivial).trans ((hg' i).2 trivial).symm))

theorem index_markedUnionReps_incl (t : ∀ l, MemberDiscs W l)
    (i : Fin ((markedUnionReps hi hc).obj t).1.fam.1) :
    Fam.Hom.index ((markedUnionReps hi hc).incl t).1 i = some (0 : Fin 1) :=
  (congrFun (index_tupleIncl (e := singleCopy U) (unionTuple Φ t)) i).trans
    (congrArg some (Subsingleton.elim (α := Fin 1) _ _))

/-- A morphism to a union over the surface uses the members that the surface sees. -/
theorem index_val_of_incl {D : coveringClass.{w + 1}.In MarkedPointSurface.IsDiskUnion}
    {t : ∀ l, MemberDiscs W l} (a : D.1 ⟶ ((markedUnionReps hi hc).obj t).1)
    {f : D.1 ⟶ coveredSingle.obj U} (w : a ≫ (markedUnionReps hi hc).incl t = f)
    (hf : ∀ i, Fam.Hom.index f.1 i = some (0 : Fin 1)) (i : Fin D.1.fam.1) :
    ∃ j, PrOp.Fam.Hom.index ((V.val D ((markedUnionReps hi hc).obj t)).obj ⟨a⟩) i = some j ∧
      True :=
  ⟨(0 : Fin 1), (congrFun (V.index_val a) i).trans
    ((index_comp_tupleIncl (e := singleCopy U) (t := unionTuple Φ t) a i).symm.trans
      ((congrArg (fun g : D.1 ⟶ coveredSingle.obj U => Fam.Hom.index g.1 i) w).trans (hf i))),
    trivial⟩

include hV hF hc in
/-- A multilinear functor of the values at the parts, compatible with the cocones, is universal. -/
theorem isUniversal_of_markedCover (mW : ∀ l, V.MarkedMember (memberSurface W l))
    (mU : V.MarkedMember U) {T : (markedValues mW).total ⥤ mU.value.carrier}
    (hT : IsCocontinuousMultilinear k T)
    (e : (markedCocone mW).postcomp T ≅ mU.lift.precomp Φ) :
    IsUniversal (piTests fun l => idTests (mW l).value) (idTests mU.value) T := by
  let R := markedUnionRefinement hi hc
  let R₀ := markedTupleRepresentatives (memberCopies W)
  let Good {E : Pr.{w, w, w + 1} k} (j : ∀ l, MemberDiscs W l)
      (B : (V.obj ((markedUnionReps hi hc).obj j)).total ⥤ E.carrier) : Prop :=
    IsMultiOn (fun _ => True) B
  have hcomp : ∀ {E : Pr.{w, w, w + 1} k} {i j : ∀ l, MemberDiscs W l}
      (a : ((markedUnionReps hi hc).obj i).1 ⟶ ((markedUnionReps hi hc).obj j).1),
      a ≫ (markedUnionReps hi hc).incl j = (markedUnionReps hi hc).incl i →
        ∀ {B : (V.obj ((markedUnionReps hi hc).obj j)).total ⥤ E.carrier}, Good j B →
          Good i ((V.diskFunctor.map _ ((markedUnionReps hi hc).obj j)).obj ⟨a⟩ ⋙ B) :=
    fun {_ i j} a w _ h => h.comp _ fun l => iff_of_true trivial
      (index_val_of_incl hi hc a w (index_markedUnionReps_incl hi hc i) l)
  have hT' : IsMultiOn (fun _ => True) T := .of_isCocontinuousMultilinear hT
  have hlin : ∀ {D : Pr.{w, w, w + 1} k} {G : mU.value.carrier ⥤ D.carrier},
      IsTested (idTests mU.value) G → IsMultiOn (fun _ => True) (T ⋙ G) := fun hG =>
    hT'.comp_functor _ (isTested_id_iff.1 hG)
  have hleg : ∀ {D : Pr.{w, w, w + 1} k} {G : mU.value.carrier ⥤ D.carrier},
      IsTested (idTests mU.value) G → ∀ j, Good j ((postcompCocone mU.lift.cocone G).leg
        ((markedUnionReps hi hc).obj j) ((markedUnionReps hi hc).incl j)) := fun hG j =>
    ((mU.isMultiOn _ _).comp_functor _ (isTested_id_iff.1 hG)).congr fun i =>
      iff_of_true (index_markedUnionReps_incl hi hc j i) trivial
  let e' : postcompCocone (markedCocone mW).cocone T ≅ precompCocone mU.lift.cocone Φ :=
    coconeIso e
  refine ⟨fun hG => isTested_multi_iff.2 ((hlin hG).isCocontinuousMultilinear fun _ => trivial),
    fun {D G G'} hG hG' => ⟨fun η η' h => ?_, fun τ => ?_⟩, fun {D F} hFt => ?_⟩
  · have key : postcompCoconeMap mU.lift.cocone η = postcompCoconeMap mU.lift.cocone η' :=
      R.map_ext Good (fun j _ _ => bijective_markedUnionHom hF hi hc j) (hleg hG) (hleg hG')
        fun j => NatTrans.ext (funext fun x => (transferMap_whiskerLeft e' η _ _ x).symm.trans
          ((congrArg (fun t => ((transferMap e' t).app _ _).app x) h).trans
            (transferMap_whiskerLeft e' η' _ _ x)))
    obtain ⟨_, -, huniq⟩ := determines_markedMember mU hV (isTested_id_iff.1 hG)
      (isTested_id_iff.1 hG') (postcompCoconeMap mU.lift.cocone η)
    exact (huniq η fun _ _ _ => rfl).trans (huniq η' fun D f x => NatTrans.congr_app
      (congrArg (fun t : postcompCocone mU.lift.cocone G ⟶ postcompCocone mU.lift.cocone G' =>
        t.app D f) key.symm) x).symm
  · obtain ⟨m, hm⟩ := R.exists_map (G := postcompCocone mU.lift.cocone G)
      (G' := postcompCocone mU.lift.cocone G') (Good (E := D))
      (fun j _ _ => bijective_markedUnionHom hF hi hc j) hcomp (hleg hG) (hleg hG')
      ((R₀.restriction V.diskFunctor D.carrier).map (transferMap e' τ))
    obtain ⟨η, hη, -⟩ := determines_markedMember mU hV (isTested_id_iff.1 hG)
      (isTested_id_iff.1 hG') m
    refine ⟨η, ?_⟩
    have hu : postcompCoconeMap (markedCocone mW).cocone (Functor.whiskerLeft T η) =
        postcompCoconeMap (markedCocone mW).cocone τ :=
      (R₀.restriction V.diskFunctor D.carrier).map_injective
        (DiskFunctor.Representatives.Cocone.hom_ext fun j => NatTrans.ext (funext fun x =>
          app_eq_of_transferMap e' (Functor.whiskerLeft T η)
            ((transferMap_whiskerLeft e' η _ _ _).trans
              ((hη _ _ _).trans (NatTrans.congr_app (hm j) x)))))
    obtain ⟨_, -, huniq⟩ := existsUnique_markedHom mW hV (hlin hG) (hlin hG')
      (postcompCoconeMap (markedCocone mW).cocone τ)
    exact (huniq _ fun D' f x => NatTrans.congr_app (congrArg
      (fun t : postcompCocone (markedCocone mW).cocone (T ⋙ G) ⟶
        postcompCocone (markedCocone mW).cocone (T ⋙ G') => t.app D' f) hu) x).trans
      (huniq τ fun _ _ _ => rfl).symm
  · have hFm : IsCocontinuousMultilinear k F := isTested_multi_iff.1 hFt
    have hFm' : IsMultiOn (A := markedValues mW) (E := D) (fun _ => True) F :=
      .of_isCocontinuousMultilinear hFm
    let ψ := (R₀.restriction V.diskFunctor D.carrier).obj
      ((markedCocone mW).postcomp F).cocone
    have hψ : ∀ j, ∃ B, Good j B ∧ Nonempty (R.homMap V.diskFunctor j ⋙ B ≅ ψ.app j) := fun j => by
      obtain ⟨g, hg, ⟨eg⟩⟩ := exists_iso_functor (A := V.obj (R₀.obj j))
        (T := markedValues mW) (OperadicNerve.Fam.Hom.index (X := (R₀.obj j).1.fam) (Y := W.fam)
          (R₀.incl j).1) _ (isMultiOn_markedCocone mW (R₀.obj j) (R₀.incl j))
      obtain ⟨h, hh, ⟨eh⟩⟩ := (hFm'.comp g
        fun i => iff_of_true trivial ⟨i, (congrFun hg i).trans
          (congrFun (index_tupleIncl (e := memberCopies W) j) i), trivial⟩).of_iso
            (Functor.isoWhiskerRight eg F)
      have hu := hF (R.hom j) (isFusion_markedUnionRefinement hi hc j)
      obtain ⟨b, hb, ⟨eb⟩⟩ := hu.exists_comp_iso h (fun _ => some (0 : Fin 1)) (funext fun i => by
        obtain ⟨l, hl⟩ := (isFusion_markedUnionRefinement hi hc j).exists_index i
        exact ((hh i).2 trivial).trans ((congrArg (fun o => Option.bind o fun _ => some (0 : Fin 1))
          ((congrFun (V.index_val (R.hom j)) i).trans hl)).symm))
      exact ⟨PrOp.Fam.Hom.multi b, ⟨b, fun i => iff_of_true (congrFun hb i) trivial,
        ⟨Iso.refl _⟩⟩, ⟨Functor.isoWhiskerRight eb (Pi.eval _ (0 : Fin 1)) ≪≫ eh⟩⟩
    obtain ⟨S, hS, ⟨j₁⟩⟩ := R.exists_cocone (F := V.diskFunctor) (E := D.carrier)
      (fun j (B : (V.obj ((markedUnionReps hi hc).obj j)).total ⥤ D.carrier) =>
        IsMultiOn (fun _ => True) B)
      (fun j _ _ => bijective_markedUnionHom hF hi hc j) hcomp (fun _ _ _ h i => h.of_iso i) ψ hψ
    let r (K : {X : CoveredSurface.{w + 1} // IsMarkedDiscs X}) (c : K.1 ⟶ U) :=
      (markedUnionReps hi hc).toRep (discSingle K) (coveredSingle.map c)
    obtain ⟨G, hG, ⟨j₂⟩⟩ := exists_factor_markedMember mU hV S
      (isMultiOn_of_discSingle S fun K c => ((hS _).comp
        ((V.val (discSingle K) _).obj ⟨r K c⟩) fun i => iff_of_true trivial
          (index_val_of_incl hi hc (r K c)
            ((markedUnionReps hi hc).toRep_incl (discSingle K) (coveredSingle.map c))
              (index_coveredSingle_map c) i)).of_iso
        (S.cell (r K c) _ _
          ((markedUnionReps hi hc).toRep_incl (discSingle K) (coveredSingle.map c))).symm)
    let i₁ : (markedCocone mW).postcomp (T ⋙ G) ≅ (mU.lift.postcomp G).precomp Φ :=
      (postcompComp _ _ _).symm ≪≫ postcompMapIso e G ≪≫ (postcompPrecomp mU.lift Φ G).symm
    let i₂ := (R₀.restriction V.diskFunctor D.carrier).mapIso
      (coconeIso i₁ ≪≫ precompCoconeIso j₂ Φ) ≪≫ j₁
    obtain ⟨θ, -⟩ := (existsUnique_marked mW hV (hlin (isTested_id_iff.2 hG)) hFm'
      (V.pathCoconeIso ((R₀.restriction V.diskFunctor D.carrier).preimageIso
        (X := ((markedCocone mW).postcomp (T ⋙ G)).cocone)
        (Y := ((markedCocone mW).postcomp F).cocone) i₂))).exists
    exact ⟨G, isTested_id_iff.2 hG, ⟨θ⟩⟩

end FamPseudoOn

end FactorizationHomology.Bridge

end
