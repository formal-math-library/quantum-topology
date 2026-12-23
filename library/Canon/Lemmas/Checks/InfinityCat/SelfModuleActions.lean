/-
A symmetric monoidal infinity-category as a module over itself, and its actions from both sides.
-/
import Canon.InfinityCat.CommutativeModule
import Canon.Lemmas.FurtherTheory.MonoidalFunctorModule.RightAction
import Canon.Lemmas.InfinityCat.CoCartesianArrowsOver.Basic
import Canon.Lemmas.InfinityCat.CoherentNerveDiscrete
import Canon.Lemmas.InfinityCat.PullbackNaturalEquivalence

/-!
# A symmetric monoidal infinity-category as a module over itself, and its two actions

For a symmetric monoidal infinity-category `q` there are three forms of its action on itself: the
module `InfinityCat.selfModule q` over the commutative operad with a marked entry, and the actions
from the left and from the right of the monoidal infinity-category below `q`, with the marked entry
last and first.  Restricted along the cut functor, the module is the action from the left, and it is
equivalent to the action from the right, the order of the acting objects being reversed.  Both
comparisons respect the edges of `q` by which the objects are given.

## Main results

* `Checks.SelfModuleActions.isPullback_selfTensored`: the action of a base change on itself;
* `Checks.SelfModuleActions.exists_iso_selfTensored`: the action from the left;
* `Checks.SelfModuleActions.exists_isEquivalenceOver_rightSelfTensored`: the action from the right.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat MonoidalClosed

namespace Checks.SelfModuleActions

/-- A step of an interval, as a step of the interval with a marked last vertex. -/
def oldStep {X : DeltaN.{u} 1} (c : DeltaN.Cell X.shape) :
    DeltaN.Cell (DeltaN.addMarked.obj X).shape :=
  fun k => (c k).castSucc

/-- The last step of the interval with a marked last vertex. -/
def newStep (X : DeltaN.{u} 1) : DeltaN.Cell (DeltaN.addMarked.obj X).shape :=
  fun k => Fin.last (X.shape k).len

/-- The old steps keep their numbers. -/
theorem cellEquiv_oldStep {X : DeltaN.{u} 1} (c : DeltaN.Cell X.shape) :
    DeltaN.cellEquiv (DeltaN.addMarked.obj X).shape (oldStep c) =
      (DeltaN.cellEquiv X.shape c).castSucc :=
  Fin.ext ((DeltaN.cellEquiv_one _ _).trans (DeltaN.cellEquiv_one _ c).symm)

/-- The new step has the last number. -/
theorem cellEquiv_newStep (X : DeltaN.{u} 1) :
    DeltaN.cellEquiv (DeltaN.addMarked.obj X).shape (newStep X) =
      Fin.last (DeltaN.numCells X.shape) :=
  Fin.ext ((DeltaN.cellEquiv_one _ _).trans (Fin.prod_univ_one fun k => (X.shape k).len).symm)

/-- The marked point becomes the last one. -/
theorem keepMap_last {m n : ℕ} (g : Fin m → MarkedPos Unit n) :
    MarkedPos.keepMap g (Fin.last m) = some (Fin.last n) :=
  Fin.lastCases_last

/-- The ordinary points go where they went. -/
theorem keepMap_castSucc {m n : ℕ} (g : Fin m → MarkedPos Unit n) (j : Fin m) :
    MarkedPos.keepMap g j.castSucc = (g j).keep :=
  Fin.lastCases_castSucc _

/-- The cut functor on the intervals with a marked last vertex keeps the marked point. -/
theorem cut_map_addMarked {X Y : DeltaN.{u} 1} (f : X ⟶ Y) :
    (DeltaN.cut 1).map (DeltaN.addMarked.map f).op =
      MarkedFin.withMarked.map (MarkedFin.cut.map f.op) := by
  have h0 : ∀ v : Fin ((X.shape 0).len + 1), (DeltaN.addMarked.map f 0).toOrderHom v.castSucc =
      ((f 0).toOrderHom v).castSucc := fun v => SimplexCategory.addTop_map_apply_castSucc _ v
  have h1 : (DeltaN.addMarked.map f 0).toOrderHom (Fin.last _) = Fin.last _ :=
    SimplexCategory.addTop_map_apply_last _
  funext i
  change Fin (DeltaN.numCells Y.shape + 1) at i
  induction i using Fin.lastCases with
  | last =>
    refine Eq.trans ?_ (keepMap_last (MarkedFin.cut.map f.op)).symm
    rw [← cellEquiv_newStep]
    refine ((DeltaN.cut_map_eq_some_iff (DeltaN.addMarked.map f) (newStep Y) (newStep X)).2
      fun k => ?_).trans (congrArg some (cellEquiv_newStep X))
    obtain rfl : k = 0 := Subsingleton.elim _ _
    exact ⟨(h0 (Fin.last _)).le.trans (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last _)), h1.ge⟩
  | cast j =>
    obtain ⟨c, rfl⟩ := (DeltaN.cellEquiv Y.shape).surjective j
    refine Eq.trans ?_ (keepMap_castSucc (MarkedFin.cut.map f.op) _).symm
    change _ = (MarkedFin.cutPos f
      ((DeltaN.cellEquiv Y.shape).symm (DeltaN.cellEquiv Y.shape c))).keep
    rw [Equiv.symm_apply_apply, ← cellEquiv_oldStep, MarkedFin.cutPos]
    split
    next d hd =>
      refine ((DeltaN.cut_map_eq_some_iff (DeltaN.addMarked.map f) (oldStep c) (oldStep d)).2
        fun k => ?_).trans (congrArg some (cellEquiv_oldStep d))
      obtain rfl : k = 0 := Subsingleton.elim _ _
      obtain ⟨h₁, h₂⟩ := (DeltaN.cutCell_eq_some_iff f c d).1 hd 0
      exact ⟨(h0 _).le.trans (Fin.castSucc_le_castSucc_iff.2 h₁),
        (Fin.castSucc_le_castSucc_iff.2 h₂).trans (h0 _).ge⟩
    next hd =>
      split
      next h =>
        refine ((DeltaN.cut_map_eq_some_iff (DeltaN.addMarked.map f) (oldStep c) (newStep X)).2
          fun k => ?_).trans (congrArg some (cellEquiv_newStep X))
        obtain rfl : k = 0 := Subsingleton.elim _ _
        exact ⟨(h0 (Fin.last _)).le.trans (Fin.castSucc_le_castSucc_iff.2 h),
          (Fin.le_last _).trans h1.ge⟩
      next h =>
        refine (DeltaN.cut_map_eq_none_iff (DeltaN.addMarked.map f) (oldStep c)).2 fun d hd' => ?_
        have h₁ : (f 0).toOrderHom (d 0) ≤ (c 0).castSucc :=
          Fin.castSucc_le_castSucc_iff.1 ((h0 (d 0)).ge.trans (hd' 0).1)
        have h₂ := (MarkedFin.le_of_cutCell_eq_none f hd).resolve_right h
        exact absurd ((h₂.trans ((f 0).toOrderHom.monotone (Fin.zero_le _))).trans h₁)
          (not_le.2 Fin.castSucc_lt_succ)

/-- Leaving out the marked last vertex forgets the marked point. -/
theorem cut_map_skipMarked (X : DeltaN.{u} 1) :
    (DeltaN.cut 1).map (DeltaN.skipMarked.app X).op =
      MarkedFin.forgetMarked.app (MarkedFin.cut.obj (op X)) := by
  have h0 : ∀ v : Fin ((X.shape 0).len + 1), (DeltaN.skipMarked.app X 0).toOrderHom v =
      v.castSucc := fun v => Fin.succAbove_last_apply v
  funext i
  change Fin (DeltaN.numCells X.shape + 1) at i
  induction i using Fin.lastCases with
  | last =>
    refine Eq.trans ?_ (Fin.lastCases_last :
      MarkedPos.forgetKept (DeltaN.numCells X.shape) (Fin.last _) = none).symm
    rw [← cellEquiv_newStep]
    refine (DeltaN.cut_map_eq_none_iff (DeltaN.skipMarked.app X) (newStep X)).2 fun d hd => ?_
    have h := (hd 0).2.trans (h0 _).le
    exact absurd ((Fin.succ_last _).ge.trans h) (not_le.2 (Fin.castSucc_lt_last _))
  | cast j =>
    obtain ⟨c, rfl⟩ := (DeltaN.cellEquiv X.shape).surjective j
    refine Eq.trans ?_ (Fin.lastCases_castSucc _ :
      MarkedPos.forgetKept (DeltaN.numCells X.shape) (Fin.castSucc _) = some _).symm
    rw [← cellEquiv_oldStep]
    refine (DeltaN.cut_map_eq_some_iff (DeltaN.skipMarked.app X) (oldStep c) c).2 fun k => ?_
    obtain rfl : k = 0 := Subsingleton.elim _ _
    exact ⟨(h0 _).le, (Fin.succ_castSucc (c 0)).le.trans (h0 _).ge⟩

/-- Cutting the intervals and those with a marked last vertex gives the sets without and with the
marked point. -/
theorem transformationFunctor_skipMarked :
    transformationFunctor (NatTrans.op DeltaN.skipMarked.{u} : DeltaN.addMarked.op ⟶ 𝟭 _) ⋙
        DeltaN.cut.{u} 1 =
      (𝟭 (Fin 2)).prod MarkedFin.cut.{u} ⋙ transformationFunctor MarkedFin.forgetMarked.{u} := by
  have hc : ∀ {x y : (DeltaN.{u} 1)ᵒᵖ} (g : x ⟶ y), (DeltaN.cut 1).map g =
      MarkedFin.collapse.map (MarkedFin.cut.map g) := fun g =>
    (eq_of_heq (CategoryTheory.Functor.hcongr_hom MarkedFin.cut_collapse.{u} g)).symm
  refine CategoryTheory.Functor.hext ?_ ?_
  · rintro ⟨i, x⟩
    fin_cases i <;> rfl
  · rintro ⟨i, x⟩ ⟨j, y⟩ ⟨f, g⟩
    have hle : i ≤ j := leOfHom f
    match i, j with
    | 0, 0 =>
      refine heq_of_eq ?_
      change (DeltaN.cut 1).map (𝟙 _ ≫ DeltaN.addMarked.op.map g) =
        𝟙 _ ≫ MarkedFin.withMarked.map (MarkedFin.cut.map g)
      rw [Category.id_comp, Category.id_comp]
      exact cut_map_addMarked g.unop
    | 0, 1 =>
      refine heq_of_eq ?_
      change (DeltaN.cut 1).map ((DeltaN.skipMarked.app x.unop).op ≫ g) =
        MarkedFin.forgetMarked.app (MarkedFin.cut.obj x) ≫
          MarkedFin.collapse.map (MarkedFin.cut.map g)
      rw [Functor.map_comp, ← hc]
      exact congrArg (· ≫ _) (cut_map_skipMarked x.unop)
    | 1, 0 => exact absurd hle (by decide)
    | 1, 1 =>
      refine heq_of_eq ?_
      change (DeltaN.cut 1).map (𝟙 _ ≫ g) = 𝟙 _ ≫ MarkedFin.collapse.map (MarkedFin.cut.map g)
      rw [Category.id_comp, Category.id_comp, hc]

/-- The edge that forgets the marked last vertex is cut to the one that forgets the marked point. -/
theorem markedArrow_map_cut :
    NDelta.markedArrow.{u} ≫ (ihom (Δ[1] : SSet.{u})).map (NDelta.cut 1) =
      NMarked.cut ≫ NMarked.forgetMarkedArrow := by
  refine ((MonoidalClosed.curry_natural_right _ _).symm.trans ?_).trans
    (MonoidalClosed.curry_natural_left _ _)
  refine congrArg MonoidalClosed.curry ?_
  ext n ⟨t, σ⟩
  exact congrArg (fun T => ((SimplexCategory.toCat.map
    (stdSimplex.objEquiv t)).toFunctor.prod' σ) ⋙ T) transformationFunctor_skipMarked

variable {V C S : SSet.{u}} {q : V ⟶ S} {t : C ⟶ V} {p : C ⟶ NDelta.{u} 1} {c : NDelta.{u} 1 ⟶ S}

/-- The arrows of the action from the left, in the family of which `p` is a base change. -/
theorem range_le_coCartesianArrows (hq : IsCoCartesianFibration q) (sq : IsPullback t p q c) :
    Subcomplex.range ((selfTensored p).ι ≫ (ihom (Δ[1] : SSet.{u})).map t) ≤
      coCartesianArrows q :=
  range_le_fullSubcomplex _ fun x => by
    change IsCoCartesianEdge q (ihomEdge (((ihom (Δ[1] : SSet.{u})).map t).app _ _))
    rw [ihomEdge_ihomMap]
    exact (Straightening.isCoCartesianEdge_app_iff_of_isPullback hq sq _).2
      (selfTensored.isCoCartesianEdge_vertex x)

/-- **The action of a base change on itself** is the base change of the coCartesian arrows. -/
theorem isPullback_selfTensored (hq : IsCoCartesianFibration q) (sq : IsPullback t p q c) :
    IsPullback (Subcomplex.lift _ (range_le_coCartesianArrows hq sq)) (selfTensored.toBase p)
      ((coCartesianArrows q).ι ≫ (ihom (Δ[1] : SSet.{u})).map q)
      (NDelta.markedArrow ≫ (ihom (Δ[1] : SSet.{u})).map c) := by
  have hL := Subcomplex.lift_ι _ (range_le_coCartesianArrows hq sq)
  have sq' := sq.map (ihom (Δ[1] : SSet.{u}))
  refine IsPullback.mk' ?_ (fun Z a b h₁ h₂ => ?_) fun Z a b h => ?_
  · rw [reassoc_of% hL, ← Functor.map_comp, sq.w, Functor.map_comp, ← Category.assoc,
      selfTensored.ι_map, Category.assoc]
  · rw [← cancel_mono (selfTensored p).ι]
    refine sq'.hom_ext ?_ ?_
    · have := congrArg (· ≫ (coCartesianArrows q).ι) h₁
      simpa only [Category.assoc, hL] using this
    · simp only [Category.assoc, selfTensored.ι_map]
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₂).trans (Category.assoc _ _ _))
  · have hw : (a ≫ (coCartesianArrows q).ι) ≫ (ihom (Δ[1] : SSet.{u})).map q =
        (b ≫ NDelta.markedArrow) ≫ (ihom (Δ[1] : SSet.{u})).map c := by
      simpa only [Category.assoc] using h
    let l := sq'.lift _ _ hw
    have hl₁ : l ≫ (ihom (Δ[1] : SSet.{u})).map t = a ≫ (coCartesianArrows q).ι :=
      sq'.lift_fst _ _ hw
    have hl₂ : l ≫ (ihom (Δ[1] : SSet.{u})).map p = b ≫ NDelta.markedArrow := sq'.lift_snd _ _ hw
    have hb : l ≫ arrowEnd C 1 ≫ p = b := by
      rw [← map_arrowEnd, reassoc_of% hl₂, NDelta.markedArrow_arrowEnd_one, Category.comp_id]
    have hr : Subcomplex.range l ≤ selfTensored p :=
      selfTensored.range_le l (by rw [hl₂, hb]) fun z => by
        refine IsCoCartesianEdge.of_isPullback sq ?_
        rw [← ihomEdge_ihomMap, ← NatTrans.comp_app_apply, hl₁]
        exact (vertex_mem_fullSubcomplex_iff _).1 (a.app _ z).2
    refine ⟨Subcomplex.lift l hr, ?_, ?_⟩
    · rw [← cancel_mono (coCartesianArrows q).ι, Category.assoc, hL, ← Category.assoc,
        Subcomplex.lift_ι, hl₁]
    · rw [selfTensored.toBase, selfTensored.toOperad, Category.assoc, ← Category.assoc,
        Subcomplex.lift_ι, hb]

/-- The coCartesian arrows form a coCartesian fibration over the arrows of the base. -/
theorem isCoCartesianFibration_coCartesianArrows (hq : IsCoCartesianFibration q) :
    IsCoCartesianFibration ((coCartesianArrows q).ι ≫ (ihom (Δ[1] : SSet.{u})).map q) := by
  refine IsCoCartesianFibration.of_isPullback (S := (ihom (Δ[1] : SSet.{u})).obj S)
    (g := 𝟙 _) (t := inv (pullback.fst _ (𝟙 _))) ?_
    (coCartesianArrowsOver.isCoCartesianFibration_proj hq (g := 𝟙 _))
  refine IsPullback.of_horiz_isIso ⟨?_⟩
  rw [Category.comp_id, IsIso.inv_comp_eq, pullback.condition, Category.comp_id]

section Symmetric

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}}

/-- The restriction along the cut functor of `q` as a module over itself, as a base change of its
coCartesian arrows. -/
theorem isPullback_restriction (q : V ⟶ NFin.{u}) :
    IsPullback (pullback.fst (selfModule.toBase q) NMarked.cut ≫ pullback.fst _ _)
      (pullback.snd (selfModule.toBase q) NMarked.cut)
      ((coCartesianArrows q).ι ≫ (ihom (Δ[1] : SSet.{u})).map q)
      (NDelta.markedArrow ≫ (ihom (Δ[1] : SSet.{u})).map (NDelta.cut 1)) := by
  rw [markedArrow_map_cut]
  exact (IsPullback.of_hasPullback _ _).paste_horiz (IsPullback.of_hasPullback _ _)

/-- **The action from the left** of the monoidal infinity-category below `q` on itself is the module
`q` over itself, restricted along the cut functor. -/
theorem exists_iso_selfTensored (hq : IsCoCartesianFibration q) :
    ∃ e : (selfTensored (associativeMonoidal q) : SSet.{u}) ≅
        commutativeModuleRestriction (selfModule.toBase q),
      e.hom ≫ pullback.snd _ _ = selfTensored.toBase (associativeMonoidal q) ∧
        e.hom ≫ pullback.fst _ _ ≫ selfModule.arrow q =
          (selfTensored _).ι ≫ (ihom (Δ[1] : SSet.{u})).map (pullback.fst q (NDelta.cut 1)) := by
  have sq := isPullback_selfTensored hq (IsPullback.of_hasPullback q (NDelta.cut 1))
  refine ⟨sq.isoIsPullback _ _ (isPullback_restriction q), ?_, ?_⟩
  · exact IsPullback.isoIsPullback_hom_snd _ _ _ _
  · have := congrArg (· ≫ (coCartesianArrows q).ι)
      (IsPullback.isoIsPullback_hom_fst _ _ sq (isPullback_restriction q))
    simp only [Category.assoc, Subcomplex.lift_ι] at this
    exact this

/-- The steps of an interval in the reverse order. -/
def revStep {X : DeltaN.{u} 1} (c : DeltaN.Cell X.shape) : DeltaN.Cell X.shape :=
  fun k => (c k).rev

/-- The numbers of the steps in the reverse order. -/
theorem cellEquiv_revStep {X : DeltaN.{u} 1} (c : DeltaN.Cell X.shape) :
    DeltaN.cellEquiv X.shape (revStep c) = (DeltaN.cellEquiv X.shape c).rev := by
  have h : DeltaN.numCells X.shape = (X.shape 0).len := Fin.prod_univ_one fun k => (X.shape k).len
  refine Fin.ext ?_
  rw [Fin.val_rev, DeltaN.cellEquiv_one, DeltaN.cellEquiv_one, h]
  exact Fin.val_rev (c 0)

/-- A step of the source of a map covers a step of the target just when this is so in the reverse
orders. -/
theorem covers_rev_iff {m n : ℕ} (g : Fin (m + 1) → Fin (n + 1)) (c : Fin n) (d : Fin m) :
    (g d.castSucc.rev).rev ≤ c.castSucc ∧ c.succ ≤ (g d.succ.rev).rev ↔
      g d.rev.castSucc ≤ c.rev.castSucc ∧ c.rev.succ ≤ g d.rev.succ := by
  rw [Fin.rev_le_iff, Fin.le_rev_iff, Fin.rev_castSucc, Fin.rev_castSucc, Fin.rev_succ,
    Fin.rev_succ, and_comm]

/-- The same for the cut functor. -/
theorem cut_map_reverse_eq_some_iff {X Y : DeltaN.{u} 1} (f : X ⟶ Y) (c : DeltaN.Cell Y.shape)
    (d : DeltaN.Cell X.shape) :
    (DeltaN.cut 1).map ((DeltaN.reverse 1).map f).op (DeltaN.cellEquiv Y.shape c) =
        some (DeltaN.cellEquiv X.shape d) ↔
      (DeltaN.cut 1).map f.op (DeltaN.cellEquiv Y.shape (revStep c)) =
        some (DeltaN.cellEquiv X.shape (revStep d)) :=
  (DeltaN.cut_map_eq_some_iff ((DeltaN.reverse 1).map f) c d).trans
    ((forall_congr' fun k => covers_rev_iff (f k).toOrderHom (c k) (d k)).trans
      (DeltaN.cut_map_eq_some_iff f (revStep c) (revStep d)).symm)

/-- The cut of a reversed map takes the steps in the reverse order. -/
theorem cut_map_reverse {X Y : DeltaN.{u} 1} (f : X ⟶ Y) (i : Fin (DeltaN.numCells Y.shape)) :
    ((DeltaN.cut 1).map ((DeltaN.reverse 1).map f).op i).map Fin.rev =
      (DeltaN.cut 1).map f.op i.rev := by
  obtain ⟨c, rfl⟩ := (DeltaN.cellEquiv Y.shape).surjective i
  refine Option.ext fun j => ?_
  obtain ⟨j, rfl⟩ := Fin.rev_surjective j
  obtain ⟨d, rfl⟩ := (DeltaN.cellEquiv X.shape).surjective j
  refine ((Option.map_injective Fin.rev_injective).eq_iff (b := some _)).trans
    ((cut_map_reverse_eq_some_iff f c d).trans ?_)
  rw [cellEquiv_revStep, cellEquiv_revStep]
  exact Iff.rfl

/-- Reversing the order of the steps, as a natural isomorphism. -/
def reverseCut : (DeltaN.reverse.{u} 1).op ⋙ DeltaN.cut 1 ≅ DeltaN.cut 1 :=
  NatIso.ofComponents
    (fun X => ⟨fun i => some i.rev, fun i => some i.rev,
      funext fun i => congrArg some (Fin.rev_rev i), funext fun i => congrArg some (Fin.rev_rev i)⟩)
    fun {X Y} f => funext fun i => by
      refine Eq.trans ?_ (cut_map_reverse f.unop i)
      exact Option.map_eq_bind.symm

/-- Reversing the order of the steps is natural. -/
theorem areNaturallyEquivalent_reverse_cut :
    AreNaturallyEquivalent (NDelta.reverse.{u} 1 ≫ NDelta.cut 1) (NDelta.cut 1) :=
  CoherentNerve.areNaturallyEquivalent_nerveMap reverseCut

/-- The reverse of `q` over the opposite of the simplex category, as a base change of `q`. -/
theorem isPullback_reverse_associativeMonoidal (q : V ⟶ NFin.{u}) :
    IsPullback (pullback.fst q (NDelta.cut 1)) (reversedMonoidal (associativeMonoidal q)) q
      (NDelta.reverse 1 ≫ NDelta.cut 1) := by
  have := (InfinityCat.isPullback_reversedMonoidal
    (associativeMonoidal q)).paste_horiz (IsPullback.of_hasPullback q (NDelta.cut 1))
  rwa [Category.id_comp] at this

/-- **The action from the right** is equivalent to that restriction over the reversal of the orders,
which puts the marked entry last. -/
theorem exists_isEquivalenceOver_rightSelfTensored (hq : IsCoCartesianFibration q) :
    ∃ e : (rightSelfTensored (associativeMonoidal q) : SSet.{u}) ⟶
        commutativeModuleRestriction (selfModule.toBase q),
      IsEquivalenceOver (rightSelfTensored.toBase (associativeMonoidal q) ≫ NDelta.reverse 1)
          (pullback.snd _ _) e ∧
        AreNaturallyEquivalent (e ≫ pullback.fst _ _ ≫ selfModule.arrow q)
          ((rightSelfTensored _).ι ≫
            (ihom (Δ[1] : SSet.{u})).map (pullback.fst q (NDelta.cut 1))) := by
  have hr := isPullback_selfTensored hq (isPullback_reverse_associativeMonoidal q)
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : Quasicategory (NDelta.{u} 1) := inferInstanceAs (Quasicategory (nerve _))
  obtain ⟨e, he, he'⟩ :=
    (isCoCartesianFibration_coCartesianArrows hq).exists_isEquivalenceOver_of_areNaturallyEquivalent
      ((areNaturallyEquivalent_reverse_cut.ihom_map (Δ[1] : SSet.{u})).comp_left _) hr
      (isPullback_restriction q)
  have he'' := he'.comp_right (coCartesianArrows q).ι
  rw [Subcomplex.lift_ι, Category.assoc, Category.assoc] at he''
  have key : ∀ S : ((ihom (Δ[1] : SSet.{u})).obj (pullback q (NDelta.cut 1))).Subcomplex,
      S = selfTensored (reversedMonoidal (associativeMonoidal q)) →
      ∃ e : (S : SSet.{u}) ⟶ commutativeModuleRestriction (selfModule.toBase q),
        IsEquivalenceOver (((S.ι ≫ arrowEnd _ 1) ≫ associativeMonoidal q) ≫ NDelta.reverse 1)
            (pullback.snd _ _) e ∧
          AreNaturallyEquivalent (e ≫ pullback.fst _ _ ≫ selfModule.arrow q)
            (S.ι ≫ (ihom (Δ[1] : SSet.{u})).map (pullback.fst q (NDelta.cut 1))) := by
    rintro _ rfl
    exact ⟨e, he, he''⟩
  exact key _ (FurtherTheory.ModuleReversal.rightSelfTensored_eq_selfTensored _)

end Symmetric

end Checks.SelfModuleActions
