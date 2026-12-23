import Canon.Bridge.Proofs.InfinityCat.LinearTransform.LeftTensored
import Canon.DerivedGeometry.SurfaceTFT.Proofs.FoldBar.BarClassifying
import Canon.DerivedGeometry.SurfaceTFT.Proofs.FoldBar.RightSegal
import Canon.DerivedGeometry.SurfaceTFT.Proofs.FoldBar.StrictModel

/-!
# The two ends of the bar construction at `[0]`

Over `[0]` the map from the sheaves on the tuples `(A, S, …, S, B)` to the two-sided bar
construction is, at its two ends, the restriction to the first and to the last entry followed by
the equivalences with the underlying infinity-categories of sheaves on `A` and on `B`.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Theorem 4.7.

## Main results

* `InfinityCat.rightModuleOfFunctor.isCategoricalEquivalence_fibreSource_zero`
* `FieldTheoryResults.SurfaceTFT.exists_barEnds`
-/

universe u

open CategoryTheory Limits Simplicial Opposite InfinityCat InfinityCat.PointedTuple
open MonoidalCategory CartesianMonoidalCategory
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp
open DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.SurfaceTFT

noncomputable section

namespace InfinityCat.rightModuleOfFunctor

variable {A B : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {q : B ⟶ NDelta.{u} 1} {f : A ⟶ B}

/-- On the fibre over `[0]` the marked source is an equivalence with the underlying
infinity-category. -/
theorem isCategoricalEquivalence_fibreSource_zero (hp : IsDeltaMonoidal 1 p)
    (hq : IsDeltaMonoidal 1 q) (hf : IsMonoidalFunctor p q f) :
    IsCategoricalEquivalence_o
      (fibreSource hf.1 0 : (tensoredUnderlying p (toAlgebra q f) : SSet.{u}) ⟶
        fibre q (NDelta.corolla 1)) := by
  have hA := hp.isCoCartesianFibration
  have hB := hq.isCoCartesianFibration
  have := hA.1
  have := hB.1
  have := (hf.isCoCartesianFibration_rightModule hA hB).1
  have := fun t => quasicategory_fibre p t
  have := fun t => quasicategory_fibre q t
  have := fun t => quasicategory_fibre (toAlgebra q f ≫ p) t
  have hid : IsAssociatedFunctor q
      (NDelta.edgeOfHom.{u} (SimplexCategory.mkOfSucc (0 : Fin (0 + 1))))
      (𝟙 (fibre q (NDelta.corolla 1) : SSet.{u})) := by
    have e : (NDelta.edgeOfHom.{u} (SimplexCategory.mkOfSucc (0 : Fin (0 + 1)))) =
        Edge.id (NDelta.corolla.{u} 1) := by
      refine (congrArg NDelta.edgeOfHom (?_ : _ = 𝟙 ⦋1⦌)).trans ?_
      · ext i : 3
        fin_cases i <;> rfl
      · exact nerve.edgeMk_id _
    rw [e]
    exact isAssociatedFunctor_id hB _
  have h0 := isCategoricalEquivalence_fibreSource hA hq hf 0 hid
  have := quasicategory_tensor (X := (fibre p (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}))
    (Y := (fibre q (NDelta.corolla 1) : SSet.{u}))
  have h₁ := h0.comp (hp.isCategoricalEquivalence_snd_pt_zero _)
  erw [lift_snd, Category.comp_id] at h₁
  exact h₁

end InfinityCat.rightModuleOfFunctor

namespace FieldTheoryResults.SurfaceTFT

variable {k : Type u} [CommRing k] {S : Prestack k} (hS : IsPerfectQC S)
  {A B P : PerfectOver S} (φA : P ⟶ A) (φB : P ⟶ B)

/-- A map out of the first tuple of the bar construction that keeps one end alone, with its
entry, is the restriction to that end. -/
theorem barHom_origin {Y : PerfectOver S} (p : Fin 2)
    (e : (barSource hS φA φB (intervalObj.{u} 0)).obj (endCell (intervalObj.{u} 0) p) = Y)
    {c : PointedTuple (PerfectOver S)} (hc : c = singleTuple Y)
    (m : barSource hS φA φB (intervalObj.{u} 0) ⟶ c)
    (hne : ∀ q, m.index (endCell (intervalObj.{u} 0) q) ≠ none ↔ q = p)
    (hm : ∀ j h, ∃ e', m.map (endCell (intervalObj.{u} 0) p) j h = eqToHom e') :
    m = (barSource hS φA φB (intervalObj.{u} 0)).inert (endCell (intervalObj.{u} 0) p) ≫
        eqToHom (congrArg singleTuple e) ≫ eqToHom hc.symm := by
  subst hc e
  refine Eq.trans ?_ ((Category.comp_id _).symm.trans (congrArg (_ ≫ ·) (Category.comp_id _).symm))
  refine Hom.ext' (funext fun i => ?_) fun i j h h' => ?_
  · have hi : ∃ q, i = endCell (intervalObj.{u} 0) q := by
      obtain ⟨c, rfl⟩ := (DeltaN.barNum (intervalObj.{u} 0).unop).surjective i
      match c with
      | ⟨0, _⟩ => exact ⟨0, rfl⟩
      | ⟨1, _⟩ => exact ⟨1, rfl⟩
    obtain ⟨q, rfl⟩ := hi
    by_cases hq : q = p
    · subst hq
      obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 ((hne q).2 rfl)
      refine (hj.trans (congrArg some (Subsingleton.elim (α := Fin 1) j 0))).trans ?_
      exact (if_pos rfl).symm
    · have h₂ : endCell (intervalObj.{u} 0) q ≠ endCell (intervalObj.{u} 0) p := by
        fin_cases q <;> fin_cases p <;>
          first
            | exact absurd rfl hq
            | exact endCell_zero_ne_one _
            | exact (endCell_zero_ne_one _).symm
      exact (not_not.1 fun h => hq ((hne q).1 h)).trans (if_neg h₂).symm
  · have hip : i = endCell (intervalObj.{u} 0) p := by
      by_contra hi
      exact Option.some_ne_none _ (h'.symm.trans (if_neg hi))
    subst hip
    obtain ⟨e', he'⟩ := hm j h
    exact he'

/-- The map to the tuples of `A` at `[0]` is the restriction to the first entry. -/
theorem mA_origin :
    mA hS φA φB (intervalObj.{u} 0) =
      (barSource hS φA φB (intervalObj.{u} 0)).inert (endCell (intervalObj.{u} 0) 0) ≫
        eqToHom (congrArg singleTuple (barSource_obj_zero hS φA φB _)) ≫ eqToHom (by rfl) := by
  refine barHom_origin hS φA φB 0 (barSource_obj_zero hS φA φB _) (by rfl) _ (fun q => ?_)
    fun j h => ?_
  · change firstCells _ (endCell (intervalObj.{u} 0) q) ≠ none ↔ q = 0
    fin_cases q
    · refine iff_of_true (fun h => ?_) rfl
      have h₁ := (firstStep_eq_some_iff.{u} 0 (endCell (intervalObj.{u} 0) 0)
        (DeltaN.cellEquiv (fun _ : Fin 1 => ⦋1⦌) fun _ => (0 : Fin 1))).2 rfl
      exact Option.some_ne_none _ (h₁.symm.trans (congrArg (Option.bind · _) h))
    · exact iff_of_false (fun h => h (firstCells_endCell_one _)) (by decide)
  · exact ⟨_, (barHom_map_zero hS φA φB (firstCells _) (fun _ => 𝟙 A)
      (fun h => absurd (firstCells_endCell_one _) h) j h).trans (Category.id_comp _)⟩

/-- The map to the tuples of `B` at `[0]` is the restriction to the last entry. -/
theorem mB_origin :
    mB hS φA φB (intervalObj.{u} 0) =
      (barSource hS φA φB (intervalObj.{u} 0)).inert (endCell (intervalObj.{u} 0) 1) ≫
        eqToHom (congrArg singleTuple (barSource_obj_one hS φA φB _)) ≫ eqToHom (by rfl) := by
  refine barHom_origin hS φA φB 1 (barSource_obj_one hS φA φB _) (by rfl) _ (fun q => ?_)
    fun j h => ?_
  · change lastCells _ (endCell (intervalObj.{u} 0) q) ≠ none ↔ q = 1
    fin_cases q
    · exact iff_of_false (fun h => h (lastCells_endCell_zero _)) (by decide)
    · refine iff_of_true (fun h => ?_) rfl
      have h₁ := (lastStep_eq_some_iff.{u} 0 (endCell (intervalObj.{u} 0) 1)
        (DeltaN.cellEquiv (fun _ : Fin 1 => ⦋1⦌) fun _ => (0 : Fin 1))).2 rfl
      exact Option.some_ne_none _ (h₁.symm.trans (congrArg (Option.bind · _) h))
  · exact ⟨_, (barHom_map_one hS φA φB (lastCells _)
      (fun h => absurd (lastCells_endCell_zero _) h) (fun _ => 𝟙 B) j h).trans
        (Category.id_comp _)⟩

/-- The first end of the value at `[0]`, at the marked source. -/
theorem barValue_origin_first
    (hf : qcMonoidalPullback (toBasePoint hS A) ≫
        associativeMonoidal (qcProj ((PerfectOver.forget S).obj A)) =
      associativeMonoidal (qcProj ((PerfectOver.forget S).obj (basePoint hS)))) :
    barValue hS φA φB (intervalObj.{u} 0) ≫
        fibreMap (pullback.fst _ _) rfl (NDelta.pt fun _ => ⦋0⦌) ≫
          rightModuleOfFunctor.fibreSource hf 0 =
      (sheaves S).map (mA hS φA φB (intervalObj.{u} 0)) ≫
        deltaValue A (DeltaN.addMarkedFirst.op.obj (intervalObj.{u} 0)) := by
  refine (cancel_mono (fibre _ _).ι).1 ?_
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (deltaValue_ι A _))).symm
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (fibreMapTo_ι _ _ _)).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (Straightening.fibreMap_ι _ _ _)).trans
        (Category.assoc _ _ _)))))).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (Subcomplex.lift_ι _ _)).trans
    ((Category.assoc _ _ _).trans ?_))
  have e : barAction hS φA φB (intervalObj.{u} 0) ≫ pullback.fst _ _ ≫
        rightModuleOfFunctor.source _ _ =
      (sheaves S).map (mA hS φA φB (intervalObj.{u} 0)) ▷ _ ≫
        deltaSheaves A _ ◁ nerveMap (Under.post DeltaN.addMarkedFirst.op) ≫ deltaAction A _ := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (pullback.lift_fst _ _ _)).trans ?_)
    refine (pullback.lift_snd_assoc _ _ _ _).trans ?_
    refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
    refine (Category.assoc _ _ _).symm.trans ?_
    exact (congrArg (· ≫ arrowEnd _ 0) (Subcomplex.lift_ι _ _)).trans (alongEdge_arrowEnd_zero _)
  exact (congrArg (_ ≫ ·) e).trans
    ((lift_const_sheaves_map _ _ _).trans (congrArg (_ ≫ ·) (lift_idVertex_post _ _ _)))

/-- The last end of the value at `[0]`, at the marked source. -/
theorem barValue_origin_last
    (hf : qcMonoidalPullback (toBasePoint hS B) ≫
        associativeMonoidal (qcProj ((PerfectOver.forget S).obj B)) =
      associativeMonoidal (qcProj ((PerfectOver.forget S).obj (basePoint hS)))) :
    barValue hS φA φB (intervalObj.{u} 0) ≫
        fibreMap (pullback.snd _ _) (pullback.condition_assoc _).symm (NDelta.pt fun _ => ⦋0⦌) ≫
          leftModuleOfFunctor.fibreSource hf 0 =
      (sheaves S).map (mB hS φA φB (intervalObj.{u} 0)) ≫
        deltaValue B (DeltaN.addMarked.op.obj (intervalObj.{u} 0)) := by
  refine (cancel_mono (fibre _ _).ι).1 ?_
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (deltaValue_ι B _))).symm
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (fibreMapTo_ι _ _ _)).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (Straightening.fibreMap_ι _ _ _)).trans
        (Category.assoc _ _ _)))))).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (Subcomplex.lift_ι _ _)).trans
    ((Category.assoc _ _ _).trans ?_))
  have e : barAction hS φA φB (intervalObj.{u} 0) ≫ pullback.snd _ _ ≫
        leftModuleOfFunctor.source _ _ =
      (sheaves S).map (mB hS φA φB (intervalObj.{u} 0)) ▷ _ ≫
        deltaSheaves B _ ◁ nerveMap (Under.post DeltaN.addMarked.op) ≫ deltaAction B _ := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (pullback.lift_snd _ _ _)).trans ?_)
    refine (pullback.lift_snd_assoc _ _ _ _).trans ?_
    refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
    refine (Category.assoc _ _ _).symm.trans ?_
    exact (congrArg (· ≫ arrowEnd _ 0) (Subcomplex.lift_ι _ _)).trans (alongEdge_arrowEnd_zero _)
  exact (congrArg (_ ≫ ·) e).trans
    ((lift_const_sheaves_map _ _ _).trans (congrArg (_ ≫ ·) (lift_idVertex_post _ _ _)))

/-- A map followed by a functor that is an equivalence is recovered by a weak inverse. -/
theorem exists_comp_inverse {X Y Z : SSet.{u + 1}} {m : X ⟶ Y} {F : Y ⟶ Z}
    (hF : InfinityCat.IsEquivalence F) :
    ∃ G : Z ⟶ Y, InfinityCat.IsEquivalence G ∧ AreNaturallyEquivalent m ((m ≫ F) ≫ G) := by
  obtain ⟨hY, hZ, G, h₁, h₂⟩ := hF
  exact ⟨G, ⟨hZ, hY, F, h₂.symm, h₁.symm⟩,
    Eq.subst (motive := fun n => AreNaturallyEquivalent n _) (Category.comp_id m)
      (Eq.subst (motive := fun n => AreNaturallyEquivalent _ n) (Category.assoc _ _ _).symm
        (h₁.comp_left m))⟩

/-- The first end at `[0]` is the restriction to the first entry. -/
theorem exists_firstEnd :
    ∃ a : (sheaves S).obj (singleTuple (((barTuples hS φA φB).obj barOrigin).obj
        (firstPosition hS φA φB barOrigin))) ⟶ (tensoredUnderlying
          (associativeMonoidal (qcProj ((PerfectOver.forget S).obj (basePoint hS))))
          (rightModuleOfFunctor.toAlgebra
            (associativeMonoidal (qcProj ((PerfectOver.forget S).obj A)))
            (qcMonoidalPullback (toBasePoint hS A))) : SSet.{u + 1}),
      InfinityCat.IsEquivalence a ∧
      AreNaturallyEquivalent
        (barValue hS φA φB (intervalObj.{u} 0) ≫
          InfinityCat.fibreMap (pullback.fst _ _) rfl (NDelta.pt fun _ => ⦋0⦌))
        ((sheaves S).map (((barTuples hS φA φB).obj barOrigin).inert
            (firstPosition hS φA φB barOrigin)) ≫ a) := by
  have hd := isDeltaMonoidal_qc (k := k)
  have hm := isMonoidalFunctor_qcMonoidalPullback
    (isCoCartesianFamily_simplicialModuleFamilyProj k) (toBasePoint hS A)
  have hq : IsDeltaMonoidal 1 (associativeMonoidal (qcProj ((PerfectOver.forget S).obj A))) := hd _
  have := quasicategory_nDelta_one.{u + 1}
  have := hq.isCoCartesianFibration.1
  have := (hm.isCoCartesianFibration_rightModule (hd _).isCoCartesianFibration
    hq.isCoCartesianFibration).1
  have := quasicategory_fibre (rightModuleOfFunctor.toAlgebra
    (associativeMonoidal (qcProj ((PerfectOver.forget S).obj A)))
    (qcMonoidalPullback (toBasePoint hS A)) ≫
      associativeMonoidal (qcProj ((PerfectOver.forget S).obj (basePoint hS))))
    (NDelta.pt fun _ => ⦋0⦌)
  have := quasicategory_fibre (associativeMonoidal (qcProj ((PerfectOver.forget S).obj A)))
    (NDelta.corolla.{u + 1} 1)
  obtain ⟨G, hG, h⟩ := exists_comp_inverse (m := barValue hS φA φB (intervalObj.{u} 0) ≫
      InfinityCat.fibreMap (pullback.fst _ _) rfl (NDelta.pt fun _ => ⦋0⦌))
    ((isEquivalence_iff_isCategoricalEquivalence _).2
      (rightModuleOfFunctor.isCategoricalEquivalence_fibreSource_zero (hd _) hq hm))
  let e : singleTuple (((barTuples hS φA φB).obj barOrigin).obj
      (firstPosition hS φA φB barOrigin)) = (constantAt A).obj ((DeltaN.cut 1).obj
        (DeltaN.addMarkedFirst.op.obj (intervalObj.{u} 0))) :=
    (congrArg singleTuple (barSource_obj_zero hS φA φB (intervalObj.{u} 0))).trans rfl
  let a₀ := (sheaves S).map (eqToHom e)
  have ha₀ : InfinityCat.IsEquivalence a₀ := by
    have := quasicategory_sheaves (S := S) (singleTuple (((barTuples hS φA φB).obj
      barOrigin).obj (firstPosition hS φA φB barOrigin)))
    have : IsIso a₀ := inferInstanceAs (IsIso ((sheaves S).map (eqToIso e).hom))
    exact isEquivalence_of_isIso a₀
  refine ⟨a₀ ≫ deltaValue A _ ≫ G, ha₀.comp ((isEquivalence_deltaValue A _).comp hG), ?_⟩
  refine Eq.subst (motive := fun m => AreNaturallyEquivalent _ m) ?_ h
  refine (congrArg (· ≫ G) ((Category.assoc _ _ _).trans
    (barValue_origin_first hS φA φB hm.1))).trans ?_
  refine (congrArg (fun z => ((sheaves S).map z ≫ _) ≫ G)
    ((mA_origin hS φA φB).trans (congrArg (_ ≫ ·) (eqToHom_trans _ _)))).trans ?_
  exact (congrArg (fun z => (z ≫ _) ≫ G) ((sheaves S).map_comp _ _)).trans
    ((congrArg (· ≫ G) (Category.assoc _ _ _)).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))))

/-- The last end at `[0]` is the restriction to the last entry. -/
theorem exists_lastEnd :
    ∃ a : (sheaves S).obj (singleTuple (((barTuples hS φA φB).obj barOrigin).obj
        (lastPosition hS φA φB barOrigin))) ⟶ (tensoredUnderlying
          (associativeMonoidal (qcProj ((PerfectOver.forget S).obj (basePoint hS))))
          (leftModuleOfFunctor.toAlgebra
            (associativeMonoidal (qcProj ((PerfectOver.forget S).obj B)))
            (qcMonoidalPullback (toBasePoint hS B))) : SSet.{u + 1}),
      InfinityCat.IsEquivalence a ∧
      AreNaturallyEquivalent
        (barValue hS φA φB (intervalObj.{u} 0) ≫
          InfinityCat.fibreMap (pullback.snd _ _) (pullback.condition_assoc _).symm
            (NDelta.pt fun _ => ⦋0⦌))
        ((sheaves S).map (((barTuples hS φA φB).obj barOrigin).inert
            (lastPosition hS φA φB barOrigin)) ≫ a) := by
  have hd := isDeltaMonoidal_qc (k := k)
  have hm := isMonoidalFunctor_qcMonoidalPullback
    (isCoCartesianFamily_simplicialModuleFamilyProj k) (toBasePoint hS B)
  have hq : IsDeltaMonoidal 1 (associativeMonoidal (qcProj ((PerfectOver.forget S).obj B))) := hd _
  have := quasicategory_nDelta_one.{u + 1}
  have := hq.isCoCartesianFibration.1
  have := (hm.isCoCartesianFibration_module (hd _).isCoCartesianFibration
    hq.isCoCartesianFibration).1
  have := quasicategory_fibre (leftModuleOfFunctor.toAlgebra
    (associativeMonoidal (qcProj ((PerfectOver.forget S).obj B)))
    (qcMonoidalPullback (toBasePoint hS B)) ≫
      associativeMonoidal (qcProj ((PerfectOver.forget S).obj (basePoint hS))))
    (NDelta.pt fun _ => ⦋0⦌)
  have := quasicategory_fibre (associativeMonoidal (qcProj ((PerfectOver.forget S).obj B)))
    (NDelta.corolla.{u + 1} 1)
  obtain ⟨G, hG, h⟩ := exists_comp_inverse (m := barValue hS φA φB (intervalObj.{u} 0) ≫
      InfinityCat.fibreMap (pullback.snd _ _) (pullback.condition_assoc _).symm
            (NDelta.pt fun _ => ⦋0⦌))
    ((isEquivalence_iff_isCategoricalEquivalence _).2
      (leftModuleOfFunctor.isCategoricalEquivalence_fibreSource_zero (hd _) hq hm))
  let e : singleTuple (((barTuples hS φA φB).obj barOrigin).obj
      (lastPosition hS φA φB barOrigin)) = (constantAt B).obj ((DeltaN.cut 1).obj
        (DeltaN.addMarked.op.obj (intervalObj.{u} 0))) :=
    (congrArg singleTuple (barSource_obj_one hS φA φB (intervalObj.{u} 0))).trans rfl
  let a₀ := (sheaves S).map (eqToHom e)
  have ha₀ : InfinityCat.IsEquivalence a₀ := by
    have := quasicategory_sheaves (S := S) (singleTuple (((barTuples hS φA φB).obj
      barOrigin).obj (lastPosition hS φA φB barOrigin)))
    have : IsIso a₀ := inferInstanceAs (IsIso ((sheaves S).map (eqToIso e).hom))
    exact isEquivalence_of_isIso a₀
  refine ⟨a₀ ≫ deltaValue B _ ≫ G, ha₀.comp ((isEquivalence_deltaValue B _).comp hG), ?_⟩
  refine Eq.subst (motive := fun m => AreNaturallyEquivalent _ m) ?_ h
  refine (congrArg (· ≫ G) ((Category.assoc _ _ _).trans
    (barValue_origin_last hS φA φB hm.1))).trans ?_
  refine (congrArg (fun z => ((sheaves S).map z ≫ _) ≫ G)
    ((mB_origin hS φA φB).trans (congrArg (_ ≫ ·) (eqToHom_trans _ _)))).trans ?_
  exact (congrArg (fun z => (z ≫ _) ≫ G) ((sheaves S).map_comp _ _)).trans
    ((congrArg (· ≫ G) (Category.assoc _ _ _)).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))))

section Tuples

variable {K : Join (DeltaN.{u + 1} 1)ᵒᵖ (Fin 1) ⥤ PointedTuple (PerfectOver S)} {Z : SSet.{u + 1}}
  {q : Z ⟶ (nerve (DeltaN.{u + 1} 1)ᵒᵖ : SSet.{u + 1})}
  {τ : ∀ X, (sheaves S).obj ((Join.inclLeft _ (Fin 1) ⋙ K).obj X) ⊗ nerve (Under X) ⟶ Z}
  (hτq : ∀ X, τ X ≫ q = snd _ _ ≫ nerveMap (Under.forget X))
  (hτ : ∀ {X Y : (DeltaN.{u + 1} 1)ᵒᵖ} (f : X ⟶ Y),
    (sheaves S).map ((Join.inclLeft _ (Fin 1) ⋙ K).map f) ▷ _ ≫ τ Y =
      (sheaves S).obj ((Join.inclLeft _ (Fin 1) ⋙ K).obj X) ◁ nerveMap (Under.map f) ≫ τ X)

/-- Over an object the map of the transports is the action at the identity. -/
theorem areNaturallyEquivalent_valuesTransports [InnerFibration q] (X : (DeltaN.{u + 1} 1)ᵒᵖ)
    (hf : (valuesTransports hτq hτ).toFibration ≫ q =
      catElements.proj (strictDiagram (Join.inclLeft _ (Fin 1) ⋙ tuplesValues K)))
    (m : (sheaves S).obj ((Join.inclLeft _ (Fin 1) ⋙ K).obj X) ⟶
      (fibre q (nerveEquiv.symm X : (nerve (DeltaN.{u + 1} 1)ᵒᵖ : SSet.{u + 1}) _⦋0⦌) :
        SSet.{u + 1}))
    (hm : m ≫ (fibre _ _).ι = lift (𝟙 _) (SSet.const (idVertex X)) ≫ τ X) :
    AreNaturallyEquivalent
      (elements.fibreInclusion CatObj.forget
          (strictDiagram (Join.inclLeft _ (Fin 1) ⋙ tuplesValues K))
          (nerveEquiv.symm X : (nerve (DeltaN.{u + 1} 1)ᵒᵖ : SSet.{u + 1}) _⦋0⦌) ≫
        InfinityCat.fibreMap (valuesTransports hτq hτ).toFibration hf _) m := by
  have := quasicategory_nDelta_one.{u + 1}
  have : Quasicategory (fibre q
      (nerveEquiv.symm X : (nerve (DeltaN.{u + 1} 1)ᵒᵖ : SSet.{u + 1}) _⦋0⦌) : SSet.{u + 1}) :=
    quasicategory_fibre _ _
  refine AreNaturallyEquivalent.symm (areNaturallyEquivalent_of_fibre (q := q) ?_)
  refine Eq.subst (motive := fun m => AreNaturallyEquivalentOver _ m _) ?_
    (Eq.subst (motive := fun m => AreNaturallyEquivalentOver _ _ m) ?_
      ((valuesTransports hτq hτ).areNaturallyEquivalentOver_inclusion_toFibration _))
  · exact (vertexMap_valuesTransports hτq hτ X).trans hm.symm
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (Straightening.fibreMap_ι _ _ _).symm).trans (Category.assoc _ _ _).symm)

end Tuples

section Ends

variable {K : Join (DeltaN.{u + 2} 1)ᵒᵖ (Fin 1) ⥤ PointedTuple (PerfectOver S)}
  {Z : SSet.{u + 1}} {q : Z ⟶ (nerve (DeltaN.{u + 1} 1)ᵒᵖ : SSet.{u + 1})}
  {τ : ∀ X, (sheaves S).obj ((Join.inclLeft _ (Fin 1) ⋙
    Join.mapPair (DeltaN.changeUniverse 1) (𝟭 (Fin 1)) ⋙ K).obj X) ⊗ nerve (Under X) ⟶ Z}
  (hτq : ∀ X, τ X ≫ q = snd _ _ ≫ nerveMap (Under.forget X))
  (hτ : ∀ {X Y : (DeltaN.{u + 1} 1)ᵒᵖ} (f : X ⟶ Y),
    (sheaves S).map ((Join.inclLeft _ (Fin 1) ⋙
      Join.mapPair (DeltaN.changeUniverse 1) (𝟭 (Fin 1)) ⋙ K).map f) ▷ _ ≫ τ Y =
      (sheaves S).obj ((Join.inclLeft _ (Fin 1) ⋙
        Join.mapPair (DeltaN.changeUniverse 1) (𝟭 (Fin 1)) ⋙ K).obj X) ◁ nerveMap (Under.map f) ≫
          τ X)

/-- **At `[0]` the composites with two maps** are restrictions to two entries followed by
equivalences if those of the action at the identity are. -/
theorem exists_valuesEnds [InnerFibration q]
    {f : catElements (strictDiagram (Join.inclLeft _ (Fin 1) ⋙
      tuplesValues (Join.mapPair (DeltaN.changeUniverse 1) (𝟭 (Fin 1)) ⋙ K))) ⟶ Z}
    (he : f = (valuesTransports hτq hτ).toFibration)
    (hf : f ≫ q = catElements.proj (strictDiagram (Join.inclLeft _ (Fin 1) ⋙
      tuplesValues (Join.mapPair (DeltaN.changeUniverse 1) (𝟭 (Fin 1)) ⋙ K))))
    {W₁ W₂ : SSet.{u + 1}}
    {E₁ : (fibre q (NDelta.pt fun _ => ⦋0⦌) : SSet.{u + 1}) ⟶ W₁}
    {E₂ : (fibre q (NDelta.pt fun _ => ⦋0⦌) : SSet.{u + 1}) ⟶ W₂}
    {m : (sheaves S).obj ((Join.inclLeft _ (Fin 1) ⋙
        Join.mapPair (DeltaN.changeUniverse 1) (𝟭 (Fin 1)) ⋙ K).obj (intervalObj.{u} 0)) ⟶
      (fibre q (NDelta.pt fun _ => ⦋0⦌) : SSet.{u + 1})}
    (hm : m ≫ (fibre _ _).ι =
      lift (𝟙 _) (SSet.const (idVertex (intervalObj.{u} 0))) ≫ τ (intervalObj.{u} 0))
    {i j : Fin ((Join.inclLeft _ (Fin 1) ⋙ K).obj barOrigin).index.card}
    (hx : ∃ a : (sheaves S).obj
        (singleTuple (((Join.inclLeft _ (Fin 1) ⋙ K).obj barOrigin).obj i)) ⟶ W₁,
      InfinityCat.IsEquivalence a ∧ AreNaturallyEquivalent (m ≫ E₁)
        ((sheaves S).map (((Join.inclLeft _ (Fin 1) ⋙ K).obj barOrigin).inert i) ≫ a))
    (hy : ∃ b : (sheaves S).obj
        (singleTuple (((Join.inclLeft _ (Fin 1) ⋙ K).obj barOrigin).obj j)) ⟶ W₂,
      InfinityCat.IsEquivalence b ∧ AreNaturallyEquivalent (m ≫ E₂)
        ((sheaves S).map (((Join.inclLeft _ (Fin 1) ⋙ K).obj barOrigin).inert j) ≫ b)) :
    ∃ (a : (sheaves S).obj
        (singleTuple (((Join.inclLeft _ (Fin 1) ⋙ K).obj barOrigin).obj i)) ⟶ W₁)
      (b : (sheaves S).obj
        (singleTuple (((Join.inclLeft _ (Fin 1) ⋙ K).obj barOrigin).obj j)) ⟶ W₂),
      InfinityCat.IsEquivalence a ∧ InfinityCat.IsEquivalence b ∧
      AreNaturallyEquivalent
        (elements.fibreInclusion CatObj.forget (strictDiagram (Join.inclLeft _ (Fin 1) ⋙
            Join.mapPair (DeltaN.changeUniverse 1) (𝟭 (Fin 1)) ⋙ K ⋙
            SpanDescent.catObjFunctor (sheaves S) quasicategory_sheaves))
            (NDelta.pt fun _ => ⦋0⦌) ≫
          InfinityCat.fibreMap f hf _ ≫ lift E₁ E₂)
        (lift ((sheaves S).map (((Join.inclLeft _ (Fin 1) ⋙ K).obj barOrigin).inert i) ≫ a)
          ((sheaves S).map (((Join.inclLeft _ (Fin 1) ⋙ K).obj barOrigin).inert j) ≫ b)) := by
  subst he
  obtain ⟨a, ha, hA⟩ := hx
  obtain ⟨b, hb, hB⟩ := hy
  have := ha.2.1
  have := hb.2.1
  refine ⟨a, b, ha, hb, ?_⟩
  have h₀ := areNaturallyEquivalent_valuesTransports hτq hτ (intervalObj.{u} 0) hf m hm
  refine Eq.subst (motive := fun m => AreNaturallyEquivalent m _) (Category.assoc _ _ _)
    ((h₀.comp_right (lift E₁ E₂)).trans ?_)
  exact Eq.subst (motive := fun m => AreNaturallyEquivalent m _) (comp_lift _ _ _).symm
    (AreNaturallyEquivalent.prod_lift hA hB)

end Ends

set_option maxHeartbeats 1000000 in
-- The values of the sheaves on the tuples of the bar construction are slow to compare.
/-- **The two ends of the map to the bar construction at `[0]`** are the restrictions to the first
and to the last entry followed by equivalences. -/
theorem exists_barEnds
    (hf : barClassifier hS φA φB ≫ barBase hS (A := A) (B := B) =
      catElements.proj (strictDiagram (barValues hS φA φB))) :
    ∃ (a : (sheaves S).obj (singleTuple (((barTuples hS φA φB).obj barOrigin).obj
        (firstPosition hS φA φB barOrigin))) ⟶ (tensoredUnderlying
          (associativeMonoidal (qcProj ((PerfectOver.forget S).obj (basePoint hS))))
          (rightModuleOfFunctor.toAlgebra
            (associativeMonoidal (qcProj ((PerfectOver.forget S).obj A)))
            (qcMonoidalPullback (toBasePoint hS A))) : SSet.{u + 1}))
      (b : (sheaves S).obj (singleTuple (((barTuples hS φA φB).obj barOrigin).obj
        (lastPosition hS φA φB barOrigin))) ⟶ (tensoredUnderlying
          (associativeMonoidal (qcProj ((PerfectOver.forget S).obj (basePoint hS))))
          (leftModuleOfFunctor.toAlgebra
            (associativeMonoidal (qcProj ((PerfectOver.forget S).obj B)))
            (qcMonoidalPullback (toBasePoint hS B))) : SSet.{u + 1})),
      InfinityCat.IsEquivalence a ∧ InfinityCat.IsEquivalence b ∧
      AreNaturallyEquivalent
        (elements.fibreInclusion CatObj.forget (strictDiagram (barValues hS φA φB))
            (NDelta.pt fun _ => ⦋0⦌) ≫ InfinityCat.fibreMap (barClassifier hS φA φB) hf _ ≫
          InfinityCat.barEnds _ _ _)
        (lift ((sheaves S).map (((barTuples hS φA φB).obj barOrigin).inert
            (firstPosition hS φA φB barOrigin)) ≫ a)
          ((sheaves S).map (((barTuples hS φA φB).obj barOrigin).inert
            (lastPosition hS φA φB barOrigin)) ≫ b)) := by
  have := (isCoCartesianFibration_barBase hS (A := A) (B := B)).1
  exact exists_valuesEnds (K := coneTuples hS φA φB) (τ := barAction hS φA φB)
    (barAction_proj hS φA φB) (fun f => barAction_map hS φA φB f)
    (f := barClassifier hS φA φB) rfl hf (barValue_ι hS φA φB _) (exists_firstEnd hS φA φB)
    (exists_lastEnd hS φA φB)

end FieldTheoryResults.SurfaceTFT
