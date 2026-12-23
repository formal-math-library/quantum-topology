import Canon.Bridge.Proofs.InfinityCat.ExteriorProduct.BarComponents
import Canon.DerivedGeometry.SurfaceTFT.Proofs.FoldBar.BarEntries
import Canon.DerivedGeometry.SurfaceTFT.Proofs.FoldBar.ProductSquares
import Canon.Lemmas.DerivedGeometry.SimplicialModules.MonoidalPullback
import Canon.Lemmas.InfinityCat.LinearTransform.ModuleFibration

/-!
# The sheaves on the bar tuples in the two-sided bar construction

Sheaves on the tuple `(A, S, …, S, B)` act on the maps out of an object of `Δᵒᵖ`: the inner
entries give a family of sheaves on `S`, and with the first, resp. last, entry kept they give the
edges of the actions on sheaves on `A`, resp. `B`.  So they land in the two-sided bar construction
of the pullbacks from `S` to `A` and to `B`, naturally and over the maps.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Theorem 4.7.

## Main definitions and results

* `FieldTheoryResults.SurfaceTFT.barAction`: the action.
* `FieldTheoryResults.SurfaceTFT.barAction_proj`, `FieldTheoryResults.SurfaceTFT.barAction_map`
* `FieldTheoryResults.SurfaceTFT.isCoCartesianEdge_barAction`
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat InfinityCat.PointedTuple
open MonoidalCategory CartesianMonoidalCategory
open DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.SurfaceTFT

noncomputable section

namespace FieldTheoryResults.SurfaceTFT

/-- Lifts into a fibre product are natural if their components are. -/
theorem pullbackLift_natural {W W' V X Y Z : SSet.{u + 1}} {f : X ⟶ Z} {g : Y ⟶ Z} {m : V ⟶ W}
    {m' : V ⟶ W'} {a : W ⟶ X} {b : W ⟶ Y} {a' : W' ⟶ X} {b' : W' ⟶ Y} (w : a ≫ f = b ≫ g)
    (w' : a' ≫ f = b' ≫ g) (ha : m ≫ a = m' ≫ a') (hb : m ≫ b = m' ≫ b') :
    m ≫ pullback.lift a b w = m' ≫ pullback.lift a' b' w' := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, pullback.lift_fst, pullback.lift_fst, ha]
  · rw [Category.assoc, Category.assoc, pullback.lift_snd, pullback.lift_snd, hb]

variable {k : Type u} [CommRing k] {S : Prestack k}

/-- The sheaves on a composite map of tuples, before a map of the parameters. -/
theorem sheaves_map_comp_whiskerRight {T T' T'' : PointedTuple (PerfectOver S)} (f : T ⟶ T')
    (g : T' ⟶ T'') {U Z : SSet.{u + 1}} (h : (sheaves S).obj T'' ⊗ U ⟶ Z) :
    (sheaves S).map (f ≫ g) ▷ U ≫ h = (sheaves S).map f ▷ U ≫ (sheaves S).map g ▷ U ≫ h :=
  (congrArg (· ≫ h) ((congrArg (· ▷ U) ((sheaves S).map_comp f g)).trans
    (MonoidalCategory.comp_whiskerRight _ _ _))).trans (Category.assoc _ _ _)

/-- An action before a map of tuples, at equal composites of maps of tuples. -/
theorem sheaves_map_whiskerRight_congr {T T₁ T₂ T' : PointedTuple (PerfectOver S)} {f : T ⟶ T₁}
    {g : T₁ ⟶ T'} {f' : T ⟶ T₂} {g' : T₂ ⟶ T'} (e : f ≫ g = f' ≫ g') {U Z : SSet.{u + 1}}
    (h : (sheaves S).obj T' ⊗ U ⟶ Z) :
    (sheaves S).map f ▷ U ≫ (sheaves S).map g ▷ U ≫ h =
      (sheaves S).map f' ▷ U ≫ (sheaves S).map g' ▷ U ≫ h :=
  (sheaves_map_comp_whiskerRight f g h).symm.trans
    ((congrArg (fun r => (sheaves S).map r ▷ U ≫ h) e).trans
      (sheaves_map_comp_whiskerRight f' g' h))

variable (hS : IsPerfectQC S) {A B P : PerfectOver S} (φA : P ⟶ A) (φB : P ⟶ B)

/-- The map of a perfect stack over `S` to the base. -/
abbrev toBasePoint (Y : PerfectOver S) :
    (PerfectOver.forget S).obj Y ⟶ (PerfectOver.forget S).obj (basePoint hS) :=
  (PerfectOver.forget S).map ((isTerminalBasePoint hS).from Y)

/-- The sheaves on the inner entries. -/
def barInner (X : (DeltaN.{u + 1} 1)ᵒᵖ) :
    (sheaves S).obj (barSource hS φA φB X) ⊗ nerve (Under X) ⟶
      associativeMonoidalTotal (qcProj ((PerfectOver.forget S).obj (basePoint hS))) :=
  (sheaves S).map (mS hS φA φB X) ▷ _ ≫ deltaAction (basePoint hS) X

/-- The edges of sheaves with the first entry kept. -/
def barFirst (X : (DeltaN.{u + 1} 1)ᵒᵖ) :
    (sheaves S).obj (barSource hS φA φB X) ⊗ nerve (Under X) ⟶
      (rightSelfTensored (associativeMonoidal (qcProj ((PerfectOver.forget S).obj A))) :
        SSet.{u + 1}) :=
  (sheaves S).map (mA hS φA φB X) ▷ _ ≫ Subcomplex.lift (rightEdge A X) (range_rightEdge_le A X)

/-- The edges of sheaves with the last entry kept. -/
def barLast (X : (DeltaN.{u + 1} 1)ᵒᵖ) :
    (sheaves S).obj (barSource hS φA φB X) ⊗ nerve (Under X) ⟶
      (selfTensored (associativeMonoidal (qcProj ((PerfectOver.forget S).obj B))) :
        SSet.{u + 1}) :=
  (sheaves S).map (mB hS φA φB X) ▷ _ ≫ Subcomplex.lift (leftEdge B X) (range_leftEdge_le B X)

/-- The edges with the first entry kept end at the inner entries pulled back. -/
theorem barFirst_toOperad (X : (DeltaN.{u + 1} 1)ᵒᵖ) :
    barInner hS φA φB X ≫ qcMonoidalPullback (toBasePoint hS A) =
      barFirst hS φA φB X ≫ rightSelfTensored.toOperad _ := by
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (deltaAction_pullback _ X).symm).trans ?_)
  refine (sheaves_map_whiskerRight_congr (mA_forget hS φA φB X).symm _).trans ?_
  refine Eq.trans (congrArg (_ ≫ ·) ?_) (Category.assoc _ _ _).symm
  refine (alongEdge_deltaAction_arrowEnd_one A forgetFirst X).symm.trans ?_
  exact ((congrArg (· ≫ arrowEnd _ 1) (Subcomplex.lift_ι _ _).symm).trans (Category.assoc _ _ _))

/-- The edges with the last entry kept end at the inner entries pulled back. -/
theorem barLast_toOperad (X : (DeltaN.{u + 1} 1)ᵒᵖ) :
    barInner hS φA φB X ≫ qcMonoidalPullback (toBasePoint hS B) =
      barLast hS φA φB X ≫ selfTensored.toOperad _ := by
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (deltaAction_pullback _ X).symm).trans ?_)
  refine (sheaves_map_whiskerRight_congr (mB_forget hS φA φB X).symm _).trans ?_
  refine Eq.trans (congrArg (_ ≫ ·) ?_) (Category.assoc _ _ _).symm
  refine (alongEdge_deltaAction_arrowEnd_one B forgetLast X).symm.trans ?_
  exact ((congrArg (· ≫ arrowEnd _ 1) (Subcomplex.lift_ι _ _).symm).trans (Category.assoc _ _ _))

/-- **The action of the sheaves on the tuples of the bar construction.** -/
def barAction (X : (DeltaN.{u + 1} 1)ᵒᵖ) :
    (sheaves S).obj (barSource hS φA φB X) ⊗ nerve (Under X) ⟶
      functorBar (associativeMonoidal (qcProj ((PerfectOver.forget S).obj A)))
        (associativeMonoidal (qcProj ((PerfectOver.forget S).obj B)))
        (qcMonoidalPullback (toBasePoint hS A)) (qcMonoidalPullback (toBasePoint hS B)) :=
  pullback.lift (pullback.lift _ _ (barFirst_toOperad hS φA φB X))
    (pullback.lift _ _ (barLast_toOperad hS φA φB X))
    ((pullback.lift_fst _ _ _).trans (pullback.lift_fst _ _ _).symm)

/-- The family of sheaves on the base of the action. -/
theorem barAction_toAlgebra (X : (DeltaN.{u + 1} 1)ᵒᵖ) :
    barAction hS φA φB X ≫ pullback.fst _ _ ≫ rightModuleOfFunctor.toAlgebra _ _ =
      barInner hS φA φB X :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (pullback.lift_fst _ _ _)).trans
    (pullback.lift_fst _ _ _))

/-- The edges on the side of the first stack. -/
theorem barAction_fst_arrow (X : (DeltaN.{u + 1} 1)ᵒᵖ) :
    barAction hS φA φB X ≫ pullback.fst _ _ ≫ rightModuleOfFunctor.arrow _ _ =
      (sheaves S).map (mA hS φA φB X) ▷ _ ≫ rightEdge A X := by
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (pullback.lift_fst _ _ _)).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (pullback.lift_snd _ _ _)).trans ?_)
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Subcomplex.lift_ι _ _))

/-- The edges on the side of the last stack. -/
theorem barAction_snd_arrow (X : (DeltaN.{u + 1} 1)ᵒᵖ) :
    barAction hS φA φB X ≫ pullback.snd _ _ ≫ leftModuleOfFunctor.arrow _ _ =
      (sheaves S).map (mB hS φA φB X) ▷ _ ≫ leftEdge B X := by
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (pullback.lift_snd _ _ _)).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (pullback.lift_snd _ _ _)).trans ?_)
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Subcomplex.lift_ι _ _))

/-- **The action lies over the maps.** -/
theorem barAction_proj (X : (DeltaN.{u + 1} 1)ᵒᵖ) :
    barAction hS φA φB X ≫
        barToBase (associativeMonoidal (qcProj ((PerfectOver.forget S).obj (basePoint hS))))
          (rightModuleOfFunctor.toAlgebra _ _)
          (leftModuleOfFunctor.toAlgebra _ (qcMonoidalPullback (toBasePoint hS B))) =
      snd _ _ ≫ nerveMap (Under.forget X) := by
  refine (congrArg (barAction hS φA φB X ≫ ·) (Category.assoc _ _ _).symm).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
        (barAction_toAlgebra hS φA φB X)).trans ?_))
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (deltaAction_proj _ X)).trans
    (whiskerRight_snd_assoc _ _ _))

/-! ### Naturality -/

section Naturality

variable {X X' : (DeltaN.{u + 1} 1)ᵒᵖ} (f : X ⟶ X')

/-- A natural action followed by natural maps of tuples is natural. -/
theorem sheaves_map_natural {T : (DeltaN.{u + 1} 1)ᵒᵖ → PointedTuple (PerfectOver S)}
    {Z : SSet.{u + 1}} {m : barSource hS φA φB X ⟶ T X} {m' : barSource hS φA φB X' ⟶ T X'}
    {t : T X ⟶ T X'}
    (hm : (Join.inclLeft _ (Fin 1) ⋙ smallConeTuples hS φA φB).map f ≫ m' = m ≫ t)
    {c : (sheaves S).obj (T X) ⊗ nerve (Under X) ⟶ Z}
    {c' : (sheaves S).obj (T X') ⊗ nerve (Under X') ⟶ Z}
    (hc : (sheaves S).map t ▷ _ ≫ c' = (sheaves S).obj (T X) ◁ nerveMap (Under.map f) ≫ c) :
    (sheaves S).map ((Join.inclLeft _ (Fin 1) ⋙ smallConeTuples hS φA φB).map f) ▷ _ ≫
        (sheaves S).map m' ▷ _ ≫ c' =
      (sheaves S).obj (barSource hS φA φB X) ◁ nerveMap (Under.map f) ≫
        (sheaves S).map m ▷ _ ≫ c :=
  (sheaves_map_whiskerRight_congr hm c').trans ((congrArg (_ ≫ ·) hc).trans
    ((MonoidalCategory.whisker_exchange_assoc _ _ _).symm))

/-- The sheaves on the inner entries are natural. -/
theorem barInner_map :
    (sheaves S).map ((Join.inclLeft _ (Fin 1) ⋙ smallConeTuples hS φA φB).map f) ▷ _ ≫
        barInner hS φA φB X' =
      (sheaves S).obj (barSource hS φA φB X) ◁ nerveMap (Under.map f) ≫
        barInner hS φA φB X :=
  sheaves_map_natural hS φA φB f (T := fun Z => (constantAt _).obj ((DeltaN.cut 1).obj Z))
    (mS_naturality hS φA φB f) (deltaAction_map _ f)

/-- The edges with the first entry kept are natural. -/
theorem barFirst_map :
    (sheaves S).map ((Join.inclLeft _ (Fin 1) ⋙ smallConeTuples hS φA φB).map f) ▷ _ ≫
        barFirst hS φA φB X' =
      (sheaves S).obj (barSource hS φA φB X) ◁ nerveMap (Under.map f) ≫
        barFirst hS φA φB X := by
  refine (cancel_mono (rightSelfTensored _).ι).1 ?_
  simp only [barFirst, Category.assoc, Subcomplex.lift_ι]
  exact sheaves_map_natural hS φA φB f
    (T := fun Z => (constantAt A).obj ((DeltaN.cut 1).obj (DeltaN.addMarkedFirst.op.obj Z)))
    (mA_naturality hS φA φB f) (alongEdge_deltaAction_natural A forgetFirst f)

/-- The edges with the last entry kept are natural. -/
theorem barLast_map :
    (sheaves S).map ((Join.inclLeft _ (Fin 1) ⋙ smallConeTuples hS φA φB).map f) ▷ _ ≫
        barLast hS φA φB X' =
      (sheaves S).obj (barSource hS φA φB X) ◁ nerveMap (Under.map f) ≫
        barLast hS φA φB X := by
  refine (cancel_mono (selfTensored _).ι).1 ?_
  simp only [barLast, Category.assoc, Subcomplex.lift_ι]
  exact sheaves_map_natural hS φA φB f
    (T := fun Z => (constantAt B).obj ((DeltaN.cut 1).obj (DeltaN.addMarked.op.obj Z)))
    (mB_naturality hS φA φB f) (alongEdge_deltaAction_natural B forgetLast f)

/-- **The action is natural in the object of `Δᵒᵖ`.** -/
theorem barAction_map :
    (sheaves S).map ((Join.inclLeft _ (Fin 1) ⋙ smallConeTuples hS φA φB).map f) ▷ _ ≫
        barAction hS φA φB X' =
      (sheaves S).obj (barSource hS φA φB X) ◁ nerveMap (Under.map f) ≫
        barAction hS φA φB X := by
  exact pullbackLift_natural _ _
    (pullbackLift_natural _ _ (barInner_map hS φA φB f) (barFirst_map hS φA φB f))
    (pullbackLift_natural _ _ (barInner_map hS φA φB f) (barLast_map hS φA φB f))

end Naturality

/-! ### CoCartesian edges -/

/-- **Invertible sheaves move along every map to coCartesian edges of the bar construction.** -/
theorem isCoCartesianEdge_barAction (X : (DeltaN.{u + 1} 1)ᵒᵖ)
    (x : ((sheaves S).obj (barSource hS φA φB X)) _⦋1⦌) (v : (nerve (Under X)) _⦋1⦌)
    (hx : ((sheaves S).obj (barSource hS φA φB X)).IsInvertibleEdge x) :
    IsCoCartesianEdge
      (barToBase (associativeMonoidal (qcProj ((PerfectOver.forget S).obj (basePoint hS))))
        (rightModuleOfFunctor.toAlgebra _ _)
        (leftModuleOfFunctor.toAlgebra _ (qcMonoidalPullback (toBasePoint hS B))))
      ((barAction hS φA φB X).app _ (x, v)) := by
  have := quasicategory_nDelta_one.{u + 1}
  have hq : ∀ Z : Prestack k, IsCoCartesianFibration (associativeMonoidal (qcProj Z)) := fun Z =>
    (isDeltaMonoidal_qc Z).isCoCartesianFibration
  have hm {U V : Prestack k} (g : U ⟶ V) := isMonoidalFunctor_qcMonoidalPullback
    (isCoCartesianFamily_simplicialModuleFamilyProj k) g
  let qA := associativeMonoidal (qcProj ((PerfectOver.forget S).obj A))
  let qB := associativeMonoidal (qcProj ((PerfectOver.forget S).obj B))
  let qS := associativeMonoidal (qcProj ((PerfectOver.forget S).obj (basePoint hS)))
  let a := qcMonoidalPullback (toBasePoint hS A)
  let b := qcMonoidalPullback (toBasePoint hS B)
  let z : ((sheaves S).obj (barSource hS φA φB X) ⊗ nerve (Under X) : SSet.{u + 1}) _⦋1⦌ := (x, v)
  have hcongr : ∀ {U V W : SSet.{u + 1}} {φ ψ : U ⟶ V} {q : V ⟶ W} {e : U _⦋1⦌}, φ = ψ →
      IsCoCartesianEdge q (ψ.app _ e) → IsCoCartesianEdge q (φ.app _ e) := fun h he => h ▸ he
  have hinv : ∀ {T : PointedTuple (PerfectOver S)} (m : barSource hS φA φB X ⟶ T),
      ((sheaves S).obj T).IsInvertibleEdge (((sheaves S).map m).app _ x) := fun m =>
    hx.elim fun I => ⟨(I.map ((sheaves S).map m)).ofEq rfl⟩
  have hS' := isCoCartesianEdge_deltaAction (basePoint hS) X _ v (hinv (mS hS φA φB X))
  have hA : IsCoCartesianEdge qA ((barFirst hS φA φB X ≫ rightSelfTensored.source qA).app _ z) := by
    have e : barFirst hS φA φB X ≫ rightSelfTensored.source qA =
        (sheaves S).map (mA hS φA φB X) ▷ _ ≫
          deltaSheaves A _ ◁ nerveMap (Under.post DeltaN.addMarkedFirst.op) ≫ deltaAction A _ := by
      refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
      refine (Category.assoc _ _ _).symm.trans ?_
      exact (congrArg (· ≫ arrowEnd _ 0) (Subcomplex.lift_ι _ _)).trans (alongEdge_arrowEnd_zero _)
    rw [e]
    exact isCoCartesianEdge_deltaAction A (DeltaN.addMarkedFirst.op.obj X)
      (((sheaves S).map (mA hS φA φB X)).app _ x)
      ((nerveMap (Under.post DeltaN.addMarkedFirst.op)).app _ v) (hinv (mA hS φA φB X))
  have hB : IsCoCartesianEdge qB ((barLast hS φA φB X ≫ selfTensored.source qB).app _ z) := by
    have e : barLast hS φA φB X ≫ selfTensored.source qB =
        (sheaves S).map (mB hS φA φB X) ▷ _ ≫
          deltaSheaves B _ ◁ nerveMap (Under.post DeltaN.addMarked.op) ≫ deltaAction B _ := by
      refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
      refine (Category.assoc _ _ _).symm.trans ?_
      exact (congrArg (· ≫ arrowEnd _ 0) (Subcomplex.lift_ι _ _)).trans (alongEdge_arrowEnd_zero _)
    rw [e]
    exact isCoCartesianEdge_deltaAction B (DeltaN.addMarked.op.obj X)
      (((sheaves S).map (mB hS φA φB X)).app _ x)
      ((nerveMap (Under.post DeltaN.addMarked.op)).app _ v) (hinv (mB hS φA φB X))
  let r := pullback.lift _ _ (barFirst_toOperad hS φA φB X)
  let l := pullback.lift _ _ (barLast_toOperad hS φA φB X)
  have hl : IsCoCartesianEdge (leftModuleOfFunctor.toAlgebra qB b ≫ qS) (l.app _ z) := by
    refine leftModuleOfFunctor.isCoCartesianEdge_of_components (hq _) ?_ ?_
    · exact (hcongr (e := z)
        (show l ≫ leftModuleOfFunctor.toAlgebra qB b = barInner hS φA φB X from
          pullback.lift_fst _ _ _) hS' :)
    · exact (hcongr (e := z)
        (show l ≫ leftModuleOfFunctor.source qB b =
            barLast hS φA φB X ≫ selfTensored.source qB from
          pullback.lift_snd_assoc _ _ _ _) hB :)
  have : InnerFibration (rightSelfTensored.toOperad qA) :=
    @markedArrows.innerFibration_target _ _ _ qA _ NDelta.markedFirstArrow_arrowEnd_one (hq _).1
  have hr : IsCoCartesianEdge (rightModuleOfFunctor.toAlgebra qA a ≫ qS) (r.app _ z) := by
    refine isCoCartesianEdge_fibreProduct (qY := rightSelfTensored.toBase qA) (qZ := qA)
      (IsPullback.of_hasPullback a (rightSelfTensored.toOperad qA)).flip rfl (hq _).1
      (fun _ => rightSelfTensored.isCoCartesianEdge_toOperad (hq _))
      (rightSelfTensored.isCoCartesianEdge_toBase (hq _) ?_) ?_
    · exact (hcongr (e := z)
        (show (r ≫ pullback.snd _ _) ≫ rightSelfTensored.source qA =
            barFirst hS φA φB X ≫ rightSelfTensored.source qA from
          congrArg (· ≫ _) (pullback.lift_snd _ _ _)) hA :)
    · exact (hcongr (e := z)
        (show r ≫ pullback.fst a _ = barInner hS φA φB X from pullback.lift_fst _ _ _) hS' :)
  have hiso := leftModuleOfFunctor.isIsofibration_toAlgebra (f := b)
    (hq ((PerfectOver.forget S).obj (basePoint hS))) (hq ((PerfectOver.forget S).obj B))
  have : InnerFibration (leftModuleOfFunctor.toAlgebra qB b) := hiso.2.2.1
  refine isCoCartesianEdge_fibreProduct
    (IsPullback.of_hasPullback (rightModuleOfFunctor.toAlgebra qA a)
      (leftModuleOfFunctor.toAlgebra qB b)).flip rfl (hq _).1
    (fun d hd => (((hm _).isCoCartesianEdge_module_iff (hq _) (hq _) d).1 hd).1) ?_ ?_
  · exact (hcongr (e := z)
        (show barAction hS φA φB X ≫ pullback.snd _ _ = l from pullback.lift_snd _ _ _) hl :)
  · exact (hcongr (e := z)
        (show barAction hS φA φB X ≫ pullback.fst _ _ = r from pullback.lift_fst _ _ _) hr :)

end FieldTheoryResults.SurfaceTFT

end
