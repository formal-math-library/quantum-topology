import Canon.DerivedGeometry.SurfaceTFT.Proofs.FoldBar.BarFibreCriterion
import Canon.DerivedGeometry.SurfaceTFT.Proofs.FoldBar.BarFibres
import Canon.DerivedGeometry.SurfaceTFT.Proofs.FoldBar.FoldRetraction
import Canon.Lemmas.InfinityCat.CatElements.StrictDiagrams

/-!
# The bar construction of two stacks is classified by the sheaves on the bar tuples

At the identity of an object of `Δᵒᵖ` the action of the sheaves on the tuples `(A, S, …, S, B)` is
an equivalence with the fibre of the two-sided bar construction of the pullbacks from `S` to `A`
and to `B`.  As the action is natural and takes invertible edges to coCartesian ones, the strict
diagram of these sheaves classifies the bar construction.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Theorem 4.7.

## Main definitions and results

* `FieldTheoryResults.SurfaceTFT.exists_deltaTransformation`: the coCartesian transformation of a map of
  `Δᵒᵖ` on the sheaves on constant tuples.
* `FieldTheoryResults.SurfaceTFT.barValue`, `FieldTheoryResults.SurfaceTFT.isEquivalence_barValue`
* `FieldTheoryResults.SurfaceTFT.isClassifyingEquivalence_barClassifier`
-/

universe u

open CategoryTheory Limits Simplicial Opposite InfinityCat InfinityCat.PointedTuple
open MonoidalCategory CartesianMonoidalCategory
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp
open DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.SurfaceTFT

noncomputable section

namespace FieldTheoryResults.SurfaceTFT

variable {k : Type u} [CommRing k] {S : Prestack k}

/-- The sheaves on a map of tuples move past a constant parameter. -/
theorem lift_const_sheaves_map {T T' : PointedTuple (PerfectOver S)} (m : T ⟶ T')
    {U Z : SSet.{u + 1}} (v : U _⦋0⦌) (c : (sheaves S).obj T' ⊗ U ⟶ Z) :
    lift (𝟙 _) (SSet.const v) ≫ (sheaves S).map m ▷ U ≫ c =
      (sheaves S).map m ≫ lift (𝟙 _) (SSet.const v) ≫ c := by
  simp [lift_whiskerRight_assoc, comp_lift_assoc]

/-- **The coCartesian transformation of the sheaves on constant tuples along a map of `Δᵒᵖ`**,
from the value at its source to the value at its target. -/
theorem exists_deltaTransformation (Y : PerfectOver S) {a b : (DeltaN.{u + 1} 1)ᵒᵖ} (g : a ⟶ b)
    {K : SSet.{u + 1}} (m : K ⟶ deltaSheaves Y a) :
    ∃ T : K ⊗ Δ[1] ⟶ associativeMonoidalTotal (qcProj ((PerfectOver.forget S).obj Y)),
      IsCoCartesianTransformation (associativeMonoidal (qcProj ((PerfectOver.forget S).obj Y)))
        (nerve.edgeMk g).edge T ∧
      ι₀ ≫ T = (m ≫ deltaValue Y a) ≫ (fibre _ _).ι ∧
      ι₁ ≫ T = ((m ≫ (sheaves S).map ((constantAt Y).map ((DeltaN.cut 1).map g))) ≫
        deltaValue Y b) ≫ (fibre _ _).ι := by
  let v : Under.mk (𝟙 a) ⟶ Under.mk g := Under.homMk g (Category.id_comp g)
  let w : (nerve (Under a) : SSet.{u + 1}) _⦋1⦌ := (nerve.edgeMk v).edge
  let act := deltaAction Y a
  refine ⟨lift (fst _ _ ≫ m) (snd _ _ ≫ SSet.yonedaEquiv.symm w) ≫ act, ⟨?_, fun y => ?_⟩, ?_, ?_⟩
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (deltaAction_proj Y a)).trans ?_)
    refine (lift_snd_assoc _ _ _).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_))
    refine (SSet.yonedaEquiv_symm_comp _ _).trans (congrArg SSet.yonedaEquiv.symm ?_)
    exact ComposableArrows.ext₁ rfl rfl
      ((Category.comp_id _).symm.trans (Category.id_comp _).symm)
  · have e : lift (SSet.const y) (𝟙 (Δ[1] : SSet.{u + 1})) ≫
        lift (fst _ _ ≫ m) (snd _ _ ≫ SSet.yonedaEquiv.symm w) =
          lift (SSet.const (m.app _ y)) (SSet.yonedaEquiv.symm w) := by
      simp [SSet.const_comp]
    refine (congrArg (IsCoCartesianEdge _) ((congrArg SSet.yonedaEquiv
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ act) e))).trans
        (SSet.yonedaEquiv_comp _ _))).mpr ?_
    have := quasicategory_sheaves (S := S) ((constantAt Y).obj ((DeltaN.cut 1).obj a))
    refine isCoCartesianEdge_deltaAction Y a _ _ ?_
    refine (congrArg (deltaSheaves Y a).IsInvertibleEdge ?_).mpr
      ((InfinityCat.isInvertibleEdge_iff_edge _).1 (isInvertibleEdge_id (m.app _ y)))
    exact const_app_one (A := (Δ[1] : SSet.{u + 1})) (m.app _ y) (SSet.yonedaEquiv (𝟙 _))
  · have e : ι₀ ≫ lift (fst _ _ ≫ m) (snd _ _ ≫ SSet.yonedaEquiv.symm w) =
        m ≫ lift (𝟙 _) (SSet.const (idVertex a)) := by
      rw [comp_lift, comp_lift, ι₀_fst_assoc, ι₀_snd_assoc, Category.comp_id, SSet.const_comp,
        SSet.comp_const]
      exact congrArg (fun z => lift m (SSet.const z)) (ComposableArrows.ext₀ rfl)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ act) e).trans ?_)
    exact (Category.assoc _ _ _).trans (((congrArg (m ≫ ·) (deltaValue_ι Y a)).symm).trans
      (Category.assoc _ _ _).symm)
  · have e : ι₁ ≫ lift (fst _ _ ≫ m) (snd _ _ ≫ SSet.yonedaEquiv.symm w) =
        (m ≫ lift (𝟙 _) (SSet.const (idVertex b))) ≫
          deltaSheaves Y a ◁ nerveMap (Under.map g) := by
      rw [Category.assoc, lift_whiskerLeft, comp_lift, comp_lift, ι₁_fst_assoc, ι₁_snd_assoc,
        Category.comp_id, SSet.const_comp, SSet.const_comp, SSet.comp_const]
      exact congrArg (fun z => lift m (SSet.const z))
        (ComposableArrows.ext₀ (congrArg Under.mk (Category.comp_id g).symm))
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ act) e).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (deltaAction_map Y g).symm).trans ?_)
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (deltaValue_ι Y b))).symm
    exact (Category.assoc _ _ _).trans ((congrArg (m ≫ ·)
      (lift_const_sheaves_map _ _ _)).trans (Category.assoc _ _ _).symm)

/-- A value in a fibre moved to another fibre. -/
theorem comp_fibre_ι_eq {K X Y T T' : SSet.{u + 1}} {qX : X ⟶ T} {qY : Y ⟶ T'} {s : T _⦋0⦌}
    {t : T' _⦋0⦌} {a : K ⟶ (fibre qX s : SSet.{u + 1})} {x : K ⟶ X} (ha : a ≫ (fibre qX s).ι = x)
    {G : (fibre qX s : SSet.{u + 1}) ⟶ (fibre qY t : SSet.{u + 1})} {F : X ⟶ Y}
    (hG : G ≫ (fibre qY t).ι = (fibre qX s).ι ≫ F) : (a ≫ G) ≫ (fibre qY t).ι = x ≫ F :=
  (Category.assoc _ _ _).trans ((congrArg (a ≫ ·) hG).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ F) ha)))

/-- Three equivalences after an equivalence with a triple product. -/
theorem isCategoricalEquivalence_lift_lift_comp {K X Y Z X' Y' Z' : SSet.{u + 1}} [Quasicategory K]
    {f : K ⟶ X}
    {g : K ⟶ Y} {h : K ⟶ Z} (hfgh : IsCategoricalEquivalence_o (lift f (lift g h)))
    {a : X ⟶ X'} {b : Y ⟶ Y'} {c : Z ⟶ Z'} (ha : InfinityCat.IsEquivalence a)
    (hb : InfinityCat.IsEquivalence b) (hc : InfinityCat.IsEquivalence c) :
    IsCategoricalEquivalence_o (lift (f ≫ a) (lift (g ≫ b) (h ≫ c))) := by
  obtain ⟨qX, qX', -⟩ := id ha
  obtain ⟨qY, qY', -⟩ := id hb
  obtain ⟨qZ, qZ', -⟩ := id hc
  have : Quasicategory (Y ⊗ Z) := quasicategory_tensor
  have : Quasicategory (Y' ⊗ Z') := quasicategory_tensor
  have : Quasicategory (X' ⊗ (Y' ⊗ Z')) := quasicategory_tensor
  have : Quasicategory (X ⊗ (Y ⊗ Z)) := quasicategory_tensor
  refine (congrArg IsCategoricalEquivalence_o
    ((lift_map _ _ _ _).trans (congrArg _ (lift_map _ _ _ _)))).mp (hfgh.comp
      (isCategoricalEquivalence_tensorHom ((isEquivalence_iff_isCategoricalEquivalence _).1 ha)
        (isCategoricalEquivalence_tensorHom ((isEquivalence_iff_isCategoricalEquivalence _).1 hb)
          ((isEquivalence_iff_isCategoricalEquivalence _).1 hc))))

variable (hS : IsPerfectQC S) {A B P : PerfectOver S} (φA : P ⟶ A) (φB : P ⟶ B)

/-- The action at the identity lies over the object. -/
theorem lift_idVertex_barAction_proj (X : (DeltaN.{u + 1} 1)ᵒᵖ) :
    (lift (𝟙 _) (SSet.const (idVertex X)) ≫ barAction hS φA φB X) ≫ barBase hS =
      SSet.const (nerveEquiv.symm X : (NDelta.{u + 1} 1) _⦋0⦌) :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (barAction_proj hS φA φB X)).trans
    ((lift_snd_assoc _ _ _).trans ((SSet.const_comp _ _).trans
      (congrArg SSet.const (ComposableArrows.ext₀ rfl)))))

/-- The sheaves on a bar tuple in the fibre of the bar construction over the object. -/
def barValue (X : (DeltaN.{u + 1} 1)ᵒᵖ) :
    (sheaves S).obj (barSource hS φA φB X) ⟶
      (fibre (barBase hS (A := A) (B := B))
        (nerveEquiv.symm X : (NDelta.{u + 1} 1) _⦋0⦌) : SSet.{u + 1}) :=
  Subcomplex.lift (lift (𝟙 _) (SSet.const (idVertex X)) ≫ barAction hS φA φB X)
    (range_le_fibre _ _ _ (lift_idVertex_barAction_proj hS φA φB X))

/-- The inclusion of the value. -/
theorem barValue_ι (X : (DeltaN.{u + 1} 1)ᵒᵖ) :
    barValue hS φA φB X ≫ (fibre _ _).ι =
      lift (𝟙 _) (SSet.const (idVertex X)) ≫ barAction hS φA φB X :=
  Subcomplex.lift_ι _ _

/-- Every object of `Δᵒᵖ` is an interval. -/
theorem exists_eq_intervalObj (X : (DeltaN.{u + 1} 1)ᵒᵖ) : ∃ n, X = intervalObj.{u} n := by
  obtain ⟨⟨I⟩⟩ := X
  exact ⟨(I 0).len, congrArg (fun J => op (DeltaN.of.{u + 1} J)) (funext fun k => by
    obtain rfl := Subsingleton.elim k 0
    rfl)⟩

/-- The action at the identity along a functor. -/
theorem lift_idVertex_post {W Z : SSet.{u + 1}} (F : (DeltaN.{u + 1} 1)ᵒᵖ ⥤ (DeltaN.{u + 1} 1)ᵒᵖ)
    (X : (DeltaN.{u + 1} 1)ᵒᵖ) (c : W ⊗ nerve (Under (F.obj X)) ⟶ Z) :
    lift (𝟙 W) (SSet.const (idVertex X)) ≫ W ◁ nerveMap (Under.post F) ≫ c =
      lift (𝟙 W) (SSet.const (idVertex (F.obj X))) ≫ c := by
  rw [lift_whiskerLeft_assoc, SSet.const_comp]
  exact congrArg (fun z => lift (𝟙 W) (SSet.const z) ≫ c)
    (ComposableArrows.ext₀ (congrArg Under.mk (F.map_id X)))

/-- **The sheaves on a bar tuple are the fibre of the bar construction over the object.** -/
theorem isEquivalence_barValue (X : (DeltaN.{u + 1} 1)ᵒᵖ) :
    InfinityCat.IsEquivalence (barValue hS φA φB X) := by
  obtain ⟨n, rfl⟩ := exists_eq_intervalObj X
  let X := intervalObj.{u} n
  let S₀ := basePoint hS
  let qS := associativeMonoidal (qcProj ((PerfectOver.forget S).obj S₀))
  let qA := associativeMonoidal (qcProj ((PerfectOver.forget S).obj A))
  let qB := associativeMonoidal (qcProj ((PerfectOver.forget S).obj B))
  have hm {U V : Prestack k} (g : U ⟶ V) := isMonoidalFunctor_qcMonoidalPullback
    (isCoCartesianFamily_simplicialModuleFamilyProj k) g
  have := fun T => quasicategory_sheaves (S := S) T
  let J : (sheaves S).obj (barSource hS φA φB X) ⟶
      (fibre (barBase hS (A := A) (B := B)) (NDelta.pt fun _ => ⦋n⦌) : SSet.{u + 1}) :=
    barValue hS φA φB X
  have hJ : J ≫ (fibre _ _).ι =
      lift (𝟙 _) (SSet.const (idVertex X)) ≫ barAction hS φA φB X := barValue_ι hS φA φB X
  let a₁ : (DeltaN.{u + 1} 1)ᵒᵖ := op (DeltaN.of fun _ : Fin 1 => ⦋1⦌)
  obtain ⟨TB, hTB, hTB₀, hTB₁⟩ := exists_deltaTransformation A (firstStep.{u} n)
    ((sheaves S).map (mA hS φA φB X))
  obtain ⟨TC, hTC, hTC₀, hTC₁⟩ := exists_deltaTransformation B (lastStep.{u} n)
    ((sheaves S).map (mB hS φA φB X))
  let a : (sheaves S).obj (barSource hS φA φB X) ⟶
      (fibre qS (NDelta.pt fun _ => ⦋n⦌) : SSet.{u + 1}) :=
    (sheaves S).map (mS hS φA φB X) ≫ deltaValue S₀ X
  let b : (sheaves S).obj (barSource hS φA φB X) ⟶
      (fibre qA (NDelta.corolla 1) : SSet.{u + 1}) :=
    (sheaves S).map (toFirst hS φA φB n) ≫ deltaValue A a₁
  let c : (sheaves S).obj (barSource hS φA φB X) ⟶
      (fibre qB (NDelta.corolla 1) : SSet.{u + 1}) :=
    (sheaves S).map (toLast hS φA φB n) ≫ deltaValue B a₁
  have hb : ι₁ ≫ TB = b ≫ (fibre qA (NDelta.corolla 1)).ι :=
    hTB₁.trans (congrArg (fun r => (r ≫ deltaValue A a₁) ≫ (fibre _ _).ι)
      ((sheaves S).map_comp _ _).symm)
  have hc : ι₁ ≫ TC = c ≫ (fibre qB (NDelta.corolla 1)).ι :=
    hTC₁.trans (congrArg (fun r => (r ≫ deltaValue B a₁) ≫ (fibre _ _).ι)
      ((sheaves S).map_comp _ _).symm)
  have ha : AreEquivalentMaps (J ≫ functorBar.fibreFamily qS qA qB
      (qcMonoidalPullback (toBasePoint hS A)) (qcMonoidalPullback (toBasePoint hS B)) n) a := by
    refine .of_eq ((cancel_mono (fibre qS _).ι).1 ?_)
    refine (congrArg (· ≫ _) (Category.assoc _ _ _).symm).trans ((comp_fibre_ι_eq
      (comp_fibre_ι_eq hJ (Straightening.fibreMap_ι _ _ _))
      (Straightening.fibreMap_ι _ _ _)).trans ?_)
    refine (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (barAction_toAlgebra hS φA φB X)).trans ?_))
    exact (lift_const_sheaves_map (mS hS φA φB X) _ _).trans
      ((congrArg (_ ≫ ·) (deltaValue_ι S₀ X).symm).trans (Category.assoc _ _ _).symm)
  have hTB₀' : ι₀ ≫ TB = (J ≫ functorBar.fibreFirst (hm (toBasePoint hS A)).1 qB
      (qcMonoidalPullback (toBasePoint hS B)) n) ≫ (fibre _ _).ι := by
    refine hTB₀.trans (Eq.symm ?_)
    refine (congrArg (· ≫ _) (Category.assoc _ _ _).symm).trans ((comp_fibre_ι_eq
      (comp_fibre_ι_eq hJ (Straightening.fibreMap_ι _ _ _)) (fibreMapTo_ι _ _ _)).trans ?_)
    have e : barAction hS φA φB X ≫ pullback.fst _ _ ≫ rightModuleOfFunctor.source _ _ =
        (sheaves S).map (mA hS φA φB X) ▷ _ ≫
          deltaSheaves A _ ◁ nerveMap (Under.post DeltaN.addMarkedFirst.op) ≫
            deltaAction A _ := by
      refine ((congrArg (fun r => barAction hS φA φB X ≫ pullback.fst _ _ ≫ r)
        (show rightModuleOfFunctor.source qA (qcMonoidalPullback (toBasePoint hS A)) =
          rightModuleOfFunctor.arrow qA _ ≫ arrowEnd _ 0 from (Category.assoc _ _ _).symm)).trans
          ?_)
      refine ((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans
        (Category.assoc _ _ _).symm).trans ?_
      refine (congrArg (· ≫ arrowEnd _ 0) (barAction_fst_arrow hS φA φB X)).trans ?_
      exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (alongEdge_arrowEnd_zero _))
    refine (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) e).trans ((lift_const_sheaves_map _ _ _).trans ?_)))
    exact (congrArg (_ ≫ ·) ((lift_idVertex_post _ X _).trans (deltaValue_ι A _).symm)).trans
      (Category.assoc _ _ _).symm
  have hTC₀' : ι₀ ≫ TC = (J ≫ functorBar.fibreSecond (hm (toBasePoint hS B)).1 qA
      (qcMonoidalPullback (toBasePoint hS A)) n) ≫ (fibre _ _).ι := by
    refine hTC₀.trans (Eq.symm ?_)
    refine (congrArg (· ≫ _) (Category.assoc _ _ _).symm).trans ((comp_fibre_ι_eq
      (comp_fibre_ι_eq hJ (Straightening.fibreMap_ι _ _ _)) (fibreMapTo_ι _ _ _)).trans ?_)
    have e : barAction hS φA φB X ≫ pullback.snd _ _ ≫ leftModuleOfFunctor.source _ _ =
        (sheaves S).map (mB hS φA φB X) ▷ _ ≫
          deltaSheaves B _ ◁ nerveMap (Under.post DeltaN.addMarked.op) ≫
            deltaAction B _ := by
      refine ((congrArg (fun r => barAction hS φA φB X ≫ pullback.snd _ _ ≫ r)
        (show leftModuleOfFunctor.source qB (qcMonoidalPullback (toBasePoint hS B)) =
          leftModuleOfFunctor.arrow qB _ ≫ arrowEnd _ 0 from (Category.assoc _ _ _).symm)).trans
          ?_)
      refine ((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans
        (Category.assoc _ _ _).symm).trans ?_
      refine (congrArg (· ≫ arrowEnd _ 0) (barAction_snd_arrow hS φA φB X)).trans ?_
      exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (alongEdge_arrowEnd_zero _))
    refine (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) e).trans ((lift_const_sheaves_map _ _ _).trans ?_)))
    exact (congrArg (_ ≫ ·) ((lift_idVertex_post _ X _).trans (deltaValue_ι B _).symm)).trans
      (Category.assoc _ _ _).symm
  have hcat : IsCategoricalEquivalence_o (lift a (lift b c)) :=
    isCategoricalEquivalence_lift_lift_comp (isCategoricalEquivalence_splitEnds hS φA φB n)
      (isEquivalence_deltaValue S₀ X) (isEquivalence_deltaValue A a₁)
      (isEquivalence_deltaValue B a₁)
  have : InnerFibration (barBase hS (A := A) (B := B)) :=
    (isCoCartesianFibration_barBase hS).1
  have : Quasicategory (fibre (barBase hS (A := A) (B := B)) (NDelta.pt fun _ => ⦋n⦌) :
      SSet.{u + 1}) := quasicategory_fibre _ _
  exact (isEquivalence_iff_isCategoricalEquivalence J).2
    (functorBar.isCategoricalEquivalence_of_transformations (isDeltaMonoidal_qc _)
      (isDeltaMonoidal_qc _) (isDeltaMonoidal_qc _) (hm (toBasePoint hS A))
      (hm (toBasePoint hS B)) n ha hTB hTB₀' hb hTC hTC₀' hc hcat)

section Tuples

variable {K : Join (DeltaN.{u + 1} 1)ᵒᵖ (Fin 1) ⥤ PointedTuple (PerfectOver S)} {Z : SSet.{u + 1}}
  {q : Z ⟶ (nerve (DeltaN.{u + 1} 1)ᵒᵖ : SSet.{u + 1})}
  {τ : ∀ X, (sheaves S).obj ((Join.inclLeft _ (Fin 1) ⋙ K).obj X) ⊗ nerve (Under X) ⟶ Z}
  (hτq : ∀ X, τ X ≫ q = snd _ _ ≫ nerveMap (Under.forget X))
  (hτ : ∀ {X Y : (DeltaN.{u + 1} 1)ᵒᵖ} (f : X ⟶ Y),
    (sheaves S).map ((Join.inclLeft _ (Fin 1) ⋙ K).map f) ▷ _ ≫ τ Y =
      (sheaves S).obj ((Join.inclLeft _ (Fin 1) ⋙ K).obj X) ◁ nerveMap (Under.map f) ≫ τ X)

/-- **Transports of a natural action classify** if they take invertible edges to coCartesian ones
and the actions at the identities are equivalences with the fibres. -/
theorem isClassifyingEquivalence_valuesTransports [InnerFibration q]
    (hq : IsCoCartesianFibration q)
    (hc : ∀ X x v, ((sheaves S).obj ((Join.inclLeft _ (Fin 1) ⋙ K).obj X)).IsInvertibleEdge x →
      IsCoCartesianEdge q ((τ X).app (op ⦋1⦌) (x, v)))
    (m : ∀ X : (DeltaN.{u + 1} 1)ᵒᵖ, (sheaves S).obj ((Join.inclLeft _ (Fin 1) ⋙ K).obj X) ⟶
      (fibre q (nerveEquiv.symm X : (nerve (DeltaN.{u + 1} 1)ᵒᵖ : SSet.{u + 1}) _⦋0⦌) :
        SSet.{u + 1}))
    (hm : ∀ X, m X ≫ (fibre _ _).ι = lift (𝟙 _) (SSet.const (idVertex X)) ≫ τ X)
    (hJ : ∀ X, InfinityCat.IsEquivalence (m X)) :
    IsClassifyingEquivalence (strictDiagram (Join.inclLeft _ (Fin 1) ⋙ tuplesValues K)) q
      (valuesTransports hτq hτ).toFibration := by
  have := quasicategory_nDelta_one.{u + 1}
  refine (valuesTransports hτq hτ).isClassifyingEquivalence_toFibration hq
    (fun b c x J hx => hc _ x _ hx) fun j => ?_
  obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective j
  have e : (valuesTransports hτq hτ).toFibre
      (nerveEquiv.symm X : (nerve (DeltaN.{u + 1} 1)ᵒᵖ : SSet.{u + 1}) _⦋0⦌) = m X :=
    (cancel_mono (fibre q _).ι).1 ((Subcomplex.lift_ι _ _).trans
      ((vertexMap_valuesTransports hτq hτ X).trans (hm X).symm))
  exact (congrArg InfinityCat.IsEquivalence e).mpr (hJ X)

end Tuples

/-- **The bar construction of the pullbacks from the base to two stacks is classified by the
sheaves on the bar tuples.** -/
theorem isClassifyingEquivalence_barClassifier :
    IsClassifyingEquivalence (strictDiagram (barValues hS φA φB)) (barBase hS (A := A) (B := B))
      (barClassifier hS φA φB) := by
  have hq := isCoCartesianFibration_barBase hS (A := A) (B := B)
  have := hq.1
  exact isClassifyingEquivalence_valuesTransports (K := smallConeTuples hS φA φB)
    (τ := barAction hS φA φB) (barAction_proj hS φA φB) (fun f => barAction_map hS φA φB f) hq
    (fun X x v hx => isCoCartesianEdge_barAction hS φA φB X x v hx) (barValue hS φA φB)
    (barValue_ι hS φA φB) (isEquivalence_barValue hS φA φB)

end FieldTheoryResults.SurfaceTFT

end
