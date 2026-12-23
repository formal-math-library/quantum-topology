import Canon.Bridge.Proofs.InfinityCat.ExteriorProduct.Existence
import Canon.Bridge.Proofs.InfinityCat.LinearTransform.LeftTensored
import Canon.Lemmas.InfinityCat.EquivalenceCalculus

/-!
# The exterior product on pairs

Over `[0]` an exterior product is the tensor product of the two marked objects: a family over
`[2]` is given by its two cells, and the value is the functor of the long edge of `[2]`.

## Main results

* `InfinityCat.IsExteriorProduct.exists_ends`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

namespace InfinityCat

/-- Equivalent maps into a quasicategory are naturally equivalent. -/
theorem AreEquivalentMaps.areNaturallyEquivalent {X Y : SSet.{u}} [Quasicategory Y] {f g : X ⟶ Y}
    (h : AreEquivalentMaps f g) : AreNaturallyEquivalent f g := by
  induction h with
  | rel f g h => exact areNaturallyEquivalent_iff.2 h
  | refl f => exact areNaturallyEquivalent_refl f
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- The edge of the outer arrow at `[0]` is the long edge of `[2]`. -/
theorem NDelta.ihomEdge_outerArrow_zero :
    ihomEdge (NDelta.outerArrow.{u}.app _ (NDelta.pt fun _ => ⦋0⦌)) =
      (NDelta.edgeOfHom (SimplexCategory.δ (1 : Fin 3) : ⦋1⦌ ⟶ ⦋2⦌)).edge := by
  refine (ihomEdge_curry_nerveHomotopy _ (op (DeltaN.of fun _ => ⦋0⦌))).trans ?_
  refine congrArg (fun g : DeltaN.of.{u} (fun _ : Fin 1 => ⦋1⦌) ⟶
    DeltaN.of (fun _ : Fin 1 => ⦋2⦌) => ComposableArrows.mk₁ g.op) (funext fun k => ?_)
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
  fin_cases i <;> rfl

variable {A B C E : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {qB : B ⟶ NDelta.{u} 1}
  {qC : C ⟶ NDelta.{u} 1} {qE : E ⟶ NDelta.{u} 1}
  {f : A ⟶ B} {g : A ⟶ C} {hB : B ⟶ E} {hC : C ⟶ E}

namespace rightModuleOfFunctor

/-- The marked source lies over adding a marked first vertex. -/
theorem source_comp (hf : f ≫ qB = p) :
    source qB f ≫ qB = (toAlgebra qB f ≫ p) ≫ NDelta.addMarkedFirst := by
  rw [source, Category.assoc, rightSelfTensored.source_comp, ← Category.assoc]
  refine congrArg (· ≫ _) ?_
  rw [rightSelfTensored.toBase, ← Category.assoc, ← pullback.condition, Category.assoc, hf]
  rfl

end rightModuleOfFunctor

namespace functorBar

/-- The image in `E` of the marked object of `B`. -/
noncomputable abbrev fstEnd (hf : f ≫ qB = p) (hh : hB ≫ qE = qB) :
    (tensoredUnderlying p (rightModuleOfFunctor.toAlgebra qB f) : SSet.{u}) ⟶
      fibre qE (NDelta.corolla 1) :=
  fibreMapTo (rightModuleOfFunctor.source qB f ≫ hB)
    (by rw [Category.assoc, hh, rightModuleOfFunctor.source_comp hf])
    (NDelta.addMarkedFirst_pt 0)

/-- The image in `E` of the marked object of `C`. -/
noncomputable abbrev sndEnd (hg : g ≫ qC = p) (hh : hC ≫ qE = qC) :
    (tensoredUnderlying p (leftModuleOfFunctor.toAlgebra qC g) : SSet.{u}) ⟶
      fibre qE (NDelta.corolla 1) :=
  fibreMapTo (leftModuleOfFunctor.source qC g ≫ hC)
    (by rw [Category.assoc, hh, leftModuleOfFunctor.source_comp hg])
    (NDelta.addMarked_pt 0)

end functorBar

namespace IsExteriorProduct

open functorBar exteriorSquares

/-- Over `[0]` an exterior product is the tensor product of the images of the two objects. -/
theorem exists_ends (hE : IsDeltaMonoidal 1 qE)
    {P : functorBar qB qC f g ⟶ (deltaUnderlying 1 qE : SSet.{u})}
    (hP : IsExteriorProduct qB qC qE f g hB hC p P) :
    ∃ (F₀ F₁ T : (fibre qE (NDelta.pt fun _ => ⦋2⦌) : SSet.{u}) ⟶ fibre qE (NDelta.corolla 1))
      (σ : (fibre qE (NDelta.corolla 1) : SSet.{u}) ⊗ fibre qE (NDelta.corolla 1) ⟶
        fibre qE (NDelta.pt fun _ => ⦋2⦌)),
      IsAssociatedFunctor qE
          (NDelta.edgeOfHom (SimplexCategory.δ (Fin.last 2) : ⦋1⦌ ⟶ ⦋2⦌)) F₀ ∧
        IsAssociatedFunctor qE
          (NDelta.edgeOfHom (SimplexCategory.δ (0 : Fin 3) : ⦋1⦌ ⟶ ⦋2⦌)) F₁ ∧
        IsAssociatedFunctor qE
          (NDelta.edgeOfHom (SimplexCategory.δ (1 : Fin 3) : ⦋1⦌ ⟶ ⦋2⦌)) T ∧
        AreNaturallyEquivalent (σ ≫ CartesianMonoidalCategory.lift F₀ F₁) (𝟙 _) ∧
        AreNaturallyEquivalent
          ((fibre (barToBase p (rightModuleOfFunctor.toAlgebra qB f)
            (leftModuleOfFunctor.toAlgebra qC g)) (NDelta.pt fun _ => ⦋0⦌)).ι ≫ P)
          (barEnds p (rightModuleOfFunctor.toAlgebra qB f) (leftModuleOfFunctor.toAlgebra qC g) ≫
            (fstEnd hP.1.1 hP.2.2.1.1 ⊗ₘ sndEnd hP.2.1.1 hP.2.2.2.1.1) ≫ σ ≫ T) := by
  obtain ⟨hf, hg, hhB, hhC, hfg, hPv⟩ := hP
  have hc := hE.isCoCartesianFibration
  have := hc.1
  have := quasicategory_nDelta_one.{u}
  have : Quasicategory E := quasicategory_of_innerFibration qE
  have := fun s => quasicategory_fibre qE s
  have := quasicategory_tensor (X := (fibre qE (NDelta.corolla 1) : SSet.{u}))
    (Y := (fibre qE (NDelta.corolla 1) : SSet.{u}))
  obtain ⟨F₀, hF₀⟩ := hc.exists_isAssociatedFunctor
    (NDelta.edgeOfHom (SimplexCategory.δ (Fin.last 2) : ⦋1⦌ ⟶ ⦋2⦌))
  obtain ⟨F₁, hF₁⟩ := hc.exists_isAssociatedFunctor
    (NDelta.edgeOfHom (SimplexCategory.δ (0 : Fin 3) : ⦋1⦌ ⟶ ⦋2⦌))
  obtain ⟨T, hT⟩ := hc.exists_isAssociatedFunctor
    (NDelta.edgeOfHom (SimplexCategory.δ (1 : Fin 3) : ⦋1⦌ ⟶ ⦋2⦌))
  have hF₁' : IsAssociatedFunctor qE
      (NDelta.edgeOfHom (SimplexCategory.mkOfSucc (Fin.last 1))) F₁ := by
    rwa [show SimplexCategory.mkOfSucc (Fin.last 1) = (SimplexCategory.δ (0 : Fin 3) : ⦋1⦌ ⟶ ⦋2⦌)
      from SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by fin_cases i <;> rfl))]
  obtain ⟨σ, ⟨η, hη⟩, ⟨ε, hε⟩⟩ := hE.isCategoricalEquivalence_splitLast 1 hF₀ hF₁'
  refine ⟨F₀, F₁, T, σ, hF₀, hF₁, hT, ?_, ?_⟩
  · exact AreEquivalentMaps.areNaturallyEquivalent (.of_homotopy ε hε)
  -- the squares on the fibre over `[0]`
  have ht := exteriorSquares.trivialFibrations_fst hE hhB hhC hfg
  let b := barToBase p (rightModuleOfFunctor.toAlgebra qB f) (leftModuleOfFunctor.toAlgebra qC g)
  let K := fibre b (NDelta.pt fun _ => ⦋0⦌)
  let k : (K : SSet.{u}) ⟶ exteriorSquares qE :=
    K.ι ≫ trivialFibrationSection ht ≫ pullback.snd _ _
  have hks : k ≫ sides qE = K.ι ≫ functorBar.sides qB qC f g hB hC := by
    simp only [k, Category.assoc]
    rw [← pullback.condition, trivialFibrationSection_comp_assoc]
  have hbase : k ≫ (pullback.snd _ _ : exteriorSquares qE ⟶ _) ≫
      rightSelfTensored.toBase (selfTensored.toBase qE) =
        SSet.const (NDelta.pt fun _ => ⦋0⦌) := by
    have h := congrArg (· ≫ snd _ _ ≫ arrowEnd E 1 ≫ qE) hks
    simp only [sides_eq hc, pairsToArrows, functorBar.sides, Category.assoc, lift_snd_assoc,
      reassoc_of% map_arrowEnd, hhC.1] at h
    have hbar : K.ι ≫ pullback.snd _ _ ≫ leftModuleOfFunctor.arrow qC g ≫ arrowEnd C 1 ≫ qC =
        SSet.const (NDelta.pt fun _ => ⦋0⦌) := by
      rw [← fibre_ι_comp b]
      refine congrArg (K.ι ≫ ·) ?_
      simp only [b, barToBase, leftModuleOfFunctor.arrow, Category.assoc]
      rw [← Category.assoc (pullback.snd g _), ← Category.assoc _ (arrowEnd C 1)]
      rw [pullback.condition_assoc (f := rightModuleOfFunctor.toAlgebra qB f) p]
      refine congrArg (pullback.snd _ _ ≫ ·) ?_
      change pullback.snd g (selfTensored.toOperad qC) ≫ selfTensored.toOperad qC ≫ qC = _
      rw [← pullback.condition_assoc, hg.1]
      rfl
    refine (congrArg (fun φ => k ≫ pullback.snd _ _ ≫ φ) (toPairs_toBase hc)).symm.trans
      ((Eq.trans ?_ h).trans hbar)
    simp only [pairsToBase, selfTensored.toBase, selfTensored.toOperad,
      Category.assoc]
  let L : (K : SSet.{u}) ⟶
      fibre (rightSelfTensored.toBase (selfTensored.toBase qE)) (NDelta.pt fun _ => ⦋0⦌) :=
    Subcomplex.lift (k ≫ pullback.snd _ _) (range_le_fibre _ _ _ (by rw [Category.assoc, hbase]))
  let L' := L ≫ fibreFamily qE 0
  -- the value is the tensor product of the family
  obtain ⟨G, hG, hG₀, hG₁⟩ := exists_transformation qE
    (k ≫ pullback.fst _ _ ≫ (coCartesianArrows qE).ι) _ NDelta.ihomEdge_outerArrow_zero
    (by
      have h := congrArg (k ≫ · ≫ snd _ _) (pullback.condition :
        pullback.fst _ _ ≫ _ = (pullback.snd _ _ : exteriorSquares qE ⟶ _) ≫ _)
      simp only [Category.assoc, lift_snd] at h
      simp only [Category.assoc, h]
      rw [reassoc_of% hbase, const_comp])
    fun y => by
      rw [← Category.assoc, NatTrans.comp_app_apply]
      exact (vertex_mem_fullSubcomplex_iff _).1 ((k ≫ pullback.fst _ _).app _ y).2
  let V : (K : SSet.{u}) ⟶ (fibre qE (NDelta.corolla 1) : SSet.{u}) :=
    Subcomplex.lift (k ≫ value qE) (range_le_fibre _ _ _ (by
      rw [Category.assoc, value_qE, comp_const]))
  have hV : AreEquivalentMaps V (L' ≫ T) := by
    refine hT.areEquivalentMaps_of_transformation hc hG (hG₀.trans ?_)
      (hG₁.trans ?_)
    have h := congrArg (k ≫ · ≫ fst _ _) (pullback.condition :
      pullback.fst _ _ ≫ _ = (pullback.snd _ _ : exteriorSquares qE ⟶ _) ≫ _)
    simp only [Category.assoc, lift_fst] at h
    have e₁ : selfTensored.fibreSource qE (0 + 1) ≫ (fibre qE (NDelta.pt fun _ => ⦋0 + 2⦌)).ι =
        _ ≫ selfTensored.source qE :=
      fibreMapTo_ι _ _ _
    have e₂ : rightSelfTensored.fibreSource (selfTensored.toBase qE) 0 ≫
        (fibre (selfTensored.toBase qE) (NDelta.pt fun _ => ⦋0 + 1⦌)).ι =
          _ ≫ rightSelfTensored.source (selfTensored.toBase qE) :=
      fibreMapTo_ι _ _ _
    have e₃ : L ≫ (fibre (rightSelfTensored.toBase (selfTensored.toBase qE))
        (NDelta.pt fun _ => ⦋0⦌)).ι = k ≫ pullback.snd _ _ :=
      Subcomplex.lift_ι _ _
    refine ((Category.assoc _ _ _).trans h).trans (Eq.symm ?_)
    exact (Category.assoc _ _ _).trans ((congrArg (L ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) e₁).trans (((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ _) e₂)).trans (Category.assoc _ _ _))))).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e₃).trans (Category.assoc _ _ _))))
    simp only [V, Category.assoc]
    exact (Subcomplex.lift_ι (k ≫ value qE) _).symm
  have hVP : AreNaturallyEquivalent (K.ι ≫ P) V := by
    refine areNaturallyEquivalent_of_comp_deltaUnderlying_ι hE ?_
    have h := hPv.comp_left (K.ι ≫ trivialFibrationSection ht)
    simp only [Category.assoc, trivialFibrationSection_comp_assoc] at h
    rw [Category.assoc, Subcomplex.lift_ι]
    simpa only [k, Category.assoc] using h
  -- the two cells of the family
  have h₀ : AreEquivalentMaps (L' ≫ F₀) (barEnds p _ _ ≫ fst _ _ ≫ fstEnd hf.1 hhB.1) := by
    refine (AreEquivalentMaps.of_eq (Category.assoc _ _ _)).trans
      (((areEquivalentMaps_fibreToPairs_fst hc 0 hF₀).symm.precomp L).trans (.of_eq ?_))
    rw [← cancel_mono (fibre qE _).ι]
    have h := congrArg (· ≫ fst _ _ ≫ arrowEnd E 0) hks
    simp only [sides_eq hc, pairsToArrows, functorBar.sides, Category.assoc,
      lift_fst_assoc, rightModuleOfFunctor.arrow, map_arrowEnd] at h
    simp only [fibreToPairs, barEnds, Category.assoc, fibreMapTo_ι, fibreMap,
      Subcomplex.lift_ι_assoc, L]
    exact h
  have h₁ : AreEquivalentMaps (L' ≫ F₁) (barEnds p _ _ ≫ snd _ _ ≫ sndEnd hg.1 hhC.1) := by
    refine (AreEquivalentMaps.of_eq (Category.assoc _ _ _)).trans
      (((areEquivalentMaps_fibreToPairs_snd hc 0 hF₁).symm.precomp L).trans (.of_eq ?_))
    rw [← cancel_mono (fibre qE _).ι]
    have h := congrArg (· ≫ snd _ _ ≫ arrowEnd E 0) hks
    simp only [sides_eq hc, pairsToArrows, functorBar.sides, Category.assoc,
      lift_snd_assoc, leftModuleOfFunctor.arrow, map_arrowEnd] at h
    simp only [fibreToPairs, barEnds, Category.assoc, fibreMapTo_ι, fibreMap,
      Subcomplex.lift_ι_assoc, L]
    exact h
  refine hVP.trans ((AreEquivalentMaps.areNaturallyEquivalent hV).trans
    (AreEquivalentMaps.areNaturallyEquivalent ?_))
  have hpair : AreEquivalentMaps (L' ≫ CartesianMonoidalCategory.lift F₀ F₁)
      (barEnds p _ _ ≫ (fstEnd hf.1 hhB.1 ⊗ₘ sndEnd hg.1 hhC.1)) := by
    refine SatakeTheory.QuasicategoryFacts.areEquivalentMaps_prod ?_ ?_
    · exact ((AreEquivalentMaps.of_eq (by rw [Category.assoc, lift_fst])).trans h₀).trans
        (.of_eq (((congrArg (barEnds p _ _ ≫ ·) (tensorHom_fst _ _).symm)).trans
          (Category.assoc _ _ _).symm))
    · exact ((AreEquivalentMaps.of_eq (by rw [Category.assoc, lift_snd])).trans h₁).trans
        (.of_eq (((congrArg (barEnds p _ _ ≫ ·) (tensorHom_snd _ _).symm)).trans
          (Category.assoc _ _ _).symm))
  refine AreEquivalentMaps.trans ?_ (((hpair.postcomp σ).postcomp T).trans
    (.of_eq ((Category.assoc _ _ _).trans
      ((Category.assoc _ _ _).trans (congrArg (barEnds p _ _ ≫ ·) rfl)))))
  exact (AreEquivalentMaps.of_eq (congrArg (· ≫ T) (Category.comp_id L').symm)).trans
    ((((AreEquivalentMaps.of_homotopy η hη).precomp L').postcomp T).trans
      (.of_eq (congrArg (· ≫ T) (Category.assoc _ _ _).symm)))

end IsExteriorProduct

end InfinityCat
