import Canon.Bridge.Proofs.InfinityCat.ExteriorProduct.EquivalenceLifting
import Canon.Bridge.Proofs.InfinityCat.ExteriorProduct.FibreTransformations
import Canon.Bridge.Proofs.InfinityCat.ExteriorProduct.MarkedArrowComparison
import Canon.InfinityCat.ExteriorProduct
import Canon.Lemmas.InfinityCat.CoCartesianFibreProduct
import Canon.Lemmas.InfinityCat.FibrewiseTrivialFibration

/-!
# Squares of the exterior product over the pairs of their sides

In a monoidal infinity-category a square of families over `[n + 2]`, over `[n + 1]` twice and over
`[n]` amounts to its two sides into the family over `[n]`: both are given by `n + 2` objects.

## Main results

* `InfinityCat.exteriorSquares.rlp_toPairs`: the squares are trivially fibred over the pairs of
  their sides.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed SSet

namespace InfinityCat

/-- The fibres of a fibre product over the base form a fibre product. -/
theorem isPullback_fibreMap {P X Y Z S : SSet.{u}} {t : P ⟶ X} {w : P ⟶ Y} {u : X ⟶ Z}
    {v : Y ⟶ Z} (sq : IsPullback t w u v) {qP : P ⟶ S} {qX : X ⟶ S} {qY : Y ⟶ S} {qZ : Z ⟶ S}
    (ht : t ≫ qX = qP) (hw : w ≫ qY = qP) (hu : u ≫ qZ = qX) (hv : v ≫ qZ = qY) (s : S _⦋0⦌) :
    IsPullback (fibreMap t ht s) (fibreMap w hw s) (fibreMap u hu s) (fibreMap v hv s) := by
  refine IsPullback.mk' ?_ (fun T φ φ' h₁ h₂ => ?_) fun T a b hab => ?_
  · rw [← cancel_mono (fibre qZ s).ι]
    simp only [fibreMap, Category.assoc, Subcomplex.lift_ι, Subcomplex.lift_ι_assoc, sq.w]
  · rw [← cancel_mono (fibre qP s).ι]
    refine sq.hom_ext ?_ ?_
    · simpa only [fibreMap, Category.assoc, Subcomplex.lift_ι] using
        congrArg (· ≫ (fibre qX s).ι) h₁
    · simpa only [fibreMap, Category.assoc, Subcomplex.lift_ι] using
        congrArg (· ≫ (fibre qY s).ι) h₂
  · have hab' : (a ≫ (fibre qX s).ι) ≫ u = (b ≫ (fibre qY s).ι) ≫ v := by
      simpa only [fibreMap, Category.assoc, Subcomplex.lift_ι] using
        congrArg (· ≫ (fibre qZ s).ι) hab
    refine ⟨Subcomplex.lift (sq.lift _ _ hab') (range_le_fibre qP s _ ?_), ?_, ?_⟩
    · rw [← ht, sq.lift_fst_assoc, Category.assoc, fibre_ι_comp, comp_const]
    · rw [← cancel_mono (fibre qX s).ι, Category.assoc, fibreMap, Subcomplex.lift_ι,
        ← Category.assoc, Subcomplex.lift_ι, sq.lift_fst]
    · rw [← cancel_mono (fibre qY s).ι, Category.assoc, fibreMap, Subcomplex.lift_ι,
        ← Category.assoc, Subcomplex.lift_ι, sq.lift_snd]

/-- A product of a trivial fibration with an object is a trivial fibration. -/
theorem rlp_whiskerRight {X Y : SSet.{u}} {f : X ⟶ Y}
    (hf : (MorphismProperty.monomorphisms SSet.{u}).rlp f) (T : SSet.{u}) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (f ▷ T) := by
  intro A K i hi
  refine ⟨fun {a b} sq => ?_⟩
  have := hf i hi
  have sq' : CommSq (a ≫ fst X T) i f (b ≫ fst Y T) :=
    ⟨by rw [← reassoc_of% sq.w, Category.assoc, whiskerRight_fst]⟩
  refine ⟨⟨⟨lift sq'.lift (b ≫ snd Y T), ?_, ?_⟩⟩⟩
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, sq'.fac_left]
    · rw [Category.assoc, lift_snd, ← reassoc_of% sq.w, whiskerRight_snd]
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, whiskerRight_fst, lift_fst_assoc, sq'.fac_right]
    · rw [Category.assoc, whiskerRight_snd, lift_snd]

namespace exteriorSquares

variable {E : SSet.{u}} {qE : E ⟶ NDelta.{u} 1}

/-- The pairs of sides with one end. -/
noncomputable abbrev pairs (qE : E ⟶ NDelta.{u} 1) : SSet.{u} :=
  pullback (rightSelfTensored.toOperad qE) (selfTensored.toOperad qE)

/-- The map of the pairs of sides to the base. -/
noncomputable abbrev pairsToBase (qE : E ⟶ NDelta.{u} 1) : pairs qE ⟶ NDelta.{u} 1 :=
  pullback.snd _ _ ≫ selfTensored.toBase qE

/-- The pairs of sides lie over the base through either side. -/
theorem fst_toBase :
    pullback.fst _ _ ≫ rightSelfTensored.toBase qE = pairsToBase qE :=
  pullback.condition_assoc (f := rightSelfTensored.toOperad qE) qE

section

variable (hE : IsCoCartesianFibration qE)
include hE

/-- The sides of a square of families with coCartesian arrows are a pair of sides. -/
noncomputable abbrev toPairs :
    (rightSelfTensored (selfTensored.toBase qE) : SSet.{u}) ⟶ pairs qE :=
  markedArrows.compare (selfTensored.toOperad qE) qE NDelta.markedFirstArrow.{u}
    fun _ he => selfTensored.isCoCartesianEdge_toOperad_of_toBase hE he

/-- The sides of a square lie over its base. -/
theorem toPairs_toBase :
    toPairs hE ≫ pairsToBase qE = rightSelfTensored.toBase (selfTensored.toBase qE) :=
  markedArrows.compare_snd_comp _ _ _ _

/-- The first side of a square sees the marked source. -/
theorem toPairs_fst_source :
    toPairs hE ≫ pullback.fst _ _ ≫ rightSelfTensored.source qE =
      rightSelfTensored.source (selfTensored.toBase qE) ≫ selfTensored.toOperad qE := by
  refine (pullback.lift_fst_assoc _ _ _ _).trans ?_
  refine ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ arrowEnd E 0) (Subcomplex.lift_ι _ _))).trans ?_
  exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (map_arrowEnd _ 0))).trans
    (Category.assoc _ _ _).symm

/-- The second side of a square is its end. -/
theorem toPairs_snd :
    toPairs hE ≫ pullback.snd _ _ = rightSelfTensored.toOperad (selfTensored.toBase qE) :=
  pullback.lift_snd _ _ _

/-- The pairs of sides form a coCartesian fibration. -/
theorem isCoCartesianFibration_pairsToBase : IsCoCartesianFibration (pairsToBase qE) := by
  have : InnerFibration (selfTensored.toOperad qE) :=
    @markedArrows.innerFibration_target _ _ _ qE _ NDelta.markedArrow_arrowEnd_one hE.1
  rw [← fst_toBase]
  exact isCoCartesianFibration_fibreProduct (IsPullback.of_hasPullback _ _).flip rfl rfl
    (rightSelfTensored.isCoCartesianFibration_toBase hE)
    (selfTensored.isCoCartesianFibration_toBase hE) hE
    (fun _ he => rightSelfTensored.isCoCartesianEdge_toOperad hE he)
    (fun _ he => selfTensored.isCoCartesianEdge_toOperad_of_toBase hE he)
    fun s => selfTensored.isIsofibration_fibreMap_toOperad hE s

/-- Taking sides preserves coCartesian edges. -/
theorem isCoCartesianEdge_toPairs {e : (rightSelfTensored (selfTensored.toBase qE) : SSet.{u}) _⦋1⦌}
    (he : IsCoCartesianEdge (rightSelfTensored.toBase (selfTensored.toBase qE)) e) :
    IsCoCartesianEdge (pairsToBase qE) ((toPairs hE).app _ e) := by
  have : InnerFibration (selfTensored.toOperad qE) :=
    @markedArrows.innerFibration_target _ _ _ qE _ NDelta.markedArrow_arrowEnd_one hE.1
  have hS := selfTensored.isCoCartesianFibration_toBase hE
  rw [← fst_toBase]
  refine isCoCartesianEdge_fibreProduct (qY := selfTensored.toBase qE)
    (IsPullback.of_hasPullback _ _).flip rfl hE.1
    (fun _ h => selfTensored.isCoCartesianEdge_toOperad_of_toBase hE h) ?_ ?_
  · rw [← NatTrans.comp_app_apply, toPairs_snd]
    exact rightSelfTensored.isCoCartesianEdge_toOperad hS he
  · refine rightSelfTensored.isCoCartesianEdge_toBase hE ?_
    rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, toPairs_fst_source,
      NatTrans.comp_app_apply]
    exact selfTensored.isCoCartesianEdge_toOperad_of_toBase hE
      (rightSelfTensored.isCoCartesianEdge_source hS he)

end

/-- The edge out of `[n + 2]` that leaves out the first vertex and keeps the marked last one. -/
theorem ihomEdge_addMarked_markedFirstArrow (n : ℕ) :
    ihomEdge (((ihom (Δ[1] : SSet.{u})).map NDelta.addMarked).app _
        (NDelta.markedFirstArrow.{u}.app _ (NDelta.pt fun _ => ⦋n⦌))) =
      (NDelta.edgeOfHom (SimplexCategory.δ (0 : Fin (n + 3)) : ⦋n + 1⦌ ⟶ ⦋n + 2⦌)).edge := by
  rw [ihomEdge_map_app, NDelta.ihomEdge_markedFirstArrow]
  refine (nerveMap_app_mk₁ (F := DeltaN.addMarked.{u}.op)
    (DeltaN.ofHom.{u} (SimplexCategory.δ (0 : Fin (n + 2)) : ⦋n⦌ ⟶ ⦋n + 1⦌)).op).trans ?_
  refine congrArg (fun g : DeltaN.of.{u} (fun _ : Fin 1 => ⦋n + 1⦌) ⟶
    DeltaN.of (fun _ : Fin 1 => ⦋n + 2⦌) => ComposableArrows.mk₁ g.op) (funext fun k => ?_)
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
  change (SimplexCategory.addTop.map (SimplexCategory.δ (0 : Fin (n + 2)))).toOrderHom i =
    (0 : Fin (n + 3)).succAbove i
  induction i using Fin.lastCases with
  | last =>
    rw [Fin.succAbove_zero]
    exact (SimplexCategory.addTop_map_apply_last _).trans (Fin.succ_last _).symm
  | cast i =>
    refine (SimplexCategory.addTop_map_apply_castSucc _ i).trans ?_
    rw [Fin.succAbove_zero]
    exact (congrArg Fin.castSucc (Fin.succAbove_zero ▸ rfl :
      (SimplexCategory.δ (0 : Fin (n + 2))).toOrderHom i = i.succ)).trans (Fin.castSucc_succ i).symm

variable (qE) in
/-- A square over `[n]` as its family over `[n + 2]`. -/
noncomputable abbrev fibreFamily (n : ℕ) :
    (fibre (rightSelfTensored.toBase (selfTensored.toBase qE)) (NDelta.pt fun _ => ⦋n⦌) :
      SSet.{u}) ⟶ fibre qE (NDelta.pt fun _ => ⦋n + 2⦌) :=
  rightSelfTensored.fibreSource (selfTensored.toBase qE) n ≫ selfTensored.fibreSource qE (n + 1)

section

variable (hE : IsCoCartesianFibration qE) (n : ℕ)
include hE

/-- The map of squares over `[n]` to the pairs of their sides. -/
noncomputable abbrev fibreToPairs :
    (fibre (rightSelfTensored.toBase (selfTensored.toBase qE)) (NDelta.pt fun _ => ⦋n⦌) :
      SSet.{u}) ⟶ fibre (pairsToBase qE) (NDelta.pt fun _ => ⦋n⦌) :=
  fibreMap (toPairs hE) (toPairs_toBase hE) _

/-- The family of the first side of a square is its family with the last entry left out. -/
theorem areEquivalentMaps_fibreToPairs_fst
    {F : (fibre qE (NDelta.pt fun _ => ⦋n + 2⦌) : SSet.{u}) ⟶
      fibre qE (NDelta.pt fun _ => ⦋n + 1⦌)}
    (hF : IsAssociatedFunctor qE
      (NDelta.edgeOfHom (SimplexCategory.δ (Fin.last (n + 2)) : ⦋n + 1⦌ ⟶ ⦋n + 2⦌)) F) :
    AreEquivalentMaps
      ((fibreToPairs hE n ≫ fibreMap (pullback.fst _ _) fst_toBase _) ≫
        rightSelfTensored.fibreSource qE n) (fibreFamily qE n ≫ F) := by
  have e : (fibreToPairs hE n ≫ fibreMap (pullback.fst _ _) fst_toBase _) ≫
      rightSelfTensored.fibreSource qE n =
      rightSelfTensored.fibreSource (selfTensored.toBase qE) n ≫
        fibreMap (selfTensored.toOperad qE) (rfl : _ = selfTensored.toBase qE)
          (NDelta.pt fun _ => ⦋n + 1⦌) := by
    rw [← cancel_mono (fibre qE (NDelta.pt fun _ => ⦋n + 1⦌)).ι]
    ext Δ x
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (toPairs_fst_source hE) Δ) x.1
  rw [e, fibreFamily, Category.assoc]
  exact (selfTensored.areEquivalentMaps_toOperad hE (n + 1) hF).precomp _

/-- The family of the second side of a square is its family with the first entry left out. -/
theorem areEquivalentMaps_fibreToPairs_snd
    {H : (fibre qE (NDelta.pt fun _ => ⦋n + 2⦌) : SSet.{u}) ⟶
      fibre qE (NDelta.pt fun _ => ⦋n + 1⦌)}
    (hH : IsAssociatedFunctor qE
      (NDelta.edgeOfHom (SimplexCategory.δ (0 : Fin (n + 3)) : ⦋n + 1⦌ ⟶ ⦋n + 2⦌)) H) :
    AreEquivalentMaps
      (fibreToPairs hE n ≫ fibreMap (pullback.snd _ _) (rfl : _ = pairsToBase qE) _ ≫
        selfTensored.fibreSource qE n) (fibreFamily qE n ≫ H) := by
  let R := fibre (rightSelfTensored.toBase (selfTensored.toBase qE)) (NDelta.pt fun _ => ⦋n⦌)
  obtain ⟨T, hT, hT₀, hT₁⟩ := exists_transformation qE
    ((R.ι ≫ (rightSelfTensored (selfTensored.toBase qE)).ι) ≫
      (ihom (Δ[1] : SSet.{u})).map (selfTensored.source qE))
    _ (ihomEdge_addMarked_markedFirstArrow n)
    (by
      rw [Category.assoc, ← Functor.map_comp, selfTensored.source_comp, Functor.map_comp,
        Category.assoc, ← Category.assoc (rightSelfTensored (selfTensored.toBase qE)).ι,
        rightSelfTensored.ι_map, Category.assoc, ← Category.assoc R.ι, fibre_ι_comp,
        const_comp]
      rfl)
    fun y => by
      rw [NatTrans.comp_app_apply, ihomEdge_map_app]
      exact selfTensored.isCoCartesianEdge_source hE
        (rightSelfTensored.isCoCartesianEdge_vertex y.1)
  refine hH.areEquivalentMaps_of_transformation hE hT ?_ ?_
  · rw [hT₀, Category.assoc, map_arrowEnd]
    ext Δ x
    rfl
  · rw [hT₁, Category.assoc, map_arrowEnd]
    ext Δ x
    exact congrArg ((selfTensored.source qE).app Δ)
      (ConcreteCategory.congr_hom (NatTrans.congr_app (toPairs_snd hE) Δ) x.1).symm

end

/-- Leaving out the first vertex and keeping the last cell keeps the last cell. -/
theorem areEquivalentMaps_skipFirst_last (hE : IsCoCartesianFibration qE) (n : ℕ)
    {H : (fibre qE (NDelta.pt fun _ => ⦋n + 2⦌) : SSet.{u}) ⟶
      fibre qE (NDelta.pt fun _ => ⦋n + 1⦌)}
    {G : (fibre qE (NDelta.pt fun _ => ⦋n + 1⦌) : SSet.{u}) ⟶ fibre qE (NDelta.corolla 1)}
    {G' : (fibre qE (NDelta.pt fun _ => ⦋n + 2⦌) : SSet.{u}) ⟶ fibre qE (NDelta.corolla 1)}
    (hH : IsAssociatedFunctor qE
      (NDelta.edgeOfHom (SimplexCategory.δ (0 : Fin (n + 3)) : ⦋n + 1⦌ ⟶ ⦋n + 2⦌)) H)
    (hG : IsAssociatedFunctor qE (NDelta.edgeOfHom (SimplexCategory.mkOfSucc (Fin.last n))) G)
    (hG' : IsAssociatedFunctor qE
      (NDelta.edgeOfHom (SimplexCategory.mkOfSucc (Fin.last (n + 1)))) G') :
    AreEquivalentMaps (H ≫ G) G' := by
  refine IsAssociatedFunctor.areEquivalentMaps_comp hE hH hG ?_
  have e : (DeltaN.ofHom.{u} (SimplexCategory.δ (0 : Fin (n + 3)) : ⦋n + 1⦌ ⟶ ⦋n + 2⦌)).op ≫
      (DeltaN.ofHom.{u} (SimplexCategory.mkOfSucc (Fin.last n))).op =
        (DeltaN.ofHom.{u} (SimplexCategory.mkOfSucc (Fin.last (n + 1)))).op := by
    refine congrArg Quiver.Hom.op (funext fun _ => SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun i => ?_)))
    change (0 : Fin (n + 3)).succAbove ((SimplexCategory.mkOfSucc (Fin.last n)).toOrderHom i) = _
    rw [Fin.succAbove_zero]
    fin_cases i
    · exact (Fin.succ_castSucc _).trans (congrArg Fin.castSucc (Fin.succ_last n))
    · exact Fin.succ_last (n + 1)
  exact (congrArg (fun g => IsAssociatedFunctor qE (nerve.edgeMk g) G') e).mpr hG'

/-- On each fibre the squares are equivalent to the pairs of their sides. -/
theorem isCategoricalEquivalence_fibreToPairs (hE : IsDeltaMonoidal 1 qE) (n : ℕ) :
    IsCategoricalEquivalence_o (fibreToPairs hE.isCoCartesianFibration n) := by
  have hc := hE.isCoCartesianFibration
  have := hc.1
  have hS := selfTensored.isCoCartesianFibration_toBase hc
  have := hS.1
  have := (rightSelfTensored.isCoCartesianFibration_toBase hc).1
  have := (rightSelfTensored.isCoCartesianFibration_toBase hS).1
  have := (isCoCartesianFibration_pairsToBase hc).1
  have := fun s => quasicategory_fibre qE s
  have : ∀ s, Quasicategory (fibre (selfTensored.toOperad qE ≫ qE) s : SSet.{u}) :=
    fun s => quasicategory_fibre (selfTensored.toBase qE) s
  have := fun s => quasicategory_fibre (selfTensored.toBase qE) s
  have := quasicategory_fibre (rightSelfTensored.toBase qE) (NDelta.pt fun _ => ⦋n⦌)
  have := quasicategory_fibre (pairsToBase qE) (NDelta.pt fun _ => ⦋n⦌)
  have := quasicategory_fibre (rightSelfTensored.toBase (selfTensored.toBase qE))
    (NDelta.pt fun _ => ⦋n⦌)
  obtain ⟨F, hF⟩ := hc.exists_isAssociatedFunctor
    (NDelta.edgeOfHom (SimplexCategory.δ (Fin.last (n + 2)) : ⦋n + 1⦌ ⟶ ⦋n + 2⦌))
  obtain ⟨H, hH⟩ := hc.exists_isAssociatedFunctor
    (NDelta.edgeOfHom (SimplexCategory.δ (0 : Fin (n + 3)) : ⦋n + 1⦌ ⟶ ⦋n + 2⦌))
  obtain ⟨G, hG⟩ := hc.exists_isAssociatedFunctor
    (NDelta.edgeOfHom (SimplexCategory.mkOfSucc (Fin.last n)))
  obtain ⟨G', hG'⟩ := hc.exists_isAssociatedFunctor
    (NDelta.edgeOfHom (SimplexCategory.mkOfSucc (Fin.last (n + 1))))
  have := fun s => quasicategory_tensor (X := (fibre qE s : SSet.{u}))
    (Y := (fibre qE (NDelta.corolla 1) : SSet.{u}))
  have := quasicategory_tensor
    (X := (fibre (rightSelfTensored.toBase qE) (NDelta.pt fun _ => ⦋n⦌) : SSet.{u}))
    (Y := (fibre qE (NDelta.corolla 1) : SSet.{u}))
  refine (selfTensored.isIsofibration_fibreMap_toOperad hc
    (NDelta.pt fun _ => ⦋n⦌)).isCategoricalEquivalence_of_isPullback
      (selfTensored.isCategoricalEquivalence_toOperad_last hE n hG)
      (isPullback_fibreMap (IsPullback.of_hasPullback _ _) fst_toBase rfl rfl rfl _) ?_
  refine (isCategoricalEquivalence_of_rlp (rlp_whiskerRight
    (rightSelfTensored.rlp_fibreSource hc n) _)).of_comp ?_
  refine ((((isCategoricalEquivalence_of_rlp
    (rightSelfTensored.rlp_fibreSource hS n)).comp (isCategoricalEquivalence_of_rlp
      (selfTensored.rlp_fibreSource hc (n + 1)))).comp
        (hE.isCategoricalEquivalence_splitLast (n + 1) hF hG'))).congr_areEquivalentMaps
    (SatakeTheory.QuasicategoryFacts.areEquivalentMaps_prod ?_ ?_)
  · simp only [Category.assoc]
    erw [lift_fst, whiskerRight_fst, lift_fst_assoc]
    exact (areEquivalentMaps_fibreToPairs_fst hc n hF).symm
  · simp only [Category.assoc]
    erw [lift_snd, whiskerRight_snd, lift_snd]
    refine (AreEquivalentMaps.trans ?_ (((areEquivalentMaps_fibreToPairs_snd hc n hH).postcomp
      G).trans ?_)).symm
    · exact .of_eq (by simp only [Category.assoc]; rfl)
    · refine (AreEquivalentMaps.of_eq (Category.assoc _ H G)).trans ?_
      exact (areEquivalentMaps_skipFirst_last hc n hH hG hG').precomp _

/-- The squares are trivially fibred over the pairs of their sides. -/
theorem rlp_toPairs (hE : IsDeltaMonoidal 1 qE) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (toPairs hE.isCoCartesianFibration) := by
  have hc := hE.isCoCartesianFibration
  have := hc.1
  have := quasicategory_nDelta_one.{u}
  have hS := selfTensored.isCoCartesianFibration_toBase hc
  have : InnerFibration (selfTensored.toOperad qE) :=
    @markedArrows.innerFibration_target _ _ _ qE _ NDelta.markedArrow_arrowEnd_one hc.1
  have : InnerFibration (toPairs hc) := markedArrows.innerFibration_compare _ _ _ _
  refine rlp_monomorphisms_of_fibrewise (toPairs_toBase hc)
    (rightSelfTensored.isCoCartesianFibration_toBase hS) (isCoCartesianFibration_pairsToBase hc)
    (fun e he => isCoCartesianEdge_toPairs hc he) fun s => ?_
  obtain ⟨n, rfl⟩ := NDelta.exists_eq_pt s
  have hiso := markedArrows.isIsofibration_fibreMap_compare (selfTensored.toOperad qE) qE
    NDelta.markedFirstArrow.{u} (fun _ he => selfTensored.isCoCartesianEdge_toOperad_of_toBase hc he)
    hc.1 (fun t => selfTensored.isIsofibration_fibreMap_toOperad hc t)
    (rightSelfTensored.isCoCartesianFibration_toBase hS)
    (isCoCartesianFibration_pairsToBase hc).1
    (fun _ he => rightSelfTensored.isCoCartesianEdge_toBase hS he) (NDelta.pt fun _ => ⦋n⦌)
  have := hiso.1
  have := hiso.2.1
  exact hiso.rlp_monomorphisms_of_isCategoricalEquivalence
    (isCategoricalEquivalence_fibreToPairs hE n)

end exteriorSquares

end InfinityCat
