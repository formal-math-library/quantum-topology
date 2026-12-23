import Canon.DerivedGeometry.IntegralTransforms.Proofs.RegularBimodule.AlgebraOfFunctor
import Canon.DerivedGeometry.IntegralTransforms.Proofs.RegularBimodule.MarkedActions
import Canon.Lemmas.FoundationalLemmas.RegularBimodule.FromHomotopies
import Canon.Lemmas.LanglandsTheory.RankOne.LeftTensored

/-!
# Sheaves on a stack with the action of the sheaves on its square

Let `X` be a perfect stack over `S`, with its diagonal `δ` to a product `P` of two copies of `X`
over `S`.  The tuples `(P, …, P, X)` are the bimodule of the constant tuples of `X`, and the sheaves
on them are the sheaves on `X`, on which those on `P` act by pullback along the diagonal.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Section 5.

## Main results

* `FurtherNotions.BimoduleTuples.isProductMap_pairing`: mirrored cells go to products.
* `FurtherNotions.BimoduleTuples.exists_isModuleCategory_constantAlgebra`
-/

universe w u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat InfinityCat.PointedTuple
open MonoidalCategory CartesianMonoidalCategory FurtherNotions.AssociatedMap
open CobordismGeneral.FirstVertex CobordismGeneral.Localisation InfinityCat.SpanDescent
open DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.SurfaceTFT FieldTheoryResults.SurfaceTFT

noncomputable section

namespace FurtherNotions.BimoduleTuples

section Positions

universe v

variable {C : Type w} [Category.{v} C] {X P : C} {δ : X ⟶ P}

/-- The projections at mirrored cells lie over the pairing of the cells. -/
theorem nerveHomotopy_pairing {φ₁ φ₂ : P ⟶ X} (h₁ : δ ≫ φ₁ = 𝟙 X) (h₂ : δ ≫ φ₂ = 𝟙 X) :
    nerveHomotopy (Functor.whiskerRight (pairing δ φ₁ φ₂ h₁ h₂) toFinPtd) =
      nerveHomotopy DeltaN.pairing :=
  rfl

/-- Leaving out the marked entry lies over the removal of the marked vertex. -/
theorem nerveHomotopy_skipping : nerveHomotopy (Functor.whiskerRight (skipping δ) toFinPtd) =
    nerveHomotopy (NatTrans.op DeltaN.skipMarked : DeltaN.addMarked.op ⟶ 𝟭 _) ≫
      NDelta.cut.{w} 1 :=
  (nerveHomotopy_comp_nerveMap_eq_whiskerRight
    (NatTrans.op DeltaN.skipMarked : DeltaN.addMarked.op ⟶ 𝟭 _) (DeltaN.cut.{w} 1)).symm

end Positions

/-- The diagram of a left module whose pairs of families are given by a homotopy. -/
theorem moduleDiagram_eq {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} (U : V ⟶ PrLTensor.{w, u})
    {N : NDelta.{u + 1} 1 ⟶
      (selfTensored (pullback.snd q (NDelta.cut.{u + 1} 1)) : SSet.{u + 1})}
    {H : NDelta.{u + 1} 1 ⊗ Δ[1] ⟶ V}
    (hN : MonoidalClosed.uncurry (N ≫ Subcomplex.ι _) ≫ pullback.fst q (NDelta.cut.{u + 1} 1) =
      lift (snd _ _) (fst _ _) ≫ H) :
    moduleDiagram q U N = (LeftStraighten.Family.uliftTensorIso (NDelta.{u} 1) ⦋1⦌).inv ≫
      liftedNerveMap (DeltaN.changeUniverse 1) ▷ Δ[1] ≫ H ≫ U ≫ PrLTensor.inclusion ≫
        CatInftyTimes.product := by
  have h : (β_ (NDelta.{u + 1} 1) (Δ[1] : SSet.{u + 1})).hom ≫
      MonoidalClosed.uncurry (N ≫ Subcomplex.ι _) ≫ pullback.fst q (NDelta.cut.{u + 1} 1) = H := by
    rw [hN, ← Category.assoc]
    exact (congrArg (· ≫ H) (by ext <;> simp)).trans (Category.id_comp H)
  have key : ∀ {A B C D E : SSet.{u + 1}} (a : A ⟶ B) (b : B ⟶ C) (c : C ⟶ D) (d : D ⟶ E),
      a ≫ b ≫ c ≫ d = (a ≫ b ≫ c) ≫ d := fun a b c d => by simp only [Category.assoc]
  exact congrArg (fun r => (LeftStraighten.Family.uliftTensorIso (NDelta.{u} 1) ⦋1⦌).inv ≫
    liftedNerveMap (DeltaN.changeUniverse 1) ▷ Δ[1] ≫ r) ((key _ _ _ _).trans (congrArg (· ≫ _) h))

variable {k : Type u} [CommRing k] {S : Prestack k}

section Pairing

variable {X P : PerfectOver S} {δ : X ⟶ P} {φ₁ φ₂ : P ⟶ X} (h₁ : δ ≫ φ₁ = 𝟙 X) (h₂ : δ ≫ φ₂ = 𝟙 X)

/-- A cell of the double is paired to the cell with the smaller of the two numbers. -/
theorem pairing_eq_some_iff {a : (DeltaN.{u + 2} 1)ᵒᵖ}
    {i : Fin (DeltaN.numCells (DeltaN.double.obj a.unop).shape)}
    {j : Fin (DeltaN.numCells (DeltaN.addMarked.obj a.unop).shape)} :
    DeltaN.pairing.app a i = some j ↔ cellNumber (DeltaN.addMarked.obj a.unop) j =
      min (cellNumber (DeltaN.double.obj a.unop) i)
        (2 * (a.unop.shape 0).len - cellNumber (DeltaN.double.obj a.unop) i) := by
  refine ⟨cellNumber_pairing, fun h => ?_⟩
  obtain ⟨j', hj'⟩ : ∃ j', DeltaN.pairing.app a i = some j' := ⟨_, rfl⟩
  exact hj'.trans (congrArg some
    (cellNumber_injective _ (h.trans (cellNumber_pairing hj').symm)).symm)

/-- **Mirrored cells go to products.**  The projections from the constant tuples of `X` on the
doubles of the intervals show every entry `P` as the product of two entries `X`. -/
theorem isProductMap_pairing (hprod : IsProductOver φ₁.hom φ₂.hom) (a : (DeltaN.{u + 2} 1)ᵒᵖ) :
    IsProductMap ((pairing δ φ₁ φ₂ h₁ h₂).app a) := by
  intro j
  let n := (a.unop.shape 0).len
  have hj : cellNumber (DeltaN.addMarked.obj a.unop) j < n + 1 :=
    cellNumber_lt (DeltaN.addMarked.obj a.unop) j
  have hd : ((DeltaN.double.obj a.unop).shape 0).len = 2 * n + 1 := rfl
  have hi : ∀ i, cellNumber (DeltaN.double.obj a.unop) i < 2 * n + 1 :=
    cellNumber_lt (DeltaN.double.obj a.unop)
  by_cases hm : cellNumber (DeltaN.addMarked.obj a.unop) j = n
  · obtain ⟨i, hin⟩ := exists_cellNumber_eq (DeltaN.double.obj a.unop) (m := n) (by omega)
    refine Or.inl ⟨i, pairing_eq_some_iff.2 ?_, ?_, fun i' h => cellNumber_injective _ ?_⟩
    · change _ = min _ (2 * n - _)
      omega
    · have hb : marked a.unop j = true := decide_eq_true hm
      change IsIso (toSide φ₁ φ₂ _ _ (marked a.unop j))
      rw [hb]
      exact inferInstanceAs (IsIso (𝟙 X))
    · have h' := pairing_eq_some_iff.1 h
      change _ = min _ (2 * n - _) at h'
      change cellNumber (DeltaN.double.obj a.unop) i' = cellNumber (DeltaN.double.obj a.unop) i
      have := hi i'
      omega
  · obtain ⟨i₁, hi₁⟩ := exists_cellNumber_eq (DeltaN.double.obj a.unop)
      (m := cellNumber (DeltaN.addMarked.obj a.unop) j) (by omega)
    obtain ⟨i₂, hi₂⟩ := exists_cellNumber_eq (DeltaN.double.obj a.unop)
      (m := 2 * n - cellNumber (DeltaN.addMarked.obj a.unop) j) (by omega)
    refine Or.inr ⟨i₁, i₂, pairing_eq_some_iff.2 ?_, pairing_eq_some_iff.2 ?_, fun h => ?_, ?_,
      fun i' h => ?_⟩
    · change _ = min _ (2 * n - _)
      omega
    · change _ = min _ (2 * n - _)
      omega
    · rw [h] at hi₁
      omega
    · have hb : marked a.unop j = false := decide_eq_false hm
      change IsProductOver (toSide φ₁ φ₂ n (cellNumber (DeltaN.double.obj a.unop) i₁)
        (marked a.unop j)).hom (toSide φ₁ φ₂ n (cellNumber (DeltaN.double.obj a.unop) i₂)
        (marked a.unop j)).hom
      rw [hb]
      have e₁ : toSide φ₁ φ₂ n (cellNumber (DeltaN.double.obj a.unop) i₁) false = φ₁ :=
        if_pos (by omega)
      have e₂ : toSide φ₁ φ₂ n (cellNumber (DeltaN.double.obj a.unop) i₂) false = φ₂ :=
        if_neg (by omega)
      rw [e₁, e₂]
      exact hprod
    · have h' := pairing_eq_some_iff.1 h
      change _ = min _ (2 * n - _) at h'
      have := hi i'
      refine (le_or_gt (cellNumber (DeltaN.double.obj a.unop) i') n).imp (fun hl => ?_) fun hl => ?_
      · refine cellNumber_injective (DeltaN.double.obj a.unop) ?_
        omega
      · refine cellNumber_injective (DeltaN.double.obj a.unop) ?_
        omega

end Pairing

variable (hS : IsPerfectQC S)
  (Φ : correspondences S ⟶ PrLTensor.{u, u + 1})
  (hΦ : Φ ≫ PrLTensor.proj = correspondencesProj S)
  (hpure : ∀ e : (correspondences S) _⦋1⦌,
    NFin.IsInertEdge ((correspondencesProj S).app _ e) →
    (∀ {x y : SpanShape.{u + 1} 1} (h : x ≤ y), x.last = y.last →
      IsIso (e.1.1.1.map (homOfLE h))) →
    (∀ {x y : SpanShape.{u + 1} 1} (h : x ≤ y) (i : Fin (e.1.1.1.obj x).index.card)
      (j : Fin (e.1.1.1.obj y).index.card) (hij : (e.1.1.1.map (homOfLE h)).index i = some j),
      IsIso ((e.1.1.1.map (homOfLE h)).map i j hij)) →
    IsCoCartesianEdge PrLTensor.proj.{u, u + 1} (Φ.app _ e))
  (htr : commutativeModules.HasTransports PrLTensor.proj.{u, u + 1})
  {X P : PerfectOver S} (δ : X ⟶ P)

/-- Leaving out the marked entry goes to coCartesian edges. -/
theorem isCoCartesianEdge_skipping (x : (NDelta.{u + 2} 1) _⦋0⦌) :
    IsCoCartesianEdge (baseProj hS Φ hΦ hpure)
      (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ homotopy hS Φ hΦ hpure (skipping δ))) := by
  obtain ⟨a, rfl⟩ := (nerveEquiv (C := (DeltaN.{u + 2} 1)ᵒᵖ)).symm.surjective x
  refine (congrArg (IsCoCartesianEdge (baseProj hS Φ hΦ hpure))
    (homotopy_component hS Φ hΦ hpure (skipping δ) a)).mpr ?_
  refine isCoCartesianEdge_tupleModules_of_pure hS Φ hΦ hpure _ (fun j => ?_)
    fun i j h => isIso_back δ _ (Bool.eq_false_of_le_false (marked_le_false h))
  obtain ⟨i, hi⟩ := exists_cellNumber_eq (DeltaN.addMarked.obj a.unop)
    ((cellNumber_lt a.unop j).trans (Nat.lt_succ_self _))
  exact ⟨i, skipping_index_iff.2 hi, fun i' hi' =>
    cellNumber_injective _ ((skipping_index_iff.1 hi').trans hi.symm)⟩

/-- The chains of constant tuples on the doubles of the intervals. -/
theorem chains_doubleTuples (X : PerfectOver S) : chains (doubleTuples X) =
    nerveMap DeltaN.double.op ≫ NDelta.cut.{u + 2} 1 ≫ chains (everywhere X) :=
  rfl

variable {A : {A : NDelta.{u + 2} 1 ⟶ associativeMonoidalTotal (baseProj hS Φ hΦ hpure) //
    IsDeltaAlg (𝟙 _) (associativeMonoidal (baseProj hS Φ hΦ hpure)) A}}
  (hA : A.1 ≫ pullback.fst _ _ =
    NDelta.cut.{u + 2} 1 ≫ algebraSection _ (constantAlgebra hS Φ hΦ hpure X))

include hA in
/-- The values of the algebra of constant tuples at the doubles of the intervals. -/
theorem double_constantAlgebra : chains (doubleTuples X) ≫ tupleModules hS Φ hΦ hpure =
    nerveMap DeltaN.double.op ≫ A.1 ≫ pullback.fst _ _ := by
  refine Eq.trans ?_ (congrArg (fun r => nerveMap DeltaN.double.op ≫ r)
    (hA.trans (congrArg (NDelta.cut.{u + 2} 1 ≫ ·) (algebraSection_algebraOfOperadMap _)))).symm
  refine (congrArg (fun r => r ≫ tupleModules hS Φ hΦ hpure) (chains_doubleTuples X)).trans ?_
  exact (Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _))

variable {δ} {φ₁ φ₂ : P ⟶ X} (h₁ : δ ≫ φ₁ = 𝟙 X) (h₂ : δ ≫ φ₂ = 𝟙 X)
  (hfold : SendsProductsToCoCartesian hS Φ hΦ hpure) (hprod : IsProductOver φ₁.hom φ₂.hom)

include hA h₁ h₂ htr hfold hprod in
/-- **The tuples `(P, …, P, X)` are the bimodule of the constant tuples of `X`.** -/
theorem exists_isRegularBimodule_constantAlgebra :
    ∃ (_ : IsSymmetricMonoidal (baseProj hS Φ hΦ hpure)) (N : _),
      IsRegularBimodule (baseProj hS Φ hΦ hpure) A N ∧
        MonoidalClosed.uncurry (N.1 ≫ Subcomplex.ι _) ≫
            pullback.fst (baseProj hS Φ hΦ hpure) (NDelta.cut.{u + 2} 1) =
          lift (snd _ _) (fst _ _) ≫ homotopy hS Φ hΦ hpure (skipping δ) := by
  have hq := isSymmetricMonoidal_baseProj hS Φ hΦ hpure htr
  refine ⟨hq, FoundationalLemmas.RegularBimodule.exists_regularBimodule_of_homotopies
    (baseProj hS Φ hΦ hpure) _ (homotopy hS Φ hΦ hpure (pairing δ φ₁ φ₂ h₁ h₂))
    (homotopy hS Φ hΦ hpure (skipping δ))
    ?_ ?_ ?_ ?_ ?_ (isCoCartesianEdge_skipping hS Φ hΦ hpure δ)⟩
  · exact (homotopy_proj hS Φ hΦ hpure _).trans (nerveHomotopy_pairing h₁ h₂)
  · exact (ι₀_homotopy hS Φ hΦ hpure _).trans (double_constantAlgebra hS Φ hΦ hpure hA)
  · exact (homotopy_proj hS Φ hΦ hpure _).trans nerveHomotopy_skipping
  · exact (ι₀_homotopy hS Φ hΦ hpure _).trans (ι₁_homotopy hS Φ hΦ hpure _).symm
  · intro x
    obtain ⟨a, rfl⟩ := (nerveEquiv (C := (DeltaN.{u + 2} 1)ᵒᵖ)).symm.surjective x
    exact (congrArg (IsCoCartesianEdge (baseProj hS Φ hΦ hpure))
      (homotopy_component hS Φ hΦ hpure (pairing δ φ₁ φ₂ h₁ h₂) a)).mpr
        (isCoCartesianEdge_tupleModules_of_products hS Φ hΦ hpure htr hfold _
          (isProductMap_pairing h₁ h₂ hprod a))

variable {Φ₀ : correspondences S ⟶ CatInfty.{u + 1}}
  (hΦ₀ : NatEquiv (firstVertex (correspondences S) ≫ Φ₀)
    (diagram (spanDiagramsOver.sectionsFunctor (sheaves S) PointedTuple.toFinPtd)
      fun _ => spanDiagrams.quasicategory_sectionsFunctor quasicategory_sheaves _))
  (hΦF : AreNaturallyEquivalent (Φ ≫ PrLTensor.inclusion ≫ CatInftyTimes.product) Φ₀)

variable (δ) in
include hΦ₀ hΦF in
/-- **The bimodule of the constant tuples is the sheaves on `X`**, on which the sheaves on `P` act
by pullback. -/
theorem isModuleCategory_skipping
    {N : NDelta.{u + 2} 1 ⟶ (selfTensored (pullback.snd (baseProj hS Φ hΦ hpure)
      (NDelta.cut.{u + 2} 1)) : SSet.{u + 2})}
    (hN : MonoidalClosed.uncurry (N ≫ Subcomplex.ι _) ≫
        pullback.fst (baseProj hS Φ hΦ hpure) (NDelta.cut.{u + 2} 1) =
      lift (snd _ _) (fst _ _) ≫ homotopy hS Φ hΦ hpure (skipping δ)) :
    IsModuleCategory (moduleDiagram (baseProj hS Φ hΦ hpure) (toPresentable hS Φ hΦ hpure) N)
      (associativeMonoidal (qcProj (stackOf P)))
      (leftModuleOfFunctor.toAlgebra (associativeMonoidal (qcProj (stackOf X)))
        (qcMonoidalPullback ((PerfectOver.forget S).map δ))) := by
  have hl := LanglandsTheory.RankOne.isLeftTensored_leftModuleOfFunctor
    (FurtherTheory.isDeltaMonoidal_qc (stackOf P)) (FurtherTheory.isDeltaMonoidal_qc (stackOf X))
    (isMonoidalFunctor_qcMonoidalPullback (isCoCartesianFamily_simplicialModuleFamilyProj k)
      ((PerfectOver.forget S).map δ))
  refine ⟨hl, isAssociatedMap_of_strictActions (G := (DeltaN.changeUniverse.{u + 2, u + 1} 1).prod
      (𝟭 (Fin 2)) ⋙ levels (skipping δ) ⋙ catObjFunctor (sheaves S) quasicategory_sheaves) rfl
    hl.isCoCartesianFibration hl.isDeltaMonoidal.isCoCartesianFibration hl.isCoCartesianEdge_map
    (markedAction δ) (algebraAction P) (fun i => ?_) ?_⟩
  · have h : (pairTuples δ).map (𝟙 ((DeltaN.changeUniverse.{u + 2, u + 1} 1).obj i)) ≫
        (skipping δ).app _ = (skipping δ).app _ :=
      (congrArg (· ≫ _) ((pairTuples δ).map_id _)).trans (Category.id_comp _)
    refine Eq.trans ?_ (moduleAct_toAlgebra (algebraAction P) (algebraAction X)
      (valuesMap (skipping δ)) (fillingValues δ) (algebraAction_natural δ)
      (skippingValues_comp δ) i).symm
    exact congrArg (fun r => (sheaves S).map r ▷ nerve (Under i) ≫ (algebraAction P).act i) h
  · refine (congrArg (fun D => AreNaturallyEquivalent D _) (moduleDiagram_eq
      (toPresentable hS Φ hΦ hpure) hN)).mpr ?_
    exact areNaturallyEquivalent_homotopy hS Φ hΦ hpure (skipping δ) hΦ₀ hΦF
      (DeltaN.changeUniverse.{u + 2, u + 1} 1)

include hA h₁ h₂ htr hfold hprod hΦ₀ hΦF in
/-- **The algebra of the constant tuples as a bimodule over itself** is the sheaves on `X`, on which
those on `P = X ×_S X` act by pullback along the diagonal. -/
theorem exists_isModuleCategory_constantAlgebra :
    ∃ (_ : IsSymmetricMonoidal (baseProj hS Φ hΦ hpure)) (N : _),
      IsRegularBimodule (baseProj hS Φ hΦ hpure) A N ∧
        IsModuleCategory (moduleDiagram (baseProj hS Φ hΦ hpure) (toPresentable hS Φ hΦ hpure) N.1)
          (associativeMonoidal (qcProj (stackOf P)))
          (leftModuleOfFunctor.toAlgebra (associativeMonoidal (qcProj (stackOf X)))
            (qcMonoidalPullback ((PerfectOver.forget S).map δ))) :=
  let ⟨hq, N, hN, hN'⟩ := exists_isRegularBimodule_constantAlgebra hS Φ hΦ hpure htr hA h₁ h₂
    hfold hprod
  ⟨hq, N, hN, isModuleCategory_skipping hS Φ hΦ hpure δ hΦ₀ hΦF hN'⟩

end FurtherNotions.BimoduleTuples

end
