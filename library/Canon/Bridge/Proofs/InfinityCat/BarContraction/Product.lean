import Canon.Bridge.Proofs.InfinityCat.BarContraction.Shift
import Canon.Bridge.Proofs.InfinityCat.ExteriorProduct.Cocontinuous
import Canon.Lemmas.InfinityCat.CoCartesianHomotopyUnique
import Canon.Lemmas.InfinityCat.TrivialFibrationSpan

/-!
# Transport along the last vertices is an exterior product

For a monoidal functor `f : A ⟶ B` an exterior product of the identity of `B` and of `f` on the
bar construction with a regular module is, after the shift, the transport along the last vertices
followed by keeping the marked entry.

## Main results

* `InfinityCat.DeltaN.whiskerRight_lastVertex`: the base of that transport is the outer interval.
* `InfinityCat.functorBar.areNaturallyEquivalent_transport`: the comparison.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

namespace DeltaN

/-- The last vertex with a first vertex added is the outer interval. -/
theorem whiskerRight_lastVertex :
    nerveHomotopy lastVertex.{u} ≫ NDelta.addMarkedFirst.{u} =
      nerveHomotopy (NatTrans.op outerInterval.{u} :
        (addMarkedFirst.{u} ⋙ addMarked.{u}).op ⟶ _) := by
  refine (nerveHomotopy_whiskerRight lastVertex addMarkedFirst.{u}.op).trans
    (nerveHomotopy_congr addMarkedFirst_addMarked.{u}.symm
      (CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq
        (addMarkedFirst.{u}.op.map_id _))
      fun X => heq_of_eq (Quiver.Hom.unop_inj (funext fun k => ?_)))
  ext i : 3
  fin_cases i <;> rfl

end DeltaN

namespace functorBar

variable {A B : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {qB : B ⟶ NDelta.{u} 1} {f : A ⟶ B}
  {β : functorBar qB p f (𝟙 A) ⟶ exteriorSquares.pairs qB}

/-- **Transport along the last vertices is an exterior product.** -/
theorem areNaturallyEquivalent_transport (hB : IsDeltaMonoidal 1 qB)
    (hf : IsMonoidalFunctor p qB f) (hp : IsCoCartesianFibration p)
    (hβ : β ≫ exteriorSquares.pairsToArrows qB = functorBar.sides qB p f (𝟙 A) (𝟙 B) f)
    {μ : pullback (rightModuleOfFunctor.toAlgebra qB f ≫ p) (nerveMap DeltaN.addMarked.{u}.op) ⟶
      fibre (rightModuleOfFunctor.toAlgebra qB f ≫ p) (NDelta.pt fun _ => ⦋0⦌)}
    {h : pullback (rightModuleOfFunctor.toAlgebra qB f ≫ p) (nerveMap DeltaN.addMarked.{u}.op) ⊗
      Δ[1] ⟶ rightModuleOfFunctor qB f}
    (hhp : h ≫ rightModuleOfFunctor.toAlgebra qB f ≫ p =
      pullback.snd _ _ ▷ Δ[1] ≫ nerveHomotopy DeltaN.lastVertex)
    (hhc : ∀ v, IsCoCartesianEdge (rightModuleOfFunctor.toAlgebra qB f ≫ p)
      (SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ h)))
    (hh₀ : ι₀ ≫ h = pullback.fst _ _) (hh₁ : ι₁ ≫ h = μ ≫ (fibre _ _).ι)
    {P : functorBar qB p f (𝟙 A) ⟶ (deltaUnderlying 1 qB : SSet.{u})}
    (hP : IsExteriorProduct qB p qB f (𝟙 A) (𝟙 B) f p P) :
    AreNaturallyEquivalent
      (shift hβ hB.isCoCartesianFibration ≫ μ ≫ fibreMapTo (rightModuleOfFunctor.source qB f)
        (rightModuleOfFunctor.source_comp hf.1) (NDelta.addMarkedFirst_pt 0))
      (pullback.fst β (exteriorSquares.toPairs hB.isCoCartesianFibration) ≫ P) := by
  have hc := hB.isCoCartesianFibration
  have := quasicategory_nDelta_one.{u}
  have := hc.1
  have : Quasicategory B := quasicategory_of_innerFibration qB
  let S := selfTensored.toBase qB
  let π := pullback.fst β (exteriorSquares.toPairs hc)
  let sd := functorBar.sides qB p f (𝟙 A) (𝟙 B) f
  let W := pullback sd (exteriorSquares.sides qB)
  let w : W ⟶ exteriorSquares qB := pullback.snd sd (exteriorSquares.sides qB)
  let κ : W ⟶ pullback β (exteriorSquares.toPairs hc) :=
    pullback.lift (pullback.fst sd (exteriorSquares.sides qB)) (w ≫ pullback.snd _ _) (by
      refine exteriorSquares.pairs_hom_ext ?_
      simp only [Category.assoc, hβ, ← exteriorSquares.sides_eq hc]
      exact pullback.condition)
  have hκπ : κ ≫ π = pullback.fst _ _ := pullback.lift_fst _ _ _
  have hκs : κ ≫ pullback.snd _ _ = w ≫ pullback.snd _ _ := pullback.lift_snd _ _ _
  let Sh := shift hβ hc
  -- the transport of the whole family, and the tensor product of the square
  let F : W ⊗ Δ[1] ⟶ B := (κ ≫ Sh) ▷ Δ[1] ≫ h ≫ rightModuleOfFunctor.source qB f
  let F' : W ⊗ Δ[1] ⟶ B := ofPath (w ≫ pullback.fst _ _ ≫ (coCartesianArrows qB).ι)
  have hcond₀ := (pullback.condition : pullback.fst _ _ ≫ _ = (pullback.snd _ _ :
    exteriorSquares qB ⟶ _) ≫ _) =≫ fst _ _
  have hcond₁ := (pullback.condition : pullback.fst _ _ ≫ _ = (pullback.snd _ _ :
    exteriorSquares qB ⟶ _) ≫ _) =≫ snd _ _
  simp only [Category.assoc, lift_fst, lift_snd] at hcond₀ hcond₁
  have hbase : w ≫ pullback.snd _ _ ≫ rightSelfTensored.toBase S =
      κ ≫ Sh ≫ pullback.snd _ _ := by
    exact ((reassoc_of% hκs) _).symm.trans (congrArg (κ ≫ ·) (snd_toBase hβ hc hf))
  have hF₀ : ι₀ ≫ F' = ι₀ ≫ F := by
    rw [ι₀_ofPath, ι₀_comp_assoc, reassoc_of% hh₀]
    simp only [Category.assoc]
    rw [hcond₀]
    simp only [rightModuleOfFunctor.source]
    rw [reassoc_of% (shift_fst_snd hβ hc), reassoc_of% hκs]
    simp only [rightSelfTensored.source]
    rw [reassoc_of% (exteriorSquares.topSide_ι hc)]
    simp only [Category.assoc, map_arrowEnd]
    rfl
  have hFb : F' ≫ qB = F ≫ qB := by
    rw [ofPath_comp_map, Category.assoc, Category.assoc, hcond₁, reassoc_of% hbase]
    have hout : ofPath (NDelta.outerArrow.{u}) = nerveHomotopy (NatTrans.op DeltaN.outerInterval :
        (DeltaN.addMarkedFirst.{u} ⋙ DeltaN.addMarked.{u}).op ⟶ _) := ofPath_toPath _
    refine ((ofPath_comp _ _).trans
      (congrArg (_ ≫ ·) (hout.trans DeltaN.whiskerRight_lastVertex.symm))).trans ?_
    simp only [F, Category.assoc, rightModuleOfFunctor.source_comp hf.1, comp_whiskerRight_assoc]
    exact congrArg (fun m => κ ▷ Δ[1] ≫ Sh ▷ Δ[1] ≫ m ≫ NDelta.addMarkedFirst) hhp.symm
  obtain ⟨c, c₀, c₁, -, hci⟩ := hc.exists_invertible_between_ends F F' hFb hF₀
    (fun v => by
      rw [lift_whiskerRight_assoc, SSet.const_comp, ← Category.assoc, SSet.yonedaEquiv_comp]
      exact hf.isCoCartesianEdge_rightModule_source hp hc (hhc _))
    (fun v => by
      simp only [F', ofPath]
      rw [← Category.assoc, comp_lift, lift_fst, lift_snd, ← ihomEdge_app]
      exact (vertex_mem_fullSubcomplex_iff _).1
        ((pullback.fst _ _ : exteriorSquares qB ⟶ _).app _ (w.app _ v)).2)
  have hval : AreNaturallyEquivalent (κ ≫ Sh ≫ μ ≫
      fibreMapTo (rightModuleOfFunctor.source qB f)
        (rightModuleOfFunctor.source_comp hf.1) (NDelta.addMarkedFirst_pt 0) ≫
          (deltaUnderlying 1 qB).ι) (w ≫ exteriorSquares.value qB) := by
    refine ⟨c, c₀.trans ?_, c₁.trans ?_, hci⟩
    · rw [ι₁_comp_assoc, reassoc_of% hh₁, Category.assoc]
      exact congrArg (fun m => κ ≫ Sh ≫ μ ≫ m) (fibreMapTo_ι _ _ _).symm
    · rw [ι₁_ofPath, exteriorSquares.value]
      simp only [Category.assoc]
  refine areNaturallyEquivalent_of_comp_deltaUnderlying_ι hB ?_
  have hκP : AreNaturallyEquivalent (κ ≫ π ≫ P ≫ (deltaUnderlying 1 qB).ι)
      (w ≫ exteriorSquares.value qB) := by
    rw [reassoc_of% hκπ]
    exact hP.2.2.2.2.2
  have key := hval.trans hκP.symm
  -- cancel the comparison
  have ht := exteriorSquares.trivialFibrations_fst (qC := p) (g := 𝟙 A) hB hP.2.2.1 hP.2.2.2.1
    hP.2.2.2.2.1
  have hπ : trivialFibrations π := fun _ _ i hi =>
    have := exteriorSquares.rlp_toPairs hB i hi
    (IsPullback.of_hasPullback β (exteriorSquares.toPairs hc)).flip.hasLiftingProperty i
  have hid' : AreNaturallyEquivalent (𝟙 _) (π ≫ trivialFibrationSection ht ≫ κ) :=
    areNaturallyEquivalent_of_comp_eq hπ (by
      simp only [Category.assoc, hκπ, Category.id_comp]
      exact ((congrArg (π ≫ ·) (trivialFibrationSection_comp ht)).trans (Category.comp_id π)).symm)
  have hid : AreNaturallyEquivalent (π ≫ trivialFibrationSection ht ≫ κ) (𝟙 _) :=
    areNaturallyEquivalent_of_comp_eq hπ (by
      simp only [Category.assoc, hκπ, Category.id_comp]
      exact (congrArg (π ≫ ·) (trivialFibrationSection_comp ht)).trans (Category.comp_id π))
  have h₁ := hid'.comp_right (Sh ≫ μ ≫
    fibreMapTo (rightModuleOfFunctor.source qB f)
      (rightModuleOfFunctor.source_comp hf.1) (NDelta.addMarkedFirst_pt 0) ≫
        (deltaUnderlying 1 qB).ι)
  have h₂ := key.comp_left (π ≫ trivialFibrationSection ht)
  have h₃ := hid.comp_right (π ≫ P ≫ (deltaUnderlying 1 qB).ι)
  simp only [Category.assoc, Category.id_comp] at h₁ h₂ h₃
  exact h₁.trans (h₂.trans h₃)

end functorBar

end InfinityCat
