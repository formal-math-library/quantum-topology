import Canon.Bridge.Proofs.InfinityCat.ExteriorProduct.SelfTensoredFibrations
import Canon.InfinityCat.ExteriorProduct
import Canon.Lemmas.InfinityCat.CoCartesianFibreProduct
import Canon.Lemmas.InfinityCat.RestrictionOfScalars.CartesianArrows

/-!
# CoCartesian edges of the two-sided bar construction

For monoidal functors out of `A` into `B` and `C`, an edge of `B ×_A C` that is coCartesian over
`N(Δᵒᵖ)` has coCartesian components, and a component on the right has coCartesian images in `A`
and in `B`.

## Main results

* `InfinityCat.IsMonoidalFunctor.isCoCartesianFibration_rightModule`
* `InfinityCat.IsMonoidalFunctor.isCoCartesianEdge_rightModule_source`
* `InfinityCat.functorBar.isCoCartesianFibration_barToBase`
* `InfinityCat.isCoCartesianEdge_components_of_isPullback`
* `InfinityCat.functorBar.isCoCartesianEdge_components`
-/

universe u

open CategoryTheory SSet Simplicial Limits

namespace InfinityCat

variable {A B C : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {qB : B ⟶ NDelta.{u} 1}
  {qC : C ⟶ NDelta.{u} 1} {f : A ⟶ B} {g : A ⟶ C}

namespace IsMonoidalFunctor

/-- `B`, as right tensored over `A`, is a coCartesian fibration over `N(Δᵒᵖ)`. -/
theorem isCoCartesianFibration_rightModule (hf : IsMonoidalFunctor p qB f)
    (hp : IsCoCartesianFibration p) (hq : IsCoCartesianFibration qB) :
    IsCoCartesianFibration (rightModuleOfFunctor.toAlgebra qB f ≫ p) := by
  have : InnerFibration (rightSelfTensored.toOperad qB) :=
    @markedArrows.innerFibration_target _ _ _ qB _ NDelta.markedFirstArrow_arrowEnd_one hq.1
  exact isCoCartesianFibration_fibreProduct (qY := rightSelfTensored.toBase qB) (qZ := qB)
    (IsPullback.of_hasPullback f (rightSelfTensored.toOperad qB)).flip hf.1 rfl hp
    (rightSelfTensored.isCoCartesianFibration_toBase hq) hq hf.2
    (fun _ => rightSelfTensored.isCoCartesianEdge_toOperad hq)
    (rightSelfTensored.isIsofibration_fibreMap_toOperad hq)

/-- A coCartesian edge of `B`, as right tensored over `A`, has coCartesian image in `A`. -/
theorem isCoCartesianEdge_rightModule_toAlgebra (hf : IsMonoidalFunctor p qB f)
    (hp : IsCoCartesianFibration p) (hq : IsCoCartesianFibration qB)
    {e : (rightModuleOfFunctor qB f) _⦋1⦌}
    (he : IsCoCartesianEdge (rightModuleOfFunctor.toAlgebra qB f ≫ p) e) :
    IsCoCartesianEdge p ((rightModuleOfFunctor.toAlgebra qB f).app _ e) := by
  have := quasicategory_nDelta_one.{u}
  have : InnerFibration (rightSelfTensored.toOperad qB) :=
    @markedArrows.innerFibration_target _ _ _ qB _ NDelta.markedFirstArrow_arrowEnd_one hq.1
  refine isCoCartesianEdge_app_of_exists_lift hp.1
    (hf.isCoCartesianFibration_rightModule hp hq).1 _ (fun x a ha => ?_) he
  obtain ⟨e, he₁, hea, hY, hX⟩ :=
    exists_isCoCartesianEdge_fibreProduct (qY := rightSelfTensored.toBase qB) (qZ := qB)
      (IsPullback.of_hasPullback f (rightSelfTensored.toOperad qB)).flip hf.1 rfl hp
      (rightSelfTensored.isCoCartesianFibration_toBase hq) hq hf.2
      (fun _ => rightSelfTensored.isCoCartesianEdge_toOperad hq)
      (rightSelfTensored.isIsofibration_fibreMap_toOperad hq) x a ha
  exact ⟨e, he₁, hea, isCoCartesianEdge_fibreProduct
    (IsPullback.of_hasPullback f (rightSelfTensored.toOperad qB)).flip rfl hq.1
    (fun _ => rightSelfTensored.isCoCartesianEdge_toOperad hq) hY hX, hX⟩

/-- A coCartesian edge of `B`, as right tensored over `A`, has coCartesian image in `B`, the
marked entry kept. -/
theorem isCoCartesianEdge_rightModule_source (hf : IsMonoidalFunctor p qB f)
    (hp : IsCoCartesianFibration p) (hq : IsCoCartesianFibration qB)
    {e : (rightModuleOfFunctor qB f) _⦋1⦌}
    (he : IsCoCartesianEdge (rightModuleOfFunctor.toAlgebra qB f ≫ p) e) :
    IsCoCartesianEdge qB ((rightModuleOfFunctor.source qB f).app _ e) := by
  have := quasicategory_nDelta_one.{u}
  have : InnerFibration (rightSelfTensored.toOperad qB) :=
    @markedArrows.innerFibration_target _ _ _ qB _ NDelta.markedFirstArrow_arrowEnd_one hq.1
  refine isCoCartesianEdge_app_of_exists_lift hq.1
    (hf.isCoCartesianFibration_rightModule hp hq).1 _ (fun x a ha => ?_) he
  obtain ⟨e, he₁, hea, hY, hX⟩ :=
    exists_isCoCartesianEdge_fibreProduct (qY := rightSelfTensored.toBase qB) (qZ := qB)
      (IsPullback.of_hasPullback f (rightSelfTensored.toOperad qB)).flip hf.1 rfl hp
      (rightSelfTensored.isCoCartesianFibration_toBase hq) hq hf.2
      (fun _ => rightSelfTensored.isCoCartesianEdge_toOperad hq)
      (rightSelfTensored.isIsofibration_fibreMap_toOperad hq) x a ha
  exact ⟨e, he₁, hea, isCoCartesianEdge_fibreProduct
    (IsPullback.of_hasPullback f (rightSelfTensored.toOperad qB)).flip rfl hq.1
    (fun _ => rightSelfTensored.isCoCartesianEdge_toOperad hq) hY hX,
    rightSelfTensored.isCoCartesianEdge_source hq hY⟩

end IsMonoidalFunctor

/-- A coCartesian edge of a bar construction has coCartesian components, when the map on the right
is an isofibration and both maps preserve coCartesian edges. -/
theorem isCoCartesianEdge_components_of_isPullback {M N : SSet.{u}} {r : M ⟶ A} {l : N ⟶ A}
    (hp : IsCoCartesianFibration p) (hR : IsCoCartesianFibration (r ≫ p))
    (hL : IsCoCartesianFibration (l ≫ p))
    (hr : ∀ e, IsCoCartesianEdge (r ≫ p) e → IsCoCartesianEdge p (r.app _ e))
    (hl' : ∀ e, IsCoCartesianEdge (l ≫ p) e → IsCoCartesianEdge p (l.app _ e))
    (hl : IsIsofibration l) {e : (pullback r l) _⦋1⦌}
    (he : IsCoCartesianEdge (barToBase p r l) e) :
    IsCoCartesianEdge (r ≫ p) ((pullback.fst r l).app _ e) ∧
      IsCoCartesianEdge (l ≫ p) ((pullback.snd r l).app _ e) := by
  have := quasicategory_nDelta_one.{u}
  have := hp.1
  have : InnerFibration l := hl.2.2.1
  let sq := (IsPullback.of_hasPullback r l).flip
  have hiso := fun s => isIsofibration_fibreMap p l hl s
  have hP : InnerFibration (barToBase p r l) :=
    (isCoCartesianFibration_fibreProduct sq rfl rfl hR hL hp hr hl' hiso).1
  refine ⟨isCoCartesianEdge_app_of_exists_lift hR.1 hP _ (fun x a ha => ?_) he,
    isCoCartesianEdge_app_of_exists_lift hL.1 hP _ (fun x a ha => ?_) he⟩
  all_goals
    obtain ⟨d, hd₁, hda, hY, hX⟩ :=
      exists_isCoCartesianEdge_fibreProduct sq rfl rfl hR hL hp hr hl' hiso x a ha
    have hd := isCoCartesianEdge_fibreProduct sq rfl hp.1 hl' hY hX
  exacts [⟨d, hd₁, hda, hd, hX⟩, ⟨d, hd₁, hda, hd, hY⟩]

namespace functorBar

/-- The bar construction of two monoidal functors is coCartesian over `N(Δᵒᵖ)`. -/
theorem isCoCartesianFibration_barToBase (hp : IsCoCartesianFibration p)
    (hB : IsCoCartesianFibration qB) (hC : IsCoCartesianFibration qC)
    (hf : IsMonoidalFunctor p qB f) (hg : IsMonoidalFunctor p qC g) :
    IsCoCartesianFibration (barToBase p (rightModuleOfFunctor.toAlgebra qB f)
      (leftModuleOfFunctor.toAlgebra qC g)) := by
  have := quasicategory_nDelta_one.{u}
  have := hp.1
  have hL := hg.isCoCartesianFibration_module hp hC
  have hl := leftModuleOfFunctor.isIsofibration_toAlgebra (f := g) hp hC
  have : InnerFibration (leftModuleOfFunctor.toAlgebra qC g) := hl.2.2.1
  exact isCoCartesianFibration_fibreProduct
    (IsPullback.of_hasPullback (rightModuleOfFunctor.toAlgebra qB f)
      (leftModuleOfFunctor.toAlgebra qC g)).flip rfl rfl
    (hf.isCoCartesianFibration_rightModule hp hB) hL hp
    (fun _ hd => hf.isCoCartesianEdge_rightModule_toAlgebra hp hB hd)
    (fun d hd => ((hg.isCoCartesianEdge_module_iff hp hC d).1 hd).1)
    fun s => isIsofibration_fibreMap p (leftModuleOfFunctor.toAlgebra qC g) hl s

/-- A coCartesian edge of the bar construction has coCartesian components. -/
theorem isCoCartesianEdge_components (hp : IsCoCartesianFibration p)
    (hB : IsCoCartesianFibration qB) (hC : IsCoCartesianFibration qC)
    (hf : IsMonoidalFunctor p qB f) (hg : IsMonoidalFunctor p qC g)
    {e : (functorBar qB qC f g) _⦋1⦌}
    (he : IsCoCartesianEdge (barToBase p (rightModuleOfFunctor.toAlgebra qB f)
      (leftModuleOfFunctor.toAlgebra qC g)) e) :
    IsCoCartesianEdge (rightModuleOfFunctor.toAlgebra qB f ≫ p)
        ((pullback.fst _ _ : functorBar qB qC f g ⟶ _).app _ e) ∧
      IsCoCartesianEdge (leftModuleOfFunctor.toAlgebra qC g ≫ p)
        ((pullback.snd _ _ : functorBar qB qC f g ⟶ _).app _ e) :=
  isCoCartesianEdge_components_of_isPullback hp (hf.isCoCartesianFibration_rightModule hp hB)
    (hg.isCoCartesianFibration_module hp hC)
    (fun _ hd => hf.isCoCartesianEdge_rightModule_toAlgebra hp hB hd)
    (fun d hd => ((hg.isCoCartesianEdge_module_iff hp hC d).1 hd).1)
    (leftModuleOfFunctor.isIsofibration_toAlgebra (f := g) hp hC) he

end functorBar

end InfinityCat
