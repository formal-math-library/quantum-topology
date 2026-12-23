import Canon.Bridge.Proofs.InfinityCat.LinearTransform.Squares
import Canon.Lemmas.InfinityCat.LinearTransform.ModuleFibration
import Canon.Lemmas.InfinityCat.LinearTransform.Spans

/-!
# The outputs of an integral transform along coCartesian edges

In the data of an integral transform the marked object tensored with the kernel moves along a
coCartesian edge when the object of `B` does and the kernel moves along one: by the Segal
condition the family over `[n + 2]` of the square moves along a coCartesian edge, and so does its
pushforward.

## Main results

* `InfinityCat.transformData.isCoCartesianEdge_output`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

namespace InfinityCat

variable {A B E : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {qB : B ⟶ NDelta.{u} 1}
  {qE : E ⟶ NDelta.{u} 1} {f : A ⟶ B} {hB : B ⟶ E}

/-- An edge of squares whose corner and kernel move along coCartesian edges has an output with
coCartesian marked family. -/
theorem transformSquares.isCoCartesianEdge_output (hE : IsDeltaMonoidal 1 qE)
    {e : (transformSquares qE) _⦋1⦌}
    (hl : IsCoCartesianEdge qE ((inputs qE ≫ fst _ _ ≫ arrowEnd E 0).app _ e))
    (hr : IsCoCartesianEdge qE ((inputs qE ≫ snd _ _).app _ e)) :
    IsCoCartesianEdge qE ((output qE ≫ selfTensored.source qE).app _ e) := by
  have := quasicategory_nDelta_one.{u}
  have hp := hE.isCoCartesianFibration
  let u₀ := NDelta.addMarked.{u} ≫ NDelta.markedArrow
  let v₀ := NDelta.lastIntervalArrow.{u}
  let y : transformSquares qE ⟶ (selfTensored (selfTensored.toBase qE) : SSet.{u}) :=
    pullback.snd _ _
  let l : transformSquares qE ⟶ (ihom (Δ[1] : SSet.{u})).obj E :=
    y ≫ selfTensored.source (selfTensored.toBase qE) ≫ (selfTensored qE).ι
  let r' : transformSquares qE ⟶ (coCartesianArrows qE : SSet.{u}) := pullback.fst _ _
  let r : transformSquares qE ⟶ (ihom (Δ[1] : SSet.{u})).obj E :=
    r' ≫ (coCartesianArrows qE).ι
  let τ := y ≫ selfTensored.toBase (selfTensored.toBase qE)
  have hc := pullback.condition
    (f := (coCartesianArrows qE).ι ≫
      CartesianMonoidalCategory.lift (arrowEnd E 0) ((ihom (Δ[1] : SSet.{u})).map qE))
    (g := CartesianMonoidalCategory.lift
      (selfTensored.source (selfTensored.toBase qE) ≫ selfTensored.source qE)
      (selfTensored.toBase (selfTensored.toBase qE) ≫ NDelta.lastIntervalArrow))
  have hc₀ := congrArg (· ≫ fst _ _) hc
  have hc₁ := congrArg (· ≫ snd _ _) hc
  simp only [Category.assoc, lift_fst, lift_snd] at hc₀ hc₁
  obtain ⟨σ, hσl, hσr, -⟩ := edgeSpans.exists_lift qE u₀ v₀ τ l r
    (by simp only [l, τ, u₀, Category.assoc, selfTensored.ι_map]
        rw [reassoc_of% selfTensored.source_comp])
    (by simp only [r, r', τ, y, v₀, Category.assoc]; exact hc₁)
    (by simp only [r, r', l, y, selfTensored.source, Category.assoc] at hc₀ ⊢; exact hc₀.symm)
    (fun x => selfTensored.isCoCartesianEdge_vertex _)
    (fun x => (vertex_mem_fullSubcomplex_iff _).1 (r'.app _ x).2)
  -- the family with all entries
  have hw : IsCoCartesianEdge qE ((l ≫ arrowEnd E 0).app _ e) := by
    rw [← hσl, Category.assoc, NatTrans.comp_app_apply]
    refine edgeSpans.isCoCartesianEdge_start_of_ends
      NDelta.addMarked_markedArrow_arrowEnd_zero hp
      (edgeSpans.rlp_toEnds NDelta.addMarked_markedArrow_arrowEnd_zero hp
        fun t F G hF hG => hE.isCategoricalEquivalence_splitMarked t hF hG) ?_ ?_
    · rw [← NatTrans.comp_app_apply, reassoc_of% hσl]
      have hlα : l ≫ arrowEnd E 1 = inputs qE ≫ fst _ _ ≫ arrowEnd E 0 := by
        simp only [inputs, lift_fst_assoc, Category.assoc]
        rw [map_arrowEnd]
        rfl
      rwa [hlα]
    · rw [← NatTrans.comp_app_apply, reassoc_of% hσr]
      have hrκ : r ≫ arrowEnd E 1 = inputs qE ≫ snd _ _ := by
        simp only [r, r', inputs, lift_snd, Category.assoc]
      rwa [hrκ]
  -- its pushforward
  let s : transformSquares qE ⟶ (ihom (Δ[1] : SSet.{u})).obj E :=
    y ≫ (selfTensored (selfTensored.toBase qE)).ι ≫
      (ihom (Δ[1] : SSet.{u})).map (selfTensored.source qE)
  have hout : output qE ≫ selfTensored.source qE = s ≫ arrowEnd E 1 := by
    simp only [s, y, output, selfTensored.toOperad, Category.assoc, map_arrowEnd]
  have hs₀ : s ≫ arrowEnd E 0 = l ≫ arrowEnd E 0 := by
    simp only [s, l, selfTensored.source, Category.assoc, map_arrowEnd]
  rw [hout, NatTrans.comp_app_apply]
  refine isCoCartesianEdge_arrowEnd_one hp.1 (fun x => ?_)
    (by rwa [← NatTrans.comp_app_apply, hs₀])
  change IsCoCartesianEdge qE (ihomEdge (((ihom (Δ[1] : SSet.{u})).map (selfTensored.source qE)).app
    _ ((y ≫ (selfTensored (selfTensored.toBase qE)).ι).app _ x)))
  rw [ihomEdge_ihomMap]
  exact selfTensored.isCoCartesianEdge_source hp (selfTensored.isCoCartesianEdge_vertex (y.app _ x))

/-- **The outputs move along coCartesian edges.** An edge of the data of an integral transform
over a coCartesian edge of `B`, as tensored over `A`, and an invertible edge of kernels has an
output with coCartesian marked family. -/
theorem transformData.isCoCartesianEdge_output (hp : IsCoCartesianFibration p)
    (hqB : IsCoCartesianFibration qB) (hE : IsDeltaMonoidal 1 qE) (hf : IsMonoidalFunctor p qB f)
    (hh : IsMonoidalFunctor qB qE hB) {e : (transformData qB f hB qE) _⦋1⦌}
    (hm : IsCoCartesianEdge (leftModuleOfFunctor.toAlgebra qB f ≫ p)
      ((pullback.fst _ _ ≫ fst _ _ :
        transformData qB f hB qE ⟶ leftModuleOfFunctor qB f).app _ e))
    (hκ : IsCoCartesianEdge qE
      ((pullback.fst _ _ ≫ snd _ _ ≫ (deltaUnderlying 1 qE).ι :
        transformData qB f hB qE ⟶ E).app _ e)) :
    IsCoCartesianEdge qE ((pullback.snd _ _ ≫ transformSquares.output qE ≫
      selfTensored.source qE : transformData qB f hB qE ⟶ E).app _ e) := by
  rw [NatTrans.comp_app_apply]
  refine transformSquares.isCoCartesianEdge_output hE ?_ ?_
  · rw [← NatTrans.comp_app_apply, ← pullback.condition_assoc, tensorHom_fst_assoc,
      Category.assoc, map_arrowEnd]
    have h₀ : leftModuleOfFunctor.arrow qB f ≫ arrowEnd B 0 =
        leftModuleOfFunctor.source qB f := rfl
    rw [reassoc_of% h₀, ← Category.assoc, NatTrans.comp_app_apply, NatTrans.comp_app_apply]
    exact hh.2 _ ((hf.isCoCartesianEdge_module_iff hp hqB _).1 hm).2
  · rwa [← NatTrans.comp_app_apply, ← pullback.condition_assoc, tensorHom_snd]

end InfinityCat
