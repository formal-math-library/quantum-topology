import Canon.GukovManolescu.KnotSurgery
import Canon.Lemmas.GukovManolescu.TorusPlumbing.Numbering
import Canon.Lemmas.Manifold3.OrientedSurgeryClosed
import Canon.Lemmas.Disproofs.GukovManolescu.LaplaceSurgery.SplitFraming
import Canon.Lemmas.Disproofs.GukovManolescu.LaplaceSurgery.TwoStars

/-!
# A knot whose surgeries with coefficients `-1/r` are plumbed

The knot is the circle left out in the surgery on two stars; on paper it is the sum of two positive
trefoils.  For every `r ≥ 1` its surgery with coefficient `-1 / r` is the plumbed manifold of the
two stars joined to a vertex of weight `-12` that carries a leaf of weight `r`.

## Main results

* `Disproofs.GukovManolescu.exists_isKnotSurgery_isPlumbingPresentation`
-/

open scoped Manifold ContDiff
open Metric Knot Plumbing Manifold3

noncomputable section

namespace Disproofs.GukovManolescu

/-- The plumbing tree: two stars with the weights `-1`, `-2`, `-3`, the vertex of weight `-12`
joined to their centres, and its leaf of weight `r`. -/
def twinGraph (r : ℕ) : Graph 8 where
  graph :=
    { Adj := fun x y => (y.val ≠ 0 ∧ twinParent y = x.val) ∨ (x.val ≠ 0 ∧ twinParent x = y.val)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨by decide⟩ }
  weight := ![-12, -1, -2, -3, -1, -2, -3, r]

/-- The plumbing graph is a tree. -/
theorem isTree_twinGraph (r : ℕ) : (twinGraph r).graph.IsTree :=
  isTree_of_parent _ twinParent (by decide) fun _ _ => Iff.rfl

/-- The edges join each vertex to its parent. -/
theorem adj_twinGraph_iff : ∀ i j : Fin 8,
    ((i < j ∧ twinParent j = i.val) ∨ (j < i ∧ twinParent i = j.val)) ↔
      ((j.val ≠ 0 ∧ twinParent j = i.val) ∨ (i.val ≠ 0 ∧ twinParent i = j.val)) := by
  decide

/-- The linking matrix of the seven circles. -/
theorem linkingMatrix_twin {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 7}
    (h : IsMeridianTree L twinParent) : L.linkingMatrix twinWeight =
      !![-12, 1, 0, 0, 1, 0, 0; 1, -1, 1, 1, 0, 0, 0; 0, 1, -2, 0, 0, 0, 0; 0, 1, 0, -3, 0, 0, 0;
        1, 0, 0, 0, -1, 1, 1; 0, 0, 0, 0, 1, -2, 0; 0, 0, 0, 0, 1, 0, -3] := by
  ext i j
  rw [Link.linkingMatrix, Matrix.of_apply]
  split_ifs with hij
  · subst hij
    fin_cases i <;> rfl
  · rw [sphereLinkingNumber_of_ne h hij]
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | rfl

/-- The circle framed `-12` goes to a knot of the 3-sphere with its Seifert framing. -/
theorem framing_twinKnot {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 7} {T : Tube L}
    (h : IsMeridianTree L twinParent)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (hw : ∀ i, (T.corePair i).sphereLinkingNumber 0 1 = twinWeight i)
    {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hg : IsSurgeryMap (Manifold.sphereOrientation 3) (T.sublink (Fin.succAboveEmb 0)) 0 1
      (Manifold.sphereOrientation 3) g)
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (U : Tube K)
    (hU : U.PreservesOrientation (Manifold.sphereOrientation 3))
    (hUg : ∀ i x, U i x = g (T 0 x)) : (U.corePair 0).sphereLinkingNumber 0 1 = 0 := by
  obtain ⟨β, hβ, he⟩ := IsSurgeryMap.exists_mulVec_eq_single hg hT U hU hUg
  rw [show (fun i => (T.corePair i).sphereLinkingNumber 0 1) = twinWeight from funext hw,
    linkingMatrix_twin h] at he
  have e := fun i => congrFun he i
  simp [Fin.forall_fin_succ, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at e hβ
  omega

/-- **The knot and its surgeries.** -/
theorem exists_isKnotSurgery_isPlumbingPresentation :
    ∃ K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1, ∀ r : ℕ, 0 < r →
      ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
        (_ : IsManifold (𝓡 3) ∞ M) (o : Manifold.Orientation (𝓡 3) M)
        (ψ φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M)
        (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 8) (V : Tube L),
        _root_.GukovManolescu.IsKnotSurgery K (-1) r o ψ ∧
          (twinGraph r).IsPlumbingPresentation V o φ := by
  obtain ⟨L, T, h, h0, hT, hw⟩ := exists_isMeridianTree twinParent 6
    (fun i h1 h2 => by interval_cases i <;> decide) twinWeight
  obtain ⟨g, hg⟩ := exists_isSurgeryMap_twoStars h hT hw
  obtain ⟨K, U, hU, hUg⟩ := hg.exists_pushedTube hT (b := 0) (by decide)
  have hf := framing_twinKnot h hT hw hg U hU hUg
  refine ⟨K, fun r hr => ?_⟩
  -- the surgery on the knot
  obtain ⟨M, _, _, _, o, hM⟩ := exists_isOrientedDehnSurgery_sphere U hU
    (p := fun _ => -1) (q := fun _ => (r : ℤ)) fun _ => isCoprime_one_left.neg_left
  obtain ⟨ψ, hψ⟩ := (isOrientedDehnSurgery_iff_exists_isSurgeryMap _ _ _ _ _).1 hM
  -- the slam-dunk: a meridian framed `r`
  obtain ⟨ψ', hψ', -⟩ := hψ.exists_split 0 0
  have hs := (hψ' _ (U.splitTube 0 0 hU) (U.splitTube_castSucc 0 0 hU) (U.splitTube_last 0 0 hU)
    (U.preservesOrientation_splitTube 0 0 hU)).twist (Pi.single (Fin.last 1) (r : ℤ))
  have hs' : IsSurgeryMap (Manifold.sphereOrientation 3)
      ((U.splitTube 0 0 hU).twist (Pi.single (Fin.last 1) (r : ℤ))) 0 1 o ψ' := by
    refine cast ?_ hs
    congr 1
    · funext i
      fin_cases i <;> simp [Fin.snoc]
    · funext i
      fin_cases i <;> simp [Fin.snoc]
  -- the link with the meridian, before the surgery on the stars
  have hT8 := T.preservesOrientation_splitTube 0 0 hT
  set V := (T.splitTube 0 0 hT).twist (Pi.single (Fin.last 7) (r : ℤ)) with hV
  have hVo : V.PreservesOrientation (Manifold.sphereOrientation 3) := fun i =>
    (Tube.twist_preserves_iff _).2 (hT8 i)
  let f₁ : Fin 6 ↪ Fin 8 := ⟨![1, 2, 3, 4, 5, 6], by decide⟩
  let f₂ : Fin 2 ↪ Fin 8 := ⟨![0, 7], by decide⟩
  have hV₁ : ∀ i x, V (f₁ i) x = T (Fin.succAboveEmb 0 i) x := by
    rintro i ⟨t, w⟩
    have e : f₁ i = (Fin.succAboveEmb 0 i).castSucc := by revert i; decide
    rw [hV, e, Tube.twist_apply, Pi.single_eq_of_ne (Fin.castSucc_ne_last _),
      T.splitTube_castSucc, T.splitBase_of_ne 0 0 (i := Fin.succAboveEmb 0 i) (Fin.succAbove_ne 0 i)]
    simp
  have hV₂ : ∀ j x, ((U.splitTube 0 0 hU).twist (Pi.single (Fin.last 1) (r : ℤ))) j x =
      g (V (f₂ j) x) := by
    rintro j ⟨t, w⟩
    revert j
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · have e1 : (0 : Fin 2) = (0 : Fin 1).castSucc := rfl
      have e2 : f₂ 0 = (0 : Fin 7).castSucc := rfl
      rw [hV, e2, e1, Tube.twist_apply, Tube.twist_apply, Pi.single_eq_of_ne (Fin.castSucc_ne_last _),
        Pi.single_eq_of_ne (Fin.castSucc_ne_last _), U.splitTube_castSucc, T.splitTube_castSucc,
        U.splitBase_self, T.splitBase_self, hUg]
    · have e1 : (1 : Fin 2) = Fin.last 1 := rfl
      have e2 : f₂ 1 = Fin.last 7 := rfl
      rw [hV, e2, e1, Tube.twist_apply, Tube.twist_apply, Pi.single_eq_same, Pi.single_eq_same,
        U.splitTube_last, T.splitTube_last, Tube.meridianTubeMap, Tube.meridianTubeMap,
        Tube.puncture_apply, Tube.puncture_apply, hUg]
  have hφ : IsSurgeryMap (Manifold.sphereOrientation 3) V 0 1 o (ψ' ∘ g) :=
    Export.SphereGluing.isSurgeryMap_of_split f₁ f₂ (by decide) (by decide) (fun i x => rfl) hV₂ hVo
      (hg.of_equiv (V.sublink f₁) (Equiv.refl _) hV₁) hs'
  have h8 : IsMeridianTree (T.withMeridianLink 0) twinParent :=
    isMeridianTree_withMeridianLink h hT (by decide)
  refine ⟨M, _, _, _, o, ψ, ψ' ∘ g, _, V, ⟨U, ?_⟩, ⟨?_, fun i => ?_⟩, ?_, hφ⟩
  · simpa [hf] using hψ
  · refine h8.isChainedLink (Function.Embedding.refl _) strictMono_id (fun i hi => ?_)
      (fun i hi t => ?_) (Equiv.refl _) (fun _ _ => rfl) (isTree_twinGraph r)
      fun i j hi hj => Or.inl ⟨hi, hj.symm⟩
    · exact ⟨⟨twinParent i, (h8 i hi).1.trans i.isLt⟩, rfl⟩
    · obtain rfl : i = (0 : Fin 7).castSucc := Fin.ext hi
      exact (T.withMeridianLink_castSucc 0 0 t).trans (h0 t)
  · rw [hV, Tube.sphereLinkingNumber_corePair_twist_of_preservesOrientation hT8]
    induction i using Fin.lastCases with
    | last =>
      rw [framing_splitTube_last, Pi.single_eq_same, zero_add]
      rfl
    | cast a =>
      rw [framing_splitTube_castSucc, hw, Pi.single_eq_of_ne (Fin.castSucc_ne_last _), add_zero]
      fin_cases a <;> rfl
  · ext i j
    rw [Link.linkingMatrix, Matrix.of_apply, Graph.linkingMatrix, Matrix.of_apply]
    rcases eq_or_ne i j with rfl | hij
    · rw [if_pos rfl, if_pos rfl]
    · rw [if_neg hij, if_neg hij, sphereLinkingNumber_of_ne h8 hij]
      by_cases hadj : (twinGraph r).graph.Adj i j
      · rw [if_pos hadj, if_pos ((adj_twinGraph_iff i j).2 hadj)]
      · rw [if_neg hadj, if_neg fun e => hadj ((adj_twinGraph_iff i j).1 e)]

end Disproofs.GukovManolescu

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
