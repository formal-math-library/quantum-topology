/-
Storeys with null caps inside an open set whose loops die.
-/
import Canon.Lemmas.DiscEmbedding.Good.UpperCaps
import Canon.Lemmas.DiscEmbedding.Grope.StoreyRestrict
import Canon.Lemmas.DiscEmbedding.Proofs.Grope.StoreyExistence
import Canon.Lemmas.DiscEmbedding.Tower.NullCapsBase

/-!
# Round one of the clean caps

Let `V` be open with the loops of `V \ X` null-homotopic in the interior off `X`, and let negligible
discs crossing only themselves leave framed circles in `X` with their open discs in `V \ X` and
dual tori there.  Then the circles carry storeys of every height from six on with null caps over
`X`: the storeys are built over `X` and the complement of `V`, their caps' loops die off `X`, so
also off the bodies by negligibility, and the whole storeys are negligible off `X`.

## Main results

* `DiscEmbedding.DualTori.exists_isStorey_nullDoubleLoops`: the storeys.
-/

open Set Metric Module
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

universe u

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold J 1 M] [IsManifold J ∞ M]
  [T2Space M] [SecondCountableTopology M] [LocallyPathConnectedSpace M]
  {o : Manifold.Orientation J M} (hdim : finrank ℝ EM = 4)
include hdim

/-- **Round one.**  Negligible discs crossing only themselves on framed circles in `X`, with dual
tori off `X` and the complement of `V`, where the loops die off `X`, give storeys of every height
from six on with null caps over `X`, negligible off `X`. -/
theorem DualTori.exists_isStorey_nullDoubleLoops {κ : Type u} [Finite κ] {X V : Set M}
    (hX : IsClosed X) (hV : IsOpen V) (hVJ : V ⊆ J.interior M) (hc : IsPathConnected (V \ X))
    (hnull : ∀ γ : C(Circle, ↥(V \ X)), ((ContinuousMap.inclusion
      (sdiff_subset_sdiff_left hVJ : V \ X ⊆ J.interior M \ X)).comp γ).Nullhomotopic)
    {D : PlumbedDiscs J M κ} (DT : DualTori J (X ∪ Vᶜ) D)
    {ν : _root_.Orientation ℝ (ℂ × ℂ) (Fin (finrank ℝ (ℂ × ℂ)))} (hD : D.PreservesOrientation ν o)
    (hatt : D.AttachedTo (X ∪ Vᶜ)) (hself : ∀ pq ∈ D.pairs, pq.1.1 = pq.2.1)
    (hneg : IsNegligible (V \ X) D.support) {C : κ → ℂ × ℂ → M}
    (hCt : ∀ k, IsTube J circlePeriods (C k)) (hC : ∀ k, D.HasCollar k (C k))
    (hrim : ∀ k (s : ℝ), C k ((s : ℂ), 0) ∈ X) {m : ℕ} (hm : 6 ≤ m) :
    ∃ P S, IsStorey J X C m P S ∧
      (∀ d ∈ P, d.2.HasNullDoubleLoops ((J.interior M \ X) \ storeyBody P S)) ∧
      IsNegligible (J.interior M \ X) S := by
  have hY : J.interior M \ (X ∪ Vᶜ) = V \ X := by
    ext y
    simp only [mem_sdiff, mem_union, mem_compl_iff, not_or, not_not]
    exact ⟨fun h => ⟨h.2.2, h.2.1⟩, fun h => ⟨hVJ h.1, h.2, h.1⟩⟩
  have hX' : IsClosed (X ∪ Vᶜ) := hX.union hV.isClosed_compl
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  obtain ⟨P, S, hS, hSneg, -⟩ := DT.exists_isStorey hdim hD hX' hatt (hY.symm ▸ hc) hself
    (hY.symm ▸ hneg) hC n
  set G := storeyBody P S
  have hGneg := hS.isNegligible_storeyBody hCt hX' hSneg
  refine ⟨P, S, hS.of_base subset_union_left hrim, hS.hasNullDoubleLoops_of_base hCt hX' hX
    subset_union_left hrim (fun γ => ?_) hGneg, ?_⟩
  · exact hnull ((ContinuousMap.inclusion hY.subset).comp γ)
  -- the caps are negligible off the body, so the whole storey is
  obtain ⟨hGc, -, hcaps, -⟩ := hS.storeyBody_spec hCt
  set T := ⋃ d ∈ P, d.2.support
  have hGT : G ∪ T = S := by
    refine subset_antisymm (union_subset (fun y hy => hy.1)
      (iUnion₂_subset fun d hd => (hcaps d hd).2.2)) fun y hy => ?_
    by_cases hyG : y ∈ G
    · exact Or.inl hyG
    obtain ⟨d, hd, i, x, hx, rfl⟩ := by
      simpa only [mem_iUnion, exists_prop] using not_not.1 fun h => hyG ⟨hy, h⟩
    exact Or.inr (mem_biUnion hd (mem_iUnion.2 ⟨i, x, ball_subset_closedBall hx, rfl⟩))
  have hT : IsNegligible ((V \ X) \ G) T := fun γ hγ => by
    have hs : ((V \ X) \ G) \ T = (J.interior M \ (X ∪ Vᶜ)) \ S := by
      rw [Set.sdiff_sdiff, hGT, hY]
    obtain h := hSneg ((ContinuousMap.inclusion hs.subset).comp γ)
      (hγ.comp_right (ContinuousMap.inclusion (sdiff_subset.trans hY.symm.subset)))
    exact h.comp_right (ContinuousMap.inclusion hs.symm.subset)
  rw [← hGT]
  refine (hS.isNegligible_storeyBody_of_base hCt hX' hX subset_union_left hrim hGneg).union
    (hS.isNegligible_caps_of_subset hCt (D' := fun d => d.2) (K := (∅ : Set M))
      (fun d _ => PlumbedDiscs.IsMovedIn.refl _ _)
      (((J.isOpen_interior (n := ∞) (by simp)).sdiff hX).sdiff hGc)
      disjoint_sdiff_left ((hV.sdiff hX).sdiff hGc)
      (sdiff_subset_sdiff_left (sdiff_subset_sdiff_left hVJ)) (fun d hd i x hx => ?_) hT).2
  have hmem : d.2.toFun i (x, 0) ∈ ⋃ d ∈ P, ⋃ i, (fun x : ℂ => d.2.toFun i (x, 0)) '' ball 0 1 :=
    mem_biUnion hd (mem_iUnion.2 ⟨i, x, mem_ball_zero_iff.2 hx, rfl⟩)
  obtain ⟨hxS, hxX⟩ := hS.mem_of_mem_cap_inside _ hmem
  exact ⟨⟨not_not.1 fun h => hxX (Or.inr h), fun h => hxX (Or.inl h)⟩, fun h => h.2 hmem⟩

end DiscEmbedding
