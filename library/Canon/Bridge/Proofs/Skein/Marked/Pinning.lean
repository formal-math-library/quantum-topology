/-
Links of a marked surface with their ends over chosen points of the boundary edges.
-/
import Canon.Bridge.Proofs.Skein.Marked.Setting
import Canon.Bridge.Proofs.Skein.Marked.StatedStep
import Canon.Other.Proofs.Lemmas.Skein.MarkedBasis.Pinning.EdgeChart
import Canon.Other.Proofs.Lemmas.Skein.StatedSpanning.EndOrder
import Canon.Other.Proofs.Lemmas.Skein.Stated.HalfPlane

/-!
# Pinning the ends of links of a marked surface

When `B` is dual to the marked points, every link of the marked surface is isotopic to one whose
ends lie over `B`, and two such links that are isotopic are joined by one smooth family of such
links: the ends of a family are pulled back to `B` by translations of the edges that depend on the
height, as two ends over one edge never have the same height.

## Main results

* `Skein.MarkedBridge.exists_isIsotopic_endsOver`: every link is moved to such a link.
* `Skein.MarkedBridge.isPinnedStep_of_isIsotopic`: every isotopy is moved to such an isotopy.
-/

noncomputable section

open Set Function Filter Canon Canon.Skein
open scoped Manifold ContDiff Topology

namespace Skein.MarkedBridge

variable {S : Canon.MarkedSurface}

variable {B : Set S.carrier}

/-- Two boundary points of the punctured surface lie on one edge exactly when they lie in one
component of the boundary without the marked points. -/
theorem sameBoundaryEdge_iff {x y : S.punctured} (hx : (𝓡∂ 2).IsBoundaryPoint x) :
    SameBoundaryEdge x y ↔
      (y : S.carrier) ∈ connectedComponentIn (S.boundary \ S.marked) (x : S.carrier) := by
  have him : Subtype.val '' (𝓡∂ 2).boundary S.punctured = S.boundary \ S.marked := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨(𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.1 hw, w.2⟩
    · rintro ⟨hz, hm⟩
      exact ⟨⟨z, hm⟩, (𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.2 hz, rfl⟩
  constructor
  · intro h
    have := (isPreconnected_connectedComponentIn.image _
      continuous_subtype_val.continuousOn).subset_connectedComponentIn
      ⟨x, mem_connectedComponentIn hx, rfl⟩
      ((image_mono (connectedComponentIn_subset _ _)).trans him.subset)
    exact this ⟨y, h, rfl⟩
  · intro h
    set C := connectedComponentIn (S.boundary \ S.marked) (x : S.carrier)
    have hC : C ⊆ Subtype.val '' (𝓡∂ 2).boundary S.punctured :=
      (connectedComponentIn_subset _ _).trans him.superset
    have hCr : C ⊆ range (Subtype.val : S.punctured → S.carrier) := fun z hz => by
      obtain ⟨w, -, rfl⟩ := hC hz
      exact ⟨w, rfl⟩
    have hp : IsPreconnected ((Subtype.val : S.punctured → S.carrier) ⁻¹' C) := by
      refine Topology.IsInducing.subtypeVal.isPreconnected_image.1 ?_
      exact (image_preimage_eq_of_subset hCr).symm ▸ isPreconnected_connectedComponentIn
    refine hp.subset_connectedComponentIn ?_ (fun w hw => ?_) h
    · exact mem_connectedComponentIn (him.subset ⟨x, hx, rfl⟩)
    · obtain ⟨v, hv, e⟩ := hC hw
      exact Subtype.val_injective e ▸ hv

/-- Every edge of a circle with a marked point has a point of `B`. -/
theorem IsDual.exists_edge (hB : IsDual S B) {x : S.punctured} (hx : (𝓡∂ 2).IsBoundaryPoint x)
    (hm : HasMarkedCircle x) : ∃ b : S.punctured, (b : S.carrier) ∈ B ∧ SameBoundaryEdge x b := by
  have hxs : (x : S.carrier) ∈ S.boundary \ S.marked :=
    ⟨(𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.1 hx, x.2⟩
  obtain ⟨b, ⟨hb, hbe⟩, -⟩ := hB.existsUnique x hxs hm
  exact ⟨⟨b, (hB.subset hb).2⟩, hb, (sameBoundaryEdge_iff hx).2 hbe⟩

/-- Isotopy keeps links of the marked surface. -/
theorem isLink_of_isIsotopic {α β : StatedTangle S.punctured} (hα : S.IsLink α)
    (h : α.IsIsotopic β) : S.IsLink β := by
  obtain ⟨e, r, hvia, hs⟩ := isotopyStep_of_isIsotopic h
  have hsurj : ∀ p : β.End, ∃ i b, (e i, xor (r i) b) = p := fun p =>
    ⟨e.symm p.1, xor (r (e.symm p.1)) p.2, by simp⟩
  refine ⟨fun p => ?_, fun p => ?_⟩ <;> obtain ⟨i, b, rfl⟩ := hsurj p
  · rw [hs]
    exact hα.1 _
  · exact HasMarkedCircle.of_sameBoundaryEdge (hα.2 (i, b)) (hvia.endEquiv_spec.1 (i, b))

/-- The ends of a family of tangles on the edge of `b` are pulled back onto `b`, the other ends
are left alone, and so is every member that has its ends on this edge at `b` already. -/
theorem exists_family_edgePinned {n m : ℕ} {Φ : Fin n → ℝ × ℝ → FramedPoint S.punctured}
    {Ψ : Fin m → ℝ × ℝ → FramedPoint S.punctured}
    (hΦ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ (Φ i))
    (hΨ : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ (Ψ i) (univ ×ˢ Icc 0 1))
    (hband : ∀ s, IsTangleBand (fun i t => Φ i (s, t)) fun i t => Ψ i (s, t))
    {b : S.punctured} (hb : (𝓡∂ 2).IsBoundaryPoint b) (hm : HasMarkedCircle b) :
    ∃ (Φ' : Fin n → ℝ × ℝ → FramedPoint S.punctured)
      (Ψ' : Fin m → ℝ × ℝ → FramedPoint S.punctured),
      (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ (Φ' i)) ∧
      (∀ i, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ (Ψ' i) (univ ×ˢ Icc 0 1)) ∧
      (∀ s, IsTangleBand (fun i t => Φ' i (s, t)) fun i t => Ψ' i (s, t)) ∧
      (∀ (p : Fin m × Bool) s, SameBoundaryEdge b (Ψ p.1 (0, endTime p.2)).proj.1 →
        (Ψ' p.1 (s, endTime p.2)).proj.1 = b) ∧
      (∀ (p : Fin m × Bool) s, ¬SameBoundaryEdge b (Ψ p.1 (0, endTime p.2)).proj.1 →
        (Ψ' p.1 (s, endTime p.2)).proj.1 =
          (Ψ p.1 (Real.smoothTransition s, endTime p.2)).proj.1) ∧
      ∀ s, (∀ p : Fin m × Bool, SameBoundaryEdge b (Ψ p.1 (0, endTime p.2)).proj.1 →
          (Ψ p.1 (Real.smoothTransition s, endTime p.2)).proj.1 = b) →
        (∀ i t, Φ' i (s, t) = Φ i (Real.smoothTransition s, t)) ∧
          ∀ i t, Ψ' i (s, t) = Ψ i (Real.smoothTransition s, t) := by
  classical
  set c : ℝ → ℝ := Real.smoothTransition with hc
  have hcI : ∀ s, c s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  have hcs : ContDiff ℝ ∞ c := Real.smoothTransition.contDiff
  -- the ends, and those on the edge of `b`
  let g : Fin m × Bool → ℝ → S.punctured × ℝ := fun p u => (Ψ p.1 (u, endTime p.2)).proj
  have hgs : ∀ p, ContMDiff 𝓘(ℝ) thickeningModel ∞ (g p) := fun p =>
    (Bundle.contMDiff_proj (IB := thickeningModel)
      (TangentSpace thickeningModel : S.punctured × ℝ → Type _)).comp
      ((hΨ p.1).comp_contMDiff
        (contMDiff_iff_contDiff.2 (contDiff_id.prodMk contDiff_const))
        fun u => ⟨mem_univ _, endTime_mem p.2⟩)
  have hgbd : ∀ p u, (𝓡∂ 2).IsBoundaryPoint (g p u).1 := fun p u =>
    (hband u).end_boundary p.1 p.2
  have hedge : ∀ p u w, SameBoundaryEdge (g p u).1 (g p w).1 := fun p u w =>
    (isPreconnected_range (continuous_fst.comp (hgs p).continuous)).subset_connectedComponentIn
      ⟨u, rfl⟩ (range_subset_iff.2 fun s => hgbd p s) ⟨w, rfl⟩
  let P := {p : Fin m × Bool // SameBoundaryEdge b (g p 0).1}
  have hP : ∀ (p : P) u, SameBoundaryEdge b (g p.1 u).1 := fun p u => p.2.trans (hedge p.1 0 u)
  have hK : IsCompact (⋃ p : P, (fun u => (g p.1 u).1) '' Icc 0 1) :=
    isCompact_iUnion fun p => isCompact_Icc.image (continuous_fst.comp (hgs p.1).continuous)
  obtain ⟨ψ, δ, Θ, hψ, hΘ, hΘ0, hco, hΘv, hΘfix⟩ := exists_edgeShift hb hm hK (by
    rintro y hy
    obtain ⟨p, u, -, rfl⟩ := mem_iUnion.1 hy
    exact hP p u)
  have hK' : ∀ (p : P) s, (g p.1 (c s)).1 ∈
      insert b (⋃ p : P, (fun u => (g p.1 u).1) '' Icc 0 1) := fun p s =>
    mem_insert_of_mem _ (mem_iUnion.2 ⟨p, c s, hcI s, rfl⟩)
  -- the coordinate along the edge
  have : Nonempty (EuclideanHalfSpace 2) := ⟨edgePoint 0⟩
  let co : S.punctured → ℝ := fun y => (invFun ψ y).1 1
  have hcoψ : ∀ v, co (ψ (edgePoint v)) = v := fun v => by
    simp only [co]
    rw [leftInverse_invFun hψ.1.injective]
    simp [edgePoint_val]
  have hco' : ∀ y ∈ insert b (⋃ p : P, (fun u => (g p.1 u).1) '' Icc 0 1),
      |co y| < δ ∧ ψ (edgePoint (co y)) = y := fun y hy => by
    obtain ⟨v, hv, rfl⟩ := hco y hy
    rw [hcoψ]
    exact ⟨hv, rfl⟩
  let v : P → ℝ → ℝ := fun p s => co (g p.1 (c s)).1
  let h : P → ℝ → ℝ := fun p s => (g p.1 (c s)).2
  have hgc : ∀ p : P, ContMDiff 𝓘(ℝ) thickeningModel ∞ fun s => g p.1 (c s) := fun p =>
    (hgs p.1).comp hcs.contMDiff
  have hhs : ∀ p, ContDiff ℝ ∞ (h p) := fun p =>
    contMDiff_iff_contDiff.1 (contMDiff_snd.comp (hgc p))
  have hvs : ∀ p, ContDiff ℝ ∞ (v p) := fun p => by
    refine contMDiff_iff_contDiff.1 fun s => ?_
    have h1 : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ) ∞ co (g p.1 (c s)).1 := by
      rw [← (hco' _ (hK' p s)).2]
      refine (((contDiff_piLp_apply 2).contMDiff (n := ∞)).comp
        (𝓡∂ 2).contMDiff).contMDiffAt.comp _
        (IsPositiveHalfPlaneChart.contMDiffAt_invFun hψ _)
    exact h1.comp s ((contMDiff_fst.comp (hgc p)) s)
  -- a uniform gap between the heights
  obtain ⟨ε, hε, hgap⟩ : ∃ ε > 0, ∀ (p q : P), p ≠ q → ∀ u ∈ Icc (0 : ℝ) 1,
      ε ≤ |(g p.1 u).2 - (g q.1 u).2| := by
    have key : ∀ pq : {pq : P × P // pq.1 ≠ pq.2}, ∃ ε > 0, ∀ u ∈ Icc (0 : ℝ) 1,
        ε ≤ |(g pq.1.1.1 u).2 - (g pq.1.2.1 u).2| := fun pq => by
      obtain ⟨u₀, hu₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one)
        (((continuous_snd.comp (hgs pq.1.1.1).continuous).sub
          (continuous_snd.comp (hgs pq.1.2.1).continuous)).abs).continuousOn
      refine ⟨_, abs_pos.2 (sub_ne_zero.2 ?_), fun u hu => hmin hu⟩
      exact (hband u₀).heights_ne _ _ (fun e => pq.2 (Subtype.ext e))
        ((hP _ u₀).symm.trans (hP _ u₀))
    choose ε hε hεle using key
    obtain ⟨ε', hε', hle⟩ : ∃ ε' > 0, ∀ pq, ε' ≤ ε pq := by
      cases isEmpty_or_nonempty {pq : P × P // pq.1 ≠ pq.2}
      · exact ⟨1, one_pos, fun pq => isEmptyElim pq⟩
      · obtain ⟨i, hi⟩ := Finite.exists_min ε
        exact ⟨ε i, hε i, hi⟩
    exact ⟨ε', hε', fun p q hpq u hu => (hle ⟨(p, q), hpq⟩).trans (hεle _ u hu)⟩
  let χ : ContDiffBump (0 : ℝ) := ⟨ε / 4, ε / 2, by linarith, by linarith⟩
  let ρ : ℝ → ℝ → ℝ := fun s y => ∑ p : P, (co b - v p s) * χ (y - h p s)
  have hρ : ContDiff ℝ ∞ fun z : ℝ × ℝ => ρ z.1 z.2 := by
    refine ContDiff.sum fun p _ => ?_
    have h1 : ContDiff ℝ ∞ fun z : ℝ × ℝ => co b - v p z.1 :=
      contDiff_const.sub ((hvs p).comp contDiff_fst)
    have h2 : ContDiff ℝ ∞ fun z : ℝ × ℝ => z.2 - h p z.1 :=
      contDiff_snd.sub ((hhs p).comp contDiff_fst)
    have h3 : ContDiff ℝ ∞ (χ : ℝ → ℝ) := χ.contDiff
    exact h1.mul (h3.comp h2)
  have hρs : ∀ s, ContDiff ℝ ∞ (ρ s) := fun s => by
    have h1 : ContDiff ℝ ∞ fun y : ℝ => ((s, y) : ℝ × ℝ) := contDiff_const.prodMk contDiff_id
    have h2 := ContDiff.comp (g := fun z : ℝ × ℝ => ρ z.1 z.2)
      (f := fun y : ℝ => ((s, y) : ℝ × ℝ)) hρ h1
    exact h2
  -- near the height of an end the translation takes it to `b`
  have hnear : ∀ (p : P) s, ∀ᶠ y in 𝓝 (h p s), ρ s y = co b - v p s := fun p s => by
    filter_upwards [Metric.ball_mem_nhds (h p s) (show (0 : ℝ) < ε / 4 by linarith)] with y hy
    rw [Metric.mem_ball, Real.dist_eq] at hy
    simp only [ρ]
    rw [Finset.sum_eq_single p (fun q _ hq => ?_) (fun hp => absurd (Finset.mem_univ p) hp)]
    · rw [χ.one_of_mem_closedBall (by
        simpa [χ, Metric.mem_closedBall, Real.dist_eq] using hy.le), mul_one]
    · have hg : ε ≤ |h q s - h p s| := hgap q p hq (c s) (hcI s)
      rw [χ.zero_of_le_dist (by
        simp only [χ, Real.dist_eq, sub_zero]
        calc ε / 2 ≤ |h q s - h p s| - |y - h p s| := by linarith
          _ ≤ |y - h q s| := by
            rw [abs_sub_comm (h q s)]
            calc |h p s - h q s| - |y - h p s| = |h p s - h q s| - |h p s - y| := by
                  rw [abs_sub_comm y]
              _ ≤ |(h p s - h q s) - (h p s - y)| := abs_sub_abs_le_abs_sub _ _
              _ = |y - h q s| := by congr 1; ring), mul_zero]
  let T : ℝ → Tangle S.punctured := fun s =>
    ⟨n, m, fun i t => Φ i (c s, t), fun i t => Ψ i (c s, t), hband (c s)⟩
  have hlayer : ∀ s (p : (T s).End), IsLayerPoint Θ (ρ s) ((T s).endPoint p).proj := fun s p => by
    by_cases hp : SameBoundaryEdge b (g p 0).1
    · have e := hnear ⟨p, hp⟩ s
      exact .inl (e.mono fun y hy => hy.trans e.self_of_nhds.symm)
    · exact .inr (hΘfix _ (hgbd p (c s)) fun hs => hp (hs.trans (hedge p (c s) 0)))
  let G : ℝ → S.punctured × ℝ → S.punctured × ℝ := fun s => layerMap Θ (ρ s)
  have hG : ContMDiff (𝓘(ℝ).prod thickeningModel) thickeningModel ∞
      fun z : ℝ × (S.punctured × ℝ) => G z.1 z.2 :=
    (hΘ.comp ((hρ.contMDiff.comp (contMDiff_fst.prodMk_space
      (contMDiff_snd.comp contMDiff_snd))).prodMk
        (contMDiff_fst.comp contMDiff_snd))).prodMk (contMDiff_snd.comp contMDiff_snd)
  have hfam := contMDiff_tangentMap_family (g := G) hG
  have hreparam : ContDiff ℝ ∞ fun z : ℝ × ℝ => (c z.1, z.2) :=
    (hcs.comp contDiff_fst).prodMk contDiff_snd
  let Φ' : Fin n → ℝ × ℝ → FramedPoint S.punctured := fun i z =>
    tangentMap thickeningModel thickeningModel (G z.1) (Φ i (c z.1, z.2))
  let Ψ' : Fin m → ℝ × ℝ → FramedPoint S.punctured := fun i z =>
    tangentMap thickeningModel thickeningModel (G z.1) (Ψ i (c z.1, z.2))
  have hΦ' : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ (Φ' i) := fun i => by
    have h1 : ContMDiff 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞
        fun z : ℝ × ℝ => Φ i (c z.1, z.2) := (hΦ i).comp hreparam.contMDiff
    have h2 : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (Prod.fst : ℝ × ℝ → ℝ) := contDiff_fst.contMDiff
    have h3 := hfam.comp (h2.prodMk h1)
    exact h3
  have hΨ' : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ (Ψ' i)
      (univ ×ˢ Icc 0 1) := fun i => by
    have h1 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞
        (fun z : ℝ × ℝ => Ψ i (c z.1, z.2)) (univ ×ˢ Icc 0 1) :=
      (hΨ i).comp hreparam.contMDiff.contMDiffOn fun z hz => ⟨mem_univ _, hz.2⟩
    have h2 : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (Prod.fst : ℝ × ℝ → ℝ) := contDiff_fst.contMDiff
    have h3 := hfam.comp_contMDiffOn (h2.contMDiffOn.prodMk h1)
    exact h3
  have hband' : ∀ s, IsTangleBand (fun i t => Φ' i (s, t)) fun i t => Ψ' i (s, t) := fun s =>
    isTangleBand_layerMap hΘ (hρs s) hΘ0 (T s) (hlayer s)
  refine ⟨Φ', Ψ', hΦ', hΨ', hband', fun p s hp => ?_, fun p s hp => ?_, fun s hs => ?_⟩
  · show Θ (ρ s (g p (c s)).2) (g p (c s)).1 = b
    rw [(hnear ⟨p, hp⟩ s).self_of_nhds]
    obtain ⟨h1, h2⟩ := hco' _ (hK' ⟨p, hp⟩ s)
    obtain ⟨h3, h4⟩ := hco' b (mem_insert _ _)
    conv_lhs => arg 2; rw [← h2]
    exact (hΘv _ _ h1 h3).trans h4
  · show Θ (ρ s (g p (c s)).2) (g p (c s)).1 = (g p (c s)).1
    exact (hΘfix _ (hgbd p (c s))
      fun hs => hp (hs.trans (hedge p (c s) 0))).self_of_nhds _
  · have hid : G s = id := funext fun z => by
      refine Prod.ext ?_ rfl
      have hz : ρ s z.2 = 0 := Finset.sum_eq_zero fun p _ => by
        have : v p s = co b := congrArg co (hs p.1 p.2)
        rw [this, sub_self, zero_mul]
      show Θ (ρ s z.2) z.1 = z.1
      rw [hz, hΘ0]
    constructor <;> intro i t <;>
      · show tangentMap thickeningModel thickeningModel (G s) _ = _
        rw [hid, tangentMap_id]
        rfl

/-- Every link is isotopic to a link with all its ends over the chosen points. -/
theorem exists_isIsotopic_endsOver (hB : IsDual S B)
    {α : StatedTangle S.punctured} (hα : S.IsLink α) :
    ∃ β, α.IsIsotopic β ∧ S.IsLink β ∧ EndsOver S B β := by
  classical
  let τ : S.punctured × ℝ → S.punctured := fun z =>
    if hz : (𝓡∂ 2).IsBoundaryPoint z.1 ∧ HasMarkedCircle z.1 then
      (hB.exists_edge hz.1 hz.2).choose else z.1
  have hτB : ∀ z : S.punctured × ℝ, (𝓡∂ 2).IsBoundaryPoint z.1 → HasMarkedCircle z.1 →
      (τ z : S.carrier) ∈ B ∧ SameBoundaryEdge z.1 (τ z) := fun z h1 h2 => by
    simp only [τ, dif_pos (And.intro h1 h2)]
    exact (hB.exists_edge h1 h2).choose_spec
  have hτ : ∀ z : S.punctured × ℝ, (𝓡∂ 2).IsBoundaryPoint z.1 → SameBoundaryEdge z.1 (τ z) :=
    fun z h1 => by
      by_cases h2 : HasMarkedCircle z.1
      · exact (hτB z h1 h2).2
      · simp only [τ, dif_neg (fun h => h2 h.2 :
          ¬((𝓡∂ 2).IsBoundaryPoint z.1 ∧ HasMarkedCircle z.1))]
        exact mem_connectedComponentIn h1
  obtain ⟨β, hαβ, hβ⟩ := exists_endPoints_eq S.puncturedOrientation α τ hτ fun z h1 => by
    by_cases h2 : HasMarkedCircle z.1
    · have hm := h2.of_sameBoundaryEdge (hτB z h1 h2).2
      have hb := (hτB z h1 h2).2.symm.mem_boundary
      exact hB.eq_of_edge (hτB (τ z, z.2) hb hm).1 (hτB z h1 h2).1
        (hτB (τ z, z.2) hb hm).2.symm
    · have e : τ z = z.1 := dif_neg fun h => h2 h.2
      rw [e]
      exact e
  have hl := isLink_of_isIsotopic hα hαβ
  refine ⟨β, hαβ, hl, fun p => ?_⟩
  have hp : τ (β.endPoint p).proj = (β.endPoint p).proj.1 := hβ _ ⟨p, rfl⟩
  rw [← hp]
  exact (hτB _ (β.isTangleBand.end_boundary p.1 p.2) (hl.2 p)).1

/-- Two links with their ends over the chosen points that are isotopic are joined by one family
of such links. -/
theorem isPinnedStep_of_isIsotopic (hB : IsDual S B)
    {α β : StatedTangle S.punctured} (hα : S.IsLink α) (hαB : EndsOver S B α)
    (hβB : EndsOver S B β)
    (h : α.IsIsotopic β) : IsPinnedStep S B α β := by
  classical
  obtain ⟨e, r, ⟨f, q, Φ₀, Ψ₀, hΦ₀, hΨ₀, hb₀, h0, h0', h1, h1'⟩, hs⟩ :=
    isotopyStep_of_isIsotopic h
  suffices key : ∀ A : Finset (Fin α.numArcs × Bool),
      ∃ (Φ : Fin α.numLoops → ℝ × ℝ → FramedPoint S.punctured)
        (Ψ : Fin α.numArcs → ℝ × ℝ → FramedPoint S.punctured),
        (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ (Φ i)) ∧
        (∀ i, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ (Ψ i) (univ ×ˢ Icc 0 1)) ∧
        (∀ s, IsTangleBand (fun i t => Φ i (s, t)) fun i t => Ψ i (s, t)) ∧
        (∀ p ∈ A, ∀ s, ((Ψ p.1 (s, endTime p.2)).proj.1 : S.carrier) ∈ B) ∧
        (∀ i t, Φ i (0, t) = α.loop i t) ∧
        (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, Ψ i (0, t) = α.arc i t) ∧
        (∀ i t, Φ i (1, t) = β.loop (f i) (if q i then -t else t)) ∧
        ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, Ψ i (1, t) = β.arc (e i) (if r i then 1 - t else t) by
    obtain ⟨Φ, Ψ, hΦ, hΨ, hb, hA, k0, k0', k1, k1'⟩ := key Finset.univ
    exact ⟨e, r, f, q, Φ, Ψ, hΦ, hΨ, hb, fun s i c => hA (i, c) (Finset.mem_univ _) s,
      k0, k0', k1, k1', hs⟩
  intro A
  induction A using Finset.induction_on with
  | empty =>
    exact ⟨Φ₀, Ψ₀, hΦ₀, hΨ₀, hb₀, fun p hp => absurd hp (Finset.notMem_empty p), h0, h0', h1, h1'⟩
  | @insert a A _ ih =>
    obtain ⟨Φ, Ψ, hΦ, hΨ, hb, hA, k0, k0', k1, k1'⟩ := ih
    have hend0 : ∀ p : Fin α.numArcs × Bool,
        (Ψ p.1 (0, endTime p.2)).proj.1 = (α.endPoint p).proj.1 := fun p => by
      rw [k0' _ _ (endTime_mem p.2)]
      rfl
    have hend1 : ∀ p : Fin α.numArcs × Bool,
        ((Ψ p.1 (1, endTime p.2)).proj.1 : S.carrier) ∈ B := fun p => by
      rw [k1' _ _ (endTime_mem p.2), show (if r p.1 then 1 - endTime p.2 else endTime p.2) =
        endTime (xor (r p.1) p.2) by cases r p.1 <;> cases p.2 <;> simp [endTime]]
      exact hβB (e p.1, _)
    set b := (α.endPoint a).proj.1
    have hbB : (b : S.carrier) ∈ B := hαB a
    obtain ⟨Φ', Ψ', hΦ', hΨ', hb', hon, hoff, hsame⟩ := exists_family_edgePinned hΦ hΨ hb
      (b := b) (α.isTangleBand.end_boundary a.1 a.2) (hα.2 a)
    have hedge : ∀ (p : Fin α.numArcs × Bool) s,
        SameBoundaryEdge (Ψ p.1 (0, endTime p.2)).proj.1 (Ψ p.1 (s, endTime p.2)).proj.1 :=
      fun p s => (isPreconnected_range ((continuous_fst.comp (FiberBundle.continuous_proj
        (EuclideanSpace ℝ (Fin 2) × ℝ)
        (TangentSpace thickeningModel : S.punctured × ℝ → Type _))).comp
        ((hΨ p.1).continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
          fun σ => ⟨mem_univ _, endTime_mem p.2⟩))).subset_connectedComponentIn ⟨0, rfl⟩
        (range_subset_iff.2 fun σ => (hb σ).end_boundary p.1 p.2) ⟨s, rfl⟩
    have hfix : ∀ s, Real.smoothTransition s = s → (s = 0 ∨ s = 1) →
        ∀ p : Fin α.numArcs × Bool, SameBoundaryEdge b (Ψ p.1 (0, endTime p.2)).proj.1 →
          (Ψ p.1 (Real.smoothTransition s, endTime p.2)).proj.1 = b := by
      intro s hs' h01 p hp
      rw [hs']
      refine (hB.eq_of_edge hbB ?_ (hp.trans (hedge p s))).symm
      rcases h01 with rfl | rfl
      · rw [hend0]; exact hαB p
      · exact hend1 p
    obtain ⟨e0, e0'⟩ := hsame 0 (hfix 0 Real.smoothTransition.zero (.inl rfl))
    obtain ⟨e1, e1'⟩ := hsame 1 (hfix 1 Real.smoothTransition.one (.inr rfl))
    refine ⟨Φ', Ψ', hΦ', hΨ', hb', fun p hp s => ?_, fun i t => ?_, fun i t ht => ?_,
      fun i t => ?_, fun i t ht => ?_⟩
    · by_cases hpb : SameBoundaryEdge b (Ψ p.1 (0, endTime p.2)).proj.1
      · rw [hon p s hpb]; exact hbB
      · rw [hoff p s hpb]
        rcases Finset.mem_insert.1 hp with rfl | hp
        · refine absurd ?_ hpb
          rw [hend0]
          exact mem_connectedComponentIn (α.isTangleBand.end_boundary p.1 p.2)
        · exact hA p hp _
    · rw [e0, Real.smoothTransition.zero, k0]
    · rw [e0', Real.smoothTransition.zero, k0' i t ht]
    · rw [e1, Real.smoothTransition.one, k1]
    · rw [e1', Real.smoothTransition.one, k1' i t ht]

end Skein.MarkedBridge
