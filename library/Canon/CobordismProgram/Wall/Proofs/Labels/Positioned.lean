import Canon.CobordismGeneral.FramedFunctions.Proofs.Straight.Deformation
import Canon.CobordismLow.DimensionTwo.Proofs.Framed.Widen
import Canon.CobordismProgram.Wall.Proofs.Labels.Lift
import Canon.CobordismProgram.Wall.Proofs.Labels.Values

/-!
# Coordinates of a wall in which its boundary is in position

The change of the frame of a wall which straightens it in given coordinates is made by a
deformation of the family keeping the wall and, with a tolerance, open conditions on the data of
the wall.  So once the critical points of the wall are in clusters, its coordinates are put in
position over the boundary as for a family by itself, through families with a wall.

## Main results

* `CobordismProgram.Wall.exists_liftedStraight`: the lifted change of frame.
* `CobordismProgram.Wall.exists_positioned_of_clustered`: the coordinates in position.
-/

open CategoryTheory Simplicial Set Filter Metric Canon Canon.Bordism
open CobordismGeneral
open CobordismGeneral.FramedFunctions
open CobordismGeneral.Sites (frameCoords_combination)
open CobordismLow.DimensionTwo (criticalPoints)
open CobordismLow.DimensionOne (pullPoint)
open CobordismLow.Generic (atParam IsChartBound exists_isChartBound)
open CobordismLow.Opens (value)
open CobordismLow.Tower (Deformation)
open scoped Topology ContDiff unitInterval

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismProgram.Wall

section ChartBound

variable {n m N : ℕ} {k : Fin (n + 1) → ℕ} {a : SimplexCategory} {L : Type} [TopologicalSpace L]
  {x : StructuredFamily (fieldStructure (labelType (n + 1) L)) m k a}

/-- Coordinates enough for a family are enough for its wall. -/
theorem IsWalled.isChartBound_wallFamily (hx : IsWalled x)
    (hN : IsChartBound x.family (N + 1)) : IsChartBound (wallFamily hx).family (N + 1) := by
  have htrans : ∀ p ∈ x.family.total, p.1.1 0 = 0 →
      ∃ v ∈ verticalTangent x.family.total p, v.1 0 ≠ 0 := fun p hp h0 ↦
    ⟨(value x ⟨p, hp⟩).1 (Fin.last n),
      ((x.str : TangentField (labelType (n + 1) L) x.family.total).isAdmissible ⟨p, hp⟩).2 _,
      (hx.inward ⟨p, hp⟩ h0).ne'⟩
  obtain ⟨hzero, htotal, -⟩ := exists_chart_wallSet hN.zero hN.total htrans
  refine ⟨?_, fun β ↦ ?_, ?_⟩
  · change ∀ q ∈ (wallBordism hx).total, _
    rw [total_wallBordism]
    exact hzero
  · refine (exists_chart_wallSet (fun p hp ↦ hN.zero p (mem_total_of_mem β hp)) (hN.part β)
      fun p hp h0 ↦ ?_).2.1
    rw [BordismFamily.verticalTangent_part x.family hp]
    exact htrans p (mem_total_of_mem β hp) h0
  · change IsFibrewiseSubmanifold n (inclPoint (N + 1) ⁻¹' (wallBordism hx).total)
    rw [total_wallBordism]
    exact htotal

end ChartBound

variable {n m N : ℕ} {k : Fin (n + 2) → ℕ} {b : SimplexCategory} {L : Type} [TopologicalSpace L]
  [AddCommGroup L] [Module ℝ L] [ContinuousSMul ℝ L] [ContinuousAdd L] [TietzeExtension.{0} L]
  {x : StructuredFamily (fieldStructure (labelType (n + 2) L)) m k b}

/-- **The frame of the wall becomes straight.** Where a map takes the frame of the wall at its
critical points nearly to the coordinate vectors, the family deforms through families with a wall,
changing nothing but the frame, to one for which the map gives coordinates near the critical
points of the wall; conditions on the wall held with that tolerance are kept. -/
theorem exists_liftedStraight (hx : IsWalled x) (hN : IsChartBound (wallFamily hx).family N)
    {U : Set (Coords (n + 1) N × TopologicalSimplex b.len)} (hU : IsOpen U)
    {ξ : Coords (n + 1) N × TopologicalSimplex b.len → Fin (n + 1) → ℝ}
    (hξ : IsSmoothAlongFibres ξ U) (hcrit : criticalSet (wallFamily hx) N ⊆ U)
    {ε : ℝ} (hε : 0 < ε) (hε₁ : (n + 1) * ε ≤ 1 / 8)
    (hnear : ∀ q ∈ criticalSet (wallFamily hx) N,
      ∀ (h : inclPoint N q ∈ (wallFamily hx).family.total) (i : Fin (n + 1)),
        dist (fibreDeriv ξ q (frameVector (labelReading L) (wallFamily hx) N ⟨_, h⟩ i))
          (Pi.single i 1) ≤ ε) :
    ∃ (y : StructuredFamily (fieldStructure (labelType (n + 2) L)) m k b) (hy : IsWalled y)
      (G : Deformation x y) (hf : (wallFamily hy).family = (wallFamily hx).family)
      (U' : Set (Coords (n + 1) N × TopologicalSimplex b.len)),
      y.family = x.family ∧ IsCoordinates (wallFamily hy) U' ξ ∧
      (∀ p (hp : p ∈ (wallFamily hy).family.total),
        (value (wallFamily hy) ⟨p, hp⟩).2 = (value (wallFamily hx) ⟨p, hf ▸ hp⟩).2) ∧
      G.KeepsOver IsWalled univ ∧
      ∀ (Q : CriticalData (n + 1) L → Prop) (S : Set (TopologicalSimplex b.len)),
        (∀ s ∈ S, HasFrameTolerance (4 * (n + 1) * ε) Q (atParam (wallFamily hx) s)) →
          G.KeepsOver (IsWallDataIn Q) S := by
  obtain ⟨A, U', hU', hU'U, hcrit', hA, hA0, hA1⟩ :=
    exists_frameCorrection hN hU hξ hcrit hε hε₁ hnear
  obtain ⟨y, hy, G, hf, hfy, -, hval, hmem⟩ := exists_liftedValues hx A
    (fun z ↦ (hA z).1.trans (by linarith)) hA0 0 isClosed_empty
    (fun _ _ h ↦ h.elim) fun _ h ↦ h.elim
  have hN' : IsChartBound (wallFamily hy).family N := hf ▸ hN
  refine ⟨y, hy, G, hf, U', hfy,
    ⟨hN', ⟨hU', hξ.mono hU'U, fun q hq h i ↦ ?_⟩, fun q hq ↦ ?_⟩,
    fun p hp ↦ by rw [hval p hp]; exact add_zero _,
    fun s _ r ↦ (hmem s r).fst, fun Q S hQS s hs r ↦ ?_⟩
  · have hq' : inclPoint N q ∈ (wallFamily hx).family.total := hf ▸ h
    have hc : ((projLinear (n + 1) N (inclPoint N q).1, (inclPoint N q).2) :
        Coords (n + 1) N × TopologicalSimplex b.len) = q := by
      simp [inclPoint_eq, projLinear_inclLinear]
    have h₁ := hA1 ⟨_, hq'⟩ (by rw [hc]; exact hq)
    rw [hc] at h₁
    rw [frameVector, hval _ h]
    change fibreDeriv ξ q (projLinear (n + 1) N
      (mixFrame (value (wallFamily hx) ⟨_, hq'⟩).1 (A _) i)) = _
    simp only [mixFrame, map_sum, map_smul]
    have h₂ := DFunLike.congr_fun h₁ (Pi.single i 1)
    simp only [readingEnd, mul_apply_eq_comp, ContinuousLinearMap.comp_apply,
      frameMap_apply, map_sum, map_smul, one_apply_eq_self] at h₂
    exact h₂
  · have hq' : inclPoint N q ∈ criticalPoints (wallFamily hx).family (Fin.last n) := by
      rw [← hf]
      exact hq
    simpa [inclPoint_eq, projLinear_inclLinear] using hcrit' ⟨_, hq'.1⟩ hq'
  · obtain ⟨h, hfam, hv⟩ := hmem s r
    refine ⟨h, fun p c hc hcr ↦ ?_⟩
    have hp : p.1 ∈ (atParam (wallFamily hx) s).family.total :=
      (Set.ext_iff.1 (congrArg (fun f ↦ f.total) hfam) p.1).1 p.2
    obtain ⟨hp', e⟩ := hv p.1 p.2
    rw [show value (wallFamily h) p = value (wallFamily h) ⟨p.1, p.2⟩ from rfl, e] at hc ⊢
    change IsFrameChart _ _ (mixFrame _ _) c at hc
    simp only [ContinuousMap.zero_apply, smul_zero, add_zero]
    exact hQS s hs ⟨p.1, hp⟩ _ (hA _).1 c
      (by rw [show fibre (wallFamily h).family.total p.1.2 =
            fibre (atParam (wallFamily hx) s).family.total p.1.2 from
          congrArg (fun f ↦ fibre f.total p.1.2) hfam] at hc
          exact hc) hcr

/-- **The wall in coordinates with the boundary in position.** A family with a wall whose data
over the boundary are in an open class of adapted data, and which for every tolerance deforms,
fixing the boundary, to one with separated clusters of critical points on the wall, deforms through
families with a wall, keeping such data over the boundary, to one whose wall has coordinates near
its critical points in which those over the boundary are in position and which are injective on
clusters of interior ones. -/
theorem exists_positioned_of_clustered {κ : L → (Fin (n + 1) → ℝ) →L[ℝ] ℝ} (hκ : Continuous κ)
    {P : CriticalData (n + 1) L → Prop} (hP : IsOpenCondition P)
    (hadapted : ∀ z : CriticalJet (n + 1) L, P (ofJet z) → IsAdapted z.1 z.2.1 (κ z.2.2.2))
    (hx : IsWalled x)
    (hbd : ∀ s : TopologicalSimplex b.len, (∃ i, s i = 0) → IsWallDataIn P (atParam x s))
    (hclus : ∀ ε > 0, ∃ (y : StructuredFamily (fieldStructure (labelType (n + 2) L)) m k b)
      (hy : IsWalled y) (G : Deformation x y) (N₀ : ℕ) (c δ : ℝ),
      G.FixesOver {s | ∃ i, s i = 0} ∧ G.KeepsOver IsWalled univ ∧ 0 < c ∧ 0 < δ ∧
      (∀ s, IsSeparatedAt (labelReading L) (wallFamily hy) (Fin.last n) N₀ ε c δ s) ∧
      ∀ s, HasClustersIn (range fun w : Coords (n + 1) N₀ ↦
        projLinear (n + 1) N₀ ⁻¹' ball w (δ / 2)) (wallFamily hy).family (Fin.last n) s) :
    ∃ (y : StructuredFamily (fieldStructure (labelType (n + 2) L)) m k b) (hy : IsWalled y)
      (G : Deformation x y) (N : ℕ)
      (W : Set (Coords (n + 1) (N + 1) × TopologicalSimplex b.len))
      (ξ : Coords (n + 1) (N + 1) × TopologicalSimplex b.len → (Fin (n + 1) → ℝ)),
      G.KeepsOver IsWalled univ ∧ G.KeepsOver (IsWallDataIn P) {s | ∃ i, s i = 0} ∧
      IsChartBound y.family (N + 1) ∧ IsCoordinates (wallFamily hy) W ξ ∧
      (∀ q ∈ criticalSet (wallFamily hy) (N + 1), (∃ i, q.2 i = 0) →
        IsPositionedAt κ (wallFamily hy) ξ q) ∧
      ∀ q ∈ criticalSet (wallFamily hy) (N + 1), (∀ i, q.2 i ≠ 0) → ∃ C, q ∈ C ∧ IsCompact C ∧
        C ⊆ criticalSet (wallFamily hy) (N + 1) ∩ Prod.snd ⁻¹' {q.2} ∧
        IsCompact ((criticalSet (wallFamily hy) (N + 1) ∩ Prod.snd ⁻¹' {q.2}) \ C) ∧
        InjOn ξ C := by
  set S : Set (TopologicalSimplex b.len) := {s | ∃ i, s i = 0} with hSdef
  have hS : IsClosed S := CobordismLow.isClosed_setOf_exists_eq_zero (ι := Fin (b.len + 1))
  have hwallAt : ∀ {z : StructuredFamily (fieldStructure (labelType (n + 2) L)) m k b}
      (hz : IsWalled z) (s : TopologicalSimplex b.len), IsWallDataIn P (atParam z s) →
      HasCriticalPointsIn P (atParam (wallFamily hz) s) := fun hz s ⟨_, h⟩ ↦ by
    rw [atParam, ← wallFamily_pullField hz (ContinuousMap.const _ s)]
    exact h
  -- the size of the changes of the frame
  obtain ⟨η, hη, htol⟩ := exists_frameTolerance (x := wallFamily hx) hP hS
    fun s hs ↦ hwallAt hx s (hbd s hs)
  obtain ⟨ε, hε, hε₁, hεη⟩ := exists_pos_mul_le n hη
  obtain ⟨y, hy, G₁, N₀, c, δ, hfix, hwall₁, hc, hδ, hsep, hclus⟩ := hclus ε hε
  have hsame : ∀ s ∈ S, atParam (wallFamily hy) s = atParam (wallFamily hx) s := fun s hs ↦ by
    have key : ∀ (z : StructuredFamily (fieldStructure (labelType (n + 2) L)) m
        k ⦋0⦌) (h : IsWalled z) (_ : z = atParam x s),
        wallFamily h = wallFamily (hx.pullField (ContinuousMap.const _ s)) := by
      rintro z h rfl
      rfl
    exact (wallFamily_pullField hy (ContinuousMap.const _ s)).symm.trans
      ((key _ (hy.pullField _) (hfix.atParam_eq hs)).trans
        (wallFamily_pullField hx (ContinuousMap.const _ s)))
  have hbdP : ∀ s ∈ S, HasCriticalPointsIn P (atParam (wallFamily hy) s) := fun s hs ↦
    hsame s hs ▸ hwallAt hx s (hbd s hs)
  have hbdtol : ∀ s ∈ S, HasFrameTolerance η P (atParam (wallFamily hy) s) := fun s hs ↦
    hsame s hs ▸ htol s hs
  have hQ : ∀ z : CriticalJet (n + 1) L, P (ofJet z) → ∀ w ≠ 0, z.1 w = 0 →
      z.2.1 w w w ≠ 0 := fun z hz w hw hker ↦
    left_ne_zero_of_mul ((hadapted z hz).2 w hw hker).ne'
  -- coframe and tie at the critical points of the wall
  obtain ⟨N, hNy⟩ : ∃ N, IsChartBound y.family (N + 1) := by
    obtain ⟨N, hN⟩ := exists_isChartBound y.family
    exact ⟨N, hN.mono N.le_succ⟩
  have hN := hy.isChartBound_wallFamily hNy
  set π := coordProj (n + 1) N₀ (N + 1)
  set K := criticalSet (wallFamily hy) (N + 1) with hKdef
  have hK : IsCompact K := isCompact_criticalSet hN
  set A := projectedCoframe (wallFamily hy) N₀ (N + 1) with hAdef
  have hA : ContinuousOn A K := continuousOn_projectedCoframe hsep
  let KB := K ∩ Prod.snd ⁻¹' S
  obtain ⟨τ, ρ, hρ, hτ, hτs, htie⟩ := exists_tie (x := wallFamily hy) hN hκ (K := KB)
    (hK.inter_right (hS.preimage continuous_snd)) inter_subset_left
    (fun q hq h d hd hcrit ↦ by
      have hd' := criticalData_of_atParam (p := ⟨_, h⟩) (hbdP _ hq.2) hd hcrit
      rw [criticalData_eq_ofJet hd.contDiffAt_snd] at hd' ⊢
      exact (isAdaptedData_ofJet_iff _).2 (hadapted _ hd'))
    (θ := fun q ↦ (A q).comp π)
    ((hA.mono inter_subset_left).clm_comp continuousOn_const)
    fun q hq h i ↦ projectedCoframe_frameVector hN hsep hq.1 i
  let Γ := fun q ↦ (τ q).bilinearComp (A q) (A q)
  have hΓ : ContinuousOn Γ KB := by
    refine continuousOn_clm_apply.2 fun u ↦ continuousOn_clm_apply.2 fun w ↦ ?_
    have hAu : ∀ u, ContinuousOn (fun q ↦ A q u) KB := fun u ↦
      (hA.mono inter_subset_left).clm_apply continuousOn_const
    exact (hτ.clm_apply (hAu u)).clm_apply (hAu w)
  -- the selection
  obtain ⟨U, z, hU, hKU, hsm, hUz, hzc, hzB⟩ := exists_straightSelection π hK hS
    (fun p hp ↦ finite_setOf_mem_criticalSet hQ (hbdP p hp)) hA hΓ
    (fun q _ _ u w ↦ hτs q _ _) hc hρ fun p _ ↦ by
      obtain ⟨V, hV, hVo, hVd, hVcov, hVdiam⟩ := exists_pieces (N := N + 1) (hclus p)
      refine ⟨V, hV, hVo, hVd, hVcov, fun U hU e he e' he' hK₁ hK₂ ↦ ?_⟩
      rcases eq_or_ne e e' with rfl | hne
      · rwa [sub_self, norm_zero]
      · exact (norm_projectedCoframe_sub_lt hsep hK₁ hK₂ hne (hVdiam U hU e he e' he')).1
  set ξ := fun q : Coords (n + 1) (N + 1) × TopologicalSimplex b.len ↦ quadraticMap (z q) (π q.1)
  -- the frame of the wall becomes straight
  have hnear : ∀ q ∈ K, ∀ (h : inclPoint (N + 1) q ∈ (wallFamily hy).family.total)
      (i : Fin (n + 1)), dist (fibreDeriv ξ q (frameVector (labelReading L) (wallFamily hy) (N + 1)
        ⟨_, h⟩ i)) (Pi.single i 1) ≤ ε := by
    intro q hq h i
    rw [(hUz q (hKU hq)).2.1, ContinuousLinearMap.comp_apply]
    exact dist_projected_frameVector_le hN hsep hq (hzc q hq).le i
  obtain ⟨y', hy', G₂, hf, U', hfy, hcoord, hlabel, hwall₂, hkeep₂⟩ :=
    exists_liftedStraight hy hN hU hsm hKU hε hε₁ hnear
  obtain ⟨G, hG⟩ := CobordismLow.Tower.exists_concatenation G₁ G₂
  have hcritEq : criticalSet (wallFamily hy') (N + 1) = K := by
    rw [hKdef, criticalSet, criticalSet, hf]
  refine ⟨y', hy', G, N, U', ξ, hG _ _ hwall₁ hwall₂,
    hG _ _ (hfix.keepsOver hbd) (hkeep₂ P S fun s hs p M hM ↦ hbdtol s hs p M (hM.trans hεη)),
    hfy ▸ hNy, hcoord, fun q hq hqS h d hd htr hcr ↦ ?_, fun q hq hqi ↦ ?_⟩
  · rw [hcritEq] at hq
    have hqU := hKU hq
    obtain ⟨hd₁, hd₂⟩ := hzB q hq hqS
    have hev := (hUz q hqU).2.2
    have hπ : ‖π‖ ≤ 1 := norm_coordProj_le N₀ (N + 1)
    rw [hlabel _ h]
    refine htie q ⟨hq, hqS⟩ (hf ▸ h) ξ ((hsm.1 q hqU).of_le (WithTop.coe_le_coe.2 le_top))
      ?_ ?_ _ d (by rw [show (wallFamily hy).family.total = (wallFamily hy').family.total from
        (congrArg (fun f ↦ f.total) hf).symm]; exact hd) htr
    · show ‖fibreDeriv ξ q - (A q).comp π‖ ≤ ρ
      rw [(hUz q hqU).2.1, ← ContinuousLinearMap.sub_comp]
      exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_of_le_one_right (norm_nonneg _) hπ)).trans hd₁.le
    · rw [show fibreDeriv (fibreDeriv ξ) q = fderiv ℝ (fderiv ℝ fun e ↦ ξ (e, q.2)) q.1 from rfl,
        hev.fderiv.fderiv_eq, fderiv_fderiv_quadraticMap_comp]
      exact le_of_eq_of_le (congrArg (‖·‖) (ContinuousLinearMap.ext fun u ↦
        ContinuousLinearMap.ext fun w ↦ rfl))
        ((norm_bilinearComp_self_le ((z q).2 + (z q).2.flip - Γ q) hπ).trans hd₂.le)
  · rw [hcritEq] at hq ⊢
    obtain ⟨V, -, hVo, hVd, hVcov, hVdiam⟩ := exists_pieces (N := N + 1) (hclus q.2)
    exact exists_cluster_injOn π hK hKU (fun q hq ↦ (hUz q hq).1) hzc hq hVo hVd hVcov
      fun U hU e he e' he' hne hK₁ hK₂ ↦
        norm_projectedCoframe_sub_lt hsep hK₁ hK₂ hne (hVdiam U hU e he e' he')

end CobordismProgram.Wall

end
