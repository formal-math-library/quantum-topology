import Canon.CobordismGeneral.FramedFunctions.Proofs.Generic.ClassClusters
import Canon.CobordismGeneral.FramedFunctions.Proofs.Generic.FrameSeparation
import Canon.CobordismGeneral.FramedFunctions.Proofs.OpenAdapted
import Canon.CobordismGeneral.FramedFunctions.Proofs.Straight.Cluster
import Canon.CobordismGeneral.FramedFunctions.Proofs.Straight.FrameChange
import Canon.CobordismGeneral.FramedFunctions.Proofs.Straight.Selection
import Canon.CobordismGeneral.FramedFunctions.Proofs.Straight.Tie
import Canon.Lemmas.CobordismGeneral.Sites.FrameCoords
import Canon.Lemmas.CobordismLow.Generic.SimplexBoundary

/-!
# Coordinates in which the boundary is in position

A family with adapted critical data over the boundary deforms, keeping such data there, to one
with coordinates near its critical points in which those over the boundary are in position and
in which each interior critical point has a cluster of critical points of its member with distinct
coordinates.  The deformation is tracked by a move of the first coordinates of the family, inside a
given open set of them.

## Main results

* `CobordismGeneral.FramedFunctions.exists_deformation_positioned`: the deformation.
-/

open CategoryTheory Simplicial Set Filter Metric Canon Canon.Bordism
open CobordismLow.DimensionTwo (criticalPoints)
open CobordismLow.Generic (atParam IsChartBound)
open CobordismLow.Opens (value)
open CobordismGeneral.Sites (frameCoords frameCoords_combination continuousAt_frameCoords)
open scoped Topology ContDiff

noncomputable section

namespace CobordismGeneral.FramedFunctions

variable {n m : ℕ} {k : Fin (n + 1) → ℕ} {b : SimplexCategory} {L : Type} [TopologicalSpace L]

/-- The projection of coordinates to fewer or more of them. -/
def coordProj (n N₀ N : ℕ) : Coords n N →L[ℝ] Coords n N₀ :=
  (projLinear n N₀).comp (inclLinear n N)

/-- The projection does not increase lengths. -/
theorem norm_coordProj_le (N₀ N : ℕ) : ‖coordProj (n + 1) N₀ N‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
  rw [one_mul, Prod.norm_def]
  refine max_le ((pi_norm_le_iff_of_nonneg (norm_nonneg u)).2 fun j ↦ ?_) (norm_snd_le u)
  by_cases h : (j : ℕ) < N
  · simpa [coordProj, projLinear, inclLinear, h] using
      (norm_le_pi_norm u.1 ⟨j, h⟩).trans (norm_fst_le u)
  · simp [coordProj, projLinear, inclLinear, h]

variable {x y : StructuredFamily (fieldStructure (labelType (n + 1) L)) m k b} {N N₀ : ℕ}

/-- The projection of the frame in all coordinates is the frame in fewer. -/
theorem frameVector_eq_coordProj (hN : IsChartBound y.family N)
    {q : Coords (n + 1) N × TopologicalSimplex b.len} (h : inclPoint N q ∈ y.family.total)
    (i : Fin (n + 1)) :
    coordProj (n + 1) N₀ N (frameVector (labelReading L) y N ⟨_, h⟩ i) =
      frameVector (labelReading L) y N₀ ⟨_, h⟩ i := by
  change projLinear (n + 1) N₀ (inclLinear (n + 1) N _) = _
  rw [inclLinear_frameVector hN h]
  rfl

/-- The second derivative of a polynomial of degree two of a projection. -/
theorem fderiv_fderiv_quadraticMap_comp {E E₀ G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (z : (E₀ →L[ℝ] G) × (E₀ →L[ℝ] E₀ →L[ℝ] G)) (π : E →L[ℝ] E₀) (e : E) :
    fderiv ℝ (fderiv ℝ fun e ↦ quadraticMap z (π e)) e = (z.2 + z.2.flip).bilinearComp π π := by
  have hd : fderiv ℝ (π : E → E₀) = fun _ ↦ π := funext fun e ↦ π.fderiv
  refine ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ ?_
  have h := fderiv_fderiv_comp (ξ := quadraticMap z) (c := π) (x := e)
    (((contDiff_quadraticMap (E := E₀) (G := G)).comp
      (contDiff_id.prodMk contDiff_const)).contDiffAt.of_le (WithTop.coe_le_coe.2 le_top))
    π.contDiff.contDiffAt u v
  rw [Function.comp_def] at h
  rw [h, fderiv_fderiv_quadraticMap, hd]
  simp

/-- A bilinear map read by a contraction is no larger. -/
theorem norm_bilinearComp_self_le {E E₀ G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : E₀ →L[ℝ] E₀ →L[ℝ] G) {π : E →L[ℝ] E₀} (hπ : ‖π‖ ≤ 1) :
    ‖B.bilinearComp π π‖ ≤ ‖B‖ :=
  ContinuousLinearMap.opNorm_le_bound₂ _ (norm_nonneg B) fun u w ↦ by
    refine (ContinuousLinearMap.le_opNorm₂ B (π u) (π w)).trans ?_
    gcongr
    exacts [(π.le_opNorm u).trans (mul_le_of_le_one_left (norm_nonneg _) hπ),
      (π.le_opNorm w).trans (mul_le_of_le_one_left (norm_nonneg _) hπ)]

/-- Some positive step is small beside an eighth and beside a positive number. -/
theorem exists_pos_mul_le (n : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, (n + 1) * ε ≤ (1 / 8 : ℝ) ∧ 4 * (n + 1) * ε ≤ η := by
  refine ⟨min (1 / 8) (η / 4) / (n + 1), div_pos (lt_min (by norm_num) (by linarith))
    (by positivity), ?_, ?_⟩
  · rw [mul_div_cancel₀ _ (by positivity)]
    exact min_le_left _ _
  · rw [mul_assoc, mul_div_cancel₀ _ (by positivity)]
    linarith [min_le_right (1 / 8 : ℝ) (η / 4)]

/-- A quadratic map of a projection whose derivatives are near given ones has derivatives along
fibres near those read through the projection. -/
theorem norm_fibreDeriv_selection_sub_le {E E₀ G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {P : Type} {z : E × P → (E₀ →L[ℝ] G) × (E₀ →L[ℝ] E₀ →L[ℝ] G)} {π : E →L[ℝ] E₀}
    (hπ : ‖π‖ ≤ 1) {q : E × P} {A : E₀ →L[ℝ] G} {Γ : E₀ →L[ℝ] E₀ →L[ℝ] G} {ρ : ℝ}
    (hd : fibreDeriv (fun q ↦ quadraticMap (z q) (π q.1)) q =
      (quadraticDeriv (z q) (π q.1)).comp π)
    (hev : (fun e ↦ quadraticMap (z (e, q.2)) (π e)) =ᶠ[𝓝 q.1]
      fun e ↦ quadraticMap (z q) (π e))
    (h₁ : ‖quadraticDeriv (z q) (π q.1) - A‖ ≤ ρ) (h₂ : ‖(z q).2 + (z q).2.flip - Γ‖ ≤ ρ) :
    ‖fibreDeriv (fun q ↦ quadraticMap (z q) (π q.1)) q - A.comp π‖ ≤ ρ ∧
      ‖fibreDeriv (fibreDeriv fun q ↦ quadraticMap (z q) (π q.1)) q - Γ.bilinearComp π π‖ ≤ ρ := by
  constructor
  · rw [hd, ← ContinuousLinearMap.sub_comp]
    exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) hπ)).trans h₁
  · rw [show fibreDeriv (fibreDeriv fun q ↦ quadraticMap (z q) (π q.1)) q =
      fderiv ℝ (fderiv ℝ fun e ↦ quadraticMap (z (e, q.2)) (π e)) q.1 from rfl,
      hev.fderiv.fderiv_eq, fderiv_fderiv_quadraticMap_comp]
    exact le_of_eq_of_le (congrArg (‖·‖) (ContinuousLinearMap.ext fun u ↦
      ContinuousLinearMap.ext fun w ↦ rfl))
      ((norm_bilinearComp_self_le ((z q).2 + (z q).2.flip - Γ) hπ).trans h₂)

/-- The pieces of clusters in coordinates. -/
theorem exists_pieces {δ : ℝ} {s : TopologicalSimplex b.len}
    (h : HasClustersIn (range fun w : Coords (n + 1) N₀ ↦
      projLinear (n + 1) N₀ ⁻¹' ball w (δ / 2)) y.family (Fin.last n) s) :
    ∃ S : Set (Set (Coords (n + 1) N)), S.Finite ∧ (∀ V ∈ S, IsOpen V) ∧
      S.PairwiseDisjoint id ∧ (∀ e, (e, s) ∈ criticalSet y N → e ∈ ⋃₀ S) ∧
      ∀ V ∈ S, ∀ e ∈ V, ∀ e' ∈ V,
        dist (coordProj (n + 1) N₀ N e) (coordProj (n + 1) N₀ N e') ≤ δ := by
  obtain ⟨S, hS, hSU, hSd, hsub⟩ := h
  refine ⟨(preimage (inclLinear (n + 1) N)) '' S, hS.image _, ?_, ?_, fun e he ↦ ?_, ?_⟩
  · rintro _ ⟨U, hU, rfl⟩
    exact (hSU U hU).1.preimage (inclLinear (n + 1) N).continuous
  · rintro _ ⟨U, hU, rfl⟩ _ ⟨U', hU', rfl⟩ hne
    exact (hSd hU hU' fun h ↦ hne (congrArg _ h)).preimage _
  · have he' : inclLinear (n + 1) N e ∈ criticalSlice y.family (Fin.last n) s := by
      have := he
      rw [criticalSet, mem_preimage, inclPoint_eq] at this
      exact this
    obtain ⟨U, hU, heU⟩ := hsub he'
    exact ⟨_, ⟨U, hU, rfl⟩, heU⟩
  · rintro _ ⟨U, hU, rfl⟩ e he e' he'
    obtain ⟨-, V, ⟨w, rfl⟩, hUV⟩ := hSU U hU
    refine ((dist_triangle_right _ _ w).trans (add_le_add (mem_ball.1 (hUV he)).le
      (mem_ball.1 (hUV he')).le)).trans_eq (by ring)

/-- The coframe of the projected frame on the coordinates of the family. -/
def projectedCoframe (y : StructuredFamily (fieldStructure (labelType (n + 1) L)) m k b)
    (N₀ N : ℕ) (q : Coords (n + 1) N × TopologicalSimplex b.len) :
    Coords (n + 1) N₀ →L[ℝ] (Fin (n + 1) → ℝ) :=
  open scoped Classical in
  if h : inclPoint N q ∈ y.family.total then
    frameCoords (frameVector (labelReading L) y N₀ ⟨_, h⟩) else 0

/-- At separated critical points the coframe is continuous. -/
theorem continuousOn_projectedCoframe {ε c δ : ℝ}
    (hsep : ∀ s, IsSeparatedAt (labelReading L) y (Fin.last n) N₀ ε c δ s) :
    ContinuousOn (projectedCoframe y N₀ N) (criticalSet y N) := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
  intro q
  have hf : Continuous fun q : criticalSet y N ↦
      frameVector (labelReading L) y N₀ ⟨inclPoint N q.1, q.2.1⟩ :=
    continuous_pi fun i ↦ (continuous_frameVector i).comp
      (((continuous_inclPoint (n := n + 1) (N := N)).comp continuous_subtype_val).subtype_mk _)
  refine (ContinuousAt.comp (f := fun q : criticalSet y N ↦
      frameVector (labelReading L) y N₀ ⟨inclPoint N q.1, q.2.1⟩) (x := q)
    (continuousAt_frameCoords ((hsep _).frame_seen ⟨_, q.2.1⟩ q.2 rfl).1)
    hf.continuousAt).congr (Eventually.of_forall fun q' ↦ ?_)
  simp only [Function.comp_apply, domRestrict_apply, projectedCoframe, dif_pos q'.2.1]

/-- At separated critical points the coframe reads the projected frame as the standard basis. -/
theorem projectedCoframe_frameVector {ε c δ : ℝ} (hN : IsChartBound y.family N)
    (hsep : ∀ s, IsSeparatedAt (labelReading L) y (Fin.last n) N₀ ε c δ s)
    {q : Coords (n + 1) N × TopologicalSimplex b.len} (hq : q ∈ criticalSet y N) (i : Fin (n + 1)) :
    projectedCoframe y N₀ N q
      (coordProj (n + 1) N₀ N (frameVector (labelReading L) y N ⟨_, hq.1⟩ i)) = Pi.single i 1 := by
  rw [projectedCoframe, dif_pos hq.1, frameVector_eq_coordProj hN hq.1]
  simpa [Pi.single_apply] using frameCoords_combination
    ((hsep _).frame_seen ⟨_, hq.1⟩ hq rfl).1 (Pi.single i 1)

/-- A map near the coframe reads the projected frame near the standard basis. -/
theorem dist_projected_frameVector_le {ε c δ : ℝ} (hN : IsChartBound y.family N)
    (hsep : ∀ s, IsSeparatedAt (labelReading L) y (Fin.last n) N₀ ε c δ s)
    {q : Coords (n + 1) N × TopologicalSimplex b.len} (hq : q ∈ criticalSet y N)
    {D : Coords (n + 1) N₀ →L[ℝ] (Fin (n + 1) → ℝ)}
    (hD : ‖D - projectedCoframe y N₀ N q‖ ≤ c) (i : Fin (n + 1)) :
    dist (D (coordProj (n + 1) N₀ N (frameVector (labelReading L) y N ⟨_, hq.1⟩ i)))
      (Pi.single i 1) ≤ ε := by
  rw [← projectedCoframe_frameVector hN hsep hq i, dist_eq_norm, ← sub_apply]
  refine ((ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right hD (norm_nonneg _))).trans ?_
  rw [frameVector_eq_coordProj hN hq.1]
  exact (((hsep _).frame_seen ⟨_, hq.1⟩ hq rfl).2.1 i).le

/-- At near separated critical points of one slice the coframes are near and see the secant. -/
theorem norm_projectedCoframe_sub_lt {ε c δ : ℝ}
    (hsep : ∀ s, IsSeparatedAt (labelReading L) y (Fin.last n) N₀ ε c δ s)
    {e e' : Coords (n + 1) N} {s : TopologicalSimplex b.len} (he : (e, s) ∈ criticalSet y N)
    (he' : (e', s) ∈ criticalSet y N) (hne : e ≠ e')
    (hd : dist (coordProj (n + 1) N₀ N e) (coordProj (n + 1) N₀ N e') ≤ δ) :
    ‖projectedCoframe y N₀ N (e, s) - projectedCoframe y N₀ N (e', s)‖ < c ∧
      2 * c * ‖coordProj (n + 1) N₀ N e' - coordProj (n + 1) N₀ N e‖ <
        ‖projectedCoframe y N₀ N (e, s)
          (coordProj (n + 1) N₀ N e' - coordProj (n + 1) N₀ N e)‖ := by
  have hdist : ∀ e, projLinear (n + 1) N₀ (inclPoint N (e, s)).1 = coordProj (n + 1) N₀ N e :=
    fun e ↦ by
      rw [inclPoint_eq]
      rfl
  rw [projectedCoframe, dif_pos he.1, projectedCoframe, dif_pos he'.1, ← hdist, ← hdist]
  rw [← hdist, ← hdist] at hd
  refine ⟨(hsep s).norm_sub_lt ⟨_, he.1⟩ ⟨_, he'.1⟩ he he' rfl rfl hd,
    (hsep s).secant_seen ⟨_, he.1⟩ ⟨_, he'.1⟩ he he' rfl rfl hd fun h ↦ hne ?_⟩
  exact congrArg Prod.fst (inclPoint_injective (Subtype.ext_iff.1 h))

/-- A member with nondegenerate cubic data has finitely many critical points in coordinates. -/
theorem finite_setOf_mem_criticalSet {P : CriticalData (n + 1) L → Prop}
    (hQ : ∀ z : CriticalJet (n + 1) L, P (ofJet z) → ∀ w ≠ 0, z.1 w = 0 → z.2.1 w w w ≠ 0)
    {p : TopologicalSimplex b.len} (h : HasCriticalPointsIn P (atParam y p)) :
    {e | (e, p) ∈ criticalSet y N}.Finite := by
  have h' := finite_criticalSlice_of_hasCriticalPointsIn hQ h (stdSimplex.vertex 0)
  rw [criticalSlice_atParam] at h'
  refine (h'.preimage ((Function.LeftInverse.injective
    (projLinear_inclLinear (n := n + 1) (N := N))).injOn)).subset fun e he ↦ ?_
  have he' : inclPoint N (e, p) ∈ criticalPoints y.family (Fin.last n) := he
  rw [inclPoint_eq] at he'
  exact he'

/-- A tracked deformation fixed over the boundary separates the family on some scale and gives it
clusters of that scale. -/
theorem exists_deformation_clustered (x : StructuredFamily (fieldStructure (labelType (n + 1) L))
      m k b) {N : ℕ} (hN : IsChartBound x.family N)
    {U : Set (Coords (n + 1) N × TopologicalSimplex b.len)} (hU : IsOpen U)
    (hxU : ∀ q, inclPoint N q ∈ x.family.total → q ∈ U)
    {P : CriticalData (n + 1) L → Prop}
    (hQ : ∀ z : CriticalJet (n + 1) L, P (ofJet z) → ∀ w ≠ 0, z.1 w = 0 → z.2.1 w w w ≠ 0)
    (hx : ∀ s : TopologicalSimplex b.len, (∃ i, s i = 0) → HasCriticalPointsIn P (atParam x s))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (y : StructuredFamily (fieldStructure (labelType (n + 1) L)) m k b)
      (G : CobordismLow.Tower.Deformation x y) (c δ : ℝ), 0 < c ∧ 0 < δ ∧
      G.FixesOver {s | ∃ i, s i = 0} ∧ IsTracked G N U ∧
      (∀ s, IsSeparatedAt (labelReading L) y (Fin.last n) N ε c δ s) ∧
      ∀ s, HasClustersIn (range fun w : Coords (n + 1) N ↦
        projLinear (n + 1) N ⁻¹' ball w (δ / 2)) y.family (Fin.last n) s := by
  obtain ⟨c, hc, δ, hδ, hsepx⟩ :=
    exists_isSeparatedAt (labelReading L) x (Fin.last n) hN Fin.le_last hε
  let v₀ : TopologicalSimplex 0 := stdSimplex.vertex 0
  obtain ⟨y, G, hfix, hkeep, hclus, htrack⟩ :=
    exists_deformation_hasClustersIn_of_boundary hQ x hx hN hU hxU
    (𝒰 := range fun w : Coords (n + 1) N ↦ projLinear (n + 1) N ⁻¹' ball w (δ / 2))
    (by rintro _ ⟨w, rfl⟩; exact isOpen_ball.preimage (projLinear (n + 1) N).continuous)
    (eq_univ_of_forall fun e ↦ mem_sUnion.2
      ⟨_, mem_range_self (projLinear (n + 1) N e), mem_ball_self (half_pos hδ)⟩)
    (fun z ↦ IsSeparatedAt (labelReading L) z (Fin.last n) N ε c δ v₀)
    (fun {a} z ↦ by
      simpa only [isSeparatedAt_atParam] using
        isOpen_setOf_isSeparatedAt (labelReading L) z (Fin.last n) Fin.le_last hc.le)
    fun s ↦ (isSeparatedAt_atParam (labelReading L) x (Fin.last n) ε c δ s v₀).2 (hsepx s)
  exact ⟨y, G, c, δ, hc, hδ, hfix, htrack, fun s ↦
    (isSeparatedAt_atParam (labelReading L) y (Fin.last n) ε c δ s v₀).1
      (by simpa [G.member_one] using hkeep s trivial 1), hclus⟩

/-- **Coordinates in which the boundary is in position.** A family with data in an open class of
adapted data over the boundary deforms, keeping such data there and moving only the first `N`
coordinates inside a given open set, to one with coordinates near the critical points in which those
over the boundary are in position, and in which each interior one has a compact cluster, with
compact complement in its slice, on which they are injective. -/
theorem exists_deformation_positioned {κ : L → (Fin (n + 1) → ℝ) →L[ℝ] ℝ} (hκ : Continuous κ)
    (x : StructuredFamily (fieldStructure (labelType (n + 1) L)) m k b)
    {N : ℕ} (hN : IsChartBound x.family N)
    {U : Set (Coords (n + 1) N × TopologicalSimplex b.len)} (hU : IsOpen U)
    (hxU : ∀ q, inclPoint N q ∈ x.family.total → q ∈ U)
    {P : CriticalData (n + 1) L → Prop} (hP : IsOpenCondition P)
    (hadapted : ∀ z : CriticalJet (n + 1) L, P (ofJet z) → IsAdapted z.1 z.2.1 (κ z.2.2.2))
    (hx : ∀ s : TopologicalSimplex b.len, (∃ i, s i = 0) → HasCriticalPointsIn P (atParam x s)) :
    ∃ (y : StructuredFamily (fieldStructure (labelType (n + 1) L)) m k b)
      (G : CobordismLow.Tower.Deformation x y)
      (W : Set (Coords (n + 1) N × TopologicalSimplex b.len))
      (ξ : Coords (n + 1) N × TopologicalSimplex b.len → (Fin (n + 1) → ℝ)),
      G.KeepsOver (HasCriticalPointsIn P) {s | ∃ i, s i = 0} ∧ IsTracked G N U ∧
      IsCoordinates y W ξ ∧
      (∀ q ∈ criticalSet y N, (∃ i, q.2 i = 0) → IsPositionedAt κ y ξ q) ∧
      HasInjectiveClusters y N ξ := by
  set S : Set (TopologicalSimplex b.len) := {s | ∃ i, s i = 0} with hSdef
  have hS : IsClosed S := CobordismLow.isClosed_setOf_exists_eq_zero (ι := Fin (b.len + 1))
  -- the size of the changes of the frame
  obtain ⟨η, hη, htol⟩ := exists_frameTolerance hP hS hx
  obtain ⟨ε, hε, hε₁, hεη⟩ := exists_pos_mul_le n hη
  -- thinning inside separation
  have hQ : ∀ z : CriticalJet (n + 1) L, P (ofJet z) → ∀ w ≠ 0, z.1 w = 0 →
      z.2.1 w w w ≠ 0 := fun z hz w hw hker ↦
    left_ne_zero_of_mul ((hadapted z hz).2 w hw hker).ne'
  obtain ⟨y, G₁, c, δ, hc, hδ, hfix, htr₁, hsep, hclus⟩ :=
    exists_deformation_clustered x hN hU hxU hQ hx hε
  have hbdP : ∀ s ∈ S, HasCriticalPointsIn P (atParam y s) := fun s hs ↦
    hfix.atParam_eq hs ▸ hx s hs
  have hbdtol : ∀ s ∈ S, HasFrameTolerance η P (atParam y s) := fun s hs ↦
    hfix.atParam_eq hs ▸ htol s hs
  -- coframe and tie at the critical points
  obtain ⟨Φ, hΦ⟩ := htr₁
  have hNy : IsChartBound y.family N := hΦ.chartBound hN
  set π := coordProj (n + 1) N N
  set K := criticalSet y N with hKdef
  have hK : IsCompact K := isCompact_criticalSet hNy
  set A := projectedCoframe y N N with hAdef
  have hA : ContinuousOn A K := continuousOn_projectedCoframe hsep
  let KB := K ∩ Prod.snd ⁻¹' S
  obtain ⟨τ, ρ, hρ, hτ, hτs, htie⟩ := exists_tie (x := y) hNy hκ (K := KB)
    (hK.inter_right (hS.preimage continuous_snd)) inter_subset_left
    (fun q hq h d hd hcrit ↦ by
      have hd' := criticalData_of_atParam (p := ⟨_, h⟩) (hbdP _ hq.2) hd hcrit
      rw [criticalData_eq_ofJet hd.contDiffAt_snd] at hd' ⊢
      exact (isAdaptedData_ofJet_iff _).2 (hadapted _ hd'))
    (θ := fun q ↦ (A q).comp π)
    ((hA.mono inter_subset_left).clm_comp continuousOn_const)
    fun q hq h i ↦ projectedCoframe_frameVector hNy hsep hq.1 i
  let Γ := fun q ↦ (τ q).bilinearComp (A q) (A q)
  have hΓ : ContinuousOn Γ KB := by
    refine continuousOn_clm_apply.2 fun u ↦ continuousOn_clm_apply.2 fun w ↦ ?_
    have hAu : ∀ u, ContinuousOn (fun q ↦ A q u) KB := fun u ↦
      (hA.mono inter_subset_left).clm_apply continuousOn_const
    exact (hτ.clm_apply (hAu u)).clm_apply (hAu w)
  -- the selection
  obtain ⟨O, z, hO, hKO, hsm, hOz, hzc, hzB⟩ := exists_straightSelection π hK hS
    (fun p hp ↦ finite_setOf_mem_criticalSet hQ (hbdP p hp)) hA hΓ
    (fun q _ _ u w ↦ hτs q _ _) hc hρ fun p _ ↦ by
      obtain ⟨V, hV, hVo, hVd, hVcov, hVdiam⟩ := exists_pieces (N := N) (hclus p)
      refine ⟨V, hV, hVo, hVd, hVcov, fun U hU e he e' he' hK₁ hK₂ ↦ ?_⟩
      rcases eq_or_ne e e' with rfl | hne
      · rwa [sub_self, norm_zero]
      · exact (norm_projectedCoframe_sub_lt hsep hK₁ hK₂ hne (hVdiam U hU e he e' he')).1
  set ξ := fun q : Coords (n + 1) N × TopologicalSimplex b.len ↦ quadraticMap (z q) (π q.1)
  -- the frame becomes straight
  have hnear : ∀ q ∈ K, ∀ (h : inclPoint N q ∈ y.family.total) (i : Fin (n + 1)),
      dist (fibreDeriv ξ q (frameVector (labelReading L) y N ⟨_, h⟩ i)) (Pi.single i 1) ≤ ε := by
    intro q hq h i
    rw [(hOz q (hKO hq)).2.1, ContinuousLinearMap.comp_apply]
    exact dist_projected_frameVector_le hNy hsep hq (hzc q hq).le i
  obtain ⟨y', G₂, hy', W, hfam, -, hcoord, hval, hkeep₂⟩ :=
    exists_deformation_straight hNy hO hsm hKO hε hε₁ hnear
  obtain ⟨G, htr, hG, -⟩ := exists_concatenation_tracked G₁ G₂ ⟨Φ, hΦ⟩
    (IsTracked.of_family hfam hΦ.mem_last hNy)
  have hcritEq : criticalSet y' N = K := by rw [hKdef, criticalSet, criticalSet, hy']
  refine ⟨y', G, W, ξ, hG _ _ (hfix.keepsOver hx) (hkeep₂ P S fun s hs ↦ ?_), htr, hcoord,
    fun q hq hqS h d hd hdiff hcr ↦ ?_, fun q hq hqi ↦ ?_⟩
  · exact fun p M hM ↦ hbdtol s hs p M (hM.trans hεη)
  · rw [hcritEq] at hq
    obtain ⟨M, -, hvalq⟩ := hval (inclPoint N q) h
    have hqO := hKO hq
    obtain ⟨hd₁, hd₂⟩ := hzB q hq hqS
    obtain ⟨hb₁, hb₂⟩ := norm_fibreDeriv_selection_sub_le (norm_coordProj_le N N)
      (hOz q hqO).2.1 (hOz q hqO).2.2 hd₁.le hd₂.le (A := A q) (Γ := Γ q)
    rw [show (value y' ⟨inclPoint N q, h⟩).2 = (value y ⟨inclPoint N q, hy' ▸ h⟩).2 by
      rw [hvalq]]
    refine htie q ⟨hq, hqS⟩ (hy' ▸ h) ξ ((hsm.1 q hqO).of_le (WithTop.coe_le_coe.2 le_top))
      hb₁ ?_ _ d (by rw [show y.family.total = y'.family.total from
        (congrArg (fun f ↦ f.total) hy').symm]; exact hd) hdiff
    exact hb₂
  · rw [hcritEq] at hq ⊢
    obtain ⟨V, -, hVo, hVd, hVcov, hVdiam⟩ := exists_pieces (N := N) (hclus q.2)
    exact exists_cluster_injOn π hK hKO (fun q hq ↦ (hOz q hq).1) hzc hq hVo hVd hVcov
      fun U hU e he e' he' hne hK₁ hK₂ ↦
        norm_projectedCoframe_sub_lt hsep hK₁ hK₂ hne (hVdiam U hU e he e' he')

end CobordismGeneral.FramedFunctions
