/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Collar.Shrink
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.Oriented
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Delta.CollarTwice
import Canon.DefectTQFT.Orbifold.Proofs.Invariance.BordismUniqueness
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.EndRim

/-!
# Two collars attached outside the free faces

A glued oriented system on a bordism whose free faces are the triangles of a closed pattern on
the ends moves into the bordism along the collars, and the two subdivision collars of the pattern
fill what it leaves.  The joined system is again glued and oriented, and its free faces are the
triangles of the second subdivision, a simplicial rim.

## Main definitions

* `FieldTheoryResults.RimSystem.collarDepth`: the depth left to the two collars.
* `FieldTheoryResults.RimSystem.attachShrink`: the motion of the old system.
* `FieldTheoryResults.RimSystem.attachCollar`: the two collars in the bordism.

## Main results

* `FieldTheoryResults.RimSystem.exists_attach`: the joined system.
* `FieldTheoryResults.RimSystem.isSimplicialRim_attach`: its free faces are a simplicial rim.
-/

open Function Set Manifold Topology AlgebraicTopology
open DefectTQFT DefectTQFT.TetraSystem
open FieldTheoryResults.DeltaSurface
open FieldTheoryResults.Orbifold (IsSimplicialRim freeFaces faceMapping endsMap range_endsMap
  injective_endsMap)
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace FieldTheoryResults.RimSystem

variable {P Q : BordismB.ClosedOrientedManifold 2} (V : BordismB P Q)

/-- The collars of the two ends as one open collar. -/
theorem isOpenEmbedding_elimCollar : IsOpenEmbedding (elimCollar V.inCollar V.outCollar) := by
  have h : elimCollar V.inCollar V.outCollar = Sum.elim V.inCollar V.outCollar ∘
      Homeomorph.prodSumDistrib (X := EuclideanHalfSpace 1) (Y := P.carrier) (Z := Q.carrier) := by
    funext ⟨t, z⟩
    cases z <;> rfl
  rw [h]
  refine IsOpenEmbedding.comp ?_ (Homeomorph.isOpenEmbedding _)
  exact IsOpenEmbedding.of_continuous_injective_isOpenMap
    (V.isOpenEmbedding_inCollar.continuous.sumElim V.isOpenEmbedding_outCollar.continuous)
    (V.injective_inCollar.sumElim V.injective_outCollar fun a b => V.inCollar_ne_outCollar a b)
    (V.isOpenEmbedding_inCollar.isOpenMap.sumElim V.isOpenEmbedding_outCollar.isOpenMap)

/-- The bottom of the collar is the map of the ends. -/
theorem elimCollar_zero (p : P.carrier ⊕ Q.carrier) :
    elimCollar V.inCollar V.outCollar (halfLineMk 0, p) = endsMap V p := by
  cases p <;> rfl

/-- A point of the collar is on the boundary at the height zero only. -/
theorem elimCollar_mem_boundary_iff (z : EuclideanHalfSpace 1 × (P.carrier ⊕ Q.carrier)) :
    elimCollar V.inCollar V.outCollar z ∈ (𝓡∂ (2 + 1)).boundary V.carrier ↔
      halfLineCoord z.1 = 0 := by
  rw [boundary_eq_endsCollar]
  exact ⟨fun ⟨z', hz', e⟩ => (injective_endsCollar V e) ▸ hz', fun hz => ⟨z, hz, rfl⟩⟩

variable {V} {n : ℕ} {tri : Fin n → C(stdSimplex ℝ (Fin 3), P.carrier ⊕ Q.carrier)}
  {positive : Fin n → Bool} {mate : Fin n × Fin 3 → Fin n × Fin 3}
  (h : IsClosedPattern tri positive mate)

include h in
/-- The two heights over a point together are not negative. -/
theorem topSum_nonneg (p : P.carrier ⊕ Q.carrier) :
    0 ≤ topAt tri p + topAt (pieceTri tri) p :=
  add_nonneg (topAt_nonneg h p) (topAt_nonneg h.pieces p)

include h in
/-- Over an open triangle the two heights are not zero. -/
theorem topSum_pos {i : Fin n} {q : stdSimplex ℝ (Fin 3)} (hq : ∀ r, q r ≠ 0) :
    0 < topAt tri (tri i q) + topAt (pieceTri tri) (tri i q) :=
  add_pos_of_pos_of_nonneg (topAt_tri h i q ▸ collarTop_pos hq) (topAt_nonneg h.pieces _)

/-- The depth left to the two collars over a point. -/
def collarDepth : C(P.carrier ⊕ Q.carrier, ℝ) where
  toFun p := (topAt tri p + topAt (pieceTri tri) p) /
    (topAt tri p + topAt (pieceTri tri) p + 1)
  continuous_toFun :=
    ((continuous_topAt h).add (continuous_topAt h.pieces)).div
      (((continuous_topAt h).add (continuous_topAt h.pieces)).add continuous_const)
      fun p => (add_pos_of_nonneg_of_pos (topSum_nonneg h p) one_pos).ne'

theorem collarDepth_nonneg (p : P.carrier ⊕ Q.carrier) : 0 ≤ collarDepth h p :=
  div_nonneg (topSum_nonneg h p) (add_nonneg (topSum_nonneg h p) zero_le_one)

theorem collarDepth_lt_one (p : P.carrier ⊕ Q.carrier) : collarDepth h p < 1 :=
  (div_lt_one (add_pos_of_nonneg_of_pos (topSum_nonneg h p) one_pos)).2 (lt_add_one _)

theorem collarDepth_eq_zero_iff (p : P.carrier ⊕ Q.carrier) :
    collarDepth h p = 0 ↔ topAt tri p + topAt (pieceTri tri) p = 0 :=
  div_eq_zero_iff.trans
    (or_iff_left (add_pos_of_nonneg_of_pos (topSum_nonneg h p) one_pos).ne')

variable (V) in
/-- The old system moves along the collars to leave room for the two collars. -/
def attachShrink : C(V.carrier, V.carrier) :=
  CollarShrink.shrink (isOpenEmbedding_elimCollar V) (collarDepth h)

variable (V) in
/-- The two collars in the room left to them, the bottom inside and the top at the ends. -/
def attachCollar : C(doubleCollarSpace tri, V.carrier) where
  toFun z := elimCollar V.inCollar V.outCollar
    (halfLineMk ((topAt tri z.1.1 + topAt (pieceTri tri) z.1.1 - z.1.2) /
      (topAt tri z.1.1 + topAt (pieceTri tri) z.1.1 + 1)), z.1.1)
  continuous_toFun := by
    have hp : Continuous fun z : doubleCollarSpace tri => z.1.1 :=
      continuous_fst.comp continuous_subtype_val
    have hT : Continuous fun z : doubleCollarSpace tri =>
        topAt tri z.1.1 + topAt (pieceTri tri) z.1.1 :=
      ((continuous_topAt h).comp hp).add ((continuous_topAt h.pieces).comp hp)
    refine (isOpenEmbedding_elimCollar V).continuous.comp
      ((continuous_halfLineMk.comp ?_).prodMk hp)
    exact (hT.sub (continuous_snd.comp continuous_subtype_val)).div (hT.add continuous_const)
      fun z => (add_pos_of_nonneg_of_pos (topSum_nonneg h _) one_pos).ne'

/-- The height in the bordism of a point of the collars. -/
theorem attachHeight_mem (z : doubleCollarSpace tri) :
    0 ≤ (topAt tri z.1.1 + topAt (pieceTri tri) z.1.1 - z.1.2) /
        (topAt tri z.1.1 + topAt (pieceTri tri) z.1.1 + 1) ∧
      (topAt tri z.1.1 + topAt (pieceTri tri) z.1.1 - z.1.2) /
        (topAt tri z.1.1 + topAt (pieceTri tri) z.1.1 + 1) ≤ collarDepth h z.1.1 :=
  have h₁ := add_pos_of_nonneg_of_pos (topSum_nonneg h z.1.1) one_pos
  ⟨div_nonneg (sub_nonneg.2 z.2.2) h₁.le,
    div_le_div_of_nonneg_right (sub_le_self _ z.2.1) h₁.le⟩

theorem injective_attachCollar : Injective (attachCollar V h) := by
  intro z z' e
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj ((isOpenEmbedding_elimCollar V).injective e)
  have := congrArg halfLineCoord e₁
  rw [halfLineCoord_mk_of_nonneg (attachHeight_mem h z).1,
    halfLineCoord_mk_of_nonneg (attachHeight_mem h z').1, ← e₂,
    div_left_inj' (add_pos_of_nonneg_of_pos (topSum_nonneg h z.1.1) one_pos).ne',
    sub_right_inj] at this
  exact Subtype.ext (Prod.ext e₂ this)

/-- The collars reach the boundary at their top only. -/
theorem attachCollar_mem_boundary_iff (z : doubleCollarSpace tri) :
    attachCollar V h z ∈ (𝓡∂ (2 + 1)).boundary V.carrier ↔
      z.1.2 = topAt tri z.1.1 + topAt (pieceTri tri) z.1.1 :=
  (elimCollar_mem_boundary_iff V _).trans <| by
    rw [halfLineCoord_mk_of_nonneg (attachHeight_mem h z).1, div_eq_zero_iff,
      or_iff_left (add_pos_of_nonneg_of_pos (topSum_nonneg h z.1.1) one_pos).ne', sub_eq_zero,
      eq_comm]

/-- The top of the collars goes to the ends. -/
theorem attachCollar_of_eq (z : doubleCollarSpace tri)
    (hz : z.1.2 = topAt tri z.1.1 + topAt (pieceTri tri) z.1.1) :
    attachCollar V h z = endsMap V z.1.1 := by
  show elimCollar _ _ _ = _
  rw [hz, sub_self, zero_div, elimCollar_zero]

/-- The bottom of the collars goes where the ends move to. -/
theorem attachShrink_endsMap (p : P.carrier ⊕ Q.carrier) {z : doubleCollarSpace tri}
    (hz : z.1 = (p, 0)) : attachShrink V h (endsMap V p) = attachCollar V h z := by
  obtain ⟨⟨p', t⟩, hmem⟩ := z
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hz
  rw [← elimCollar_zero, attachShrink, CollarShrink.shrink_apply]
  show _ = elimCollar _ _ _
  simp [CollarShrink.raise, collarDepth]

/-- The moved system and the collars meet in the moved ends. -/
theorem eq_of_attachShrink_eq {w : V.carrier} {z : doubleCollarSpace tri}
    (e : attachShrink V h w = attachCollar V h z) : z.1.2 = 0 ∧ w = endsMap V z.1.1 := by
  obtain ⟨h₀, h₁⟩ := attachHeight_mem h z
  have hr := (CollarShrink.mem_range_shrink (isOpenEmbedding_elimCollar V) (collarDepth h)
    (collarDepth_nonneg h) (collarDepth_lt_one h)
    (halfLineMk ((topAt tri z.1.1 + topAt (pieceTri tri) z.1.1 - z.1.2) /
      (topAt tri z.1.1 + topAt (pieceTri tri) z.1.1 + 1)), z.1.1)).1 ⟨w, e⟩
  rw [halfLineCoord_mk_of_nonneg h₀] at hr
  have h2 : z.1.2 = 0 := by
    have h3 : (topAt tri z.1.1 + topAt (pieceTri tri) z.1.1 - z.1.2) /
        (topAt tri z.1.1 + topAt (pieceTri tri) z.1.1 + 1) = collarDepth h z.1.1 :=
      le_antisymm h₁ hr
    simp only [collarDepth, ContinuousMap.coe_mk] at h3
    rw [div_left_inj' (add_pos_of_nonneg_of_pos (topSum_nonneg h z.1.1) one_pos).ne',
      sub_eq_self] at h3
    exact h3
  exact ⟨h2, CollarShrink.injective_shrink (isOpenEmbedding_elimCollar V) _
    (collarDepth_nonneg h) (collarDepth_lt_one h)
    (e.trans (attachShrink_endsMap h z.1.1 (Prod.ext rfl h2)).symm)⟩

/-- The moved system and the collars fill the bordism. -/
theorem mem_range_or_mem_range (w : V.carrier) :
    w ∈ range (attachShrink V h) ∨ w ∈ range (attachCollar V h) := by
  by_cases hw : w ∈ range (elimCollar V.inCollar V.outCollar)
  · obtain ⟨⟨t, p⟩, rfl⟩ := hw
    rcases le_or_gt (collarDepth h p) (halfLineCoord t) with hle | hlt
    · exact .inl ((CollarShrink.mem_range_shrink (isOpenEmbedding_elimCollar V) _
        (collarDepth_nonneg h) (collarDepth_lt_one h) (t, p)).2 hle)
    · have h₁ := add_pos_of_nonneg_of_pos (topSum_nonneg h p) one_pos
      have hlt' := (lt_div_iff₀ h₁).1 hlt
      refine .inr ⟨⟨(p, topAt tri p + topAt (pieceTri tri) p -
        halfLineCoord t * (topAt tri p + topAt (pieceTri tri) p + 1)), sub_nonneg.2 hlt'.le,
        sub_le_self _ (mul_nonneg (halfLineCoord_nonneg t) h₁.le)⟩, ?_⟩
      show elimCollar _ _ _ = _
      refine congrArg _ (Prod.ext ?_ rfl)
      refine (congrArg halfLineMk ?_).trans (halfLineMk_coord t)
      rw [sub_sub_cancel, mul_div_assoc, div_self h₁.ne', mul_one]
  · exact .inl (CollarShrink.mem_range_shrink_of_notMem _ _ hw)

/-- The moved system reaches the boundary only over places of depth zero. -/
theorem attachShrink_mem_boundary {w : V.carrier}
    (hw : attachShrink V h w ∈ (𝓡∂ (2 + 1)).boundary V.carrier) :
    ∃ p, w = endsMap V p ∧ collarDepth h p = 0 := by
  by_cases hr : w ∈ range (elimCollar V.inCollar V.outCollar)
  · obtain ⟨⟨t, p⟩, rfl⟩ := hr
    rw [attachShrink, CollarShrink.shrink_apply, elimCollar_mem_boundary_iff,
      halfLineCoord_mk_of_nonneg (CollarShrink.raise_nonneg (collarDepth_nonneg h p)
        (halfLineCoord_nonneg t))] at hw
    have h₁ := mul_nonneg (collarDepth_nonneg h p) (le_max_left 0 (1 - halfLineCoord t))
    have h₂ := halfLineCoord_nonneg t
    simp only [CollarShrink.raise] at hw
    have ht : halfLineCoord t = 0 := by linarith
    refine ⟨p, ?_, ?_⟩
    · rw [← elimCollar_zero, ← ht, halfLineMk_coord]
    · have := (mul_eq_zero.1 (show collarDepth h p * max 0 (1 - halfLineCoord t) = 0 by linarith))
      rw [ht, sub_zero, max_eq_right zero_le_one] at this
      exact this.resolve_right one_ne_zero
  · rw [attachShrink, CollarShrink.shrink_eq_self _ _ fun ⟨p, _, e⟩ => hr ⟨p, e⟩,
      boundary_eq_endsCollar] at hw
    obtain ⟨z, -, e⟩ := hw
    exact absurd ⟨z, e⟩ hr

/-- A rim carried along an injective map. -/
theorem isSimplicialRim_image {A C : Type} {i : A → C}
    (hi : Injective i) {F : Set (stdSimplex ℝ (Fin 3) → A)} {o : A → ℕ}
    (hF : IsSimplicialRim F o) :
    IsSimplicialRim ((fun f => i ∘ f) '' F) (extend i o 0) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨f, hf, rfl⟩
    simpa only [comp_apply, hi.extend_apply] using hF.strictMono f hf
  · rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩ S S' hS hS' e
    refine congrArg i (hF.eq_of_vertices f hf g hg S S' hS hS' (hi.image_injective ?_))
    rwa [Set.image_image, Set.image_image]

/-- A point of a free face at the top lies over the top. -/
theorem topFace_height (b : Fin (n * 6) × (Fin 3 × Fin 2)) (q : stdSimplex ℝ (Fin 3)) :
    (upperCollarMap h (topFace (pieceTri tri) b q)).1.2 =
      topAt tri (upperCollarMap h (topFace (pieceTri tri) b q)).1.1 +
        topAt (pieceTri tri) (upperCollarMap h (topFace (pieceTri tri) b q)).1.1 := by
  show topAt tri (topFace (pieceTri tri) b q).1.1 + (topFace (pieceTri tri) b q).1.2 =
    topAt tri (topFace (pieceTri tri) b q).1.1 +
      topAt (pieceTri tri) (topFace (pieceTri tri) b q).1.1
  rw [fst_topFace, topAt_tri h.pieces]

variable {h} in
/-- The top of the collars in the bordism. -/
theorem attachCollar_topFace (b : Fin (n * 6) × (Fin 3 × Fin 2)) (q : stdSimplex ℝ (Fin 3)) :
    attachCollar V h (upperCollarMap h (topFace (pieceTri tri) b q)) =
      endsMap V (pieceTri (pieceTri tri) ((pieceIndex (n * 6)).symm b) q) := by
  have hp : ∀ (m : ℕ) (T : Fin m → C(stdSimplex ℝ (Fin 3), P.carrier ⊕ Q.carrier)) (t : Fin (m * 6))
      (a : Fin m × (Fin 3 × Fin 2)), pieceIndex m t = a →
        pieceTri T t q = T a.1 (pieceMap a.2 q) := by
    rintro m T t _ rfl
    rfl
  rw [attachCollar_of_eq h _ (topFace_height h b q)]
  exact congrArg (endsMap V) ((congrArg Prod.fst (fst_topFace (tri := pieceTri tri) b q)).trans
    (hp _ (pieceTri tri) _ b ((pieceIndex (n * 6)).apply_symm_apply b)).symm)

/-- An inner point of a tetrahedron lies in every nonempty open set. -/
theorem exists_pos_cell_mem {W : Type} [TopologicalSpace W] {B : Set W} (U : TetraSystem W B)
    {O : Set W} (hO : IsOpen O) {w : W} (hw : w ∈ O) :
    ∃ u, ∃ y : stdSimplex ℝ (Fin 4), (∀ i, 0 < y i) ∧ U.cell u y ∈ O := by
  obtain ⟨u, y, rfl⟩ := U.cell_surjective w
  have hV := (hO.preimage (U.cell u).continuous).mem_nhds (x := y) hw
  obtain ⟨r, hr, hsub⟩ := CutOrientation.exists_shrink_mem hV
  refine ⟨u, CutOrientation.shrink y r TetraSystem.centre, fun i => ?_, hsub _⟩
  rw [CutOrientation.shrink_apply]
  refine add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 r.2.2) (stdSimplex.zero_le y i)) ?_
  exact mul_pos hr (show (0 : ℝ) < 1 / 4 by norm_num)

variable {T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)}
  {U₀ : TetraSystem (doubleCollarSpace tri) (doubleCollarEnds tri)}

/-- **The joined system is oriented**: off the collar up to height one the old system has not
moved, and every part of the interior gets there. -/
theorem isOriented_attach (hor : T.IsOriented V.orientation)
    {U : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)}
    (e : Fin T.card ⊕ Fin U₀.card ≃ Fin U.card)
    (h₁ : IsPart T U (attachShrink V h) (e ∘ Sum.inl))
    (h₂ : IsPart U₀ U (attachCollar V h) (e ∘ Sum.inr)) : U.IsOriented V.orientation := by
  set c := elimCollar V.inCollar V.outCollar
  set K := c '' {p | halfLineCoord p.1 ≤ 1}
  have hc := isOpenEmbedding_elimCollar V
  have hK : IsClosed K := CollarShrink.isClosed_image_le_one hc
  have hne : (∞ : ℕ∞ω) ≠ 0 := by simp
  refine Manifold.isFundamentalCycle_iff.2 ⟨finrank_euclideanSpace_fin,
    U.boundary_chain_mem ((𝓡∂ (2 + 1)).isClosed_boundary hne), fun z hz => ?_⟩
  have : LocallyConnectedSpace V.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace (2 + 1)) V.carrier
  set O := connectedComponentIn ((𝓡∂ (2 + 1)).interior V.carrier) z
  have hO : IsOpen O := ((𝓡∂ (2 + 1)).isOpen_interior hne).connectedComponentIn
  have hOi : O ⊆ (𝓡∂ (2 + 1)).interior V.carrier := connectedComponentIn_subset _ _
  -- the component leaves the collar
  obtain ⟨w, hw, hwK⟩ : ∃ w ∈ O, w ∉ K := by
    by_contra H
    obtain ⟨⟨t, p⟩, -, rfl⟩ : z ∈ K := not_not.1 fun hzK => H ⟨z, mem_connectedComponentIn hz, hzK⟩
    have ht : 0 < halfLineCoord t := (halfLineCoord_nonneg t).lt_of_ne fun e0 => by
      have := (elimCollar_mem_boundary_iff V (t, p)).2 e0.symm
      rw [← (𝓡∂ (2 + 1)).compl_interior] at this
      exact this hz
    have hsub : (fun s => c (halfLineMk s, p)) '' Ioi (0 : ℝ) ⊆ O :=
      (isPreconnected_Ioi.image _ ((hc.continuous.comp
        (continuous_halfLineMk.prodMk continuous_const)).continuousOn)).subset_connectedComponentIn
        ⟨_, ht, congrArg (fun u => c (u, p)) (halfLineMk_coord t)⟩ fun _ ⟨s, hs, e⟩ => by
          rw [← e, ← (𝓡∂ (2 + 1)).compl_boundary, mem_compl_iff, comp_apply,
            elimCollar_mem_boundary_iff,
            halfLineCoord_mk_of_nonneg (le_of_lt hs)]
          exact (ne_of_gt hs : s ≠ 0)
    refine H ⟨_, hsub ⟨2, show (0 : ℝ) < 2 by norm_num, rfl⟩, ?_⟩
    rintro ⟨q, hq, e⟩
    rw [hc.injective e] at hq
    simp only [mem_ofPred_eq, halfLineCoord_mk_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2)] at hq
    norm_num at hq
  obtain ⟨u, y, hy, hu, huK⟩ := exists_pos_cell_mem U (hO.inter hK.isOpen_compl) (w := w) ⟨hw, hwK⟩
  refine Manifold.IsLocalCycleAt.of_isPreconnected finrank_euclideanSpace_fin hO
    isPreconnected_connectedComponentIn hOi
    (singularChainsIn_mono (fun v hv hvO => ?_) 2
      (U.boundary_chain_mem ((𝓡∂ (2 + 1)).isClosed_boundary hne))) hu
    (mem_connectedComponentIn hz) ?_
  · have := hOi hvO
    rw [← (𝓡∂ (2 + 1)).compl_boundary, mem_compl_iff] at this
    exact this hv
  obtain ⟨t | t, rfl⟩ := e.surjective u
  · -- near this point nothing has moved
    have hfix : T.cell t y = U.cell (e (.inl t)) y := by
      rw [show U.cell (e (.inl t)) y = attachShrink V h (T.cell t y) from h₁.cell_eq t y]
      refine ((CollarShrink.shrink_eq_self hc _ ?_)).symm
      rintro ⟨q, hq, eq⟩
      refine huK ?_
      rw [show U.cell (e (.inl t)) y = attachShrink V h (T.cell t y) from h₁.cell_eq t y, ← eq,
        attachShrink, CollarShrink.shrink_apply]
      refine mem_image_of_mem c ?_
      show halfLineCoord (halfLineMk _) ≤ 1
      rw [halfLineCoord_mk_of_nonneg (CollarShrink.raise_nonneg (collarDepth_nonneg h _)
        (halfLineCoord_nonneg _))]
      exact ((CollarShrink.raise_strictMono (collarDepth_nonneg h _)
        (collarDepth_lt_one h _)).monotone (le_of_lt hq)).trans_eq
          (CollarShrink.raise_of_one_le le_rfl)
    rw [← hfix] at hu huK ⊢
    have key : HomologousRel {T.cell t y}ᶜ U.chain T.chain := by
      have hU := CutOrientation.homologousRel_chain_cell U (e (.inl t)) hy
      rw [← hfix, show U.positive (e (.inl t)) = T.positive t from h₁.positive_eq t] at hU
      refine hU.trans ((CutOrientation.homologousRel_of_homotopy
        ((CollarShrink.track hc (collarDepth h)).comp
          ((continuous_fst.prodMk ((T.cell t).continuous.comp continuous_snd)) |>
            fun hf => (⟨_, hf⟩ : C(I × stdSimplex ℝ (Fin 4), I × V.carrier)))) ?_
        (T.cell t) (U.cell (e (.inl t))) ?_ ?_ _).symm.trans
          (CutOrientation.homologousRel_chain_cell T t hy).symm)
      · rintro s v ⟨i, hi⟩ hv
        change CollarShrink.trackFun c (collarDepth h) (s, T.cell t v) = _ at hv
        by_cases hin : T.cell t v ∈ c '' {p | halfLineCoord p.1 < 1}
        · obtain ⟨q, hq, eq⟩ := hin
          rw [← eq, CollarShrink.trackFun_apply hc] at hv
          refine huK ⟨_, ?_, hv⟩
          show halfLineCoord (halfLineMk _) ≤ 1
          have hs : 0 ≤ (s : ℝ) * collarDepth h q.2 := mul_nonneg s.2.1 (collarDepth_nonneg h _)
          rw [halfLineCoord_mk_of_nonneg (CollarShrink.raise_nonneg hs (halfLineCoord_nonneg _))]
          exact ((CollarShrink.raise_strictMono hs
            ((mul_le_of_le_one_left (collarDepth_nonneg h _) s.2.2).trans_lt
              (collarDepth_lt_one h _))).monotone (le_of_lt hq)).trans_eq
                (CollarShrink.raise_of_one_le le_rfl)
        · rw [CollarShrink.trackFun_eq_self hc _ hin] at hv
          obtain ⟨p, hp, hb, hcell⟩ : ∃ p ∈ DualModel.openTetrahedron,
              DualModel.bary p = y ∧ T.chart t p = T.cell t y := by
            refine ⟨∑ i, y i • DualModel.vertex i, fun i => ?_,
              DualModel.bary_combination _ (stdSimplex.sum_eq_one y), ?_⟩
            · rw [DualModel.bary_combination _ (stdSimplex.sum_eq_one y)]
              exact hy i
            · rw [T.chart_of_mem
                ((DualModel.bary_combination _ (stdSimplex.sum_eq_one y)).symm ▸ y.2)]
              exact congrArg (T.cell t) (Subtype.ext
                (DualModel.bary_combination _ (stdSimplex.sum_eq_one y)))
          obtain ⟨-, e'⟩ := T.eq_of_cell_eq_chart hp (hv.trans hcell.symm)
          exact (hy i).ne' (((congrFun (e'.trans hb) i)).symm.trans hi)
      · exact fun v => (CollarShrink.trackPath hc (collarDepth h) (T.cell t v)).source
      · exact fun v => (h₁.cell_eq t v).symm
    exact ((Manifold.isFundamentalCycle_iff.1 hor).2.2 _ (hOi hu)).of_homologousRel key.symm
  · refine absurd ?_ huK
    rw [show U.cell (e (.inr t)) y = attachCollar V h (U₀.cell t y) from h₂.cell_eq t y]
    refine mem_image_of_mem c ?_
    show halfLineCoord (halfLineMk _) ≤ 1
    rw [halfLineCoord_mk_of_nonneg (attachHeight_mem h _).1]
    exact (attachHeight_mem h _).2.trans (collarDepth_lt_one h _).le

/-- **The two collars attached outside the free faces.** -/
theorem exists_attach (hT : T.IsGlued) (hor : T.IsOriented V.orientation)
    (hfree : freeFaces T = range fun i => endsMap V ∘ tri i)
    (hsign : ∀ a i, T.mate a = none → faceMapping T a = endsMap V ∘ tri i →
      positive i = !T.outgoing a)
    (e₀ : Fin (subdivisionCollar h).card ⊕ Fin (subdivisionCollar h.pieces).card ≃ Fin U₀.card)
    (hlow : IsPart (subdivisionCollar h) U₀ (lowerCollarMap h) (e₀ ∘ Sum.inl))
    (hU₀ : U₀.IsGlued)
    (hfree₀ : freeFaces U₀ = range (fun i => lowerCollarMap h ∘ bottomFace tri i) ∪
      range fun b => upperCollarMap h ∘ topFace (pieceTri tri) b) :
    IsSeam T U₀ (attachShrink V h) (attachCollar V h) ∧
    (∀ a, T.mate a = none →
      ∃ b, IsMatched T U₀ (attachShrink V h) (attachCollar V h) a b) ∧
    ∃ (U : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier))
      (e : Fin T.card ⊕ Fin U₀.card ≃ Fin U.card),
      IsPart T U (attachShrink V h) (e ∘ Sum.inl) ∧
      IsPart U₀ U (attachCollar V h) (e ∘ Sum.inr) ∧ U.IsGlued ∧ U.IsOriented V.orientation ∧
      freeFaces U = range fun t => endsMap V ∘ pieceTri (pieceTri tri) t := by
  have hbot : ∀ i q, (lowerCollarMap h (bottomFace tri i q)).1 = (tri i q, 0) :=
    fun i q => collarCell_bottom i q
  -- a free face, its triangle and the bottom face over it
  have htri : ∀ a, T.mate a = none → ∃ i, faceMapping T a = endsMap V ∘ tri i := fun a ha => by
    obtain ⟨i, hi⟩ := (Set.ext_iff.1 hfree _).1 ⟨a, ha, rfl⟩
    exact ⟨i, hi.symm⟩
  have hfacebot : ∀ i, U₀.mate (e₀ (.inl (bottomIndex h i).1), 3) = none ∧
      faceMapping U₀ (e₀ (.inl (bottomIndex h i).1), 3) =
        lowerCollarMap h ∘ bottomFace tri i := fun i => by
    have hm : faceMapping U₀ (e₀ (.inl (bottomIndex h i).1), 3) =
        lowerCollarMap h ∘ bottomFace tri i := funext fun q => by
      rw [faceMapping, show U₀.cell (e₀ (.inl _)) _ = _ from hlow.cell_eq _ _, comp_apply,
        ← congrFun (faceMapping_bottomIndex h i) q]
      rfl
    obtain ⟨b, hb, hb'⟩ := (Set.ext_iff.1 hfree₀ _).2 (.inl ⟨i, rfl⟩)
    rw [← eq_of_faceMapping_eq hb (congrFun (hb'.trans hm.symm) _)]
    exact ⟨hb, hb'⟩
  have hmatch : ∀ a i, T.mate a = none → faceMapping T a = endsMap V ∘ tri i →
      IsMatched T U₀ (attachShrink V h) (attachCollar V h) a
        (e₀ (.inl (bottomIndex h i).1), 3) := fun a i ha hi =>
    ⟨ha, (hfacebot i).1, fun w => by
      rw [hi, (hfacebot i).2]
      exact attachShrink_endsMap h (tri i w) (hbot i w)⟩
  have hall : ∀ a, T.mate a = none →
      ∃ b, IsMatched T U₀ (attachShrink V h) (attachCollar V h) a b := fun a ha => by
    obtain ⟨i, hi⟩ := htri a ha
    exact ⟨_, hmatch a i ha hi⟩
  have hinj₂ := injective_attachCollar (V := V) h
  have hseam : IsSeam T U₀ (attachShrink V h) (attachCollar V h) := by
    refine isSeam_of_isGlued (CollarShrink.injective_shrink _ _ (collarDepth_nonneg h)
      (collarDepth_lt_one h)) hinj₂ (mem_range_or_mem_range h) (fun a b hab => ?_) ?_ hT hU₀
    · obtain ⟨i, hi⟩ := htri a hab.1
      obtain rfl : b = (e₀ (.inl (bottomIndex h i).1), 3) :=
        eq_of_faceMapping_eq hab.2.1 (hinj₂ ((hab.2.2 _).symm.trans
          ((hmatch a i hab.1 hi).2.2 _)))
      have hout : U₀.outgoing (e₀ (.inl (bottomIndex h i).1), 3) = positive i := by
        show (U₀.positive _ == DualModel.isUpper 3) = positive i
        rw [show U₀.positive (e₀ (.inl _)) = _ from hlow.positive_eq (bottomIndex h i).1]
        simp [subdivisionCollar, FieldTheoryResults.Orbifold.systemOfGluing, bottomIndex, collarPositive,
          DualModel.isUpper]
      rw [hout, hsign a i hab.1 hi, Bool.not_not]
    · intro x z e
      obtain ⟨hz, rfl⟩ := eq_of_attachShrink_eq h e
      obtain ⟨i, q, hq⟩ := h.surjective z.1.1
      obtain ⟨a, ha, ha'⟩ := (Set.ext_iff.1 hfree _).2 ⟨i, rfl⟩
      exact ⟨a, _, q, hmatch a i ha ha', (congrFun ha' q).trans (congrArg (endsMap V) hq)⟩
  refine ⟨hseam, hall, ?_⟩
  have hopen : ∀ {y : stdSimplex ℝ (Fin 4)} {j : Fin 4},
      (Finset.univ.filter fun i => y i = 0).card ≤ 1 → y j = 0 →
      ∃ q : stdSimplex ℝ (Fin 3), (∀ r, q r ≠ 0) ∧ y = stdSimplex.map j.succAbove q :=
    fun {y j} hy hj => by
      obtain ⟨q, rfl⟩ := stdSimplex.exists_map_succAbove_eq j y hj
      exact ⟨q, ne_zero_of_open_face hy, rfl⟩
  have hB₁ : ∀ t y, (Finset.univ.filter fun i => y i = 0).card ≤ 1 →
      (attachShrink V h (T.cell t y) ∈ (𝓡∂ (2 + 1)).boundary V.carrier ↔
        ∃ j, y j = 0 ∧ T.mate (t, j) = none ∧
          ∀ b, ¬IsMatched T U₀ (attachShrink V h) (attachCollar V h) (t, j) b) := by
    intro t y hy
    refine iff_of_false (fun hw => ?_) fun ⟨j, _, hj, hno⟩ => ?_
    · obtain ⟨p, hp, hδ⟩ := attachShrink_mem_boundary h hw
      have hB : T.cell t y ∈ (𝓡∂ (2 + 1)).boundary V.carrier := by
        rw [hp, ← range_endsMap]
        exact ⟨p, rfl⟩
      obtain ⟨j, hj, hm⟩ := (T.mem_boundary t y hy).1 hB
      obtain ⟨q, hq, rfl⟩ := hopen hy hj
      obtain ⟨i, hi⟩ := htri (t, j) hm
      obtain rfl : tri i q = p := injective_endsMap V ((congrFun hi q).symm.trans hp)
      exact (topSum_pos h hq).ne' ((collarDepth_eq_zero_iff h _).1 hδ)
    · obtain ⟨b, hb⟩ := hall _ hj
      exact hno b hb
  have hB₂ : ∀ t y, (Finset.univ.filter fun i => y i = 0).card ≤ 1 →
      (attachCollar V h (U₀.cell t y) ∈ (𝓡∂ (2 + 1)).boundary V.carrier ↔
        ∃ j, y j = 0 ∧ U₀.mate (t, j) = none ∧
          ∀ a, ¬IsMatched T U₀ (attachShrink V h) (attachCollar V h) a (t, j)) := by
    intro t y hy
    rw [attachCollar_mem_boundary_iff]
    constructor
    · intro htop
      obtain ⟨j, hj, hm⟩ := (U₀.mem_boundary t y hy).1 (.inr htop)
      refine ⟨j, hj, hm, fun a hab => ?_⟩
      obtain ⟨q, hq, rfl⟩ := hopen hy hj
      obtain ⟨i, hi⟩ := htri a hab.1
      obtain ⟨hz, hw⟩ := eq_of_attachShrink_eq h (hab.2.2 q)
      have hp : tri i q = (faceMapping U₀ (t, j) q).1.1 :=
        injective_endsMap V ((congrFun hi q).symm.trans hw)
      refine (topSum_pos h (i := i) hq).ne ?_
      rw [hp]
      exact hz.symm.trans htop
    · rintro ⟨j, hj, hm, hno⟩
      obtain ⟨q, rfl⟩ := stdSimplex.exists_map_succAbove_eq j y hj
      rcases (Set.ext_iff.1 hfree₀ _).1 ⟨(t, j), hm, rfl⟩ with ⟨i, hi⟩ | ⟨c, hc⟩
      · obtain ⟨a, ha, ha'⟩ := (Set.ext_iff.1 hfree _).2 ⟨i, rfl⟩
        refine absurd ?_ (hno a)
        rw [eq_of_faceMapping_eq hm ((congrFun hi stdSimplex.barycenter).symm.trans
          (congrFun (hfacebot i).2 _).symm)]
        exact hmatch a i ha ha'
      · rw [show U₀.cell t (stdSimplex.map j.succAbove q) = _ from (congrFun hc q).symm]
        exact topFace_height h c q
  obtain ⟨U, e, h₁, h₂, hU, -, -, -, hfreeU⟩ :=
    hseam.exists_join ((𝓡∂ (2 + 1)).boundary V.carrier) hB₁ hB₂
  refine ⟨U, e, h₁, h₂, hU, isOriented_attach h hor e h₁ h₂, hfreeU.trans (Set.ext fun f => ?_)⟩
  constructor
  · rintro (⟨a, ha, hno, rfl⟩ | ⟨b, hb, hno, rfl⟩)
    · obtain ⟨b, hb⟩ := hall a ha
      exact absurd hb (hno b)
    · rcases (Set.ext_iff.1 hfree₀ _).1 ⟨b, hb, rfl⟩ with ⟨i, hi⟩ | ⟨c, hc⟩
      · obtain ⟨a, ha, ha'⟩ := (Set.ext_iff.1 hfree _).2 ⟨i, rfl⟩
        refine absurd ?_ (hno a)
        rw [eq_of_faceMapping_eq hb ((congrFun hi _).symm.trans
          (congrFun (hfacebot i).2 _).symm)]
        exact hmatch a i ha ha'
      · refine ⟨(pieceIndex (n * 6)).symm c, funext fun q => ?_⟩
        dsimp only [comp_apply]
        rw [← hc]
        exact (attachCollar_topFace c q).symm
  · rintro ⟨t, rfl⟩
    obtain ⟨b, hb, hb'⟩ := (Set.ext_iff.1 hfree₀ _).2 (.inr ⟨pieceIndex (n * 6) t, rfl⟩)
    refine .inr ⟨b, hb, fun a hab => ?_, funext fun q => ?_⟩
    · have e' := eq_of_attachShrink_eq h ((hab.2.2 stdSimplex.barycenter).trans
        (congrArg (attachCollar V h) (congrFun hb' _)))
      dsimp only [comp_apply] at e'
      rw [topFace_height] at e'
      have := e'.1
      rw [show (upperCollarMap h (topFace (pieceTri tri) (pieceIndex (n * 6) t)
        stdSimplex.barycenter)).1.1 = pieceTri tri (pieceIndex (n * 6) t).1
          (pieceMap (pieceIndex (n * 6) t).2 stdSimplex.barycenter) from
        congrArg Prod.fst (fst_topFace (tri := pieceTri tri) _ _),
        topAt_tri h.pieces] at this
      linarith [topAt_nonneg h (pieceTri tri (pieceIndex (n * 6) t).1
        (pieceMap (pieceIndex (n * 6) t).2 stdSimplex.barycenter)),
        collarTop_pos (pieceMap_ne_zero (a := (pieceIndex (n * 6) t).2) barycenter_ne_zero)]
    · dsimp only [comp_apply]
      rw [hb']
      exact ((attachCollar_topFace (pieceIndex (n * 6) t) q).trans
        (by rw [Equiv.symm_apply_apply])).symm

/-- **The free faces of the joined system are a simplicial rim.** -/
theorem isSimplicialRim_attach :
    IsSimplicialRim (range fun t => endsMap V ∘ pieceTri (pieceTri tri) t)
      (extend (attachCollar V h) (fun z => cornerLevel (pieceTri tri) z.1.1) 0) := by
  convert isSimplicialRim_image (injective_attachCollar (V := V) h)
    (isSimplicialRim_upperCollarMap h) using 1
  rw [← range_comp]
  refine ((pieceIndex (n * 6)).symm.surjective.range_comp _).symm.trans (congrArg range ?_)
  funext b q
  exact (attachCollar_topFace b q).symm

end FieldTheoryResults.RimSystem

end
