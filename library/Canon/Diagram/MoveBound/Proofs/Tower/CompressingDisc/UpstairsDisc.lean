/-
A bounded normal disc off marked lines below a disc with odd rim in a listed double cover.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.CompressingDisc.ListedSheets
import Canon.Diagram.MoveBound.Proofs.Tower.CompressingDisc.Projection
import Canon.Diagram.MoveBound.Proofs.Tower.CompressingDisc.Translates
import Canon.Diagram.MoveBound.Proofs.Tower.LeastDisc
import Canon.Lemmas.Brouwer.FixedPoint

/-!
# The disc below a disc in a double cover

A disc with odd rim off the lines over marked lines in a connected listed double cover without
involutions leaves a vertex of the normal coordinates, so a light pattern.  A least pattern and
its translate by the exchange of the sheets are equal or apart.  They are not equal, as the
exchange moves every point and a disc has the fixed point property.  So the covering map embeds
the disc, and its image is a normal spanning disc off the marked lines.

## Main results

* `LowDimensionalTopology.Tower.exists_disc_off_below`: the disc.
-/

open Set Function Topology Metric
open Canon Canon.TetraComplex Canon.TetraComplex.Pattern SmithConjecture.Engine Manifold3
open NormalSurface NormalSurfaces NormalSurfaces.Haken

noncomputable section

namespace LowDimensionalTopology.Tower

section

variable {M : Type*} [TopologicalSpace M] {T : Canon.Triangulation M}
  {σ : Equiv.Perm (Fin T.numVertices)}

/-- The weight of the pattern of a vector is bounded by its entries. -/
theorem weight_ofVector_le (hK : T.tetraComplex.IsPseudoManifold)
    {v : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) → ℕ}
    (hv : T.tetraComplex.IsAdmissible v) {N : ℕ}
    (hN : ∀ τ, Canon.Triangulation.onDiscTypes v τ ≤ N) :
    (ofVector hK hv).weight ≤ 96 * T.numTetrahedra * N := by
  classical
  have hedges : T.tetraComplex.edges.card ≤ 6 * T.numTetrahedra := by
    refine Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ 6 fun s hs => ?_).trans ?_)
    · rw [Finset.card_powersetCard, T.tetraComplex.card_of_mem s hs]
      decide
    · rw [smul_eq_mul, mul_comm]
      rfl
  have hcount : ∀ e ∈ T.tetraComplex.edges, (ofVector hK hv).count e ≤ 16 * N := fun e he => by
    rw [count_ofVector hK hv he]
    refine Finset.sup_le fun s hs => ?_
    have hs' : s ∈ T.tetraComplex.tets := (Finset.mem_filter.1 hs).1
    refine (Finset.sum_le_card_nsmul _ _ N fun U hU => ?_).trans (Nat.mul_le_mul ?_ le_rfl)
    · exact hN (Canon.Triangulation.discType hs' (Finset.mem_filter.1 hU).1)
    · calc _ ≤ s.powerset.card := Finset.card_le_card fun U hU =>
            Finset.mem_powerset.2
              (Canon.Triangulation.mem_discParts_iff.1 (Finset.mem_filter.1 hU).1).1
        _ = 16 := by rw [Finset.card_powerset, T.tetraComplex.card_of_mem s hs']; norm_num
  calc (ofVector hK hv).weight = ∑ e ∈ T.tetraComplex.edges, (ofVector hK hv).count e :=
        card_pts_eq_sum_count _
    _ ≤ T.tetraComplex.edges.card * (16 * N) := Finset.sum_le_card_nsmul _ _ _ hcount
    _ ≤ 6 * T.numTetrahedra * (16 * N) := Nat.mul_le_mul hedges le_rfl
    _ = 96 * T.numTetrahedra * N := by ring

/-- A permutation that moves every tetrahedron off itself has no fixed point in the surface of
a pattern, so it does not keep the disc. -/
theorem image_discSpace_ne {P : T.tetraComplex.Pattern}
    (hK : T.tetraComplex.IsPseudoManifold) (hR : P.IsReduced) (ha : P.IsAcyclic)
    (hc : P.IsConnected) (hb : ∃ F x, P.IsIncidence F x ∧ T.tetraComplex.IsBoundaryTriangle F)
    (hσ : ∀ s ∈ T.tetraComplex.tets, Disjoint s (s.image σ)) :
    permCoord σ '' P.discSpace ≠ P.discSpace := by
  classical
  intro heq
  obtain ⟨e, -⟩ := (Canon.Triangulation.isDisc_disc hK hR ha hc
    hb).exists_homeomorph_closedDisc hR.isEmbedded_disc_place
  have hperm : Continuous (permCoord σ : (Fin T.numVertices → ℝ) → Fin T.numVertices → ℝ) :=
    LinearMap.continuous_of_finiteDimensional _
  have hmem : ∀ u, permCoord σ (e u).1 ∈ P.discSpace := fun u =>
    heq.subset (mem_image_of_mem _ (e u).2)
  let g : ClosedDisc → ClosedDisc := fun u => e.symm ⟨permCoord σ (e u).1, hmem u⟩
  have hg : Continuous g := e.symm.continuous.comp
    ((hperm.comp (continuous_subtype_val.comp e.continuous)).subtype_mk _)
  let f : ℂ → ℂ := fun z => if h : z ∈ closedBall (0 : ℂ) 1 then (g ⟨z, h⟩).1 else 0
  have hf : ∀ u : ClosedDisc, f u.1 = (g u).1 := fun u => dif_pos u.2
  have hfc : ContinuousOn f (closedBall (0 : ℂ) 1) := continuousOn_iff_continuous_domRestrict.2
    ((continuous_subtype_val.comp hg).congr fun u => (hf u).symm)
  obtain ⟨z, hz, hfz⟩ := Brouwer.exists_fixedPoint_closedBall hfc
    fun z hz => (hf ⟨z, hz⟩).symm ▸ (g ⟨z, hz⟩).2
  set x := (e ⟨z, hz⟩).1 with hxdef
  have hfix : permCoord σ x = x := by
    have h := congrArg e (Subtype.ext ((hf ⟨z, hz⟩).symm.trans hfz) :
      g ⟨z, hz⟩ = ⟨z, hz⟩)
    simp only [g, e.apply_symm_apply] at h
    exact congrArg Subtype.val h
  obtain ⟨s, hs, hxs⟩ := exists_mem_closedSimplex hR (e ⟨z, hz⟩).2
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (show ∑ i, x i ≠ 0 from hxs.1.2.symm ▸ one_ne_zero)
  have his : i ∈ s := by_contra fun h => hi (hxs.2 i h)
  have h1 : x (σ i) = 0 :=
    hxs.2 _ fun h => Finset.disjoint_left.1 (hσ s hs) h (Finset.mem_image_of_mem _ his)
  rw [← hfix] at h1
  exact hi (by simpa [permCoord, LinearMap.funLeft_apply] using h1)

end

variable {d : ℕ × List (List ℕ)} {s : List ℕ} {z : List (ℕ × ℕ)}

section

variable {σ : Equiv.Perm (Fin (usedLabels (coverList d s)).length)}
  {b : Fin (usedLabels (coverList d s)).length → Fin (usedLabels d).length}
  {sheet : Fin (usedLabels (coverList d s)).length → ZMod 2}
  {c : Fin (usedLabels d).length → Fin (usedLabels d).length → ZMod 2}
  (hsh : IsSheeted (listTriangulation (coverList d s)).tetraComplex
    (listTriangulation d).tetraComplex σ b sheet c)

include hsh

/-- An edge over marked lines is avoided upstairs. -/
theorem mem_listAvoided_of_over (hb : ∀ i, (labelAt (b i) : ℕ) = labelAt i / 2)
    {e : Finset (Fin (usedLabels (coverList d s)).length)}
    (he : e ∈ (listTriangulation (coverList d s)).tetraComplex.edges) {q : ℕ × ℕ} (hq : q ∈ z)
    (hon : ∀ i ∈ e, (labelAt (b i) : ℕ) = q.1 ∨ (labelAt (b i) : ℕ) = q.2) :
    e ∈ listAvoided (coverList d s) (coverPairs z) := by
  obtain ⟨r, hr, her, h2⟩ := (TetraComplex.mem_edges _).1 he
  obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.1 h2
  have hne : (labelAt (b i) : ℕ) ≠ labelAt (b j) := fun e => hij
    ((hsh.strictMonoOn r hr).injOn (her (by simp)) (her (by simp))
      (strictMono_labelAt.injective (Fin.ext e)))
  have key : ∀ i j : Fin (usedLabels (coverList d s)).length, (labelAt (b i) : ℕ) = q.1 →
      (labelAt (b j) : ℕ) = q.2 →
      ((i : ℕ), (j : ℕ)) ∈ compactPairs (coverList d s) (coverPairs z) :=
    fun i j e e' => List.mem_map.2 ⟨((labelAt i : ℕ), (labelAt j : ℕ)),
      mem_coverPairs.2 (by rw [← hb, ← hb, e, e']; exact hq), by
        rw [idxOf_labelAt, idxOf_labelAt]⟩
  rcases hon i (by simp) with e | e <;> rcases hon j (by simp) with e' | e'
  · exact absurd (e.trans e'.symm) hne
  · exact mem_avoidedEdges.2 ⟨i, j, hij, key i j e e', rfl⟩
  · exact mem_avoidedEdges.2 ⟨j, i, hij.symm, key j i e' e, Finset.pair_comm i j⟩
  · exact absurd (e.trans e'.symm) hne

/-- The image of the surface of a pattern with no points over marked lines is off them. -/
theorem notMem_avoidedLines_of_sheetSum
    {Q : (listTriangulation (coverList d s)).tetraComplex.Pattern} (hR : Q.IsReduced)
    (hQ : ∀ y ∈ Q.pts, ∀ q ∈ z, ∃ i ∈ y.1,
      (labelAt (b i) : ℕ) ≠ q.1 ∧ (labelAt (b i) : ℕ) ≠ q.2)
    {x : Fin (usedLabels (coverList d s)).length → ℝ} (hx : x ∈ Q.discSpace)
    {p : tetrahedraSpace d} (hxp : sheetSum b x = ((listTriangulation d).spaceHomeo.symm p).1) :
    (p : Fin (d.1 + 1) → ℝ) ∉ avoidedLines (d.1 + 1) z := by
  classical
  rintro ⟨⟨a, a'⟩, haz, hsupp⟩
  obtain ⟨r, hr, hxr⟩ := exists_mem_closedSimplex hR hx
  set e : Finset (Fin (usedLabels (coverList d s)).length) := r.filter fun i => x i ≠ 0
  have hlab : ∀ i ∈ e, (labelAt (b i) : ℕ) = a ∨ (labelAt (b i) : ℕ) = a' := fun i hi => by
    obtain ⟨hir, hxi⟩ := Finset.mem_filter.1 hi
    refine hsupp _ ?_
    show ((listTriangulation d).spaceHomeo.symm p).1 (b i) ≠ 0
    rwa [← hxp, hsh.sheetSum_apply hr hxr hir]
  have hecard : e.card ≤ 2 := by
    refine le_trans ?_ (Finset.card_le_two (a := a) (b := a'))
    exact Finset.card_le_card_of_injOn (fun i => (labelAt (b i) : ℕ))
      (fun i hi => by simpa using hlab i hi) fun i hi j hj he =>
        (hsh.strictMonoOn r hr).injOn (Finset.mem_filter.1 hi).1 (Finset.mem_filter.1 hj).1
          (strictMono_labelAt.injective (Fin.ext he))
  have hxe : x ∈ closedSimplex e :=
    ⟨hxr.1, fun i hi => by_contra fun h => hi (Finset.mem_filter.2
      ⟨by_contra fun hir => h (hxr.2 i hir), h⟩)⟩
  obtain ⟨y, hy, rfl⟩ := discSpace_inter_closedSimplex_subset hR hecard ⟨hx, hxe⟩
  obtain ⟨i, hi, hia, hia'⟩ := hQ y hy (a, a') haz
  rcases hlab i (Finset.mem_filter.2
    ⟨by_contra fun h => (place_pos hi).ne' (hxr.2 i h), (place_pos hi).ne'⟩) with e | e
  exacts [hia e, hia' e]

end

/-- **The disc below.**  A disc with odd rim off the lines over marked lines in a connected
listed double cover without involutions gives a normal spanning disc of bounded coordinates off
the marked lines. -/
theorem exists_disc_off_below (hd : IsTetrahedronList d)
    (hX : IsOrientableManifold 3 (tetrahedraSpace d)) (hs : isCocycleList d s = true)
    [ConnectedSpace (tetrahedraSpace (coverList d s))]
    (hno : ∀ (y : tetrahedraSpace (coverList d s))
      (g : FundamentalGroup (tetrahedraSpace (coverList d s)) y), g * g = 1 → g = 1)
    (hz : Subtype.val ⁻¹' avoidedLines ((coverList d s).1 + 1) (coverPairs z) ⊆
      manifoldBoundary 3 (tetrahedraSpace (coverList d s)))
    (h : HasOddRim (tetrahedraSpace (coverList d s))
      (avoidedLines ((coverList d s).1 + 1) (coverPairs z))) :
    ∃ (D : Set (tetrahedraSpace d)) (v : (listTriangulation d).NormalDiscType → ℕ),
      IsSpanningDisc D ∧ (listTriangulation d).IsNormalSurfaceWithCoordinates D v ∧
      (∀ τ, v τ ≤ 384 * (tetraList d).length * 2 ^ (14 * (tetraList d).length)) ∧
      ∀ p ∈ D, (p : Fin (d.1 + 1) → ℝ) ∉ avoidedLines (d.1 + 1) z := by
  classical
  have hX' := isOrientableManifold_coverList hd hs hX
  have hK := isPseudoManifold_listTriangulation hX'
  obtain ⟨σ, b, sheet, c, hsh, hb, p, hp, hval⟩ := exists_isSheeted hd hs
  obtain ⟨w, v, hv, hw, ⟨ha, hPodd⟩, hc, hoff, hbound⟩ :=
    exists_vertex_off (isTetrahedronList_coverList hd s) hX' hno hz h
  have hPw := weight_ofVector_le hK hv hbound
  set t := (tetraList d).length
  have ht' : (listTriangulation (coverList d s)).numTetrahedra ≤ 2 * t :=
    hsh.card_tets_le.trans (Nat.mul_le_mul le_rfl (numTetrahedra_le hd))
  -- the edges over the marked lines
  let Z : Set (Finset (Fin (usedLabels (coverList d s)).length)) :=
    {e | ∃ q ∈ z, ∀ i ∈ e, (labelAt (b i) : ℕ) = q.1 ∨ (labelAt (b i) : ℕ) = q.2}
  have hZσ : ∀ e ∈ Z, e.image σ ∈ Z := fun e ⟨q, hq, he⟩ => ⟨q, hq, fun i hi => by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hi
    rw [hsh.base_apply]
    exact he j hj⟩
  have hZ₀ : ∀ x ∈ (ofVector hK hv).pts, x.1 ∉ Z := fun x hx ⟨_, hq, he⟩ => by
    have h0 := hoff x.1 (mem_listAvoided_of_over hsh hb ((ofVector hK hv).mem_edges x hx) hq he)
    rw [Pattern.count, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
    exact h0 hx rfl
  obtain ⟨x₁, hx₁⟩ := hc.1
  obtain ⟨i₁, -⟩ := Finset.card_pos.1 (((ofVector hK hv).card_fst hx₁).symm ▸ two_pos)
  have : Nonempty (Fin (listTriangulation (coverList d s)).numVertices) := ⟨i₁⟩
  obtain ⟨Q, hR, hQc, hQa, -, hQZ, hQw, hodd, hsame⟩ := exists_same_or_apart hK hsh.simplicial
    hsh.mul_self hw hZσ hc ha hPodd hZ₀
  obtain ⟨w', hw', hodd'⟩ : ∃ w', (∀ F,
      (listTriangulation (coverList d s)).tetraComplex.IsBoundaryTriangle F →
      ∀ a ∈ F, ∀ b ∈ F, ∀ e ∈ F, w' a b + w' b e = w' a e) ∧
      (Q.countOn ((listTriangulation (coverList d s)).tetraComplex.capEdges w') : ZMod 2) = 1 := by
    rcases hodd with h | h
    · exact ⟨w, hw, h⟩
    · exact ⟨_, fun F hF a ha b hb e he => hw _ (hsh.simplicial.isBoundaryTriangle_image hF) _
        (Finset.mem_image_of_mem _ ha) _ (Finset.mem_image_of_mem _ hb) _
        (Finset.mem_image_of_mem _ he), h⟩
  have hdisj := hsame.resolve_left (image_discSpace_ne hK hR hQa hQc
    (Canon.Triangulation.exists_boundary_incidence_of_odd hodd') fun r hr => hsh.disjoint_image hr)
  have := compactSpace_tetrahedraSpace (d := d)
  have := compactSpace_tetrahedraSpace (d := coverList d s)
  obtain ⟨θ, hθ, h0, hroot⟩ :=
    exists_root_of_boundaryCocycle (T := listTriangulation (coverList d s)) hX' hX'.1 hw'
  obtain ⟨D, u, hD, hDu, hu, hproj⟩ := exists_projected_disc hsh hp hval hX.1 hX'.1 hK hR hQa hQc
    hθ h0 hroot hodd' hdisj
  refine ⟨D, u, hD, hDu, fun τ => (hu τ).trans ?_, fun q hq => ?_⟩
  · calc 2 * Q.weight ≤ 2 * (96 * (2 * t) * 2 ^ (7 * (2 * t))) :=
          Nat.mul_le_mul le_rfl ((hQw.trans hPw).trans (Nat.mul_le_mul
            (Nat.mul_le_mul le_rfl ht')
            (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul le_rfl ht'))))
      _ = 384 * t * 2 ^ (14 * t) := by ring
  · obtain ⟨x, hx, hxq⟩ := hproj q hq
    refine notMem_avoidedLines_of_sheetSum hsh hR (fun y hy q hqz => ?_) hx hxq
    by_contra hno
    push Not at hno
    exact hQZ y hy ⟨q, hqz, fun i hi => or_iff_not_imp_left.2 (hno i hi)⟩

end LowDimensionalTopology.Tower
