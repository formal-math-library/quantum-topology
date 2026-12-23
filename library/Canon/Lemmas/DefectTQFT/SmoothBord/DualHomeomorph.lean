/-
Smoothed barycentric coordinates have the dual cells of the triangulation, up to a homeomorphism.
-/
import Canon.Lemmas.DefectTQFT.SmoothBord.SmoothedCoordinates
import Canon.Lemmas.Triangulation.CoordinateDeriv
import Canon.Lemmas.Triangulation.LargestCoordinates

/-!
# The smooth dual is the dual of the triangulation

The strata of smoothed barycentric coordinates of a `C¹` triangulation are the cells of the dual of
the triangulation, up to a homeomorphism that maps every simplex to itself.

## Main results

* `TriangulationB.IsSmoothed.exists_forall_homeomorph`: the homeomorphisms, given by a formula.
* `TriangulationB.IsSmoothed.exists_homeomorph_image_dualStratum`: a homeomorphism carries the
  strata to the cells.
-/

open Set Filter Topology AbstractSimplicialComplex
open DefectTQFT (coordinates)
open scoped Manifold ContDiff

namespace TriangulationB

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] {T : TriangulationB M}
  {ε : ℝ} {l : M → Fin T.numVertices → ℝ}

/-- **The smooth dual of a triangulation.** For every large `k` a homeomorphism that maps every
simplex to itself is given by the formula of `AbstractSimplicialComplex.cellPoint`. -/
theorem IsSmoothed.exists_forall_homeomorph (hT : T.IsOfClass I 1) (hε : 0 < ε)
    (hl : T.IsSmoothed I ε l) :
    ∃ k₀ : ℕ, ∀ k, k₀ ≤ k → ∃ h : M ≃ₜ M,
      ∀ x, coordinates T (h x) = cellPoint k (3 * ε / 2) (l x) (coordinates T x) := by
  have hc (y : T.complex.stdRealization) : coordinates T (T.toHomeomorph y) = y.1 :=
    congrArg Subtype.val (T.toHomeomorph.symm_apply_apply y)
  have h1 (y : T.complex.stdRealization) (v) : |l (T.toHomeomorph y) v - y.1 v| < ε := by
    rw [← hc]
    exact (norm_le_pi_norm (l (T.toHomeomorph y) - coordinates T (T.toHomeomorph y)) v).trans_lt
      (hl.isSmoothedAt _).norm_sub_lt
  have h2 (s : Finset (Fin T.numVertices)) (hs : s ∈ T.complex.faces) :
      ∃ G : (Fin T.numVertices → ℝ) → Fin T.numVertices → ℝ,
        (∀ y : T.complex.stdRealization, y.1 ∈ closedFace s → G y.1 = l (T.toHomeomorph y)) ∧
        ContDiffOn ℝ 1 G (closedFace s) ∧ ∀ x ∈ closedFace s,
          ∀ L : (Fin T.numVertices → ℝ) →L[ℝ] Fin T.numVertices → ℝ,
            HasFDerivWithinAt G L (closedFace s) x → ∀ c : Fin T.numVertices → ℝ, c ≠ 0 →
              ∑ v, c v = 0 → (∀ v, c v ≠ 0 → ε < x v) → 0 < ∑ v, c v * L c v := by
    obtain ⟨g, hg, hgs, -⟩ := hT.2 s hs
    refine ⟨l ∘ g, fun y hy => congrArg l (hg y hy),
      ((hl.contMDiff.of_le (by simp)).comp_contMDiffOn hgs).contDiffOn,
      fun x hx L hL c hc0 hcs hcx => ?_⟩
    have hcg {y} (hy : y ∈ closedFace s) : coordinates T (g y) = y := by
      rw [hg ⟨y, closedFace_subset_realization _ hs hy⟩ hy, hc]
    let p (a : ℝ) : Fin T.numVertices → ℝ := x + a • c
    have hp : ∀ᶠ a in 𝓝 (0 : ℝ), p a ∈ closedFace s := by
      have h (v) : ∀ᶠ a in 𝓝 (0 : ℝ), 0 ≤ x v + a * c v := by
        by_cases hv : c v = 0
        · simp [hv, hx.1.1 v]
        · have : Tendsto (fun a : ℝ => x v + a * c v) (𝓝 0) (𝓝 (x v)) :=
            Continuous.tendsto' (by fun_prop) _ _ (by simp)
          exact (this.eventually_const_lt (hε.trans (hcx v hv))).mono fun a ha => ha.le
      filter_upwards [eventually_all.2 h] with a ha
      refine ⟨⟨ha, ?_⟩, fun v hv => ?_⟩
      · simp [p, Finset.sum_add_distrib, ← Finset.mul_sum, hx.1.2, hcs]
      · have h0 : c v = 0 := by
          by_contra h
          exact (hε.trans (hcx v h)).ne' (hx.2 v hv)
        simp [p, h0, hx.2 v hv]
    have hd : HasDerivAt (fun a => ∑ v, c v * l (g (p a)) v) (∑ v, c v * L c v) 0 := by
      have h1 : HasDerivAt p c 0 := by
        simpa [p] using ((hasDerivAt_id (0 : ℝ)).smul_const c).const_add x
      have h2 : HasFDerivWithinAt (l ∘ g) L (closedFace s) (p 0) := by simpa [p] using hL
      have h3 := (h2.comp_hasDerivWithinAt (f := p) (s := p ⁻¹' closedFace s) 0
        h1.hasDerivWithinAt fun a ha => ha).hasDerivAt hp
      exact HasDerivAt.fun_sum fun v _ => (hasDerivAt_pi.1 h3 v).const_mul (c v)
    rw [← hd.deriv]
    refine (hl.isSmoothedAt (g x)).deriv_pos c hc0 hcs (fun v hv => ?_) (fun a => g (p a)) ?_
    · rw [hcg hx]
      exact (hcx v hv).le
    · filter_upwards [hp] with a ha
      rw [hcg ha, hcg hx]
  obtain ⟨k₀, hk₀⟩ := exists_forall_homeomorph_cellPoint T.complex
    (hl.contMDiff.continuous.comp T.toHomeomorph.continuous) hε h1 h2
  refine ⟨k₀, fun k hk => ?_⟩
  obtain ⟨h, hh⟩ := hk₀ k hk
  refine ⟨(T.toHomeomorph.symm.trans h).trans T.toHomeomorph, fun x => ?_⟩
  rw [Homeomorph.trans_apply, hc, Homeomorph.trans_apply, hh]
  simp [coordinates]

/-- A homeomorphism that maps every simplex to itself carries the strata of smoothed coordinates to
the open dual cells of the simplices. -/
theorem IsSmoothed.exists_homeomorph_image_dualStratum (hT : T.IsOfClass I 1) (hε : 0 < ε)
    (hTε : ∀ s ∈ T.complex.faces, 4 * ε * s.card ≤ 1) (hl : T.IsSmoothed I ε l) :
    ∃ h : M ≃ₜ M, (∀ s, h '' T.simplex s = T.simplex s) ∧
      ∀ s, h '' T.dualStratum l s = T.dualStratum (coordinates T) s := by
  obtain ⟨k₀, hk₀⟩ := hl.exists_forall_homeomorph hT hε
  obtain ⟨k, hk0, hk, hke⟩ := ((eventually_ne_atTop 0).and ((eventually_ge_atTop k₀).and
    ((tendsto_pow_atTop_atTop_of_one_lt (r := (4 / 3 : ℝ)) (by norm_num)).eventually_ge_atTop
      (Real.exp 2)))).exists
  obtain ⟨h, hh⟩ := hk₀ k hk
  have hx (x : M) : coordinates T x ∈ stdSimplex ℝ (Fin T.numVertices) :=
    realization_subset_stdSimplex T.complex (T.toHomeomorph.symm x).2
  have himage {A B : Set M} (hAB : ∀ x, x ∈ A ↔ h x ∈ B) : h '' A = B := by
    rw [show A = h ⁻¹' B from ext hAB, h.image_preimage]
  refine ⟨h, fun s => himage fun x => ?_, fun s => himage fun x => ?_⟩
  · rw [FieldTheoryResults.Orbifold.mem_simplex_iff, FieldTheoryResults.Orbifold.mem_simplex_iff]
    refine and_congr (iff_of_true (hx x) (hx _)) (forall₂_congr fun v _ => ?_)
    rw [hh, cellPoint_eq_zero_iff hk0 (by positivity) (hx x)]
  · obtain ⟨s', hs', hxs⟩ := mem_iUnion₂.1 (T.toHomeomorph.symm x).2
    have h4 : ∃ w, 4 * ε ≤ coordinates T x w := by
      by_contra! h4
      obtain ⟨v, hv⟩ : s'.Nonempty := (T.complex.isRelLowerSet_faces hs').1
      have h5 : ∑ v ∈ s', coordinates T x v = 1 :=
        (Finset.sum_subset (Finset.subset_univ s') fun v _ hv => hxs.2 v hv).trans (hx x).2
      have h6 := Finset.sum_lt_sum_of_nonempty ⟨v, hv⟩ fun v _ => h4 v
      rw [h5, Finset.sum_const, nsmul_eq_mul, mul_comm] at h6
      exact h6.not_ge (hTε s' hs')
    refine forall_congr' fun v => iff_congr Iff.rfl ?_
    rw [hh, forall_cellPoint_le_iff hk0 hε hke (hx x) h4 fun v => ?_]
    exact (norm_le_pi_norm (l x - coordinates T x) v).trans_lt (hl.isSmoothedAt x).norm_sub_lt

end TriangulationB
