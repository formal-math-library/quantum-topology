/-
The ends of the ribbons of the dual graph of a signed triangulation.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.DualDrawing.TriangleChart

/-!
# The ends of the edges of the dual graph

An edge `i < j` ends in each of its two triangles, with third vertex `k`.  Listed in increasing
order the triangle has the edge in first, last or outer position.  In the chart at the middle of
the triangle the ribbon of the edge rises at this end if it comes from a triangle where `i, j, k`
is positive and descends if it is negative, and it goes to the side `edgeSide i j k`: to the right
for the edge of the first two vertices, to the left for that of the last two, upright for the
outer edge.

## Main definitions

* `FieldTheoryResults.RTDefect.edgeSide i j k`: that side.

## Main results

* `FieldTheoryResults.RTDefect.exists_sorted_triangle`: the ordered listing and the velocity of the edge.
* `FieldTheoryResults.RTDefect.edgeSide_mul`: two edges with the same kind of end at one triangle have
  opposite sides.
-/

open Set Filter Topology DefectTQFT.RTDefect TriangulationB
open scoped Manifold ContDiff

noncomputable section

namespace FieldTheoryResults.RTDefect

/-- The side to which the edge `i j` leaves the middle of its triangle with third vertex `k`. -/
def edgeSide {n : ℕ} (i j k : Fin n) : ℝ := if j < k then 1 else if k < i then -1 else 0

/-- A side is between `-1` and `1`. -/
theorem edgeSide_mem {n : ℕ} (i j k : Fin n) : edgeSide i j k ∈ Icc (-1 : ℝ) 1 := by
  rw [edgeSide]
  split_ifs <;> norm_num

variable {M : Type*} [TopologicalSpace M] {T : TriangulationB M}
  {a b c a' b' c' : Fin T.numVertices}

/-- Two listings of a triangle whose points agree after an affine change of the parameters. -/
theorem hasFDerivAt_comp_listing (ht : T.IsTriangle a b c) (ht' : T.IsTriangle a' b' c')
    (p : EuclideanSpace ℝ (Fin 2)) (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (hp : p + L !₂[1 / 3, 1 / 3] = !₂[1 / 3, 1 / 3])
    (he : ∀ q, T.trianglePoint a' b' c' q = T.trianglePoint a b c (p + L q)) :
    T.triangleMap a' b' c' !₂[1 / 3, 1 / 3] = T.triangleMap a b c !₂[1 / 3, 1 / 3] ∧
      ∀ (χ : M → EuclideanSpace ℝ (Fin 2))
        (G : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)),
        HasFDerivAt (χ ∘ T.triangleMap a b c) G !₂[1 / 3, 1 / 3] →
          HasFDerivAt (χ ∘ T.triangleMap a' b' c') (G.comp L) !₂[1 / 3, 1 / 3] := by
  have hn : cornerTriangle ∈ 𝓝 (!₂[1 / 3, 1 / 3] : EuclideanSpace ℝ (Fin 2)) :=
    cornerTriangle_mem_nhds (by norm_num) (by norm_num) (by norm_num)
  have hA : ContinuousAt (fun q => p + L q) !₂[1 / 3, 1 / 3] :=
    (continuous_const.add L.continuous).continuousAt
  have hev : T.triangleMap a' b' c' =ᶠ[𝓝 !₂[1 / 3, 1 / 3]]
      fun q => T.triangleMap a b c (p + L q) := by
    filter_upwards [hn, hA.preimage_mem_nhds (hp.symm ▸ hn)] with q hq hq'
    exact T.ext_coord fun l => by rw [coord_triangleMap ht' hq, coord_triangleMap ht hq', he]
  refine ⟨hev.eq_of_nhds.trans (by simp only [hp]), fun χ G hG => ?_⟩
  rw [← hp] at hG
  exact (HasFDerivAt.comp (f := fun x => p + L x) _ hG
    (L.hasFDerivAt.const_add p)).congr_of_eventuallyEq (hev.fun_comp χ)

variable [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
  {o : Manifold.Orientation (𝓡 2) M} {i j k i' j' k' : Fin T.numVertices}

/-- **The ordered listing of the triangle at an end of an edge**, and the velocity there of the
straight segment to the middle of the edge. -/
theorem exists_sorted_triangle (hT : T.IsOfClass (𝓡 2) 1) (hij : i < j) (ht : T.IsTriangle i j k)
    {ζ : ℤˣ} (h : HasSimplexSign T o ![i, j, k] ζ) :
    ∃ a b c σ, a < b ∧ b < c ∧ T.IsTriangle a b c ∧ HasSimplexSign T o ![a, b, c] σ ∧
      ({a, b, c} : Finset _) = {i, j, k} ∧
      T.triangleMap i j k !₂[1 / 3, 1 / 3] = T.triangleMap a b c !₂[1 / 3, 1 / 3] ∧
      ∀ χ : M → EuclideanSpace ℝ (Fin 2),
        HasFDerivAt (χ ∘ T.triangleMap a b c) (triangleFrame ((σ : ℤ) : ℝ)) !₂[1 / 3, 1 / 3] →
          ∃ D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
            HasFDerivAt (χ ∘ T.triangleMap i j k) D !₂[1 / 3, 1 / 3] ∧
            D !₂[1 / 3, -(2 / 3)] 0 = edgeSide i j k ∧
            0 < ((ζ : ℤ) : ℝ) * D !₂[1 / 3, -(2 / 3)] 1 := by
  have hsq : ((ζ : ℤ) : ℝ) * ((ζ : ℤ) : ℝ) = 1 := by
    rcases Int.units_eq_one_or ζ with rfl | rfl <;> simp
  have hperm : ∀ {s : Finset (Fin T.numVertices)}, s = {i, j, k} → s ∈ T.faces :=
    fun hs => hs ▸ ht.mem
  rcases lt_or_gt_of_ne ht.ne_bc with hjk | hkj
  · refine ⟨i, j, k, ζ, hij, hjk, ht, h, rfl, rfl, fun χ hχ => ⟨_, hχ, ?_, ?_⟩⟩
    · rw [(triangleFrame_apply _ _).1, edgeSide, if_pos hjk]
      norm_num
    · rw [(triangleFrame_apply _ _).2]
      norm_num
      nlinarith
  rcases lt_or_gt_of_ne ht.ne_ac with hik | hki
  · have hs : ({i, k, j} : Finset _) = {i, j, k} := by
      ext l
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    have ht' : T.IsTriangle i k j := ⟨ht.ne_ac, ht.ne_ab, ht.ne_bc.symm, hperm hs⟩
    let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (EuclideanSpace.proj (0 : Fin 2)).smulRight !₂[0, 1] +
        (EuclideanSpace.proj (1 : Fin 2)).smulRight !₂[1, 0]
    obtain ⟨h1, h2⟩ := hasFDerivAt_comp_listing ht' ht 0 L
      (PiLp.ext fun l => by fin_cases l <;> simp [L]) fun q => funext fun l => by
        simp [trianglePoint, triangleDir, L, Pi.single_apply]
        split_ifs <;> ring
    refine ⟨i, k, j, -ζ, hik, hkj, ht', h.swap, hs, h1,
      fun χ hχ => ⟨_, h2 χ _ hχ, ?_, ?_⟩⟩
    · rw [ContinuousLinearMap.comp_apply, (triangleFrame_apply _ _).1, edgeSide,
        if_neg hkj.not_gt, if_neg hik.not_gt]
      simp [L]
      ring
    · rw [ContinuousLinearMap.comp_apply, (triangleFrame_apply _ _).2]
      simp [L]
      nlinarith
  · have hs : ({k, i, j} : Finset _) = {i, j, k} := by
      ext l
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    have hs' : ({j, k, i} : Finset _) = {i, j, k} := by
      ext l
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    have ht' : T.IsTriangle k i j := ⟨ht.ne_ac.symm, ht.ne_bc.symm, ht.ne_ab, hperm hs⟩
    let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (EuclideanSpace.proj (0 : Fin 2)).smulRight !₂[-1, 1] +
        (EuclideanSpace.proj (1 : Fin 2)).smulRight !₂[-1, 0]
    obtain ⟨h1, h2⟩ := hasFDerivAt_comp_listing ht' ht !₂[1, 0] L
      (PiLp.ext fun l => by fin_cases l <;> norm_num [L]) fun q => funext fun l => by
        simp [trianglePoint, triangleDir, L, Pi.single_apply]
        split_ifs <;> ring
    have h' := (h.rotate hT ht).rotate hT ⟨ht.ne_bc, ht.ne_ab.symm, ht.ne_ac.symm, hperm hs'⟩
    refine ⟨k, i, j, ζ, hki, hij, ht', h', hs, h1, fun χ hχ => ⟨_, h2 χ _ hχ, ?_, ?_⟩⟩
    · rw [ContinuousLinearMap.comp_apply, (triangleFrame_apply _ _).1, edgeSide,
        if_neg (hki.trans hij).not_gt, if_pos hki]
      simp [L]
      ring
    · rw [ContinuousLinearMap.comp_apply, (triangleFrame_apply _ _).2]
      simp [L]
      nlinarith

/-- Two edges of one triangle that both begin or both end there have opposite sides. -/
theorem edgeSide_mul (hT : T.IsOfClass (𝓡 2) 1) (hij : i < j) (hij' : i' < j')
    (ht : T.IsTriangle i j k) (ht' : T.IsTriangle i' j' k')
    (hs : ({i, j, k} : Finset _) = {i', j', k'}) (hne : ¬(i = i' ∧ j = j')) {ζ : ℤˣ}
    (h : HasSimplexSign T o ![i, j, k] ζ) (h' : HasSimplexSign T o ![i', j', k'] ζ) :
    edgeSide i j k * edgeSide i' j' k' = -1 := by
  have hmem : ∀ l, l = i' ∨ l = j' ∨ l = k' → l = i ∨ l = j ∨ l = k := fun l hl => by
    have : l ∈ ({i, j, k} : Finset (Fin T.numVertices)) := hs ▸ by simpa using hl
    simpa using this
  have hclash : ¬HasSimplexSign T o ![i', j', k'] (-ζ) := fun h'' => by
    have := hasSimplexSign_inj hT ht' h' h''
    rcases Int.units_eq_one_or ζ with rfl | rfl <;> exact absurd this (by decide)
  have d1 := ht'.ne_ab
  have d2 := ht'.ne_ac
  have d3 := ht'.ne_bc
  rcases hmem i' (Or.inl rfl) with rfl | rfl | rfl <;>
    rcases hmem j' (Or.inr (Or.inl rfl)) with rfl | rfl | rfl <;>
    rcases hmem k' (Or.inr (Or.inr rfl)) with rfl | rfl | rfl <;>
    first
    | contradiction
    | exact absurd ⟨rfl, rfl⟩ hne
    | exact absurd hij hij'.not_gt
    | exact absurd (h.swap) hclash
    | exact absurd ((h.rotate hT ht).swap) hclash
    | exact absurd (((h.rotate hT ht).rotate hT
        ⟨ht.ne_bc, ht.ne_ab.symm, ht.ne_ac.symm, by
          convert ht.mem using 1
          ext
          simp only [Finset.mem_insert, Finset.mem_singleton]
          tauto⟩).swap) hclash
    | (simp only [edgeSide]; split_ifs <;> first | (norm_num; done) | (exfalso; order))

end FieldTheoryResults.RTDefect

end
