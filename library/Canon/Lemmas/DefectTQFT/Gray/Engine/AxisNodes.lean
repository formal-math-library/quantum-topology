/-
Axis maps through prescribed nodes.
-/
import Canon.Lemmas.DefectTQFT.Gray.Engine.Fill
import Canon.Lemmas.DefectTQFT.Gray.Grid.Collapse

/-!
# Axis maps through prescribed nodes

On each axis an increasing piecewise affine bijection of the line takes prescribed nodes to
prescribed nodes, affinely between neighbours. An axis box that fixes the two corners of the cube
turns a symmetry of the sphere into another one.

## Main results

* `DefectTQFT.exists_axisThrough`, `DefectTQFT.IsSphereSymmetry.comp_axisBox`.
-/

open Set

noncomputable section

namespace DefectTQFT

/-- An increasing piecewise affine bijection of the line through prescribed nodes, affine between
neighbouring ones. -/
theorem exists_axisThrough (N : ℕ) (c c' : ℕ → ℝ) (hc : ∀ j < N, c j < c (j + 1))
    (hc' : ∀ j < N, c' j < c' (j + 1)) :
    ∃ g : ℝ → ℝ, IsPiecewiseAffine g ∧ StrictMono g ∧ Function.Surjective g ∧
      (∀ j ≤ N, g (c j) = c' j) ∧
      ∀ j < N, ∀ x ∈ Icc (c j) (c (j + 1)),
        g x = c' j + (c' (j + 1) - c' j) / (c (j + 1) - c j) * (x - c j) := by
  set m := min (c 0) (c' 0) - 1 with hm
  set M := max (c N) (c' N) + 1 with hM
  set ext : (ℕ → ℝ) → ℕ → ℝ := fun d j =>
    if j = 0 then m else if j ≤ N + 1 then d (j - 1) else M with hext
  have inc : ∀ {d : ℕ → ℝ}, (∀ j < N, d j < d (j + 1)) → m < d 0 → d N < M →
      ∀ j < N + 2, ext d j < ext d (j + 1) := by
    intro d hd h₀ h₁ j hj
    rcases Nat.eq_zero_or_pos j with rfl | hj₀
    · simpa [hext] using h₀
    rcases (Nat.le_of_lt_succ hj).eq_or_lt with rfl | hlt
    · simpa [hext] using h₁
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      simpa [hext, show i ≤ N by omega, show i + 1 ≤ N by omega] using hd i (by omega)
  have hN := node_mono hc (Nat.zero_le N) le_rfl
  have hN' := node_mono hc' (Nat.zero_le N) le_rfl
  have i₁ := inc hc (by simp only [hm]; linarith [min_le_left (c 0) (c' 0)])
    (by simp only [hM]; linarith [le_max_left (c N) (c' N)])
  have i₂ := inc hc' (by simp only [hm]; linarith [min_le_right (c 0) (c' 0)])
    (by simp only [hM]; linarith [le_max_right (c N) (c' N)])
  have e₀ : ext c' 0 = ext c 0 := rfl
  have eN : ext c' (N + 2) = ext c (N + 2) := by simp [hext]
  have pick : ∀ (d : ℕ → ℝ), ∀ j ≤ N, ext d (j + 1) = d j := fun d j hj => by simp [hext, hj]
  refine ⟨nodeMap (N + 2) (ext c) (ext c'), isPiecewiseAffine_nodeMap _ _ _,
    strictMono_nodeMap i₁ i₂, fun y => ⟨nodeMap (N + 2) (ext c') (ext c) y,
      nodeMap_nodeMap i₂ i₁ e₀.symm eN.symm y⟩, fun j hj => ?_, fun j hj x hx => ?_⟩
  · rw [← pick c j hj, ← pick c' j hj]
    exact nodeMap_node i₁ e₀ eN (by omega)
  · rw [nodeMap_segment i₁ e₀ (i := j + 1) (by omega) (by rw [pick c j hj.le]; exact hx.1)
      (by rw [pick c (j + 1) hj]; exact hx.2), pick c j hj.le, pick c' j hj.le, pick c (j + 1) hj,
      pick c' (j + 1) hj]

/-- An axis box that fixes both corners keeps the cube and its faces. -/
theorem IsAxisBox.isCubeMap {S : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)} (hS : IsAxisBox S) (h₀ : S 0 = 0)
    (h₁ : S 1 = 1) : IsCubeMap S ∧ IsCubeMap S.symm := by
  obtain ⟨g, hm, hg⟩ := hS.exists_axes
  have g₀ : ∀ i, g i 0 = 0 := fun i => by simpa [hg] using congrFun h₀ i
  have g₁ : ∀ i, g i 1 = 1 := fun i => by simpa [hg] using congrFun h₁ i
  have inv : ∀ q i, g i (S.symm q i) = q i := fun q i => by rw [← hg, S.apply_symm_apply]
  refine ⟨⟨fun q hq => ⟨fun i => ?_, fun i => ?_⟩, fun q _ i hi => ?_, fun q _ i hi => ?_⟩,
    ⟨fun q hq => ⟨fun i => ?_, fun i => ?_⟩, fun q _ i hi => ?_, fun q _ i hi => ?_⟩⟩
  · rw [hg]; exact (g₀ i).ge.trans ((hm i).monotone (hq.1 i))
  · rw [hg]; exact ((hm i).monotone (hq.2 i)).trans (g₁ i).le
  · rw [hg, hi, g₀]
  · rw [hg, hi, g₁]
  · exact (hm i).le_iff_le.1 ((g₀ i).trans_le ((hq.1 i).trans (inv q i).ge))
  · exact (hm i).le_iff_le.1 (((inv q i).trans_le (hq.2 i)).trans (g₁ i).ge)
  · exact (hm i).injective ((inv q i).trans (hi.trans (g₀ i).symm))
  · exact (hm i).injective ((inv q i).trans (hi.trans (g₁ i).symm))

/-- An axis box that fixes both corners, after a symmetry of the sphere, is a symmetry. -/
theorem IsSphereSymmetry.comp_axisBox {e e' : (Fin 3 → ℝ) → Fin 3 → ℝ}
    (he : IsSphereSymmetry e e') {S : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)} (hS : IsAxisBox S)
    (h₀ : S 0 = 0) (h₁ : S 1 = 1) :
    IsSphereSymmetry (fun p => S (e p)) fun p => e' (S.symm p) := by
  obtain ⟨g, hm, hg⟩ := hS.exists_axes
  obtain ⟨hc, hc'⟩ := hS.isCubeMap h₀ h₁
  have keep : ∀ {t : (Fin 3 → ℝ) → Fin 3 → ℝ}, IsCubeMap t → ∀ r : Fin 3 × Bool,
      MapsTo t (cubeFacet r) (cubeFacet r) := by
    rintro t ht ⟨i, c⟩ q ⟨hq, hi⟩
    refine ⟨ht.mapsTo hq, ?_⟩
    cases c
    · exact ht.face_zero q hq i hi
    · exact ht.face_one q hq i hi
  refine ⟨fun π => ?_, fun k q hq q' hq' hj j hj0 => ?_⟩
  · have hP := he.facetPair π
    refine ⟨(hS.isPiecewiseAffine.piecewiseAffineOn univ).comp hP.pa_map fun q _ => mem_univ _,
      hP.pa_inv.comp (hS.isPiecewiseAffine_symm.piecewiseAffineOn _) (keep hc' π),
      fun r q hq => keep hc r (hP.map_mem r hq),
      fun r q hq => hP.inv_mem r ⟨keep hc' π hq.1, keep hc' r hq.2⟩,
      fun q hq => ?_, fun q hq => ?_⟩
    · show e' (S.symm (S (e q))) = q
      rw [S.symm_apply_apply, hP.inv_map q hq]
    · show S (e (e' (S.symm q))) = q
      rw [hP.map_inv _ (keep hc' π hq), S.apply_symm_apply]
  · show S (e q') j = S (e q) j
    rw [hg, hg, he.lines k q hq q' hq' hj j hj0]

end DefectTQFT

end
