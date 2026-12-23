/-
The vertical bands over a simple multicurve in general position.
-/
import Canon.Lemmas.Export.Skein.DiagramCurves
import Canon.Lemmas.Skein.VerticalSystem.Basic
import Canon.Lemmas.Skein.Wall.StrandParam

/-!
# Vertical bands over simple multicurves

The curves of a simple multicurve in general position meet only at common ends of its arcs, and the
arcs leave such an end in different directions.  So heights for which the ends at every marked point
are more than the width of the bands apart make the vertical bands over the curves a tangle, and
there are heights with given values at the ends.

## Main definitions

* `Export.endHeights loop g`: heights with the values `g` at the ends of the arcs, constant near
  the ends.

## Main results

* `Export.IsDiagramCurves.eq_or_ends`: the curves meet only at their ends.
* `Export.IsDiagramCurves.isVerticalSystem`: vertical bands over the curves.
* `Export.IsDiagramCurves.exists_isVerticalSystem_endHeights`: given heights of the ends.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Export

open _root_.Skein _root_.Skein.HomotopicMulticurves

variable [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
  {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {M : Set S} {n : ℕ} {c : Fin n → MarkedCurve (𝓡∂ 2) S M}

/-- Heights with the values `g i b` at the ends of the arcs, constant on the outer thirds of the
arcs, and `0` on the loops. -/
def endHeights (loop : Fin n → Bool) (g : Fin n → Bool → ℝ) (i : Fin n) (t : ℝ) : ℝ :=
  if loop i then 0 else g i false + Real.smoothTransition (3 * t - 1) * (g i true - g i false)

section Heights

variable {loop : Fin n → Bool} {g : Fin n → Bool → ℝ} {i : Fin n}

omit [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)] in
/-- The heights are smooth. -/
theorem contDiff_endHeights : ContDiff ℝ ∞ (endHeights loop g i) := by
  unfold endHeights
  split_ifs
  · exact contDiff_const
  · exact contDiff_const.add
      ((Real.smoothTransition.contDiff.comp (by fun_prop)).mul contDiff_const)

omit [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)] in
/-- The heights near an end of an arc. -/
theorem endHeights_fromEnd (hi : loop i = false) (b : Bool) {τ : ℝ} (hτ : τ ≤ 1 / 3) :
    endHeights loop g i (KRel.fromEnd b τ) = g i b := by
  simp only [endHeights, hi, Bool.false_eq_true, if_false]
  cases b
  · rw [KRel.fromEnd_false, Real.smoothTransition.zero_of_nonpos (by linarith)]
    ring
  · rw [KRel.fromEnd_true, Real.smoothTransition.one_of_one_le (by linarith)]
    ring

omit [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)] in
/-- The heights at an end of an arc. -/
theorem endHeights_endParam (hi : loop i = false) (b : Bool) :
    endHeights loop g i (endParam b) = g i b := by
  rw [← KRel.fromEnd_zero]
  exact endHeights_fromEnd hi b (by norm_num)

end Heights

omit [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)] in
/-- The parameters of a curve are inner ones and ends. -/
theorem exists_eq_endParam {l : Bool} {t : ℝ} (ht : t ∈ MarkedCurve.domain l)
    (h : ¬(l = true ∨ t ∈ Ioo (0 : ℝ) 1)) : l = false ∧ ∃ b, t = endParam b := by
  push Not at h
  obtain rfl : l = false := by simpa using h.1
  refine ⟨rfl, ?_⟩
  rcases eq_endpoints_or_mem_Ioo_of_mem_Icc (show t ∈ Icc (0 : ℝ) 1 from ht) with rfl | rfl | h'
  exacts [⟨false, rfl⟩, ⟨true, rfl⟩, absurd h' h.2]

omit [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)] in
/-- A property of both ends of an arc. -/
theorem forall_mem_ends {P : ℝ → Prop} : (∀ t ∈ ({0, 1} : Set ℝ), P t) ↔ ∀ b, P (endParam b) := by
  simp [endParam]

/-- The ends of an arc are marked. -/
theorem apply_endParam_mem (c : MarkedCurve (𝓡∂ 2) S M) (hl : c.loop = false) (b : Bool) :
    c.toFun (endParam b) ∈ M := by
  cases b
  exacts [(c.2.2.2.2.2.1 hl).1, (c.2.2.2.2.2.1 hl).2]

namespace IsDiagramCurves

variable (hc : IsDiagramCurves c)

include hc

/-- The curves of a multicurve in general position are loops and arcs for vertical bands. -/
theorem isCurveSet : IsCurveSet (𝓡∂ 2) M (fun i => (c i).loop) fun i => (c i).toFun where
  contMDiffOn i := (c i).2.2.2.1
  immersed i := (c i).2.2.2.2.1
  periodic i := (c i).2.1
  interior := hc.interior
  ends_mem i := (c i).2.2.2.2.2.1

/-- **The curves meet only at common ends of the arcs.** -/
theorem eq_or_ends {i j : Fin n} {s t : ℝ} (hs : s ∈ MarkedCurve.domain (c i).loop)
    (ht : t ∈ MarkedCurve.domain (c j).loop) (e : (c i).toFun s = (c j).toFun t) :
    (i = j ∧ (s = t ∨ (c i).loop = true ∧ ∃ k : ℤ, t = s + k)) ∨
      (c i).loop = false ∧ (c j).loop = false ∧ ∃ b b', s = endParam b ∧ t = endParam b' := by
  by_cases hs' : (c i).loop = true ∨ s ∈ Ioo (0 : ℝ) 1 <;>
    by_cases ht' : (c j).loop = true ∨ t ∈ Ioo (0 : ℝ) 1
  · obtain ⟨rfl, k, rfl⟩ := hc.eq_and_period hs' ht' e
    refine Or.inl ⟨rfl, ?_⟩
    by_cases hl : (c i).loop = true
    · exact Or.inr ⟨hl, k, rfl⟩
    · have h1 := hs'.resolve_left hl
      have h2 := ht'.resolve_left hl
      have h3 : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [h1.1, h2.2]
      have h4 : ((-1 : ℤ) : ℝ) < k := by push_cast; linarith [h1.2, h2.1]
      rw [Int.cast_lt] at h3 h4
      left
      rw [show k = 0 by omega, Int.cast_zero, add_zero]
  · obtain ⟨hl, b, rfl⟩ := exists_eq_endParam ht ht'
    exact absurd (show (c i).toFun s ∈ M from e ▸ apply_endParam_mem (c j) hl b)
      ((c i).2.2.2.2.2.2 s hs')
  · obtain ⟨hl, b, rfl⟩ := exists_eq_endParam hs hs'
    exact absurd (show (c j).toFun t ∈ M from e ▸ apply_endParam_mem (c i) hl b)
      ((c j).2.2.2.2.2.2 t ht')
  · obtain ⟨hl, b, rfl⟩ := exists_eq_endParam hs hs'
    obtain ⟨hl', b', rfl⟩ := exists_eq_endParam ht ht'
    exact Or.inr ⟨hl, hl', b, b', rfl, rfl⟩

/-- Different ends at one marked point leave it along different rays. -/
theorem not_sameRay {i j : Fin n} {b b' : Bool} (hi : (c i).loop = false) (hj : (c j).loop = false)
    (e : (c i).toFun (endParam b) = (c j).toFun (endParam b')) (hne : (i, b) ≠ (j, b')) :
    ¬SameRay ℝ ((c i).outward (endParam b)) ((c j).outward (endParam b')) := by
  classical
  have hmem : ∀ {l : Bool} (d : Bool), l = false → endParam d ∈ MarkedCurve.params l := by
    rintro _ d rfl
    cases d <;> simp [MarkedCurve.params, endParam]
  obtain ⟨x, y, hx, hy, hxy⟩ := exists_members (c := c) i j
  have h := (hc.simple.1 ((c i).toFun (endParam b))).1 (x, endParam b)
    ⟨by rw [show x.1 = c i from hx]; exact hmem b hi, by rw [show x.1 = c i from hx]⟩
    (y, endParam b') ⟨by rw [show y.1 = c j from hy]; exact hmem b' hj,
      by rw [show y.1 = c j from hy]; exact e.symm⟩ fun h => hne ?_
  · have h' := h.1 (apply_endParam_mem (c i) hi b)
    rwa [show x.1 = c i from hx, show y.1 = c j from hy] at h'
  · exact Prod.ext (hxy (congrArg Prod.fst h)) (endParam_injective (congrArg Prod.snd h))

/-- The arcs leave the boundary upwards. -/
theorem outward_pos (hb : M ⊆ (𝓡∂ 2).boundary S) {i : Fin n} (hi : (c i).loop = false) (b : Bool) :
    0 < ((c i).outward (endParam b) : EuclideanSpace ℝ (Fin 2)) 0 :=
  (BoundaryPush.zero_le_outward_apply_zero hi (endParam_mem b)
    (hb (apply_endParam_mem (c i) hi b))).lt_of_ne
      (hc.transverse i hi _ (endParam_mem b)).symm

/-- Different ends at one marked point have different slopes. -/
theorem slope_ne (hb : M ⊆ (𝓡∂ 2).boundary S) {i j : Fin n} {b b' : Bool}
    (hi : (c i).loop = false) (hj : (c j).loop = false)
    (e : (c i).toFun (endParam b) = (c j).toFun (endParam b')) (hne : (i, b) ≠ (j, b')) :
    ((c i).outward (endParam b) : EuclideanSpace ℝ (Fin 2)) 1 /
        ((c i).outward (endParam b) : EuclideanSpace ℝ (Fin 2)) 0 ≠
      ((c j).outward (endParam b') : EuclideanSpace ℝ (Fin 2)) 1 /
        ((c j).outward (endParam b') : EuclideanSpace ℝ (Fin 2)) 0 := by
  have h1 := hc.outward_pos hb hi b
  have h2 := hc.outward_pos hb hj b'
  intro h
  refine hc.not_sameRay hi hj e hne (Or.inr (Or.inr ⟨_, _, h2, h1, ?_⟩))
  rw [div_eq_div_iff h1.ne' h2.ne'] at h
  ext k
  fin_cases k
  · exact mul_comm _ _
  · show _ * _ = _ * _
    exact (mul_comm _ _).trans (h.trans (mul_comm _ _))

/-- **Heights for vertical bands over a simple multicurve**: those for which different ends at one
marked point are more than the width of the bands apart. -/
theorem isVerticalSystem {η : Fin n → ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hη : ∀ i, ContDiffOn ℝ ∞ (η i) (MarkedCurve.domain (c i).loop))
    (hp : ∀ i, (c i).loop = true → Function.Periodic (η i) 1)
    (hgap : ∀ i j b b', (c i).loop = false → (c j).loop = false → (i, b) ≠ (j, b') →
      (c i).toFun (endParam b) = (c j).toFun (endParam b') →
      2 * r < |η i (endParam b) - η j (endParam b')|) :
    IsVerticalSystem (𝓡∂ 2) M (fun i => (c i).loop) (fun i => (c i).toFun) η r where
  toIsCurveSet := hc.isCurveSet
  width_pos := hr
  contDiffOn := hη
  periodic_height := hp
  gap i j s hs t ht e := by
    rcases hc.eq_or_ends hs ht e with h | ⟨hi, hj, b, b', rfl, rfl⟩
    · exact Or.inl h
    · by_cases hne : (i, b) = (j, b')
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hne
        exact Or.inl ⟨rfl, Or.inl rfl⟩
      · exact Or.inr (hgap i j b b' hi hj hne e)

/-- **Given heights of the ends**: if different ends at one marked point get different heights, thin
bands over the curves have these heights at their ends. -/
theorem exists_isVerticalSystem_endHeights {g : Fin n → Bool → ℝ}
    (hg : ∀ i j b b', (c i).loop = false → (c j).loop = false → (i, b) ≠ (j, b') →
      (c i).toFun (endParam b) = (c j).toFun (endParam b') → g i b ≠ g j b') :
    ∃ r, IsVerticalSystem (𝓡∂ 2) M (fun i => (c i).loop) (fun i => (c i).toFun)
      (endHeights (fun i => (c i).loop) g) r := by
  have h : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i j b b', (c i).loop = false → (c j).loop = false →
      (i, b) ≠ (j, b') → (c i).toFun (endParam b) = (c j).toFun (endParam b') →
      2 * r < |g i b - g j b'| := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => eventually_all.2 fun b =>
      eventually_all.2 fun b' => ?_
    by_cases h : (c i).loop = false ∧ (c j).loop = false ∧ (i, b) ≠ (j, b') ∧
        (c i).toFun (endParam b) = (c j).toFun (endParam b')
    · have h0 := abs_pos.2 (sub_ne_zero.2 (hg i j b b' h.1 h.2.1 h.2.2.1 h.2.2.2))
      filter_upwards [Ioo_mem_nhdsGT (half_pos h0)] with r hr _ _ _ _
      linarith [hr.2]
    · exact Eventually.of_forall fun r h1 h2 h3 h4 => absurd ⟨h1, h2, h3, h4⟩ h
  obtain ⟨r, hr, hr0⟩ := (h.and self_mem_nhdsWithin).exists
  refine ⟨r, hc.isVerticalSystem hr0 (fun i => contDiff_endHeights.contDiffOn) (fun i hi t => ?_)
    fun i j b b' hi hj hne e => ?_⟩
  · simp [endHeights, hi]
  · rw [endHeights_endParam hi, endHeights_endParam hj]
    exact hr i j b b' hi hj hne e

end IsDiagramCurves

end Export
