/-
The flat disc cut along its horizontal diameter.
-/
import Canon.Lemmas.DefectTQFT.FRS.FlatSheets

/-!
# Two discs from one

The disc cut along the diameter `y = 0` and closed by two half-discs is two discs: the maps of
the disc without the diameter and of the two caps into two discs, and their properties.

## Main definitions

* `DefectTQFT.FlatDisc.discRest`: the disc without diameter as part of the two discs.
* `DefectTQFT.FlatDisc.discCapMap b`: the cap `b` in the disc `b`.
-/

open scoped Manifold ContDiff Topology
open BordismB Set Filter
open DefectTQFT.FRS DefectTQFT.RoundSphere

noncomputable section

namespace DefectTQFT.FlatDisc

theorem contMDiff_discComp (a : Bool) : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (discComp a) := by
  cases a
  · exact ContMDiff.inr
  · exact ContMDiff.inl

theorem preservesAt_discComp (a : Bool) (x : Carrier) :
    planarDisc.orientation.PreservesAt discsOrientation (discComp a) x := by
  cases a
  · exact Manifold.Orientation.preserves_inr planarDisc.orientation planarDisc.orientation x
  · exact Manifold.Orientation.preserves_inl planarDisc.orientation planarDisc.orientation x

theorem mfderiv_discComp (a : Bool) (x : Carrier) (v : EuclideanSpace ℝ (Fin 2)) :
    (mfderiv (𝓡∂ 2) (𝓡∂ 2) (discComp a) x v : EuclideanSpace ℝ (Fin 2)) = v := by
  cases a
  · refine (DFunLike.congr_fun (Manifold.mfderiv_inr_comp (M := Carrier) (I := 𝓡∂ 2)
      (I₂ := 𝓡∂ 2) id x) v).trans ?_
    rw [mfderiv_id]
    rfl
  · refine (DFunLike.congr_fun (Manifold.mfderiv_inl_comp (M' := Carrier) (I := 𝓡∂ 2)
      (I₂ := 𝓡∂ 2) id x) v).trans ?_
    rw [mfderiv_id]
    rfl

/-- The lower half of the disc in the first, the upper half in the second disc. -/
def discRest (x : Carrier) : Carrier ⊕ Carrier :=
  if (flatCoord x).2 < 0 then Sum.inl x else Sum.inr x

/-- The cap `b` of the plane in the disc `b`. -/
def discCapMap (b : Bool) (p : ℝ × ℝ) : Carrier ⊕ Carrier :=
  discComp b (flatPt p)

theorem discRest_eq {x : Carrier} (hx : (flatCoord x).2 ≠ 0) :
    ∃ b, heightSign b * (flatCoord x).2 < 0 ∧ discRest x = discComp b x ∧
      discRest =ᶠ[𝓝 x] discComp b := by
  have hc : Continuous fun y => (flatCoord y).2 :=
    continuous_snd.comp contMDiff_flatCoord.continuous
  rcases lt_or_gt_of_ne hx with h | h
  · refine ⟨true, by simpa [heightSign] using h, if_pos h, ?_⟩
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds h)] with y hy
    exact if_pos hy
  · refine ⟨false, by simpa [heightSign] using h, if_neg h.not_gt, ?_⟩
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds h)] with y hy
    exact if_neg (not_lt.2 hy.le)

theorem contMDiffAt_discRest {x : Carrier} (hx : (flatCoord x).2 ≠ 0) :
    ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ discRest x := by
  obtain ⟨b, -, -, he⟩ := discRest_eq hx
  exact (contMDiff_discComp b x).congr_of_eventuallyEq he

theorem mfderiv_discRest {x : Carrier} (hx : (flatCoord x).2 ≠ 0)
    (v : EuclideanSpace ℝ (Fin 2)) :
    (mfderiv (𝓡∂ 2) (𝓡∂ 2) discRest x v : EuclideanSpace ℝ (Fin 2)) = v := by
  obtain ⟨b, -, -, he⟩ := discRest_eq hx
  rw [he.mfderiv_eq]
  exact mfderiv_discComp b x v

theorem preservesAt_discRest {x : Carrier} (hx : (flatCoord x).2 ≠ 0) :
    planarDisc.orientation.PreservesAt discsOrientation discRest x := by
  obtain ⟨b, -, hb, he⟩ := discRest_eq hx
  obtain ⟨L, hL, ho⟩ := preservesAt_discComp b x
  refine ⟨L, fun v => ?_, ?_⟩
  · rw [he.mfderiv_eq]
    exact hL v
  · refine ho.trans ?_
    rw [hb]

theorem discRest_mem_boundary_iff {x : Carrier} (hx : (flatCoord x).2 ≠ 0) :
    discRest x ∈ (𝓡∂ 2).boundary (Carrier ⊕ Carrier) ↔ x ∈ (𝓡∂ 2).boundary Carrier := by
  obtain ⟨b, -, hb, -⟩ := discRest_eq hx
  rw [hb]
  exact discComp_mem_boundary_iff b x

theorem discRest_injOn {x y : Carrier} (hx : (flatCoord x).2 ≠ 0) (hy : (flatCoord y).2 ≠ 0)
    (h : discRest x = discRest y) : x = y := by
  obtain ⟨a, -, ha, -⟩ := discRest_eq hx
  obtain ⟨a', -, ha', -⟩ := discRest_eq hy
  rw [ha, ha'] at h
  exact (discComp_injective h).2

theorem flatPt_injOn {p q : ℝ × ℝ} (hp : p ∈ disc) (hq : q ∈ disc) (h : flatPt p = flatPt q) :
    p = q := by
  rw [← flatCoord_flatPt hp, h, flatCoord_flatPt hq]

theorem discCapMap_injective {b c : Bool} {p q : ℝ × ℝ} (hp : p ∈ disc) (hq : q ∈ disc)
    (h : discCapMap b p = discCapMap c q) : b = c ∧ p = q :=
  ⟨(discComp_injective h).1, flatPt_injOn hp hq (discComp_injective h).2⟩

theorem discRest_eq_discCapMap_iff {x : Carrier} (hx : (flatCoord x).2 ≠ 0) {b : Bool}
    {p : ℝ × ℝ} (hp : p ∈ disc) :
    discRest x = discCapMap b p ↔ heightSign b * p.2 < 0 ∧ x = flatPt p := by
  obtain ⟨b', hb', he, -⟩ := discRest_eq hx
  rw [he, discCapMap]
  constructor
  · intro h
    obtain ⟨rfl, rfl⟩ := discComp_injective h
    rw [flatCoord_flatPt hp] at hb'
    exact ⟨hb', rfl⟩
  · rintro ⟨h, rfl⟩
    rw [flatCoord_flatPt hp] at hb'
    have : b' = b := by
      cases b <;> cases b' <;> simp [heightSign] at h hb' ⊢ <;> linarith
    rw [this]

theorem cover_discs (y : Carrier ⊕ Carrier) :
    (∃ x : Carrier, (flatCoord x).2 ≠ 0 ∧ discRest x = y) ∨
      ∃ b p, p ∈ disc ∧ 0 ≤ heightSign b * p.2 ∧ discCapMap b p = y := by
  obtain ⟨b, x, rfl⟩ := exists_discComp y
  rcases le_or_gt 0 (heightSign b * (flatCoord x).2) with h0 | h0
  · exact Or.inr ⟨b, flatCoord x, flatCoord_mem x, h0, by rw [discCapMap, flatPt_flatCoord]⟩
  · have hx : (flatCoord x).2 ≠ 0 := fun e => by simp [e] at h0
    refine Or.inl ⟨x, hx, ?_⟩
    obtain ⟨b', hb', he, -⟩ := discRest_eq hx
    have : b' = b := by
      cases b <;> cases b' <;> simp [heightSign] at h0 hb' ⊢ <;> linarith
    rw [he, this]

theorem contMDiffOn_discCapMap (b : Bool) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (discCapMap b) disc :=
  (contMDiff_discComp b).comp_contMDiffOn contMDiffOn_flatPt

/-- The cap keeps the differential of the inverse of the coordinates. -/
theorem mfderivWithin_discCapMap (b : Bool) {p : ℝ × ℝ} (hp : p ∈ disc) {O : Set (ℝ × ℝ)}
    (hO : IsOpen O) (hpO : p ∈ O) (v : ℝ × ℝ) :
    (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (discCapMap b) (disc ∩ O) p v :
        EuclideanSpace ℝ (Fin 2)) =
      mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) flatPt (disc ∩ O) p v := by
  have hd : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) flatPt (disc ∩ O) p :=
    ((contMDiffOn_flatPt p hp).mono inter_subset_left).mdifferentiableWithinAt (by simp)
  refine (DFunLike.congr_fun (mfderiv_comp_mfderivWithin p
    ((contMDiff_discComp b).mdifferentiable (by simp) _) hd
    (uniqueMDiffWithinAt_disc hp hO hpO)) v).trans ?_
  exact mfderiv_discComp b _ _

theorem isPositivePair_discCapMap (b : Bool) {p : ℝ × ℝ} (hp : p ∈ disc) {O : Set (ℝ × ℝ)}
    (hO : IsOpen O) (hpO : p ∈ O) {v w : ℝ × ℝ} (h : v.1 * w.2 - v.2 * w.1 < 0) :
    IsPositivePair discsOrientation (discCapMap b p)
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (discCapMap b) (disc ∩ O) p v)
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (discCapMap b) (disc ∩ O) p w) := by
  have := (isPositivePair_discComp_iff b).2 (isPositivePair_flatPt hp hO hpO h)
  rwa [← mfderivWithin_discCapMap b hp hO hpO, ← mfderivWithin_discCapMap b hp hO hpO] at this

theorem flatPt_mem_boundary_iff {p : ℝ × ℝ} (hp : p ∈ disc) :
    flatPt p ∈ (𝓡∂ 2).boundary Carrier ↔ p.1 ^ 2 + p.2 ^ 2 = 1 := by
  rw [mem_boundary_iff, flatCoord_flatPt hp]

theorem discCapMap_mem_boundary_iff (b : Bool) {p : ℝ × ℝ} (hp : p ∈ disc) :
    discCapMap b p ∈ (𝓡∂ 2).boundary (Carrier ⊕ Carrier) ↔ p.1 ^ 2 + p.2 ^ 2 = 1 := by
  rw [discCapMap, discComp_mem_boundary_iff, flatPt_mem_boundary_iff hp]

theorem discRest_end (b : Bool) :
    discRest (rimPath (endAngle b)) = discComp (!b) (rimPath (endAngle b)) := by
  have e : (flatCoord (rimPath (endAngle b))).2 = heightSign b := by rw [flatCoord_end]
  cases b <;> simp [discRest, e, heightSign, discComp]

end DefectTQFT.FlatDisc

end
