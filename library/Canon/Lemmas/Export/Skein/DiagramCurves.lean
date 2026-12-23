/-
Simple multicurves in general position.
-/
import Canon.Lemmas.Export.Skein.BoundaryPush.Ends
import Canon.Skein.SimpleMulticurveClass
import Canon.Skein.VerticalBand

/-!
# Simple multicurves in general position

The curves of a simple multicurve are those of a diagram when its arcs leave the boundary
transversely and all points but the ends of the arcs lie in the interior of the surface.

## Main definitions and results

* `Export.IsDiagramCurves`: such curves.
* `Export.IsDiagramCurves.eq_and_period`: they have no crossing.
* `Export.IsDiagramCurves.eqOn_height`: vertical bands over them determine their heights.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Export

open _root_.Skein _root_.Skein.HomotopicMulticurves

variable [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {M : Set S}

/-- What is asked of curves so that they are the curves of a diagram. -/
structure IsDiagramCurves {n : ℕ} (c : Fin n → MarkedCurve (𝓡∂ 2) S M) : Prop where
  simple : IsSimpleMulticurve (Finset.univ.val.map c)
  transverse : ∀ i, (c i).loop = false → ∀ t ∈ ({0, 1} : Set ℝ),
    ((c i).outward t : EuclideanSpace ℝ (Fin 2)) 0 ≠ 0
  interior : ∀ i t, ((c i).loop = true ∨ t ∈ Ioo (0 : ℝ) 1) →
    (𝓡∂ 2).IsInteriorPoint ((c i).toFun t)

namespace IsDiagramCurves

variable {n : ℕ} {c : Fin n → MarkedCurve (𝓡∂ 2) S M} (hc : IsDiagramCurves c)

open Classical in
/-- Two of the curves are two members of the multicurve. -/
lemma exists_members (i j : Fin n) :
    ∃ x y : Multiset.ToType (Finset.univ.val.map c),
      x.1 = c i ∧ y.1 = c j ∧ (x = y → i = j) := by
  have hmem : ∀ k, 0 < (Finset.univ.val.map c).count (c k) := fun k =>
    Multiset.count_pos.2 (Multiset.mem_map_of_mem c (Finset.mem_univ_val k))
  by_cases h : c i = c j
  · by_cases hij : i = j
    · exact ⟨Multiset.mkToType _ (c i) ⟨0, hmem i⟩, Multiset.mkToType _ (c i) ⟨0, hmem i⟩, rfl,
        by simp [h], fun _ => hij⟩
    · have h2 : 1 < (Finset.univ.val.map c).count (c i) := by
        rw [Multiset.count_map, ← Finset.filter_val, ← Finset.card_def]
        exact Finset.one_lt_card.2 ⟨i, by simp, j, by simp [h], hij⟩
      refine ⟨Multiset.mkToType _ (c i) ⟨0, hmem i⟩, Multiset.mkToType _ (c i) ⟨1, h2⟩, rfl,
        by simp [h], fun e => ?_⟩
      exact absurd (eq_of_heq (Sigma.mk.inj_iff.1 e).2) (by simp)
  · exact ⟨Multiset.mkToType _ (c i) ⟨0, hmem i⟩, Multiset.mkToType _ (c j) ⟨0, hmem j⟩, rfl, rfl,
      fun e => absurd (congrArg Sigma.fst e) h⟩

include hc in
/-- The curves have no crossing. -/
lemma eq_and_period {i j : Fin n} {s t : ℝ}
    (hs : (c i).loop = true ∨ s ∈ Ioo (0 : ℝ) 1) (ht : (c j).loop = true ∨ t ∈ Ioo (0 : ℝ) 1)
    (e : (c i).toFun s = (c j).toFun t) : i = j ∧ ∃ k : ℤ, t = s + k := by
  have hM : (c i).toFun s ∉ M := (c i).2.2.2.2.2.2 s hs
  let p : Fin n → ℝ → ℝ := fun k u => bif (c k).loop then Int.fract u else u
  have hp : ∀ (k : Fin n) u, ((c k).loop = true ∨ u ∈ Ioo (0 : ℝ) 1) →
      p k u ∈ MarkedCurve.params (c k).loop ∧ (c k).toFun (p k u) = (c k).toFun u := by
    intro k u hu
    cases hl : (c k).loop
    · have hu' : u ∈ Ioo (0 : ℝ) 1 := hu.resolve_left (by simp [hl])
      simp [p, hl, MarkedCurve.params, hu'.1.le, hu'.2.le]
    · refine ⟨by simp [p, hl, MarkedCurve.params, Int.fract_nonneg, Int.fract_lt_one], ?_⟩
      simp only [p, hl, cond_true, Int.fract]
      have h := ((c k).2.1 hl).sub_int_mul_eq ⌊u⌋ (x := u)
      rw [mul_one] at h
      exact h
  obtain ⟨x, y, hx, hy, hxy⟩ := exists_members (c := c) i j
  have h := hc.simple.2.1 _ hM
    (show ((x, p i s) : _ × ℝ) ∈ multicurveStrands _ _ from
      ⟨by rw [show x.1 = c i from hx]; exact (hp i s hs).1,
        by rw [show x.1 = c i from hx]; exact (hp i s hs).2⟩)
    (show ((y, p j t) : _ × ℝ) ∈ multicurveStrands _ _ from
      ⟨by rw [show y.1 = c j from hy]; exact (hp j t ht).1,
        by rw [show y.1 = c j from hy]; exact (hp j t ht).2.trans e.symm⟩)
  obtain rfl := hxy (congrArg Prod.fst h)
  refine ⟨rfl, ?_⟩
  have h2 : p i s = p i t := congrArg Prod.snd h
  cases hl : (c i).loop
  · exact ⟨0, by simpa [p, hl] using h2.symm⟩
  · simp only [p, hl, cond_true] at h2
    obtain ⟨z, hz⟩ := Int.fract_eq_fract.1 h2.symm
    exact ⟨z, by linarith⟩

end IsDiagramCurves

variable {n : ℕ}

/-- A band system over the curves within another one, at other heights and of another width. -/
theorem IsDiagramCurves.abs_sub_add_le {c : Fin n → MarkedCurve (𝓡∂ 2) S M} (hc : IsDiagramCurves c)
    {η η' : Fin n → ℝ → ℝ} {r r' : ℝ} (hr' : 0 < r')
    (hη' : ∀ i, (c i).loop = true → Function.Periodic (η' i) 1)
    (h : (⋃ i, verticalBand (c i).toFun (η i) r '' (MarkedCurve.domain (c i).loop ×ˢ Icc (-1) 1)) ⊆
      ⋃ i, verticalBand (c i).toFun (η' i) r' '' (MarkedCurve.domain (c i).loop ×ˢ Icc (-1) 1))
    {i : Fin n} {t : ℝ} (ht : (c i).loop = true ∨ t ∈ Ioo (0 : ℝ) 1) :
    |η i t - η' i t| + r ≤ r' := by
  have htd : t ∈ MarkedCurve.domain (c i).loop := by
    cases hl : (c i).loop
    · obtain ht' := ht.resolve_left (by simp [hl])
      simp [MarkedCurve.domain, ht'.1.le, ht'.2.le]
    · simp [MarkedCurve.domain]
  have key : ∀ u ∈ Icc (-1 : ℝ) 1, |η i t + r * u - η' i t| ≤ r' := fun u hu => by
    obtain ⟨j, ⟨t', s⟩, ⟨ht', hs⟩, e⟩ := mem_iUnion.1 (h (mem_iUnion.2 ⟨i, (t, u), ⟨htd, hu⟩, rfl⟩))
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    dsimp only at e1 e2 ht' hs
    have hM : (c j).toFun t' ∉ M := e1 ▸ (c i).2.2.2.2.2.2 t ht
    have ht₂ : (c j).loop = true ∨ t' ∈ Ioo (0 : ℝ) 1 := by
      refine or_iff_not_imp_left.2 fun hl => ?_
      rw [Bool.not_eq_true] at hl
      rw [hl] at ht'
      have hI : t' ∈ Icc (0 : ℝ) 1 := ht'
      refine ⟨lt_of_le_of_ne hI.1 ?_, lt_of_le_of_ne hI.2 ?_⟩ <;> rintro rfl
      exacts [hM ((c j).2.2.2.2.2.1 hl).1, hM ((c j).2.2.2.2.2.1 hl).2]
    obtain ⟨rfl, k, rfl⟩ := hc.eq_and_period ht₂ ht e1
    have e3 : η' j t' = η' j (t' + k) := by
      rcases ht₂ with hl | hI
      · have := (hη' j hl).int_mul k t'
        rw [mul_one] at this
        exact this.symm
      · rcases ht with hl | hI'
        · have := (hη' j hl).int_mul k t'
          rw [mul_one] at this
          exact this.symm
        · have h3 : (-1 : ℝ) < k := by linarith [hI.2, hI'.1]
          have h4 : (k : ℝ) < 1 := by linarith [hI.1, hI'.2]
          obtain rfl : k = 0 := by
            have h5 : (-1 : ℤ) < k := by exact_mod_cast h3
            have h6 : k < 1 := by exact_mod_cast h4
            omega
          simp
    have e4 : η j (t' + k) + r * u - η' j (t' + k) = r' * s := by rw [← e3, ← e2]; ring
    rw [e4, abs_mul, abs_of_pos hr']
    exact mul_le_of_le_one_right hr'.le (abs_le.2 hs)
  have h1 := abs_le.1 (key 1 (by norm_num))
  have h2 := abs_le.1 (key (-1) (by norm_num))
  rcases abs_cases (η i t - η' i t) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> linarith [h1.2, h2.1]

/-- **A band system determines its heights.** -/
theorem IsDiagramCurves.eqOn_height {c : Fin n → MarkedCurve (𝓡∂ 2) S M} (hc : IsDiagramCurves c)
    {η η' : Fin n → ℝ → ℝ} {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (hη : ∀ i, ContinuousOn (η i) (MarkedCurve.domain (c i).loop) ∧
      ((c i).loop = true → Function.Periodic (η i) 1))
    (hη' : ∀ i, ContinuousOn (η' i) (MarkedCurve.domain (c i).loop) ∧
      ((c i).loop = true → Function.Periodic (η' i) 1))
    (h : (⋃ i, verticalBand (c i).toFun (η i) r '' (MarkedCurve.domain (c i).loop ×ˢ Icc (-1) 1)) =
      ⋃ i, verticalBand (c i).toFun (η' i) r' '' (MarkedCurve.domain (c i).loop ×ˢ Icc (-1) 1))
    (i : Fin n) : EqOn (η i) (η' i) (MarkedCurve.domain (c i).loop) := by
  have key : ∀ t, ((c i).loop = true ∨ t ∈ Ioo (0 : ℝ) 1) → η i t = η' i t := fun t ht => by
    have h1 := hc.abs_sub_add_le hr' (fun i => (hη' i).2) h.subset ht
    have h2 := hc.abs_sub_add_le hr (fun i => (hη i).2) h.superset ht
    rw [abs_sub_comm] at h2
    exact sub_eq_zero.1 (abs_nonpos_iff.1 (by linarith))
  have h1 := (hη i).1
  have h2 := (hη' i).1
  cases hl : (c i).loop
  · rw [hl] at h1 h2
    exact EqOn.of_subset_closure (fun t ht => key t (Or.inr ht)) h1 h2 Ioo_subset_Icc_self
      (closure_Ioo zero_ne_one).superset
  · exact fun t _ => key t (Or.inl hl)

end Export
