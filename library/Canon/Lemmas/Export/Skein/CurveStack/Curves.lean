/-
The curves of a simple multicurve: matching, discs and stacks.
-/
import Canon.Lemmas.Export.Skein.BoundaryPush.Disc
import Canon.Lemmas.Export.Skein.CurveStack.Arcs
import Canon.Skein.SimpleMulticurveClass
import Canon.Surface.SmoothMulticurve
import Mathlib.Analysis.Complex.Isometry

/-!
# The curves of a multicurve

Facts for moving the curves of a simple multicurve separately.

## Main results

* `Export.CurveStack.exists_equiv_homotopic`: homotopic multicurves are matched curve by curve.
* `Export.CurveStack.exists_isCurveFamily`: a homotopy as a family of curves.
* `Export.CurveStack.isUnknot_of_boundsSmoothDisk`: a loop bounding a smooth disc is an unknot.
* `Export.CurveStack.bandSystemSet_eq`: the bands of a stack, numbered by the curves.
-/

open Set Metric
open scoped Manifold ContDiff

noncomputable section

namespace Export.CurveStack

open Skein Skein.HomotopicMulticurves Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {M : Set S} {n n' : ℕ}

section Curves

variable [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)] [IsManifold (𝓡∂ 2) ∞ S]

open Classical in
/-- The members of the multicurve of a finite family of curves. -/
theorem exists_equiv_toType (D : Fin n → MarkedCurve (𝓡∂ 2) S M) :
    ∃ e : Fin n ≃ (Finset.univ.val.map D).ToType, ∀ i, (e i).1 = D i := by
  have h1 : ∀ i, (Finset.univ : Finset (Fin n)).val.count i = 1 := fun i =>
    Multiset.count_eq_one_of_mem Finset.univ.nodup (Finset.mem_univ i)
  let e : Fin n ≃ (Finset.univ : Finset (Fin n)).val.ToType :=
    { toFun := fun i => ⟨i, 0, by rw [h1]; exact one_pos⟩
      invFun := fun x => x.1
      left_inv := fun _ => rfl
      right_inv := fun x => Sigma.ext rfl (heq_of_eq (Fin.ext
        (Nat.lt_one_iff.1 (x.2.2.trans_eq (h1 x.1))).symm)) }
  exact ⟨e.trans (Multiset.mapEquiv _ D), fun i => Multiset.mapEquiv_apply _ D (e i)⟩

/-- **Homotopic multicurves are matched curve by curve.** -/
theorem exists_equiv_homotopic {D : Fin n → MarkedCurve (𝓡∂ 2) S M}
    {D' : Fin n' → MarkedCurve (𝓡∂ 2) S M}
    (h : HomotopicMulticurves (Finset.univ.val.map D) (Finset.univ.val.map D')) :
    ∃ e : Fin n ≃ Fin n', ∀ i, (D i).Homotopic (D' (e i)) := by
  obtain ⟨e, he⟩ := h
  obtain ⟨a, ha⟩ := exists_equiv_toType D
  obtain ⟨b, hb⟩ := exists_equiv_toType D'
  refine ⟨a.trans (e.trans b.symm), fun i => ?_⟩
  have h1 := he (a i)
  have h2 := hb (b.symm (e (a i)))
  rw [b.apply_symm_apply] at h2
  rwa [ha, h2] at h1

/-- A homotopy as a family of curves, which ends in the second curve or in this curve run
backwards. -/
theorem exists_isCurveFamily {x y : MarkedCurve (𝓡∂ 2) S M} (h : x.Homotopic y) :
    y.loop = x.loop ∧ ∃ (z : MarkedCurve (𝓡∂ 2) S M) (G : ℝ → ℝ → S), z.loop = x.loop ∧
      (z.toFun = y.toFun ∨ z.toFun = fun t => y.toFun (1 - t)) ∧
      BoundaryPush.IsCurveFamily M x.loop (x.toFun 0) (x.toFun 1) G ∧
      G 0 = x.toFun ∧ G 1 = z.toFun := by
  obtain ⟨hl, G, hs, hp, hv, hM, he, h0, h1⟩ := exists_family_of_homotopic h
  have hG : BoundaryPush.IsCurveFamily M x.loop (x.toFun 0) (x.toFun 1) G :=
    ⟨hs, fun s _ => hp s, fun s _ => hv s, fun s _ => hM s, fun hx =>
      ⟨(toFun_mem_of_loop_eq_false x hx).1, (toFun_mem_of_loop_eq_false x hx).2,
        fun s _ => he hx s⟩⟩
  rcases h1 with h1 | h1
  · exact ⟨hl, y, G, hl, Or.inl rfl, hG, h0, h1⟩
  · obtain ⟨z, hz, hzy⟩ := exists_markedCurve_reverse y
    exact ⟨hl, z, G, hz.trans hl, Or.inr hzy, hG, h0, h1.trans hzy.symm⟩

/-- **A loop that bounds a smooth disc is an unknot.** -/
theorem isUnknot_of_boundsSmoothDisk [T2Space S] (hM : M ⊆ (𝓡∂ 2).boundary S)
    {c : MarkedCurve (𝓡∂ 2) S M} (hl : c.loop = true) (hi : InjOn c.toFun (Ico 0 1))
    (hint : ∀ t, (𝓡∂ 2).IsInteriorPoint (c.toFun t)) (h : BoundsSmoothDisk (range c.toFun)) :
    c.IsUnknot := by
  obtain ⟨e, -, -, hball, hC⟩ := h
  let φ : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr
  have hmem : ∀ z : closedBall (0 : ℂ) 1, φ z ∈ e.target := fun z => hball (by
    rw [mem_closedBall_zero_iff, φ.norm_map]
    exact mem_closedBall_zero_iff.1 z.2)
  have hf : Continuous fun z : closedBall (0 : ℂ) 1 => e.symm (φ z) :=
    e.continuousOn_symm.comp_continuous (φ.continuous.comp continuous_subtype_val) hmem
  have hinj : Function.Injective fun z : closedBall (0 : ℂ) 1 => e.symm (φ z) := fun z w hzw =>
    Subtype.ext (φ.injective (e.symm.injOn (hmem z) (hmem w) hzw))
  have hcirc : (fun z : closedBall (0 : ℂ) 1 => e.symm (φ z)) '' {z | ‖(z : ℂ)‖ = 1} =
      range c.toFun := by
    rw [hC]
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨φ z, by rwa [mem_sphere_zero_iff_norm, φ.norm_map], rfl⟩
    · rintro ⟨y, hy, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hy
      refine ⟨⟨φ.symm y, mem_closedBall_zero_iff.2 (by rw [φ.symm.norm_map, hy])⟩, ?_, ?_⟩
      · show ‖φ.symm y‖ = 1
        rw [φ.symm.norm_map, hy]
      · simp
  refine ⟨hl, hi, _, (hf.isClosedEmbedding hinj).isEmbedding, hcirc, fun z hz => ?_⟩
  refine ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 ?_ (hM hz)
  rcases (mem_closedBall_zero_iff.1 z.2).eq_or_lt with h1 | h1
  · obtain ⟨t, ht⟩ := hcirc.subset ⟨z, h1, rfl⟩
    have h2 := hint t
    rwa [ht] at h2
  · exact (BoundaryPush.isOpen_image_ball hf hinj).2 _ ⟨z, h1, rfl⟩

end Curves

omit [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] in
/-- The bands of a stack, numbered by the curves. -/
theorem bandSystemSet_eq {a b : ℕ} {l : Fin n → Bool} (E : Fin n → ℝ → S)
    (eA : Fin a ≃ {i // l i = true}) (eB : Fin b ≃ {i // l i = false}) (r : ℝ) :
    bandSystemSet (fun j => verticalBand (E (eA j)) (fun _ => 0) r)
        (fun j => verticalBand (E (eB j)) (level (eB j : Fin n)) r) =
      ⋃ i, verticalBand (E i) (fun t => if l i then 0 else level i t) r ''
        (MarkedCurve.domain (l i) ×ˢ Icc (-1) 1) := by
  ext x
  constructor
  · rintro (⟨j, s, t, ht, rfl⟩ | hx)
    · refine mem_iUnion.2 ⟨eA j, (s, t), ⟨?_, abs_le.1 ht⟩, ?_⟩
      · rw [(eA j).2]
        exact mem_univ s
      · simp [verticalBand, (eA j).2]
    · obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 hx
      refine mem_iUnion.2 ⟨eB j, p, ⟨?_, hp.2⟩, ?_⟩
      · rw [(eB j).2]
        exact hp.1
      · simp [verticalBand, (eB j).2]
  · intro hx
    obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hx
    cases hl : l i
    · refine Or.inr (mem_iUnion.2 ⟨eB.symm ⟨i, hl⟩, p, ⟨?_, hp.2⟩, ?_⟩)
      · have := hp.1
        rwa [hl] at this
      · simp [verticalBand]
    · refine Or.inl ⟨eA.symm ⟨i, hl⟩, p.1, p.2, abs_le.2 hp.2, ?_⟩
      simp [verticalBand]

omit [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] in
/-- The band over a curve run backwards is the band over the curve at the reversed heights. -/
theorem exists_height_eq {x y : ℝ → S} {l : Bool} (h : x = y ∨ x = fun t => y (1 - t)) {η : ℝ → ℝ}
    (hη : ContDiff ℝ ∞ η) (hp : l = true → Function.Periodic η 1) (r : ℝ) :
    ∃ η' : ℝ → ℝ, ContDiff ℝ ∞ η' ∧ (l = true → Function.Periodic η' 1) ∧
      verticalBand x η r '' (MarkedCurve.domain l ×ˢ Icc (-1) 1) =
        verticalBand y η' r '' (MarkedCurve.domain l ×ˢ Icc (-1) 1) := by
  rcases h with rfl | rfl
  · exact ⟨η, hη, hp, rfl⟩
  · refine ⟨fun t => η (1 - t), hη.comp (contDiff_const.sub contDiff_id), fun hl t => ?_, ?_⟩
    · show η (1 - (t + 1)) = η (1 - t)
      rw [← hp hl]
      congr 1
      ring
    · have hmap : ∀ p ∈ MarkedCurve.domain l ×ˢ Icc (-1 : ℝ) 1,
          ((1 - p.1, p.2) : ℝ × ℝ) ∈ MarkedCurve.domain l ×ˢ Icc (-1 : ℝ) 1 := fun p hp =>
        mk_mem_prod (mapsTo_one_sub_domain l hp.1) hp.2
      ext q
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨_, hmap p hp, by simp [verticalBand]⟩
      · rintro ⟨p, hp, rfl⟩
        exact ⟨_, hmap p hp, by simp [verticalBand]⟩

end Export.CurveStack
