/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.PasteFigure

/-!
# Systems with the tetrahedra counted in another order

Two systems with the same tetrahedra and signs, counted in different orders, glue the same faces,
are regular together and have the same dual graphs.

## Main definitions

* `DefectTQFT.TetraSystem.IsReindex`: the same tetrahedra in another order.

## Main results

* `DefectTQFT.TetraSystem.IsReindex.mate_map`: the same faces are glued.
* `DefectTQFT.TetraSystem.IsReindex.isRegular`: they are regular together.
* `DefectTQFT.TetraSystem.IsReindex.marksMatch`, `DefectTQFT.TetraSystem.IsReindex.figure_eq`:
  the same figure.
-/

open Set Function CategoryTheory MonoidalCategory
open scoped Manifold ContDiff
open BordismB RibbonGraphB DGGPR

noncomputable section

universe v u

namespace DefectTQFT.TetraSystem

section Space

variable {W : Type} [TopologicalSpace W] {B : Set W}

/-- The system `T'` has the tetrahedra of `T` with their signs, counted by `σ`. -/
def IsReindex (T T' : TetraSystem W B) (σ : Fin T.card ≃ Fin T'.card) : Prop :=
  ∀ t, T'.cell (σ t) = T.cell t ∧ T'.positive (σ t) = T.positive t

variable {T T' : TetraSystem W B} {σ : Fin T.card ≃ Fin T'.card}

theorem IsReindex.symm (h : IsReindex T T' σ) : IsReindex T' T σ.symm := fun t => by
  simpa [eq_comm] using h (σ.symm t)

theorem IsReindex.chart (h : IsReindex T T' σ) (t : Fin T.card) (p : ℝ × ℝ × ℝ) :
    T'.chart (σ t) p = T.chart t p := by
  unfold TetraSystem.chart
  rw [(h t).1]

theorem IsReindex.legPoint (h : IsReindex T T' σ) (a : Fin T.card × Fin 4) (s : ℝ) :
    T'.legPoint (σ a.1, a.2) s = T.legPoint a s :=
  h.chart a.1 _

theorem IsReindex.outgoing (h : IsReindex T T' σ) (a : Fin T.card × Fin 4) :
    T'.outgoing (σ a.1, a.2) = T.outgoing a := by
  simp [TetraSystem.outgoing, (h a.1).2]

/-- **The same faces are glued**: what is glued is seen from the tetrahedra. -/
theorem IsReindex.mate_map (h : IsReindex T T' σ) (a : Fin T.card × Fin 4) :
    T'.mate (σ a.1, a.2) = (T.mate a).map fun b => (σ b.1, b.2) := by
  obtain ⟨q, hq, hz⟩ := exists_card_zero_le_one a.2
  cases hm : T.mate a with
  | none =>
    have hB : T.cell a.1 (stdSimplex.map a.2.succAbove q) ∈ B :=
      (T.mem_boundary _ _ hq).2 ⟨a.2, stdSimplex.map_succAbove_apply_self _ _, hm⟩
    rw [← (h a.1).1] at hB
    obtain ⟨j, hj, hj'⟩ := (T'.mem_boundary _ _ hq).1 hB
    rwa [hz j hj] at hj'
  | some b =>
    have e : T'.cell (σ a.1) (stdSimplex.map a.2.succAbove q) =
        T'.cell (σ b.1) (stdSimplex.map b.2.succAbove q) := by
      rw [(h a.1).1, (h b.1).1]
      exact T.cell_face a b hm q
    rcases T'.cell_injective _ _ _ _ hq e with ⟨e₁, e₂⟩ | ⟨j, j', hj', hj, hjb, -⟩
    · refine absurd hm ?_
      rw [show b = a from Prod.ext (σ.injective e₁.symm) (hz b.2 (by
        rw [e₂]; exact stdSimplex.map_succAbove_apply_self _ _))]
      exact T.mate_ne a
    · obtain rfl := hz j hj
      rw [hj']
      obtain rfl : j' = b.2 := Finset.card_le_one.1 (card_zero_le_one_face hq) _
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, hjb⟩) _
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, stdSimplex.map_succAbove_apply_self _ _⟩)
      rfl

theorem IsReindex.mate_eq_none (h : IsReindex T T' σ) (a : Fin T.card × Fin 4) :
    T'.mate (σ a.1, a.2) = none ↔ T.mate a = none := by
  rw [h.mate_map, Option.map_eq_none_iff]

theorem IsReindex.exists_face (a : Fin T'.card × Fin 4) :
    ∃ b : Fin T.card × Fin 4, (σ b.1, b.2) = a :=
  ⟨(σ.symm a.1, a.2), by simp⟩

theorem IsReindex.port (h : IsReindex T T' σ) (t : Fin T.card) (top : Bool) (i : Fin 2) :
    T'.port (σ t) top i = T.port t top i := by
  simp [TetraSystem.port, (h t).2]

end Space

variable {P Q : ClosedOrientedManifold 2} {V : BordismB P Q}
  {T T' : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)}
  {σ : Fin T.card ≃ Fin T'.card}

theorem IsReindex.legFrame (h : IsReindex T T' σ) (a : Fin T.card × Fin 4) (s : ℝ) :
    T'.legFrame (σ a.1, a.2) s = T.legFrame a s := by
  have e : T'.chart (σ a.1) = T.chart a.1 := funext (h.chart a.1)
  refine Manifold.tangentBundle_ext (h.legPoint a s) ?_
  unfold TetraSystem.legFrame
  simp only
  rw [e]

theorem IsReindex.plaque (h : IsReindex T T' σ) (t : Fin T.card) :
    T'.plaque (σ t) = T.plaque t := funext fun q => by
  simp [TetraSystem.plaque, h.chart, (h t).2]

/-- A system counted in another order is regular with it. -/
theorem IsReindex.isRegular (h : IsReindex T T' σ) (hT : T.IsRegular) : T'.IsRegular where
  chart_regular t p hp := by
    obtain ⟨t, rfl⟩ := σ.surjective t
    rw [funext (h.chart t), (h t).2]
    exact hT.chart_regular t p hp
  sew_regular a b hab := by
    obtain ⟨a, rfl⟩ := IsReindex.exists_face (σ := σ) a
    obtain ⟨b', hb', e⟩ := Option.map_eq_some_iff.1 ((h.mate_map a).symm.trans hab)
    obtain rfl := e
    have he : T'.sew (σ a.1, a.2) (σ b'.1, b'.2) = T.sew a b' := funext fun w => by
      simp [TetraSystem.sew, h.chart]
    rw [he]
    exact hT.sew_regular a b' hb'
  collar_regular a ha := by
    obtain ⟨a, rfl⟩ := IsReindex.exists_face (σ := σ) a
    simp only [h.chart]
    exact hT.collar_regular a ((h.mate_eq_none a).1 ha)

section Data

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {S S' : DecoratedSurface C}
  {W : BordismB S.surface S'.surface}
  {T T' : TetraSystem W.carrier ((𝓡∂ (2 + 1)).boundary W.carrier)}
  {σ : Fin T.card ≃ Fin T'.card} {d : T.DualData C} {d' : T'.DualData C}

/-- Data with the same objects match the same marked points. -/
theorem IsReindex.marksMatch (h : IsReindex T T' σ) (ho : ∀ a, d'.obj (σ a.1, a.2) = d.obj a)
    (hd : d.MarksMatch) : d'.MarksMatch where
  free a ha := by
    obtain ⟨a, rfl⟩ := IsReindex.exists_face (σ := σ) a
    rw [ho, h.outgoing, h.legFrame]
    exact hd.free a ((h.mate_eq_none a).1 ha)
  bottom p hp := by
    obtain ⟨a, ha, e⟩ := hd.bottom p hp
    exact ⟨_, (h.mate_eq_none a).2 ha, (h.legPoint a 1).trans e⟩
  top p hp := by
    obtain ⟨a, ha, e⟩ := hd.top p hp
    exact ⟨_, (h.mate_eq_none a).2 ha, (h.legPoint a 1).trans e⟩

variable [RightRigidCategory C]

/-- **The same figure**, for data with the same objects and coupons. -/
theorem IsReindex.figure_eq (h : IsReindex T T' σ) (ho : ∀ a, d'.obj (σ a.1, a.2) = d.obj a)
    (hc : ∀ t, Arrow.mk (d'.coupon (σ t)) = Arrow.mk (d.coupon t)) (hT : T.IsRegular)
    (hT' : T'.IsRegular) (hd : d.MarksMatch) (hd' : d'.MarksMatch) :
    (d'.ribbons hT' hd').figure = (d.ribbons hT hd).figure := by
  have key : ∀ a, ∀ t ∈ Icc (0 : ℝ) 1,
      T.legPoint a t ∉ (𝓡∂ (2 + 1)).boundary W.carrier →
      d'.legTangents (σ a.1, a.2) t = d.legTangents a t := fun a t ht hx => by
    rw [DualData.legTangents_image (ι := fun a => (σ a.1, a.2)) (k := id) d d' hT hT'
      (fun x _ => mdifferentiableAt_id) (fun _ => rfl) (fun a p => h.chart a.1 p)
      (fun a a' e => by rw [h.mate_map, e]; rfl) h.outgoing ho a ht hx]
    simp [mfderiv_id]
  refine Prod.ext (Set.ext fun z => ?_) (Set.ext fun w => ?_)
  · simp only [DualData.figure_ribbons_fst]
    refine and_congr_right fun hz => ?_
    rw [← ModelWithCorners.compl_boundary] at hz
    constructor
    · rintro ⟨a, t, ht, hm⟩
      obtain ⟨a, rfl⟩ := IsReindex.exists_face (σ := σ) a
      refine ⟨a, t, ht, ?_⟩
      have hp := (d'.fst_of_mem_legTangents ht hm).trans (h.legPoint a t)
      rwa [← key a t ht (hp ▸ hz)]
    · rintro ⟨a, t, ht, hm⟩
      exact ⟨_, t, ht, (key a t ht (d.fst_of_mem_legTangents ht hm ▸ hz)).symm ▸ hm⟩
  · simp only [DualData.figure_ribbons_snd]
    constructor
    · rintro ⟨c, e, hs⟩
      obtain ⟨c, rfl⟩ := σ.surjective c
      rw [h.plaque] at hs
      exact ⟨c, e.trans (hc c), hs⟩
    · rintro ⟨c, e, hs⟩
      refine ⟨σ c, e.trans (hc c).symm, ?_⟩
      rw [h.plaque]
      exact hs

end Data

end DefectTQFT.TetraSystem

end
