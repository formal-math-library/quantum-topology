/-
Tests for relabelling and reversal of marked diagrams.
-/
import Canon.Diagram.Marked.Sanity
import Canon.Diagram.MarkedSymmetry

/-!
# Tests for relabelling and reversal of marked diagrams

* Relabelling: its values, the identities it satisfies, the marks and the Tait number of a
  relabelled diagram on the figure-eight curve.
* Reversal: its values, the mark at a vertex of a reversed component, reversal of nothing, the
  marks of the reversed figure-eight.
* The Tait number is invariant under relabelling and under reversal.
* Relabelling and reversal commute, reversal is an involution, and the values of both on the two
  overlapping circles and of the Tait number of the reversed figure-eight.
* Relabelling three disjoint circles along a cyclic shift pulls the components back.
-/

namespace Diagram

namespace MarkedDiagram

open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F] {m n : ℕ}

/-! ### Relabelling -/

/-- The components of a relabelled diagram. -/
theorem reindex_apply (D : MarkedDiagram J F n) (e : Fin m ≃ Fin n) (i : Fin m) (t : ℝ) :
    D.reindex e i t = D (e i) t := rfl

/-- The marks of a relabelled diagram. -/
theorem reindex_isAhead (D : MarkedDiagram J F n) (e : Fin m ≃ Fin n) (i : Fin m) (t : ℝ) :
    (D.reindex e).IsAhead i t ↔ D.IsAhead (e i) t := Iff.rfl

/-- Relabelling along the identity does nothing. -/
theorem reindex_refl (D : MarkedDiagram J F n) : D.reindex (Equiv.refl (Fin n)) = D :=
  ext (fun _ _ => rfl) fun _ _ => Iff.rfl

/-- Relabelling twice is relabelling along the composite. -/
theorem reindex_reindex {l : ℕ} (D : MarkedDiagram J F n) (e : Fin m ≃ Fin n) (e' : Fin l ≃ Fin m) :
    (D.reindex e).reindex e' = D.reindex (e'.trans e) :=
  ext (fun _ _ => rfl) fun _ _ => Iff.rfl

open Classical in
/-- The Tait number of a component does not change under relabelling. -/
theorem tait_reindex (D : MarkedDiagram J F n) (e : Fin m ≃ Fin n) (i : Fin m) :
    (D.reindex e).tait i = D.tait (e i) := by
  have hs : ∀ s t : ℝ, SameParam i i s t ↔ SameParam (e i) (e i) s t := fun s t =>
    ⟨fun h => ⟨rfl, h.2⟩, fun h => ⟨rfl, h.2⟩⟩
  unfold tait
  congr 1
  funext x
  unfold selfSign
  refine if_congr ⟨?_, ?_⟩ rfl (if_congr ⟨?_, ?_⟩ rfl rfl)
  · rintro ⟨s, t, h1, h2, hne, h⟩
    exact ⟨s, t, h1, h2, fun h' => hne ((hs s t).2 h'), h⟩
  · rintro ⟨s, t, h1, h2, hne, h⟩
    exact ⟨s, t, h1, h2, fun h' => hne ((hs s t).1 h'), h⟩
  · rintro ⟨s, t, h1, h2, hne⟩
    exact ⟨s, t, h1, h2, fun h' => hne ((hs s t).2 h')⟩
  · rintro ⟨s, t, h1, h2, hne⟩
    exact ⟨s, t, h1, h2, fun h' => hne ((hs s t).1 h')⟩

/-- Relabelling keeps the marked corners: a diagram on the figure-eight curve, relabelled along
the identity, is again a diagram on the figure-eight curve, with the same mark at the
parameter `0`. -/
theorem reindex_isAhead_of_eight
    (D : MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 1)
    (hD : D 0 = eightCurve) :
    D.reindex (Equiv.refl (Fin 1)) 0 = eightCurve ∧
      ((D.reindex (Equiv.refl (Fin 1))).IsAhead 0 0 ↔ D.IsAhead 0 0) :=
  ⟨hD, Iff.rfl⟩

/-- The relabelled figure-eight keeps its mark at the parameter `0` and its Tait number. -/
theorem eight_reindex (a b : Bool) :
    (((eight a b).reindex (Equiv.refl (Fin 1))).IsAhead 0 0 ↔ a = true) ∧
      ((eight a b).reindex (Equiv.refl (Fin 1))).tait 0 = if a = b then 1 else -1 :=
  ⟨eight_isAhead_zero a b, (tait_reindex _ _ 0).trans (tait_eight a b)⟩

/-! ### Reversal -/

/-- A component of the diagram with reversed directions: the reversed components are run through
backwards, the others are unchanged. -/
theorem reorient_apply (D : MarkedDiagram J F n) (ε : Fin n → Bool) (i : Fin n) (t : ℝ) :
    D.reorient ε i t = if ε i = true then D i (-t) else D i t := by
  change D i (PlaneDiagram.flipParam (ε i) t) = _
  cases ε i <;> simp [PlaneDiagram.flipParam]

/-- At a parameter of a vertex, the mark of the diagram with reversed directions is the mark of
`D` at the corresponding parameter, negated on the reversed components. -/
theorem reorient_isAhead (D : MarkedDiagram J F n) (ε : Fin n → Bool) {i j : Fin n} {s u : ℝ}
    (h : D i (PlaneDiagram.flipParam (ε i) s) = D j u)
    (hne : ¬ SameParam i j (PlaneDiagram.flipParam (ε i) s) u) :
    (D.reorient ε).IsAhead i s ↔ (D.IsAhead i (PlaneDiagram.flipParam (ε i) s) ↔ ε i = false) :=
  and_iff_right ⟨j, u, h, hne⟩

/-- Reversing no component does nothing. -/
theorem reorient_false (D : MarkedDiagram J F n) : D.reorient (fun _ => false) = D := by
  refine ext (fun _ _ => rfl) fun i t => ?_
  change (∃ j u, D i t = D j u ∧ ¬ SameParam i j t u) ∧ (D.IsAhead i t ↔ false = false) ↔ _
  constructor
  · rintro ⟨-, h⟩
    exact h.2 rfl
  · intro h
    exact ⟨D.isAhead_crossing h, fun _ => rfl, fun _ => h⟩

/-- Reversal exchanges ahead and behind: for a diagram on the figure-eight curve run through
backwards, the half-branch ahead of the parameter `0` bounds the marked corner exactly if, in the
original diagram, the half-branch behind it does. -/
theorem reorient_isAhead_of_eight
    (D : MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 1)
    (hD : D 0 = eightCurve) :
    (D.reorient fun _ => true).IsAhead 0 0 ↔ ¬ D.IsAhead 0 0 := by
  have h0 : PlaneDiagram.flipParam true (0 : ℝ) = 0 := by simp [PlaneDiagram.flipParam]
  have hv := eightCurve_zero_pi 0 0
  have h := reorient_isAhead D (fun _ => true) (i := 0) (j := 0) (s := 0) (u := Real.pi)
    (by rw [h0, hD, hv.1, hv.2.1]) (by rw [h0]; exact hv.2.2)
  rw [h, h0]
  simp

/-- The reversed figure-eight: its marked corner is bounded by the half-branch ahead of the
parameter `0` exactly if `a` is false. -/
theorem eight_reorient_isAhead_zero (a b : Bool) :
    ((eight a b).reorient fun _ => true).IsAhead 0 0 ↔ a = false := by
  rw [reorient_isAhead_of_eight (eight a b) rfl, eight_isAhead_zero]
  cases a <;> simp

open Classical in
/-- The Tait number of a component does not depend on the directions of the components. -/
theorem tait_reorient (D : MarkedDiagram J F n) (ε : Fin n → Bool) (i : Fin n) :
    (D.reorient ε).tait i = D.tait i := by
  have hf : ∀ s, PlaneDiagram.flipParam (ε i) (PlaneDiagram.flipParam (ε i) s) = s := by
    intro s
    cases ε i <;> simp [PlaneDiagram.flipParam]
  have hsame : ∀ s t, SameParam i i (PlaneDiagram.flipParam (ε i) s)
      (PlaneDiagram.flipParam (ε i) t) ↔ SameParam i i s t := fun s t =>
    PlaneDiagram.sameParam_flipParam ε
  have hmark : ∀ s t, D i (PlaneDiagram.flipParam (ε i) s) = D i (PlaneDiagram.flipParam (ε i) t) →
      ¬ SameParam i i s t →
      (((D.reorient ε).IsAhead i s ↔ (D.reorient ε).IsAhead i t) ↔
        (D.IsAhead i (PlaneDiagram.flipParam (ε i) s) ↔
          D.IsAhead i (PlaneDiagram.flipParam (ε i) t))) := by
    intro s t h hne
    have hne' : ¬ SameParam i i (PlaneDiagram.flipParam (ε i) s)
        (PlaneDiagram.flipParam (ε i) t) := fun h' => hne ((hsame s t).1 h')
    have hne'' : ¬ SameParam i i (PlaneDiagram.flipParam (ε i) t)
        (PlaneDiagram.flipParam (ε i) s) := fun h' => hne' ⟨rfl, by
      obtain ⟨k, hk⟩ := h'.2
      exact ⟨-k, by push_cast; linarith⟩⟩
    rw [reorient_isAhead D ε h hne', reorient_isAhead D ε h.symm hne'']
    generalize D.IsAhead i (PlaneDiagram.flipParam (ε i) s) = p
    generalize D.IsAhead i (PlaneDiagram.flipParam (ε i) t) = q
    cases ε i <;> simp [not_iff_not]
  unfold tait
  congr 1
  funext x
  unfold selfSign
  refine if_congr ⟨?_, ?_⟩ rfl (if_congr ⟨?_, ?_⟩ rfl rfl)
  · rintro ⟨s, t, hs, ht, hne, h⟩
    exact ⟨_, _, hs, ht, fun h' => hne ((hsame s t).1 h'),
      (hmark s t (hs.trans ht.symm) hne).1 h⟩
  · rintro ⟨s, t, hs, ht, hne, h⟩
    refine ⟨PlaneDiagram.flipParam (ε i) s, PlaneDiagram.flipParam (ε i) t, ?_, ?_, ?_, ?_⟩
    · change D i (PlaneDiagram.flipParam (ε i) (PlaneDiagram.flipParam (ε i) s)) = x
      rw [hf, hs]
    · change D i (PlaneDiagram.flipParam (ε i) (PlaneDiagram.flipParam (ε i) t)) = x
      rw [hf, ht]
    · exact fun h' => hne ((hsame s t).1 h')
    · refine (hmark _ _ (by rw [hf, hf, hs, ht]) fun h' => hne ((hsame s t).1 h')).2 ?_
      rwa [hf, hf]
  · rintro ⟨s, t, hs, ht, hne⟩
    exact ⟨_, _, hs, ht, fun h' => hne ((hsame s t).1 h')⟩
  · rintro ⟨s, t, hs, ht, hne⟩
    refine ⟨PlaneDiagram.flipParam (ε i) s, PlaneDiagram.flipParam (ε i) t, ?_, ?_, ?_⟩
    · change D i (PlaneDiagram.flipParam (ε i) (PlaneDiagram.flipParam (ε i) s)) = x
      rw [hf, hs]
    · change D i (PlaneDiagram.flipParam (ε i) (PlaneDiagram.flipParam (ε i) t)) = x
      rw [hf, ht]
    · exact fun h' => hne ((hsame s t).1 h')

/-! ### Further values and laws of relabelling and reversal -/

/-- The two overlapping circles relabelled along the exchange of the two labels: the first
component is now the circle with centre `(1, 0)`, which carries no mark, and the second is the
circle with centre `(0, 0)`, marked where its cosine is `1/2`. -/
theorem twoCircles_reindex_swap (t : ℝ) :
    twoCircles.reindex (Equiv.swap 0 1) 0 t = !₂[1 + Real.cos t, Real.sin t] ∧
      ¬ (twoCircles.reindex (Equiv.swap 0 1)).IsAhead 0 t ∧
      ((twoCircles.reindex (Equiv.swap 0 1)).IsAhead 1 t ↔ Real.cos t = 1 / 2) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [reindex_apply, Equiv.swap_apply_left, twoCircles_apply]
    simp
  · rw [reindex_isAhead, Equiv.swap_apply_left]
    exact fun h => absurd h.1 (by decide)
  · rw [reindex_isAhead, Equiv.swap_apply_right]
    exact ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩

/-- Relabelling pulls the components back along the bijection, it does not push them forward:
there is a marked diagram of three pairwise disjoint unit circles, the `i`-th with centre
`(3 i, 0)`, and relabelled along the cyclic shift `i ↦ i + 1` its first component is the old
second circle, with centre `(3, 0)`, its second component is the old third circle, with centre
`(6, 0)`, and its third component is the old first circle, with centre `(0, 0)`. -/
theorem exists_reindex_finRotate :
    ∃ D : MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 3,
      (∀ i t, D i t = !₂[3 * (i : ℝ) + Real.cos t, Real.sin t]) ∧
      ∀ t, D.reindex (finRotate 3) 0 t = !₂[3 + Real.cos t, Real.sin t] ∧
        D.reindex (finRotate 3) 1 t = !₂[6 + Real.cos t, Real.sin t] ∧
        D.reindex (finRotate 3) 2 t = !₂[Real.cos t, Real.sin t] := by
  obtain ⟨D, hD⟩ :
      ∃ D : MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 3,
        ∀ i t, D i t = !₂[3 * (i : ℝ) + Real.cos t, Real.sin t] :=
    ⟨ofPlaneCurve (fun i => PlaneExample.splitCircles 3 i)
      (fun i => (PlaneExample.splitCircles 3).contDiff i)
      (fun i => (PlaneExample.splitCircles 3).periodic i)
      (fun i t => (PlaneExample.splitCircles 3).deriv_ne_zero i t)
      (fun _ _ _ _ h hne => (PlaneExample.splitCircles 3).transversal h hne)
      (fun _ _ _ _ _ _ h h' => (PlaneExample.splitCircles 3).no_triple h h')
      (fun _ _ => False) (fun _ _ => Iff.rfl) (fun _ _ h => h.elim),
      fun i t => PlaneExample.splitCircles_apply 3 i t⟩
  have h0 : finRotate 3 0 = 1 := by decide
  have h1 : finRotate 3 1 = 2 := by decide
  have h2 : finRotate 3 2 = 0 := by decide
  refine ⟨D, hD, fun t => ⟨?_, ?_, ?_⟩⟩
  · rw [reindex_apply, h0, hD]
    norm_num
  · rw [reindex_apply, h1, hD]
    norm_num
  · rw [reindex_apply, h2, hD]
    norm_num

/-- Relabelling and reversal commute: the reversed diagram relabelled along `e` is the relabelled
diagram with the directions reversed on the components whose old labels were to be reversed. -/
theorem reindex_reorient (D : MarkedDiagram J F n) (e : Fin m ≃ Fin n) (ε : Fin n → Bool) :
    (D.reorient ε).reindex e = (D.reindex e).reorient fun i => ε (e i) := by
  refine ext (fun _ _ => rfl) fun i t => ?_
  change ((∃ j u, D (e i) (PlaneDiagram.flipParam (ε (e i)) t) = D j u ∧
        ¬ SameParam (e i) j (PlaneDiagram.flipParam (ε (e i)) t) u) ∧
      (D.IsAhead (e i) (PlaneDiagram.flipParam (ε (e i)) t) ↔ ε (e i) = false)) ↔
    ((∃ j u, D (e i) (PlaneDiagram.flipParam (ε (e i)) t) = D (e j) u ∧
        ¬ SameParam i j (PlaneDiagram.flipParam (ε (e i)) t) u) ∧
      (D.IsAhead (e i) (PlaneDiagram.flipParam (ε (e i)) t) ↔ ε (e i) = false))
  refine and_congr_left fun _ => ⟨?_, ?_⟩
  · rintro ⟨j, u, h, hne⟩
    refine ⟨e.symm j, u, by simpa using h, fun h' => hne ⟨?_, h'.2⟩⟩
    rw [h'.1, Equiv.apply_symm_apply]
  · rintro ⟨j, u, h, hne⟩
    exact ⟨e j, u, h, fun h' => hne ⟨e.injective h'.1, h'.2⟩⟩

/-- Reversal is an involution: reversing the same components twice gives the diagram back, with
its marks. -/
theorem reorient_reorient (D : MarkedDiagram J F n) (ε : Fin n → Bool) :
    (D.reorient ε).reorient ε = D := by
  have hf : ∀ (i : Fin n) (s : ℝ),
      PlaneDiagram.flipParam (ε i) (PlaneDiagram.flipParam (ε i) s) = s := by
    intro i s
    cases ε i <;> simp [PlaneDiagram.flipParam]
  have key : ∀ (D' : MarkedDiagram J F n) (i : Fin n) (s : ℝ), (D'.reorient ε).IsAhead i s ↔
      (∃ j u, D' i (PlaneDiagram.flipParam (ε i) s) = D' j u ∧
        ¬ SameParam i j (PlaneDiagram.flipParam (ε i) s) u) ∧
      (D'.IsAhead i (PlaneDiagram.flipParam (ε i) s) ↔ ε i = false) := fun _ _ _ => Iff.rfl
  refine ext (fun i t => ?_) fun i t => ?_
  · change D i (PlaneDiagram.flipParam (ε i) (PlaneDiagram.flipParam (ε i) t)) = D i t
    rw [hf]
  · have hC : (∃ j u,
        (D.reorient ε) i (PlaneDiagram.flipParam (ε i) t) = (D.reorient ε) j u ∧
          ¬ SameParam i j (PlaneDiagram.flipParam (ε i) t) u) ↔
        ∃ j u, D i t = D j u ∧ ¬ SameParam i j t u := by
      constructor
      · rintro ⟨j, u, h, hne⟩
        refine ⟨j, PlaneDiagram.flipParam (ε j) u, ?_, fun h' => hne ?_⟩
        · have h1 : D i (PlaneDiagram.flipParam (ε i) (PlaneDiagram.flipParam (ε i) t)) =
              D j (PlaneDiagram.flipParam (ε j) u) := h
          rwa [hf] at h1
        · have h1 := (PlaneDiagram.sameParam_flipParam ε).2 h'
          rwa [hf] at h1
      · rintro ⟨j, u, h, hne⟩
        refine ⟨j, PlaneDiagram.flipParam (ε j) u, ?_,
          fun h' => hne ((PlaneDiagram.sameParam_flipParam ε).1 h')⟩
        change D i (PlaneDiagram.flipParam (ε i) (PlaneDiagram.flipParam (ε i) t)) =
          D j (PlaneDiagram.flipParam (ε j) (PlaneDiagram.flipParam (ε j) u))
        rw [hf, hf]
        exact h
    rw [key (D.reorient ε), key D, hC, hf]
    constructor
    · rintro ⟨hc, h⟩
      cases hε : ε i
      · exact (h.2 hε).2.2 hε
      · by_contra hA
        have h1 := h.1 ⟨hc, fun a => absurd a hA,
          fun e => absurd (hε.symm.trans e) (by decide)⟩
        exact absurd (hε.symm.trans h1) (by decide)
    · intro hA
      exact ⟨D.isAhead_crossing hA, fun h => h.2.1 hA,
        fun hε => ⟨D.isAhead_crossing hA, fun _ => hε, fun _ => hA⟩⟩

/-- The figure-eight run through backwards: its component is the figure-eight curve at the
opposite parameter, and its Tait number is that of the figure-eight, `1` if the two marks are on
the same side and `-1` otherwise. -/
theorem tait_eight_reorient (a b : Bool) :
    (∀ t, ((eight a b).reorient fun _ => true) 0 t = eightCurve (-t)) ∧
      ((eight a b).reorient fun _ => true).tait 0 = if a = b then 1 else -1 :=
  ⟨fun _ => rfl, (tait_reorient _ _ 0).trans (tait_eight a b)⟩

/-- Reversal of the second of the two overlapping circles only: at the vertex `(1/2, √3/2)` the
first circle keeps its mark ahead, and the second circle, which was marked behind, is now marked
ahead. -/
theorem twoCircles_reorient_second :
    (twoCircles.reorient ![false, true]).IsAhead 0 (Real.pi / 3) ∧
      (twoCircles.reorient ![false, true]).IsAhead 1 (-(Real.pi - Real.pi / 3)) := by
  have h0 : PlaneDiagram.flipParam (![false, true] 0) (Real.pi / 3) = Real.pi / 3 := rfl
  have h1 : PlaneDiagram.flipParam (![false, true] 1) (-(Real.pi - Real.pi / 3)) =
      Real.pi - Real.pi / 3 := by
    simp [PlaneDiagram.flipParam]
  obtain ⟨hv, ha, hb⟩ := twoCircles_vertex
  constructor
  · rw [reorient_isAhead twoCircles ![false, true] (i := 0) (j := 1) (s := Real.pi / 3)
      (u := Real.pi - Real.pi / 3) (by rw [h0]; exact hv) (fun h => absurd h.1 (by decide)), h0]
    exact ⟨fun _ => rfl, fun _ => ha⟩
  · rw [reorient_isAhead twoCircles ![false, true] (i := 1) (j := 0)
      (s := -(Real.pi - Real.pi / 3)) (u := Real.pi / 3) (by rw [h1]; exact hv.symm)
      (fun h => absurd h.1 (by decide)), h1]
    exact ⟨fun h => absurd h hb, fun h => absurd h (by decide)⟩

end MarkedDiagram

end Diagram
