/-
Signs of kinks and the narrow curve with three lobes, as marked diagrams.
-/
import Canon.Lemmas.Diagram.MarkedOverCount
import Canon.Lemmas.Diagram.MarkedVertexCount
import Canon.Lemmas.Diagram.WitnessLobes
import Canon.Lemmas.Skein.MarkedReidemeister.Symmetry

/-!
# Removing a kink or a bigon from a marked diagram: signs, and the curve with three lobes

The first part is about marked diagrams on any Hausdorff surface: a point which is not a vertex
has no sign, the Tait number of a knot diagram with exactly one vertex is the sign of this
vertex, and isotopic diagrams have the same Tait numbers.  Hence, if a knot diagram with exactly
one vertex is isotopic to a diagram with a kink, the sign of the vertex of the kink is the Tait
number of the knot diagram (`Diagram.MarkedDiagram.AddsKink.selfSign_eq_tait_of_ncard_eq_one`).

The second part reads the narrow curves of `Canon.Lemmas.Diagram.WitnessLobes` as marked
diagrams: the curve with two kinks is the curve with the bottom kink only with a kink added, and
it is the curve without double points with one arc pushed over another.
-/

namespace Diagram

namespace MarkedDiagram

open scoped Manifold ContDiff

section Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F] {n : ℕ}

/-- A point of the surface which is not a vertex of the diagram has the sign `0` on every
component. -/
theorem selfSign_eq_zero_of_notMem_vertices {D : MarkedDiagram J F n} {i : Fin n} {x : F}
    (hx : x ∉ {x | ∃ k l u w, D k u = x ∧ D l w = x ∧ ¬ SameParam k l u w}) :
    D.selfSign i x = 0 := by
  unfold selfSign
  rw [if_neg, if_neg]
  · rintro ⟨s, t, hs, ht, hne⟩
    exact hx ⟨i, i, s, t, hs, ht, hne⟩
  · rintro ⟨s, t, hs, ht, hne, -⟩
    exact hx ⟨i, i, s, t, hs, ht, hne⟩

/-- If a diagram has exactly one vertex, and this vertex is a double point of the `i`-th curve,
then the Tait number of the `i`-th component is the sign of the vertex. -/
theorem tait_eq_selfSign_of_ncard_vertices_eq_one {D : MarkedDiagram J F n} {i : Fin n}
    {s t : ℝ} (h1 : {x | ∃ k l u w, D k u = x ∧ D l w = x ∧ ¬ SameParam k l u w}.ncard = 1)
    (hst : D i s = D i t) (hne : ¬ SameParam i i s t) : D.tait i = D.selfSign i (D i s) := by
  obtain ⟨x, hx⟩ := Set.ncard_eq_one.1 h1
  have hmem : D i s ∈ {x | ∃ k l u w, D k u = x ∧ D l w = x ∧ ¬ SameParam k l u w} :=
    ⟨i, i, s, t, rfl, hst.symm, hne⟩
  rw [hx, Set.mem_singleton_iff] at hmem
  unfold tait
  refine finsum_eq_single _ _ fun y hy => selfSign_eq_zero_of_notMem_vertices ?_
  rw [hx, Set.mem_singleton_iff]
  exact fun h => hy (h.trans hmem.symm)

/-- Isotopic marked diagrams have the same Tait numbers on corresponding components. -/
theorem IsotopicVia.tait_eq' {n' : ℕ} {D : MarkedDiagram J F n} {D' : MarkedDiagram J F n'}
    {e : Fin n ≃ Fin n'} (h : D.IsotopicVia e D') (i : Fin n) : D.tait i = D'.tait (e i) := by
  obtain ⟨ε, h⟩ := isotopicVia_iff.1 h
  rw [← mixedTait_self, h.mixedTait_eq i i, mixedTait_self, tait_reorient', tait_reindex']

/-- If a knot diagram with exactly one vertex, on a Hausdorff surface, is isotopic to a diagram
`X` which is a diagram `Y` with a kink added, then the sign of the vertex of the kink is the
Tait number of the knot diagram. -/
theorem AddsKink.selfSign_eq_tait_of_ncard_eq_one [T2Space F] {D X Y : MarkedDiagram J F 1}
    {e₁ : Fin 1 ≃ Fin 1} (hD : D.IsotopicVia e₁ X)
    {c : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {i : Fin 1} {a b s t : ℝ}
    (h : Y.AddsKink X c i a b s t)
    (h1 : {x | ∃ k l u w, D k u = x ∧ D l w = x ∧ ¬ SameParam k l u w}.ncard = 1) :
    X.selfSign i (X i s) = D.tait 0 := by
  obtain ⟨-, -, hst, hne, -⟩ := h.arc_vertex
  rw [hD.ncard_vertices_eq] at h1
  rw [hD.tait_eq' 0, Subsingleton.elim (e₁ 0) i]
  exact (tait_eq_selfSign_of_ncard_vertices_eq_one h1 hst hne).symm

end Surface

/-! ### The round circle and the circle with a kink -/

section Kink

/-- The marked round circle has no vertex. -/
theorem ncard_vertices_markedRound :
    {x | ∃ i j s t, markedRound i s = x ∧ markedRound j t = x ∧ ¬ SameParam i j s t}.ncard =
      0 := by
  have h : {x | ∃ i j s t, markedRound i s = x ∧ markedRound j t = x ∧ ¬ SameParam i j s t} =
      ∅ := by
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨i, j, s, t, hs, ht, hne⟩
    exact hne (markedRound_sameParam (hs.trans ht.symm))
  rw [h, Set.ncard_empty]

/-- A knot diagram in the plane whose curve is the round circle has no vertex. -/
theorem ncard_vertices_eq_zero_of_round
    {D : MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 1}
    (h : ∀ t, D 0 t = !₂[Real.cos t, Real.sin t]) :
    {x | ∃ i j s t, D i s = x ∧ D j t = x ∧ ¬ SameParam i j s t}.ncard = 0 := by
  have hempty : {x | ∃ i j s t, D i s = x ∧ D j t = x ∧ ¬ SameParam i j s t} = ∅ := by
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨i, j, s, t, hs, ht, hne⟩
    obtain rfl : i = 0 := Subsingleton.elim i 0
    obtain rfl : j = 0 := Subsingleton.elim j 0
    have e := hs.trans ht.symm
    rw [h, h] at e
    have hc : Real.cos s = Real.cos t := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) e
    have hsn : Real.sin s = Real.sin t := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) e
    exact hne (Witness.sameParam_of_sin_eq_of_cos_eq hsn hc)
  rw [hempty, Set.ncard_empty]

/-- The round circle with a kink at the top lies in the half-plane of the points with first
coordinate at most `1`. -/
theorem markedKink_apply_zero_le (m₁ m₂ : Bool) (t : ℝ) : (markedKink m₁ m₂ 0 t) 0 ≤ 1 := by
  have h : (markedKink m₁ m₂ 0 t) 0 = Real.cos t * Witness.kinkProfile true false (Real.sin t) :=
    rfl
  rw [h]
  have h1 := abs_le.1 (Witness.abs_kinkProfile_le_one true false
    (w := Real.sin t) ⟨Real.neg_one_le_sin t, Real.sin_le_one t⟩)
  have h2 := Real.cos_le_one t
  have h3 := Real.neg_one_le_cos t
  nlinarith [mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h1.2),
    mul_nonneg (by linarith : (0 : ℝ) ≤ Real.cos t + 1) (by linarith [h1.1] :
      (0 : ℝ) ≤ Witness.kinkProfile true false (Real.sin t) + 1)]

end Kink

/-! ### The clasp -/

section Clasp

/-- In the marked diagram of the clasp of the circle and the finger, the finger passes over the
circle at exactly one vertex. -/
theorem ncard_overPoints_clasp :
    ((ofPlane (Witness.bigonDiagram true true false)).overPoints 1 0).ncard = 1 := by
  have hpi := Real.pi_pos
  have hU : (Witness.bigonDiagram true true false).IsOver 1 (2 * Real.pi / 3) :=
    (Witness.bigonDiagram_isOver_one_upper true false).2 rfl
  have hupper : Witness.bigonDiagram true true false 1 (2 * Real.pi / 3) =
      Witness.bigonDiagram true true false 0 (Real.pi / 3) :=
    ((Witness.bigonDiagram_zero_eq_one_iff_of_mem true true false
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩).2 ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩).symm
  have h10 : ∀ s t : ℝ, ¬ SameParam (1 : Fin 2) 0 s t := fun s t hs' => absurd hs'.1 (by decide)
  have hone : (ofPlane (Witness.bigonDiagram true true false)).overPoints 1 0 =
      {Witness.bigonDiagram true true false 1 (2 * Real.pi / 3)} := by
    ext x
    constructor
    · rintro ⟨s, t, hs, ht, hp⟩
      have ho : (Witness.bigonDiagram true true false).IsOver 1 s :=
        (planeDet_aheadSign_ofPlane_pos_iff (hs.trans ht.symm) (h10 s t)).1 hp
      exact hs.symm.trans (clasp_apply_eq_of_isOver ho hU)
    · rintro rfl
      exact ⟨2 * Real.pi / 3, Real.pi / 3, rfl, hupper.symm,
        (planeDet_aheadSign_ofPlane_pos_iff hupper (h10 _ _)).2 hU⟩
  rw [hone, Set.ncard_singleton]

end Clasp

/-! ### The narrow curve with three lobes -/

section Lobes

open Witness

/-- The vertices of the marked diagram of a plane diagram are the crossings of the plane
diagram. -/
theorem vertices_ofPlane {n : ℕ} (P : PlaneDiagram n) :
    {x | ∃ i j s t, ofPlane P i s = x ∧ ofPlane P j t = x ∧ ¬ SameParam i j s t} =
      P.crossings := rfl

/-- The narrow curve with two kinks has two vertices, the curve with the bottom kink only has
one, and the curve without the middle lobe has none. -/
theorem ncard_vertices_lobes (r₁ r₂ : Bool) :
    {x | ∃ i j s t, ofPlane (lobeDiagram true true r₁ r₂) i s = x ∧
        ofPlane (lobeDiagram true true r₁ r₂) j t = x ∧ ¬ SameParam i j s t}.ncard = 2 ∧
      {x | ∃ i j s t, ofPlane (lobeDiagram false true r₁ r₂) i s = x ∧
        ofPlane (lobeDiagram false true r₁ r₂) j t = x ∧ ¬ SameParam i j s t}.ncard = 1 ∧
      {x | ∃ i j s t, ofPlane flatDiagram i s = x ∧ ofPlane flatDiagram j t = x ∧
        ¬ SameParam i j s t}.ncard = 0 := by
  rw [vertices_ofPlane, vertices_ofPlane, vertices_ofPlane, crossings_lobeDiagram_true_true,
    crossings_lobeDiagram_false_true, crossings_flatDiagram, Set.ncard_pair kink_points_ne,
    Set.ncard_singleton, Set.ncard_empty]
  exact ⟨rfl, rfl, rfl⟩

/-- The sign of the top kink of a narrow kinked circle, as a vertex of its marked diagram: `1`
exactly if the branch on the right passes over. -/
theorem selfSign_ofPlane_lobeDiagram (b r₁ r₂ : Bool) :
    (ofPlane (lobeDiagram true b r₁ r₂)).selfSign 0
      (ofPlane (lobeDiagram true b r₁ r₂) 0 (Real.pi / 6)) = bif r₁ then 1 else -1 := by
  rw [selfSign_ofPlane_knot, ofPlane_apply, lobeDiagram_pi_div_six, localWrithe_lobeDiagram_top]

/-- The Tait number of the narrow circle with a kink at the bottom only: `-1` exactly if the
branch on the right passes over. -/
theorem tait_ofPlane_lobeDiagram (r₁ r₂ : Bool) :
    (ofPlane (lobeDiagram false true r₁ r₂)).tait 0 = bif r₂ then -1 else 1 := by
  rw [tait_ofPlane_knot, writhe_lobeDiagram_false_true]

/-- The marked diagram of the narrow circle with a kink at the top is the marked diagram of the
narrow circle without it with a kink added on the arc `[0, π]`, inside the round disc with
centre `(0, 15/4)` and radius `421/112`; the new vertex is passed at `π/6` and `5π/6`. -/
theorem addsKink_ofPlane_lobeDiagram (b r₁ r₂ : Bool) :
    ∃ e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)),
      disc e = Metric.closedBall !₂[0, 15 / 4] (421 / 112) ∧
      AddsKink (ofPlane (lobeDiagram false b r₁ r₂)) (ofPlane (lobeDiagram true b r₁ r₂)) e 0 0
        Real.pi (Real.pi / 6) (5 * Real.pi / 6) :=
  ⟨_, disc_discChart _ (by norm_num), addsKink_ofPlane (addsKink_lobeDiagram b r₁ r₂)⟩

/-- The marked diagram of the narrow curve with two kinks, the same side passing over at both,
is the marked diagram of the curve without the middle lobe with one arc pushed over another,
inside the round disc with centre `(0, 0)` and radius `421/700`: the arc on the right over the
arc on the left if the branch on the right passes over (`r = true`), and the arc on the left
over the arc on the right otherwise. -/
theorem addsBigon_ofPlane_flatDiagram (r : Bool) :
    ∃ (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))
      (a b a' b' : ℝ) (p q : ℝ × ℝ),
      disc e = Metric.closedBall !₂[0, 0] (421 / 700) ∧
      AddsBigon (ofPlane flatDiagram) (ofPlane (lobeDiagram true true r r)) e 0 0 a b a' b'
        p q := by
  cases r
  · exact ⟨_, _, _, _, _, _, _, disc_discChart _ (by norm_num),
      addsBigon_ofPlane addsBigon_flatDiagram_left⟩
  · exact ⟨_, _, _, _, _, _, _, disc_discChart _ (by norm_num),
      addsBigon_ofPlane addsBigon_flatDiagram_right⟩

end Lobes

end MarkedDiagram

end Diagram
