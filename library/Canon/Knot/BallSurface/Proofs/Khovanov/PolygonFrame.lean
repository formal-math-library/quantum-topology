/-
Frames of rounded integer polygons with records of their plane diagrams.
-/
import Canon.Bridge.Proofs.Knot.Movie.DrawnCrossings
import Canon.Bridge.Proofs.Knot.Movie.StrandPoints
import Canon.Bridge.Proofs.BarNatan.StepData
import Canon.Other.Proofs.Lemmas.Knot.Drawing.Pieces
import Canon.Lemmas.BarNatan.CodeRecord
import Canon.Lemmas.BarNatan.PlaneRecord
import Canon.Lemmas.Diagram.NumberedUnique.IntegerPolygons
import Canon.Lemmas.Diagram.PolygonMarking
import Canon.Lemmas.Knot.PolygonSegment

/-!
# Frames of rounded integer polygons

Integer polygons that draw a code have a frame of this code with a record of its plane diagram.
Its link is that of the polygons except as near to the vertices as desired, where it advances in
every direction in which both edges there advance, and the middle of an edge between two passages
lies on the arc of the code that leaves the first of them.

## Main results

* `FarFloer.HaydenSundberg.exists_polygonFrame`.
-/

noncomputable section

open Diagram Diagram.IntPolygons Filter Set
open Canon (LinkDiagram)
open scoped Manifold Topology

namespace FarFloer.HaydenSundberg

variable {k : ℕ} {m : Fin k → ℕ} {D : PD} {u : (j : Fin k) → Fin (m j + 1) → ℤ × ℤ × ℤ}
  {A B : Fin D.numCrossings → Σ j : Fin k, Fin (m j + 1)} {ε : Fin D.numCrossings → ℤˣ}

/-- A point on an edge of the polygons. -/
abbrev edgePoint (u : (j : Fin k) → Fin (m j + 1) → ℤ × ℤ × ℤ) (p : Σ j : Fin k, Fin (m j + 1))
    (τ : ℝ) : (EuclideanSpace ℝ (Fin 3)) :=
  polygonPoint (vertices 1 u) (p, τ)

/-- The vector of an edge of the polygons. -/
abbrev edgeVector (u : (j : Fin k) → Fin (m j + 1) → ℤ × ℤ × ℤ) (p : Σ j : Fin k, Fin (m j + 1)) :
    (EuclideanSpace ℝ (Fin 3)) :=
  vertices 1 u p.1 (p.2 + 1) - vertices 1 u p.1 p.2

/-- The link `L` is near the polygons: at points of an edge with its direction, or within `δ` of a
vertex, moving in every direction in which both edges there advance; and it has all points of the
edges further than `δ` from their ends. -/
def FollowsPolygons (u : (j : Fin k) → Fin (m j + 1) → ℤ × ℤ × ℤ) {n : ℕ}
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (δ : ℝ) : Prop :=
  (∀ i θ, (∃ p τ, τ ∈ Ioo (0 : ℝ) 1 ∧ L i θ = edgePoint u p τ ∧
        ∃ a : ℝ, 0 < a ∧ deriv (L i) θ = a • edgeVector u p) ∨
      ∃ p : Σ j : Fin k, Fin (m j + 1), ‖L i θ - vertices 1 u p.1 p.2‖ ≤ δ ∧
        ∀ w, 0 < inner ℝ (edgeVector u ⟨p.1, p.2 - 1⟩) w → 0 < inner ℝ (edgeVector u p) w →
          0 < inner ℝ (deriv (L i) θ) w) ∧
    ∀ p τ, δ ≤ τ * ‖edgeVector u p‖ → δ ≤ (1 - τ) * ‖edgeVector u p‖ →
      edgePoint u p τ ∈ L.carrier

/-- Near a whole time a curve near the polygon advances as both edges there do. -/
theorem inner_deriv_pos_near_vertex
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k} {ρ η : ℝ}
    (hnear : Knot.IsNear (fun j => polygonLoop (vertices 1 u j)) ρ η L) (i : Fin k)
    {t : ℝ} {z : ℤ} (hρ : ρ * ((m i : ℝ) + 1) / (2 * Real.pi) + |t - z| ≤ 1)
    {w : EuclideanSpace ℝ (Fin 3)}
    (h₁ : 0 < inner ℝ (edgeVector u ⟨i, polygonEdgeAt (m i) z - 1⟩) w)
    (h₂ : 0 < inner ℝ (edgeVector u ⟨i, polygonEdgeAt (m i) z⟩) w) :
    0 < inner ℝ (deriv (L i) (polygonAngle (m i) t)) w := by
  set W : ℤ → EuclideanSpace ℝ (Fin 3) := fun l => vertices 1 u i (polygonEdgeAt (m i) l)
  have hW : Function.Periodic W ((m i : ℤ) + 1) := fun l => by
    simp only [W]
    congr 1
    apply Fin.ext
    rw [← Int.natCast_inj, polygonEdgeAt_coe, polygonEdgeAt_coe, Int.floor_intCast,
      Int.floor_intCast, Int.add_emod_right]
  have hval : ∀ r : Fin (m i + 1), W ((r : ℕ) : ℤ) = vertices 1 u i r := fun r => by
    simp only [W]
    congr 1
    apply Fin.ext
    rw [← Int.natCast_inj, polygonEdgeAt_coe, Int.floor_intCast,
      Int.emod_eq_of_lt (by positivity) (by have := r.isLt; omega)]
  have hstep : ∀ l, W (l + 1) - W l = edgeVector u ⟨i, polygonEdgeAt (m i) (l : ℝ)⟩ := fun l => by
    simp only [W, edgeVector, Int.cast_add, Int.cast_one, polygonEdgeAt_add_one]
  obtain ⟨μ, hμ, hmono⟩ := Knot.exists_monoRate_polygonLoop_pair hW (z - 1) (w := w)
    (by rw [hstep, Int.cast_sub, Int.cast_one, polygonEdgeAt_sub_one]; exact h₁)
    (by rw [show z - 1 + 2 = z + 1 by ring, show z - 1 + 1 = z by ring, hstep]; exact h₂)
  simp only [hval] at hmono
  refine hnear.2 i _ w μ hμ (hmono.mono ?_ ?_) <;> obtain ⟨a, b⟩ := abs_le.1 (le_refl |t - z|)
  all_goals
    have hc : (0 : ℝ) < 2 * Real.pi / ((m i : ℝ) + 1) := by positivity
    have e : ∀ x, polygonAngle (m i) x = 2 * Real.pi / ((m i : ℝ) + 1) * x := fun x => by
      unfold polygonAngle; ring
    rw [e, e]
    have hρ' : ρ = 2 * Real.pi / ((m i : ℝ) + 1) * (ρ * ((m i : ℝ) + 1) / (2 * Real.pi)) := by
      field_simp
    rw [hρ']
    push_cast
    nlinarith

/-- A rounding with short corners is at points of the polygons, running along them, except near
the vertices, where it advances as both edges do. -/
theorem exists_edgePoint_or_near_vertex
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k} {r ρ η δ : ℝ}
        (hL : IsRounding (vertices 1 u) L r)
    (hnear : Knot.IsNear (fun j => polygonLoop (vertices 1 u j)) ρ η L)
    (hδ : ∀ p, r * ‖edgeVector u p‖ + η ≤ δ) (i : Fin k)
    (hρ : ρ * ((m i : ℝ) + 1) / (2 * Real.pi) + r ≤ 1) (θ : ℝ) :
    (∃ p τ, τ ∈ Ioo (0 : ℝ) 1 ∧ L i θ = edgePoint u p τ ∧
        ∃ a : ℝ, 0 < a ∧ deriv (L i) θ = a • edgeVector u p) ∨
      ∃ p : Σ j : Fin k, Fin (m j + 1), ‖L i θ - vertices 1 u p.1 p.2‖ ≤ δ ∧
        ∀ w, 0 < inner ℝ (edgeVector u ⟨p.1, p.2 - 1⟩) w → 0 < inner ℝ (edgeVector u p) w →
          0 < inner ℝ (deriv (L i) θ) w := by
  obtain ⟨t, rfl⟩ : ∃ t, polygonAngle (m i) t = θ :=
    ⟨θ * ((m i : ℝ) + 1) / (2 * Real.pi), by unfold polygonAngle; field_simp⟩
  have hn : ‖L i (polygonAngle (m i) t) -
      polygonPoint (vertices 1 u) (polygonPosition m i t)‖ ≤ η := by
    rw [← polygonLoop_polygonAngle_eq_polygonPoint]
    exact hnear.1 i (polygonAngle (m i) t)
  set p : Σ j : Fin k, Fin (m j + 1) := ⟨i, polygonEdgeAt (m i) t⟩
  have hpt := polygonPoint_apply (vertices 1 u) i (polygonEdgeAt (m i) t) (Int.fract t)
  by_cases h : Int.fract t ∈ Ioo r (1 - r)
  · exact .inl ⟨p, Int.fract t, ⟨hL.pos.trans h.1, by linarith [h.2, hL.pos]⟩,
      hL.apply_eq_polygonPoint i (Ioo_subset_Icc_self h), _,
      div_pos (by positivity) Real.two_pi_pos, (hL.hasDerivAt i h).deriv⟩
  refine .inr ?_
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at h
  have hp := hδ p
  have h0 := Int.fract_nonneg t
  have h1 := Int.fract_lt_one t
  rcases h with h | h
  · refine ⟨p, (norm_sub_le_norm_sub_add_norm_sub _ (edgePoint u p (Int.fract t)) _).trans ?_,
      fun w w₁ w₂ => ?_⟩
    rotate_left
    · have hp' : polygonEdgeAt (m i) (⌊t⌋ : ℝ) = p.2 :=
        polygonEdgeAt_of_floor_eq (Int.floor_intCast _)
      refine inner_deriv_pos_near_vertex hnear i (z := ⌊t⌋) ?_ (by rw [hp']; exact w₁)
        (by rw [hp']; exact w₂)
      rw [Int.self_sub_floor, abs_of_nonneg h0]
      linarith
    have e : edgePoint u p (Int.fract t) - vertices 1 u p.1 p.2 =
        Int.fract t • edgeVector u p := by
      ext l
      simp [hpt, p, edgePoint, edgeVector]
      ring
    rw [e, norm_smul, Real.norm_of_nonneg h0]
    have := mul_le_mul_of_nonneg_right h (norm_nonneg (edgeVector u p))
    exact le_trans (add_le_add hn this) (by linarith)
  · refine ⟨⟨i, p.2 + 1⟩,
      (norm_sub_le_norm_sub_add_norm_sub _ (edgePoint u p (Int.fract t)) _).trans ?_,
      fun w w₁ w₂ => ?_⟩
    rotate_left
    · have hp' : polygonEdgeAt (m i) ((⌊t⌋ + 1 : ℤ) : ℝ) = p.2 + 1 := by
        rw [Int.cast_add, Int.cast_one, polygonEdgeAt_add_one,
          polygonEdgeAt_of_floor_eq (Int.floor_intCast _)]
      refine inner_deriv_pos_near_vertex hnear i (z := ⌊t⌋ + 1) ?_ (by rw [hp']; exact w₁)
        (by rw [hp']; exact w₂)
      push_cast
      rw [show t - (⌊t⌋ + 1) = Int.fract t - 1 by rw [← Int.self_sub_floor]; ring,
        abs_of_nonpos (by linarith)]
      linarith
    have e : edgePoint u p (Int.fract t) - vertices 1 u i (p.2 + 1) =
        (Int.fract t - 1) • edgeVector u p := by
      ext l
      simp [hpt, p, edgePoint, edgeVector]
      ring
    rw [e, norm_smul, Real.norm_of_nonpos (by linarith)]
    have := mul_le_mul_of_nonneg_right (show -(Int.fract t - 1) ≤ r by linarith)
      (norm_nonneg (edgeVector u p))
    exact le_trans (add_le_add hn this) (by linarith)

/-- The passage of a dart as a point of the polygons, and its place. -/
theorem dartPassage_mid (d : D.Dart) :
    dartPassage (fun c => mid (A c)) (fun c => mid (B c)) d = mid (passage A B d) :=
  IntPolygons.Draws.dartPassage_eq d

/-- **The frame of polygons that draw a code.**  Its link has the points and directions of the
polygons except near the vertices, it has a record of its plane diagram, and the middle of an edge
strictly between the passage of an outgoing dart and the next one lies on the arc at that dart. -/
theorem exists_polygonFrame (h : Draws D u A B ε) (o : D.Orientation)
    (ho : ∀ d, o.out d = true ↔ direction u A B ε d = 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (X : BarNatan.OrientedTangleDiagram []) (F : Knot.Frame X.toCode)
      (M : (D.toLinkDiagram o).Relabelling (X.toCode.1.toLinkDiagram X.toCode.2)),
      X.IsPlaneRecord F ∧
      FollowsPolygons u F.link δ ∧
      (∀ p τ, τ ∈ Icc δ (1 - δ) → edgePoint u p τ ∈ F.link.carrier) ∧
      ∀ (x : Fin D.numCrossings × Fin 4) (p : Σ j : Fin k, Fin (m j + 1)),
        (D.toLinkDiagram o).isOutgoing x = true →
        p.1 = (passage A B (D.slotDart o x)).1 →
        0 < gap 1 (passage A B (D.slotDart o x)) p →
        gap 1 (passage A B (D.slotDart o x)) p <
          gap 1 (passage A B (D.slotDart o x))
            (passage A B (D.edge (D.slotDart o x))) →
        ∃ q, F.toDrawing.LiesOn (M.point (.inl x)) q ∧
          F.link.toPeriodOne.curve q.1 q.2 = edgePoint u p (1 / 2) := by
  have hs : (0 : ℝ) < 1 := one_pos
  have hv := h.injOn_polygonPoint hs
  have hsh : ∀ p ∈ (univ : Set (Σ j : Fin k, Fin (m j + 1))) ×ˢ Ico (0 : ℝ) 1,
      ∀ q ∈ (univ : Set (Σ j : Fin k, Fin (m j + 1))) ×ˢ Ico (0 : ℝ) 1, p ≠ q →
      polygonShadow (polygonPoint (vertices 1 u) p) =
        polygonShadow (polygonPoint (vertices 1 u) q) →
        ∃ c, (p = mid (A c) ∧ q = mid (B c)) ∨ (p = mid (B c) ∧ q = mid (A c)) :=
    fun p hp q hq hne he => h.exists_passage hs hp.2 hq.2 hne he
  have hinj : Function.Injective (Sum.elim (fun c => mid (A c)) fun c => mid (B c)) := by
    have e : Sum.elim (fun c => mid (A c)) (fun c => mid (B c)) = mid ∘ Sum.elim A B := by
      ext x <;> cases x <;> rfl
    rw [e]
    exact Function.Injective.comp (fun p q e' => congrArg Prod.fst e') h.injective
  have hc : ∀ c, (mid (A c)).2 ∈ Ioo (0 : ℝ) 1 ∧ (mid (B c)).2 ∈ Ioo (0 : ℝ) 1 ∧
      polygonShadow (polygonPoint (vertices 1 u) (mid (A c))) =
        polygonShadow (polygonPoint (vertices 1 u) (mid (B c))) ∧
      polygonTurn (vertices 1 u) (mid (A c)).1 (mid (B c)).1 ≠ 0 ∧
      (D.oddOver c = true ↔ polygonPoint (vertices 1 u) (mid (A c)) 2 <
        polygonPoint (vertices 1 u) (mid (B c)) 2) := fun c => by
    obtain ⟨m0, m1, ht, -, hov⟩ := h.crossing c
    refine ⟨by norm_num [mid], by norm_num [mid], ?_, ?_, by simp [hov, h.height_lt hs c]⟩
    · simp only [polygonShadow, mid, (point_eq (A c) _).1, (point_eq (A c) _).2.1,
        (point_eq (B c) _).1, (point_eq (B c) _).2.1]
      have m0' : ((tail u (A c)).1 : ℝ) + (head u (A c)).1 =
          (tail u (B c)).1 + (head u (B c)).1 := by exact_mod_cast m0
      have m1' : ((tail u (A c)).2.1 : ℝ) + (head u (A c)).2.1 =
          (tail u (B c)).2.1 + (head u (B c)).2.1 := by exact_mod_cast m1
      exact Prod.ext (by linear_combination m0' / 2) (by linear_combination m1' / 2)
    · show polygonTurn (vertices 1 u) (A c) (B c) ≠ 0
      rw [polygonTurn_eq]
      exact mul_ne_zero (pow_ne_zero _ hs.ne') (Int.cast_ne_zero.2 ht)
  have hloops : D.loops = (Finset.univ.filter fun j : Fin k =>
      ∀ c, (mid (A c)).1.1 ≠ j ∧ (mid (B c)).1.1 ≠ j).card := by
    rw [h.loops, eq_comm, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _ hj
    obtain ⟨c, hc' | hc'⟩ := h.covered j
    exacts [(hj c).1 hc', (hj c).2 hc']
  have hreg : ∀ p ∈ (univ : Set (Σ j : Fin k, Fin (m j + 1))) ×ˢ Ico (0 : ℝ) 1,
      ∀ q ∈ (univ : Set (Σ j : Fin k, Fin (m j + 1))) ×ˢ Ico (0 : ℝ) 1, p ≠ q →
      polygonShadow (polygonPoint (vertices 1 u) p) =
        polygonShadow (polygonPoint (vertices 1 u) q) →
        0 < p.2 ∧ polygonTurn (vertices 1 u) p.1 q.1 ≠ 0 := fun p hp q hq hne he => by
    obtain ⟨c, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hsh p hp q hq hne he
    · exact ⟨(hc c).1.1, (hc c).2.2.2.1⟩
    · refine ⟨(hc c).2.1.1, ?_⟩
      rw [polygonTurn_swap]
      exact neg_ne_zero.2 (hc c).2.2.2.1
  obtain ⟨r₁, hr₁, H⟩ := exists_pos_forall_mem_Ioo (fun c => (hc c).1) (fun c => (hc c).2.1)
  -- the longest edge
  set S := ∑ p : Σ j : Fin k, Fin (m j + 1), ‖edgeVector u p‖
  have hS : 0 ≤ S := Finset.sum_nonneg fun p _ => norm_nonneg _
  -- the scale at which the velocity at a corner sees two edges only
  set M := ∑ j : Fin k, ((m j : ℝ) + 1)
  have hM : ∀ j, (m j : ℝ) + 1 ≤ M := fun j =>
    Finset.single_le_sum (f := fun j => (m j : ℝ) + 1) (fun _ _ => by positivity)
      (Finset.mem_univ j)
  obtain ⟨r, hr, hle, L, hL, hnear⟩ := exists_isRounding hv hreg
    (lt_min hr₁ (lt_min hδ (show 0 < δ / 2 / (S + 1) by positivity)))
    (show 0 < Real.pi / (M + 1) by positivity) (half_pos hδ)
  have hρ : ∀ j, Real.pi / (M + 1) * ((m j : ℝ) + 1) / (2 * Real.pi) + r ≤ 1 := fun j => by
    have h1 : ((m j : ℝ) + 1) / (M + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith [hM j])
    rw [show Real.pi / (M + 1) * ((m j : ℝ) + 1) / (2 * Real.pi) =
      ((m j : ℝ) + 1) / (M + 1) / 2 by field_simp]
    linarith [hL.lt]
  have hle₁ : r ≤ r₁ := hle.trans (min_le_left _ _)
  have hle₂ : r ≤ δ := hle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hle₃ : r ≤ δ / 2 / (S + 1) := hle.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hbound : ∀ p, r * ‖edgeVector u p‖ + δ / 2 ≤ δ := fun p => by
    have h1 : ‖edgeVector u p‖ ≤ S :=
      Finset.single_le_sum (f := fun p => ‖edgeVector u p‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_univ p)
    rw [le_div_iff₀ (by positivity)] at hle₃
    nlinarith
  obtain ⟨o', P, ho', hP, -⟩ :=
    hL.exists_presents hinj hc hsh (h.edge_spec hs) hloops (H r hle₁)
  have hdir : ∀ d, o.out d = true ↔
      dartDirection (vertices 1 u) (fun c => mid (A c)) (fun c => mid (B c)) ε d = 1 := fun d => by
    rw [h.dartDirection_eq hs]
    exact ho d
  have hm := hL.isMarking hinj hc hsh (h.edge_spec hs) hloops (H r hle₁) hP hdir
  let G : Knot.Frame ⟨D, o⟩ :=
    ⟨k, L, P, hP, _, _, hm, (Finite.equivFinOfCardEq hm.2.2.2.2.2.2.symm).symm⟩
  -- a middle of an edge on an arc
  have hlies : ∀ (x : Fin D.numCrossings × Fin 4) (p : Σ j : Fin k, Fin (m j + 1)),
      (D.toLinkDiagram o).isOutgoing x = true →
      p.1 = (passage A B (D.slotDart o x)).1 →
      0 < gap 1 (passage A B (D.slotDart o x)) p →
      gap 1 (passage A B (D.slotDart o x)) p <
        gap 1 (passage A B (D.slotDart o x)) (passage A B (D.edge (D.slotDart o x))) →
      ∃ q, G.toDrawing.LiesOn (.inl x) q ∧
        G.link.toPeriodOne.curve q.1 q.2 = edgePoint u p (1 / 2) := by
    intro x p hx hp1 hg hlt
    set d := D.slotDart o x with hd
    obtain ⟨j, e⟩ := p
    simp only at hp1
    subst hp1
    have hout : o.out d = true := by rw [hd, PD.out_slotDart]; exact hx
    have hτ : direction u A B ε d = 1 := (ho d).1 hout
    have hslot : x.2 = (D.toLinkDiagram o).outSlot x.1 (decide (x.2 = 1 ∨ x.2 = 3)) :=
      (Knot.Frame.out_slotDart_iff (X := ⟨D, o⟩) x).1 hout
    set N : ℝ := (m (passage A B d).1 : ℝ) + 1 with hN
    have hN0 : 0 < N := by positivity
    set g := gap 1 (passage A B d) ⟨_, e⟩ with hgdef
    set w : ℤ := ((e : ℕ) - ((passage A B d).2 : ℕ) : ℤ) / ((m (passage A B d).1 : ℤ) + 1)
    have hw : g + ((m (passage A B d).1 : ℤ) + 1) * w =
        ((e : ℕ) : ℤ) - ((passage A B d).2 : ℕ) := by
      simp only [hgdef, gap, one_mul, w]
      exact Int.emod_add_mul_ediv _ _
    have hw' : (g : ℝ) + N * w = ((e : ℕ) : ℝ) - ((passage A B d).2 : ℕ) := by
      rw [hN]
      exact_mod_cast hw
    have hsp : SameParam (G.toDrawing.strand (x.1, decide (x.2 = 1 ∨ x.2 = 3))).1 (G.comp d)
        (2 * Real.pi * (G.toDrawing.strand (x.1, decide (x.2 = 1 ∨ x.2 = 3))).2) (G.par d) := by
      rw [← D.isOver_slotDart o x]
      exact G.sameParam_strand d
    obtain ⟨hs₁, n₀, hn₀⟩ := hsp
    set σ := (G.toDrawing.strand (x.1, decide (x.2 = 1 ∨ x.2 = 3))).2
    have hpar : G.par d = 2 * Real.pi * (((passage A B d).2 : ℕ) + 1 / 2) / N := by
      show polygonAngle (m (dartPassage (fun c => mid (A c)) (fun c => mid (B c)) d).1.1)
        (polygonPlace (dartPassage (fun c => mid (A c)) (fun c => mid (B c)) d)) = _
      rw [dartPassage_mid, polygonPlace_mid]
      rfl
    have hσ : σ = (((passage A B d).2 : ℕ) + 1 / 2) / N + n₀ := by
      rw [hpar] at hn₀
      field_simp at hn₀ ⊢
      linear_combination hn₀
    refine ⟨((passage A B d).1, (((e : ℕ) : ℝ) + 1 / 2) / N), ?_, ?_⟩
    · refine ⟨?_, (g : ℝ) / N, div_pos (Int.cast_pos.2 hg) hN0, ⟨w - n₀, ?_⟩, fun η hη hdp => ?_⟩
      · refine Eq.trans ?_ hs₁.symm
        show _ = (dartPassage (fun c => mid (A c)) (fun c => mid (B c)) d).1.1
        rw [dartPassage_mid]
        rfl
      · rw [if_pos hslot]
        show _ = σ + _ + _
        rw [hσ]
        push_cast
        field_simp
        linear_combination -2 * hw'
      · rw [if_pos hslot] at hdp
        change G.link.toPeriodOne.IsDoublePoint ((passage A B d).1, σ + 1 * η) at hdp
        obtain ⟨⟨c', b⟩, hz⟩ := G.toDrawing.exists_strand_of_isDoublePoint hdp
        obtain ⟨hi, n₁, hn₁⟩ := G.link.toPeriodOne.eq_imp _ _ _ _ hz
        set d' := D.slotDart o (c', if b then 1 else 0)
        have hi' : (dartPassage (fun c => mid (A c)) (fun c => mid (B c)) d').1.1 =
            (passage A B d).1 := hi
        rw [dartPassage_mid] at hi'
        have hi'' : (passage A B d').1 = (passage A B d).1 := hi'
        have hpar' : Int.fract (G.par d' / (2 * Real.pi)) + n₁ =
            σ + 1 * η := hn₁.symm
        have hG' : G.par d' / (2 * Real.pi) = (((passage A B d').2 : ℕ) + 1 / 2) / N := by
          show polygonAngle (m (dartPassage (fun c => mid (A c)) (fun c => mid (B c)) d').1.1)
            (polygonPlace (dartPassage (fun c => mid (A c)) (fun c => mid (B c)) d')) / _ = _
          rw [dartPassage_mid, polygonPlace_mid]
          show polygonAngle (m (passage A B d').1) (((passage A B d').2 : ℕ) + 1 / 2) / _ = _
          have hmN : ((m (passage A B d').1 : ℝ) + 1) = N := by rw [hi'', hN]
          rw [polygonAngle, hmN]
          field_simp
        -- the number of edges to the other passage is a whole number up to that of the middle
        obtain ⟨z, hz'⟩ : ∃ z : ℤ, η * N = ((passage A B d').2 : ℕ) -
            ((passage A B d).2 : ℕ) + z * N := by
          refine ⟨n₁ - n₀ - ⌊G.par d' / (2 * Real.pi)⌋, ?_⟩
          rw [← Int.self_sub_floor] at hpar'
          generalize ⌊G.par d' / (2 * Real.pi)⌋ = F' at hpar' ⊢
          rw [hσ, hG'] at hpar'
          push_cast
          field_simp at hpar'
          linear_combination -(1 / 2 : ℝ) * hpar'
        set x' : ℤ := ((passage A B d').2 : ℕ) - ((passage A B d).2 : ℕ) +
          z * ((m (passage A B d).1 : ℤ) + 1) with hx'
        have hx'R : (x' : ℝ) = η * N := by
          rw [hz', hx', hN]
          push_cast
          ring
        have hηg : η * N ≤ g := (le_div_iff₀ hN0).1 hη.2
        have hx0 : 0 < x' := by exact_mod_cast hx'R ▸ mul_pos hη.1 hN0
        have hxg : x' ≤ g := by exact_mod_cast hx'R ▸ hηg
        have hgN : g < (m (passage A B d).1 : ℤ) + 1 := Int.emod_lt_of_pos _ (by positivity)
        have hgap : gap 1 (passage A B d) (passage A B d') = x' := by
          rw [gap, one_mul, ← Int.emod_eq_of_lt hx0.le (hxg.trans_lt hgN)]
          exact (Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (by
            rw [hx', show (((passage A B d').2 : ℕ) : ℤ) - ((passage A B d).2 : ℕ) -
              ((((passage A B d').2 : ℕ) : ℤ) - ((passage A B d).2 : ℕ) +
                z * ((m (passage A B d).1 : ℤ) + 1)) =
              ((m (passage A B d).1 : ℤ) + 1) * (-z) by ring]
            exact Int.mul_emod_right _ _))
        obtain ⟨-, -, -, hall⟩ := h.next d
        rw [hτ] at hall
        have hor : passage A B d' = A d'.1 ∨ passage A B d' = B d'.1 := by
          unfold passage
          split
          exacts [.inl rfl, .inr rfl]
        rcases hor with hp | hp <;> rw [hp] at hgap hi''
        · rcases (hall d'.1).1 with h' | h' | h' <;> first | exact h' hi'' | omega
        · rcases (hall d'.1).2 with h' | h' | h' <;> first | exact h' hi'' | omega
    · show L (passage A B d).1 (2 * Real.pi * ((((e : ℕ) : ℝ) + 1 / 2) / N)) = _
      have := hL.apply_polygonPlace (p := mid ⟨(passage A B d).1, e⟩)
        ⟨by simp only [mid]; linarith [hL.lt], by simp only [mid]; linarith [hL.lt]⟩
      rw [← mul_div_assoc]
      simp only [mid] at this
      exact this
  have hmem : ∀ p τ, r ≤ τ → r ≤ 1 - τ → edgePoint u p τ ∈ L.carrier := fun p τ h₁ h₂ =>
    mem_iUnion.2 ⟨p.1, polygonAngle (m p.1) (polygonPlace (p, τ)),
      hL.apply_polygonPlace (p := (p, τ)) ⟨h₁, by linarith⟩⟩
  have hfar : ∀ p {x : ℝ}, δ ≤ x * ‖edgeVector u p‖ → r ≤ x := fun p x h => by
    by_contra! hx
    nlinarith [hbound p, norm_nonneg (edgeVector u p)]
  obtain ⟨T, hT⟩ := BarNatan.OrientedTangleDiagram.exists_toCode_eq D o
  have hcode : (⟨D, o⟩ : Σ P : PD, P.Orientation) = T.toCode := by
    rw [hT]
    congr 1
    obtain ⟨out, he, hop, dir⟩ := o
    congr 1
    funext l
    exact absurd l.2 (by simp [h.loops])
  suffices key : ∀ (C : Σ P : PD, P.Orientation) (F : Knot.Frame C)
      (M : (D.toLinkDiagram o).Relabelling (C.1.toLinkDiagram C.2)), C = T.toCode →
      FollowsPolygons u F.link δ →
      (∀ p τ, τ ∈ Icc δ (1 - δ) → edgePoint u p τ ∈ F.link.carrier) →
      (∀ (x : Fin D.numCrossings × Fin 4) (p : Σ j : Fin k, Fin (m j + 1)),
        (D.toLinkDiagram o).isOutgoing x = true →
        p.1 = (passage A B (D.slotDart o x)).1 →
        0 < gap 1 (passage A B (D.slotDart o x)) p →
        gap 1 (passage A B (D.slotDart o x)) p <
          gap 1 (passage A B (D.slotDart o x))
            (passage A B (D.edge (D.slotDart o x))) →
        ∃ q, F.toDrawing.LiesOn (M.point (.inl x)) q ∧
          F.link.toPeriodOne.curve q.1 q.2 = edgePoint u p (1 / 2)) → _ from
    key _ G (Canon.LinkHomology.identityRelabelling _) hcode
      ⟨fun i θ => exists_edgePoint_or_near_vertex hL hnear hbound i (hρ i) θ,
        fun p τ h₁ h₂ => hmem p τ (hfar p h₁) (hfar p h₂)⟩
      (fun p τ hτ => hmem p τ (by linarith [hτ.1]) (by linarith [hτ.2]))
      hlies
  intro C F M hC h₁ h₂ h₃
  subst hC
  exact ⟨T.ofFrame F, T.frameOfFrame F, M,
    BarNatan.OrientedTangleDiagram.isPlaneRecord_ofFrame T F, h₁, h₂, h₃⟩

end FarFloer.HaydenSundberg

end
