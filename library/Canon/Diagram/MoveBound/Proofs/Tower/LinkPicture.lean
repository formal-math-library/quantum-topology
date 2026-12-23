/-
A polygon with few vertices near every connected diagram of a link.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.EventFamily
import Canon.Diagram.MoveBound.Proofs.Tower.KinkedCrossingless
import Canon.Diagram.MoveBound.Proofs.Tower.LayeredDrawing
import Canon.Diagram.MoveBound.Proofs.Tower.Rounding
import Canon.Diagram.MoveBound.Proofs.Tower.TopCorner
import Canon.Diagram.PlaneConnected
import Canon.Lemmas.Diagram.PlanarityCriterion
import Canon.Lemmas.Diagram.PresentsConnected
import Canon.Lemmas.Diagram.MeetsConnected
import Canon.Lemmas.Diagram.Realization.Straight

/-!
# A polygon near a diagram

A connected diagram of a link with at least one crossing is plane isotopic to the rounding of
polygons with polynomially many vertices, lying along a layered drawing of a code of the diagram
which has an outer dart of the diagram at the top.  A diagram without crossings first gets a
kink.

## Main results

* `LowDimensionalTopology.Tower.exists_polygon_of_diagram`: the polygons.
* `LowDimensionalTopology.Tower.exists_polygon_joinedWithin`: the same for every connected diagram, after at
  most one move.
-/

open Diagram Diagram.PlaneDiagram Diagram.PD Diagram.Realization Reidemeister

noncomputable section

namespace LowDimensionalTopology.Tower

variable {k : ℕ}

/-- A connected diagram has a component, and any two are joined by a chain of components each
meeting the next. -/
theorem pos_and_meetsConnected_of_isConnected {A : PlaneDiagram k} (hA : A.IsConnected) :
    0 < k ∧ A.MeetsConnected := by
  have hcl : ∀ i, IsClosed (Set.range (A i)) := fun i => by
    rw [← (A.periodic i).image_Icc (by positivity : (0 : ℝ) < 2 * Real.pi) 0]
    exact (isCompact_Icc.image (A.contDiff i).continuous).isClosed
  obtain ⟨⟨i₀⟩, h⟩ := (isConnected_iUnion_iff_reflTransGen
    (fun i => isConnected_range (A.contDiff i).continuous) hcl).1 hA
  refine ⟨i₀.pos, fun i j => Relation.ReflTransGen.mono ?_ _ _ (h i j)⟩
  rintro _ _ ⟨_, ⟨s, hs⟩, ⟨t, ht⟩⟩
  exact ⟨s, t, hs.trans ht.symm⟩

/-- In a connected diagram with a crossing every component runs through a crossing. -/
theorem exists_mem_crossings_of_isConnected {A : PlaneDiagram k} (hA : A.IsConnected)
    (hpos : 0 < A.crossingNumber) (i : Fin k) : ∃ t, A i t ∈ A.crossings := by
  obtain ⟨x, hx⟩ : A.crossings.Nonempty := Set.nonempty_of_ncard_ne_zero hpos.ne'
  obtain ⟨a, b, u, w, hu, hw, hne⟩ := id hx
  have key : ∀ b, Relation.ReflTransGen A.Meets i b → b = i ∨ ∃ t, A i t ∈ A.crossings := by
    intro b hb
    induction hb with
    | refl => exact Or.inl rfl
    | @tail b c _ hbc ih =>
      rcases ih with rfl | ih
      · obtain ⟨s, t, hst⟩ := hbc
        rcases eq_or_ne c b with hcb | hcb
        · exact Or.inl hcb
        · exact Or.inr ⟨s, b, c, s, t, rfl, hst.symm, fun h => hcb h.1.symm⟩
      · exact Or.inr ih
  rcases key a ((pos_and_meetsConnected_of_isConnected hA).2 i a) with rfl | h
  exacts [⟨u, hu ▸ hx⟩, h]

/-- **Polygons near a diagram.**  A connected diagram with `c ≥ 1` crossings is plane isotopic to
a rounding of polygons with at most `240 c ^ 3` vertices together. -/
theorem exists_polygon_of_diagram {A : PlaneDiagram k} (hA : A.IsConnected)
    (hpos : 0 < A.crossingNumber) :
    ∃ (m : ℕ) (v : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)) (D : PlaneDiagram k), 4 ≤ m ∧
      k * m ≤ 240 * A.crossingNumber ^ 3 ∧ IsEmbedded (cyclicNext (Fin k) m) v ∧
      Regular (cyclicNext (Fin k) m) v ∧ IsRoundingOf D v ∧ A.PlaneIsotopic D := by
  classical
  obtain ⟨P, o, comp, par, hm⟩ := exists_presents A
  have hnum : P.numCrossings = A.crossingNumber := hm.numCrossings_eq
  obtain ⟨hk, hmeets⟩ := pos_and_meetsConnected_of_isConnected hA
  have hall := exists_mem_crossings_of_isConnected hA hpos
  have hloops : P.loops = 0 := by
    rw [hm.2.2.2.2.2.2]
    exact Nat.card_eq_zero.2 (Or.inl ⟨fun i => (hall i.1).elim fun t ht => i.2 t ht⟩)
  obtain ⟨⟨c, i⟩, hd₀⟩ := exists_isOuterDart hm hk hall
  obtain ⟨H, path, corner, turn, hd, hsum, hci, hci3, hci1, hci2, htop⟩ :=
    exists_drawing_top P.edge_edge P.edge_ne
      (fun z hz hk => hm.isPlanar.exists_flow_potential z hz hk) c i
  obtain ⟨M, hM⟩ : ∃ M, M + 1 = 120 * P.numCrossings ^ 2 :=
    ⟨120 * P.numCrossings ^ 2 - 1, Nat.sub_add_cancel (by nlinarith)⟩
  set path' : P.Dart → List (ℝ × ℝ) := fun d => (path d).map realPoint
  obtain ⟨v, e, hv⟩ := exists_polygon_of_drawing (M := M) hm hall
    (hd.isDrawing P : P.IsDrawing path') (by simpa [path', hM] using hsum)
  obtain ⟨D, hD⟩ := exists_isRoundingOf hv.regular hv.embedded
  -- the ends at the top
  have hhead : ∀ {d : P.Dart} {Q : ℤ × ℤ}, (path d).head? = some Q →
      (path' d).headI = realPoint Q := fun h => headI_map_realPoint h
  have e₀ : (path' (c, i)).headI = realPoint (2, H) ∧
      (path' (c, i)).tail.headI = realPoint (0, H - 1) := by
    rcases hp : path (c, i) with - | ⟨a, - | ⟨b, l⟩⟩ <;> rw [hp] at hci <;> simp at hci
    simp [path', hp, hci]
  have e₃ : (path' (c, i + 3)).headI = realPoint (4, H) ∧
      (path' (c, i + 3)).tail.headI = realPoint (6, H - 1) := by
    rcases hp : path (c, i + 3) with - | ⟨a, - | ⟨b, l⟩⟩ <;> rw [hp] at hci3 <;> simp at hci3
    simp [path', hp, hci3]
  have e₁ := hhead hci1
  have e₂ := hhead hci2
  have hopp : P.opp (c, i) = (c, i + 2) := rfl
  have hopp3 : P.opp (c, i + 3) = (c, i + 1) := by
    show ((c, i + 3 + 2) : P.Dart) = _
    rw [add_assoc, show (3 : ZMod 4) + 2 = 1 from rfl]
  have hwest : IsTopEnd path' H 1 (c, i) := by
    simp only [IsTopEnd, hopp, e₀, e₂, realPoint]
    norm_num
  have heast : IsTopEnd path' H (-1) (c, i + 3) := by
    simp only [IsTopEnd, hopp3, e₃, e₁, realPoint]
    norm_num
  have hle : ∀ d, ∀ Q ∈ path' d, Q.2 ≤ (H : ℝ) ∧ (Q.2 = (H : ℝ) →
      Q = (path' (c, i)).headI ∨ Q = (path' (c, i + 3)).headI) := by
    intro d Q hQ
    obtain ⟨R, hR, rfl⟩ := List.mem_map.1 hQ
    refine ⟨by simpa [realPoint] using hd.level_le d R hR, fun h => ?_⟩
    rw [e₀.1, e₃.1]
    exact (htop d R hR (by simpa [realPoint] using h)).imp (congrArg realPoint)
      (congrArg realPoint)
  have hseg : ∀ d r (hr : r + 1 < (path' d).length),
      (path' d)[r].2 < H ∨ (path' d)[r + 1].2 < H := by
    intro d r hr
    simp only [path', List.length_map] at hr
    simp only [path', List.getElem_map, realPoint, Int.cast_lt]
    have hi := pair_infix_getElem (path d) r hr
    have h₁ := hd.level_le d _ (List.getElem_mem (by omega : r < (path d).length))
    have h₂ := hd.level_le d _ (List.getElem_mem hr)
    rcases hd.step d _ _ hi with g | g <;> omega
  have hMpos : 0 < M := by nlinarith
  obtain ⟨D', comp', par', hiso, hm', hd₀'⟩ :=
    exists_isOuterDart_of_top hMpos hv hloops hwest heast hle hseg hD
  refine ⟨M + 1, v, D, by nlinarith, ?_, hv.embedded, hv.regular, hD,
    (planeIsotopic_of_isOuterDart hm hm' hmeets hk hd₀ hd₀').trans hiso.symm⟩
  have hkc : k ≤ 2 * P.numCrossings := by
    have hsurj : Function.Surjective fun p : P.Crossing × Fin 2 =>
        (e (p.1, ((p.2 : ℕ) : ZMod 4))).1 := by
      intro j
      obtain ⟨c', g | g⟩ := hv.meets j
      exacts [⟨(c', 0), by simpa using g⟩, ⟨(c', 1), by simpa using g⟩]
    simpa [mul_comm] using Fintype.card_le_of_surjective _ hsurj
  rw [hM, ← hnum]
  calc k * (120 * P.numCrossings ^ 2) ≤ 2 * P.numCrossings * (120 * P.numCrossings ^ 2) :=
        Nat.mul_le_mul_right _ hkc
    _ = 240 * P.numCrossings ^ 3 := by ring

/-- **Polygons near every diagram.**  A connected diagram with `c` crossings is joined within one
move to a rounding of polygons with at most `(20 (c + 2)) ^ 4` vertices together. -/
theorem exists_polygon_joinedWithin {A : PlaneDiagram k} (hA : A.IsConnected) :
    ∃ (m : ℕ) (v : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)) (E : PlaneDiagram k), 4 ≤ m ∧
      k * m ≤ (20 * (A.crossingNumber + 2)) ^ 4 ∧ IsEmbedded (cyclicNext (Fin k) m) v ∧
      Regular (cyclicNext (Fin k) m) v ∧ IsRoundingOf E v ∧ JoinedWithin 1 A E := by
  rcases Nat.eq_zero_or_pos A.crossingNumber with h0 | hpos
  · obtain ⟨B, hB, hBpos, hB2, hAB⟩ := exists_joinedWithin_crossingNumber_pos hA h0
    obtain ⟨m, v, D, hm, hkm, he, hr, hD, hiso⟩ := exists_polygon_of_diagram hB hBpos
    refine ⟨m, v, D, hm, hkm.trans ?_, he, hr, hD,
      hAB.trans (joinedWithin_of_planeIsotopic hiso 0)⟩
    rw [h0]
    calc 240 * B.crossingNumber ^ 3 ≤ 240 * 2 ^ 3 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hB2 3)
      _ ≤ _ := by norm_num
  · obtain ⟨m, v, D, hm, hkm, he, hr, hD, hiso⟩ := exists_polygon_of_diagram hA hpos
    refine ⟨m, v, D, hm, hkm.trans ?_, he, hr, hD, joinedWithin_of_planeIsotopic hiso 1⟩
    generalize A.crossingNumber = n
    calc 240 * n ^ 3 ≤ 20 ^ 4 * (n + 2) ^ 4 := Nat.mul_le_mul (by norm_num)
          ((Nat.pow_le_pow_left (by omega) 3).trans (Nat.pow_le_pow_right (by omega) (by norm_num)))
      _ = (20 * (n + 2)) ^ 4 := (mul_pow _ _ _).symm

end LowDimensionalTopology.Tower
