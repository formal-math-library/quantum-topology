/-
Runs that only split edges.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.SafeRuns
import Canon.Lemmas.FloerApplications.HaydenSundberg.SupportedRun

/-!
# Runs that split edges

A vertex put strictly between the ends of an edge leaves the polygons as point sets alone, so it
needs no comparison with the other edges and no safe triangle.

## Main results

* `FarFloer.HaydenSundberg.IsRoundedWithin.of_splits`: runs that only split edges keep embedded
  polygons embedded, their carrier in `U` and the class in `U`.
-/

open scoped Manifold
open Set Knot Knot.PolygonChain PolyLink

noncomputable section

namespace FarFloer.HaydenSundberg

/-- The point `C` is strictly between `A` and `B`. -/
def betweenB (A B C : Point) : Bool :=
  decide (vecProd (diff B A) (diff C A) = (0, 0, 0)) &&
    (ltB 0 (dot (diff C A) (diff B A)) &&
      ltB (dot (diff C A) (diff B A)) (dot (diff B A) (diff B A)))

/-- The steps put vertices inside edges and lead from `S` to `T`. -/
def splitsB : List Step → List (List Point) → List (List Point) → Bool
  | [], S, T => decide (S = T)
  | .insert i k C :: steps, S, T =>
    match rotateBy k (S.getD i []) with
    | A :: B :: l => andCase (betweenB A B C) (splitsB steps (S.set i (A :: C :: B :: l)) T)
    | _ => false
  | .delete _ _ :: _, _, _ => false

variable {n : ℕ} {s : ℝ}

/-- A point between two integer points is inside their segment. -/
theorem mem_openSegment_of_betweenB (hs : 0 < s) {A B C : Point} (h : betweenB A B C = true) :
    point s C ∈ openSegment ℝ (point s A) (point s B) := by
  simp only [betweenB, Bool.and_eq_true, decide_eq_true_eq, ltB_eq_decide, vecProd, dot, diff,
    Prod.mk.injEq] at h
  obtain ⟨⟨e₀, e₁, e₂⟩, hu, hd⟩ := h
  rify at e₀ e₁ e₂ hu hd
  refine mem_openSegment_iff.2 ⟨_ / _, div_pos hu (hu.trans hd),
    (div_lt_one (hu.trans hd)).2 hd, ?_⟩
  revert hu hd
  generalize hU : ((C.1 : ℝ) - A.1) * (B.1 - A.1) + ((C.2.1 : ℝ) - A.2.1) * (B.2.1 - A.2.1) +
    ((C.2.2 : ℝ) - A.2.2) * (B.2.2 - A.2.2) = u
  generalize hD : ((B.1 : ℝ) - A.1) * (B.1 - A.1) + ((B.2.1 : ℝ) - A.2.1) * (B.2.1 - A.2.1) +
    ((B.2.2 : ℝ) - A.2.2) * (B.2.2 - A.2.2) = d
  intro hu hd
  have := (hu.trans hd).ne'
  apply ext3 <;> simp only [lineMap_apply', point_zero, point_one, point_two] <;>
    field_simp <;> subst hU hD
  · linear_combination (((B.2.2 : ℝ) - A.2.2) * e₁ - ((B.2.1 : ℝ) - A.2.1) * e₂)
  · linear_combination (((B.1 : ℝ) - A.1) * e₂ - ((B.2.2 : ℝ) - A.2.2) * e₀)
  · linear_combination (((B.2.1 : ℝ) - A.2.1) * e₀ - ((B.1 : ℝ) - A.1) * e₁)

/-- **A run that only splits edges keeps the class in `U`.** -/
theorem IsRoundedWithin.of_splits (hs : 0 < s) {U : Set (EuclideanSpace ℝ (Fin 3))}
    (hU : IsOpen U) : ∀ {steps : List Step} {S T : List (List Point)}, S.length = n →
      (polyLink n s S).Embedded → (polyLink n s S).carrier ⊆ U → splitsB steps S T = true →
      T.length = n ∧ (polyLink n s T).Embedded ∧ (polyLink n s T).carrier ⊆ U ∧
        ∀ L, IsRoundedWithin U (polyLink n s S) L → IsRoundedWithin U (polyLink n s T) L
  | [], S, T, hlen, hS, hc, h => by
    obtain rfl : S = T := of_decide_eq_true h
    exact ⟨hlen, hS, hc, fun L hL => hL⟩
  | .delete _ _ :: _, _, _, _, _, _, h => by simp [splitsB] at h
  | .insert i k C :: steps, S, T, hlen, hS, hc, h => by
    simp only [splitsB, rotateBy_eq] at h
    split at h
    · rename_i A B l hrot
      simp only [andCase_eq, Bool.and_eq_true] at h
      obtain ⟨j, rfl, hr⟩ := exists_component hlen hrot
      have hC := mem_openSegment_of_betweenB hs h.1
      have htri : triangle (point s A) (point s B) (point s C) ⊆
          segment ℝ (point s A) (point s B) := by
        rintro x ⟨a, b, c, ha, hb, hc', habc, rfl⟩
        obtain ⟨u, v, hu, hv, huv, huvC⟩ := openSegment_subset_segment ℝ _ _ hC
        refine ⟨a + c * u, b + c * v, by positivity, by positivity, ?_, ?_⟩
        · linear_combination habc + c * huv
        · rw [← huvC]; module
      have hAB : segment ℝ (point s A) (point s B) ⊆ U := fun y hy =>
        hc ⟨(point s A, point s B),
          ⟨j, (mem_edgeList_of_isRotated hr).2 (by simp [edgeList_cons_cons])⟩, hy⟩
      have e : polyLink n s (S.set j (A :: C :: B :: l)) = Function.update (polyLink n s S) j
          (point s A :: point s C :: point s B :: l.map (point s)) := polyLink_set hlen j _
      obtain ⟨g1, g2, g3, g4⟩ := of_splits hs hU (by simpa using hlen)
        (e ▸ hS.insert_of_mem_openSegment hr hC) (by
          rw [e]
          refine carrier_update_subset hc fun x hx => ?_
          rw [edgeList_cons_cons_cons] at hx
          rcases List.mem_cons.1 hx with rfl | hx
          · exact ((segment_left_subset_triangle _ _ _).trans htri).trans hAB
          rcases List.mem_cons.1 hx with rfl | hx
          · exact ((segment_right_subset_triangle _ _ _).trans htri).trans hAB
          · refine fun y hy => hc ⟨x, ⟨j, (mem_edgeList_of_isRotated hr).2 ?_⟩, hy⟩
            rw [List.map_cons, List.map_cons, edgeList_cons_cons]
            exact List.mem_cons_of_mem _ hx) h.2
      exact ⟨g1, g2, g3, fun L hL =>
        g4 L (e ▸ hL.insert hU hS hc hr (Or.inl hC) (htri.trans hAB))⟩
    · simp at h

end FarFloer.HaydenSundberg

end
