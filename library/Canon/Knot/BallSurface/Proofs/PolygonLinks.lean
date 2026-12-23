/-
Integer polygons as embedded polygonal links.
-/
import Canon.Lemmas.Diagram.NumberedUnique.IntegerPolygons
import Canon.Lemmas.Knot.PolygonChain.Isotopy

/-!
# Integer polygons as polygonal links

Lists of integer points and functions on finite sets of indices describe the same polygonal links.
Polygons that meet themselves nowhere make an embedded link.

## Main definitions

* `FarFloer.HaydenSundberg.twoLoops`: the code of two circles without crossings.

## Main results

* `FarFloer.HaydenSundberg.polyLink_eq_ofFn`
* `FarFloer.HaydenSundberg.embedded_of_injOn_polygonPoint`
-/

noncomputable section

open Diagram Diagram.IntPolygons Knot.PolygonChain Set

namespace FarFloer.HaydenSundberg

/-- The code of two circles without crossings. -/
def twoLoops : PD where
  numCrossings := 0
  edge := id
  edge_edge d := d.1.elim0
  edge_ne d := d.1.elim0
  isOver _ := true
  isOver_rot c := c.elim0
  loops := 2

/-- Integer lists as a polygonal link in the unit one. -/
theorem polyLink_eq_ofFn {k : ℕ} {m : Fin k → ℕ}
    {u : (j : Fin k) → Fin (m j + 1) → ℤ × ℤ × ℤ} {S : List (List Point)}
    (h : ∀ j : Fin k, S.getD j [] = List.ofFn (u j)) :
    polyLink k 1 S = fun j => List.ofFn (vertices 1 u j) := by
  funext j
  simp only [polyLink, h j, List.map_ofFn]
  congr 1

/-- Polygons with at least three vertices that meet themselves nowhere make an embedded link. -/
theorem embedded_of_injOn_polygonPoint {k : ℕ} {m : Fin k → ℕ} (hm : ∀ j, 2 ≤ m j)
    {v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3)}
    (h : InjOn (polygonPoint v) ((univ : Set (Σ j : Fin k, Fin (m j + 1))) ×ˢ Ico (0 : ℝ) 1)) :
    PolyLink.Embedded fun j => List.ofFn (v j) := by
  have hvert : ∀ j a, polygonPoint v (⟨j, a⟩, 0) = v j a := fun j a => by
    simp [polygonPoint_eq]
  have heq : ∀ i a j b, v i a = v j b → (⟨i, a⟩ : Σ j : Fin k, Fin (m j + 1)) = ⟨j, b⟩ :=
    fun i a j b e => (Prod.mk.inj (h ⟨mem_univ _, le_rfl, one_pos⟩ ⟨mem_univ _, le_rfl, one_pos⟩
      (((hvert i a).trans e).trans (hvert j b).symm))).1
  refine ⟨fun j => by simpa using hm j, fun j => List.nodup_ofFn.2 fun a b e => by
      simpa using heq j a j b e, fun i j hij x hx hy => ?_, ?_⟩
  · obtain ⟨a, rfl⟩ := List.mem_ofFn.1 hx
    obtain ⟨b, hb⟩ := List.mem_ofFn.1 hy
    exact hij (congrArg Sigma.fst (heq i a j b hb.symm))
  -- a point of a closed edge is a point of the half-open parametrisation
  have hedge : ∀ e ∈ PolyLink.edges (fun j => List.ofFn (v j)), ∀ x ∈ segment ℝ e.1 e.2,
      ∃ (j : Fin k) (a : Fin (m j + 1)), e = (v j a, v j (a + 1)) ∧
        (x = e.2 ∨ ∃ t ∈ Ico (0 : ℝ) 1, x = polygonPoint v (⟨j, a⟩, t) ∧ (t = 0 → x = e.1)) := by
    rintro e ⟨j, he⟩ x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.1 he
    have hr' : r < m j + 1 := by
      simpa only [PolyLink.length_edgeList, List.length_ofFn] using hr
    have hget : (PolyLink.edgeList (List.ofFn (v j)))[r] =
        (v j ⟨r, hr'⟩, v j (⟨r, hr'⟩ + 1)) := by
      simp only [PolyLink.edgeList, List.getElem_zip, List.getElem_rotate, List.getElem_ofFn,
        List.length_ofFn, Prod.mk.injEq, true_and]
      exact congrArg (v j) (Fin.ext (by simp [Fin.val_add]))
    simp only at hr hx ⊢
    rw [hget] at hx ⊢
    refine ⟨j, ⟨r, hr'⟩, rfl, ?_⟩
    obtain ⟨s, t, hs, ht, hst, rfl⟩ := hx
    rcases hs.lt_or_eq with hs | rfl
    · refine Or.inr ⟨t, ⟨ht, by linarith⟩, ?_, fun h0 => ?_⟩
      · rw [polygonPoint_eq, show (1 : ℝ) - t = s by linarith]
      · rw [h0, show s = 1 by linarith, one_smul, zero_smul, add_zero]
    · exact Or.inl (by rw [show t = 1 by linarith, one_smul, zero_smul, zero_add])
  intro e he e' he' hne x hx hx'
  obtain ⟨i, a, rfl, hx⟩ := hedge e he x hx
  obtain ⟨j, b, rfl, hx'⟩ := hedge e' he' x hx'
  rcases hx with rfl | ⟨t, ht, hxt, ht0⟩ <;> rcases hx' with hx' | ⟨t', ht', hxt', ht0'⟩
  · exact ⟨Or.inr rfl, Or.inr hx'⟩
  · obtain ⟨-, rfl⟩ := Prod.mk.inj (h ⟨mem_univ _, le_rfl, one_pos⟩ ⟨mem_univ _, ht'⟩
      ((hvert i (a + 1)).trans hxt'))
    exact ⟨Or.inr rfl, Or.inl (ht0' rfl)⟩
  · obtain ⟨-, rfl⟩ := Prod.mk.inj (h ⟨mem_univ _, ht⟩ ⟨mem_univ _, le_rfl, one_pos⟩
      ((hxt.symm.trans hx').trans (hvert j (b + 1)).symm))
    exact ⟨Or.inl (ht0 rfl), Or.inr hx'⟩
  · obtain ⟨e₁, -⟩ := Prod.mk.inj (h ⟨mem_univ _, ht⟩ ⟨mem_univ _, ht'⟩ (hxt.symm.trans hxt'))
    cases e₁
    exact absurd rfl hne

end FarFloer.HaydenSundberg

end
