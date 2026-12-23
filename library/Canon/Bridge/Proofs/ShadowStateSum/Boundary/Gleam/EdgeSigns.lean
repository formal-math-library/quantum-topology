/-
The side coordinates that vanish on two triangles at an edge.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Gleam.EdgeLog
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Gleam.SectorFrame

/-!
# Signs at an edge

At an edge in two triangles, both in the sheet of a frame, every side coordinate vanishes in the
star of the edge on just these two.  At an edge in three triangles, one of them in the sheet, each
of the other two has its sign, and the coordinate of one is positive on the other, with sign.

## Main results

* `Canon.ShadowRow.IsSetting.sideCoord_eq_zero_iff_of_two`: two triangles.
* `Canon.ShadowRow.IsSetting.exists_sign_of_three`: three triangles.
-/

open Set Metric Filter Geometry Geometry.SimplicialComplex Canon Canon.Ends Canon.GluingSpines
open Topology
open HandleCalculus HandleCalculus.LineField
open Canon.CraneYetter (sideSign)

noncomputable section

namespace Canon.ShadowRow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {W : SimplicialComplex ℝ E} {oW : W.Orientation 4} {X : Set E}
  {T K : SimplicialComplex ℝ E} {g : E → (Fin 4 → ℝ) → E}
  {κ : Fin 3} {A : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ} {σ : ℝ} {v w x z : E} {e t r : Finset E}

variable (h : IsSetting oW X T K g) (hA : IsSheetFrame X (g v) κ A) (he : e.card = 2)
  (hve : v ∈ e)

include h hA he hve

/-- A zero of a side coordinate in the star of an edge lies inside a triangle at the edge. -/
theorem IsSetting.exists_triangle_of_sideCoord_eq_zero (hv : v ∈ X) (hσ : |σ| = 1)
    (hz : z ∈ openStarDiff K e) (h0 : sideCoord κ σ (cornerCoord A (g v) z) = 0) :
    ∃ s ∈ (restrict K X).faces, s.card = 3 ∧ e ⊆ s ∧ z ∈ openFace s := by
  obtain ⟨hc, hgz⟩ := IsSetting.cubeCoord_spec (h.openStarDiff_subset_image hv hve hz)
  obtain ⟨h2, h3⟩ := sideCoord_eq_zero_iff.1 h0
  have hm : InModel κ (cornerCoord A (g v) z) := ⟨h3, by
    have := spacePart_graphPoint_mem κ hσ (LineField.planeCoord (cornerCoord A (g v) z))
    convert this using 1
    ext i
    fin_cases i <;> simp [spacePart, graphPoint, LineField.planeCoord, h2]⟩
  have hzX : z ∈ X := hgz ▸ (hA.mem_iff _ hc).2 hm
  obtain ⟨s, hs, hes, hzs⟩ := hz
  have hsX : (s : Set E) ⊆ X := coe_subset_of_mem_openFace h.fullSet_eq hs hzs hzX
  refine ⟨s, ⟨hs, hsX⟩, le_antisymm (h.card_le s ⟨hs, hsX⟩) ?_, hes.subset, hzs⟩
  have := Finset.card_lt_card hes
  omega

omit he in
/-- **Two triangles at an edge**, both in the sheet. -/
theorem IsSetting.sideCoord_eq_zero_iff_of_two (hv : v ∈ X) (hσ : |σ| = 1) (he : e.card = 2)
    (honly : ∀ s ∈ (restrict K X).faces, s.card = 3 → e ⊆ s → s = t ∨ s = r)
    (hsheet : ∀ s, (s = t ∨ s = r) → ∀ y ∈ convexHull ℝ (s : Set E),
      InSheet κ (cornerCoord A (g v) y)) :
    ∀ z ∈ openStarDiff K e,
      sideCoord κ σ (cornerCoord A (g v) z) = 0 ↔ z ∈ openFace t ∪ openFace r := by
  refine fun z hz => ⟨fun h0 => ?_, fun hm => ?_⟩
  · obtain ⟨s, hs, hs3, hes, hzs⟩ :=
      h.exists_triangle_of_sideCoord_eq_zero hA he hve hv hσ hz h0
    rcases honly s hs hs3 hes with rfl | rfl
    exacts [.inl hzs, .inr hzs]
  · obtain ⟨h2, h3, hφ⟩ := hm.elim
      (fun hm => hsheet t (.inl rfl) z (openFace_subset_convexHull t hm))
      (fun hm => hsheet r (.inr rfl) z (openFace_subset_convexHull r hm))
    exact sideCoord_eq_zero_iff.2 ⟨by rw [h2, hφ, mul_zero], h3⟩

omit he hve hA

/-- **Three triangles at an edge**, one of them in the sheet. -/
theorem IsSetting.exists_sign_of_three [FiniteDimensional ℝ E] {p : Fin 3 → E} {r' : Finset E}
    (hA : IsCornerFrame X (g v) κ A p) (hp : (restrict K X).IsOrderedFace p) (hv : v ∈ range p)
    (hw : w ∈ range p) (hvw : v ≠ w) (hr : r ∈ (restrict K X).faces) (hr3 : r.card = 3)
    (her : {v, w} ⊆ r) (hr' : r' ∈ (restrict K X).faces) (hr'3 : r'.card = 3)
    (her' : {v, w} ⊆ r') (hrt : r ≠ Finset.univ.image p) (hr't : r' ≠ Finset.univ.image p)
    (hrr' : r ≠ r') :
    ∃ σ : ℝ, |σ| = 1 ∧
      (∀ z ∈ openStarDiff K {v, w}, sideCoord κ σ (cornerCoord A (g v) z) = 0 ↔
        z ∈ openFace (Finset.univ.image p) ∪ openFace r) ∧
      ∀ z ∈ openFace r', 0 < ((σ : ℂ) * sideCoord κ σ (cornerCoord A (g v) z)).re := by
  set t := Finset.univ.image p
  have ht : t ∈ (restrict K X).faces := hp.2
  have ht3 : t.card = 3 := by simp [t, Finset.card_image_of_injective _ hp.1]
  have hvt : v ∈ t := by simpa [t] using hv
  have hwt : w ∈ t := by simpa [t] using hw
  obtain ⟨x, hx⟩ := (Finset.card_eq_one (s := t \ {v, w})).1 (by
    rw [Finset.card_sdiff_of_subset (Finset.insert_subset hvt (Finset.singleton_subset_iff.2 hwt)),
      ht3, Finset.card_pair hvw])
  have htx : t = {v, w, x} := by
    rw [← Finset.sdiff_union_of_subset
      (Finset.insert_subset hvt (Finset.singleton_subset_iff.2 hwt)), hx]
    ext
    simp
    tauto
  have hthird : ∀ s ∈ (restrict K X).faces, s.card = 3 → {v, w} ⊆ s →
      ∃ y, s = {v, w, y} ∧ y ≠ v ∧ y ≠ w := fun s hs hs3 hes => by
    obtain ⟨y, hy⟩ := (Finset.card_eq_one (s := s \ {v, w})).1
      (by rw [Finset.card_sdiff_of_subset hes, hs3, Finset.card_pair hvw])
    refine ⟨y, ?_, ?_⟩
    · rw [← Finset.sdiff_union_of_subset hes, hy]
      ext
      simp
      tauto
    · have : y ∈ s \ {v, w} := hy ▸ Finset.mem_singleton_self y
      simpa using (Finset.mem_sdiff.1 this).2
  obtain ⟨y, hry, -⟩ := hthird r hr hr3 her
  obtain ⟨y', hr'y, -⟩ := hthird r' hr' hr'3 her'
  have hsheet : ∀ z ∈ convexHull ℝ (({v, w, x} : Finset E) : Set E),
      InSheet κ (cornerCoord A (g v) z) := fun z hz =>
    hA.inSheet z (by rw [← htx] at hz; simpa [t] using hz)
  have hturn : sheetTurn (LineField.planeCoord (cornerCoord A (g v) v))
      (LineField.planeCoord (cornerCoord A (g v) w))
      (LineField.planeCoord (cornerCoord A (g v) x)) ≠ 0 := by
    obtain ⟨π, hπ⟩ := exists_perm_of_image_eq (q := p) (p := ![v, w, x])
      (by
        have : x ∈ t \ {v, w} := hx ▸ Finset.mem_singleton_self x
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at this
        intro i j
        fin_cases i <;> fin_cases j <;>
          simp [hvw, hvw.symm, this.2.1, this.2.2, Ne.symm this.2.1, Ne.symm this.2.2])
      (by rw [image_univ_triple, ← htx])
    have e : ∀ i, ![v, w, x] i = p (π i) := fun i => congrFun hπ i
    rw [show v = p (π 0) from e 0, show w = p (π 1) from e 1, show x = p (π 2) from e 2,
      sheetTurn_comp_perm (fun i => LineField.planeCoord (cornerCoord A (g (p (π 0))) (p i))) π]
    refine mul_ne_zero (by simp) ?_
    rw [show p (π 0) = v from (e 0).symm]
    exact hA.turn_pos.ne'
  have ne_x : y ≠ x ∧ y' ≠ x ∧ y ≠ y' := ⟨fun e => hrt (by rw [hry, e, htx]),
    fun e => hr't (by rw [hr'y, e, htx]), fun e => hrr' (by rw [hry, e, hr'y])⟩
  rcases h.exists_edgeSides hA.frame (htx ▸ ht) (htx ▸ ht3) hsheet hturn with
    ⟨y₀, -, -, -, -, -, honly⟩ | ⟨side, hside, honly⟩
  · rcases honly y (hry ▸ hr) (hry ▸ hr3) with e | e
    · exact absurd e ne_x.1
    rcases honly y' (hr'y ▸ hr') (hr'y ▸ hr'3) with e' | e'
    · exact absurd e' ne_x.2.1
    exact absurd (e.trans e'.symm) ne_x.2.2
  obtain ⟨b, rfl⟩ := (honly y (hry ▸ hr) (hry ▸ hr3)).resolve_left ne_x.1
  obtain ⟨b', rfl⟩ := (honly y' (hr'y ▸ hr') (hr'y ▸ hr'3)).resolve_left ne_x.2.1
  obtain rfl : b' = !b := by
    cases b <;> cases b' <;> first | rfl | exact absurd rfl ne_x.2.2
  have hv' := mem_of_mem_range hp hv
  have hσ : |sideSign b| = 1 := by cases b <;> simp [sideSign]
  have hinner : ∀ b, ∀ z ∈ openFace ({v, w, side b} : Finset E),
      sideCoord κ (sideSign b) (cornerCoord A (g v) z) = 0 ∧
        sideFun κ (LineField.planeCoord (cornerCoord A (g v) z)) < 0 := by
    rintro b _ ⟨c, hc, hc1, rfl⟩
    obtain ⟨hb, hb3, -, hb'⟩ := hside b
    have h1 : v ∉ ({w, side b} : Finset E) := by
      intro hm
      rw [Finset.insert_eq_of_mem hm] at hb3
      linarith [Finset.card_le_two (a := w) (b := side b)]
    have h2 : w ∉ ({side b} : Finset E) := by
      intro hm
      rw [Finset.insert_eq_of_mem hm] at hb3
      linarith [Finset.card_le_two (a := v) (b := side b)]
    rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton, ← add_assoc] at hc1
    rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton, ← add_assoc]
    exact hb' _ _ _ (hc v (by simp)).le (hc w (by simp)).le (hc _ (by simp)) hc1
  have hpos : ∀ z ∈ openFace r', 0 < ((sideSign b : ℂ) *
      sideCoord κ (sideSign b) (cornerCoord A (g v) z)).re := fun z hz => by
    obtain ⟨h0, hneg⟩ := hinner _ z (hr'y ▸ hz)
    obtain ⟨h2, h3⟩ := sideCoord_eq_zero_iff.1 h0
    cases b <;> simp [sideSign] at h2 <;> simp [sideCoord, sideSign, h2, h3] <;> linarith
  refine ⟨sideSign b, hσ, fun z hz => ⟨fun h0 => ?_, fun hm => ?_⟩, hpos⟩
  · obtain ⟨s, hs, hs3, hes, hzs⟩ := h.exists_triangle_of_sideCoord_eq_zero hA.frame
      (Finset.card_pair hvw) (Finset.mem_insert_self v _) hv' hσ hz h0
    obtain ⟨y₁, rfl, -⟩ := hthird s hs hs3 hes
    rcases honly y₁ hs hs3 with rfl | ⟨b', rfl⟩
    · exact .inl (htx ▸ hzs)
    rcases eq_or_ne b' b with rfl | hb
    · exact .inr (hry ▸ hzs)
    obtain rfl : b' = !b := by cases b <;> cases b' <;> first | rfl | exact absurd rfl hb
    have := hpos z (hr'y ▸ hzs)
    simp [h0] at this
  · rcases hm with hm | hm
    · obtain ⟨h2, h3, hφ⟩ := hsheet z (htx ▸ openFace_subset_convexHull t hm)
      exact sideCoord_eq_zero_iff.2 ⟨by rw [h2, hφ, mul_zero], h3⟩
    · exact (hinner b z (hry ▸ hm)).1

end Canon.ShadowRow

end
