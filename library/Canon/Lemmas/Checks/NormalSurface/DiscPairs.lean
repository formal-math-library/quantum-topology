/-
Two disjoint normal discs that cross one edge are flattened together.
-/
import Canon.Lemmas.Checks.NormalSurface.EdgeCube
import Canon.Lemmas.Checks.NormalSurface.SamePieces
import Canon.Lemmas.NormalSurface.Gluing.CompatibleCoordinates

/-!
# Two normal discs that cross one edge

Two disjoint normal discs of a tetrahedron that both cross one edge lie one behind the other along
this edge: one of them cuts off fewer vertices together with the first end.  So the vertices get
heights from `0` to `2`, with the ends of the edge at `0` and `2`, and the discs are those at the
heights `1/2` and `3/2`, up to a homeomorphism that preserves the faces.

## Main results

* `NormalSurface.Checks.exists_flat`: the heights and the homeomorphism.
-/

open Set

namespace NormalSurface.Checks

variable {π : Equiv.Perm (Fin 4)} {D E : Set (stdSimplex ℝ (Fin 4))}

/-- Subtracting a constant from the values at the vertices. -/
theorem affineValue_sub_const (h : Fin 4 → ℝ) (a : ℝ) (x : stdSimplex ℝ (Fin 4)) :
    affineValue (fun i => h i - a) x = affineValue h x - a := by
  simp only [affineValue, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, coord_sum, mul_one]

/-- A normal disc that crosses an edge separates its first end, with other vertices, from the
second. -/
theorem exists_isDiscSeparating (hD : IsNormalDisc D) {a b : Fin 4} (hab : a ≠ b)
    (h : (D ∩ edgeOf a b).Nonempty) : ∃ P, a ∈ P ∧ b ∉ P ∧ IsDiscSeparating P D := by
  obtain ⟨k, hk⟩ := hD.exists_isPieceOfType
  rw [isPieceOfType_disc] at hk
  have hi := (hk.inter_edgeOf_nonempty_iff hab).1 h
  by_cases ha : a ∈ separatedCorners k
  · exact ⟨_, ha, hi.1 ha, hk⟩
  · exact ⟨_, Finset.mem_compl.2 ha, fun hb => ha (hi.2 (Finset.mem_compl.1 hb)), hk.compl⟩

/-- Of two disjoint normal discs that cross one edge, one cuts off fewer vertices. -/
theorem subset_or_subset_of_disjoint {P Q : Finset (Fin 4)} (hD : IsDiscSeparating P D)
    (hE : IsDiscSeparating Q E) (hEc : IsPreconnected E) (hd : Disjoint D E) {a b : Fin 4}
    (haP : a ∈ P) (hbP : b ∉ P) (haQ : a ∈ Q) (hbQ : b ∉ Q) : P ⊆ Q ∨ Q ⊆ P := by
  by_contra hne
  rw [not_or, Finset.not_subset, Finset.not_subset] at hne
  obtain ⟨⟨c, hcP, hcQ⟩, d, hdQ, hdP⟩ := hne
  have hac : a ≠ c := fun e => hcQ (e ▸ haQ)
  have hdb : d ≠ b := fun e => hbQ (e ▸ hdQ)
  exact hD.not_meets_both hEc hd.symm hac hdb haP hcP hdP hbP
    ⟨(hE.inter_edgeOf_nonempty_iff hac).2 (iff_of_true haQ hcQ),
      (hE.inter_edgeOf_nonempty_iff hdb).2 (iff_of_true hdQ hbQ)⟩

/-- A proper set of vertices has a type. -/
theorem exists_pieceType {P : Finset (Fin 4)} {a b : Fin 4} (ha : a ∈ P) (hb : b ∉ P) :
    ∃ k : Fin 10, ∀ D, IsDiscSeparating P D → IsPieceOfType k D := by
  obtain ⟨k, hk⟩ :=
    (by decide : ∀ P : Finset (Fin 4), P ≠ ∅ → P ≠ Finset.univ →
      ∃ k, P = separatedCorners k ∨ Pᶜ = separatedCorners k) P (Finset.ne_empty_of_mem ha)
      (fun e => hb (e ▸ Finset.mem_univ b))
  refine ⟨k.castLE (by norm_num), fun D hD => ?_⟩
  rw [isPieceOfType_disc]
  exact hk.elim (fun e => e ▸ hD) (fun e => e ▸ hD.compl)

/-- **Two disjoint normal discs that cross one edge are flattened together.** -/
theorem exists_flat (hD : IsNormalDisc D) (hE : IsNormalDisc E) (hd : Disjoint D E)
    (hDπ : (D ∩ edgeOf (π 0) (π 1)).Nonempty) (hEπ : (E ∩ edgeOf (π 0) (π 1)).Nonempty) :
    ∃ (h : Fin 4 → ℝ) (φ : stdSimplex ℝ (Fin 4) ≃ₜ stdSimplex ℝ (Fin 4)), IsHeight π h ∧
      (∀ i, h i ≠ 1 / 2 ∧ h i ≠ 3 / 2) ∧ IsFacePreserving φ ∧
      ((φ '' D = {z | affineValue h z = 1 / 2} ∧ φ '' E = {z | affineValue h z = 3 / 2}) ∨
        (φ '' D = {z | affineValue h z = 3 / 2} ∧ φ '' E = {z | affineValue h z = 1 / 2})) := by
  have h01 : π 0 ≠ π 1 := π.injective.ne (by decide)
  have hconn : ∀ {F : Set (stdSimplex ℝ (Fin 4))}, IsNormalDisc F → IsPreconnected F :=
    fun {F} hF => by
      obtain ⟨k, hk⟩ := hF.exists_isPieceOfType
      exact (isPieceOfType_topology hk).2.2
  -- the disc which cuts off fewer vertices is the lower one
  have key : ∀ {D E : Set (stdSimplex ℝ (Fin 4))} {P Q : Finset (Fin 4)}, IsDiscSeparating P D →
      IsDiscSeparating Q E → Disjoint D E → π 0 ∈ P → π 1 ∉ Q → P ⊆ Q →
      ∃ (h : Fin 4 → ℝ) (φ : stdSimplex ℝ (Fin 4) ≃ₜ stdSimplex ℝ (Fin 4)), IsHeight π h ∧
        (∀ i, h i ≠ 1 / 2 ∧ h i ≠ 3 / 2) ∧ IsFacePreserving φ ∧
        ((φ '' D = {z | affineValue h z = 1 / 2} ∧ φ '' E = {z | affineValue h z = 3 / 2}) ∨
          (φ '' D = {z | affineValue h z = 3 / 2} ∧ φ '' E = {z | affineValue h z = 1 / 2})) := by
    intro D E P Q hP hQ hd h0 h1 hPQ
    let h : Fin 4 → ℝ := fun i => if i ∈ P then 0 else if i ∈ Q then 1 else 2
    have hcases : ∀ i, (i ∈ P ∧ i ∈ Q ∧ h i = 0) ∨ (i ∉ P ∧ i ∈ Q ∧ h i = 1) ∨
        (i ∉ P ∧ i ∉ Q ∧ h i = 2) := fun i => by
      by_cases hi : i ∈ P
      · exact Or.inl ⟨hi, hPQ hi, if_pos hi⟩
      by_cases hi' : i ∈ Q
      · exact Or.inr (Or.inl ⟨hi, hi', by simp [h, hi, hi']⟩)
      · exact Or.inr (Or.inr ⟨hi, hi', by simp [h, hi, hi']⟩)
    have hflat : ∀ (a : ℝ) (R : Finset (Fin 4)), (∀ i ∈ R, h i < a) → (∀ i ∉ R, a < h i) →
        IsDiscSeparating R {z | affineValue h z = a} := fun a R hR hR' =>
      ⟨Homeomorph.refl _, fun i => h i - a, fun _ _ => Iff.rfl, fun i hi => sub_neg.2 (hR i hi),
        fun i hi => sub_pos.2 (hR' i hi), by simp [affineValue_sub_const, sub_eq_zero]⟩
    have hP' : IsDiscSeparating P {z | affineValue h z = 1 / 2} := hflat _ _
      (fun i hi => by rcases hcases i with h | h | h <;> [(rw [h.2.2]; norm_num); tauto; tauto])
      (fun i hi => by
        rcases hcases i with h | h | h <;> [tauto; (rw [h.2.2]; norm_num); (rw [h.2.2]; norm_num)])
    have hQ' : IsDiscSeparating Q {z | affineValue h z = 3 / 2} := hflat _ _
      (fun i hi => by
        rcases hcases i with h | h | h <;> [(rw [h.2.2]; norm_num); (rw [h.2.2]; norm_num); tauto])
      (fun i hi => by rcases hcases i with h | h | h <;> [tauto; tauto; (rw [h.2.2]; norm_num)])
    obtain ⟨k, hk⟩ := exists_pieceType h0 (fun h => h1 (hPQ h))
    obtain ⟨l, hl⟩ := exists_pieceType (hPQ h0) h1
    obtain ⟨φ, hφ, s, hs⟩ := exists_isFacePreserving_family (ι := Bool)
      (k := fun b => bif b then l else k) (D := fun b => bif b then E else D)
      (D' := fun b => bif b then {z | affineValue h z = 3 / 2} else {z | affineValue h z = 1 / 2})
      (fun b => by cases b; exacts [hk _ hP, hl _ hQ])
      (fun b => by cases b; exacts [hk _ hP', hl _ hQ'])
      (fun b c hbc => by
        cases b <;> cases c <;> first | exact absurd rfl hbc | exact hd | exact hd.symm)
      (fun b c hbc => by
        have hd' : Disjoint {z | affineValue h z = 1 / 2} {z | affineValue h z = 3 / 2} :=
          Set.disjoint_left.2 fun z hz hz' => by
            have h1 : affineValue h z = 1 / 2 := hz
            have h2 : affineValue h z = 3 / 2 := hz'
            linarith
        cases b <;> cases c <;> first | exact absurd rfl hbc | exact hd' | exact hd'.symm)
    refine ⟨h, φ, ⟨if_pos h0, by simp [h, h1, show π 1 ∉ P from fun h => h1 (hPQ h)], fun i => ?_⟩,
      fun i => ?_, hφ, ?_⟩
    · rcases hcases i with h | h | h <;> rw [h.2.2] <;> norm_num
    · rcases hcases i with h | h | h <;> rw [h.2.2] <;> norm_num
    · have h0 := hs false
      have h1 := hs true
      have hne : s false ≠ s true := s.injective.ne (by decide)
      cases e0 : s false <;> cases e1 : s true <;> rw [e0] at h0 hne <;> rw [e1] at h1 hne
      · exact absurd rfl hne
      · exact Or.inl ⟨h0, h1⟩
      · exact Or.inr ⟨h0, h1⟩
      · exact absurd rfl hne
  obtain ⟨P, hP0, hP1, hP⟩ := exists_isDiscSeparating hD h01 hDπ
  obtain ⟨Q, hQ0, hQ1, hQ⟩ := exists_isDiscSeparating hE h01 hEπ
  rcases subset_or_subset_of_disjoint hP hQ (hconn hE) hd hP0 hP1 hQ0 hQ1 with hs | hs
  · exact key hP hQ hd hP0 hQ1 hs
  · obtain ⟨h, φ, h1, h2, h3, h4⟩ := key hQ hP hd.symm hQ0 hP1 hs
    exact ⟨h, φ, h1, h2, h3, h4.symm.imp And.symm And.symm⟩

end NormalSurface.Checks
