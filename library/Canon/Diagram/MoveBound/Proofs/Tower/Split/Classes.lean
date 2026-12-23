/-
The unsplit parts of polygons, each put into a small ball of its own.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Split.Separation
import Mathlib.Data.Finset.Sort

/-!
# The unsplit parts

Suppose every split sublink has a homeomorphism with boundedly many pieces that puts some of its
components inside a simplex and the others outside.  Then the components fall into classes, each
an unsplit sublink, and for every radius some homeomorphism with boundedly many pieces puts each
class into a ball of this radius about a centre of its own.  Two components are apart exactly when
their classes differ, so a homeomorphism of space respects the classes.

## Main results

* `LowDimensionalTopology.Tower.exists_classes`: classes and centres.
* `LowDimensionalTopology.Tower.rep_eq_iff`: what the classes are.

This file contains auxiliary lemmas only.
-/

open Set Bornology Reidemeister

noncomputable section

namespace LowDimensionalTopology.Tower

variable {k m : ℕ}

/-- The sublink of the components in a set, in increasing order. -/
def subPolygons (v : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)) (S : Finset (Fin k)) :
    Fin S.card × ZMod m → EuclideanSpace ℝ (Fin 3) :=
  fun a => v (S.orderEmbOfFin rfl a.1, a.2)

/-- Components in an unsplit sublink are not apart. -/
theorem not_isApart_of_isUnsplit {v : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)}
    {S : Finset (Fin k)} (h : IsUnsplit (subPolygons v S)) {i j : Fin k} (hi : i ∈ S)
    (hj : j ∈ S) : ¬ IsApart v i j := by
  rintro ⟨c, hc, hoff, hij⟩
  rw [← Finset.mem_coe, ← S.range_orderEmbOfFin rfl] at hi hj
  obtain ⟨a, rfl⟩ := hi
  obtain ⟨b, rfl⟩ := hj
  exact hij (h c hc (fun l => hoff (S.orderEmbOfFin rfl l)) a b)

/-- The growth of the pieces in the recursion. -/
theorem step_pieces_le {C M n : ℕ} (hC : 1 ≤ C) (hM : 1 ≤ M) :
    C * ((C * M) ^ 8 ^ n * (C * M)) * (C * ((C * M) ^ 8 ^ n * (C * M)) * (C * M)) ≤
      (C * M) ^ 8 ^ (n + 1) := by
  set W := C * M
  have hCW : C ≤ W := Nat.le_mul_of_pos_right C hM
  have h1 : W ≤ W ^ 8 ^ n := Nat.le_self_pow (by positivity) W
  set P := W ^ 8 ^ n
  calc C * (P * W) * (C * (P * W) * W) ≤ P * (P * P) * (P * (P * P) * P) := by
        have hCP := hCW.trans h1
        gcongr
    _ ≤ P * (P * P) * (P * (P * P) * P) * P :=
        Nat.le_mul_of_pos_right _ (hC.trans (hCW.trans h1))
    _ = P ^ 8 := by ring
    _ = W ^ 8 ^ (n + 1) := by rw [← pow_mul, pow_succ]

/-- The pieces of one local copy. -/
def copyPieces : ℕ := separationPieces + 6 ^ 6 * 18 ^ 14

/-- **Classes and centres.** -/
theorem exists_classes [NeZero m] (v : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)) {M : ℕ}
    (hM : 1 ≤ M)
    (hstep : ∀ S : Finset (Fin k), ¬ IsUnsplit (subPolygons v S) →
      ∃ (h₀ : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3)) (A : Finset (Fin k))
        (b : AffineBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 3))),
        HasPieces M h₀ ∧ IsBounded {x | h₀ x ≠ x} ∧ A ⊆ S ∧ A.Nonempty ∧ A ≠ S ∧
        (∀ i ∈ A, ∀ t, h₀ (polyCurve v i t) ∈ interior (convexHull ℝ (range b))) ∧
        ∀ i ∈ S \ A, ∀ t, h₀ (polyCurve v i t) ∉ convexHull ℝ (range b))
    (S : Finset (Fin k)) :
    ∃ (rep : Fin k → Fin k) (c : Fin k → EuclideanSpace ℝ (Fin 3)),
      (∀ i ∈ S, rep i ∈ S ∧ rep (rep i) = rep i ∧ rep i ≤ i) ∧
      (∀ i ∈ S, ∀ j ∈ S, c (rep i) = c (rep j) → rep i = rep j) ∧
      (∀ i ∈ S, IsUnsplit (subPolygons v (S.filter fun j => rep j = rep i))) ∧
      ∀ r > 0, ∃ h : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3),
        HasPieces ((copyPieces * M) ^ 8 ^ S.card) h ∧ IsBounded {x | h x ≠ x} ∧
        ∀ i ∈ S, ∀ t, h (polyCurve v i t) ∈ Metric.closedBall (c (rep i)) r := by
  classical
  induction S using Finset.strongInduction with
  | _ S ih =>
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨id, fun _ => 0, by simp, by simp, by simp, fun r _ => ⟨Homeomorph.refl _,
      hasPieces_one_id.mono (Nat.one_le_pow _ _ (Nat.mul_pos (Nat.add_pos_right _ (by norm_num))
        hM)), by simp, by simp⟩⟩
  by_cases hu : IsUnsplit (subPolygons v S)
  · refine ⟨fun _ => S.min' hne, fun _ => 0,
      fun i hi => ⟨S.min'_mem hne, rfl, S.min'_le i hi⟩, fun _ _ _ _ _ => rfl,
      fun i _ => by rwa [Finset.filter_eq_self.2 fun _ _ => rfl], fun r hr => ?_⟩
    obtain ⟨R, hR, hRS⟩ := (S.isCompact_biUnion fun i _ =>
      isCompact_range_polyCurve v i).isBounded.exists_pos_norm_le
    obtain ⟨A, hA, hAx⟩ := exists_affine_scale 0 (show 0 < r / R by positivity)
    obtain ⟨T, hT, hTb, hTK⟩ := exists_realised A hA
      (S.isCompact_biUnion fun i _ => isCompact_range_polyCurve v i).isBounded
    refine ⟨T, hT.mono ?_, hTb, fun i hi t => ?_⟩
    · refine le_trans ?_ (Nat.le_self_pow (by positivity) _)
      exact le_trans (Nat.le_mul_of_pos_left _ (by norm_num))
        ((Nat.le_add_left _ separationPieces).trans (Nat.le_mul_of_pos_right _ hM))
    · have hmem : polyCurve v i t ∈ ⋃ i ∈ S, range (polyCurve v i) :=
        mem_iUnion₂.2 ⟨i, hi, mem_range_self t⟩
      rw [hTK hmem, hAx, zero_add, mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
      calc r / R * ‖polyCurve v i t‖ ≤ r / R * R :=
            mul_le_mul_of_nonneg_left (hRS _ hmem) (by positivity)
        _ = r := div_mul_cancel₀ r hR.ne'
  obtain ⟨h₀, A, b, hp, hb, hAS, hAne, hAne', hA, hB⟩ := hstep S hu
  set B := S \ A with hBdef
  obtain ⟨E, bA, bB, hE, hEb, hdisj, hEA, hEB⟩ :=
    exists_separated_simplices v h₀ hp hb A B b hA hB
  have hAlt : A ⊂ S := Finset.ssubset_iff_subset_ne.2 ⟨hAS, hAne'⟩
  have hBlt : B ⊂ S := by
    refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.sdiff_subset, fun h => ?_⟩
    obtain ⟨x, hx⟩ := hAne
    exact (Finset.mem_sdiff.1 (h.symm ▸ hAS hx : x ∈ B)).2 hx
  have hcard : ∀ C, C ⊂ S → C.card + 1 ≤ S.card := fun C hC => Finset.card_lt_card hC
  -- the pieces of a copy of one part in its simplex
  have key : ∀ (C : Finset (Fin k)) (bC : AffineBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 3))),
      C ⊂ S → (∀ i ∈ C, ∀ t j, 0 < bC.coord j (E (polyCurve v i t))) →
      ∃ (rep : Fin k → Fin k) (c : Fin k → EuclideanSpace ℝ (Fin 3)),
        (∀ i ∈ C, rep i ∈ C ∧ rep (rep i) = rep i ∧ rep i ≤ i) ∧
        (∀ i ∈ C, ∀ j ∈ C, c (rep i) = c (rep j) → rep i = rep j) ∧
        (∀ i ∈ C, IsUnsplit (subPolygons v (C.filter fun j => rep j = rep i))) ∧
        (∀ i ∈ C, ∀ j, 0 < bC.coord j (c (rep i))) ∧
        ∀ r > 0, ∃ g : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3),
          HasPieces (copyPieces *
            ((copyPieces * M) ^ 8 ^ (S.card - 1) * (copyPieces * M))) g ∧
          IsBounded {x | g x ≠ x} ∧ (∀ x, (∃ j, bC.coord j x ≤ 0) → g x = x) ∧
          ∀ i ∈ C, ∀ t, g (E (polyCurve v i t)) ∈ Metric.closedBall (c (rep i)) r ∧
            ∀ j, 0 < bC.coord j (g (E (polyCurve v i t))) := by
    intro C bC hC hCb
    obtain ⟨rep, c, h1, h2, h3, h4⟩ := ih C hC
    obtain ⟨z, hz⟩ : ∃ z, ∀ j, 0 < bC.coord j z := by
      refine ⟨Finset.univ.centroid ℝ bC, ?_⟩
      have := bC.centroid_mem_interior_convexHull
      rwa [bC.interior_convexHull] at this
    have hopen : IsOpen {x | ∀ j, 0 < bC.coord j x} := by
      rw [← bC.interior_convexHull]
      exact isOpen_interior
    obtain ⟨ρ, hρ, hρz⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hopen.mem_nhds hz)
    set Rc := ∑ i, ‖c i‖ + 1 with hRc
    have hRc0 : 0 < Rc := by positivity
    have hci : ∀ i, ‖c i‖ + 1 ≤ Rc := fun i => by
      have := Finset.single_le_sum (f := fun l => ‖c l‖) (fun l _ => norm_nonneg _)
        (Finset.mem_univ i)
      simp only [hRc]
      linarith
    set ε := ρ / Rc
    have hε : 0 < ε := div_pos hρ hRc0
    obtain ⟨μ, hμdet, hμ⟩ := exists_affine_scale z hε
    have hin : ∀ x, ‖x‖ ≤ Rc → ∀ j, 0 < bC.coord j (z + ε • x) := fun x hx => by
      refine hρz ?_
      rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos hε]
      exact (mul_le_mul_of_nonneg_left hx hε.le).trans_eq (div_mul_cancel₀ ρ hRc0.ne')
    refine ⟨rep, fun i => z + ε • c i, h1, fun i hi j hj h =>
      h2 i hi j hj (smul_right_injective _ hε.ne' (add_left_cancel h)), h3,
      fun i _ => hin _ (by linarith [hci (rep i)]), fun r hr => ?_⟩
    obtain ⟨g, hg, hgb, hgc⟩ := h4 (min 1 (r / ε)) (lt_min one_pos (by positivity))
    have hgn : ∀ i ∈ C, ∀ t, ‖g (polyCurve v i t)‖ ≤ Rc := fun i hi t => by
      have := (mem_closedBall_iff_norm.1 (hgc i hi t)).trans (min_le_left _ _)
      linarith [norm_le_norm_add_norm_sub' (g (polyCurve v i t)) (c (rep i)), hci (rep i)]
    obtain ⟨T, hT, hTb, hTK⟩ := exists_realised μ hμdet
      (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 3))) (r := Rc))
    have hFK : ∀ i ∈ C, ∀ t, (E.symm.trans (g.trans T)) (E (polyCurve v i t)) =
        z + ε • g (polyCurve v i t) := fun i hi t => by
      simp only [Homeomorph.trans_apply, Homeomorph.symm_apply_apply]
      rw [hTK (mem_closedBall_zero_iff.2 (hgn i hi t)), hμ]
    have hEsb : IsBounded {x | E.symm x ≠ x} := hEb.subset fun x hx h =>
      hx ((Homeomorph.symm_apply_eq E).2 h.symm)
    obtain ⟨s, hs, hsfix, hsK⟩ := exists_eqOn_supported bC (E.symm.trans (g.trans T))
      ((hT.comp hg).comp hE.symm)
      (isBounded_moved_trans hEsb (isBounded_moved_trans hgb hTb))
      ((C.isCompact_biUnion fun i _ => isCompact_range_polyCurve v i).image E.continuous)
      (fun x hx => by
        obtain ⟨y, hy, rfl⟩ := hx
        obtain ⟨i, hi, t, rfl⟩ := mem_iUnion₂.1 hy
        exact hCb i hi t)
      fun x hx => by
        obtain ⟨y, hy, rfl⟩ := hx
        obtain ⟨i, hi, t, rfl⟩ := mem_iUnion₂.1 hy
        rw [hFK i hi t]
        exact hin _ (hgn i hi t)
    have hval : ∀ i ∈ C, ∀ t, s (E (polyCurve v i t)) = z + ε • g (polyCurve v i t) :=
      fun i hi t => (hsK (mem_image_of_mem _ (mem_iUnion₂.2 ⟨i, hi, mem_range_self t⟩))).trans
        (hFK i hi t)
    refine ⟨s, hs.mono ?_, (isBounded_nonneg_coord bC).subset fun x hx => ?_, hsfix,
      fun i hi t => ⟨?_, ?_⟩⟩
    · calc 6 ^ 6 * (18 ^ 14 * (copyPieces * M) ^ 8 ^ C.card * (separationPieces * M))
            = 6 ^ 6 * 18 ^ 14 * ((copyPieces * M) ^ 8 ^ C.card * (separationPieces * M)) := by
              simp only [Nat.mul_assoc]
        _ ≤ _ := by
          refine Nat.mul_le_mul (Nat.le_add_left _ _) (Nat.mul_le_mul ?_
            (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))
          exact Nat.pow_le_pow_right (Nat.mul_pos (Nat.add_pos_right _ (by norm_num)) hM)
            (Nat.pow_le_pow_right (by norm_num) (by have := hcard C hC; omega))
    · by_contra hn
      simp only [mem_ofPred_eq, not_forall, not_le] at hn
      exact hx (hsfix x (hn.imp fun _ => le_of_lt))
    · rw [hval i hi t, mem_closedBall_iff_norm,
        show z + ε • g (polyCurve v i t) - (z + ε • c (rep i)) =
          ε • (g (polyCurve v i t) - c (rep i)) by module,
        norm_smul, Real.norm_eq_abs, abs_of_pos hε]
      calc ε * ‖g (polyCurve v i t) - c (rep i)‖ ≤ ε * (r / ε) := mul_le_mul_of_nonneg_left
            ((mem_closedBall_iff_norm.1 (hgc i hi t)).trans (min_le_right _ _)) hε.le
        _ = r := by field_simp
    · rw [hval i hi t]
      exact hin _ (hgn i hi t)
  obtain ⟨repA, cA, hA1, hA2, hA3, hA4, hA5⟩ := key A bA hAlt hEA
  obtain ⟨repB, cB, hB1, hB2, hB3, hB4, hB5⟩ := key B bB hBlt hEB
  have hmemB : ∀ i ∈ S, i ∉ A → i ∈ B := fun i hi hiA => Finset.mem_sdiff.2 ⟨hi, hiA⟩
  have hnotA : ∀ i ∈ B, i ∉ A := fun i hi => (Finset.mem_sdiff.1 hi).2
  let rep : Fin k → Fin k := fun i => if i ∈ A then repA i else repB i
  let c : Fin k → EuclideanSpace ℝ (Fin 3) := fun i => if i ∈ A then cA i else cB i
  have hrA : ∀ i ∈ A, rep i = repA i ∧ c (rep i) = cA (repA i) := fun i hi => by
    simp [rep, c, hi, (hA1 i hi).1]
  have hrB : ∀ i ∈ B, rep i = repB i ∧ c (rep i) = cB (repB i) := fun i hi => by
    simp [rep, c, hnotA i hi, hnotA _ (hB1 i hi).1]
  have hcross : ∀ i ∈ A, ∀ j ∈ B, c (rep i) ≠ c (rep j) := fun i hi j hj h => by
    rw [(hrA i hi).2, (hrB j hj).2] at h
    obtain ⟨l, hl⟩ := hdisj _ (hA4 i hi)
    exact (h ▸ hl).not_gt (hB4 j hj l)
  refine ⟨rep, c, fun i hi => ?_, fun i hi j hj h => ?_, fun i hi => ?_, fun r hr => ?_⟩
  · by_cases hiA : i ∈ A
    · obtain ⟨h1, h2, h3⟩ := hA1 i hiA
      rw [(hrA i hiA).1]
      exact ⟨hAS h1, by rw [(hrA _ h1).1, h2], h3⟩
    · obtain ⟨h1, h2, h3⟩ := hB1 i (hmemB i hi hiA)
      rw [(hrB i (hmemB i hi hiA)).1]
      exact ⟨Finset.sdiff_subset h1, by rw [(hrB _ h1).1, h2], h3⟩
  · by_cases hiA : i ∈ A <;> by_cases hjA : j ∈ A
    · rw [(hrA i hiA).2, (hrA j hjA).2] at h
      rw [(hrA i hiA).1, (hrA j hjA).1]
      exact hA2 i hiA j hjA h
    · exact absurd h (hcross i hiA j (hmemB j hj hjA))
    · exact absurd h.symm (hcross j hjA i (hmemB i hi hiA))
    · rw [(hrB i (hmemB i hi hiA)).2, (hrB j (hmemB j hj hjA)).2] at h
      rw [(hrB i (hmemB i hi hiA)).1, (hrB j (hmemB j hj hjA)).1]
      exact hB2 i (hmemB i hi hiA) j (hmemB j hj hjA) h
  · by_cases hiA : i ∈ A
    · have : (S.filter fun j => rep j = rep i) = A.filter fun j => repA j = repA i := by
        ext j
        simp only [Finset.mem_filter, (hrA i hiA).1]
        constructor
        · rintro ⟨hjS, hj⟩
          by_cases hjA : j ∈ A
          · exact ⟨hjA, (hrA j hjA).1 ▸ hj⟩
          · refine absurd (hA1 i hiA).1 (hnotA _ ?_)
            rw [← hj, (hrB j (hmemB j hjS hjA)).1]
            exact (hB1 j (hmemB j hjS hjA)).1
        · rintro ⟨hjA, hj⟩
          exact ⟨hAS hjA, (hrA j hjA).1.trans hj⟩
      rw [this]
      exact hA3 i hiA
    · have hiB := hmemB i hi hiA
      have : (S.filter fun j => rep j = rep i) = B.filter fun j => repB j = repB i := by
        ext j
        simp only [Finset.mem_filter, (hrB i hiB).1]
        constructor
        · rintro ⟨hjS, hj⟩
          by_cases hjA : j ∈ A
          · refine absurd ?_ (hnotA _ (hB1 i hiB).1)
            rw [← hj, (hrA j hjA).1]
            exact (hA1 j hjA).1
          · exact ⟨hmemB j hjS hjA, (hrB j (hmemB j hjS hjA)).1 ▸ hj⟩
        · rintro ⟨hjB, hj⟩
          exact ⟨Finset.sdiff_subset hjB, (hrB j hjB).1.trans hj⟩
      rw [this]
      exact hB3 i hiB
  · obtain ⟨f, hf, hfb, hffix, hfc⟩ := hA5 r hr
    obtain ⟨g, hg, hgb, hgfix, hgc⟩ := hB5 r hr
    refine ⟨(E.trans f).trans g, (hg.comp (hf.comp hE)).mono ?_,
      isBounded_moved_trans (isBounded_moved_trans hEb hfb) hgb, fun i hi t => ?_⟩
    · obtain ⟨n, hn⟩ : ∃ n, S.card = n + 1 :=
        ⟨S.card - 1, by have := hne.card_pos; omega⟩
      rw [hn, Nat.add_sub_cancel]
      refine le_trans ?_ (step_pieces_le (Nat.add_pos_right _ (by norm_num)) hM)
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))
    · simp only [Homeomorph.trans_apply]
      by_cases hiA : i ∈ A
      · obtain ⟨h1, h2⟩ := hfc i hiA t
        rw [hgfix _ (hdisj _ h2), (hrA i hiA).2]
        exact h1
      · have hiB := hmemB i hi hiA
        have hout : ∃ j, bA.coord j (E (polyCurve v i t)) ≤ 0 := by
          by_contra hn
          push Not at hn
          obtain ⟨j, hj⟩ := hdisj _ hn
          exact hj.not_gt (hEB i hiB t j)
        rw [hffix _ hout, (hrB i hiB).2]
        exact (hgc i hiB t).1

/-- **Two components are apart exactly when their classes differ.** -/
theorem rep_eq_iff {v : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)} {P : ℕ}
    {rep : Fin k → Fin k} {c : Fin k → EuclideanSpace ℝ (Fin 3)}
    (hc : ∀ i j, c (rep i) = c (rep j) → rep i = rep j)
    (hu : ∀ i, IsUnsplit (subPolygons v (Finset.univ.filter fun j => rep j = rep i)))
    (hh : ∀ r > 0, ∃ h : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3),
      HasPieces P h ∧ IsBounded {x | h x ≠ x} ∧
      ∀ i, ∀ t, h (polyCurve v i t) ∈ Metric.closedBall (c (rep i)) r)
    (i j : Fin k) : rep i = rep j ↔ ¬ IsApart v i j := by
  refine ⟨fun h => not_isApart_of_isUnsplit (hu i) (by simp) (by simp [h]), fun h => ?_⟩
  by_contra hne
  refine h ?_
  obtain ⟨r, hr, hr0⟩ : ∃ r : ℝ, (∀ a b, rep a ≠ rep b → 4 * r < dist (c (rep a)) (c (rep b))) ∧
      0 < r := by
    have : ∀ᶠ r in nhdsWithin (0 : ℝ) (Ioi 0), ∀ a b, rep a ≠ rep b →
        4 * r < dist (c (rep a)) (c (rep b)) :=
      Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun b => by
        by_cases hab : rep a = rep b
        · exact Filter.Eventually.of_forall fun _ h => absurd hab h
        have hd : 0 < dist (c (rep a)) (c (rep b)) := dist_pos.2 fun e => hab (hc a b e)
        filter_upwards [Ioo_mem_nhdsGT (div_pos hd (show (0 : ℝ) < 4 by norm_num))] with r hr _
        linarith [hr.2]
    exact (this.and self_mem_nhdsWithin).exists
  obtain ⟨g, -, -, hg⟩ := hh r hr0
  refine isApart_of_ball g (c (rep i)) (show 0 < 2 * r by linarith) (fun l t hlt => ?_) ?_ ?_
  · have h1 := Metric.mem_closedBall.1 (hg l t)
    by_cases hl : rep l = rep i
    · rw [hl] at h1
      linarith
    · linarith [hr l i hl, dist_triangle_left (c (rep l)) (c (rep i)) (g (polyCurve v l t))]
  · linarith [Metric.mem_closedBall.1 (hg i 0)]
  · linarith [hr j i (Ne.symm hne), Metric.mem_closedBall.1 (hg j 0),
      dist_triangle_left (c (rep j)) (c (rep i)) (g (polyCurve v j 0))]

end LowDimensionalTopology.Tower
