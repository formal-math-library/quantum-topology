/-
Tests for the curve graph of the sporadic surfaces.
-/
import Canon.Lemmas.FurtherTheorems.CurveGraphDiameter.FourPunctures
import Canon.Lemmas.FurtherTheorems.CurveGraphDiameter.SlopeClass
import Canon.FurtherTheorems.CurveGraphDiameter

/-!
# Tests for the curve graph of the sporadic surfaces

* Where essential curves of two classes can be disjoint, the graph is the usual curve graph.
* On the torus it is the Farey graph: the classes are the slopes `± (p, q)` with coprime `p` and
  `q`, and those of `(p, q)` and `(r, s)` are joined exactly when `p s - q r = ± 1`.
* On the plane without three points, a sphere with four punctures, the smallest number of common
  points is two.
-/

namespace FurtherTheorems.CurveGraphDiameterSanity

open CurveGraphDiameter Set Surface

/-- If two classes have disjoint members, the graph is the usual curve graph. -/
theorem sporadicCurveGraph_eq_curveGraph {S : Type*} [TopologicalSpace S]
    {a b : EssentialCurveClass S} (h : (curveGraph S).Adj a b) :
    sporadicCurveGraph S = curveGraph S := by
  obtain ⟨hab, A, B, hA, hB, hAB⟩ := h
  ext c d
  constructor
  · rintro ⟨hcd, C, hC, D, hD, hle⟩
    refine ⟨hcd, C, D, hC, hD, disjoint_iff_inter_eq_empty.2 ?_⟩
    simpa [hAB.inter_eq] using hle a b hab A hA B hB
  · rintro ⟨hcd, C, D, hC, hD, hd⟩
    exact ⟨hcd, C, hC, D, hD, fun _ _ _ _ _ _ _ => by simp [hd.inter_eq]⟩

/-- Every class of essential curves on the torus is the class of a coprime slope. -/
theorem exists_slopeClass_eq (a : EssentialCurveClass (Circle × Circle)) :
    ∃ (p q : ℤ) (h : IsCoprime p q), slopeClass p q h = a := by
  obtain ⟨p, q, h, rfl⟩ := exists_eq_slopeClass a
  exact ⟨p, q, h, rfl⟩

/-- On the torus the classes of two slopes are joined exactly when the slopes have determinant `1`
or `-1`. -/
theorem adj_slopeClass_iff {p q r s : ℤ} (h : IsCoprime p q) (h' : IsCoprime r s) :
    (sporadicCurveGraph (Circle × Circle)).Adj (slopeClass p q h) (slopeClass r s h') ↔
      (p * s - q * r).natAbs = 1 := by
  constructor
  · rintro ⟨hne, C, hC, D, hD, hle⟩
    have h10 : IsCoprime (1 : ℤ) 0 := isCoprime_one_left
    have h01 : IsCoprime (0 : ℤ) 1 := isCoprime_one_right
    have h1 := hle (slopeClass 1 0 h10) (slopeClass 0 1 h01)
      (fun h => by simpa using (slopeClass_eq_iff h10 h01).1 h) _ (range_mem_slopeClass h10)
      _ (range_mem_slopeClass h01)
    rw [encard_range_inter h10 h01 (by norm_num)] at h1
    have h2 := Nat.cast_le.1 ((natAbs_le_encard_inter hC hD).trans h1)
    have h3 : p * s - q * r ≠ 0 := fun h0 => hne ((slopeClass_eq_iff h h').2 h0)
    omega
  · intro hd
    have h0 : p * s - q * r ≠ 0 := by omega
    refine ⟨fun he => h0 ((slopeClass_eq_iff h h').1 he), _, range_mem_slopeClass h, _,
      range_mem_slopeClass h', fun a b hab C hC D hD => ?_⟩
    rw [encard_range_inter h h' h0, hd]
    exact one_le_encard_inter hab hC hD

/-- On a sphere with four punctures two classes are joined exactly when they have members with two
common points. -/
theorem adj_fourPunctured_iff {a b : EssentialCurveClass fourPunctured} :
    (sporadicCurveGraph fourPunctured).Adj a b ↔
      a ≠ b ∧ ∃ C ∈ a, ∃ D ∈ b, (C ∩ D).encard = 2 := by
  have h0 := isEssentialCurve_fiveCircle (Or.inl rfl)
  have h6 := isEssentialCurve_fiveCircle (Or.inr rfl)
  constructor
  · rintro ⟨hab, C, hC, D, hD, hle⟩
    refine ⟨hab, C, hC, D, hD,
      le_antisymm ?_ (two_le_encard_inter encard_compl_fourPunctured hab hC hD)⟩
    rw [← encard_fiveCircle_inter]
    exact hle (.mk _ h0) (.mk _ h6) mk_fiveCircle_ne _ ⟨h0, rfl⟩ _ ⟨h6, rfl⟩
  · rintro ⟨hab, C, hC, D, hD, hCD⟩
    exact ⟨hab, C, hC, D, hD, fun a' b' h' C' hC' D' hD' =>
      hCD.trans_le (two_le_encard_inter encard_compl_fourPunctured h' hC' hD')⟩

/-- The circles of radius `5` about `0` and about `6` on the plane without `0`, `3` and `6` are
joined. -/
theorem adj_fiveCircle : (sporadicCurveGraph fourPunctured).Adj
    (.mk _ (isEssentialCurve_fiveCircle (Or.inl rfl)))
    (.mk _ (isEssentialCurve_fiveCircle (Or.inr rfl))) :=
  adj_fourPunctured_iff.2
    ⟨mk_fiveCircle_ne, _, ⟨_, rfl⟩, _, ⟨_, rfl⟩, encard_fiveCircle_inter⟩

end FurtherTheorems.CurveGraphDiameterSanity
