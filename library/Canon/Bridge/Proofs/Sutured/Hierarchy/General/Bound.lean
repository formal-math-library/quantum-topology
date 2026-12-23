/-
The bound for shifted sheets in any three-manifold.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Bound.Competitor
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Bound.EdgeLevels
import Canon.Bridge.Proofs.Sutured.Hierarchy.General.CrossingRemoval
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Bound.SliceEuler
import Canon.Bridge.Proofs.Sutured.Hierarchy.General.Representative

/-!
# The bound for shifted sheets

In a taut piece of any three-manifold, with any edge, the Euler characteristic of a sphere free
sheet with `k` copies of `R₊` added is at most `k` times that of `R₊` plus a constant.

Route: the double curve sum of the sheet and a small turn of the first, after compressions, is cut
by a level function into slices. A middle slice straightens to a competitor for `R₊`, the first
and the last have boundedly many curves on the edge, and the others have none.

## Main results

* `Canon.Sutured.Piece.exists_chi_le_of_isTaut`
-/

noncomputable section

open Set Filter Function Topology Metric
open scoped Manifold ContDiff Real

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] {P : Piece N} {φ₀ : N → ℂ} {δ : ℝ}
  {o : N → ℝ}

/-- The slices of a function that climbs on the edge: a middle one is at most as large as `R₊`,
the first and the last have boundedly many curves on the edge and the others none. -/
private theorem exists_eulerChar_levelSlice_le (hN : IsOrientableManifold 3 N) (hP : P.IsTaut)
    (hs : P.IsStraight φ₀ δ) {η w : ℝ} (hη : η ∈ Ioo (0 : ℝ) (1 / 4)) (hw : 0 < w)
    (hwη : 2 * w < η) {k : ℕ} {U : N → ℝ} (hUs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ U)
    (ht : P.AreLevelsTransversal U) (hU : P.IsEdgeRise φ₀ δ η w k U)
    (hsf : ∀ i, SphereFree (P.levelSlice U i)) {m : ℕ}
    (hm : ∀ i : ℤ, i = 0 ∨ i = k → ∃ hfin : (range (connectedComponent :
      {x | x ∈ P.edge ∧ U x = i + 1 / 2} → Set {x | x ∈ P.edge ∧ U x = i + 1 / 2})).Finite,
        hfin.toFinset.card ≤ m) (i : ℤ) :
    ∃ χ, HasEulerChar ↥(P.levelSlice U i) χ ∧ (i ∈ Finset.Ioo (0 : ℤ) k →
      χ ≤ eulerCharacteristic P.rPlus) ∧ ((i = 0 ∨ i = k) → χ ≤ m) ∧
      (i ∉ Finset.Icc (0 : ℤ) k → χ ≤ 0) := by
  obtain ⟨χ, hχ⟩ := (exists_hasEulerChar_levelSlice hN hUs ht i).2
  have hw4 : w ≤ 1 / 4 := by linarith [hη.2]
  have hrise := fun x => turnRise_mem_Icc (φ₀ := φ₀) hw hw4 hη.1.le (by linarith [hη.2]) x
  refine ⟨χ, hχ, fun hi => ?_, fun hi => ?_, fun hi => ?_⟩
  · obtain ⟨hi0, hik⟩ := Finset.mem_Ioo.1 hi
    have hi0' : (1 : ℝ) ≤ i := by exact_mod_cast hi0
    have hik' : (i : ℝ) + 1 ≤ k := by exact_mod_cast hik
    obtain ⟨g, hg, ⟨e⟩⟩ := exists_isCompetitor_levelSlice hUs ht i hs.1
      (fun x hx hxs => by rw [hU.below x hx hxs]; linarith [(hrise x).2])
      (fun x hx hxs => by rw [hU.above x hx hxs]; linarith [(hrise x).1])
      (fun x hx hxs => hU.exists_rising_vector hUs hs hx hxs) (hsf i)
    rw [← (hχ.of_homeomorph e).eulerCharacteristic_eq]
    exact hP.chi_le g hg
  · obtain ⟨hfin, hle⟩ := hm i hi
    obtain ⟨a, ha, hal⟩ := exists_hasEulerChar_levelSlice_le hN hUs ht i (hsf i) hfin
    rw [hχ.unique ha]
    exact hal.trans (by exact_mod_cast hle)
  · have hemp : IsEmpty {x | x ∈ P.edge ∧ U x = i + 1 / 2} := by
      refine (isEmpty_subtype _).2 fun x ⟨hx, hxU⟩ => hi ?_
      obtain ⟨h0, h1⟩ := hU.mem_Icc x hx
      rw [hxU] at h0 h1
      have a : ((-1 : ℤ) : ℝ) < i := by push_cast; linarith
      have b : (i : ℝ) < ((k + 1 : ℤ) : ℝ) := by push_cast; linarith
      have a' := Int.cast_lt.1 a
      have b' := Int.cast_lt.1 b
      exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
    obtain ⟨a, ha, hal⟩ := exists_hasEulerChar_levelSlice_le hN hUs ht i (hsf i) (Set.toFinite _)
    rw [hχ.unique ha]
    simpa [range_eq_empty] using hal

/-- In a taut piece a sphere free sheet with `k` copies of `R₊` has an Euler characteristic at
most `k` times that of `R₊` plus a constant. -/
theorem exists_chi_le_of_isTaut (hN : IsOrientableManifold 3 N) (hP : P.IsTaut)
    (h₀ : P.IsSheet φ₀) (hs : P.IsStraight φ₀ δ) (ho : P.IsSideChoice δ o) :
    ∃ C : ℤ, ∀ k φ, P.IsRepresentative φ₀ δ o k φ →
      eulerCharacteristic ↥(P.sheet φ) ≤ k * eulerCharacteristic P.rPlus + C := by
  obtain ⟨φ₁, hφ₁⟩ := exists_isRepresentative_of_spheresBoundBalls hP.spheresBoundBalls h₀ hs.1 ho 0
  obtain ⟨a₁, b₁, u₁, ha₁, hb₁, hu₁, hφu₁, hu₁e⟩ := hφ₁.isShifted
  have hz : ∀ {a : ℝ → ℝ}, IsProfile δ 0 a → ∀ t, a t = 0 := fun ha t =>
    le_antisymm (by simpa using (ha.mem_Icc t).2) (ha.mem_Icc t).1
  have hu₁0 : ∀ x ∈ P.edge, u₁ x = 0 := fun x hx => by
    rw [hu₁e x hx, hz ha₁, hz hb₁]
    ring
  have hedge₁ : EqOn φ₁ φ₀ P.edge := fun x hx => by
    simp [hφu₁ x (edge_subset_side hx), hu₁0 x hx]
  have hs₁ : P.IsStraight φ₁ δ := by
    obtain ⟨h1, h2, W, e, hW, hSW, he, hbij, hfib⟩ := hs
    refine ⟨h1, h2, W, e, hW, hSW, he, hbij, fun x hx t ht => ⟨(hfib x hx t ht).1, ?_⟩⟩
    rw [hedge₁ (hbij.mapsTo (mk_mem_prod hx ht)).1, hedge₁ hx.1]
    exact (hfib x hx t ht).2
  obtain ⟨η₁, hη₁, hη₁4, hturn⟩ := hφ₁.isSheet.exists_turnedMap
  obtain ⟨η₂, hη₂, hη₂4, m, hm⟩ := hφ₁.isSheet.exists_forall_card_edgeLevel hs₁
  obtain ⟨c₁, hc₁⟩ := hφ₁.isSheet.exists_hasEulerChar hN
  have hrimfin := hφ₁.isSheet.finite_components_rim
  refine ⟨max (hrimfin.toFinset.card : ℤ) (2 * m - eulerCharacteristic P.rPlus - c₁),
    fun k φ hφ => ?_⟩
  obtain ⟨a, b, u, ha, hb, hu, hφu, hue⟩ := hφ.isShifted
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · -- no copies: the rim is that of the first sheet
    have hrim : P.rim φ = P.rim φ₁ := by
      ext x
      have h : ∀ hx : x ∈ P.edge, φ x = φ₁ x := fun hx => by
        rw [hedge₁ hx, hφu x (edge_subset_side hx), hue x hx]
        simp [hz ha, hz hb]
      exact and_congr_right fun hx => by rw [h hx]
    have hfin : (range (connectedComponent : P.rim φ → Set (P.rim φ))).Finite ∧
        ∀ h : (range (connectedComponent : P.rim φ → Set (P.rim φ))).Finite,
          h.toFinset.card ≤ hrimfin.toFinset.card := by
      rw [hrim]
      exact ⟨hrimfin, fun h => le_rfl⟩
    obtain ⟨χ, hχ, hle⟩ := hφ.isSheet.exists_hasEulerChar_le hN hφ.sphereFree hfin.1
    rw [hχ.eulerCharacteristic_eq, Nat.cast_zero, zero_mul, zero_add]
    exact hle.trans ((Nat.cast_le.2 (hfin.2 _)).trans (le_max_left _ _))
  have hsh : P.IsShifted φ₁ δ o k φ := by
    refine ⟨a, b, fun x => u x - u₁ x, ha, hb, hu.sub hu₁, fun x hx => ?_, fun x hx => ?_⟩
    · rw [hφu₁ x hx, hφu x hx, mul_assoc (φ₀ x), ← Circle.coe_mul, ← Circle.exp_add]
      ring_nf
    · show u x - u₁ x = _
      rw [hu₁0 x hx, sub_zero, hue x hx]
  obtain ⟨a, b, u, ha, hb, hu, hφu, hue⟩ := id hsh
  obtain ⟨η, ⟨hη0, hηlt⟩, hp, -⟩ := hsh.exists_isTransversePair hs₁ ho hφ.isSheet hφ₁.isSheet
    (lt_min hη₁ hη₂) ((min_le_left _ _).trans hη₁4)
    fun η hη => (hturn η (hη.trans_le (min_le_left _ _))).1
  obtain ⟨hηη₁, hηη₂⟩ := lt_min_iff.1 hηlt
  have hη4 : η < 1 / 4 := hηη₂.trans_le hη₂4
  obtain ⟨-, ⟨eη⟩⟩ := hturn η (by rwa [abs_of_pos hη0])
  set ψ := turnedMap φ₁ η
  have hψfree : SphereFree (P.sheet ψ) := hφ₁.sphereFree.of_homeomorph eη
  have hψχ : eulerCharacteristic ↥(P.sheet ψ) = c₁ := (hc₁.of_homeomorph eη).eulerCharacteristic_eq
  obtain ⟨φ', ψ', v, V, hd, hp', hχle, hψ', hv, w₀, hw₀, hsf⟩ :=
    hp.exists_sphereFree_slices_of_spheresBoundBalls hN hP.spheresBoundBalls hφ.sphereFree hψfree
      (u := fun x => η + u x)
      (continuousOn_const.add hu) fun x hx => by
        show φ x = φ₁ x * _ * _
        rw [hφu x hx, mul_assoc (φ₁ x), ← Circle.coe_mul, ← Circle.exp_add]
        ring_nf
  obtain ⟨w₁, hw₁, -, hwidth⟩ := hd.exists_width hp'
  obtain ⟨w₂, hw₂, -, hsum⟩ := hd.hasEulerChar_doubleSum hp'
  set w := min (min w₀ w₁) (min w₂ η) / 3
  have hmin : 0 < min (min w₀ w₁) (min w₂ η) := lt_min (lt_min hw₀ hw₁) (lt_min hw₂ hη0)
  have hw : 0 < w := div_pos hmin three_pos
  have hlt : w < w₀ ∧ w < w₁ ∧ w < w₂ ∧ 2 * w < η := by
    have h : 3 * w = min (min w₀ w₁) (min w₂ η) := by
      show 3 * (_ / 3) = _
      ring
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      linarith [min_le_left (min w₀ w₁) (min w₂ η), min_le_right (min w₀ w₁) (min w₂ η),
        min_le_left w₀ w₁, min_le_right w₀ w₁, min_le_left w₂ η, min_le_right w₂ η]
  obtain ⟨hww₀, hww₁, hww₂, hwη⟩ := hlt
  have hw4 : w ≤ 1 / 4 := by linarith
  set U := levelFun w v φ' ψ'
  have hUs := hd.contMDiff_levelFun hw hw4
  have ht := hwidth w ⟨hw, hww₁⟩
  have hU : P.IsEdgeRise φ₁ δ η w k U := hd.isEdgeRise hs.1 hw hw4 hη0 hη4.le hψ' ho ha hb
    fun x hx => (hv hx).trans (congrArg (η + ·) (hue x hx))
  choose χ hχ hmid hext hout using exists_eulerChar_levelSlice_le hN hP hs₁ ⟨hη0, hη4⟩ hw hwη hUs
    ht hU (hsf w ⟨hw, hww₀⟩) (hm η ⟨hη0, hηη₂⟩ w hw hwη k U hk hU)
  obtain ⟨M, -, hM⟩ := exists_sum_levelSlice hN hUs ht
  set n : ℕ := M + k
  obtain ⟨χ', hχ', hL⟩ := hM (Finset.Icc (-(n : ℤ)) n)
    (Finset.Icc_subset_Icc (by simp [n]) (by simp [n]))
  obtain ⟨c', hc'⟩ := hp'.isSheet_left.exists_hasEulerChar hN
  obtain ⟨d', hd'⟩ := hp'.isSheet_right.exists_hasEulerChar hN
  have htot := hL.unique (hsum w ⟨hw, hww₂⟩ c' d' hc' hd')
  rw [hψχ, hc'.eulerCharacteristic_eq, hd'.eulerCharacteristic_eq, ← htot] at hχle
  have hbound : ∑ i ∈ Finset.Icc (-(n : ℤ)) n, χ' i ≤
      ((k : ℤ) - 1) * eulerCharacteristic P.rPlus + 2 * m := by
    have hsub : Finset.Icc (0 : ℤ) k ⊆ Finset.Icc (-(n : ℤ)) n :=
      Finset.Icc_subset_Icc (by simp) (by simp [n])
    have hne : (0 : ℤ) ≠ k := by omega
    have hsplit : Finset.Icc (0 : ℤ) k = insert 0 (insert (k : ℤ) (Finset.Ioo 0 (k : ℤ))) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioo]
      omega
    rw [Finset.sum_congr rfl fun i _ => (hχ' i).unique (hχ i), ← Finset.sum_sdiff hsub, hsplit,
      Finset.sum_insert (by simp [hne]), Finset.sum_insert (by simp)]
    have h1 : ∑ i ∈ Finset.Ioo (0 : ℤ) k, χ i ≤
        ((k : ℤ) - 1) * eulerCharacteristic P.rPlus := by
      refine (Finset.sum_le_card_nsmul _ _ _ fun i hi => hmid i hi).trans (le_of_eq ?_)
      rw [Int.card_Ioo, nsmul_eq_mul]
      congr 1
      omega
    have h2 : ∑ i ∈ Finset.Icc (-(n : ℤ)) n \
        insert 0 (insert (k : ℤ) (Finset.Ioo 0 (k : ℤ))), χ i ≤ 0 :=
      Finset.sum_nonpos fun i hi => hout i (hsplit ▸ (Finset.mem_sdiff.1 hi).2)
    linarith [hext 0 (Or.inl rfl), hext k (Or.inr rfl)]
  linarith [le_max_right (hrimfin.toFinset.card : ℤ) (2 * m - eulerCharacteristic P.rPlus - c₁)]

end Canon.Sutured.Piece

end
