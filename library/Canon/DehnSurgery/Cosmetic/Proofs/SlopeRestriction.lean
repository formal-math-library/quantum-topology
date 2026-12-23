/-
The slopes of a purely cosmetic pair: proof.
-/
import Canon.DehnSurgery.Cosmetic.Proofs.FiveHalves
import Canon.DehnSurgery.Cosmetic.Proofs.GenusOne
import Canon.DehnSurgery.Cosmetic.Proofs.OppositeSlopes
import Canon.DehnSurgery.Cosmetic.Proofs.SlopeCases
import Canon.DehnSurgery.Cosmetic.Statements

/-!
# The slopes of a purely cosmetic pair

The restriction of Hanselman on the slopes of a purely cosmetic pair, from the graded cones of
opposite slopes and the monodromy of the kept classes.

## Main results

* `DehnSurgery.slopes_eq_two_or_reciprocal_of_purelyCosmetic_proved`
-/

noncomputable section

open scoped Manifold ContDiff

open FarFloer.Cosmetic

namespace DehnSurgery

/-- Opposite slopes `P / q`, `-P / q` of a cosmetic pair on a non-trivial knot have `P = 1`, or
`P = 2` and `q = 1`. -/
private theorem numerator_eq_of_opposite
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : ¬ K.IsotopicB Knot.unknot.toSphere) {T : Knot.Tube K} (hT : T.IsZeroFramed)
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M']
    [IsManifold (𝓡 3) ∞ M'] {oM' : Manifold.Orientation (𝓡 3) M'}
    {P q : ℕ} (hP : 1 ≤ P) (hq : 1 ≤ q)
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => (P : ℤ))
      (fun _ => (q : ℤ)) oM)
    (hM' : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => -(P : ℤ))
      (fun _ => (q : ℤ)) oM')
    {e : M ≃ₜ M'} (he : oM.HomeomorphPreserves oM' e) :
    P = 1 ∨ (P = 2 ∧ q = 1) := by
  by_cases hgenus : Knot.genus K = 1
  · exact (false_of_seifertGenus_eq_one_of_opposite hgenus hT hP hq hM hM' he).elim
  rcases (by omega : P = 1 ∨ 2 ≤ P) with hP1 | hP2
  · exact Or.inl hP1
  obtain ⟨hco, hdvd⟩ := dvd_sq_add_one_of_opposite hT hP2 hq hM hM' he
  obtain ⟨G, C, hC, hcol, hmodel, h0, h1, h2, hV, -, π, hπ⟩ :=
    exists_oppositeComplex hT hP hq hq hM hM' he
  rcases two_one_or_keeps_of_cones hK hgenus hC hcol hmodel h0 h1 h2 hV hP2 hq hco π hπ with
    h | ⟨hqP, hq2, -⟩
  · exact Or.inr h
  rcases (by omega : q = 1 ∨ q = 2) with rfl | rfl
  · have := Int.le_of_dvd (by norm_num) hdvd
    exact Or.inr ⟨by push_cast at this; omega, rfl⟩
  refine (false_of_keeps_first_two hT hqP hq hM hM' he
    fun G C hC hcol hmodel h0 h1 h2 hV _ π hπ x => ?_).elim
  rcases two_one_or_keeps_of_cones hK hgenus hC hcol hmodel h0 h1 h2 hV hP2 hq hco π hπ with
    h | ⟨-, -, h⟩
  · omega
  · simpa [Nat.mod_eq_of_lt hqP] using h x

/-- **Hanselman's restriction on cosmetic slopes**, proved.

Route: the theorem of Ni and Wu on the two slopes comes in three parts. They are finite with one
numerator, by first homology and, in place of the theorem of Gordon and Luecke, hook ranks
(`FarFloer.Cosmetic.exists_same_numerator`), they are opposite
(`FarFloer.Cosmetic.eq_neg_of_homeomorphPreserves`), and the Dedekind sum vanishes
(`FarFloer.Cosmetic.dvd_sq_add_one_of_opposite`). The rational surgery formula and the theorem of
Boyer and Lines enter by `FarFloer.Cosmetic.exists_oppositeComplex`, the detection of the genus by
`FurtherProofs.RationalSurgery.FarFloer.Cosmetic.one_lt_finrank_hatSpace_outer`, Wang's theorem by
`FarFloer.Cosmetic.false_of_seifertGenus_eq_one_of_opposite`. Departing from the source's immersed
curves, the cases come from the graded cones (`FarFloer.Cosmetic.two_one_or_keeps_of_cones`). In
place of a sum of correction terms of lens spaces, `5 / 2` is excluded by the monodromy of the two
kept classes on the meridian (`FarFloer.Cosmetic.false_of_keeps_first_two`). -/
theorem slopes_eq_two_or_reciprocal_of_purelyCosmetic_proved
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : ¬ K.IsotopicB Knot.unknot.toSphere) (T : Knot.Tube K) (hT : T.IsZeroFramed)
    (p q p' q' : ℤ) (hne : p * q' ≠ p' * q)
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (oM : Manifold.Orientation (𝓡 3) M)
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => p)
      (fun _ => q) oM)
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M']
    [IsManifold (𝓡 3) ∞ M'] (oM' : Manifold.Orientation (𝓡 3) M')
    (hM' : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => p')
      (fun _ => q') oM')
    (hhom : ∃ h : M ≃ₜ M', oM.HomeomorphPreserves oM' h) :
    q ≠ 0 ∧ q' ≠ 0 ∧
      (({(p : ℚ) / q, (p' : ℚ) / q'} : Set ℚ) = {2, -2} ∨
        ∃ n : ℤ, n ≠ 0 ∧
          ({(p : ℚ) / q, (p' : ℚ) / q'} : Set ℚ) = {1 / (n : ℚ), -(1 / (n : ℚ))}) := by
  obtain ⟨e, he⟩ := hhom
  obtain ⟨hp, hq, hq', r, hr, hrq, hval, hM''⟩ := exists_same_numerator hK hT hne hM hM' he
  obtain rfl := eq_neg_of_homeomorphPreserves hK hT hp hq hr (Ne.symm hrq) hM hM'' he
  refine ⟨hq, hq', ?_⟩
  rw [hval, Int.cast_neg, div_neg]
  clear hval hM' hne hrq hr hq'
  wlog hp' : 0 < p generalizing p q
  · have := this (-p) (-q) (hM.neg_coefficients fun _ => Or.inr ⟨rfl, rfl⟩) (by omega) (by omega)
      (hM''.neg_coefficients fun _ => Or.inr ⟨rfl, rfl⟩) (by omega)
    simpa [neg_div_neg_eq] using this
  obtain ⟨P, rfl⟩ : ∃ P : ℕ, p = P := ⟨p.toNat, by omega⟩
  rcases lt_or_gt_of_ne hq with hq' | hq'
  · obtain ⟨a, rfl⟩ : ∃ a : ℕ, q = -(a : ℤ) := ⟨(-q).toNat, by omega⟩
    rcases numerator_eq_of_opposite hK hT (P := P) (q := a) (by omega) (by omega)
      (by simpa using hM'') (hM.neg_coefficients fun _ => Or.inr ⟨rfl, (neg_neg _).symm⟩)
      (he.symm_of_isInteriorPoint fun y _ => BoundarylessManifold.isInteriorPoint) with
      rfl | ⟨rfl, rfl⟩
    · exact Or.inr ⟨-(a : ℤ), by omega, by simp⟩
    · exact Or.inl (by norm_num [Set.pair_comm])
  · obtain ⟨a, rfl⟩ : ∃ a : ℕ, q = a := ⟨q.toNat, by omega⟩
    rcases numerator_eq_of_opposite hK hT (P := P) (q := a) (by omega) (by omega)
      hM (hM''.neg_coefficients fun _ => Or.inr ⟨rfl, (neg_neg _).symm⟩) he with rfl | ⟨rfl, rfl⟩
    · exact Or.inr ⟨(a : ℤ), by omega, by simp⟩
    · exact Or.inl (by norm_num)

end DehnSurgery

end
