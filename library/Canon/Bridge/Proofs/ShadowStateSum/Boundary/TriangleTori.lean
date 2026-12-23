/-
The solid torus of a triangle.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.TriangleTori.Corners
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.TriangleTori.HalfAngle
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.TriangleTori.Rim

/-!
# The solid torus of a triangle

The piece of a triangle is a disc times the circle of its fibre.  Its boundary torus runs through
the three corners, each having the third of the rim round its vertex.

## Main results

* `Canon.ShadowRow.exists_triangleChart`: the chart of the piece;
* `Canon.ShadowRow.cornerPiece_inter_levelPiece_triangle`: the part of the torus in a corner.
-/

noncomputable section

open Set Metric Geometry Geometry.SimplicialComplex Canon Canon.Ends Canon.GluingSpines Topology
open scoped Real

namespace Canon.ShadowRow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {K : SimplicialComplex ℝ E} {X : Set E} {a b c x : E}
  (hcard : ∀ r ∈ (restrict K X).faces, r.card ≤ 3)
  (ht : ({a, b, c} : Finset E) ∈ (restrict K X).faces)

include hcard ht

/-- The three weights of a point of the piece. -/
theorem exists_weights (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hx : x ∈ levelPiece K X {a, b, c}) :
    ∃ w ∈ stdSimplex ℝ (Fin 3), (∀ u ∈ ({a, b, c} : Finset E),
        pieceWeight K {a, b, c} x u = triangleWeights a b c w u) ∧
      piecePoint K {a, b, c} (triangleWeights a b c w) (fibrePoint K {a, b, c} x) = x := by
  have hne : ({a, b, c} : Finset E).Nonempty := ⟨a, by simp⟩
  obtain ⟨hb, hleft, -⟩ := bijOn_piecePoint (K := K) ht.2 hne hcard
  let p := pieceWeight K {a, b, c} x
  have hsum := sum_pieceWeight hcard ht.2 hne hx
  rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc] at hsum
  obtain ⟨ea, eb, ec⟩ := triangleWeights_apply hab hac hbc ![p a, p b, p c]
  have heq : ∀ u ∈ ({a, b, c} : Finset E), p u = triangleWeights a b c ![p a, p b, p c] u := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> simp [ea, eb, ec]
  refine ⟨![p a, p b, p c], ⟨fun i => ?_, by simp [Fin.sum_univ_three, p, ← hsum, add_assoc]⟩,
    heq, ?_⟩
  · have h := fun u (hu : u ∈ ({a, b, c} : Finset E)) => (hb.mapsTo hx).1.1 ⟨u, hu⟩
    fin_cases i
    exacts [h a (by simp), h b (by simp), h c (by simp)]
  · conv_rhs => rw [← hleft x hx]
    exact congrArg (fibrePoint K _ x + ·) (Finset.sum_congr rfl fun u hu => by rw [← heq u hu])

/-- The point of the piece at given weights, back to the weights and the point of the fibre. -/
theorem piecePoint_triangleWeights (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {w : Fin 3 → ℝ}
    (hw : w ∈ stdSimplex ℝ (Fin 3)) {z : E} (hz : z ∈ levelFibre K X {a, b, c}) :
    piecePoint K {a, b, c} (triangleWeights a b c w) z ∈ levelPiece K X {a, b, c} ∧
      (∀ i, pieceWeight K {a, b, c} (piecePoint K {a, b, c} (triangleWeights a b c w) z)
        (![a, b, c] i) = w i) ∧
      fibrePoint K {a, b, c} (piecePoint K {a, b, c} (triangleWeights a b c w) z) = z := by
  have hne : ({a, b, c} : Finset E).Nonempty := ⟨a, by simp⟩
  obtain ⟨h0, h1⟩ := triangleWeights_spec hab hac hbc hw
  obtain ⟨hmem, hwt, hfib⟩ := (bijOn_piecePoint ht.2 hne hcard).2.2 _ h0 h1 z hz
  obtain ⟨ea, eb, ec⟩ := triangleWeights_apply hab hac hbc w
  refine ⟨hmem, fun i => ?_, hfib⟩
  rw [hwt _ (by fin_cases i <;> simp)]
  fin_cases i
  exacts [ea, eb, ec]

/-- **The chart of the piece of a triangle**: the disc over the rim times the circle. -/
theorem exists_triangleChart [FiniteDimensional ℝ E] (hK : K.faces.Finite) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) {φ : Circle → E} (hφ : Continuous φ)
    (hφ' : BijOn φ univ (levelFibre K X {a, b, c})) :
    ∃ χ : ℂ × Circle → E, ContinuousOn χ (closedBall 0 1 ×ˢ univ) ∧
      BijOn χ (closedBall 0 1 ×ˢ univ) (levelPiece K X {a, b, c}) ∧
      (∀ (s : ℝ) β, χ (Circle.exp (2 * π * s), β) =
        piecePoint K {a, b, c} (triangleRim a b c s) (φ β)) ∧
      ∀ z β, ‖z‖ ≤ 1 →
        ((∃ v, {v} ∈ (restrict K X).faces ∧ χ (z, β) ∈ cornerPiece K X v) ↔ ‖z‖ = 1) := by
  obtain ⟨W, hWc, hW, hWexp, hWrim⟩ := exists_discWeights
  have hne : ({a, b, c} : Finset E).Nonempty := ⟨a, by simp⟩
  have hpt := fun (p : ℂ × Circle) (hp : p ∈ closedBall (0 : ℂ) 1 ×ˢ univ) =>
    piecePoint_triangleWeights hcard ht hab hac hbc (hW.mapsTo hp.1) (hφ'.mapsTo (mem_univ p.2))
  refine ⟨fun p => piecePoint K {a, b, c} (triangleWeights a b c (W p.1)) (φ p.2), ?_,
    ⟨fun p hp => (hpt p hp).1, fun p hp q hq e => ?_, fun x hx => ?_⟩,
    fun s β => by show piecePoint K _ (triangleWeights a b c (W _)) _ = _; rw [hWexp]; rfl,
    fun z β hz => ?_⟩
  · refine continuousOn_piecePoint hK (fun u _ => ?_) (hφ.comp continuous_snd).continuousOn
      fun p _ => (hφ'.mapsTo (mem_univ p.2)).1.1.1
    have hW' : ContinuousOn (fun p : ℂ × Circle => W p.1) (closedBall 0 1 ×ˢ univ) :=
      hWc.comp continuousOn_fst fun p hp => hp.1
    have hWi := fun i => continuousOn_pi.1 hW' i
    unfold triangleWeights
    split_ifs
    exacts [hWi 0, hWi 1, hWi 2, continuousOn_const]
  · obtain ⟨-, hwp, hfp⟩ := hpt p hp
    obtain ⟨-, hwq, hfq⟩ := hpt q hq
    exact Prod.ext (hW.injOn hp.1 hq.1 (funext fun i => by rw [← hwp i, ← hwq i]; simp only [e]))
      (hφ'.injOn (mem_univ _) (mem_univ _) (by rw [← hfp, ← hfq]; exact congrArg _ e))
  · obtain ⟨w, hw, -, he⟩ := exists_weights hcard ht hab hac hbc hx
    obtain ⟨z, hz, rfl⟩ := hW.surjOn hw
    obtain ⟨β, -, hβ⟩ := hφ'.surjOn (fibrePoint_spec ht.2 hne hx).1
    exact ⟨(z, β), ⟨hz, mem_univ β⟩, by simp only [hβ, he]⟩
  · have hzD : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz
    obtain ⟨hmem, hwt, -⟩ := hpt (z, β) ⟨hzD, mem_univ β⟩
    rw [exists_cornerPiece_iff hcard ht (Finset.card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩) hmem,
      ← hWrim z hzD]
    simp only [← pieceWeight_eq_zero_iff hcard ht.2 hne hmem]
    refine ⟨fun ⟨u, hu, h⟩ => ?_, fun ⟨i, hi⟩ => ⟨![a, b, c] i, by fin_cases i <;> simp, ?_⟩⟩
    · obtain ⟨i, rfl⟩ : ∃ i, ![a, b, c] i = u := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl
        exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
      exact ⟨i, (hwt i).symm.trans h⟩
    · exact (hwt i).trans hi

/-- **The corner at the middle vertex has the middle third of the rim.** -/
theorem cornerPiece_inter_levelPiece_triangle (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    cornerPiece K X b ∩ levelPiece K X {a, b, c} =
      (fun p : ℝ × E => piecePoint K {a, b, c} (triangleRim a b c p.1) p.2) ''
        (Icc (1 / 6) (1 / 2) ×ˢ levelFibre K X {a, b, c}) := by
  have hne : ({a, b, c} : Finset E).Nonempty := ⟨a, by simp⟩
  have hc : ({a, b, c} : Finset E).card = 3 :=
    Finset.card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩
  have hiff := fun {y : E} (hy : y ∈ levelPiece K X {a, b, c}) =>
    mem_cornerPiece_iff_of_triangle (v := b) hcard ht hc (by simp) hy
  refine Subset.antisymm ?_ ?_
  · rintro y ⟨hyc, hy⟩
    obtain ⟨w, hw, hweq, he⟩ := exists_weights hcard ht hab hac hbc hy
    obtain ⟨hle, u, hu, hub, h8⟩ := (hiff hy).1 hyc
    obtain ⟨ea, eb, ec⟩ := triangleWeights_apply hab hac hbc w
    have hle' : w 0 ≤ w 1 ∧ w 2 ≤ w 1 := by
      rw [← ea, ← eb, ← ec, ← hweq a (by simp), ← hweq b (by simp), ← hweq c (by simp),
        pieceWeight_le_iff hcard ht.2 hne hy, pieceWeight_le_iff hcard ht.2 hne hy]
      exact ⟨hle a (by simp), hle c (by simp)⟩
    have h0 := (hweq u hu).symm.trans ((pieceWeight_eq_zero_iff hcard ht.2 hne hy u).2 h8)
    obtain ⟨i, hi⟩ : ∃ i, w i = 0 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      exacts [⟨0, ea ▸ h0⟩, ⟨1, eb ▸ h0⟩, ⟨2, ec ▸ h0⟩]
    obtain ⟨s, rfl⟩ := exists_rimWeights_eq hw hi
    rw [← rimWeights_fract] at hle'
    refine ⟨(Int.fract s, fibrePoint K {a, b, c} y),
      ⟨(rimWeights_middle ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩).1 hle',
        (fibrePoint_spec ht.2 hne hy).1⟩, ?_⟩
    show piecePoint K _ (triangleWeights a b c (rimWeights (Int.fract s))) _ = y
    rw [rimWeights_fract, he]
  · rintro _ ⟨⟨s, z⟩, ⟨hs, hz⟩, rfl⟩
    obtain ⟨hw, i, hi⟩ := rimWeights_spec s
    obtain ⟨hmem, hwt, -⟩ := piecePoint_triangleWeights hcard ht hab hac hbc hw hz
    refine ⟨(hiff hmem).2 ⟨fun u hu => ?_, ![a, b, c] i, by fin_cases i <;> simp, ?_, ?_⟩, hmem⟩
    · obtain ⟨hl, hr⟩ := (rimWeights_middle ⟨by linarith [hs.1], by linarith [hs.2]⟩).2 hs
      rw [← pieceWeight_le_iff hcard ht.2 hne hmem]
      have e1 : pieceWeight K _ _ b = rimWeights s 1 := hwt 1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      exacts [((hwt 0).trans_le hl).trans e1.ge, le_rfl, ((hwt 2).trans_le hr).trans e1.ge]
    · intro e
      have h1 : rimWeights s 1 = 0 := by
        fin_cases i
        exacts [absurd e hab, hi, absurd e hbc.symm]
      have := hw.2
      rw [Fin.sum_univ_three] at this
      obtain ⟨hl, hr⟩ := (rimWeights_middle ⟨by linarith [hs.1], by linarith [hs.2]⟩).2 hs
      linarith [hw.1 0, hw.1 2]
    · exact (pieceWeight_eq_zero_iff hcard ht.2 hne hmem _).1 ((hwt i).trans hi)

end Canon.ShadowRow

end
