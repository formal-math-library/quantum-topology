/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Present.ArcTurns
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Present.GraphCurves
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Present.GraphLift
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Present.Reparam
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Present.Straight.Lift
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Present.ThickConfiguration
import Canon.Lemmas.FurtherProofs.SurgeryHQFT.Proofs.Kink.DrawnStrand

/-!
# A straight lifted graph drawn as a closed braid

The surgery link and the closed curves of a straight lifted graph are drawn as a closed braid by
a diffeomorphism of space which carries the coupons onto the drawn ones.  A further isotopy that
rests on coupons and arcs gives the link its drawn parameters, so the lift becomes a drawing in
which the middle lines of the arcs are drawn up to their parameters.

## Main results

* `FieldTheoryResults.SurgeryHQFT.GraphLift.exists_graphBraid_isLoose`: the loose drawing of a straight lift.
* `FieldTheoryResults.SurgeryHQFT.exists_graphBraid_isLoose`: every closed filling with coupons has one.
-/

open Set Filter Function CategoryTheory TensorCat DefectTQFT HQFT
open scoped Manifold ContDiff Topology

universe w w' v' v u

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

open Braid Braid.ClosedBraid IsotopyExtension

private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Scaling the second axis by a positive factor is a diffeomorphism with positive Jacobian. -/
theorem exists_scale {c : ℝ} (hc : 0 < c) :
    ∃ A : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3, (∀ y, A y = !₂[y 0, c * y 1, y 2]) ∧
      ∀ y, 0 < (fderiv ℝ A y).det := by
  set T : E3 →L[ℝ] E3 := Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal ![1, c, 1]) with hT
  set T' : E3 →L[ℝ] E3 := Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal ![1, c⁻¹, 1]) with hT'
  have happ : ∀ y i, T y i = ![1, c, 1] i * y i := fun y i => by
    simp [hT, Matrix.mulVec_diagonal]
  have happ' : ∀ y i, T' y i = ![1, c⁻¹, 1] i * y i := fun y i => by
    simp [hT', Matrix.mulVec_diagonal]
  let A : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3 :=
    { toFun := T
      invFun := T'
      left_inv := fun y => by
        ext i
        rw [happ', happ]
        fin_cases i <;> simp [hc.ne']
      right_inv := fun y => by
        ext i
        rw [happ, happ']
        fin_cases i <;> simp [hc.ne']
      contMDiff_toFun := T.contDiff.contMDiff
      contMDiff_invFun := T'.contDiff.contMDiff }
  refine ⟨A, fun y => ?_, fun y => ?_⟩
  · show T y = _
    ext i
    rw [happ]
    fin_cases i <;> simp
  · show 0 < (fderiv ℝ T y).det
    rw [T.fderiv, ContinuousLinearMap.det, hT, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin,
      Matrix.toEuclideanLin, Matrix.toLpLin_eq_toLin, LinearMap.det_toLin, Matrix.det_diagonal]
    simp [Fin.prod_univ_three, hc]

/-- Positive Jacobians multiply. -/
theorem fderiv_comp_det_pos {f g : E3 → E3} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfd : ∀ y, 0 < (fderiv ℝ f y).det) (hgd : ∀ y, 0 < (fderiv ℝ g y).det) (y : E3) :
    0 < (fderiv ℝ (fun y => f (g y)) y).det := by
  rw [show (fun y => f (g y)) = f ∘ g from rfl,
    fderiv_comp y (hf.differentiable (by simp) _) (hg.differentiable (by simp) y),
    ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
  exact mul_pos (hfd _) (hgd _)

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {P : Filling S φ}

/-- Near a box a space box maps into every open set into which it maps the box. -/
theorem IsSpaceBox.eventually_mem {e : ℝ × ℝ × ℝ → E3} (he : IsSpaceBox e) {V : Set E3}
    (hV : IsOpen V) (h : ∀ q ∈ box, e q ∈ V) : ∀ᶠ q in 𝓝ˢ box, e q ∈ V := by
  obtain ⟨U, hU, hbox, hs, -, -⟩ := he
  exact eventually_of_mem
    ((hs.continuousOn.isOpen_inter_preimage hU hV).mem_nhdsSet.2 fun q hq => ⟨hbox hq, h q hq⟩)
    fun q hq => hq.2

/-- Scaling the second axis makes a slab with its crossing lines thinner. -/
theorem mapDiffeo_scale_slab {n g : ℕ} (L : Knot.Link (𝓡 3) E3 n) {d c : ℝ} (hd : 0 < d)
    (hc : 0 < c) (hc1 : c ≤ 1) {A : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3} (hA : ∀ y, A y = !₂[y 0, c * y 1, y 2])
    (h : ∀ i t, L i t ∈ pageSlab g d → L i t 2 = 0 ∧
      (∃ j : Fin g, L i t 0 = (g : ℝ) + 1 / 2 - (j : ℕ)) ∧ 0 < deriv (L i) t 1)
    (i : Fin n) (t : ℝ) (ht : (L.mapDiffeo A) i t ∈ pageSlab g (c * d)) :
    (L.mapDiffeo A) i t 2 = 0 ∧
      (∃ j : Fin g, (L.mapDiffeo A) i t 0 = (g : ℝ) + 1 / 2 - (j : ℕ)) ∧
      0 < deriv ((L.mapDiffeo A) i) t 1 := by
  have hcd : c * d ≤ d := mul_le_of_le_one_left hd.le hc1
  have hmem : L i t ∈ pageSlab g d := by
    simp only [Knot.Link.mapDiffeo_apply, hA] at ht
    obtain ⟨⟨h0, h0'⟩, h1, h2⟩ := ht
    simp at h0 h0' h1 h2
    rw [abs_of_pos hc] at h1
    exact ⟨⟨by linarith, by linarith⟩, le_of_mul_le_mul_left h1 hc,
      by norm_num at h2 ⊢; linarith⟩
  obtain ⟨hz, hx, hy⟩ := h i t hmem
  have hL : HasDerivAt (L i) (deriv (L i) t) t :=
    ((L.contMDiff i).contDiff.differentiable (by simp) t).hasDerivAt
  set T : E3 →L[ℝ] E3 := Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal ![1, c, 1]) with hT
  have hAT : ∀ y, A y = T y := fun y => by
    rw [hA, hT]
    ext n
    fin_cases n <;> simp [Matrix.mulVec_diagonal]
  rw [show (L.mapDiffeo A) i = fun s => T (L i s) from funext fun s => hAT _,
    show deriv (fun s => T (L i s)) t = T (deriv (L i) t) from
      (T.hasFDerivAt.comp_hasDerivAt t hL).deriv]
  refine ⟨?_, ?_, ?_⟩
  · show T (L i t) 2 = 0
    rw [← hAT, hA]
    simpa using hz
  · obtain ⟨j, hj⟩ := hx
    refine ⟨j, ?_⟩
    show T (L i t) 0 = _
    rw [← hAT, hA]
    simpa using hj
  · rw [← hAT, hA]
    simpa using mul_pos hc hy

/-- **The angle along a closed curve of the graph.**  A map of space that carries such a curve
onto a drawn loop and the lines across the coupons onto the rays of their slots gives along the
curve an angle, which has made `q j` turns where the piece `j` starts, at the slot of its place. -/
theorem GraphLift.exists_curveAngle {Q : GraphLift P} {e : P.graph.Arc ≃ Fin P.ports} {d b η : ℝ}
    (he : ∀ a, (e a : ℕ) = P.portStart a.1 + a.2) (hQ : Q.IsStraight d b η) {N : ℕ}
    (w : List (Fin (N - 1) × Bool)) (slot : Fin P.ports → Fin N) {F : E3 → E3}
    (hline : ∀ (i : Fin P.ports) y, |y| ≤ b →
      F (placeLine P.ports i y) = cyl ((N : ℝ) - (slot i).val, 0) (Real.pi / (4 * b) * y))
    (z : Fin P.ports) (k₀ : Fin N) {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ ∧ (∀ t, 0 < deriv ψ t) ∧ ∀ t, ψ (t + 2 * Real.pi) = ψ t + 2 * Real.pi)
    (hF : ∀ t, F (pieceStrand (e.permCongr P.graph.perm) (Q.piece b e) z
      (minimalPeriod (e.permCongr P.graph.perm) z * t)) = drawnLoop w k₀ (ψ t)) :
    ∃ (Ψ : ℝ → ℝ) (q : ℤ → ℤ), ContDiff ℝ ∞ Ψ ∧ (∀ u, 0 < deriv Ψ u) ∧ StrictMono q ∧
      (∀ j : ℤ, Ψ j = Real.pi / 4 + q j * (2 * Real.pi)) ∧
      (∀ j : ℤ, Ψ (j + 3 / 4) = -(Real.pi / 4) + q (j + 1) * (2 * Real.pi)) ∧
      (∀ (j : ℤ), ∀ v ∈ Icc (0 : ℝ) 1,
        F (Q.piece b e ((e.permCongr P.graph.perm ^ j) z) v) =
          spacePoint N (drawnPoint w k₀ (Ψ (j + v))) (Ψ (j + v))) ∧
      (∀ j : ℤ, (strandPerm w ^ q j) k₀ = slot ((e.permCongr P.graph.perm ^ j) z)) ∧
      ∀ j n : ℤ, q (j + n * minimalPeriod (e.permCongr P.graph.perm) z) =
        q j + n * minimalPeriod (strandPerm w) k₀ := by
  have hpi := Real.pi_pos
  obtain ⟨hb, -, hη, -⟩ := id hQ
  set π := e.permCongr P.graph.perm
  set per := minimalPeriod π z with hperdef
  set mult := minimalPeriod (strandPerm w) k₀ with hmultdef
  have hper : (0 : ℝ) < per := Nat.cast_pos.2 (minimalPeriod_pos π z)
  have hmult : (0 : ℝ) < mult := Nat.cast_pos.2 (minimalPeriod_pos (strandPerm w) k₀)
  let Ψ : ℝ → ℝ := fun u => (mult : ℝ) * ψ (2 * Real.pi * u / per)
  have hΨs : ContDiff ℝ ∞ Ψ := contDiff_const.mul
    (hψ.1.comp ((contDiff_const.mul contDiff_id).div_const _))
  have hΨd : ∀ u, 0 < deriv Ψ u := fun u => by
    have h : HasDerivAt Ψ ((mult : ℝ) *
        (deriv ψ (2 * Real.pi * u / per) * (2 * Real.pi / per))) u := by
      refine (((hψ.1.differentiable (by simp) _).hasDerivAt).comp u ?_).const_mul _
      simpa using ((hasDerivAt_id' u).const_mul (2 * Real.pi)).div_const (per : ℝ)
    rw [h.deriv]
    exact mul_pos hmult (mul_pos (hψ.2.1 _) (div_pos (by positivity) hper))
  have hpt : ∀ (j : ℤ), ∀ v ∈ Icc (0 : ℝ) 1, F (Q.piece b e ((π ^ j) z) v) =
      spacePoint N (drawnPoint w k₀ (Ψ (j + v))) (Ψ (j + v)) := by
    intro j v hv
    have h := hF (2 * Real.pi * (j + v) / per)
    have e1 : (per : ℝ) * (2 * Real.pi * (j + v) / per) / (2 * Real.pi) = v + (j : ℝ) := by
      field_simp
      ring
    simp only [pieceStrand] at h
    rw [e1, Int.floor_add_intCast, Int.fract_add_intCast] at h
    rcases hv.2.lt_or_eq with hlt | rfl
    · rw [Int.floor_eq_zero_iff.2 ⟨hv.1, hlt⟩, Int.fract_eq_self.2 ⟨hv.1, hlt⟩, zero_add] at h
      exact h
    · rw [Int.floor_one, Int.fract_one, zpow_one_add, Equiv.Perm.mul_apply] at h
      have hj := (GraphLift.piece_join he hQ ((π ^ j) z)).self_of_nhds
      rw [add_zero] at hj
      rw [hj]
      exact h
  have hlinePt : ∀ (j : ℤ), ∀ v ∈ Icc (3 / 4 : ℝ) 1,
      ∃ n : ℤ, Ψ (j + v) = Real.pi / 4 * (8 * v - 7) + n * (2 * Real.pi) := by
    intro j v hv
    have h := hpt j v ⟨by linarith [hv.1], hv.2⟩
    have hy : |b * (8 * v - 7)| ≤ b := by
      rw [abs_mul, abs_of_pos hb]
      exact mul_le_of_le_one_right hb.le (abs_le.2 ⟨by linarith [hv.1], by linarith [hv.2]⟩)
    rw [(GraphLift.piece_eventuallyEq_line he hQ hv.1).eq_of_nhds, hline _ _ hy,
      show Real.pi / (4 * b) * (b * (8 * v - 7)) = Real.pi / 4 * (8 * v - 7) by field_simp] at h
    obtain ⟨n, hn, -⟩ := exists_turn_of_drawn_eq w
      (θ₀ := Real.pi / 4 * (8 * v - 7)) (by
        rw [abs_le]; constructor <;> nlinarith [hv.1, hv.2]) h.symm
    exact ⟨n, hn⟩
  obtain ⟨q, hq, hqs, hqe⟩ := exists_turnCount hΨs.continuous
    (strictMono_of_deriv_pos hΨd) hlinePt
  refine ⟨Ψ, q, hΨs, hΨd, hq, hqs, hqe, hpt, fun j => ?_, fun j n => ?_⟩
  · have h := hpt j 0 ⟨le_rfl, zero_le_one⟩
    rw [show Q.piece b e ((π ^ j) z) 0 = placeLine P.ports ((π ^ j) z) b by
        rw [GraphLift.piece, if_pos (by norm_num), show (1 : ℝ) - 4 * 0 / 3 = 1 + 0 by norm_num,
          GraphLift.arc_near_one he hQ _ (by simpa using hη), Equiv.apply_symm_apply]
        simp,
      hline _ _ (by rw [abs_of_pos hb]), add_zero,
      show Real.pi / (4 * b) * b = Real.pi / 4 by field_simp] at h
    obtain ⟨n, hn, hs⟩ := exists_turn_of_drawn_eq w
      (θ₀ := Real.pi / 4) (by rw [abs_of_pos (by positivity)]; linarith) h.symm
    rw [hqs] at hn
    have h2 : ((q j : ℤ) : ℝ) = n :=
      mul_right_cancel₀ (by positivity : (2 * Real.pi) ≠ 0) (by linarith)
    rwa [Int.cast_inj.1 h2]
  · have h : Ψ ((j + n * per : ℤ) : ℝ) = Ψ j + ((n * mult : ℤ) : ℝ) * (2 * Real.pi) := by
      simp only [Ψ]
      rw [show (2 * Real.pi * ((j + n * per : ℤ) : ℝ) / per) =
          2 * Real.pi * j / per + n * (2 * Real.pi) by
        push_cast
        field_simp,
        Knot.Link.add_int_mul_two_pi_of_add_two_pi hψ.2.2]
      push_cast
      ring
    rw [hqs, hqs, add_assoc, ← add_mul] at h
    have h2 := mul_right_cancel₀ (by positivity : (2 * Real.pi) ≠ 0) (add_left_cancel h)
    exact_mod_cast h2

/-- **The map that draws a lift.**  A diffeomorphism of space that carries the link of a lift onto
drawn loops up to parameters and the coupons onto the drawn ones is changed, off the coupons and
the middle lines of the arcs, to one of compact support that keeps the parameters. -/
theorem GraphLift.exists_drawingMap (Q : GraphLift P) {N : ℕ} (w : List (Fin (N - 1) × Bool))
    (ks : Fin Q.components → Fin N) (first : ℕ) (Φ : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3)
    (hdet : ∀ y, 0 < (fderiv ℝ Φ y).det) {ψ : Fin Q.components → ℝ → ℝ}
    (hψ : ∀ i, ContDiff ℝ ∞ (ψ i) ∧ (∀ t, 0 < deriv (ψ i) t) ∧
      ∀ t, ψ i (t + 2 * Real.pi) = ψ i t + 2 * Real.pi)
    (hlink : ∀ i t, Φ (Q.link i t) = drawnLoop w (ks i) (ψ i t))
    (hcoupon : ∀ c, ∀ᶠ p in 𝓝ˢ box,
      Φ (Q.coupon c p) = drawnCoupon N (first + P.portStart c) (P.graph.size c) p) :
    ∃ (D : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3) (KD : Set E3), IsCompact KD ∧ (∀ y, y ∉ KD → D y = y) ∧
      (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3) D ∧
      (∀ i t, D (Q.link i t) = drawnLoop w (ks i) t) ∧
      (∀ c, ∀ᶠ p in 𝓝ˢ box,
        D (Q.coupon c p) = drawnCoupon N (first + P.portStart c) (P.graph.size c) p) ∧
      ∀ a, ∀ t ∈ Icc (0 : ℝ) 1, D (Q.arc a (1 / 2, t, 0)) = Φ (Q.arc a (1 / 2, t, 0)) := by
  have hΦs : ContDiff ℝ ∞ Φ := contMDiff_iff_contDiff.1 Φ.contMDiff
  -- the link with its drawn parameters
  choose χ hχ hχd hχp hψχ hχψ using fun i : Fin Q.components =>
    Knot.exists_inverse_reparam (hψ i).1 (hψ i).2.1 (hψ i).2.2
  set L₂ := (Q.link.reparam χ hχ hχd hχp).mapDiffeo Φ
  have hL₂ : ∀ i t, L₂ i t = Φ (Q.link i (χ i t)) := fun i t => rfl
  have hboxc : IsCompact box := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  -- compact neighbourhoods of the coupons
  have hKc : ∀ c, ∃ Kc : Set (ℝ × ℝ × ℝ), IsCompact Kc ∧ box ⊆ interior Kc ∧
      ContinuousOn (Q.coupon c) Kc ∧ ∀ p ∈ Kc, (∀ i t, Q.link i t ≠ Q.coupon c p) ∧
        Φ (Q.coupon c p) = drawnCoupon N (first + P.portStart c) (P.graph.size c) p := by
    intro c
    obtain ⟨U, hU, hbU, hs, -, -⟩ := Q.isSpaceBox_coupon c
    obtain ⟨W, hW, hbW, hWsub⟩ :=
      mem_nhdsSet_iff_exists.1 ((Q.coupon_eq c).and (hcoupon c))
    obtain ⟨Kc, hKc, hbK, hKU⟩ := exists_compact_between hboxc (hU.inter hW)
      (subset_inter hbU hbW)
    exact ⟨Kc, hKc, hbK, hs.continuousOn.mono fun p hp => (hKU hp).1, fun p hp =>
      ⟨(hWsub (hKU hp).2).1.1, (hWsub (hKU hp).2).2⟩⟩
  choose Kc hKcc hKcb hKcs hKcp using hKc
  set M : Set (ℝ × ℝ × ℝ) := ({1 / 2} : Set ℝ) ×ˢ Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ) with hM
  have hMc : IsCompact M := isCompact_singleton.prod (isCompact_Icc.prod isCompact_singleton)
  have hMbox : M ⊆ box := by
    rintro ⟨s, t, z⟩ ⟨rfl, ht, rfl⟩
    exact GraphLift.middle_mem_box ht
  have harcC : ∀ a, ContinuousOn (Q.arc a) box := fun a => by
    obtain ⟨U, hU, hbU, hs, -, -⟩ := Q.isSpaceBox_arc a
    exact hs.continuousOn.mono hbU
  set B : Set E3 := (⋃ c, Φ '' (Q.coupon c '' Kc c)) ∪ ⋃ a, Φ '' (Q.arc a '' M) with hB
  have hBc : IsClosed B := by
    refine ((isCompact_iUnion fun c => ?_).union (isCompact_iUnion fun a => ?_)).isClosed
    · exact ((hKcc c).image_of_continuousOn (hKcs c)).image hΦs.continuous
    · exact (hMc.image_of_continuousOn ((harcC a).mono hMbox)).image hΦs.continuous
  obtain ⟨H, hH, hHB, hH1⟩ := exists_isotopy_reparam_fixing L₂ hBc (fun i t hmem => by
    rw [hL₂] at hmem
    rcases hmem with h | h <;> simp only [mem_iUnion, mem_image] at h
    · obtain ⟨c, _, ⟨p, hp, rfl⟩, h⟩ := h
      exact (hKcp c p hp).1 i (χ i t) (Φ.injective h).symm
    · obtain ⟨a, _, ⟨p, hp, rfl⟩, h⟩ := h
      exact ((Q.arc_eq a).self_of_nhdsSet p (hMbox hp)).1 i (χ i t) (Φ.injective h).symm)
    hψ
  obtain ⟨_, -, hHl, -⟩ := (hH.2.2 1).1
  have hHs : ContDiff ℝ ∞ (H 1) := hH.1.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨R, hR⟩ := (((isCompact_iUnion fun i : Fin Q.components =>
      (Q.link.periodic i).compact_of_continuous Real.two_pi_pos.ne'
        (Q.link.contMDiff i).continuous).union
    (isCompact_iUnion fun c => (hKcc c).image_of_continuousOn (hKcs c))).union
    (isCompact_iUnion fun a => hboxc.image_of_continuousOn (harcC a))).isBounded.subset_ball 0
  obtain ⟨D, KD, hKD, hDK, hDo, hDG⟩ := exists_compactlySupported_eqOn (hHs.comp hΦs)
    (hHl.injective.comp Φ.injective)
    (fderiv_comp_det_pos (f := H 1) (g := Φ) hHs hΦs
      (fun y => IsAmbientIsotopyRel.det_pos hH 1 y) hdet) R
  have hD : ∀ y ∈ Metric.ball (0 : E3) R, D y = H 1 (Φ y) := fun y hy =>
    hDG (Metric.ball_subset_closedBall hy)
  refine ⟨D, KD, hKD, hDK, hDo, fun i t => ?_, fun c => ?_, fun a t ht => ?_⟩
  · rw [hD _ (hR (Or.inl (Or.inl (mem_iUnion.2 ⟨i, mem_range_self t⟩))))]
    have e1 : Φ (Q.link i t) = L₂ i (ψ i t) := by rw [hL₂, hχψ]
    rw [e1, hH1, hL₂, hlink, hψχ]
  · filter_upwards [subset_interior_iff_mem_nhdsSet.1 (hKcb c)] with p hp
    rw [hD _ (hR (Or.inl (Or.inr (mem_iUnion.2 ⟨c, mem_image_of_mem _ hp⟩)))),
      hHB _ (Or.inl (mem_iUnion.2 ⟨c, mem_image_of_mem _ (mem_image_of_mem _ hp)⟩))]
    exact (hKcp c p hp).2
  · have hp : ((1 / 2 : ℝ), t, (0 : ℝ)) ∈ M := ⟨rfl, ht, rfl⟩
    rw [hD _ (hR (Or.inr (mem_iUnion.2 ⟨a, mem_image_of_mem _ (hMbox hp)⟩))),
      hHB _ (Or.inr (mem_iUnion.2 ⟨a, mem_image_of_mem _ (mem_image_of_mem _ hp)⟩))]

/-- **A loose drawing of a straight lift.**  A straight lifted graph gives a drawing of link and
graph as a closed braid in which the middle lines of the arcs are drawn up to their parameters. -/
theorem GraphLift.exists_graphBraid_isLoose (hP : 0 < P.graph.coupons) (Q : GraphLift P)
    {d b η : ℝ} (hQ : Q.IsStraight d b η) : ∃ Q' : GraphBraid P, Q'.IsLoose := by
  classical
  have hpi := Real.pi_pos
  obtain ⟨e, he⟩ := P.exists_portEquiv
  obtain ⟨K, f, L, hf, hl, hr, hslab, hseg⟩ := GraphLift.exists_graphCurves he hQ
  set π := e.permCongr P.graph.perm with hπdef
  have hperm : ∀ a, e (P.graph.perm a) = π (e a) := fun a => by
    rw [hπdef, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  -- make the coupons short
  obtain ⟨hb, hbd, hη, hcs, -⟩ := id hQ
  set c₀ : ℝ := 1 / (2 * b + 2) with hc₀def
  have hc₀ : 0 < c₀ := by positivity
  have hc₀1 : c₀ < 1 := by rw [hc₀def, div_lt_one (by positivity)]; linarith
  have hc₀b : c₀ * b < 1 / 2 := by
    rw [hc₀def, div_mul_eq_mul_div, one_mul, div_lt_iff₀ (by positivity)]
    linarith
  obtain ⟨A, hA, hAdet⟩ := exists_scale hc₀
  have hd : 0 < d := hb.trans hbd
  obtain ⟨N, w, g₀, a₀, haN, F, ψ, hg₀, hFdet, hψ, hFL, b', hb', hFbox⟩ :=
    exists_thickConfiguration (P.ports_pos hP) (L.mapDiffeo A) (b := c₀ * b) (d := c₀ * d)
      (mul_pos hc₀ hb) (mul_lt_mul_of_pos_left hbd hc₀) hc₀b
      (mapDiffeo_scale_slab L hd hc₀ hc₀1.le hA hslab) fun j => by
        obtain ⟨i, t, h⟩ := hseg j
        refine ⟨i, t, ?_⟩
        rw [Knot.Link.mapDiffeo_apply, h, hA]
        simp
  set F₀ : E3 → E3 := fun y => F (A y) with hF₀
  have hFs : ContDiff ℝ ∞ F₀ :=
    (contMDiff_iff_contDiff.1 F.contMDiff).comp (contMDiff_iff_contDiff.1 A.contMDiff)
  have hF₀i : Injective F₀ := F.injective.comp A.injective
  have hF₀L : ∀ i t, F₀ (L i t) = drawnLoop w (g₀ i) (ψ i t) := fun i t => by
    rw [hF₀, ← hFL]
    rfl
  have hbox : ∀ y : E3, y 0 ∈ Icc (1 + 1 / 16 : ℝ) ((P.ports : ℝ) + 1 - 1 / 16) → |c₀ * y 1| ≤ b' →
      |y 2| ≤ 1 / 4 →
      F₀ y = cyl (y 0 + ((N : ℝ) - a₀ - 1 / 2 - P.ports), y 2) (Real.pi / (4 * b) * y 1) := by
    intro y h0 h1 h2
    have hy : ∀ i, A y i = ![y 0, c₀ * y 1, y 2] i := fun i => by rw [hA]
    rw [hF₀]
    show F (A y) = _
    rw [hFbox (A y) (by simpa [hy] using h0) (by simpa [hy] using h1) (by simpa [hy] using h2)]
    simp only [hy, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    congr 1
    field_simp
  -- slots
  let slot : Fin P.ports → Fin N := fun i => ⟨a₀ + i.val, lt_of_lt_of_le (by omega) haN⟩
  have hline : ∀ (i : Fin P.ports) (y : ℝ), |y| ≤ b →
      F₀ (placeLine P.ports i y) = cyl ((N : ℝ) - (slot i).val, 0) (Real.pi / (4 * b) * y) := by
    intro i y hy
    have hi : (i.val : ℝ) + 1 ≤ P.ports := by exact_mod_cast i.isLt
    have hi0 : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
    rw [hbox _ (by simp [placeLine]; constructor <;> linarith)
      (by simp [placeLine, abs_mul, abs_of_pos hc₀]
          exact (mul_le_mul_of_nonneg_left hy hc₀.le).trans hb'.le)
      (by simp [placeLine])]
    simp [placeLine, slot]
    congr 2
    ring
  -- the angles along the curves of the graph
  choose Ψ q hΨs hΨd hq hqs hqe hpt hqslot hqshift using fun c => GraphLift.exists_curveAngle he hQ
    w slot hline (f c) (g₀ (Fin.natAdd Q.components c)) (hψ (Fin.natAdd Q.components c)) fun t => by
      rw [← hr]
      exact hF₀L _ t
  have hpiece0 : ∀ i, Q.piece b e i 0 = placeLine P.ports i b := fun i => by
    rw [GraphLift.piece, if_pos (by norm_num), show (1 : ℝ) - 4 * 0 / 3 = 1 + 0 by norm_num,
      GraphLift.arc_near_one he hQ _ (by simpa using hη), Equiv.apply_symm_apply]
    simp
  -- the cycle and the time of an arc
  have harc : ∀ a : P.graph.Arc, ∃ c, ∃ j : ℤ, (π ^ j) (f c) = e a := fun a =>
    (hf (e a)).exists
  choose cyc tim htim using harc
  let turns : P.graph.Arc → ℕ := fun a =>
    (q (cyc a) (tim a + 1) - q (cyc a) (tim a)).toNat
  have hturns : ∀ a, q (cyc a) (tim a + 1) = q (cyc a) (tim a) + (turns a : ℤ) ∧ 0 < turns a :=
    fun a => by
      have := hq (cyc a) (Int.lt_succ (tim a))
      exact ⟨by simp only [turns]; omega, by simp only [turns]; omega⟩
  have hnext : ∀ a, (π ^ (tim a + 1)) (f (cyc a)) = e (P.graph.perm a) := fun a => by
    rw [add_comm, zpow_one_add, Equiv.Perm.mul_apply, htim, hperm]
  have hinr : ∀ (i : Fin Q.components) c, Fin.castAdd K i ≠ Fin.natAdd Q.components c :=
    fun i c h => by
    have := congrArg Fin.val h
    simp at this
    omega
  -- coupons are carried onto the drawn ones
  set V : Set E3 := {y | y 0 ∈ Ioo (1 + 1 / 16 : ℝ) ((P.ports : ℝ) + 1 - 1 / 16) ∧
    |c₀ * y 1| < b' ∧ |y 2| < 1 / 4} with hV
  have hVo : IsOpen V := by
    simp only [hV, ofPred_and]
    exact (isOpen_Ioo.preimage (by fun_prop)).inter
      ((isOpen_lt (by fun_prop) continuous_const).inter (isOpen_lt (by fun_prop) continuous_const))
  have hscpn : ∀ c, ∀ p ∈ box, straightCoupon P.ports (P.portStart c) (P.graph.size c) b p ∈ V := by
    intro c p hp
    obtain ⟨⟨h0, h0'⟩, h1, h2⟩ := straightCoupon_mem (g := P.ports) (p := P.portStart c)
      (P.graph.size_pos c) hb hp
    have hpg : ((P.portStart c : ℕ) : ℝ) + P.graph.size c ≤ P.ports := by
      exact_mod_cast P.portStart_add_size_le_ports c
    have hp0 : (0 : ℝ) ≤ (P.portStart c : ℕ) := Nat.cast_nonneg _
    refine ⟨⟨by linarith, by linarith⟩, ?_, by linarith⟩
    rw [abs_mul, abs_of_pos hc₀]
    exact (mul_le_mul_of_nonneg_left h1 hc₀.le).trans_lt hb'
  have hcoupon : ∀ c, ∀ᶠ p in 𝓝ˢ box,
      F₀ (Q.coupon c p) = drawnCoupon N (a₀ + P.portStart c) (P.graph.size c) p := by
    intro c
    filter_upwards [hcs c, (Q.isSpaceBox_coupon c).eventually_mem hVo fun p hp => by
      rw [(hcs c).self_of_nhdsSet _ hp]
      exact hscpn c p hp] with p hst hVp
    rw [hbox _ (Ioo_subset_Icc_self hVp.1) hVp.2.1.le hVp.2.2.le, hst]
    simp [straightCoupon, drawnCoupon, spacePoint, pagePos]
    congr 1
    · congr 1
      ring
    · field_simp
  obtain ⟨D, KD, hKD, hDK, hDo, hDl, hDc, hDa⟩ := Q.exists_drawingMap w
    (fun i => g₀ (Fin.castAdd K i)) a₀ (A.trans F)
    (fun y => fderiv_comp_det_pos (contMDiff_iff_contDiff.1 F.contMDiff)
      (contMDiff_iff_contDiff.1 A.contMDiff) hFdet hAdet y)
    (ψ := fun i => ψ (Fin.castAdd K i)) (fun i => hψ _)
    (fun i t => by rw [← hl]; exact hF₀L _ t) hcoupon
  set Q₁ := Q.moved D hKD hDK hDo with hQ₁
  have hQ₁arc : ∀ a, ∀ t ∈ Icc (0 : ℝ) 1, Q₁.arc a (1 / 2, t, 0) =
      F₀ (Q.piece b e (e a) (3 / 4 * (1 - t))) := fun a t ht => by
    show D (Q.arc a (1 / 2, t, 0)) = _
    rw [hDa a t ht, GraphLift.piece, if_pos (by linarith [ht.1]), Equiv.symm_apply_apply,
      show 1 - 4 * (3 / 4 * (1 - t)) / 3 = t by ring]
    rfl
  refine ⟨{
    slots := N
    components := Q.components
    word := w
    first := a₀
    first_add_ports := haN
    slot := fun a => slot (e a)
    slot_eq := fun a => by
      show a₀ + (e a).val = _
      rw [he]
      omega
    turns := turns
    turns_pos := fun a => (hturns a).2
    turns_end := fun a => by
      rw [← htim, ← hqslot, ← hnext, ← hqslot, ← Equiv.Perm.mul_apply, ← zpow_natCast,
        ← zpow_add, add_comm, (hturns a).1]
    turns_between := fun a i hi0 hi a' heq => by
      rw [← htim, ← hqslot, ← Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_add,
        add_comm] at heq
      set c := cyc a
      set j := tim a
      have hi' : ((q c j : ℤ) : ℝ) + i + 1 ≤ q c (j + 1) := by
        have h1 : q c (j + 1) = q c j + (turns a : ℤ) := (hturns a).1
        have : q c j + (i : ℤ) + 1 ≤ q c (j + 1) := by omega
        exact_mod_cast this
      have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hi0
      obtain ⟨v, hv, hΨv⟩ : ∃ v ∈ Ioo (0 : ℝ) (3 / 4),
          Ψ c (j + v) = Real.pi / 4 + ((q c j + i : ℤ) : ℝ) * (2 * Real.pi) := by
        have hmem : Real.pi / 4 + ((q c j + i : ℤ) : ℝ) * (2 * Real.pi) ∈
            Ioo (Ψ c ((j : ℝ) + 0)) (Ψ c ((j : ℝ) + 3 / 4)) := by
          rw [add_zero, hqs, hqe]
          push_cast
          constructor <;> nlinarith
        obtain ⟨v, hv, e⟩ := intermediate_value_Ioo (show (0 : ℝ) ≤ 3 / 4 by norm_num)
          (f := fun v => Ψ c (j + v))
          ((hΨs c).continuous.comp (continuous_const.add continuous_id)).continuousOn hmem
        exact ⟨v, hv, e⟩
      have h1 := hpt c j v ⟨hv.1.le, by linarith [hv.2]⟩
      rw [htim, hΨv, spacePoint_drawnPoint_shift, heq, spacePoint,
        pagePos_drawnPoint_of_abs_le w _ (by rw [abs_of_pos (by positivity)]; linarith),
        show Real.pi / 4 = Real.pi / (4 * b) * b by field_simp,
        ← hline (e a') b (by rw [abs_of_pos hb]), ← hpiece0] at h1
      have := (GraphLift.piece_inj he hQ _ _ v ⟨hv.1.le, by linarith [hv.2]⟩ 0
        ⟨le_rfl, zero_lt_one⟩ (hF₀i h1)).2
      linarith [hv.1]
    componentSlot := fun i => g₀ (Fin.castAdd K i)
    componentSlot_off := fun i a h => by
      rw [← htim, ← hqslot] at h
      exact hinr i (cyc a) (eq_of_sameCycle_base hg₀ (Equiv.Perm.sameCycle_zpow_right.1 h))
    componentSlot_unique := fun i i' h =>
      Fin.castAdd_injective _ _ (eq_of_sameCycle_base hg₀ h)
    cover := fun s => by
      obtain ⟨c', hc'⟩ := (hg₀ s).exists
      revert hc'
      refine Fin.addCases (fun i hc' => Or.inr ⟨i, hc'⟩) (fun c hc' => ?_) c'
      obtain ⟨z, hz⟩ := hc'
      obtain ⟨j, hj, hj'⟩ := exists_between_turns (hq c) z
      set a := e.symm ((π ^ j) (f c))
      have hea : e a = (π ^ j) (f c) := e.apply_symm_apply _
      have hcc : cyc a = c := eq_of_sameCycle_base hf <| by
        refine Equiv.Perm.SameCycle.trans ⟨tim a, ?_⟩ (Equiv.Perm.SameCycle.symm ⟨j, rfl⟩)
        rw [htim, hea]
      obtain ⟨n, hn⟩ : (minimalPeriod π (f c) : ℤ) ∣ tim a - j :=
          minimalPeriod_dvd_of_zpow_apply π (f c) (by
        apply (π ^ j).injective
        rw [← Equiv.Perm.mul_apply, ← zpow_add, add_sub_cancel, ← hea, ← hcc, htim])
      have hta : (turns a : ℤ) = q c (j + 1) - q c j := by
        have h := (hturns a).1
        rw [hcc, show tim a = j + n * minimalPeriod π (f c) by linarith] at h
        rw [show j + n * (minimalPeriod π (f c) : ℤ) + 1 =
          j + 1 + n * minimalPeriod π (f c) by ring, hqshift, hqshift] at h
        linarith
      refine Or.inl ⟨a, (z - q c j).toNat, by omega, ?_⟩
      show (strandPerm w ^ _) (slot (e a)) = s
      rw [hea, ← hqslot, ← Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_add,
        show ((z - q c j).toNat : ℤ) + q c j = z by omega, hz]
    link := Q₁.link
    link_eq := hDl
    tube := Q₁.tube
    surgery := Q₁.surgery
    isSurgeryMap := Q₁.isSurgeryMap
    coupon_eq := fun c => by
      filter_upwards [Q₁.coupon_eq c, hDc c] with p h1 h2
      rw [← h2]
      exact h1
    arc := Q₁.arc
    isSpaceBox_arc := Q₁.isSpaceBox_arc
    arc_eq := Q₁.arc_eq }, fun a => ?_⟩
  -- the parameters along the arcs
  set c := cyc a
  set j := tim a
  obtain ⟨-, -, Dr, hDr, hDrd, hDr2, hDr1⟩ := exists_drawnAngle_inverse (hturns a).2
  have hrq : (turns a : ℝ) = (q c (j + 1) : ℝ) - q c j := by
    rw [(hturns a).1]; push_cast; ring
  let θ : ℝ → ℝ := fun t => Ψ c (j + 3 / 4 * (1 - t)) - q c j * (2 * Real.pi)
  have hθs : ContDiff ℝ ∞ θ := ((hΨs c).comp (contDiff_const.add
    (contDiff_const.mul (contDiff_const.sub contDiff_id)))).sub contDiff_const
  refine ⟨fun t => 1 - Dr (θ t), contDiff_const.sub (hDr.comp hθs), fun t => ?_, ?_, ?_,
    fun t ht => ?_⟩
  · have h : HasDerivAt (fun t => 1 - Dr (θ t))
        (-(deriv Dr (θ t) * (deriv (Ψ c) (j + 3 / 4 * (1 - t)) * (-(3 / 4))))) t := by
      refine (((hDr.differentiable (by simp) _).hasDerivAt).comp t ?_).const_sub 1
      refine ((((hΨs c).differentiable (by simp) _).hasDerivAt).comp t ?_).sub_const _
      exact ((((hasDerivAt_id' t).const_sub 1).const_mul (3 / 4 : ℝ)).const_add _).congr_deriv
        (by ring)
    rw [h.deriv]
    have := mul_pos (hDrd (θ t)) (hΨd c (j + 3 / 4 * (1 - t)))
    linarith
  · have h : θ 0 = drawnAngle (turns a) 1 := by
      simp only [θ, sub_zero, mul_one, hqe, drawnAngle, hrq]
      rw [Real.smoothTransition.one_of_one_le (by norm_num)]
      ring
    dsimp only
    rw [h, hDr2, sub_self]
  · have h : θ 1 = drawnAngle (turns a) 0 := by
      simp only [θ, sub_self, mul_zero, add_zero, hqs, drawnAngle]
      rw [Real.smoothTransition.zero_of_nonpos (by norm_num)]
      ring
    dsimp only
    rw [h, hDr2, sub_zero]
  · show Q₁.arc a (1 / 2, t, 0) = drawnArc w (slot (e a)) (turns a) (1 / 2, 1 - Dr (θ t), 0)
    rw [hQ₁arc a t ht, ← htim, hpt c j _ ⟨by linarith [ht.2], by linarith [ht.1]⟩,
      show Ψ c (j + 3 / 4 * (1 - t)) = θ t + q c j * (2 * Real.pi) by simp [θ],
      spacePoint_drawnPoint_shift, hqslot, drawnArc]
    simp [hDr1]
    rfl

/-- **A loose drawing of a filling.**  A connected filling of the empty surface with coupons is
drawn by surgery on a closed braid with the middle lines of its arcs up to their parameters. -/
theorem exists_graphBraid_isLoose (P : Filling S φ) (hP : 0 < P.graph.coupons)
    (h : IsEmpty P.surface.M) (hc : ConnectedSpace P.bare.W) :
    ∃ Q : GraphBraid P, Q.IsLoose := by
  obtain ⟨Q⟩ := exists_graphLift P h hc
  obtain ⟨Q', d, b, η, hQ'⟩ := Q.exists_isStraight
  exact Q'.exists_graphBraid_isLoose hP hQ'

end FieldTheoryResults.SurgeryHQFT

end
