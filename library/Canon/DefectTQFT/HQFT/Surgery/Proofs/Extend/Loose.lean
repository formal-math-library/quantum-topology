/-
Loose drawings of straight lifts along the surgery on the empty link.
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Present.ArcTurns
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Present.GraphCurves
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Present.Straight.Lift
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Present.ThickConfiguration
import Canon.Lemmas.FurtherProofs.SurgeryHQFT.Proofs.Kink.DrawnStrand

/-!
# Loose drawings of graphs in the sphere

A graph lifted to space along the surgery on the empty link, with straight coupons, is drawn
loosely as a closed braid: a diffeomorphism of space carries the closed curves of the graph onto
drawn loops, and the angle along a curve counts the turns of its arcs.

## Main results

* `ShortProofs.SurgeryHQFT.exists_curveAngle`: the angle along a closed curve of the graph.
* `ShortProofs.SurgeryHQFT.exists_graphBraid_isLoose`: the loose drawing.
-/

open Set Filter Function CategoryTheory TensorCat DefectTQFT HQFT
open FieldTheoryResults.SurgeryHQFT
open scoped Manifold ContDiff Topology

universe w w' v' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

open Braid Braid.ClosedBraid IsotopyExtension

private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {P : Filling S φ}

/-- **The angle along a closed curve of the graph.**  If a map of space carries the curve onto a
drawn loop and the lines across the coupons onto the rays of their slots, the angle of the loop has
made `q j` turns where the piece `j` of the curve starts, and then stands at the slot of its
place. -/
theorem exists_curveAngle {Q : GraphLift P} {e : P.graph.Arc ≃ Fin P.ports} {d η : ℝ}
    (he : ∀ a, (e a : ℕ) = P.portStart a.1 + a.2) (hQ : Q.IsStraight d (1 / 4) η) {N : ℕ}
    (w : List (Fin (N - 1) × Bool)) (slot : Fin P.ports → Fin N) {F : E3 → E3}
    (hline : ∀ (i : Fin P.ports) y, |y| ≤ 1 / 4 →
      F (placeLine P.ports i y) = cyl ((N : ℝ) - (slot i).val, 0) (Real.pi * y))
    (z : Fin P.ports) (s₀ : Fin N) {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ ∧ (∀ t, 0 < deriv ψ t) ∧ ∀ t, ψ (t + 2 * Real.pi) = ψ t + 2 * Real.pi)
    (hF : ∀ t, F (pieceStrand (e.permCongr P.graph.perm) (Q.piece (1 / 4) e) z
      (minimalPeriod (e.permCongr P.graph.perm) z * t)) = drawnLoop w s₀ (ψ t)) :
    ∃ (Ψ : ℝ → ℝ) (q : ℤ → ℤ), ContDiff ℝ ∞ Ψ ∧ (∀ u, 0 < deriv Ψ u) ∧ StrictMono q ∧
      (∀ j : ℤ, Ψ j = Real.pi / 4 + q j * (2 * Real.pi)) ∧
      (∀ j : ℤ, Ψ (j + 3 / 4) = -(Real.pi / 4) + q (j + 1) * (2 * Real.pi)) ∧
      (∀ (j : ℤ), ∀ v ∈ Icc (0 : ℝ) 1,
        F (Q.piece (1 / 4) e ((e.permCongr P.graph.perm ^ j) z) v) =
          spacePoint N (drawnPoint w s₀ (Ψ (j + v))) (Ψ (j + v))) ∧
      (∀ j : ℤ, (strandPerm w ^ q j) s₀ = slot ((e.permCongr P.graph.perm ^ j) z)) ∧
      ∀ j n : ℤ, q (j + n * minimalPeriod (e.permCongr P.graph.perm) z) =
        q j + n * minimalPeriod (strandPerm w) s₀ := by
  set π := e.permCongr P.graph.perm
  set per := minimalPeriod π z
  set mult := minimalPeriod (strandPerm w) s₀
  have hper : (0 : ℝ) < per := Nat.cast_pos.2 (minimalPeriod_pos π z)
  have hmult : (0 : ℝ) < mult := Nat.cast_pos.2 (minimalPeriod_pos (strandPerm w) s₀)
  let Ψ : ℝ → ℝ := fun u => mult * ψ (2 * Real.pi / per * u)
  have hΨs : ContDiff ℝ ∞ Ψ := contDiff_const.mul (hψ.1.comp (contDiff_const.mul contDiff_id))
  have hΨd : ∀ u, 0 < deriv Ψ u := fun u => by
    have h : HasDerivAt Ψ (mult * (deriv ψ (2 * Real.pi / per * u) * (2 * Real.pi / per))) u := by
      refine (((hψ.1.differentiable (by simp) _).hasDerivAt).comp u ?_).const_mul _
      simpa using (hasDerivAt_id' u).const_mul (2 * Real.pi / per)
    rw [h.deriv]
    exact mul_pos hmult (mul_pos (hψ.2.1 _) (div_pos Real.two_pi_pos hper))
  -- along the curve
  have hpt : ∀ (j : ℤ), ∀ v ∈ Icc (0 : ℝ) 1, F (Q.piece (1 / 4) e ((π ^ j) z) v) =
      spacePoint N (drawnPoint w s₀ (Ψ (j + v))) (Ψ (j + v)) := by
    intro j v hv
    have h := hF (2 * Real.pi / per * (j + v))
    rw [pieceStrand, show (per : ℝ) * (2 * Real.pi / per * (j + v)) / (2 * Real.pi) = v + j by
      field_simp; ring, Int.floor_add_intCast, Int.fract_add_intCast] at h
    rcases hv.2.lt_or_eq with hlt | rfl
    · rwa [Int.floor_eq_zero_iff.2 ⟨hv.1, hlt⟩, Int.fract_eq_self.2 ⟨hv.1, hlt⟩, zero_add] at h
    · rw [Int.floor_one, Int.fract_one, zpow_one_add, Equiv.Perm.mul_apply] at h
      have hj := (GraphLift.piece_join he hQ ((π ^ j) z)).self_of_nhds
      rw [add_zero] at hj
      exact (congrArg F hj).trans h
  -- across the coupons
  have hcross : ∀ (j : ℤ), ∀ v ∈ Icc (3 / 4 : ℝ) 1, ∃ n : ℤ,
      Ψ (j + v) = Real.pi / 4 * (8 * v - 7) + n * (2 * Real.pi) ∧
        (strandPerm w ^ n) s₀ = slot ((π ^ (j + 1)) z) := by
    intro j v hv
    have h := hpt j v ⟨by linarith [hv.1], hv.2⟩
    rw [(GraphLift.piece_eventuallyEq_line he hQ hv.1).eq_of_nhds,
      hline _ _ (abs_le.2 ⟨by linarith [hv.1], by linarith [hv.2]⟩),
      show Real.pi * (1 / 4 * (8 * v - 7)) = Real.pi / 4 * (8 * v - 7) by ring] at h
    rw [add_comm j, zpow_one_add]
    exact exists_turn_of_drawn_eq w (abs_le.2
      ⟨by nlinarith [hv.1, Real.pi_pos], by nlinarith [hv.2, Real.pi_pos]⟩) h.symm
  obtain ⟨q, hq, hqs, hqe⟩ := exists_turnCount hΨs.continuous (strictMono_of_deriv_pos hΨd)
    fun j v hv => (hcross j v hv).imp fun _ h => h.1
  have hcancel : ∀ {m n : ℤ}, Real.pi / 4 + (m : ℝ) * (2 * Real.pi) =
      Real.pi / 4 + (n : ℝ) * (2 * Real.pi) → m = n := fun h =>
    Int.cast_inj.1 (mul_right_cancel₀ Real.two_pi_pos.ne' (add_left_cancel h))
  refine ⟨Ψ, q, hΨs, hΨd, hq, hqs, hqe, hpt, fun j => ?_, fun j n => ?_⟩
  · obtain ⟨n, hn, hs⟩ := hcross (j - 1) 1 ⟨by norm_num, le_rfl⟩
    rw [Int.cast_sub, Int.cast_one, sub_add_cancel, hqs, show (8 * 1 - 7 : ℝ) = 1 by norm_num,
      mul_one] at hn
    rwa [hcancel hn, ← sub_add_cancel j 1]
  · refine hcancel ?_
    rw [← hqs, show Ψ ((j + n * per : ℤ) : ℝ) = Ψ j + ((n * mult : ℤ) : ℝ) * (2 * Real.pi) from ?_,
      hqs]
    · push_cast
      ring
    · simp only [Ψ]
      rw [show 2 * Real.pi / per * ((j + n * per : ℤ) : ℝ) =
          2 * Real.pi / per * j + n * (2 * Real.pi) by push_cast; field_simp,
        Knot.Link.add_int_mul_two_pi_of_add_two_pi hψ.2.2]
      push_cast
      ring

/-- **A loose drawing of a graph in the sphere.**  A straight lift along the surgery on the empty
link gives a drawing of the graph as a closed braid in which the middle lines of the arcs are drawn
up to their parameters. -/
theorem exists_graphBraid_isLoose (hP : 0 < P.graph.coupons) (Q : GraphLift P)
    (hQ₀ : Q.components = 0) {d η : ℝ} (hQ : Q.IsStraight d (1 / 4) η) :
    ∃ Q' : GraphBraid P, Q'.components = 0 ∧ Q'.IsLoose := by
  classical
  have hpi := Real.pi_pos
  have : IsEmpty (Fin Q.components) := by rw [hQ₀]; infer_instance
  obtain ⟨e, he⟩ := P.exists_portEquiv
  obtain ⟨K, f, L, hf, -, hr, hslab, hseg⟩ := GraphLift.exists_graphCurves he hQ
  set π := e.permCongr P.graph.perm with hπdef
  have hperm : ∀ a, e (P.graph.perm a) = π (e a) := fun a => by
    rw [hπdef, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  obtain ⟨-, hbd, hη, hcs, -⟩ := id hQ
  obtain ⟨N, w, g₀, a₀, haN, F, ψ, hg₀, hFdet, hψ, hFL, b', hb', hFbox⟩ :=
    exists_thickConfiguration (P.ports_pos hP) L (by norm_num) hbd (by norm_num) hslab hseg
  -- slots
  let slot : Fin P.ports → Fin N := fun i => ⟨a₀ + i.val, lt_of_lt_of_le (by omega) haN⟩
  have hline : ∀ (i : Fin P.ports) (y : ℝ), |y| ≤ 1 / 4 →
      F (placeLine P.ports i y) = cyl ((N : ℝ) - (slot i).val, 0) (Real.pi * y) := by
    intro i y hy
    have hi : (i.val : ℝ) + 1 ≤ P.ports := by exact_mod_cast i.isLt
    have hi0 : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
    rw [hFbox _ (by simp [placeLine]; constructor <;> linarith)
      (by simpa [placeLine] using hy.trans hb'.le) (by simp [placeLine])]
    simp [placeLine, slot]
    congr 2
    ring
  -- the angles along the curves of the graph
  choose Ψ q hΨs hΨd hq hqs hqe hpt hqslot hqshift using fun c => exists_curveAngle he hQ w slot
    hline (f c) (g₀ (Fin.natAdd Q.components c)) (hψ (Fin.natAdd Q.components c)) fun t => by
      rw [← hr]
      exact hFL _ t
  have hpiece : ∀ i, Q.piece (1 / 4) e i 0 = placeLine P.ports i (1 / 4) := fun i => by
    rw [GraphLift.piece, if_pos (by norm_num), show (1 : ℝ) - 4 * 0 / 3 = 1 + 0 by norm_num,
      GraphLift.arc_near_one he hQ _ (by simpa using hη), Equiv.apply_symm_apply]
    simp
  -- the cycle and the time of an arc
  choose cyc tim htim using fun a : P.graph.Arc => (hf (e a)).exists
  let turns : P.graph.Arc → ℕ := fun a => (q (cyc a) (tim a + 1) - q (cyc a) (tim a)).toNat
  have hturns : ∀ a, q (cyc a) (tim a + 1) = q (cyc a) (tim a) + (turns a : ℤ) ∧ 0 < turns a :=
    fun a => by
      have := hq (cyc a) (Int.lt_succ (tim a))
      exact ⟨by simp only [turns]; omega, by simp only [turns]; omega⟩
  have hnext : ∀ a, (π ^ (tim a + 1)) (f (cyc a)) = e (P.graph.perm a) := fun a => by
    rw [add_comm, zpow_one_add, Equiv.Perm.mul_apply, htim, hperm]
  -- coupons are carried onto the drawn ones
  have hcoupon : ∀ c, ∀ᶠ p in 𝓝ˢ box,
      F (Q.coupon c p) = drawnCoupon N (a₀ + P.portStart c) (P.graph.size c) p := by
    intro c
    have hV : IsOpen {y : E3 | y 0 ∈ Ioo (1 + 1 / 16 : ℝ) ((P.ports : ℝ) + 1 - 1 / 16) ∧
        |y 1| < b' ∧ |y 2| < 1 / 4} := by
      simp only [ofPred_and]
      exact (isOpen_Ioo.preimage (by fun_prop)).inter ((isOpen_lt (by fun_prop)
        continuous_const).inter (isOpen_lt (by fun_prop) continuous_const))
    have hpg : ((P.portStart c : ℕ) : ℝ) + P.graph.size c ≤ P.ports := by
      exact_mod_cast P.portStart_add_size_le_ports c
    have hp0 : (0 : ℝ) ≤ (P.portStart c : ℕ) := Nat.cast_nonneg _
    filter_upwards [hcs c, (hV.preimage (continuous_straightCoupon P.ports (P.portStart c)
      (P.graph.size c) (1 / 4))).mem_nhdsSet.2 fun p hp => by
        obtain ⟨⟨h0, h0'⟩, h1, h2⟩ := straightCoupon_mem (g := P.ports) (p := P.portStart c)
          (P.graph.size_pos c) (by norm_num : (0 : ℝ) < 1 / 4) hp
        exact ⟨⟨by linarith, by linarith⟩, h1.trans_lt hb', by linarith⟩] with p hst hVp
    rw [hst, hFbox _ (Ioo_subset_Icc_self hVp.1) hVp.2.1.le hVp.2.2.le]
    simp [straightCoupon, drawnCoupon, spacePoint, pagePos]
    congr 1
    · congr 1
      ring
    · ring
  -- the map with compact support
  obtain ⟨R, hR⟩ := ((isCompact_iUnion fun c : Fin P.graph.coupons =>
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc) : IsCompact box).image
        (continuous_straightCoupon P.ports (P.portStart c) (P.graph.size c) (1 / 4))).union
    (isCompact_iUnion fun a => (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc) :
      IsCompact box).image_of_continuousOn (by
        obtain ⟨U, -, hbU, hs, -⟩ := Q.isSpaceBox_arc a
        exact hs.continuousOn.mono hbU))).isBounded.subset_ball 0
  obtain ⟨D, KD, hKD, hDK, hDo, hDF⟩ := exists_compactlySupported_eqOn
    (contMDiff_iff_contDiff.1 F.contMDiff) F.injective hFdet R
  set Q₁ := Q.moved D hKD hDK hDo with hQ₁
  have harc : ∀ a, ∀ t ∈ Icc (0 : ℝ) 1, Q₁.arc a (1 / 2, t, 0) =
      F (Q.piece (1 / 4) e (e a) (3 / 4 * (1 - t))) := fun a t ht => by
    show D (Q.arc a (1 / 2, t, 0)) = _
    rw [GraphLift.piece, if_pos (by linarith [ht.1]), Equiv.symm_apply_apply,
      show 1 - 4 * (3 / 4 * (1 - t)) / 3 = t by ring]
    exact hDF (Metric.ball_subset_closedBall (hR (Or.inr (mem_iUnion.2
      ⟨a, mem_image_of_mem _ (GraphLift.middle_mem_box ht)⟩))))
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
        show Real.pi / 4 = Real.pi * (1 / 4) by ring,
        ← hline (e a') (1 / 4) (by norm_num), ← hpiece] at h1
      have := (GraphLift.piece_inj he hQ _ _ v ⟨hv.1.le, by linarith [hv.2]⟩ 0
        ⟨le_rfl, zero_lt_one⟩ (F.injective h1)).2
      linarith [hv.1]
    componentSlot := isEmptyElim
    componentSlot_off := isEmptyElim
    componentSlot_unique := isEmptyElim
    cover := fun s => by
      obtain ⟨c', hc'⟩ := (hg₀ s).exists
      revert hc'
      refine Fin.addCases isEmptyElim (fun c hc' => ?_) c'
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
    link_eq := isEmptyElim
    tube := Q₁.tube
    surgery := Q₁.surgery
    isSurgeryMap := Q₁.isSurgeryMap
    coupon_eq := fun c => by
      filter_upwards [Q₁.coupon_eq c, hcoupon c, hcs c, (Metric.isOpen_ball.preimage
        (continuous_straightCoupon P.ports (P.portStart c) (P.graph.size c)
          (1 / 4))).mem_nhdsSet.2 fun p hp => hR (Or.inl (mem_iUnion.2
            ⟨c, mem_image_of_mem _ hp⟩))] with p h1 h2 h3 h4
      rw [← h2, ← hDF (Metric.ball_subset_closedBall (h3 ▸ h4))]
      exact h1
    arc := Q₁.arc
    isSpaceBox_arc := Q₁.isSpaceBox_arc
    arc_eq := Q₁.arc_eq }, hQ₀, fun a => ?_⟩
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
    rw [harc a t ht, ← htim, hpt c j _ ⟨by linarith [ht.2], by linarith [ht.1]⟩,
      show Ψ c (j + 3 / 4 * (1 - t)) = θ t + q c j * (2 * Real.pi) by simp [θ],
      spacePoint_drawnPoint_shift, hqslot, drawnArc]
    simp [hDr1]
    rfl

end ShortProofs.SurgeryHQFT

end
