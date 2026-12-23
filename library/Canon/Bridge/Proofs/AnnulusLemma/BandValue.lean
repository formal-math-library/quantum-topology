/-
Boundary values near the line of the band.
-/
import Canon.Bridge.Proofs.AnnulusLemma.LinePotential

/-!
# The jump at the strip

Boundary values that are affine in those of the potential between the lines on the triangles that
meet the strip, and have no boundary at the other edges, bound a multiple of the line of the band,
so the multiple is zero when the chain is finite modulo the translations. Hence the potential
differs on the two sides of the strip.

## Main results

* `AnnulusLemma.IsLineJump.eq_zero_of_bandValue`: the criterion.
* `AnnulusLemma.IsLineSetting.exists_finset_middle`: finitely many orbits of cells at the middle
  of the strip.
* `AnnulusLemma.IsLineJump.linePotential_ne`: the jump at the strip.
-/

open Set Topology Geometry Filter
open Canon (manifoldBoundary Piece)
open scoped Manifold Classical

noncomputable section

namespace AnnulusLemma

open TorusTheorem (IsLiftedPiece LiftedCell Incidence carrier cellCofaces cellFace)
open Canon.SphereTheorem (liftedFaces outside)

attribute [local instance] TorusTheorem.pointOrder

variable {M T E : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [TopologicalSpace T] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [T2Space M] {p : T → M} {K : SimplicialComplex ℝ E} {ρ : E → M} {coord : M → E}
  {η : Circle × ℝ → M} {L : C(ℝ × ℝ, T)} {δ : Canon.deckTransformations p} {k : ℤ}
  {R Rp D : Set M} {y₀ : T} {γ : Path y₀ ((δ ^ k) • y₀)}
  (hS : IsLineSetting p K ρ coord η L δ k R Rp D γ)

namespace IsLineSetting

include hS

omit [T2Space M] in
/-- The translation keeps the strip on a face. -/
theorem meetsStrip_smul {j : ℕ} (m : ℤ) {t : LiftedCell p K ρ j}
    (ht : MeetsStrip p K ρ L t.1) :
    MeetsStrip p K ρ L ((hS.system.action j).smul (hS.coreElement ^ m) t : LiftedCell p K ρ j).1 := by
  obtain ⟨x, hxt, c, rfl⟩ := ht
  refine ⟨(δ ^ m) • L c, ?_, hS.zpow_deck m c ▸ mem_range_self _⟩
  rw [hS.zpow_smul_val m t, TorusTheorem.carrier_smul hS.piece.covered hS.piece.image_space]
  exact Finset.image_subset_image hxt

omit [T2Space M] in
/-- **Finitely many orbits of cells reach the middle of the strip.** -/
theorem exists_finset_middle (j : ℕ) : ∃ F : Finset (hS.system.Cell j), ∀ t : LiftedCell p K ρ j,
    (∃ x, carrier p K ρ x ⊆ t.1 ∧ x ∈ L '' {c | |c.2| < 1 / 2}) →
      ∃ h ∈ hS.lineGroup, ∃ r ∈ F, h • r = (t : hS.system.Cell j) := by
  have hV := TorusTheorem.finite_setOf_carrier hS.piece.covered hS.piece.image_space
    ((isCompact_uIcc.prod (isCompact_Icc (a := -(1 : ℝ) / 2) (b := 1 / 2))).image L.continuous :
      IsCompact (L '' (uIcc 0 (k * (2 * Real.pi)) ×ˢ Icc (-(1 : ℝ) / 2) (1 / 2))))
  let F : Finset (LiftedCell p K ρ j) :=
    (hV.biUnion fun v _ => TorusTheorem.finite_setOf_mem hS.piece.covered v).toFinset
  refine ⟨F, fun t => ?_⟩
  rintro ⟨_, hxt, ⟨s, τ⟩, hτ, rfl⟩
  set P : ℝ := k * (2 * Real.pi) with hP
  have hP0 : P ≠ 0 := mul_ne_zero (Int.cast_ne_zero.2 hS.ne_zero) (by positivity)
  set m : ℤ := ⌊s / P⌋
  set ε := (δ ^ (k * -m)) with hε
  have hmem : ε • L (s, τ) ∈ L '' (uIcc 0 P ×ˢ Icc (-(1 : ℝ) / 2) (1 / 2)) := by
    rw [hε, hS.zpow_deck]
    refine ⟨_, ⟨?_, by rw [neg_div]; exact abs_le.1 (le_of_lt hτ)⟩, rfl⟩
    show s + ((k * -m : ℤ) : ℝ) * (2 * Real.pi) ∈ uIcc 0 P
    have hfr : s + ((k * -m : ℤ) : ℝ) * (2 * Real.pi) = Int.fract (s / P) * P := by
      rw [Int.fract, sub_mul, div_mul_cancel₀ _ hP0, hP]
      push_cast; ring
    rw [hfr]
    have h0 := Int.fract_nonneg (s / P)
    have h1 := (Int.fract_lt_one (s / P)).le
    rcases le_total 0 P with hp | hp
    · exact mem_uIcc.2 (Or.inl ⟨mul_nonneg h0 hp, by nlinarith⟩)
    · exact mem_uIcc.2 (Or.inr ⟨by nlinarith, mul_nonpos_of_nonneg_of_nonpos h0 hp⟩)
  obtain ⟨v, hv⟩ := TorusTheorem.carrier_nonempty hS.piece.covered hS.piece.image_space
    (ε • L (s, τ))
  let t' : LiftedCell p K ρ j := (hS.system.action j).smul (hS.coreElement ^ (k * -m)) t
  have hvt : v ∈ t'.1 := by
    rw [TorusTheorem.carrier_smul hS.piece.covered hS.piece.image_space] at hv
    rw [hS.zpow_smul_val]
    exact Finset.image_subset_image hxt hv
  refine ⟨(hS.coreElement ^ (k * -m))⁻¹, ?_, t', ?_,
    inv_smul_smul _ (show hS.system.Cell j from t)⟩
  · rw [zpow_mul]
    exact Subgroup.inv_mem _ (Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) _)
  · exact (Set.Finite.mem_toFinset _).2 (mem_biUnion ⟨_, hmem, hv⟩ hvt)

end IsLineSetting

namespace IsLineJump

variable {hS} {n : LiftedCell p K ρ 3 → ℚ} {z : hS.system.Orb hS.lineGroup 2 →₀ ℚ}
  {cP cR : hS.system.Orb hS.lineGroup 1 →₀ ℚ} (hJ : IsLineJump hS n z cP cR)
include hJ

omit [T2Space M] in
/-- **Boundary values that bound the line are zero.** -/
theorem eq_zero_of_bandValue (f : LiftedCell p K ρ 3 → ℚ) (P : LiftedCell p K ρ 2 → ℚ) (r c₀ : ℚ)
    (hstrip : ∀ t : LiftedCell p K ρ 2, hS.system.rim t ≠ 0 → MeetsStrip p K ρ L t.1 →
      P t = r * (triangleValue hS n z t - c₀))
    (hP : ∀ e : LiftedCell p K ρ 1, ¬ MeetsStrip p K ρ L e.1 →
      ∑ t ∈ cellCofaces hS.piece.covered 1 e,
        hS.system.rim t * P t * cellFace p K ρ coord 1 t e = 0)
    (c : hS.system.Orb hS.lineGroup 2 →₀ ℚ)
    (hc : ∀ t : LiftedCell p K ρ 2, hS.system.lift hS.lineGroup c t =
      hS.system.dhat 2 (fun q => hS.system.weight q * f q) t - hS.system.rim t * P t) :
    r = 0 := by
  have hline : ∀ e : LiftedCell p K ρ 1,
      ∑ t ∈ cellCofaces hS.piece.covered 1 e,
        hS.system.rim t * P t * cellFace p K ρ coord 1 t e =
          -(r * hS.system.lift hS.lineGroup cP e) := by
    intro e
    by_cases hm : MeetsStrip p K ρ L e.1
    · have hR : hS.system.lift hS.lineGroup cR e = 0 := by_contra fun hne => by
        obtain ⟨j, u, hu⟩ := hJ.near_path e hne
        obtain ⟨x, hxe, c', rfl⟩ := hm
        set ε := (δ ^ k) ^ j
        have hsub : carrier p K ρ (ε⁻¹ • L c') ⊆ carrier p K ρ (γ u) := by
          rw [TorusTheorem.carrier_smul hS.piece.covered hS.piece.image_space]
          intro v hv
          obtain ⟨v', hv', rfl⟩ := Finset.mem_image.1 hv
          have h' := hu v' (hxe hv')
          rw [TorusTheorem.carrier_smul hS.piece.covered hS.piece.image_space] at h'
          obtain ⟨v'', hv'', rfl⟩ := Finset.mem_image.1 h'
          rwa [inv_smul_smul]
        obtain ⟨v, hv⟩ := TorusTheorem.carrier_nonempty hS.piece.covered hS.piece.image_space
          (ε⁻¹ • L c')
        have hb : p (ε⁻¹ • L c') ∈ range η := by
          rw [show p (ε⁻¹ • L c') = p (L c') from ε⁻¹.2 _, hS.lift]; exact mem_range_self _
        exact hS.disjoint.le_bot ⟨hb, hS.region_subset (hS.fine_path u _ _
          (TorusTheorem.carrier_mem hS.piece.covered hS.piece.image_space _) ⟨v, hsub hv, hsub hv⟩
          hsub (hS.band_subset hb))⟩
      have hcs : ∀ t ∈ cellCofaces hS.piece.covered 1 e,
          hS.system.rim t * P t * cellFace p K ρ coord 1 t e =
            r * (hS.system.rim t * triangleValue hS n z t * cellFace p K ρ coord 1 t e) -
              r * c₀ * (hS.system.rim t * cellFace p K ρ coord 1 t e) := by
        intro t ht
        by_cases h0 : hS.system.rim t = 0
        · simp [h0]
        · obtain ⟨x, hx, hxL⟩ := hm
          rw [hstrip t h0
            ⟨x, hx.trans ((TorusTheorem.mem_cellCofaces hS.piece.covered).1 ht), hxL⟩]
          ring
      have hw : ∑ t ∈ cellCofaces hS.piece.covered 1 e,
          hS.system.rim t * cellFace p K ρ coord 1 t e = 0 :=
        congrFun (Incidence.dhat_dhat (C := hS.system) 1 hS.system.weight) e
      rw [Finset.sum_congr rfl hcs, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        hw, mul_zero, sub_zero, hS.piece.sum_rimValue (L 0) hJ.jump e, Incidence.dhat_lift,
        hJ.boundary]
      show r * -((cP - cR) (hS.system.cls hS.lineGroup e)) = _
      rw [Finsupp.sub_apply, show cR (hS.system.cls hS.lineGroup e) = 0 from hR, sub_zero, mul_neg]
      rfl
    · rw [hP e hm, eq_comm, neg_eq_zero]
      refine mul_eq_zero_of_right _ (by_contra fun hne => hm ?_)
      obtain ⟨v, hv⟩ : e.1.Nonempty := Finset.card_pos.1 (by rw [e.2.2]; omega)
      obtain ⟨s, hs⟩ := hJ.near_band e hne v hv
      have hB : p (L (s, 0)) ∈ manifoldBoundary 3 M :=
        hS.lift (s, 0) ▸ hS.band_subset (mem_range_self _)
      have hvv : carrier p K ρ v = {v} :=
        TorusTheorem.carrier_vertex hS.piece.covered e.2.1 hv
      refine ⟨v, hvv ▸ Finset.singleton_subset_iff.2 hv,
        mem_range_bandLift hS.piece.universal hS.isEmbedding hS.lift (z := (s, 0))
          (hS.joinedIn_of_common_vertex hB ?_ hs (hvv ▸ Finset.mem_singleton_self v)
            fun a y ha hva hy hyB =>
              middle_subset_range η (hS.fine_band s a y ha ⟨v, hva, hs⟩ hy hyB))⟩
      exact hS.mem_boundary_of_carrier hB (hvv ▸ Finset.singleton_subset_iff.2 hs)
  refine hJ.not_bound c r (Incidence.lift_injective (funext fun (e : LiftedCell p K ρ 1) => ?_))
  rw [← Incidence.dhat_lift]
  show ∑ t ∈ cellCofaces hS.piece.covered 1 e,
    hS.system.lift hS.lineGroup c t * cellFace p K ρ coord 1 t e =
      (r • cP) (hS.system.cls hS.lineGroup e)
  have hdd : ∑ t ∈ cellCofaces hS.piece.covered 1 e,
      hS.system.dhat 2 (fun q => hS.system.weight q * f q) t * cellFace p K ρ coord 1 t e = 0 :=
    congrFun (Incidence.dhat_dhat (C := hS.system) 1 fun q => hS.system.weight q * f q) e
  rw [Finset.sum_congr rfl fun t _ => by rw [hc t, sub_mul], Finset.sum_sub_distrib, hdd, hline,
    zero_sub, neg_neg, Finsupp.smul_apply, smul_eq_mul]
  rfl

/-- **The potential jumps at the strip.** -/
theorem linePotential_ne :
    linePotential hS n z (hS.piece.universal.pieceAt (L 0) D (L (0, -1))
        (hS.bandLift_mem_part (c := (0, -1)) (by norm_num)).1) ≠
      linePotential hS n z (hS.piece.universal.pieceAt (L 0) D (L (0, 1))
        (hS.bandLift_mem_part (c := (0, 1)) (by norm_num)).1) := by
  intro heq
  set k₀ := linePotential hS n z (hS.piece.universal.pieceAt (L 0) D (L (0, 1))
    (hS.bandLift_mem_part (c := (0, 1)) (by norm_num)).1) with hk₀
  have hside : ∀ {t : LiftedCell p K ρ 2}, hS.system.rim t ≠ 0 → MeetsStrip p K ρ L t.1 →
      ∀ {y : T}, carrier p K ρ y ⊆ t.1 → y ∉ L '' {c | |c.2| < 1 / 2} →
        triangleValue hS n z t = k₀ := by
    intro t ht hm y hy hy'
    obtain ⟨c, hc, -, e⟩ := hJ.exists_side_of_meets ht hm hy hy'
    rw [e]
    rcases lt_or_gt_of_ne (show c.2 ≠ 0 from fun e0 => by rw [e0, abs_zero] at hc; norm_num at hc)
      with h0 | h0
    · rw [hS.pieceAt_bandLift (c' := (0, -1)) (by simpa using h0) _
        (hS.bandLift_mem_part (c := (0, -1)) (by norm_num)).1, heq]
    · rw [hS.pieceAt_bandLift (c' := (0, 1)) (by simpa using h0) _
        (hS.bandLift_mem_part (c := (0, 1)) (by norm_num)).1]
  let P : LiftedCell p K ρ 2 → ℚ := fun t =>
    if MeetsStrip p K ρ L t.1 then triangleValue hS n z t - k₀ else 0
  obtain ⟨F, hF⟩ := hS.exists_finset_middle 2
  let zf : LiftedCell p K ρ 2 → ℚ := fun t =>
    hS.system.dhat 2 (fun q => hS.system.weight q * 0) t - hS.system.rim t * P t
  have hzero : ∀ t : LiftedCell p K ρ 2, zf t = -(hS.system.rim t * P t) := fun t => by
    simp [zf, Incidence.dhat]
  have hstep : ∀ t : hS.system.Cell 2, zf ((hS.coreElement ^ k) • t) = zf t := fun t => by
    refine (hzero _).trans (Eq.trans ?_ (hzero t).symm)
    rw [neg_inj]
    show hS.system.rim ((hS.coreElement ^ k) • t) * P ((hS.coreElement ^ k) • t) = _
    rw [Incidence.rim_smul]
    by_cases h0 : hS.system.rim t = 0
    · simp [h0]
    have hm : MeetsStrip p K ρ L
        ((hS.system.action 2).smul (hS.coreElement ^ k) t : LiftedCell p K ρ 2).1 ↔
          MeetsStrip p K ρ L (show LiftedCell p K ρ 2 from t).1 := by
      refine ⟨fun h => ?_, hS.meetsStrip_smul k⟩
      have h' := hS.meetsStrip_smul (-k) h
      rwa [show (hS.system.action 2).smul (hS.coreElement ^ (-k))
        ((hS.system.action 2).smul (hS.coreElement ^ k) t) = t by
          rw [zpow_neg]; exact inv_smul_smul _ t] at h'
    refine congrArg (hS.system.rim t * ·) ?_
    show (if MeetsStrip p K ρ L
        ((hS.system.action 2).smul (hS.coreElement ^ k) t : LiftedCell p K ρ 2).1 then _ else _) = _
    simp only [P, hm]
    split_ifs with hh
    · exact congrArg (· - k₀) (hJ.triangleValue_smul h0)
    · rfl
  have hpow : ∀ (m : ℤ) (t : hS.system.Cell 2),
      zf (((hS.coreElement ^ k) ^ m) • t) = zf t := fun m => by
    induction m using Int.induction_on with
    | zero => exact fun t => by rw [zpow_zero, one_smul]
    | succ i ih => exact fun t => by rw [zpow_add_one, mul_smul, ih, hstep]
    | pred i ih => exact fun t => by rw [zpow_sub_one, mul_smul, ih, ← hstep, smul_inv_smul]
  obtain ⟨c, hc⟩ := Incidence.exists_lift_eq (C := hS.system) (H := hS.lineGroup) (z := zf)
    (fun g hg t => by
      obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.1 hg
      exact hpow m t)
    F (fun (t : LiftedCell p K ρ 2) ht => by
      rw [hzero, neg_ne_zero] at ht
      have hm : MeetsStrip p K ρ L t.1 := by_contra fun hm => by simp [P, hm] at ht
      obtain ⟨x, hx, hxL⟩ := hm
      refine hF t ⟨x, hx, by_contra fun hx' => right_ne_zero_of_mul ht ?_⟩
      rw [show P t = triangleValue hS n z t - k₀ from if_pos ⟨x, hx, hxL⟩]
      rw [hside (left_ne_zero_of_mul ht) ⟨x, hx, hxL⟩ hx hx', sub_self])
  refine one_ne_zero (hJ.eq_zero_of_bandValue (fun _ => 0) P 1 k₀
    (fun t _ hm => by simp only [P, if_pos hm, one_mul]) (fun e he => ?_) c
    fun t => congrFun hc t)
  refine Finset.sum_eq_zero fun t ht => ?_
  by_cases h0 : hS.system.rim t = 0
  · simp [h0]
  suffices hPt : P t = 0 by simp [hPt]
  by_cases hm : MeetsStrip p K ρ L t.1
  · obtain ⟨v, hv⟩ : e.1.Nonempty := Finset.card_pos.1 (by rw [e.2.2]; omega)
    have hvv : carrier p K ρ v = {v} := TorusTheorem.carrier_vertex hS.piece.covered e.2.1 hv
    have hve : carrier p K ρ v ⊆ e.1 := hvv ▸ Finset.singleton_subset_iff.2 hv
    simp only [P, if_pos hm]
    rw [hside h0 hm (hve.trans ((TorusTheorem.mem_cellCofaces hS.piece.covered).1 ht))
      fun ⟨c', _, hc'⟩ => he ⟨v, hve, c', hc'⟩, sub_self]
  · simp only [P, if_neg hm]

end IsLineJump

end AnnulusLemma
