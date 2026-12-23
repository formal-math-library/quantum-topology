/-
The rectangle of a pole in a collar bent in the half-discs.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Band.CapCollar
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Band.CapDrawing
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Band.PoleLeg
import Canon.Lemmas.DefectTQFT.FRS.Existence.SquareFaces

/-!
# The rectangle of a pole and the collar

The rectangle of the field of a pole crosses the depth `1` along `x = 2/5`, is deeper on the side
of the diameter's middle, and the part of it moved from the sheet may be filled in beside the
boundary.

## Main results

* `DefectTQFT.FRS.IntervalCut.CapCollar.push_capPolarMap`: the moved half circle.
* `DefectTQFT.FRS.IntervalCut.CapCollar.crosses_poleSquare`: the crossing.
* `DefectTQFT.FRS.IntervalCut.CapCollar.fills_poleSquare`: the filling.
* `DefectTQFT.FRS.IntervalCut.CapCollar.fderiv_depth_line`: the depth falls across the line.
-/

open CategoryTheory MonoidalCategory Set Filter
open RibbonGraphB (unitSquare)
open scoped Manifold ContDiff Topology Real

noncomputable section

universe w v u

namespace DefectTQFT.FRS

open Net (Plane)

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A] {X : WorldSheet k A} {f : ℝ × ℝ → X.carrier} {ε : ℝ} {M N : Mod C A}
  {U U' : C} {ψ : boundaryFields k M N U} {ψ' : boundaryFields k N M U'}

namespace IntervalCut.CapCollar

variable {Y : IntervalCut X f ε M N U U' ψ ψ'} {r : ℝ → ℝ} {δ κ : ℝ} (K : Y.CapCollar r δ κ)
  (hr : IsLineRadius r) (hδ : 0 < δ) (b : Bool)

include hδ in
/-- The point of depth `0` at an angle of the half turn. -/
theorem point_zero_eq {φ : ℝ} (hφ : φ ∈ Icc 0 π) :
    K.collar.point 0 (K.bottom b φ) = Y.capPolarMap b (0, φ) := by
  rw [K.point_zero b φ (half_turn_subset hδ hφ)]
  simp [IntervalCut.capPolarMap]

include hδ in
/-- **The moved half circle** is the curve of depth `1`, at the turned angles. -/
theorem push_capPolarMap {φ : ℝ} (hφ : φ ∈ Icc 0 π) :
    K.collar.push (Y.capPolarMap b (0, φ)) = Y.cap b
      (capPolar b (r ((K.band b).angle 1 φ)) ((K.band b).angle 1 φ)) := by
  rw [← K.point_zero_eq hδ b hφ, K.collar.push_point_of_le le_rfl zero_le_one, zero_add,
    K.point_eq b 1 ⟨zero_le_one, by norm_num⟩ φ (half_turn_subset hδ hφ) (Or.inl (by norm_num)),
    (K.band b).radius_band 1 (right_mem_Icc.2 zero_le_one)]
  simp

include hr hδ in
/-- The points of the rectangle are points of lines, shallower than `1` beyond the slot. -/
theorem exists_point_poleSquare {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    ∃ t ∈ Icc (1 / 10 : ℝ) 5, ∃ φ ∈ Icc 0 π,
      K.collar.point t (K.bottom b φ) = Y.capDraw b (poleSquare b q) ∧
      (t = 1 ↔ q.1 = poleSlot b) ∧ (t < 1 ↔ poleSlot b < q.1) := by
  obtain ⟨ρ, hρ, χ, hχ, hp, -, hline, hside⟩ := exists_polar_poleSquare b hr hq
  have hχ' : χ ∈ Icc 0 π := ⟨hχ.1.le, by linarith [hχ.2, Real.pi_pos]⟩
  have hρ' : ρ ∈ Icc ((K.band b).radius 5 χ) (9 / 10) :=
    ⟨by linarith [((K.band b).radius_five χ).2, hρ.1], hρ.2⟩
  obtain ⟨t, ht, φ, hφ, -, hρt, he⟩ := K.exists_point_eq_polar hr hδ b hχ' hρ'
  have hone : (K.band b).radius 1 χ = r χ := by
    rw [(K.band b).radius_band 1 (right_mem_Icc.2 zero_le_one)]
    ring
  have hanti := (K.band b).radius_anti χ
  have ht5 : t ∈ Icc (0 : ℝ) 5 := ⟨by linarith [ht.1], ht.2⟩
  have h15 : (1 : ℝ) ∈ Icc (0 : ℝ) 5 := ⟨zero_le_one, by norm_num⟩
  refine ⟨t, ht, φ, hφ, he.trans (congrArg (Y.cap b) hp), ?_, ?_⟩
  · rw [← hline, ← hρt, ← hone]
    exact ⟨fun h => h ▸ rfl, fun h => hanti.injOn ht5 h15 h⟩
  · rw [← hside, ← hρt, ← hone]
    exact (hanti.lt_iff_gt h15 ht5).symm

include hr hδ in
/-- **The rectangle crosses the depth `1` along `x = 2/5`.** -/
theorem crosses_poleSquare :
    CrossesAt K.collar.depth (Y.capDraw b ∘ poleSquare b) (poleSlot b) := by
  intro q hq
  obtain ⟨t, ht, φ, -, he, hone, hlt⟩ := K.exists_point_poleSquare hr hδ b hq
  rw [Function.comp_apply, ← he, ← hone, ← hlt]
  have ht0 : 0 ≤ t := by linarith [ht.1]
  rcases le_or_gt t 1 with h | h
  · rw [K.collar.depth_point ht0 (h.trans one_le_two)]
    exact ⟨Iff.rfl, Iff.rfl⟩
  · have h' := K.collar.lt_depth_map (p := (Manifold.halfLineMk t, K.bottom b φ)) one_lt_two
      (by simpa [Manifold.halfLineCoord_mk_of_nonneg ht0] using h)
    exact ⟨iff_of_false h'.ne' h.ne', iff_of_false (not_lt.2 h'.le) (not_lt.2 h.le)⟩

include hr hδ in
/-- The deep points of the rectangle are moved ones of the closed half-disc, those on the line
moved ones of the boundary. -/
theorem exists_push_poleSquare {q : ℝ × ℝ} (hq : q ∈ unitSquare) (hle : q.1 ≤ poleSlot b) :
    ∃ y, K.collar.push y = Y.capDraw b (poleSquare b q) ∧ y ∈ Y.capRegion 0 b ∧
      (q.1 = poleSlot b → y ∈ (𝓡∂ 2).boundary Y.sheet.carrier) := by
  obtain ⟨t, ht, φ, hφ, he, hone, hlt⟩ := K.exists_point_poleSquare hr hδ b hq
  have h1 : 1 ≤ t := not_lt.1 fun h => (hlt.1 h).not_ge hle
  obtain ⟨s, hs, hpush, hs0⟩ := K.exists_push_eq (b := b) (φ := φ) ⟨h1, ht.2⟩
  refine ⟨_, hpush.trans he, K.point_mem_capRegion hδ b hs hφ, fun h => ?_⟩
  rw [hs0 (hone.2 h)]
  exact K.collar.mem_boundary_iff.2 ⟨_, rfl⟩

include hr hδ in
/-- **The moved part of the rectangle may be filled in** beside the boundary. -/
theorem fills_poleSquare {G : Set Y.sheet.carrier} (hε : 0 < ε)
    (hG : (𝓡∂ 2).boundary Y.sheet.carrier ⊆ G)
    (hGcap : G ∩ Y.capRegion 0 b ⊆ (𝓡∂ 2).boundary Y.sheet.carrier) :
    Net.Fills G (K.collar.push ⁻¹' ((Y.capDraw b ∘ poleSquare b) '' unitSquare)) := by
  have hemb : Topology.IsClosedEmbedding K.collar.push :=
    K.collar.contMDiff_push.continuous.isClosedEmbedding K.collar.injective_push
  set x₀ := poleSlot b with hx₀
  have hx0 : 0 < x₀ ∧ x₀ < 1 := by cases b <;> norm_num [hx₀, poleSlot]
  set T : ℝ × ℝ → ℝ × ℝ := fun p => (x₀ * (1 - p.1), p.2) with hT
  have hTmem : ∀ p ∈ unitSquare, T p ∈ unitSquare ∧ (T p).1 ≤ x₀ := fun p hp =>
    ⟨⟨⟨mul_nonneg hx0.1.le (by linarith [hp.1.2]),
      by show x₀ * (1 - p.1) ≤ 1; nlinarith [hp.1.1, hp.1.2]⟩, hp.2⟩,
      by show x₀ * (1 - p.1) ≤ x₀; nlinarith [hp.1.1]⟩
  have hU : ∀ q ∈ unitSquare, poleSquare b q ∈ capPlane ε b := fun q hq => by
    obtain ⟨h1, h2⟩ := poleSquare_inside b hq
    exact ⟨h1.le, lt_trans (by linarith) h2⟩
  have hne : Nonempty Y.sheet.carrier := ⟨Y.cap b (0, 0)⟩
  set g : ℝ × ℝ → Y.sheet.carrier :=
    fun p => Function.invFun K.collar.push (Y.capDraw b (poleSquare b (T p))) with hg
  have hpush : ∀ p ∈ unitSquare, K.collar.push (g p) = Y.capDraw b (poleSquare b (T p)) ∧
      g p ∈ Y.capRegion 0 b ∧ (p.1 = 0 → g p ∈ (𝓡∂ 2).boundary Y.sheet.carrier) := fun p hp => by
    obtain ⟨y, hy, hyR, hyb⟩ := K.exists_push_poleSquare hr hδ b (hTmem p hp).1 (hTmem p hp).2
    have he : g p = y := by
      simp only [hg, ← hy]
      exact Function.leftInverse_invFun K.collar.injective_push y
    rw [he]
    exact ⟨hy, hyR, fun h => hyb (by simp [hT, h, hx₀])⟩
  have hdraw := Y.isDrawingMap_capDraw hε b
  have hsqi : Function.Injective (poleSquare b) := affineSquare_injective fun h => by
    have := poleSquare_positive b
    rw [h, mul_zero] at this
    exact lt_irrefl _ this
  have hTi : Function.Injective T := fun p p' h => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact Prod.ext (by linarith [mul_left_cancel₀ hx0.1.ne' h1]) h2
  have hset : K.collar.push ⁻¹' ((Y.capDraw b ∘ poleSquare b) '' unitSquare) = g '' unitSquare := by
    ext y
    constructor
    · rintro ⟨q, hq, he⟩
      have hd : 1 ≤ K.collar.depth (K.collar.push y) :=
        K.collar.range_push.le (mem_range_self y)
      rw [← he] at hd
      have hle : q.1 ≤ x₀ := not_lt.1 fun h =>
        ((K.crosses_poleSquare hr hδ b q hq).2.2 h).not_ge hd
      have hp : (1 - q.1 / x₀, q.2) ∈ unitSquare :=
        ⟨⟨by linarith [(div_le_one hx0.1).2 hle],
          by linarith [div_nonneg hq.1.1 hx0.1.le]⟩, hq.2⟩
      refine ⟨_, hp, K.collar.injective_push ?_⟩
      rw [(hpush _ hp).1, ← he]
      simp [hT, mul_div_cancel₀ q.1 hx0.1.ne']
    · rintro ⟨p, hp, rfl⟩
      exact ⟨T p, (hTmem p hp).1, (hpush p hp).1.symm⟩
  rw [hset]
  refine Net.fills_halfSquare ?_ ?_ ?_ (fun y hy => hG ((hpush (0, y)
    ⟨left_mem_Icc.2 zero_le_one, hy⟩).2.2 rfl)) ?_
  · refine hemb.isInducing.continuousOn_iff.2 (ContinuousOn.congr ?_ fun p hp => (hpush p hp).1)
    refine hdraw.smooth.continuousOn.comp ((contDiff_affineSquare _ _ _).continuous.comp
      (by unfold T; fun_prop)).continuousOn fun p hp => hU _ (hTmem p hp).1
  · intro p hp p' hp' he
    have := congrArg K.collar.push he
    rw [(hpush p hp).1, (hpush p' hp').1] at this
    exact hTi (hsqi (hdraw.injOn (hU _ (hTmem p hp).1) (hU _ (hTmem p' hp').1) this))
  · set O : Set (ℝ × ℝ) := Ioo 0 x₀ ×ˢ Ioo 0 1 with hO
    have hOsub : O ⊆ unitSquare := fun q hq =>
      ⟨⟨hq.1.1.le, by linarith [hq.1.2, hx0.2]⟩, Ioo_subset_Icc_self hq.2⟩
    have himg : g '' (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) =
        K.collar.push ⁻¹' (Y.capDraw b '' (poleSquare b '' O)) := by
      ext y
      constructor
      · rintro ⟨p, hp, rfl⟩
        have hp' : p ∈ unitSquare := ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩
        refine ⟨_, ⟨T p, ⟨⟨mul_pos hx0.1 (by linarith [hp.1.2]), ?_⟩, hp.2⟩, rfl⟩,
          (hpush p hp').1.symm⟩
        show x₀ * (1 - p.1) < x₀
        nlinarith [hp.1.1]
      · rintro ⟨_, ⟨q, hq, rfl⟩, he⟩
        have hp : (1 - q.1 / x₀, q.2) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 :=
          ⟨⟨by linarith [(div_lt_one hx0.1).2 hq.1.2], by linarith [div_pos hq.1.1 hx0.1]⟩, hq.2⟩
        refine ⟨_, hp, K.collar.injective_push ?_⟩
        rw [(hpush _ ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩).1, ← he]
        simp [hT, mul_div_cancel₀ q.1 hx0.1.ne']
    rw [himg]
    refine (Y.isOpen_image_capDraw b (isOpen_image_poleSquare b (isOpen_Ioo.prod isOpen_Ioo))
      ?_).preimage K.collar.contMDiff_push.continuous
    rintro _ ⟨q, hq, rfl⟩
    exact hU q (hOsub hq)
  · refine (Set.finite_empty).subset ?_
    rintro t ⟨ht, htG⟩
    have hpos : 0 < (Net.threeSides t).1 :=
      show 0 < min 1 (min t (3 - t)) from lt_min one_pos (lt_min ht.1 (by linarith [ht.2]))
    have hmem : Net.threeSides t ∈ unitSquare := Net.closedBall_squareCentre ▸
      Metric.sphere_subset_closedBall (Net.threeSides_mem (Ioo_subset_Icc_self ht))
    obtain ⟨h1, h2, -⟩ := hpush _ hmem
    have hd := (K.collar.push_boundary (hGcap ⟨htG, h2⟩)).1
    rw [h1] at hd
    have := (K.crosses_poleSquare hr hδ b _ (hTmem _ hmem).1).1.1 hd
    simp only [hT, ← hx₀] at this
    nlinarith [mul_pos hx0.1 hpos]

include hr hδ in
/-- **The depth falls across the line** `x = 2/5` and is constant along it. -/
theorem fderiv_depth_line (hε : 0 < ε) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    ∃ L : Plane →L[ℝ] ℝ, L !₂[1, 0] ≤ 0 ∧ L !₂[0, 1] = 0 ∧
      ∀ a, (show ℝ from mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) K.collar.depth
        (Y.capDraw b (poleSquare b (poleSlot b, u)))
        (drawDeriv (Y.capDraw b) (capPlane ε b) (poleSquare b (poleSlot b, u)) a)) = L a := by
  set x₀ := poleSlot b with hx₀
  have hx0 : 0 < x₀ ∧ x₀ < 1 := by cases b <;> norm_num [hx₀, poleSlot]
  have hq₀ : (x₀, u) ∈ unitSquare := ⟨⟨hx0.1.le, hx0.2.le⟩, hu⟩
  set z₀ := poleSquare b (x₀, u) with hz₀
  have hin := poleSquare_inside b hq₀
  have hnb : capPlane ε b ∈ 𝓝 z₀ := capPlane_mem_nhds hin.1 (lt_trans (by linarith) hin.2)
  have hdraw := Y.isDrawingMap_capDraw hε b
  set F : Plane → ℝ := K.collar.depth ∘ Y.capDraw b with hF
  set L : Plane →L[ℝ] ℝ := (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) K.collar.depth
    (Y.capDraw b z₀)).comp (drawDeriv (Y.capDraw b) (capPlane ε b) z₀) with hL
  have hLd : HasFDerivAt F L z₀ :=
    ((K.collar.contMDiff_depth.mdifferentiableAt (by simp)).hasMFDerivAt.comp_hasMFDerivWithinAt
      z₀ (hdraw.hasMFDerivWithinAt (mem_of_mem_nhds hnb))).hasFDerivWithinAt.hasFDerivAt hnb
  have hcross : ∀ q ∈ unitSquare, (F (poleSquare b q) = 1 ↔ q.1 = x₀) ∧
      (F (poleSquare b q) < 1 ↔ x₀ < q.1) := K.crosses_poleSquare hr hδ b
  have hone : F z₀ = 1 := ((hcross _ hq₀).1).2 rfl
  have hline : ∀ (g : ℝ → Plane) (v : Plane), (∀ s, g s = poleSquare b (x₀, u) + s • v) →
      HasDerivAt (F ∘ g) (L v) 0 := fun g v hgv => by
    have hg : HasDerivAt g v 0 := by
      rw [funext hgv]
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z₀
    have h0 : g 0 = z₀ := by simp [hgv, hz₀]
    exact (h0 ▸ hLd : HasFDerivAt F L (g 0)).comp_hasDerivAt 0 hg
  have hsum : ∀ (q₁ q₂ : ℝ), poleSquare b (x₀ + q₁, u + q₂) =
      poleSquare b (x₀, u) + (q₁ • poleBase b + q₂ • poleHeight b) := fun q₁ q₂ => by
    simp only [poleSquare, affineSquare]
    module
  -- along the base
  have hbase : L (poleBase b) ≤ 0 := by
    set g : ℝ → Plane := fun s => poleSquare b (x₀, u) + s • poleBase b
    have hd := hasDerivAt_iff_tendsto_slope.1 (hline g _ fun _ => rfl)
    refine le_of_tendsto (hd.mono_left (nhdsWithin_mono (0 : ℝ) (s := Ioi 0)
      fun s (hs : 0 < s) => hs.ne')) ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      (Iic_mem_nhds (show (0 : ℝ) < 1 - x₀ by linarith [hx0.2]))] with s hs hs1
    have hs' : (0 : ℝ) < s := hs
    have hs1' : s ≤ 1 - x₀ := hs1
    have hmem : (x₀ + s, u) ∈ unitSquare :=
      ⟨⟨by linarith [hx0.1], by linarith⟩, hu⟩
    have hlt := (hcross _ hmem).2.2 (show x₀ < x₀ + s by linarith)
    have he : g s = poleSquare b (x₀ + s, u) := by
      have := hsum s 0
      simp only [add_zero, zero_smul] at this
      exact this.symm
    rw [slope_def_field, Function.comp_apply, Function.comp_apply, he,
      show g 0 = z₀ by simp [g, hz₀], hone, sub_zero]
    exact (div_neg_of_neg_of_pos (by linarith) hs').le
  -- along the height
  have hheight : L (poleHeight b) = 0 := by
    set g : ℝ → Plane := fun s => poleSquare b (x₀, u) + s • poleHeight b
    have hd := (hline g _ fun _ => rfl).hasDerivWithinAt (s := Icc (-u) (1 - u))
    have hconst : EqOn (F ∘ g) (fun _ => 1) (Icc (-u) (1 - u)) := fun s hs => by
      have hmem : (x₀, u + s) ∈ unitSquare :=
        ⟨⟨hx0.1.le, hx0.2.le⟩, by linarith [hs.1], by linarith [hs.2]⟩
      have := hsum 0 s
      simp only [add_zero, zero_smul, zero_add] at this
      rw [Function.comp_apply, show g s = poleSquare b (x₀, u + s) from this.symm]
      exact ((hcross _ hmem).1).2 rfl
    exact (((uniqueDiffOn_Icc (by linarith : -u < 1 - u)) 0
      ⟨by linarith [hu.1], by linarith [hu.2]⟩).eq_deriv _ hd
      ((hasDerivWithinAt_const 0 _ (1 : ℝ)).congr hconst (hconst ⟨by linarith [hu.1],
        by linarith [hu.2]⟩)))
  refine ⟨L, ?_, ?_, fun a => rfl⟩
  · have hw := poleWidth_pos b
    rw [show (!₂[1, 0] : Plane) = (poleWidth b)⁻¹ • poleBase b by
      ext i; fin_cases i <;> simp [poleBase, hw.ne'], map_smul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hw.le) hbase
  · have hd : side b * (poleTop b - poleBottom b) ≠ 0 :=
      mul_ne_zero (by cases b <;> simp [side]) (sub_ne_zero.2 (pole_heights b).2.2.1)
    rw [show (!₂[0, 1] : Plane) = (side b * (poleTop b - poleBottom b))⁻¹ • poleHeight b by
      ext i
      fin_cases i <;> simp [poleHeight]
      rw [← mul_inv_rev]
      exact (inv_mul_cancel₀ hd).symm, map_smul,
      hheight, smul_zero]

include hr hδ in
/-- The rectangle lies over the closed half-disc. -/
theorem poleSquare_subset {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    Y.capDraw b (poleSquare b q) ∈ K.collar.push '' Y.capRegion 0 b ∪
      {x | K.collar.depth x < 1 ∧ K.collar.proj x ∈ Y.capRegion 0 b} := by
  obtain ⟨t, ht, φ, hφ, he, -, hlt⟩ := K.exists_point_poleSquare hr hδ b hq
  by_cases h1 : t < 1
  · refine Or.inr ⟨?_, ?_⟩
    · rw [← he, K.collar.depth_point (by linarith [ht.1]) (by linarith)]
      exact h1
    · rw [← he, K.collar.proj_point]
      exact K.point_mem_capRegion hδ b (left_mem_Icc.2 (by norm_num)) hφ
  · obtain ⟨y, hy, hyR, -⟩ := K.exists_push_poleSquare hr hδ b hq
      (not_lt.1 fun h => h1 (hlt.2 h))
    exact Or.inl ⟨y, hyR, hy⟩

include hr hδ in
/-- A point of a set meeting the closed half-disc in the boundary which is moved into the
rectangle is a point of the half circle whose turned angle is in the rectangle. -/
theorem exists_of_push_mem_poleSquare (hε : 0 < ε) {G : Set Y.sheet.carrier}
    (hGcap : G ∩ Y.capRegion 0 b ⊆ (𝓡∂ 2).boundary Y.sheet.carrier) {y : Y.sheet.carrier}
    (hy : y ∈ G) {q : ℝ × ℝ} (hq : q ∈ unitSquare)
    (he : (Y.capDraw b ∘ poleSquare b) q = K.collar.push y) :
    ∃ φ ∈ Icc 0 π, y = Y.capPolarMap b (0, φ) ∧
      (!₂[(capPolar b (r ((K.band b).angle 1 φ)) ((K.band b).angle 1 φ)).1,
        (capPolar b (r ((K.band b).angle 1 φ)) ((K.band b).angle 1 φ)).2] : Plane) ∈
          poleSquare b '' unitSquare := by
  have hle : q.1 ≤ poleSlot b := not_lt.1 fun h => by
    have h1 : 1 ≤ K.collar.depth (K.collar.push y) := K.collar.range_push.le (mem_range_self y)
    rw [← he] at h1
    exact ((K.crosses_poleSquare hr hδ b q hq).2.2 h).not_ge h1
  obtain ⟨y', hy', hyR, -⟩ := K.exists_push_poleSquare hr hδ b hq hle
  obtain rfl : y' = y := K.collar.injective_push (hy'.trans he)
  obtain ⟨t, -, φ, hφ, hpt, -, -⟩ := K.exists_point_poleSquare hr hδ b hq
  have hb : y' ∈ (𝓡∂ 2).boundary Y.sheet.carrier := hGcap ⟨hy, hyR⟩
  have hyφ : y' = Y.capPolarMap b (0, φ) := by
    rw [← (K.collar.push_boundary hb).2, hy', ← hpt, K.collar.proj_point,
      K.point_zero_eq hδ b hφ]
  refine ⟨φ, hφ, hyφ, q, hq, ?_⟩
  have h2 := K.push_capPolarMap hδ b hφ
  rw [← hyφ, hy'] at h2
  have hd : capPolar b (r ((K.band b).angle 1 φ)) ((K.band b).angle 1 φ) ∈ discCap ε b := by
    have hψ := (K.band b).angle_mem (t := 1) hφ
    have := capPolar_mem_discCap hε b
      (p := (1 - r ((K.band b).angle 1 φ), (K.band b).angle 1 φ))
      ⟨⟨by linarith [(hr.mem ((K.band b).angle 1 φ)).2],
        by linarith [(hr.mem ((K.band b).angle 1 φ)).1]⟩,
        by linarith [hψ.1], by linarith [hψ.2]⟩
    simpa using this
  have hsq : ((poleSquare b q 0, poleSquare b q 1) : ℝ × ℝ) ∈ discCap ε b := by
    obtain ⟨h1, h3⟩ := poleSquare_inside b hq
    exact ⟨h1.le, lt_trans (by linarith) h3⟩
  obtain ⟨-, h3⟩ := Y.cap_injective b b _ _ hsq hd h2
  rw [← h3]
  ext i
  fin_cases i <;> rfl

include hr hδ in
/-- Where the depth is `1` in the rectangle, a vector of falling depth and the one down the
diameter's normal form a positive pair. -/
theorem positive_of_depth_neg (hε : 0 < ε) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (v : TangentSpace (𝓡∂ 2) (Y.capDraw b (poleSquare b (poleSlot b, u))))
    (hv : (show ℝ from mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) K.collar.depth
      (Y.capDraw b (poleSquare b (poleSlot b, u))) v) < 0) :
    IsPositivePair Y.sheet.orientation (Y.capDraw b (poleSquare b (poleSlot b, u))) v
      (drawDeriv (Y.capDraw b) (capPlane ε b) (poleSquare b (poleSlot b, u)) !₂[0, -1]) := by
  obtain ⟨L, hL0, hL1, hL⟩ := K.fderiv_depth_line hr hδ b hε hu
  have hq : (poleSlot b, u) ∈ unitSquare := ⟨by cases b <;> norm_num [poleSlot], hu⟩
  have hz : poleSquare b (poleSlot b, u) ∈ capPlane ε b := by
    obtain ⟨h1, h2⟩ := poleSquare_inside b hq
    exact ⟨h1.le, lt_trans (by linarith) h2⟩
  obtain ⟨c, rfl⟩ := (LinearMap.injective_iff_surjective
    (f := (drawDeriv (Y.capDraw b) (capPlane ε b) (poleSquare b (poleSlot b, u))).toLinearMap)).1
    ((Y.isDrawingMap_capDraw hε b).injective_drawDeriv hz) v
  have hLc : L c = c 0 * L !₂[1, 0] := by
    conv_lhs => rw [show c = c 0 • !₂[1, 0] + c 1 • !₂[0, 1] by
      ext i; fin_cases i <;> simp]
    rw [map_add, map_smul, map_smul, hL1]
    simp
  have hneg : L c < 0 := lt_of_eq_of_lt (hL c).symm hv
  have hc0 : 0 < c 0 := by
    by_contra h
    rw [hLc] at hneg
    nlinarith [mul_nonneg_of_nonpos_of_nonpos (not_lt.1 h) hL0]
  refine Y.capDraw_positive hε b _ hz c _ ?_
  simp [area]
  linarith

end IntervalCut.CapCollar

end DefectTQFT.FRS

end
