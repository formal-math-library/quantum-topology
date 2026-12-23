/-
The code of a resolved diagram.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Gadget.DeleteCode
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.ResolvedTurn
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.ResolvedTiles

/-!
# The code of a resolution

A crosscut of the first square of a strip resolves the strip: the code without the crossings of
the first arc is read off the resolved diagram, with smaller charts at the crossings that stay.
Regions with no side on the first arc do not change, so strips can be resolved one after another.

## Main results

* `FloerAnalysis.BDC.IsResolution.exists_isReadOff_deleteEdge`: the code of the resolved diagram.
-/

noncomputable section

open Set Function Metric Filter Topology HeegaardFloer
open scoped Topology

namespace FloerAnalysis.BDC

open Gadget
open CodeDarts (IsDartCode codeMap endColour)

variable {Y : Type*} [TopologicalSpace Y] {m g : ℕ} {S : Set Y} {a b : Fin g × Circle → Y}
  {w : Y} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {circ : Fin m × Bool → Fin g}
  {P : Finset (Fin m × ZMod 4)} {pt : Fin m → Y} {c χ : Fin m → OpenPartialHomeomorph S ℂ}
  {arc : Fin m × ZMod 4 → ℝ → Y} {hc : IsDartCode edge circ} {o : Fin m × ZMod 4} {L k N : ℕ}
  {γ : ℝ → Y} {t₀ t₁ : ℝ}

namespace IsSmallCharts

variable {K : Set (Fin m)} {A' v : Set Y}

/-- Small charts induce the orientation of the charts. -/
theorem coherent (hχ : IsSmallCharts a b K A' v c χ)
    (hR : IsReadOff S a b w edge circ P pt c) : AreCoherentlyOriented χ := by
  intro p q
  obtain ⟨h, hh, hi, he⟩ := hR.coherent p q
  obtain ⟨r, hr, hr1, er⟩ := hχ.shrink p
  obtain ⟨r', hr', hr1', er'⟩ := hχ.shrink q
  let ρ : ℝ → ℝ := fun t => (1 - t) * r + t * r'
  have hρ : ∀ t ∈ Icc (0 : ℝ) 1, 0 < ρ t ∧ ρ t ≤ 1 := fun t ht => by
    rcases ht.1.eq_or_lt with rfl | h0
    · simpa [ρ] using ⟨hr, hr1⟩
    · exact ⟨by nlinarith [ht.2, mul_pos h0 hr'], by nlinarith [ht.2]⟩
  have hm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ ball (0 : ℂ) 1, (ρ t : ℂ) * z ∈ ball (0 : ℂ) 1 := by
    intro t ht z hz
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hρ t ht).1.le]
    nlinarith [norm_nonneg z, (hρ t ht).2]
  refine ⟨fun t z => h t ((ρ t : ℂ) * z), ?_, fun t ht => ⟨fun z hz z' hz' e => ?_,
    fun z hz => (hi t ht).2 (hm t ht z hz)⟩, fun z hz => ⟨?_, ?_⟩⟩
  · exact hh.comp (f := fun u : ℝ × ℂ => (u.1, ((ρ u.1 : ℝ) : ℂ) * u.2))
      (by simp only [ρ]; fun_prop) fun u hu => ⟨hu.1, hm _ hu.1 _ hu.2⟩
  · exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (hρ t ht).1.ne')
      ((hi t ht).1 (hm t ht z hz) (hm t ht z' hz') e)
  · rw [er, shrinkChart_symm_apply]
    have := (he _ (hm 0 (left_mem_Icc.2 zero_le_one) z hz)).1
    simpa [ρ] using this
  · rw [er', shrinkChart_symm_apply]
    have := (he _ (hm 1 (right_mem_Icc.2 zero_le_one) z hz)).2
    simpa [ρ] using this

end IsSmallCharts

namespace IsResolution

variable (R : IsResolution S a b w P pt c arc hc o L k N γ t₀ t₁)
  (hd : IsDeletable hc (outsideArc hc o k) P)

include R hd

/-- The lines along the new lower arc. -/
theorem far_turn : far hc (outsideArc hc o k) (pos hc o 0) = corner hc o (k + 1) 2 ∧
    far hc (outsideArc hc o k) (corner hc o (k + 1) 2) = pos hc o 0 := by
  have h := R.strip
  have hL := h.lt_right
  have hN := h.one_le
  have hlast : ∀ i, i ≤ k → last hc (outsideArc hc o k) (pos hc o i) = pos hc o k := by
    intro i hi
    induction hj : k - i generalizing i with
    | zero =>
      obtain rfl : i = k := by omega
      exact last_eq (by
        rw [edge_pos hc o]; exact (h.mem_outsideArc (by omega)).2 (Or.inr (by omega)))
    | succ j ih =>
      rw [← ih (i + 1) (by omega) (by omega),
        show pos hc o (i + 1) = (codeMap hc).east (pos hc o i) from iterate_succ_apply' _ _ _,
        last_east hd.meets (by
          rw [edge_pos hc o]
          exact Gadget.corner_notMem_outsideArc (by omega) (by omega) 2)]
  have e : far hc (outsideArc hc o k) (pos hc o 0) = corner hc o (k + 1) 2 := by
    rw [far, hlast 0 (Nat.zero_le k), edge_pos hc o]
  refine ⟨e, ?_⟩
  rw [← e, far_far hd.meets, start_of_mem]
  exact (h.mem_outsideArc h.pos_pos).2 (Or.inl rfl)

variable (hχ : IsSmallCharts a b (outsideArc hc o k) (resolvedLower hc o a arc k γ t₀ t₁)
    (γ '' Icc 0 1) c χ)
include hχ

variable [T2Space Y]

/-- **The strip to the next crossing that stays.** -/
theorem exists_run_next {d : Fin m × ZMod 4} (hk : d.1 ∈ outsideArc hc o k) :
    ∃ h, IsRun hc o a b arc k γ t₀ t₁ pt χ d (far hc (outsideArc hc o k) d) h := by
  cases hcol : endColour d
  swap
  · exact R.exists_run_far hχ hd.meets hcol
  by_cases hfirst : IsFirstArc hc o k d
  · obtain ⟨Q, α, β, H, -⟩ := R.exists_squareMap
    obtain ⟨i, hi, rfl | rfl⟩ := hfirst
    · rcases Nat.eq_zero_or_pos i with rfl | h0
      · rw [corner_zero, (R.far_turn hd).1, ← edge_pos hc o k]
        exact R.exists_run_turn hχ H
      · exact absurd hk (Gadget.corner_notMem_outsideArc h0 hi 0)
    · rcases hi.eq_or_lt with rfl | hlt
      · rw [(R.far_turn hd).2, ← edge_corner_two hc o 0]
        exact R.exists_run_turn hχ (H.neg R)
      · exact absurd hk (Gadget.corner_notMem_outsideArc (by omega) hlt 2)
  · rw [far_eq]
    · exact R.exists_run hχ hfirst
    · by_contra h
      have := (R.isFirstArc_of_notMem ((hc.colour_edge d).trans hcol) h).flip
      rw [hc.edge_edge] at this
      exact hfirst this

/-- The next corner keeps the region. -/
theorem cornerRegion_skipNext {d : Fin m × ZMod 4} (hk : d.1 ∈ outsideArc hc o k) :
    cornerRegion (newCircles hc o a b arc k γ t₀ t₁) χ (skipNext hc (outsideArc hc o k) d) =
      cornerRegion (newCircles hc o a b arc k γ t₀ t₁) χ d := by
  obtain ⟨h, hh⟩ := R.exists_run_next hd hχ hk
  exact (R.cornerRegion_eq_of_run hχ hh).symm

/-- Every corner shares its region with a corner at a crossing that stays. -/
theorem exists_kept_region (x : Fin m × ZMod 4) : ∃ u : Fin m × ZMod 4,
    u.1 ∈ outsideArc hc o k ∧ cornerRegion (newCircles hc o a b arc k γ t₀ t₁) χ u =
      cornerRegion (newCircles hc o a b arc k γ t₀ t₁) χ x := by
  cases hcol : endColour x
  · have hp : endColour (facePrev edge x) = true := by rw [endColour_facePrev hc, hcol]; rfl
    have hno : ¬ IsFirstArc hc o k (facePrev edge x) := fun h => by
      rw [R.colour_of_isFirstArc h] at hp
      exact absurd hp (by decide)
    obtain ⟨h, hh⟩ := R.exists_run hχ hno
    refine ⟨_, start_mem hd.meets (facePrev edge x), (R.cornerRegion_start hχ hd.meets hp).trans ?_⟩
    have e := R.cornerRegion_eq_of_run hχ hh
    rwa [show ((edge (facePrev edge x)).1, (edge (facePrev edge x)).2 - 1) = x from
      faceNext_facePrev hc x] at e
  · exact ⟨_, start_mem hd.meets x, R.cornerRegion_start hχ hd.meets hcol⟩

omit hd [T2Space Y] in
/-- The lines through the basepoint have its region. -/
theorem cornerRegion_of_mem_base {x : Fin m × ZMod 4} (hx : x ∈ P) :
    cornerRegion (newCircles hc o a b arc k γ t₀ t₁) χ x =
      region S (newCircles hc o a b arc k γ t₀ t₁) w := by
  have hR := R.cells.readOff
  have e := (hR.mem_base_iff x).1 hx
  have hne : cornerRegion (range a ∪ range b) c x ≠
      cornerRegion (range a ∪ range b) c (corner hc o k 0) := fun q =>
    R.strip.off 1 le_rfl R.strip.one_le x (R.mem_square_of_region q) hx
  have hw : w ∈ tile a b γ χ x := by
    rw [R.tile_eq_region hχ hne, e]
    exact mem_connectedComponentIn hR.base.1
  exact connectedComponentIn_eq (tile_subset_newRegion (hc := hc) χ x hw)

end IsResolution

/-! ### The code -/

variable [T2Space Y] {m' : ℕ} {e : Fin m' → Fin m} {a' : Fin g × Circle → Y}

namespace IsResolution

variable (R : IsResolution S a b w P pt c arc hc o L k N γ t₀ t₁) (he : Injective e)
  (hr : Set.range e = outsideArc hc o k) (hd : IsDeletable hc (Set.range e) P)
  (hχ : IsSmallCharts a b (outsideArc hc o k) (resolvedLower hc o a arc k γ t₀ t₁)
    (γ '' Icc 0 1) c χ)

include R he hr hd hχ

/-- A corner of the new code off its basepoint lies in a disc without the basepoint. -/
theorem exists_disc_of_notMem_deleteBase {d : Fin m' × ZMod 4} (hdP : d ∉ deleteBase hc e P) :
    w ∉ cornerRegion (newCircles hc o a b arc k γ t₀ t₁) χ (liftDart e d) ∧
      Nonempty (cornerRegion (newCircles hc o a b arc k γ t₀ t₁) χ (liftDart e d) ≃ₜ
        ball (0 : ℂ) 1) := by
  classical
  have hdK : IsDeletable hc (outsideArc hc o k) P := hr ▸ hd
  set edge' := deleteEdge e hd.meets (hc := hc)
  have hc' := isDartCode_deleteEdge (hc := hc) e hd.meets he
  let G : Fin m' × ZMod 4 → ℤ := fun u => if u ∈ faceOf edge' d then 1 else 0
  have hnext : ∀ u, faceNext edge' u ∈ faceOf edge' u := fun u =>
    (mem_faceOf_iff hc'.edge_edge).2 ⟨1, rfl⟩
  have hf : ∀ u, G (faceNext edge' u) = G u := fun u => by
    refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
    · rw [← CodeDarts.faceOf_eq_of_mem hc'.edge_edge h,
        CodeDarts.faceOf_eq_of_mem hc'.edge_edge (hnext u)]
      exact CodeDarts.mem_faceOf_self hc'.edge_edge u
    · rw [← CodeDarts.faceOf_eq_of_mem hc'.edge_edge h]
      exact hnext u
  have hz : ∀ u ∈ deleteBase hc e P, G u = 0 := fun u hu => if_neg fun h => hdP (by
    obtain ⟨x, hx, hcol, v, hv, hm⟩ := (mem_deleteBase_iff hd.meets he u).1 hu
    refine (mem_deleteBase_iff hd.meets he d).2 ⟨x, hx, hcol, v, hv, ?_⟩
    rw [← CodeDarts.faceOf_eq_of_mem hc'.edge_edge hm,
      CodeDarts.faceOf_eq_of_mem hc'.edge_edge h]
    exact CodeDarts.mem_faceOf_self hc'.edge_edge d)
  have hD := hd.isFlat_fill (hd.isKeptInvariant_liftFun he hf hz)
  have hone : ∀ u ∈ faceOf edge' d, fill hc (Set.range e) (liftFun e G) (liftDart e u) = 1 :=
    fun u hu => by rw [hd.fill_liftFun_liftDart he hf hz]; exact if_pos hu
  have hkept : ∀ u : Fin m' × ZMod 4, (liftDart e u).1 ∈ outsideArc hc o k := fun u =>
    hr ▸ ⟨u.1, rfl⟩
  -- an upper corner of the same region
  obtain ⟨u, hu, hcol, hreg⟩ : ∃ u ∈ faceOf edge' d, endColour u = true ∧
      cornerRegion (newCircles hc o a b arc k γ t₀ t₁) χ (liftDart e u) =
        cornerRegion (newCircles hc o a b arc k γ t₀ t₁) χ (liftDart e d) := by
    cases hcol : endColour d
    · refine ⟨faceNext edge' d, hnext d, by rw [endColour_faceNext hc', hcol]; rfl, ?_⟩
      rw [liftDart_faceNext (hc := hc) hd.meets, hr]
      exact R.cornerRegion_skipNext hdK hχ (hkept d)
    · exact ⟨d, CodeDarts.mem_faceOf_self hc'.edge_edge d, hcol, rfl⟩
  rw [← hreg]
  refine R.exists_disc_newRegion hdK (hr ▸ hD) hχ
    (by rwa [endColour_liftDart]) (hkept u) ?_
  rw [← hr, hone u hu]
  exact one_ne_zero

omit hχ

/-- **The code without the first arc of the strip is read off the resolved diagram**, and the
regions with no side on the first arc stay. -/
theorem exists_isReadOff_deleteEdge
    (ha : range a' = resolvedLower hc o a arc k γ t₀ t₁)
    (hcirc : ∀ p, ∃ u, a' (circ (e p, false), u) = pt (e p)) :
    ∃ c' : Fin m' → OpenPartialHomeomorph S ℂ,
      IsReadOff S a' b w (deleteEdge e hd.meets (hc := hc)) (fun p => circ (e p.1, p.2))
          (deleteBase hc e P) (pt ∘ e) c' ∧
        (∀ p, ∃ (r : ℝ) (hr : 0 < r), r ≤ 1 ∧ c' p = shrinkChart (c (e p)) hr) ∧
        ∀ d, liftDart e d ∉ P → (∀ u ∈ faceOf edge (liftDart e d), ¬ IsFirstArc hc o k u) →
          cornerRegion (range a' ∪ range b) c' d =
            cornerRegion (range a ∪ range b) c (liftDart e d) := by
  classical
  obtain ⟨χ, hχ⟩ := R.exists_charts
  have hdK : IsDeletable hc (outsideArc hc o k) P := hr ▸ hd
  have hR := R.cells.readOff
  have hC : range a' ∪ range b = newCircles hc o a b arc k γ t₀ t₁ := by rw [ha]; rfl
  set C' := newCircles hc o a b arc k γ t₀ t₁
  have hc' := isDartCode_deleteEdge (hc := hc) e hd.meets he
  have hK : ∀ p, e p ∈ outsideArc hc o k := fun p => hr ▸ ⟨p, rfl⟩
  have hkept : ∀ u : Fin m' × ZMod 4, (liftDart e u).1 ∈ outsideArc hc o k := fun u => hK u.1
  have hrange : range (pt ∘ e) = pt '' outsideArc hc o k := by rw [range_comp, hr]
  have hsub : ∀ d : Fin m' × ZMod 4,
      cornerSet (χ (e d.1)) d.2 ⊆ cornerRegion C' χ (liftDart e d) := fun d =>
    R.cornerSet_subset_newRegion hχ (liftDart e d)
  have hiff : ∀ (d : Fin m' × ZMod 4) y, cornerSet (χ (e d.1)) d.2 ⊆ region S C' y ↔
      cornerRegion C' χ (liftDart e d) = region S C' y := fun d y =>
    ⟨fun h => (connectedComponentIn_eq (h (cornerDir_mem_cornerSet χ (liftDart e d)))).symm,
      fun h => h ▸ hsub d⟩
  have hwC : w ∈ S \ C' :=
    ⟨hR.base.1.1, fun h => R.base_mem_cut.2 (newCircles_subset h)⟩
  refine ⟨χ ∘ e, ⟨?_, fun p => ⟨hcirc p, (hR.circles (e p)).2⟩, fun p => ?_, ?_, fun d => ?_,
    ?_, fun d hdP => ?_, fun y hy hw => ?_⟩, fun p => hχ.shrink (e p), fun d hdP hno => ?_⟩
  · refine ⟨hR.crossings.1.comp he, fun y => ?_⟩
    rw [hrange, ha]
    exact R.mem_resolved_inter
  · obtain ⟨r, hr0, hr1, er⟩ := hχ.shrink (e p)
    refine ⟨hχ.target_eq hR _, hχ.symm_zero hR _, fun z hz => ⟨?_, ?_⟩⟩ <;>
      have hb : (r : ℂ) * z ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff] at hz ⊢
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
        nlinarith [norm_nonneg z]
    · rw [ha]
      refine (hχ.kept _ (hK p) z hz).trans ?_
      show (((χ (e p)).symm z : S) : Y) ∈ range a ↔ _
      rw [er, shrinkChart_symm_apply, ((hR.chart (e p)).2.2 _ hb).1, Complex.im_ofReal_mul,
        mul_eq_zero, or_iff_right hr0.ne']
    · show (((χ (e p)).symm z : S) : Y) ∈ range b ↔ _
      rw [er, shrinkChart_symm_apply, ((hR.chart (e p)).2.2 _ hb).2, Complex.re_ofReal_mul,
        mul_eq_zero, or_iff_right hr0.ne']
  · exact fun p q => (hχ.coherent hR) (e p) (e q)
  · refine ⟨hc'.edge_edge d, hc'.edge_ne d, ?_⟩
    obtain ⟨h, hh⟩ := R.exists_run_next hdK hχ (hkept d)
    have el := lift_deleteEdge (hc := hc) e hd.meets d
    simp only [hr] at el
    rw [show far hc (outsideArc hc o k) (liftDart e d) =
      liftDart e (deleteEdge e hd.meets (hc := hc) d) from el.symm] at hh
    refine ⟨h, hh.continuousOn, hh.zero, hh.one, fun t ht => ?_, hh.start, hh.finish,
      fun s hs => ⟨hh.left s hs, hh.right s hs, fun t ht => ?_⟩⟩
    · rw [hC, hrange]
      exact hh.bottom t ht
    · rw [hC]
      exact hh.off s hs t ht
  · rw [hC]
    refine ⟨hwC, fun d => ⟨fun h => ?_, fun h => by_contra fun hdP => ?_⟩⟩
    · obtain ⟨x, hx, hcol, n, hn⟩ := (Finset.mem_filter.1 h).2
      rw [hr] at hn
      refine (hiff d w).2 ?_
      rw [← hn, ← R.cornerRegion_of_mem_base hχ hx, ← R.cornerRegion_start hχ hdK.meets hcol]
      clear hn
      suffices (((skipNext hc (outsideArc hc o k))^[n] (start hc (outsideArc hc o k) x)).1 ∈
          outsideArc hc o k) ∧ cornerRegion C' χ
            ((skipNext hc (outsideArc hc o k))^[n] (start hc (outsideArc hc o k) x)) =
          cornerRegion C' χ (start hc (outsideArc hc o k) x) from this.2
      induction n with
      | zero => exact ⟨start_mem hdK.meets x, rfl⟩
      | succ n ih =>
        rw [iterate_succ_apply']
        exact ⟨edge_last_mem hdK.meets _, (R.cornerRegion_skipNext hdK hχ ih.1).trans ih.2⟩
    · refine (R.exists_disc_of_notMem_deleteBase he hr hd hχ hdP).1 ?_
      rw [(hiff d w).1 h]
      exact mem_connectedComponentIn hwC
  · rw [hC]
    refine ⟨_, hsub d, ?_⟩
    exact (R.exists_disc_of_notMem_deleteBase he hr hd hχ hdP).2
  · rw [hC] at hy hw ⊢
    obtain ⟨x, hx⟩ := R.exists_newRegion_eq hχ hy hw
    obtain ⟨u, hu, hux⟩ := R.exists_kept_region hdK hχ x
    obtain ⟨d, rfl⟩ := exists_liftDart_eq (hr.symm ▸ hu : u.1 ∈ Set.range e)
    exact ⟨d, (hsub d).trans (hux.trans hx).le⟩
  · rw [hC]
    exact R.cornerRegion_unchanged hχ hdP hno

end IsResolution

end FloerAnalysis.BDC
