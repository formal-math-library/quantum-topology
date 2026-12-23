/-
The relation between the jumps at the crossings of the circle about a zero of index two.
-/
import Canon.KnotFloer.Proofs.Fibred.DiscCircle
import Canon.KnotFloer.Proofs.Fibred.DiscJump

/-!
# The relation of the jumps

A circle about a zero of index two in the disc into it lifts to a box of the cover about any lift
of the zero.  Off its crossings with discs out of zeros the difference of the backward potential
and a potential of the box is locally constant along it, and at a crossing with the disc out of a
zero of index one it changes by the jump at a lift of that zero, shifted by the turn of the
connection.  So around the circle the jumps, counted with the crossings, add up to zero.

## Main results

* `FarFloer.FibredDetection.eq_add_sum_of_jumps`
* `FarFloer.FibredDetection.sum_jumpAt_eq_zero`
-/

noncomputable section

open Set Filter Topology Function Canon Canon.Sutured
open VanKampen (IsCocycleOn)
open scoped Manifold ContDiff

namespace FarFloer.FibredDetection

/-- A locally constant function with given jumps at finitely many points of an interval changes
over it by their sum. -/
theorem eq_add_sum_of_jumps {f J : ℝ → ZMod 2} (S : Finset ℝ) {a b : ℝ} (hab : a ≤ b)
    (hS : ∀ t ∈ S, t ∈ Ioo a b)
    (hloc : ∀ t ∈ Icc a b, t ∉ S → ∀ᶠ v in 𝓝 t, f v = f t)
    (hjump : ∀ t ∈ S, ∃ ε > 0, ∀ v ∈ Ioo (t - ε) t, ∀ w ∈ Ioo t (t + ε), f w = f v + J t) :
    f b = f a + ∑ t ∈ S, J t := by
  let _ : TopologicalSpace (ZMod 2) := ⊥
  have : DiscreteTopology (ZMod 2) := ⟨rfl⟩
  have hconst : ∀ {x y : ℝ}, x ≤ y → (∀ u ∈ Icc x y, ∀ᶠ v in 𝓝 u, f v = f u) → f y = f x :=
    fun {x y} hxy hl => (isPreconnected_Icc (a := x) (b := y)).constant (f := f)
      (fun u hu => (continuousWithinAt_const (b := f u)).congr_of_eventuallyEq
        ((hl u hu).filter_mono nhdsWithin_le_nhds) rfl) ⟨hxy, le_rfl⟩ ⟨le_rfl, hxy⟩
  induction S using Finset.induction_on_max generalizing b with
  | empty => simpa using hconst hab fun u hu => hloc u hu (Finset.notMem_empty u)
  | insert t S hlt ih =>
    obtain ⟨ε, hε, hεt⟩ := hjump t (Finset.mem_insert_self t S)
    have htI := hS t (Finset.mem_insert_self t S)
    have hev : ∀ᶠ v in 𝓝[<] t, v ∈ Ioo (t - ε) t ∧ a < v ∧ ∀ x ∈ S, x < v := by
      have h1 : Ioo (t - ε) t ∈ 𝓝[<] t := Ioo_mem_nhdsLT (by linarith)
      have h2 : ∀ᶠ v in 𝓝[<] t, a < v := nhdsWithin_le_nhds (eventually_gt_nhds htI.1)
      have h3 : ∀ᶠ v in 𝓝[<] t, ∀ x ∈ S, x < v := S.eventually_all.2 fun x hx =>
        nhdsWithin_le_nhds (eventually_gt_nhds (hlt x hx))
      exact (show ∀ᶠ v in 𝓝[<] t, v ∈ Ioo (t - ε) t from h1).and (h2.and h3)
    obtain ⟨v, hv, hav, hvS⟩ := hev.exists
    obtain ⟨w, hwl, hwu⟩ := exists_between (lt_min htI.2 (show t < t + ε by linarith))
    have hwb : w ≤ b := hwu.le.trans (min_le_left _ _)
    have hne : ∀ x ∈ S, x ∉ Icc w b := fun x hx hxI => by linarith [hlt x hx, hxI.1]
    have h1 : f b = f w := hconst hwb fun u hu => hloc u ⟨by linarith [hu.1, htI.1], hu.2⟩ (by
      rw [Finset.mem_insert, not_or]
      exact ⟨by rintro rfl; linarith [hu.1], fun hx => hne u hx hu⟩)
    have h2 := ih hav.le (fun x hx => ⟨(hS x (Finset.mem_insert_of_mem hx)).1, hvS x hx⟩)
      (fun u hu hux => hloc u ⟨hu.1, by linarith [hu.2, hv.2, htI.2]⟩ (by
        rw [Finset.mem_insert, not_or]
        exact ⟨by rintro rfl; linarith [hu.2, hv.2], hux⟩))
      (fun x hx => hjump x (Finset.mem_insert_of_mem hx))
    rw [h1, hεt v hv w ⟨hwl, hwu.trans_le (min_le_right _ _)⟩, h2,
      Finset.sum_insert fun hx => (hlt t hx).false]
    ring

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N} {h s : N → ℝ}

open Classical in
/-- The jump of a potential across a lifted disc out of a zero of index one, at the lift of the
zero at a given height: zero where it is flat. -/
def jumpAt (Φ : ∀ a b : N × ℝ, Path a b → Multiplicative (ZMod 2)) (A : Set (N × ℝ))
    (G : N × ℝ → ZMod 2) (ψ : N → ℂ) (F : SideFlow o h s) (a : Fin F.size → ℝ)
    (i : Fin F.size) (m : ℤ) : ZMod 2 :=
  if IsPotentialFlat Φ (sideCover h ψ) A G (F.low i, a i + m) then 0 else 1

/-- Along every connection the angle turns from that of its first zero to that of its second,
shifted by the turn. -/
def IsTurn (F : SideFlow o h s) (φ : ℝ → N → N) (ψ : N → ℂ) (a b : Fin F.size → ℝ)
    (δ : Fin F.size → Fin F.size → ℤ) : Prop :=
  ∀ i j, ∀ p ∈ F.connection i j, ∃ θ : ℝ → ℝ, Continuous θ ∧
    (∀ u, (φ u p, θ u) ∈ sideCover h ψ) ∧ Tendsto θ atBot (𝓝 (a i)) ∧
      Tendsto θ atTop (𝓝 (b j + δ i j))

variable [T2Space N] [CompactSpace N] (F : SideFlow o h s) {φ : ℝ → N → N} {ψ : N → ℂ}
  {U : Set N} {Φ : ∀ a b : N × ℝ, Path a b → Multiplicative (ZMod 2)} {G : N × ℝ → ZMod 2}
  (hh : Chartwise.IsCompactSide h) (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s)
  (hφ : IsFlowOf φ F.field) (hU : IsOpen U) (hedge : ∀ y, h y = 0 → s y < 0 → y ∈ U)
  (hψ : ContinuousOn ψ {x | 0 < h x}) (hn : ∀ x, 0 < h x → ‖ψ x‖ = 1)
  (hΦ : IsCocycleOn (sideCover h ψ) Φ) (hG : IsPotentialOn Φ (entrySet h ψ φ U) G)

include hh hs hφ hU hedge hψ hn hΦ hG in
/-- **The relation of the jumps.** About each lift of a zero of index two the jumps at the lifts
of the zeros of index one, counted with the components of the connections, add up to zero. -/
theorem sum_jumpAt_eq_zero {a b : Fin F.size → ℝ} {δ : Fin F.size → Fin F.size → ℤ}
    (hturn : IsTurn F φ ψ a b δ) (j : Fin F.size) (m : ℤ) :
    ∑ i, ((connectionOrbits F i j).ncard : ZMod 2) *
      jumpAt Φ (entrySet h ψ φ U) G ψ F a i (m - δ i j) = 0 := by
  classical
  by_cases hemp : ∀ i, connectionOrbits F i j = ∅
  · simp [hemp]
  push Not at hemp
  obtain ⟨i₀, C₀, p, hp, -⟩ := hemp
  have hsd : MDifferentiable (𝓡 3) 𝓘(ℝ, ℝ) s := hs.mdifferentiable (by simp)
  set R := F.reverse hsd
  have horb : ∀ i, connectionOrbits R j i = connectionOrbits F i j := fun i => by
    simp only [connectionOrbits, R, SideFlow.connection_reverse F hsd j i]
  have hRu : ∀ {x}, x ∈ unstableIn h R.field (R.low j) ↔ x ∈ stableIn h F.field (F.high j) :=
    fun {x} => by simp only [R, SideFlow.reverse, unstableIn_neg]
  have hRs : ∀ {x i}, x ∈ stableIn h R.field (R.high i) ↔ x ∈ unstableIn h F.field (F.low i) :=
    fun {x i} => by simp only [R, SideFlow.reverse, stableIn_neg]
  -- the lift of the zero of index two
  have hβ : (F.high j, b j + m) ∈ sideCover h ψ := by
    obtain ⟨θ, hθ, hθc, -, hθt⟩ := hturn i₀ j p hp
    have h1 : (F.high j, b j + δ i₀ j) ∈ sideCover h ψ := by
      refine ⟨(F.high_zero j).1, tendsto_nhds_unique
        ((hψ.continuousAt ((isOpen_lt continuous_const hh.contMDiff.continuous).mem_nhds
          (F.high_zero j).1)).tendsto.comp ((mem_stableIn_iff F.contMDiff_field hφ).1 hp.2).2) ?_⟩
      have hc : Continuous fun t : ℝ => Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) := by
        fun_prop
      exact ((hc.tendsto _).comp hθt).congr' (Eventually.of_forall fun u => (hθc u).2.symm)
    have h2 := add_int_mem_sideCover h1 (m - δ i₀ j)
    push_cast at h2
    rwa [show b j + δ i₀ j + (m - δ i₀ j : ℝ) = b j + m by ring] at h2
  -- the circle in a box about it
  obtain ⟨χ, r, hχ, hr, hrt, hbox⟩ := exists_linearBox R hh hs.neg hφ.reverse j
  set r₂ := r / 2
  have hr₂ : 0 < r₂ := half_pos hr
  have hsub₂ : coordBox r₂ ⊆ (coordBox r : Set (EuclideanSpace ℝ (Fin 3))) :=
    coordBox_mono (half_le_self hr.le)
  have hrt₂ := hsub₂.trans hrt
  have hbox₂ := fun y hy => hbox y (hsub₂ hy)
  set C : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 r
  have hCb : C ⊆ coordBox r := fun z hz l =>
    ((Real.norm_eq_abs _).ge.trans (PiLp.norm_apply_le z l)).trans (mem_ball_zero_iff.1 hz).le
  have hχ0 : χ.symm 0 = F.high j := by
    rw [← hχ.map_center]; exact χ.left_inv hχ.mem_source
  obtain ⟨f, hfc, hf0, hf, hsc, hnb⟩ := exists_coverBox hψ hn (e := χ) (convex_ball 0 r)
    Metric.isOpen_ball (hCb.trans hrt) (fun z hz => (hbox z (hCb hz)).1)
    (Metric.mem_ball_self hr) (t₀ := b j + m) (by rw [hχ0]; exact hβ)
  rw [hχ0] at hf0
  obtain ⟨H, hH⟩ := exists_isPotentialOn hΦ
    (show f '' C ⊆ sideCover h ψ from image_subset_iff.2 fun z hz => (hf z hz).1)
  set c : ℝ → N := fun v => χ.symm (discPoint r₂ v) with hcdef
  have hdC : ∀ v, discPoint r₂ v ∈ C := fun v => by
    refine mem_ball_zero_iff.2 ?_
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp only [discPoint_apply, Real.norm_eq_abs, sq_abs]
    have h1 : (0 : ℝ) ^ 2 + (r₂ * Real.cos v) ^ 2 + (r₂ * Real.sin v) ^ 2 = r₂ ^ 2 := by
      linear_combination r₂ ^ 2 * Real.cos_sq_add_sin_sq v
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [h1, Real.sqrt_sq hr₂.le]
    exact half_lt_self hr
  set g : ℝ → N × ℝ := fun v => f (discPoint r₂ v)
  have hgc : Continuous g := hfc.comp_continuous (continuous_discPoint r₂) hdC
  have hg : ∀ v, g v ∈ sideCover h ψ ∧ (g v).1 = c v := fun v => hf _ (hdC v)
  have hcU : ∀ v, c v ∈ stableIn h F.field (F.high j) := fun v =>
    hRu.1 (discPoint_mem_unstableIn R hr₂ hbox₂ v)
  have hcne : ∀ v, c v ≠ R.low j := fun v => discPoint_ne_low R hχ hr₂ hrt₂ v
  have hchigh : ∀ v k, c v ∉ unstableIn h F.field (F.high k) := fun v k hk =>
    R.notMem_stableIn_low hφ.reverse (hRu.2 (hcU v)) (hcne v) k
      (show c v ∈ stableIn h R.field (R.low k) by simpa only [R, SideFlow.reverse, stableIn_neg])
  set κ : ℝ → ZMod 2 := fun v => G (g v) - H (g v)
  have hloc : ∀ t, (∀ i, c t ∉ unstableIn h F.field (F.low i)) → ∀ᶠ v in 𝓝 t, κ v = κ t := by
    intro t ht
    have hmem : g t ∈ entrySet h ψ φ U :=
      (mem_entrySet F hh hs hφ hU hedge).2 ⟨(hg t).1, (hg t).2 ▸ ht, (hg t).2 ▸ hchigh t⟩
    have hA : entrySet h ψ φ U ∈ 𝓝[sideCover h ψ] g t := by
      obtain ⟨-, τ, hτ⟩ := hmem
      filter_upwards [nhdsWithin_le_nhds (continuous_fst.continuousAt.eventually
        (eventually_isEntryTime hφ hh.contMDiff.continuous hU hτ)), self_mem_nhdsWithin]
        with y hy hys
      exact ⟨hys, τ, hy⟩
    exact (tendsto_nhdsWithin_iff.2 ⟨hgc.continuousAt, .of_forall fun v => (hg v).1⟩).eventually
      (eventually_sub_eq (isLocallyPathConnectedOn_sideCover hh.contMDiff.continuous hψ hn)
        (hg t).1 hA (hnb C subset_rfl Metric.isOpen_ball _ (hdC t)) hG hH)
  have hjump : ∀ t i, c t ∈ unstableIn h F.field (F.low i) → ∃ ε > 0, ∀ v ∈ Ioo (t - ε) t,
      ∀ w ∈ Ioo t (t + ε),
        κ w = κ v + jumpAt Φ (entrySet h ψ φ U) G ψ F a i (m - δ i j) := by
    intro t i ht
    have hconn : c t ∈ R.connection j i := (SideFlow.connection_reverse F hsd j i).ge ⟨ht, hcU t⟩
    obtain ⟨e, he, hte, -, -, hv, hpl⟩ := R.transverse j i (c t) hconn
    have hev : ∀ᶠ y in 𝓝 (c t), ∀ τ, (y, τ) ∈ sideCover h ψ →
        ((y, τ) ∈ entrySet h ψ φ U ↔ e y 0 ≠ 0) := by
      filter_upwards [F.eventually_unstableIn_only hh hs hφ ((hg t).2 ▸ (hg t).1.1)
        (P := fun k => k = i) (hchigh t) (fun k hk => Sum.inl.inj (F.injective (a₁ := .inl k)
          (a₂ := .inl i) (tendsto_nhds_unique ((mem_unstableIn_iff F.contMDiff_field hφ).1 hk).2
            ((mem_unstableIn_iff F.contMDiff_field hφ).1 ht).2))), e.open_source.mem_nhds hte]
        with y ⟨hyh, hyl⟩ hye τ hτ
      rw [mem_entrySet F hh hs hφ hU hedge]
      refine ⟨fun hy h0 => hy.2.1 i (hRs.1 ((hpl y hye).2.1.2 h0)),
        fun h0 => ⟨hτ, fun k hk => ?_, hyh⟩⟩
      obtain rfl := hyl k hk
      exact h0 ((hpl y hye).2.1.1 (hRs.2 hk))
    obtain ⟨ε, f', hε, hfc', hf0', -, hf', hflat⟩ := exists_sideBox hh.contMDiff.continuous hψ hn
      (fun y hy => hy.1) hG (hg t).1 (e := e) (l := 0) (by rw [(hg t).2]; exact hte)
      (by rw [(hg t).2]; exact hev) (hnb C subset_rfl Metric.isOpen_ball _ (hdC t)) hH
    rw [(hg t).2] at hfc' hf0' hf' hflat
    obtain ⟨η, hη, hsrc, hsgn⟩ := exists_crossing_sign R hφ.reverse hχ hr₂ hrt₂ hbox₂ (j := i)
      (u := t) he hte (fun x hx => (hv x hx).2)
      (fun x hx => ⟨(hpl x hx).1, (hpl x hx).2.1⟩) hconn.2
    have hcc : Continuous c := χ.continuousOn_symm.comp_continuous (continuous_discPoint r₂)
      fun v => hrt₂ (discPoint_mem_coordBox hr₂.le v)
    obtain ⟨η', hη', hball⟩ := Metric.eventually_nhds_iff.1
      ((ContinuousAt.comp (g := e) (e.continuousAt hte) hcc.continuousAt).eventually
        (Metric.ball_mem_nhds (e (c t)) hε))
    set ρ := min η η'
    have hρ : 0 < ρ := lt_min hη hη'
    have hI : ∀ v ∈ Ioo (t - ρ) (t + ρ), c v ∈ e.source ∧ e (c v) ∈ Metric.ball (e (c t)) ε :=
      fun v hv => ⟨hsrc v ⟨by linarith [hv.1, min_le_left η η'], by
        linarith [hv.2, min_le_left η η']⟩, hball (by
          rw [Real.dist_eq, abs_lt]
          constructor <;> linarith [hv.1, hv.2, min_le_right η η'])⟩
    have heq : EqOn (fun v => f' (e (c v))) g (Ioo (t - ρ) (t + ρ)) :=
      eq_of_sideCover_lift isPreconnected_Ioo
        (hfc'.comp (e.continuousOn.comp hcc.continuousOn fun v hv => (hI v hv).1)
          fun v hv => (hI v hv).2) hgc.continuousOn
        (fun v hv => (hf' _ (hI v hv).2).1) (fun v _ => (hg v).1)
        (fun v hv => by rw [(hf' _ (hI v hv).2).2.1, e.left_inv (hI v hv).1, (hg v).2])
        (show t ∈ Ioo (t - ρ) (t + ρ) from ⟨by linarith, by linarith⟩) hf0'
    -- the lifted backward orbit of the crossing
    obtain ⟨θ, hθ, hθc, hθb, hθt⟩ := hturn i j (c t) ⟨ht, hcU t⟩
    obtain ⟨k, hk⟩ := exists_int_of_sideCover (x := c t) (t := θ 0) (t' := (g t).2)
      (by simpa [hφ.map_zero] using hθc 0) (by rw [← (hg t).2]; exact (hg t).1)
    have hkm : k = m - δ i j := by
      set z : ℝ → EuclideanSpace ℝ (Fin 3) := fun u => Real.exp (-u) • discPoint r₂ t
      have hzC : ∀ u ∈ Ici (0 : ℝ), z u ∈ C := fun u hu => by
        refine mem_ball_zero_iff.2 ?_
        rw [norm_smul, Real.norm_eq_abs, Real.abs_exp]
        exact (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2
          (neg_nonpos.2 hu))).trans_lt (mem_ball_zero_iff.1 (hdC t))
      have hzf : ∀ u ∈ Ici (0 : ℝ), φ u (c t) = χ.symm (z u) := fun u hu => by
        have hb := discPoint_mem_coordBox hr₂.le t
        have hb' := linFlow_mem_coordBox_backwards hb (by simp) (neg_nonpos.2 (mem_Ici.1 hu))
        have := hχ.flow_symm hφ.reverse R.contMDiff_field hrt₂ hb hb'
        simp only [neg_neg] at this
        rw [hcdef, this]
        congr 1
        ext l
        fin_cases l <;> simp [z, morseSign]
      have hEq : EqOn (fun u => f (z u)) (fun u => (φ u (c t), θ u + k)) (Ici 0) :=
        eq_of_sideCover_lift isPreconnected_Ici
          (hfc.comp (by fun_prop) hzC)
          (Continuous.continuousOn ((hφ.contMDiff.continuous.comp
            (continuous_id.prodMk continuous_const)).prodMk (hθ.add continuous_const)))
          (fun u hu => (hf _ (hzC u hu)).1)
          (fun u _ => add_int_mem_sideCover (hθc u) k)
          (fun u hu => (hf _ (hzC u hu)).2.trans (hzf u hu).symm) (mem_Ici.2 le_rfl) (by
            show f (z 0) = _
            rw [show z 0 = discPoint r₂ t by simp [z], hφ.map_zero, ← hk]
            exact Prod.ext (hg t).2 rfl)
      have hz : Tendsto z atTop (𝓝 0) := by
        simpa [z] using (Real.tendsto_exp_neg_atTop_nhds_zero.smul_const (discPoint r₂ t))
      have h1 : Tendsto (fun u => (f (z u)).2) atTop (𝓝 (b j + m)) := by
        have hc0 : ContinuousAt f 0 :=
          (hfc 0 (Metric.mem_ball_self hr)).continuousAt (Metric.ball_mem_nhds _ hr)
        have := (continuous_snd.tendsto _).comp (hc0.tendsto.comp hz)
        rwa [hf0] at this
      have h2 : Tendsto (fun u => (f (z u)).2) atTop (𝓝 (b j + δ i j + k)) :=
        (hθt.add_const (k : ℝ)).congr' ((eventually_ge_atTop 0).mono fun u hu =>
          (congrArg Prod.snd (hEq (mem_Ici.2 hu))).symm)
      have := tendsto_nhds_unique h1 h2
      have h3 : ((k : ℤ) : ℝ) = ((m - δ i j : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast h3
    have hlow : IsPotentialFlat Φ (sideCover h ψ) (entrySet h ψ φ U) G (g t) ↔
        IsPotentialFlat Φ (sideCover h ψ) (entrySet h ψ φ U) G
          (F.low i, a i + (m - δ i j : ℤ)) := by
      have := isPotentialFlat_iff_low F hh hs hφ hU hedge hψ hn hΦ hG ht
        (θ := fun u => θ u + k) (hθ.add continuous_const).continuousOn
        (fun u _ => add_int_mem_sideCover (hθc u) k) (hθb.add_const (k : ℝ))
      rw [← hkm]
      rwa [← hk, show (c t, (g t).2) = g t from Prod.ext (hg t).2.symm rfl] at this
    refine ⟨ρ, hρ, fun v hv w hw => ?_⟩
    have hvI : v ∈ Ioo (t - ρ) (t + ρ) := ⟨hv.1, by linarith [hv.2]⟩
    have hwI : w ∈ Ioo (t - ρ) (t + ρ) := ⟨by linarith [hw.1], hw.2⟩
    have hprod := hsgn v ⟨by linarith [hv.1, min_le_left η η'], hv.2⟩ w
      ⟨hw.1, by linarith [hw.2, min_le_left η η']⟩
    have hc0 : e (c t) 0 = 0 := (hpl _ hte).2.1.1 hconn.2
    have key : IsPotentialFlat Φ (sideCover h ψ) (entrySet h ψ φ U) G (g t) ↔ κ v = κ w := by
      have hiff := hflat _ (Metric.mem_ball_self hε) hc0
      rw [hf0'] at hiff
      have hev' : f' (e (c v)) = g v := heq hvI
      have hew' : f' (e (c w)) = g w := heq hwI
      rcases mul_neg_iff.1 hprod with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [hiff _ (hI v hvI).2 h1 _ (hI w hwI).2 h2, hev', hew']
      · rw [hiff _ (hI w hwI).2 h2 _ (hI v hvI).2 h1, hev', hew', eq_comm]
    unfold jumpAt
    split_ifs with hflat0
    · rw [add_zero, key.1 (hlow.2 hflat0)]
    · have hne : κ v ≠ κ w := fun e => hflat0 (hlow.1 (key.2 e))
      revert hne
      generalize κ v = x, κ w = y
      revert x y
      decide
  -- around the circle
  obtain ⟨a₀, ha₀⟩ : ∃ a₀, ∀ i, c a₀ ∉ unstableIn h F.field (F.low i) := by
    have hfin := finite_crossings R hh hs.neg hφ.reverse hχ hr₂ hrt₂ hbox₂
    obtain ⟨a₀, ha, hno⟩ := (Set.Icc_infinite Real.two_pi_pos).exists_notMem_finite hfin
    exact ⟨a₀, fun i hi => hno ⟨ha, i, hRs.2 hi⟩⟩
  set I : Fin F.size → Set ℝ :=
    fun i => {v ∈ Ico a₀ (a₀ + 2 * Real.pi) | c v ∈ unstableIn h F.field (F.low i)}
  have hbij : ∀ i, BijOn (fun v => connectedComponentIn (R.connection j i) (c v)) (I i)
      (connectionOrbits R j i) := fun i => by
    have := bijOn_connectionOrbits R hφ.reverse hχ hr₂ hrt₂ hbox₂ i a₀
    simp only [hRs] at this
    exact this
  have hIfin : ∀ i, (I i).Finite := fun i =>
    (hbij i).finite_iff_finite.2 ((horb i).symm ▸ finite_connectionOrbits F hh hs hφ i j)
  set S : Finset ℝ := Finset.univ.biUnion fun i => (hIfin i).toFinset
  let J : ℝ → ZMod 2 := fun v =>
    ∑ i, if v ∈ (hIfin i).toFinset then jumpAt Φ (entrySet h ψ φ U) G ψ F a i (m - δ i j) else 0
  have huniq : ∀ {v i i'}, c v ∈ unstableIn h F.field (F.low i) →
      c v ∈ unstableIn h F.field (F.low i') → i = i' := fun h1 h2 =>
    Sum.inl.inj (F.injective (a₁ := .inl _) (a₂ := .inl _)
      (tendsto_nhds_unique ((mem_unstableIn_iff F.contMDiff_field hφ).1 h1).2
        ((mem_unstableIn_iff F.contMDiff_field hφ).1 h2).2))
  have hend : c (a₀ + 2 * Real.pi) = c a₀ ∧ g (a₀ + 2 * Real.pi) = g a₀ := by
    have : discPoint r₂ (a₀ + 2 * Real.pi) = discPoint r₂ a₀ := by
      ext l; fin_cases l <;> simp
    simp only [c, g, this, and_self]
  have hsum := eq_add_sum_of_jumps (f := κ) (J := J) S
    (show a₀ ≤ a₀ + 2 * Real.pi by linarith [Real.pi_pos]) (fun v hv => by
      obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 hv
      obtain ⟨hvI, hvU⟩ := (hIfin i).mem_toFinset.1 hi
      exact ⟨hvI.1.lt_of_ne fun e => ha₀ i (e ▸ hvU), hvI.2⟩)
    (fun v hv hvS => by
      refine hloc v fun i hi => ?_
      rcases hv.2.lt_or_eq with hlt | he
      · exact hvS (Finset.mem_biUnion.2
          ⟨i, Finset.mem_univ _, (hIfin i).mem_toFinset.2 ⟨⟨hv.1, hlt⟩, hi⟩⟩)
      · exact ha₀ i (hend.1 ▸ he ▸ hi))
    (fun v hv => by
      obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 hv
      obtain ⟨hvI, hvU⟩ := (hIfin i).mem_toFinset.1 hi
      have hJ : J v = jumpAt Φ (entrySet h ψ φ U) G ψ F a i (m - δ i j) := by
        refine (Finset.sum_eq_single i (fun i' _ hne => if_neg fun hm => ?_) (by simp)).trans
          (if_pos hi)
        exact hne (huniq ((hIfin i').mem_toFinset.1 hm).2 hvU)
      rw [hJ]
      exact hjump v i hvU)
  rw [show κ (a₀ + 2 * Real.pi) = κ a₀ by simp only [κ, hend.2], left_eq_add,
    Finset.sum_comm] at hsum
  rw [← hsum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 (fun v hv => Finset.mem_biUnion.2
    ⟨i, Finset.mem_univ _, hv⟩), Finset.sum_const, nsmul_eq_mul,
    ← Set.ncard_eq_toFinset_card _ (hIfin i), ← (hbij i).injOn.ncard_image, (hbij i).image_eq]
  exact congrArg
    (fun T : Set (Set N) => (T.ncard : ZMod 2) * jumpAt Φ (entrySet h ψ φ U) G ψ F a i (m - δ i j))
    (horb i).symm

end FarFloer.FibredDetection
