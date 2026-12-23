/-
The jump of the backward potential across a disc out of a zero of index one.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.RegularSet
import Canon.KnotFloer.Proofs.Fibred.BackwardPotential

/-!
# The jump across a disc

Next to a lifted disc out of a zero of index one the points with an entering time are the two
sides of a coordinate plane in a box.  The backward potential is flat at a point of the lifted
plane exactly when it differs equally from a potential of the box on the two sides, so flatness is
constant along the lifted disc: at a lifted point it is what it is at the lift of the zero to
which the lifted backward orbit tends.

## Main results

* `FarFloer.FibredDetection.mem_entrySet`
* `FarFloer.FibredDetection.exists_sideBox`
* `FarFloer.FibredDetection.isPotentialFlat_iff_low`
-/

noncomputable section

open Set Filter Topology Function Canon Canon.Sutured
open VanKampen (IsCocycleOn)
open scoped Manifold ContDiff

namespace FarFloer.FibredDetection

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {h : N → ℝ} {ψ : N → ℂ} {Φ : ∀ a b : N × ℝ, Path a b → Multiplicative (ZMod 2)}

/-- Every point of the cover has a neighbourhood with a potential. -/
theorem exists_localPotential (hh : Continuous h) (hψ : ContinuousOn ψ {x | 0 < h x})
    (hn : ∀ x, 0 < h x → ‖ψ x‖ = 1) (hΦ : IsCocycleOn (sideCover h ψ) Φ) {q : N × ℝ}
    (hq : q ∈ sideCover h ψ) :
    ∃ D ∈ 𝓝[sideCover h ψ] q, D ⊆ sideCover h ψ ∧ ∃ H, IsPotentialOn Φ D H := by
  set e := chartAt (EuclideanSpace ℝ (Fin 3)) q.1
  have hqs : q.1 ∈ e.source := mem_chart_source _ q.1
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1
    ((e.isOpen_inter_preimage_symm (isOpen_lt continuous_const hh)).mem_nhds
      (⟨e.map_source hqs, by simpa [e.left_inv hqs] using hq.1⟩ :
        e q.1 ∈ e.target ∩ e.symm ⁻¹' {x | 0 < h x}))
  obtain ⟨f, -, hf0, hf, hsc, hnb⟩ := exists_coverBox hψ hn (e := e) (convex_ball (e q.1) ε)
    Metric.isOpen_ball (fun z hz => (hsub hz).1) (fun z hz => (hsub hz).2)
    (Metric.mem_ball_self hε) (t₀ := q.2) (by rw [e.left_inv hqs]; exact hq)
  have hD : f '' Metric.ball (e q.1) ε ⊆ sideCover h ψ := image_subset_iff.2 fun z hz => (hf z hz).1
  refine ⟨_, ?_, hD, exists_isPotentialOn hΦ hD⟩
  have := hnb _ subset_rfl Metric.isOpen_ball _ (Metric.mem_ball_self hε)
  rwa [hf0, e.left_inv hqs] at this

variable {A : Set (N × ℝ)} {G H : N × ℝ → ZMod 2}

/-- Two potentials differ equally near a point. -/
theorem eventually_sub_eq {X : Type*} [TopologicalSpace X]
    {Φ : ∀ a b : X, Path a b → Multiplicative (ZMod 2)} {s A B : Set X} {G H : X → ZMod 2}
    (hs : IsLocallyPathConnectedOn s) {q : X} (hq : q ∈ s) (hA : A ∈ 𝓝[s] q) (hB : B ∈ 𝓝[s] q)
    (hG : IsPotentialOn Φ A G) (hH : IsPotentialOn Φ B H) :
    ∀ᶠ y in 𝓝[s] q, G y - H y = G q - H q := by
  obtain ⟨E, hE, hEn, hEp⟩ := hs q hq (A ∩ B) (inter_mem hA hB)
  filter_upwards [hEn] with y hy
  exact (hG.mono (hE.trans inter_subset_left)).sub_eq (hH.mono (hE.trans inter_subset_right))
    (hEp.joinedIn y hy q (mem_of_mem_nhdsWithin hq hEn))

/-- **A box with two sides.** In a chart in which off a coordinate plane near a point all points
of the cover are in `A`, and on it none, flatness at the points of the lifted plane is the
equality of the differences from a potential on the two sides. -/
theorem exists_sideBox (hh : Continuous h) (hψ : ContinuousOn ψ {x | 0 < h x})
    (hn : ∀ x, 0 < h x → ‖ψ x‖ = 1) (hA : A ⊆ sideCover h ψ) (hG : IsPotentialOn Φ A G)
    {q : N × ℝ} (hq : q ∈ sideCover h ψ)
    {e : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 3))} (hqs : q.1 ∈ e.source) {l : Fin 3}
    (hev : ∀ᶠ y in 𝓝 q.1, ∀ t, (y, t) ∈ sideCover h ψ → ((y, t) ∈ A ↔ e y l ≠ 0))
    {D : Set (N × ℝ)} (hD : D ∈ 𝓝[sideCover h ψ] q) (hH : IsPotentialOn Φ D H) :
    ∃ (ε : ℝ) (f : EuclideanSpace ℝ (Fin 3) → N × ℝ),
      0 < ε ∧ ContinuousOn f (Metric.ball (e q.1) ε) ∧ f (e q.1) = q ∧
      f '' Metric.ball (e q.1) ε ∈ 𝓝[sideCover h ψ] q ∧
      (∀ z ∈ Metric.ball (e q.1) ε, f z ∈ sideCover h ψ ∧ (f z).1 = e.symm z ∧
        z ∈ e.target) ∧
      ∀ c ∈ Metric.ball (e q.1) ε, c l = 0 → ∀ a ∈ Metric.ball (e q.1) ε, 0 < a l →
        ∀ b ∈ Metric.ball (e q.1) ε, b l < 0 →
          (IsPotentialFlat Φ (sideCover h ψ) A G (f c) ↔
            G (f a) - H (f a) = G (f b) - H (f b)) := by
  have hU : e.target ∩ e.symm ⁻¹' {x | 0 < h x} ∈ 𝓝 (e q.1) :=
    (e.isOpen_inter_preimage_symm (isOpen_lt continuous_const hh)).mem_nhds
      ⟨e.map_source hqs, by simpa [e.left_inv hqs] using hq.1⟩
  have hevz : ∀ᶠ z in 𝓝 (e q.1), ∀ t, (e.symm z, t) ∈ sideCover h ψ →
      ((e.symm z, t) ∈ A ↔ z l ≠ 0) := by
    filter_upwards [(e.continuousAt_symm (e.map_source hqs)).eventually
      (by rw [e.left_inv hqs]; exact hev), e.open_target.mem_nhds (e.map_source hqs)]
      with z hz hzt t ht
    rw [hz t ht, e.right_inv hzt]
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 (inter_mem hU hevz)
  obtain ⟨f, hfc, hf0, hf, -, hnb⟩ := exists_coverBox hψ hn (e := e) (convex_ball (e q.1) ε)
    Metric.isOpen_ball (fun z hz => (hsub hz).1.1) (fun z hz => (hsub hz).1.2)
    (Metric.mem_ball_self hε) (t₀ := q.2) (by rw [e.left_inv hqs]; exact hq)
  rw [e.left_inv hqs] at hf0
  have htd : ∀ᶠ z in 𝓝 (e q.1), f z ∈ D := by
    have hct := (hfc _ (Metric.mem_ball_self hε)).continuousAt (Metric.ball_mem_nhds _ hε)
    obtain ⟨V, hVo, hqV, hVD⟩ := mem_nhdsWithin.1 hD
    filter_upwards [hct.preimage_mem_nhds (by rw [hf0]; exact hVo.mem_nhds hqV),
      Metric.ball_mem_nhds (e q.1) hε] with z hzV hz
    exact hVD ⟨hzV, (hf z hz).1⟩
  obtain ⟨δ, hδ, hδD⟩ := Metric.mem_nhds_iff.1 (inter_mem htd (Metric.ball_mem_nhds _ hε))
  set C := Metric.ball (e q.1) δ
  have hCε : C ⊆ Metric.ball (e q.1) ε := fun z hz => (hδD hz).2
  refine ⟨δ, f, hδ, hfc.mono hCε, hf0, ?_,
    fun z hz => ⟨(hf z (hCε hz)).1, (hf z (hCε hz)).2, (hsub (hCε hz)).1.1⟩,
    fun c hc hc0 a ha ha0 b hb hb0 => ?_⟩
  · have := hnb C hCε Metric.isOpen_ball _ (Metric.mem_ball_self hδ)
    rwa [hf0] at this
  have hmem : ∀ z ∈ C, (f z ∈ A ↔ z l ≠ 0) := fun z hz => by
    have h1 := hf z (hCε hz)
    have h2 := (hsub (hCε hz)).2 (f z).2
    rw [← h1.2] at h2
    exact h2 h1.1
  let side : ℝ → Set (EuclideanSpace ℝ (Fin 3)) := fun σ => C ∩ {z | 0 < σ * z l}
  have hlin : ∀ σ : ℝ, IsLinearMap ℝ fun z : EuclideanSpace ℝ (Fin 3) => σ * z l := fun σ =>
    ⟨fun u v => by simp [mul_add], fun r u => by simp; ring⟩
  have hpath : ∀ σ : ℝ, (side σ).Nonempty → IsPathConnected (f '' side σ) := fun σ hne =>
    (((convex_ball _ _).inter (convex_halfSpace_gt (hlin σ) 0)).isPathConnected hne).image'
      (hfc.mono fun z hz => hCε hz.1)
  have hsubA : ∀ σ : ℝ, f '' side σ ⊆ A ∩ f '' C := by
    rintro σ _ ⟨z, ⟨hz, hσ⟩, rfl⟩
    exact ⟨(hmem z hz).2 fun e => by simp [e] at hσ, mem_image_of_mem _ hz⟩
  have hcl : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → f c ∈ closure (f '' side σ) := by
    intro σ hσ
    have hc' : c ∈ closure (side σ) := by
      rw [mem_closure_iff_nhds]
      intro V hV
      have hct : ContinuousAt (fun t : ℝ => c + t • EuclideanSpace.single l σ) 0 := by fun_prop
      obtain ⟨t, ⟨htV, htC⟩, ht⟩ := (((hct.eventually (p := fun z => z ∈ V) (by simpa using hV)).and
        (hct.eventually (p := fun z => z ∈ C)
          (by simpa using Metric.isOpen_ball.mem_nhds hc))).filter_mono
          (nhdsWithin_le_nhds (s := Ioi 0))).and (self_mem_nhdsWithin (a := (0 : ℝ))) |>.exists
      refine ⟨_, htV, htC, ?_⟩
      show 0 < σ * (c + t • EuclideanSpace.single l σ) l
      rcases hσ with rfl | rfl <;> simp [hc0] <;> exact ht
    exact mem_closure_image (hfc.continuousAt (Metric.isOpen_ball.mem_nhds (hCε hc))) hc'
  refine isPotentialFlat_iff_of_sides (isLocallyPathConnectedOn_sideCover hh hψ hn) hA hG
    (D := f '' C) (image_subset_iff.2 fun z hz => (hf z (hCε hz)).1)
    (hH.mono (image_subset_iff.2 fun z hz => (hδD hz).1))
    (P := f '' side 1) (Q := f '' side (-1)) (hpath _ ⟨a, ha, by simpa using ha0⟩)
    (hpath _ ⟨b, hb, by simpa using hb0⟩) (hsubA _) (hsubA _) ?_
    (hnb C hCε Metric.isOpen_ball c hc) (hf c (hCε hc)).1 (hcl _ (Or.inl rfl)) (hcl _ (Or.inr rfl))
    (mem_image_of_mem _ ⟨ha, by simpa using ha0⟩) (mem_image_of_mem _ ⟨hb, by simpa using hb0⟩)
  rintro _ ⟨hzA, z, hz, rfl⟩
  rcases lt_or_gt_of_ne ((hmem z hz).1 hzA) with hlt | hgt
  · exact Or.inr (mem_image_of_mem _ ⟨hz, by simpa using hlt⟩)
  · exact Or.inl (mem_image_of_mem _ ⟨hz, by simpa using hgt⟩)

variable [IsManifold (𝓡 3) ∞ N] [CompactSpace N] [T2Space N]
  {o : Manifold.Orientation (𝓡 3) N} {s : N → ℝ} {φ : ℝ → N → N} (F : SideFlow o h s)
  {U : Set N} (hh : Chartwise.IsCompactSide h) (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s)
  (hφ : IsFlowOf φ F.field) (hU : IsOpen U) (hedge : ∀ y, h y = 0 → s y < 0 → y ∈ U)

include hh hs hφ hU hedge in
/-- The points with an entering time are those on no disc out of a zero. -/
theorem mem_entrySet {q : N × ℝ} : q ∈ entrySet h ψ φ U ↔ q ∈ sideCover h ψ ∧
    (∀ k, q.1 ∉ unstableIn h F.field (F.low k)) ∧
      ∀ j, q.1 ∉ unstableIn h F.field (F.high j) := by
  refine ⟨fun ⟨hq, t, ht0, _, a, ha, hneg, _⟩ => ?_, fun ⟨hq, hl, hj⟩ =>
    ⟨hq, exists_isEntryTime F hh hs hφ hU hedge hq.1 hl hj⟩⟩
  have hno : ∀ p, q.1 ∉ unstableIn h F.field p := fun p hp =>
    hneg.not_gt (((mem_unstableIn_iff F.contMDiff_field hφ).1 hp).1 a (by linarith))
  exact ⟨hq, fun k => hno _, fun j => hno _⟩

variable (hψ : ContinuousOn ψ {x | 0 < h x}) (hn : ∀ x, 0 < h x → ‖ψ x‖ = 1)
  (hΦ : IsCocycleOn (sideCover h ψ) Φ) (hG : IsPotentialOn Φ (entrySet h ψ φ U) G)

include hh hs hφ hU hedge hψ hn hΦ hG in
/-- Along a lifted disc flatness is locally constant. -/
theorem eventually_isPotentialFlat_iff {i : Fin F.size} {q : N × ℝ} (hq : q ∈ sideCover h ψ)
    (hqi : q.1 ∈ unstableIn h F.field (F.low i)) :
    ∀ᶠ y in 𝓝[sideCover h ψ] q, y.1 ∈ unstableIn h F.field (F.low i) →
      (IsPotentialFlat Φ (sideCover h ψ) (entrySet h ψ φ U) G y ↔
        IsPotentialFlat Φ (sideCover h ψ) (entrySet h ψ φ U) G q) := by
  obtain ⟨e, hqs, he0, hev⟩ := F.exists_disc_chart hh hs hφ hqi
  have hplane : ∀ᶠ y in 𝓝 q.1, ∀ t, (y, t) ∈ sideCover h ψ →
      ((y, t) ∈ entrySet h ψ φ U ↔ e y 0 ≠ 0) := by
    filter_upwards [hev] with y ⟨_, hiff, huni⟩ t ht
    rw [mem_entrySet F hh hs hφ hU hedge]
    refine ⟨fun hy h0 => hy.2.1 i (hiff.1 h0), fun h0 => ⟨ht, fun k hk => ?_, fun j hj => ?_⟩⟩
    · exact h0 (hiff.2 (huni _ hk ▸ hk))
    · simpa using F.injective (a₁ := Sum.inr j) (a₂ := Sum.inl i) (huni _ hj)
  obtain ⟨D, hD, -, H, hH⟩ := exists_localPotential hh.contMDiff.continuous hψ hn hΦ hq
  obtain ⟨ε, f, hε, -, hf0, hnb, hf, hflat⟩ := exists_sideBox hh.contMDiff.continuous hψ hn
    (fun y hy => hy.1) hG hq hqs (l := 0) hplane hD hH
  filter_upwards [hnb, nhdsWithin_le_nhds (continuous_fst.continuousAt.eventually hev)]
    with y ⟨z, hz, hzy⟩ ⟨_, hiff, _⟩ hy
  have hz0 : z 0 = 0 := by
    have := hiff.2 hy
    rwa [← hzy, (hf z hz).2.1, e.right_inv (hf z hz).2.2] at this
  have hpt : ∀ σ : ℝ, |σ| = 1 → e q.1 + (ε / 2) • EuclideanSpace.single 0 σ ∈
      Metric.ball (e q.1) ε := fun σ hσ => by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, PiLp.norm_single,
      Real.norm_eq_abs, Real.norm_eq_abs, hσ, abs_of_pos (half_pos hε)]
    linarith
  have key : ∀ c ∈ Metric.ball (e q.1) ε, c 0 = 0 → _ := fun c hc hc0 => hflat c hc hc0 _
    (hpt 1 abs_one) (by simp [he0, hε]) _ (hpt (-1) (by simp)) (by simp [he0, hε])
  rw [← hzy, key z hz hz0]
  conv_rhs => rw [← hf0]
  rw [key _ (Metric.mem_ball_self hε) he0]

include hh hs hφ hU hedge hψ hn hΦ hG in
/-- **Flatness is that at the zero.** A lifted point of a disc is flat exactly when the lifted
zero to which its backward orbit tends is. -/
theorem isPotentialFlat_iff_low {i : Fin F.size} {x : N}
    (hx : x ∈ unstableIn h F.field (F.low i)) {θ : ℝ → ℝ} (hθ : ContinuousOn θ (Iic 0))
    (hθc : ∀ u ≤ 0, (φ u x, θ u) ∈ sideCover h ψ) {α : ℝ} (hlim : Tendsto θ atBot (𝓝 α)) :
    IsPotentialFlat Φ (sideCover h ψ) (entrySet h ψ φ U) G (x, θ 0) ↔
      IsPotentialFlat Φ (sideCover h ψ) (entrySet h ψ φ U) G (F.low i, α) := by
  classical
  set fl : N × ℝ → Prop := IsPotentialFlat Φ (sideCover h ψ) (entrySet h ψ φ U) G
  set g : ℝ → N × ℝ := fun u => (φ u x, θ u)
  obtain ⟨hpos, hxl⟩ := (mem_unstableIn_iff F.contMDiff_field hφ).1 hx
  have hgU : ∀ u ≤ 0, φ u x ∈ unstableIn h F.field (F.low i) := fun u hu =>
    (flow_mem_unstableIn_iff F.contMDiff_field hφ fun v hv => hpos v (by
      rw [uIcc_of_ge hu] at hv; exact hv.2)).2 hx
  have hgc : ContinuousOn g (Iic 0) :=
    (hφ.contMDiff.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn.prodMk hθ
  have hcover : (F.low i, α) ∈ sideCover h ψ := by
    refine ⟨(F.low_zero i).1, tendsto_nhds_unique
      ((hψ.continuousAt ((isOpen_lt continuous_const hh.contMDiff.continuous).mem_nhds
        (F.low_zero i).1)).tendsto.comp hxl) ?_⟩
    have hc : Continuous fun t : ℝ => Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) := by
      fun_prop
    exact ((hc.tendsto α).comp hlim).congr'
      ((eventually_le_atBot 0).mono fun u hu => (hθc u hu).2.symm)
  have hlc : ∀ u ∈ Iic (0 : ℝ), ∀ᶠ v in 𝓝[Iic 0] u, (fl (g v) ↔ fl (g u)) := fun u hu => by
    have ht : Tendsto g (𝓝[Iic 0] u) (𝓝[sideCover h ψ] g u) :=
      tendsto_nhdsWithin_iff.2 ⟨hgc u hu, eventually_nhdsWithin_of_forall hθc⟩
    filter_upwards [ht.eventually (eventually_isPotentialFlat_iff F hh hs hφ hU hedge hψ hn hΦ hG
      (hθc u hu) (hgU u hu)), self_mem_nhdsWithin] with v hv hv0
    exact hv (hgU v hv0)
  have hconst : ∀ u ≤ (0 : ℝ), (fl (g u) ↔ fl (g 0)) := fun u hu => by
    have := isPreconnected_Iic.constant (f := fun v => decide (fl (g v))) (fun w hw =>
      (continuousWithinAt_const (b := decide (fl (g w)))).congr_of_eventuallyEq
        ((hlc w hw).mono fun v hv => decide_eq_decide.2 hv) rfl) (mem_Iic.2 hu) (le_refl (0 : ℝ))
    exact decide_eq_decide.1 this
  have hnear : ∀ᶠ u in atBot, g u ∈ sideCover h ψ ∧ φ u x ∈ unstableIn h F.field (F.low i) :=
    (eventually_le_atBot 0).mono fun u hu => ⟨hθc u hu, hgU u hu⟩
  obtain ⟨u, hu, hu0⟩ := (((tendsto_nhdsWithin_iff.2 ⟨hxl.prodMk_nhds hlim,
    hnear.mono fun u hu => hu.1⟩).eventually (eventually_isPotentialFlat_iff F hh hs hφ hU hedge
      hψ hn hΦ hG hcover ((mem_unstableIn_iff F.contMDiff_field hφ).2
        ⟨fun t _ => by rw [F.flow_low hφ]; exact (F.low_zero i).1,
          tendsto_const_nhds.congr fun t => (F.flow_low hφ i t).symm⟩))).and
            (eventually_le_atBot 0)).exists
  have h0 : g 0 = (x, θ 0) := by simp [g, hφ.map_zero]
  rw [← h0, ← hconst u hu0]
  exact hu (hgU u hu0)

end FarFloer.FibredDetection
