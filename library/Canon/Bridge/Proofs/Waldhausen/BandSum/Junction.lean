/-
Turning from a parallel of one core onto that of another.
-/
import Canon.Bridge.Proofs.Waldhausen.BandSum.Pieces

/-!
# Junctions

Near a crossing of two cores their parallels at a small level meet in one point, which moves
continuously with the level, and there a rounded corner turns from the one onto the other.

## Main results

* `WaldhausenSphere.Band.Tube.continuousAt_deriv_radial`: the slope of a radius along parallels.
* `WaldhausenSphere.Band.Tube.exists_junction`: meeting points and corners of nearby parallels.
-/

open Set Metric Filter Function Topology
open scoped Manifold ContDiff Real

noncomputable section

namespace WaldhausenSphere.Band.Tube

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {h : N → ℝ}

/-- The slope of a radius along the parallels of a core varies continuously. -/
theorem continuousAt_deriv_radial {a c : Band h} (T : c.Tube) {p : ℝ × ℝ}
    (hp : |p.1| < Real.log 2) (hd : a.strip p ∈ T.dom) :
    ContinuousAt (fun q : ℝ × ℝ => deriv (fun u => T.radial (a.strip (q.1, u))) q.2) p := by
  set V : Set (ℝ × ℝ) := {q | |q.1| < Real.log 2} ∩ a.strip ⁻¹' T.dom
  have hV : IsOpen V := ContinuousOn.isOpen_inter_preimage (fun q hq =>
      (a.contMDiffAt_strip hq).continuousAt.continuousWithinAt)
    (isOpen_lt continuous_fst.abs continuous_const) T.isOpen_dom
  set F : ℝ × ℝ → ℝ := fun q => T.radial (a.strip q)
  have hF : ∀ q ∈ V, ContDiffAt ℝ ∞ F q := fun q hq => contMDiffAt_iff_contDiffAt.1
    ((T.contMDiffAt_radial hq.2).comp q (a.contMDiffAt_strip hq.1))
  have hc : ContinuousAt (fun q => fderiv ℝ F q (0, 1)) p :=
    (((show ContDiffOn ℝ ∞ F V from fun q hq => (hF q hq).contDiffWithinAt)
      |>.continuousOn_fderiv_of_isOpen hV (by simp)).continuousAt (hV.mem_nhds ⟨hp, hd⟩)).clm_apply
      continuousAt_const
  refine hc.congr (eventually_of_mem (hV.mem_nhds ⟨hp, hd⟩) fun q hq => ?_)
  have h := ((hF q hq).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq q.2
    ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)) rfl
  exact h.deriv.symm

variable [IsManifold (𝓡 3) ∞ N] {a g : Band h}

/-- **A junction.**  Near a crossing the parallels at a small level meet, and if on passing from
that of `a` to that of `g` at the given speeds the radii fall and rise, the rise the faster, a
regular embedded corner in the given neighbourhood runs from the one to the other. -/
theorem exists_junction (Ta : a.Tube) (Tg : g.Tube) (hag : a.IsTransverse g) {y w : ℝ}
    (heq : a.strip (0, y) = g.strip (0, w)) {W : Set N} (hW : IsOpen W)
    (hyW : a.strip (0, y) ∈ W) :
    ∃ yf wf : ℝ → ℝ, yf 0 = y ∧ wf 0 = w ∧
      (∀ᶠ ε in 𝓝 (0 : ℝ), ContinuousAt yf ε ∧ ContinuousAt wf ε ∧
        a.strip (ε, yf ε) = g.strip (ε, wf ε) ∧
        Tg.radial (a.strip (ε, yf ε)) = ε ∧ Ta.radial (g.strip (ε, wf ε)) = ε) ∧
      ∀ sA sB : ℝ → ℝ, ContinuousAt sA 0 → ContinuousAt sB 0 →
        deriv (fun u => Tg.radial (a.strip (0, u))) y * sA 0 < 0 →
        0 < deriv (fun u => Ta.radial (g.strip (0, u))) w * sB 0 →
        0 < deriv (fun u => Ta.radial (g.strip (0, u))) w * sB 0 +
          deriv (fun u => Tg.radial (a.strip (0, u))) y * sA 0 →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ), ∃ C : ℝ → N, ∃ K : ℝ × ℝ → N,
          (∀ t ∈ Icc 0 η, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ C t ∧ curveVelocity C t ≠ 0) ∧
          InjOn C (Icc 0 η) ∧
          (∀ t ∈ Ioo 0 η, ε < Ta.radial (C t) ∧ Tg.radial (C t) < ε) ∧
          (∀ t ∈ Icc 0 η, C t ∈ Ta.dom ∧ C t ∈ Tg.dom ∧ ε ≤ Ta.radial (C t) ∧
            0 < Tg.radial (C t) ∧ C t ∈ W ∩ {x | h x = 0}) ∧
          (∀ᶠ t in 𝓝 (0 : ℝ), t ≤ 0 → C t = a.strip (ε, yf ε + t * sA ε)) ∧
          (∀ᶠ t in 𝓝 η, η ≤ t → C t = g.strip (ε, wf ε + t * sB ε)) ∧
          (ContinuousOn K (Icc 0 1 ×ˢ Icc 0 η) ∧
            MapsTo K (Icc 0 1 ×ˢ Icc 0 η) (W ∩ {x | h x = 0}) ∧
            (∀ t ∈ Icc 0 η, K (0, t) = C t ∧ K (1, t) = g.strip (ε, wf ε + t * sB ε)) ∧
            ∀ s ∈ Icc (0 : ℝ) 1, K (s, 0) = a.strip (ε, yf ε) ∧
              K (s, η) = g.strip (ε, wf ε + η * sB ε)) := by
  obtain ⟨Φ, hyΦ, h00, hΦ0, hΦ, hΦs, hΦg⟩ := Ta.exists_cornerBox Tg hag heq
  obtain ⟨Ψ, hwΨ, h00', hΨ0, hΨ, hΨs, -⟩ := Tg.exists_cornerBox Ta hag.symm heq.symm
  set diag : ℝ → ℝ × ℝ := fun ε => (ε, ε)
  have hdiag : Tendsto diag (𝓝 0) (𝓝 (0, 0)) := Continuous.tendsto' (by fun_prop) _ _ rfl
  set yf : ℝ → ℝ := fun ε => (Φ.symm (diag ε)).2
  set wf : ℝ → ℝ := fun ε => (Ψ.symm (diag ε)).2
  have hy0 : yf 0 = y := by
    show (Φ.symm (0, 0)).2 = y
    rw [← hΦ0, Φ.left_inv hyΦ]
  have hw0 : wf 0 = w := by
    show (Ψ.symm (0, 0)).2 = w
    rw [← hΨ0, Ψ.left_inv hwΨ]
  -- what holds at each small level
  have hlev : ∀ᶠ ε in 𝓝 (0 : ℝ), diag ε ∈ Φ.target ∧ diag ε ∈ Ψ.target ∧
      ContinuousAt yf ε ∧ ContinuousAt wf ε := by
    filter_upwards [hdiag.eventually (Φ.open_target.mem_nhds h00),
      hdiag.eventually (Ψ.open_target.mem_nhds h00')] with ε h1 h2
    exact ⟨h1, h2, (Φ.continuousAt_symm h1).snd.comp (f := diag) (by fun_prop),
      (Ψ.continuousAt_symm h2).snd.comp (f := diag) (by fun_prop)⟩
  have hsrc : ∀ ε, diag ε ∈ Φ.target → (ε, yf ε) ∈ Φ.source ∧ Φ (ε, yf ε) = (ε, ε) :=
    fun ε hε => by
    have hs := Φ.map_target hε
    have h1 := (hΦ _ hs).2.2.symm.trans (Φ.right_inv hε)
    have : Φ.symm (diag ε) = (ε, yf ε) := Prod.ext (by simpa [diag] using congrArg Prod.fst h1) rfl
    rw [← this]
    exact ⟨hs, Φ.right_inv hε⟩
  have hsrc' : ∀ ε, diag ε ∈ Ψ.target → (ε, wf ε) ∈ Ψ.source ∧ Ψ (ε, wf ε) = (ε, ε) :=
    fun ε hε => by
    have hs := Ψ.map_target hε
    have h1 := (hΨ _ hs).2.2.symm.trans (Ψ.right_inv hε)
    have : Ψ.symm (diag ε) = (ε, wf ε) := Prod.ext (by simpa [diag] using congrArg Prod.fst h1) rfl
    rw [← this]
    exact ⟨hs, Ψ.right_inv hε⟩
  have hq : Tendsto (fun ε => (ε, wf ε)) (𝓝 0) (𝓝 ((0 : ℝ), w)) :=
    tendsto_id.prodMk_nhds (hw0 ▸ hlev.self_of_nhds.2.2.2)
  have hp : Tendsto (fun ε => (ε, yf ε)) (𝓝 0) (𝓝 ((0 : ℝ), y)) :=
    tendsto_id.prodMk_nhds (hy0 ▸ hlev.self_of_nhds.2.2.1)
  have hmeet : ∀ᶠ ε in 𝓝 (0 : ℝ), ContinuousAt yf ε ∧ ContinuousAt wf ε ∧
      a.strip (ε, yf ε) = g.strip (ε, wf ε) ∧
      Tg.radial (a.strip (ε, yf ε)) = ε ∧ Ta.radial (g.strip (ε, wf ε)) = ε := by
    filter_upwards [hlev, hq.eventually hΦg] with ε ⟨h1, h2, h3, h4⟩ h5
    obtain ⟨hs, hv⟩ := hsrc ε h1
    obtain ⟨hs', hv'⟩ := hsrc' ε h2
    have eU : Tg.radial (a.strip (ε, yf ε)) = ε :=
      congrArg Prod.snd ((hΦ _ hs).2.2.symm.trans hv)
    have eX : Ta.radial (g.strip (ε, wf ε)) = ε :=
      congrArg Prod.snd ((hΨ _ hs').2.2.symm.trans hv')
    refine ⟨h3, h4, ?_, eU, eX⟩
    obtain ⟨-, -, -, h6⟩ := h5
    rw [eX] at h6
    rw [← h6, ← hv, Φ.left_inv hs]
  refine ⟨yf, wf, hy0, hw0, hmeet, fun sA sB hsA hsB hA hB hsum => ?_⟩
  -- the box of radii over the neighbourhood
  have hlog : ∀ q ∈ Φ.target, |(Φ.symm q).1| < Real.log 2 := fun q hq =>
    Ta.abs_lt_log (hΦ _ (Φ.map_target hq)).1
  have hRc : ContinuousOn (fun q => a.strip (Φ.symm q)) Φ.target := fun q hq =>
    ((a.contMDiffAt_strip (hlog q hq)).continuousAt.comp
      (Φ.continuousAt_symm hq)).continuousWithinAt
  obtain ⟨ρ, hρ, hρB⟩ := Metric.isOpen_iff.1 (hRc.isOpen_inter_preimage Φ.open_target hW) (0, 0)
    ⟨h00, show a.strip (Φ.symm (0, 0)) ∈ W by rwa [← hΦ0, Φ.left_inv hyΦ]⟩
  have hBt : ball ((0 : ℝ), (0 : ℝ)) ρ ⊆ Φ.target := fun q hq => (hρB hq).1
  have hBW : (fun q => a.strip (Φ.symm q)) '' ball (0, 0) ρ ⊆ W ∩ {x | h x = 0} := by
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨(hρB hq).2, a.map_strip (hlog q (hBt hq))⟩
  -- the slopes at small levels
  have hya : |((0 : ℝ), y).1| < Real.log 2 := by simpa using Real.log_pos one_lt_two
  have hda : Tendsto (fun ε => deriv (fun u => Tg.radial (a.strip (ε, u))) (yf ε)) (𝓝 0)
      (𝓝 (deriv (fun u => Tg.radial (a.strip (0, u))) y)) :=
    ((continuousAt_deriv_radial Tg hya (hΦ _ hyΦ).2.1).tendsto.comp hp :)
  have hdb : Tendsto (fun ε => deriv (fun u => Ta.radial (g.strip (ε, u))) (wf ε)) (𝓝 0)
      (𝓝 (deriv (fun u => Ta.radial (g.strip (0, u))) w)) :=
    ((continuousAt_deriv_radial Ta (p := ((0 : ℝ), w)) (by simpa using Real.log_pos one_lt_two)
      (hΨ _ hwΨ).2.1).tendsto.comp hq :)
  filter_upwards [self_mem_nhdsWithin, hlev.filter_mono nhdsWithin_le_nhds,
    hmeet.filter_mono nhdsWithin_le_nhds,
    (hdiag.eventually (ball_mem_nhds _ hρ)).filter_mono nhdsWithin_le_nhds,
    (hq.eventually hΦg.eventually_nhds).filter_mono nhdsWithin_le_nhds,
    ((hda.mul hsA).eventually_lt_const hA).filter_mono nhdsWithin_le_nhds,
    ((hdb.mul hsB).eventually_const_lt hB).filter_mono nhdsWithin_le_nhds,
    (((hdb.mul hsB).add (hda.mul hsA)).eventually_const_lt hsum).filter_mono nhdsWithin_le_nhds]
    with ε (hε : 0 < ε) ⟨h1, h2, _, _⟩ ⟨_, _, _, _, hX⟩ hεB hev eA eB esum
  obtain ⟨hs, hv⟩ := hsrc ε h1
  have hwΦ : ∀ᶠ u in 𝓝 (wf ε),
      a.strip (Φ.symm (Ta.radial (g.strip (ε, u)), ε)) = g.strip (ε, u) :=
    ((Continuous.prodMk_right ε).tendsto (wf ε)).eventually hev |>.mono fun u hu => hu.2.2.2
  filter_upwards [Ta.exists_corner Tg hΦ hΦs isOpen_ball (convex_ball _ _) hBt hε hs hv hεB
    hev.self_of_nhds.2.1 hX hev.self_of_nhds.1 hwΦ eA eB esum]
    with η ⟨C, K, c1, c2, c3, c4, c5, c6, k1, k2, k3, k4⟩
  exact ⟨C, K, c1, c2, c3, fun t ht => ⟨(c4 t ht).1, (c4 t ht).2.1, (c4 t ht).2.2.1,
    (c4 t ht).2.2.2.1, hBW (c4 t ht).2.2.2.2⟩, c5, c6, k1, k2.mono_right hBW, k3, k4⟩

end WaldhausenSphere.Band.Tube
