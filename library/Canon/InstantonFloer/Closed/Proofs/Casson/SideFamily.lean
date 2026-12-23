/-
The flat connections of a side with given values on its free generators.
-/
import Canon.InstantonFloer.Closed.Proofs.Casson.CollarHeights
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.CutFamily
import Canon.Lemmas.FiniteGauge.HolonomyCount

/-!
# The flat connections of a side

The cut maps of a side give connections on the manifold, smooth in parameters, which are flat
about the side, vanish where all cut maps are `1` and have holonomy a given product on each free
generator.

* `FarTopology.InstantonClosed.Casson.exists_sideFamily`: the connections.
-/

noncomputable section

open Set Filter Topology InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion

namespace FarTopology.InstantonClosed.Casson

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  (e : OrientedFrame o) {g : ℕ} [NeZero g]

/-- **The flat connections of a side**: with values `a i t * exp X i` on the free generators, flat
on `O`, zero where all the cut maps are `1`, and zero for `t = 1`, `X = 0`. -/
theorem exists_sideFamily {H L : Set M} {x₀ : H}
    {free : FreeGroup (Fin g) ≃* FundamentalGroup H x₀} {f : Fin g → M → ℂ}
    (hf : IsCutSystem H L x₀ free f) (hL : IsOpen L) {O K : Set M} (hO : IsOpen O)
    (hK : IsClosed K) (hHO : H ⊆ O) (hOK : O ⊆ K) (hKL : K ⊆ L) {a : Fin g → ℝ → ℍ[ℝ]}
    (ha : ∀ i, ContDiff ℝ ∞ (a i)) (hn : ∀ i t, ‖a i t‖ = 1) (h1 : ∀ i, a i 1 = 1) :
    ∃ A : ℝ × (Fin g → ℍ[ℝ]) → Form M, (∀ w, IsConnection (A w)) ∧
      (∀ c, ContMDiff (𝓘(ℝ, ℝ × (Fin g → ℍ[ℝ])).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
        fun p : (ℝ × (Fin g → ℍ[ℝ])) × M => A p.1 c p.2) ∧
      (∀ w, ∀ x ∈ O, ∀ c, starCurvature e (A w) c x = 0) ∧
      (∀ w, ∀ x ∈ L, (∀ i, f i =ᶠ[𝓝 x] fun _ => 1) → ∀ c, A w c x = 0) ∧
      A (1, 0) = 0 ∧
      ∀ w (τ : PathTransport H (unitary ℍ[ℝ])), IsFlatTransport e (A w) Subtype.val τ → ∀ i,
        (τ.holonomyHom x₀ (free (FreeGroup.of i)) : ℍ[ℝ]) =
          a i w.1 * NormedSpace.exp (w.2 i).im := by
  choose u hu hun hu0 hu1 hu10 using fun i => exists_cutPath (ha i) (hn i) (h1 i)
  set v : Fin g → (ℝ × (Fin g → ℍ[ℝ])) × ℝ → ℍ[ℝ] := fun i p =>
    star (u i ((p.1.1, p.1.2 i), p.2))
  have hv : ∀ i, ContDiff ℝ ∞ (v i) := fun i =>
    contDiff_star_quaternion.comp ((hu i).comp ((contDiff_fst.fst.prodMk
      (((contDiff_apply ℝ ℍ[ℝ] i).comp contDiff_fst.snd))).prodMk contDiff_snd))
  have hvn : ∀ i w σ, ‖v i (w, σ)‖ = 1 := fun i w σ => by simp [v, hun]
  choose U hU hUn hUI hUs using fun i => exists_cutExtension (hv i) (hvn i)
    (fun w σ hσ => by simp [v, hu0 i _ σ hσ])
    (fun w σ hσ => by simp [v, hu1 i _ _ σ hσ, hu1 i _ _ (1 : ℝ) (by norm_num)])
  obtain ⟨B, hBs, hB⟩ := exists_cutFamily e hL hf.contMDiffOn hf.norm_eq_one hf.disjoint hU hUn
    hUs fun i w => hvn i w 1
  obtain ⟨χ, hχ, hχ1, hχs⟩ := exists_cutOff hK hL hKL
  set A : ℝ × (Fin g → ℍ[ℝ]) → Form M := fun w c x => χ x • B w c x
  have hsm : ∀ c, ContMDiff (𝓘(ℝ, ℝ × (Fin g → ℍ[ℝ])).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun p : (ℝ × (Fin g → ℍ[ℝ])) × M => A p.1 c p.2 := fun c => by
    rintro ⟨w, x⟩
    by_cases hx : x ∈ L
    · exact (hχ.contMDiffAt.comp (w, x) contMDiffAt_snd).smul
        ((hBs c).contMDiffAt ((isOpen_univ.prod hL).mem_nhds ⟨trivial, hx⟩))
    · refine (contMDiffAt_const (c := (0 : ℍ[ℝ]))).congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_snd.preimage_mem_nhds (x := (w, x))
        ((isClosed_tsupport χ).isOpen_compl.mem_nhds fun h => hx (hχs h))] with p hp
      simp [A, image_eq_zero_of_notMem_tsupport hp]
  have hχO : ∀ x ∈ O, χ x = 1 := fun x hx => hχ1.self_of_nhdsSet x (hOK hx)
  have hAB : ∀ w, ∀ x ∈ O, ∀ c, A w c =ᶠ[𝓝 x] B w c := fun w x hx c => by
    filter_upwards [hO.mem_nhds hx] with y hy
    simp [A, hχO y hy]
  have hAc : ∀ w, IsConnection (A w) := fun w c =>
    ⟨(hsm c).comp (contMDiff_const.prodMk contMDiff_id), fun x => by
      by_cases hx : x ∈ L
      · simp [A, (hB w).1 x hx c]
      · simp [A, image_eq_zero_of_notMem_tsupport fun h => hx (hχs h)]⟩
  refine ⟨A, hAc, hsm, fun w x hx c => ?_, fun w x hx hfx c => ?_, ?_, fun w τ hτ i => ?_⟩
  · rw [starCurvature_congr_germ e (hAB w x hx) c]
    exact (hB w).2.1 x (hKL (hOK hx)) c
  · simp [A, (hB w).2.2.eq_zero hx hfx c]
  · funext c x
    by_cases hx : x ∈ L
    · obtain ⟨V, i, θ, hV, hxV, -, -, -, hAe⟩ := (hB (1, 0)).2.2 x hx
      have hone : ∀ σ, U i ((1, 0), σ) = 1 := fun σ => by
        have hf0 : Int.fract σ ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg σ, (Int.fract_lt_one σ).le⟩
        have h := hUs i (1, 0) (Int.fract σ) ⌊σ⌋
        rw [Int.fract_add_floor] at h
        rw [h, hUI i _ _ hf0]
        simp [v, hu10]
      show χ x • B (1, 0) c x = 0
      rw [hAe x hxV c]
      simp [gaugeTransform, hone, OrientedFrame.deriv, Manifold.frameDeriv_fun_const]
    · simp [A, image_eq_zero_of_notMem_tsupport fun h => hx (hχs h)]
  · obtain ⟨p, θ, hp, hθ0, hθ1, hθi, hθj⟩ := hf.exists_loop i
    have h := toFun_eq_of_cutGauge (fun j => (hU j).comp (contDiff_const.prodMk contDiff_id))
      (fun j σ => hUn j w σ) (fun j σ n => hUs j w σ n) (hB w).2.2 continuous_subtype_val
      (fun x => hKL (hOK (hHO x.2)))
      (fun x => by
        have hx := hAB w x (hHO x.2)
        filter_upwards [hx 0, hx 1, hx 2] with y h0 h1 h2
        intro c
        fin_cases c <;> assumption)
      hτ p (i := i) (θ := θ) fun s => ⟨by
        rw [hθi s, Circle.coe_exp]
        push_cast
        rfl, fun l hl => hθj l hl s⟩
    rw [← hp, τ.holonomyHom_mk]
    show star ((τ.toFun p : ℍ[ℝ])) = _
    rw [h, hθ0, hθ1]
    simp [hUI i w 0 (by norm_num), hUI i w 1 (by norm_num), v,
      hu0 i _ 0 (by norm_num), hu1 i _ _ 1 (by norm_num)]

end FarTopology.InstantonClosed.Casson
