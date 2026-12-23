/-
The variations of a model disc up to the edges of the strip.
-/
import Canon.Lemmas.FloerAnalysis.NICE.RegularModelInterior
import Canon.Lemmas.FloerAnalysis.TR.SectionSpace.Decay

/-!
# The variations of a model disc up to the edges

Near a point of an edge the disc has smooth slots.  Moved in their charts by the rates times
their velocities along the time, they give a family with the derivative of the variations inside
the strip, smooth up to the edge, whose real vectors at the edge are velocities of curves in the
tori.

## Main results

* `FloerAnalysis.NICE.IsModelVariation.exists_edge`: the family near a point of an edge.
-/

open Set Metric Filter Topology Complex
open SymmetricProductSpace (mk_eq_mk_iff)
open HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis

namespace NICE

namespace IsModelVariation

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d n : ℕ} {C : DiscChart S} {I : Finset (Fin d)} {c : Fin d → S} {e : ℂ → Fin n → ℂ}
  {de : ℂ → (Fin d → ℂ) →L[ℂ] (Fin n → ℂ)} {Λ : ℂ → ℂ → (Fin d → ℂ) →L[ℂ] ℂ} {θ : Fin d → ℝ}
  {τ : Fin d → ℂ} {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
  {W : ℂ → (Fin d → ℂ) → SymmetricProductSpace S d} {a b : Fin d → Set S}
  {perm : Equiv.Perm (Fin d)}

open Classical in
/-- **The family near an edge.** Suppose that on the edges the moving points are on their curves
and that the constant points have curves in theirs with the velocities of the variations.  Then
near each point of an edge the variations extend up to the edge, and real vectors there are
velocities in the tori. -/
theorem exists_edge (h : IsModelVariation C I c e de Λ θ τ u W)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ (stripForm u) strip)
    (hedge : ∀ ζ : ℂ, ζ.re = 0 ∨ ζ.re = 1 → ∃ r : Fin d → ℂ, InjOn r I ∧
      (SymmetricProductSpace.monicPolynomial (e ζ)).roots = I.val.map r ∧
      ∀ k ∈ I, ∀ᶠ p in 𝓝 (ζ, r k),
        p.2 ∈ (SymmetricProductSpace.monicPolynomial (e p.1)).roots → ‖p.2‖ ≤ 1 →
          (p.1.re = 0 → C.param p.2 ∈ b (perm k)) ∧ (p.1.re = 1 → C.param p.2 ∈ a k))
    (htan : ∀ k ∉ I, ∀ s : ℝ,
      (∃ γ : ℝ → S, γ 0 = c k ∧ (∀ ε, γ ε ∈ b (perm k)) ∧
        MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) γ 0 ∧
        HasDerivAt (fun ε => chartAt ℂ (c k) (γ ε)) ((s : ℂ) * τ k) 0) ∧
      ∃ γ : ℝ → S, γ 0 = c k ∧ (∀ ε, γ ε ∈ a k) ∧ MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) γ 0 ∧
        HasDerivAt (fun ε => chartAt ℂ (c k) (γ ε))
          ((s : ℂ) * (cexp (Complex.I * θ k) * τ k)) 0)
    {q : ℝ × ℝ} (hq : q ∈ strip) (hq' : q ∉ openStrip) :
    ∃ N ∈ 𝓝[strip] q, ∃ r > 0, ∃ Q : ℝ × ℝ → (Fin d → ℂ) → SymmetricProductSpace S d,
      ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞ (fun x => Q x.1 x.2)
        (N ×ˢ ball 0 r) ∧
      (∀ q' ∈ N, Q q' 0 = stripForm u q') ∧
      (∀ q' ∈ N ∩ openStrip,
        (GLUB.flatDeriv (Q q') 0 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) =
          GLUB.flatDeriv (W (planePoint q')) 0) ∧
      ∀ v ∈ realVectors d, ∃ γ : ℝ → SymmetricProductSpace S d,
        MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℂ) γ 0 ∧ γ 0 = stripForm u q ∧
        (∀ᶠ ε in 𝓝 0, (q.1 = 0 → γ ε ∈ torus b) ∧ (q.1 = 1 → γ ε ∈ torus a)) ∧
        (GLUB.flatDeriv γ 0 1 : Fin d → ℂ) = GLUB.flatDeriv (Q q) 0 v := by
  have hq1 : q.1 = 0 ∨ q.1 = 1 := by
    by_contra hne
    push Not at hne
    exact hq' ⟨⟨lt_of_le_of_ne hq.1.1 (Ne.symm hne.1), lt_of_le_of_ne hq.1.2 hne.2⟩, trivial⟩
  have hre : ∀ q' : ℝ × ℝ, (planePoint q').re = q'.1 := fun q' => by simp [planePoint]
  have hplane : ContDiff ℝ ∞ planePoint := by
    have : (planePoint : ℝ × ℝ → ℂ) = Complex.equivRealProdCLM.symm := funext fun q' =>
      (Complex.equivRealProdCLM_symm_apply q').symm
    exact this ▸ Complex.equivRealProdCLM.symm.contDiff
  set ζ₀ := planePoint q with hζ₀
  have hζc : ζ₀.re ∈ Icc (0 : ℝ) 1 := (hre q).symm ▸ hq.1
  obtain ⟨r, hri, hroots, hev⟩ := hedge ζ₀ (by rw [hre]; exact hq1)
  have hrI : ∀ k ∈ I, r k ∈ (SymmetricProductSpace.monicPolynomial (e ζ₀)).roots := fun k hk =>
    hroots ▸ Multiset.mem_map_of_mem r hk
  have hr1 : ∀ k ∈ I, ‖r k‖ ≤ 1 := fun k hk => h.family.norm_le ζ₀ hζc _ (hrI k hk)
  obtain ⟨hinj, Ω, σ, hσ⟩ := exists_isSlotSection (C := C) hr1 hri h.injOn h.notMem
  set p₀ := I.piecewise (C.param ∘ r) c with hp
  have hp₀ : ∀ k ∉ I, p₀ k = c k := fun k hk => Finset.piecewise_eq_of_notMem _ _ _ hk
  have hpI : ∀ k ∈ I, p₀ k = C.param (r k) := fun k hk => Finset.piecewise_eq_of_mem _ _ _ hk
  have hX : stripForm u q = SymmetricProductSpace.mk p₀ := SymmetricProductSpace.ext (by
    rw [h.points_disc q hq, hroots, points_mk_split p₀ I, Multiset.map_map,
      Multiset.map_congr rfl fun k hk => (hpI k hk).trans rfl,
      Multiset.map_congr rfl fun k hk => hp₀ k (Finset.mem_compl.1 hk)]
    rfl)
  -- the branches of the roots
  have hslope : ∀ k ∈ I, slopeValue (e ζ₀) (r k) ≠ 0 := fun k hk => slopeValue_ne_zero (hrI k hk)
    (hroots ▸ I.nodup.map_on fun _ hx _ hy => hri hx hy)
  have hbr : ∀ k, ∃ ρ : (Fin n → ℂ) → ℂ, k ∈ I → ρ (e ζ₀) = r k ∧ AnalyticAt ℂ ρ (e ζ₀) ∧
      ∀ᶠ p in 𝓝 (e ζ₀, r k), p.2 ∈ (SymmetricProductSpace.monicPolynomial p.1).roots →
        p.2 = ρ p.1 := fun k => by
    by_cases hk : k ∈ I
    · obtain ⟨ρ, hρ⟩ := exists_root_branch (hrI k hk) (hslope k hk)
      exact ⟨ρ, fun _ => hρ⟩
    · exact ⟨fun _ => 0, fun h' => absurd h' hk⟩
  choose ρ hρ using hbr
  have hrate : ∀ k ∈ I, ∀ᶠ η in 𝓝 ζ₀, AnalyticAt ℂ (fun η => Λ η (ρ k (e η))) η := fun k hk => by
    obtain ⟨h1, h2, -⟩ := hρ k hk
    have h3 : AnalyticAt ℂ (fun η => (η, ρ k (e η))) ζ₀ :=
      analyticAt_id.prod (h2.comp (h.family.analyticAt ζ₀ hζc))
    exact (AnalyticAt.comp (g := fun p : ℂ × ℂ => Λ p.1 p.2)
      (h1.symm ▸ h.family.analyticAt_rate ζ₀ hζc _ (hrI k hk)) h3).eventually_analyticAt
  -- the slots of the disc near the point
  set g : ℝ × ℝ → Fin d → S := fun q' => σ (stripForm u q') with hg
  have hgq : g q = p₀ := by rw [hg]; simp only [hX, hσ.apply_mk]
  have hmemΩ : ∀ᶠ q' in 𝓝[strip] q, stripForm u q' ∈ Ω :=
    (hu.continuousOn q hq).preimage_mem_nhdsWithin (hσ.isOpen.mem_nhds (hX ▸ hσ.mem))
  have hslots : ∀ q' ∈ strip, stripForm u q' ∈ Ω → (∀ k ∉ I, g q' k = c k) ∧ ∀ k ∈ I,
      C.coord (g q' k) ∈ (SymmetricProductSpace.monicPolynomial (e (planePoint q'))).roots ∧
      ‖C.coord (g q' k)‖ ≤ 1 ∧ g q' k = C.param (C.coord (g q' k)) := by
    intro q' hs hΩ
    have hle := h.family.norm_le (planePoint q') ((hre q').symm ▸ hs.1)
    obtain ⟨-, hc, hm⟩ := hσ.apply_eq hΩ hle (h.points_disc q' hs)
    refine ⟨hc, fun k hk => ?_⟩
    obtain ⟨m, hm, hmk⟩ := hm k hk
    rw [show g q' k = C.param m from hmk, C.coord_param m (mem_closedBall_zero_iff.2 (hle m hm))]
    exact ⟨hm, hle m hm, rfl⟩
  have hcont : ∀ k ∈ I, Tendsto (fun q' => (planePoint q', C.coord (g q' k))) (𝓝[strip] q)
      (𝓝 (ζ₀, r k)) := by
    intro k hk
    refine (hplane.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).prodMk_nhds ?_
    have h1 : Tendsto (fun q' => g q' k) (𝓝[strip] q) (𝓝[C.param '' closedBall 0 1] p₀ k) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h2 := ((hσ.smooth k).continuousOn.continuousAt (hσ.isOpen.mem_nhds hσ.mem)).tendsto
        rw [hσ.apply_mk, ← hX] at h2
        exact h2.comp (hu.continuousOn q hq)
      · filter_upwards [hmemΩ, self_mem_nhdsWithin] with q' hΩ hs
        obtain ⟨-, hle, he⟩ := (hslots q' hs hΩ).2 k hk
        exact ⟨_, mem_closedBall_zero_iff.2 hle, he.symm⟩
    have h3 := (C.continuousOn_coord (p₀ k) ⟨r k, mem_closedBall_zero_iff.2 (hr1 k hk),
      (hpI k hk).symm⟩).tendsto.comp h1
    rwa [hpI k hk, C.coord_param _ (mem_closedBall_zero_iff.2 (hr1 k hk))] at h3
  have hgood : ∀ᶠ q' in 𝓝[strip] q, stripForm u q' ∈ Ω ∧ ∀ k ∈ I,
      AnalyticAt ℂ (fun η => Λ η (ρ k (e η))) (planePoint q') ∧
      C.coord (g q' k) = ρ k (e (planePoint q')) ∧
      (q'.1 = 0 → g q' k ∈ b (perm k)) ∧ (q'.1 = 1 → g q' k ∈ a k) := by
    refine hmemΩ.and ?_
    rw [eventually_all_finset]
    intro k hk
    have h1 : Tendsto (fun q' => (e (planePoint q'), C.coord (g q' k))) (𝓝[strip] q)
        (𝓝 (e ζ₀, r k)) :=
      ((h.family.analyticAt ζ₀ hζc).continuousAt.tendsto.comp
        (hcont k hk).fst_nhds).prodMk_nhds (hcont k hk).snd_nhds
    filter_upwards [hmemΩ, self_mem_nhdsWithin, h1.eventually (hρ k hk).2.2,
      (hcont k hk).eventually (hev k hk),
      (hplane.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
        (hrate k hk)] with q' hΩ hs hρ' hside han
    obtain ⟨hm, hle, he⟩ := (hslots q' hs hΩ).2 k hk
    refine ⟨han, hρ' hm, ?_⟩
    rw [he]
    simpa [hre] using hside hm hle
  obtain ⟨U, hqU, hUo, hU⟩ : ∃ U : Set (ℝ × ℝ), q ∈ U ∧ IsOpen U ∧ ∀ q' ∈ strip ∩ U,
      stripForm u q' ∈ Ω ∧ ∀ k ∈ I,
        AnalyticAt ℂ (fun η => Λ η (ρ k (e η))) (planePoint q') ∧
        C.coord (g q' k) = ρ k (e (planePoint q')) ∧
        (q'.1 = 0 → g q' k ∈ b (perm k)) ∧ (q'.1 = 1 → g q' k ∈ a k) := by
    obtain ⟨U, hUo, hqU, hU⟩ := mem_nhdsWithin.1 hgood
    exact ⟨U, hqU, hUo, fun q' hq' => hU ⟨hq'.2, hq'.1⟩⟩
  set A := strip ∩ U with hAdef
  have hA : UniqueDiffOn ℝ A := TR.uniqueDiffOn_strip.inter hUo
  have hqA : q ∈ A := ⟨hq, hqU⟩
  have hgsm : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ (fun q' => g q' k) A := fun k =>
    (hσ.smooth k).comp (hu.mono inter_subset_left) fun q' hq' => (hU q' hq').1
  set G : Fin d → ℝ × ℝ → ℂ := fun k q' => chartAt ℂ (p₀ k) (g q' k) with hGdef
  have hG : ∀ k, ContDiffOn ℝ ∞ (G k) A := fun k => contMDiffOn_iff_contDiffOn.1
    (contMDiffOn_chart.comp (hgsm k) fun q' hq' => hσ.mem_source _ (hU q' hq').1 k)
  set D : Fin d → ℝ × ℝ → ℂ := fun k q' => fderivWithin ℝ (G k) A q' (0, 1) with hDdef
  have hD : ∀ k, ContDiffOn ℝ ∞ (D k) A := fun k =>
    ((hG k).fderivWithin hA (by simp)).clm_apply contDiffOn_const
  set vel : Fin d → ℝ × ℝ → (Fin d → ℂ) →L[ℂ] ℂ := fun k q' =>
    if k ∈ I then D k q' • Λ (planePoint q') (ρ k (e (planePoint q')))
    else (cexp (Complex.I * θ k * planePoint q') * τ k) • ContinuousLinearMap.proj k with hvel
  set F : Fin d → (ℝ × ℝ) × (Fin d → ℂ) → ℂ := fun k x => G k x.1 + vel k x.1 x.2 with hFdef
  have hω : ∀ k, ContDiffOn ℝ ∞ (fun x : (ℝ × ℝ) × (Fin d → ℂ) => vel k x.1 x.2) (A ×ˢ univ) := by
    intro k x hx
    have hP : ContDiffWithinAt ℝ ∞ (fun y : (ℝ × ℝ) × (Fin d → ℂ) => (planePoint y.1, y.2))
        (A ×ˢ univ) x := ((hplane.comp contDiff_fst).prodMk contDiff_snd).contDiffWithinAt
    by_cases hk : k ∈ I
    · have h1 : ContDiffWithinAt ℝ ∞
          (fun y : (ℝ × ℝ) × (Fin d → ℂ) => Λ (planePoint y.1) (ρ k (e (planePoint y.1))) y.2)
          (A ×ˢ univ) x := by
        have h2 : ContDiffAt ℂ ω (fun y : ℂ × (Fin d → ℂ) => Λ y.1 (ρ k (e y.1)) y.2)
            (planePoint x.1, x.2) :=
          (ContDiffAt.comp (g := fun η => Λ η (ρ k (e η))) (planePoint x.1, x.2)
            (((hU x.1 hx.1).2 k hk).1.contDiffAt) contDiffAt_fst).clm_apply contDiffAt_snd
        exact ((h2.restrict_scalars ℝ).of_le le_top).comp_contDiffWithinAt x hP
      exact (((hD k).comp contDiffOn_fst fun y hy => hy.1) x hx |>.mul h1).congr
        (fun y _ => by simp [hvel, hk]) (by simp [hvel, hk])
    · have h2 : ContDiff ℝ ∞
          (fun y : ℂ × (Fin d → ℂ) => cexp (Complex.I * θ k * y.1) * τ k * y.2 k) :=
        (((contDiff_const.mul contDiff_fst).cexp.mul contDiff_const).mul
          ((contDiff_apply ℂ ℂ k).comp contDiff_snd)).restrict_scalars ℝ
      exact (h2.contDiffAt.comp_contDiffWithinAt x hP).congr
        (fun y _ => by simp [hvel, hk]) (by simp [hvel, hk])
  have hF : ∀ k, ContDiffOn ℝ ∞ (F k) (A ×ˢ univ) := fun k =>
    ((hG k).comp contDiffOn_fst fun y hy => hy.1).add (hω k)
  have hF0 : ∀ k q', F k (q', 0) = G k q' := fun k q' => by simp [hFdef]
  have hFt : ∀ k, ∀ᶠ x in 𝓝[A ×ˢ univ] (q, 0), F k x ∈ (chartAt ℂ (p₀ k)).target := fun k =>
    ((hF k).continuousOn (q, 0) ⟨hqA, trivial⟩).preimage_mem_nhdsWithin
      ((chartAt ℂ (p₀ k)).open_target.mem_nhds (by
        rw [hF0]
        exact (chartAt ℂ (p₀ k)).map_source (hσ.mem_source _ (hU q hqA).1 k)))
  obtain ⟨O, hOo, hqO, hO⟩ := mem_nhdsWithin.1 (eventually_all.2 hFt)
  obtain ⟨δ, hδ, hδO⟩ := Metric.isOpen_iff.1 hOo (q, 0) hqO
  set N := A ∩ ball q δ with hN
  have hNt : ∀ x ∈ N ×ˢ ball (0 : Fin d → ℂ) δ, ∀ k, F k x ∈ (chartAt ℂ (p₀ k)).target :=
    fun x hx => hO ⟨hδO (by rw [← ball_prod_same]; exact ⟨hx.1.2, hx.2⟩), hx.1.1, trivial⟩
  set qs : ℝ × ℝ → (Fin d → ℂ) → Fin d → S := fun q' z k =>
    (chartAt ℂ (p₀ k)).symm (F k (q', z)) with hqs
  have hqs0 : ∀ q' ∈ A, qs q' 0 = g q' := fun q' hq' => funext fun k => by
    rw [hqs]
    simp only [hF0]
    exact (chartAt ℂ (p₀ k)).left_inv (hσ.mem_source _ (hU q' hq').1 k)
  have hqsd : ∀ q' ∈ N, ∀ k,
      MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) (fun z => qs q' z k) 0 ∧
      ∀ v, fderiv ℝ (fun z => chartAt ℂ (p₀ k) (qs q' z k)) 0 v = vel k q' v := by
    intro q' hq' k
    have hc : Continuous fun z : Fin d → ℂ => F k (q', z) := by
      simp only [hFdef]; fun_prop
    have hev : (fun z => chartAt ℂ (p₀ k) (qs q' z k)) =ᶠ[𝓝 0]
        fun z => G k q' + vel k q' z := by
      filter_upwards [hc.continuousAt.preimage_mem_nhds ((chartAt ℂ (p₀ k)).open_target.mem_nhds
        (hNt (q', 0) ⟨hq', mem_ball_self hδ⟩ k))] with z hz
      exact (chartAt ℂ (p₀ k)).right_inv hz
    have hd : HasFDerivAt (fun z => G k q' + vel k q' z) ((vel k q').restrictScalars ℝ) 0 :=
      ((vel k q').restrictScalars ℝ).hasFDerivAt.const_add _
    refine ⟨?_, fun v => by rw [hev.fderiv_eq, hd.fderiv]; rfl⟩
    exact (((contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (n := ∞)).contMDiffAt
      ((chartAt ℂ (p₀ k)).open_target.mem_nhds
        (hNt (q', 0) ⟨hq', mem_ball_self hδ⟩ k))).mdifferentiableAt (by simp)).comp 0
      (mdifferentiableAt_iff_differentiableAt.2 hd.differentiableAt)
  refine ⟨N, inter_mem (mem_nhdsWithin.2 ⟨U, hUo, hqU, fun x hx => ⟨hx.2, hx.1⟩⟩)
    (nhdsWithin_le_nhds (ball_mem_nhds q hδ)), δ, hδ,
    fun q' z => SymmetricProductSpace.mk (qs q' z), ?_, ?_, ?_, ?_⟩
  · intro x hx
    refine contMDiffWithinAt_mk fun k => ?_
    exact ((contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (n := ∞)).comp
      (((hF k).mono (prod_mono inter_subset_left (subset_univ _))).contMDiffOn)
      fun y hy => hNt y hy k) x hx
  · intro q' hq'
    show SymmetricProductSpace.mk (qs q' 0) = _
    rw [hqs0 q' hq'.1]
    exact hσ.mk_apply _ (hU q' hq'.1).1
  · rintro q' ⟨hq', hqo⟩
    obtain ⟨hΩ, hI⟩ := hU q' hq'.1
    obtain ⟨hW, hslot⟩ := h.fderiv_slot hu hσ hp₀ hqo hΩ
    have hev : W (planePoint q') =ᶠ[𝓝 0]
        fun z => SymmetricProductSpace.mk (σ (W (planePoint q') z)) :=
      hW.mono fun z hz => (hσ.mk_apply _ hz).symm
    refine ContinuousLinearMap.ext fun v => ?_
    have heq : (GLUB.flatDeriv (W (planePoint q')) 0 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) =
        GLUB.flatDeriv (fun z => SymmetricProductSpace.mk (σ (W (planePoint q') z))) 0 :=
      hev.mfderiv_eq
    rw [heq]
    refine flatDeriv_mk_apply_eq (fun k => (hqsd q' hq' k).1) (fun k => (hslot k).1)
      (by rw [hqs0 q' hq'.1, h.apply_zero hq'.1.1]) fun k => ?_
    refine ⟨chartAt ℂ (p₀ k), IsManifold.chart_mem_maximalAtlas _,
      (congrFun (hqs0 q' hq'.1) k).symm ▸ hσ.mem_source _ hΩ k, ?_⟩
    rw [(hqsd q' hq' k).2, (hslot k).2]
    have hAn : A ∈ 𝓝 q' := inter_mem (mem_of_superset (isOpen_openStrip.mem_nhds hqo)
      fun p hp => ⟨Ioo_subset_Icc_self hp.1, trivial⟩) (hUo.mem_nhds hq'.1.2)
    by_cases hk : k ∈ I
    · rw [if_pos hk, show σ (stripForm u q') k = g q' k from rfl, (hI k hk).2.1]
      simp [hvel, hDdef, hGdef, hk, fderivWithin_of_mem_nhds hAn, hg]
    · simp [hvel, hk, mul_comm]
  · intro v hv
    have hqN : q ∈ N := ⟨hqA, mem_ball_self hδ⟩
    -- the line along the edge
    have key : ∀ k, ∃ γ : ℝ → S, γ 0 = p₀ k ∧ MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) γ 0 ∧
        HasDerivAt (fun ε => chartAt ℂ (p₀ k) (γ ε)) (vel k q v) 0 ∧
        ∀ᶠ ε in 𝓝 0, (q.1 = 0 → γ ε ∈ b (perm k)) ∧ (q.1 = 1 → γ ε ∈ a k) := by
      intro k
      by_cases hk : k ∈ I
      · set s := (Λ ζ₀ (r k) v).re with hs
        have hsv : Λ ζ₀ (r k) v = s :=
          Complex.ext (by simp [hs]) (by
            simp [h.family.rate_real ζ₀ (by rw [hre]; exact hq1) _ (hrI k hk) v hv])
        set ℓ : ℝ → ℝ × ℝ := fun ε => (q.1, q.2 + s * ε) with hℓ
        have hℓd : HasDerivAt ℓ (0, s) 0 := (hasDerivAt_const _ _).prodMk
          (by simpa using ((hasDerivAt_id (0 : ℝ)).const_mul s).const_add q.2)
        have hℓ0 : ℓ 0 = q := by simp [hℓ]
        have hℓA : ∀ᶠ ε in 𝓝 0, ℓ ε ∈ A := by
          filter_upwards [(by fun_prop : Continuous ℓ).continuousAt.preimage_mem_nhds
            (hUo.mem_nhds (hℓ0.symm ▸ hqU))] with ε hε using ⟨⟨hq.1, trivial⟩, hε⟩
        refine ⟨fun ε => g (ℓ ε) k, by show g (ℓ 0) k = _; rw [hℓ0, hgq], ?_, ?_, ?_⟩
        · have h1 : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun ε => g (ℓ ε) k) (ℓ ⁻¹' A) 0 :=
            MDifferentiableWithinAt.comp 0 (((hgsm k) (ℓ 0) (hℓ0.symm ▸ hqA)
              ).mdifferentiableWithinAt (by simp))
              (mdifferentiableAt_iff_differentiableAt.2
                hℓd.differentiableAt).mdifferentiableWithinAt fun ε hε => hε
          exact h1.mdifferentiableAt hℓA
        · have h1 : HasFDerivWithinAt (G k) (fderivWithin ℝ (G k) A (ℓ 0)) A (ℓ 0) :=
            (((hG k) (ℓ 0) (hℓ0.symm ▸ hqA)).differentiableWithinAt (by simp)).hasFDerivWithinAt
          have h2 := h1.comp_hasDerivWithinAt (0 : ℝ) (hℓd.hasDerivWithinAt (s := ℓ ⁻¹' A))
            fun ε hε => hε
          refine (h2.hasDerivAt hℓA).congr_deriv ?_
          rw [hℓ0, show ((0 : ℝ), s) = s • ((0 : ℝ), (1 : ℝ)) by simp, map_smul]
          simp [hvel, hk, hDdef, (hρ k hk).1, ← hζ₀, hsv, mul_comm]
        · filter_upwards [hℓA] with ε hε
          exact ((hU _ hε).2 k hk).2.2
      · obtain hq0 | hq0 := hq1
        · obtain ⟨γ, h0, hmem, hd, hder⟩ := (htan k hk ((v k).re * Real.exp (-(θ k * q.2)))).1
          refine ⟨γ, by rw [h0, hp₀ k hk], hd, ?_, Eventually.of_forall fun ε =>
            ⟨fun _ => hmem ε, fun h1 => absurd (hq0 ▸ h1) zero_ne_one⟩⟩
          rw [hp₀ k hk]
          refine hder.congr_deriv ?_
          have hv' : v k = ((v k).re : ℂ) := Complex.ext (by simp) (by simp [hv k])
          have hpt : Complex.I * θ k * planePoint q = ((-(θ k * q.2) : ℝ) : ℂ) := by
            simp [planePoint, hq0]; linear_combination (θ k : ℂ) * q.2 * Complex.I_sq
          simp only [hvel, if_neg hk]
          rw [smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, hpt,
            ← Complex.ofReal_exp, hv']
          push_cast
          simp only [Complex.ofReal_re]
          ring
        · obtain ⟨γ, h0, hmem, hd, hder⟩ := (htan k hk ((v k).re * Real.exp (-(θ k * q.2)))).2
          refine ⟨γ, by rw [h0, hp₀ k hk], hd, ?_, Eventually.of_forall fun ε =>
            ⟨fun h1 => absurd (h1.symm.trans hq0) zero_ne_one, fun _ => hmem ε⟩⟩
          rw [hp₀ k hk]
          refine hder.congr_deriv ?_
          have hv' : v k = ((v k).re : ℂ) := Complex.ext (by simp) (by simp [hv k])
          have hpt : Complex.I * θ k * planePoint q =
              ((-(θ k * q.2) : ℝ) : ℂ) + Complex.I * θ k := by
            simp [planePoint, hq0]; linear_combination (θ k : ℂ) * q.2 * Complex.I_sq
          simp only [hvel, if_neg hk]
          rw [smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, hpt, Complex.exp_add,
            ← Complex.ofReal_exp, hv']
          push_cast
          simp only [Complex.ofReal_re]
          ring
    choose γ hγ0 hγd hγv hγm using key
    refine ⟨fun ε => SymmetricProductSpace.mk fun k => γ k ε, mdifferentiableAt_mk hγd, ?_, ?_, ?_⟩
    · rw [hX]
      exact congrArg _ (funext hγ0)
    · filter_upwards [eventually_all.2 hγm] with ε hε
      refine ⟨fun h0 => ⟨(fun k => γ k ε) ∘ perm.symm, fun k => ?_,
        ((mk_eq_mk_iff _ _).2 ⟨perm.symm, rfl⟩).symm⟩, fun h1 => ⟨_, fun k => (hε k).2 h1, rfl⟩⟩
      have := (hε (perm.symm k)).1 h0
      rwa [perm.apply_symm_apply] at this
    · refine flatDeriv_mk_apply_eq hγd (fun k => (hqsd q hqN k).1)
        (by rw [hqs0 q hqA, hgq]; exact funext hγ0) fun k => ?_
      refine ⟨chartAt ℂ (p₀ k), IsManifold.chart_mem_maximalAtlas _,
        (hγ0 k).symm ▸ mem_chart_source ℂ _, ?_⟩
      rw [(hqsd q hqN k).2, ← (hγv k).deriv]
      exact fderiv_apply_one_eq_deriv

end IsModelVariation

end NICE

end FloerAnalysis
