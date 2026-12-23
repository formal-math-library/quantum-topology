/-
A disc on a framed circle whose crossing is off the origin, with its collar turned in a band.
-/
import Canon.Lemmas.DiscEmbedding.Good.CollarPhase
import Canon.Lemmas.DiscEmbedding.Good.TraceSign
import Canon.Lemmas.DiscEmbedding.Grope.PairTube.DualTori
import Canon.Lemmas.DiscEmbedding.Grope.TorusTurn
import Canon.Lemmas.DiscEmbedding.Proofs.Grope.FramedNull.General
import Canon.Lemmas.DiscEmbedding.Proofs.Grope.FramedNull.Immersed

/-!
# Discs on band-turned circles

A framed circle in a closed set `Y`, which near its thin tube is the circle and sets on the
nonpositive side over one crossing point, bounds a plumbed disc with open disc off `Y` and with
the collar of the circle turned in a band away from the crossing, as soon as the push off `Y` is
null-homotopic there and the circle has meridian discs.  The immersed disc is found with the
crossing at the origin, turned round to the parameters of the circle, made plumbed and rephased
near the rim by a diffeomorphism which fixes `Y`.

## Main results

* `DiscEmbedding.exists_plumbedDisc_bandTurn`: the disc.
-/

open Set Metric Function Filter Complex Module Topology
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold J ∞ M] [IsManifold J 1 M]
  {ν : _root_.Orientation ℝ (ℂ × ℂ) (Fin (finrank ℝ (ℂ × ℂ)))} {o : Manifold.Orientation J M}

omit [FiniteDimensional ℝ EM] [IsManifold J ∞ M] in
/-- A rotation of the fibres keeps a framed circle positive. -/
theorem IsTube.preservesAt_rotateFibre {C : ℂ × ℂ → M} (hC : IsTube J circlePeriods C)
    (hpos : (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) ν).PreservesAt o (C ∘ collarSwap) 0)
    (θ : ℝ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) ν).PreservesAt o
      ((fun p : ℂ × ℂ => C (p.1, exp (θ * I) * p.2)) ∘ collarSwap) 0 := by
  set G : ℝ → (ℂ × ℂ) →ₗ[ℝ] ℂ × ℂ := fun t =>
    LinearMap.prodMap LinearMap.id (exp (t * I) • LinearMap.id)
  set S : (ℂ × ℂ) ≃ₗ[ℝ] ℂ × ℂ := collarSwap.toLinearEquiv
  set L : (ℂ × ℂ) →ₗ[ℝ] ℂ × ℂ := S ∘ₗ G θ ∘ₗ S.symm with hL
  have hdet : 0 < LinearMap.det L := by
    have h2 : G θ = G (θ / 2) ∘ₗ G (θ / 2) := by
      refine LinearMap.ext fun p => Prod.ext rfl ?_
      show exp (θ * I) • p.2 = exp ((θ / 2 : ℝ) * I) • exp ((θ / 2 : ℝ) * I) • p.2
      rw [smul_smul, ← Complex.exp_add, ← add_mul, ← ofReal_add, add_halves]
    have hne : LinearMap.det (G (θ / 2)) ≠ 0 := by
      refine fun h => (LinearMap.ker_eq_bot.2 ?_ : LinearMap.ker (G (θ / 2)) = ⊥) |>
        fun hk => (LinearMap.bot_lt_ker_of_det_eq_zero h).ne' hk
      intro p q hpq
      refine Prod.ext (congrArg Prod.fst hpq :) ?_
      simpa [G, exp_ne_zero] using congrArg Prod.snd hpq
    rw [hL, LinearMap.det_conj, h2, LinearMap.det_comp]
    exact mul_self_pos.2 hne
  set F : ℂ × ℂ → ℂ × ℂ := fun q => L q
  have he : (fun p : ℂ × ℂ => C (p.1, exp (θ * I) * p.2)) ∘ collarSwap = (C ∘ collarSwap) ∘ F :=
    funext fun q => congrArg C rfl
  have hFd : HasFDerivAt F L.toContinuousLinearMap 0 := L.toContinuousLinearMap.hasFDerivAt
  have hGd : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) J (C ∘ collarSwap) 0 :=
    (hC.contMDiff.comp collarSwap.contDiff.contMDiff).mdifferentiableAt (by simp)
  rw [he]
  refine Manifold.Orientation.PreservesAt.comp (g := C ∘ collarSwap) (f := F)
    (by rwa [show F 0 = 0 from map_zero L]) ?_ (by rwa [show F 0 = 0 from map_zero L])
    hFd.differentiableAt.mdifferentiableAt
  let A : (ℂ × ℂ) ≃ₗ[ℝ] ℂ × ℂ := LinearMap.equivOfDetNeZero L hdet.ne'
  have hA : (A : (ℂ × ℂ) →ₗ[ℝ] ℂ × ℂ) = L := LinearEquiv.coe_ofIsUnitDet _
  refine ⟨A, fun v => ?_, ?_⟩
  · rw [mfderiv_eq_fderiv, hFd.fderiv]
    exact congrArg (fun T : (ℂ × ℂ) →ₗ[ℝ] ℂ × ℂ => T v) hA
  · exact (Manifold.Orientation.PreservesAt.reindex_map_eq_self_iff A A.finrank_eq ν).2
      (hA ▸ hdet)

variable [T2Space M] [SecondCountableTopology M] [CompleteSpace EM]

/-- **Discs on band-turned circles.** -/
theorem exists_plumbedDisc_bandTurn (hdim : finrank ℝ EM = 4) {C : ℂ × ℂ → M}
    (hC : IsTube J circlePeriods C)
    (hpos : (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) ν).PreservesAt o (C ∘ collarSwap) 0)
    {Y : Set M} (hY : IsClosed Y) {c : ℝ} (hc : ∀ j, bandPhase j c = 1) {r : ℝ} (hr : 0 < r)
    (hline : ∀ z : ℂ, |z.im| < r → C (z, 0) ∈ Y)
    (hside : ∀ z w : ℂ, |z.im| < r → ‖w‖ < r → C (z, w) ∈ Y →
      w = 0 ∨ w.re ≤ 0 ∧ ∃ n : ℤ, z.re = c + n)
    (hnull : ∀ ρ ∈ Ioo 0 r, IsNullIn (J.interior M \ Y) C (c : ℂ) 1 (ρ : ℂ))
    (hmer : ∀ z : ℂ, |z.im| < r → z.re = c + 1 / 2 →
      HasMeridianDiscs J (J.interior M \ Y) C z) :
    ∃ (j : ℤ) (D : PlumbedDiscs J M Unit), D.AttachedTo Y ∧
      D.HasCollar () fun p => C (p.1, bandPhase j p.1.re * p.2) := by
  set O := J.interior M \ Y with hOdef
  have hO : IsOpen O := (J.isOpen_interior (n := ∞) (by simp)).sdiff hY
  -- an immersed disc, in parameters with the crossing at the origin
  set C' : ℂ × ℂ → M := fun p => C ((c : ℂ) + p.1, p.2)
  obtain ⟨j, h, -, hloc, hcol, hopen⟩ := exists_immersedDisc_turned hdim (C := C')
    (hC.translate (c : ℂ)) hO sdiff_subset (r₀ := r / 2) (half_pos hr) (κ := 1 / 16) (by norm_num)
    (fun z w hz hw hw' hcone => ⟨hC.mem_interior _, fun hm => by
      obtain h0 | ⟨hre, n, hn⟩ := hside ((c : ℂ) + z) w
        (by simpa using hz.trans_lt (half_lt_self hr))
        (hw'.trans_lt (half_lt_self hr)) hm
      · exact hw h0
      · simp only [Complex.add_re, ofReal_re, add_right_inj] at hn
        exact (hcone n (by rw [hn, sub_self, abs_zero]; norm_num)).1.not_ge hre⟩)
    (fun z _ hz hm => hm.2 (hline ((c : ℂ) + z) (by simpa using hz.trans_lt (half_lt_self hr))))
    (by
      obtain ⟨γ, hγ, hγn⟩ := hnull (r / 2) ⟨half_pos hr, half_lt_self hr⟩
      exact ⟨γ, fun s => by simpa [C'] using hγ s, hγn⟩)
    (z₁ := ⟨1 / 2, r / 4⟩) ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
    ⟨by show (0 : ℝ) < r / 4; linarith, by show r / 4 < r / 2; linarith⟩
    (by
      filter_upwards [hmer ((c : ℂ) + ⟨1 / 2, r / 4⟩)
        (by simp [abs_of_pos (by linarith : (0 : ℝ) < r / 4)]; linarith) (by simp)] with a ⟨d, hd⟩
      exact ⟨d, hd.congr ⟨1, one_pos, fun y v _ _ => by simp [meridianGerm, C', add_assoc]⟩⟩)
  obtain ⟨η, hη, hcol⟩ := hcol
  -- turned round to the parameters of the circle
  set ζ : ℂ := exp ((-(2 * Real.pi * c) : ℝ) * I) with hζ
  have hζn : ‖ζ‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  set θ : ℝ := -(2 * Real.pi * (j * c)) with hθ
  set Cu : ℂ × ℂ → M := fun p => C (p.1, exp (θ * I) * p.2)
  set h' : ℂ × ℂ → M := fun q => h (ζ * q.1, q.2)
  have hrot : ∀ q : ℂ × ℂ, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞
      (fun p : ℂ × ℂ => (ζ * p.1, p.2)) q := fun q =>
    ((ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := ℂ)
        (Units.mk0 ζ (norm_ne_zero_iff.1 (by simp [hζn])))).prodCongr
      (ContinuousLinearEquiv.refl ℝ ℂ)).toDiffeomorph.isLocalDiffeomorph q
  have hcol' : ∀ (s ρ : ℝ) (v : ℂ), |ρ| < η → ‖v‖ < η →
      h' (((1 - ρ : ℝ) : ℂ) * exp ((2 * Real.pi * s : ℝ) * I), v) =
        turnCircle j Cu (⟨s, v.re⟩, ⟨ρ, v.im⟩) := fun s ρ v hρ hv => by
    have harg : ζ * (((1 - ρ : ℝ) : ℂ) * exp ((2 * Real.pi * s : ℝ) * I)) =
        ((1 - ρ : ℝ) : ℂ) * exp ((2 * Real.pi * (s - c) : ℝ) * I) := by
      rw [hζ, mul_left_comm, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    show h (ζ * _, v) = _
    rw [harg, hcol (s - c) ρ v hρ hv]
    simp only [turnCircle, C', Cu, hθ]
    refine congrArg C (Prod.ext (Complex.ext (by simp) (by simp)) ?_)
    dsimp only
    rw [← mul_assoc (exp _) (exp _), ← Complex.exp_add]
    congr 2
    push_cast
    ring
  obtain ⟨D, -, hDY, hDcol, -⟩ := exists_plumbedDisc_turned (ν := ν) (o := o) hdim (C := Cu)
    (hC.smul_fibre (exp_ne_zero _)) (hC.preservesAt_rotateFibre hpos θ) (O := O) (X := Y) hO
    disjoint_sdiff_left (fun s => by simpa [Cu] using hline (s : ℂ) (by simpa using hr)) (j := j)
    (h := h')
    (fun x hx => IsLocalDiffeomorphAt.comp (f := fun p : ℂ × ℂ => (ζ * p.1, p.2)) (g := h) _ _
      (hrot _) (hloc _ (by rwa [norm_mul, hζn, one_mul])))
    ⟨η, hη, hcol'⟩
    (fun x hx => hopen _ (by rwa [norm_mul, hζn, one_mul]))
  -- rephased near the rim
  obtain ⟨β₀, hβ₀, hper₀, hband⟩ := exists_bandPhase_eq j c
  have hp0 : exp (β₀ 0 * I) = 1 := by simpa [hc] using (hband 0).symm
  set β : ℂ → ℝ := fun z => β₀ (z.re - c) - β₀ 0
  set g : ℝ → ℂ := fun t => exp (θ * I) * exp ((2 * Real.pi * (j * t) : ℝ) * I)
  set U : Set (ℂ × ℂ) := {p | |p.1.im| < r ∧ ‖p.2‖ < r}
  have hU : IsOpen U :=
    (isOpen_lt (f := fun p : ℂ × ℂ => |p.1.im|) (by fun_prop) continuous_const).inter
      (isOpen_lt (f := fun p : ℂ × ℂ => ‖p.2‖) (by fun_prop) continuous_const)
  obtain ⟨D', Φ, K, -, hKW, hΦK, hmove, hD', -, -, -, hD'col⟩ :=
    D.exists_collarRephase (i := ()) hC (g := g)
      (fun t => by rw [show g t = _ from rfl, norm_mul, Complex.norm_exp_ofReal_mul_I,
        Complex.norm_exp_ofReal_mul_I, one_mul])
      (PlumbedDiscs.HasCollar.congr (C := turnCircle j Cu) hDcol one_pos fun z w _ _ => by
        simp [turnCircle, Cu, g, mul_assoc])
      (β := β) ((hβ₀.comp (reCLM.contDiff.sub contDiff_const)).sub contDiff_const)
      (fun z n => by
        simp [β, add_sub_right_comm,
          show ∀ s : ℝ, β₀ (s + n) = β₀ s from fun s => by
            simpa using (show Periodic β₀ 1 from hper₀).int_mul n s])
      (W := C '' U)
      ((IsLocalDiffeomorph.isLocalHomeomorph hC.isLocalDiffeomorphAt).isOpenMap _ hU)
      fun t => ⟨((t : ℂ), 0), ⟨by simpa using hr, by simpa using hr⟩, rfl⟩
  have hΦC : ∀ z w, w = 0 ∨ β z = 0 → Φ (C (z, w)) = C (z, w) := fun z w h => by
    obtain ⟨t, -, ht⟩ := hmove z w
    rw [ht]
    rcases h with h | h <;> simp [h]
  have hfix : ∀ y ∈ Y, Φ y = y := fun y hy => by
    by_cases hyK : y ∈ K
    swap
    · exact hΦK y hyK
    obtain ⟨⟨z, w⟩, ⟨hz, hw⟩, rfl⟩ := (hKW hyK).1
    refine hΦC z w ((hside z w hz hw hy).imp_right fun ⟨_, n, hn⟩ => ?_)
    show β₀ (z.re - c) - β₀ 0 = 0
    rw [hn]
    simpa [sub_eq_zero] using (show Periodic β₀ 1 from hper₀).int_mul n 0
  refine ⟨j, D', fun i x hx => ?_, PlumbedDiscs.HasCollar.congr
    (C := fun p => C (p.1, exp (β p.1 * I) * g p.1.re * p.2)) hD'col one_pos fun z w _ _ => ?_⟩
  · rw [hD', ← hDY i x hx]
    exact ⟨fun hm => by rwa [← Φ.injective (hfix _ hm)], fun hm => by rwa [hfix _ hm]⟩
  · have hz := hband (z.re - c)
    rw [add_sub_cancel] at hz
    rw [hz]
    congr 2
    simp only [g, β, hθ, ofReal_sub, sub_mul, Complex.exp_sub, hp0, div_one]
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring_nf

end DiscEmbedding
