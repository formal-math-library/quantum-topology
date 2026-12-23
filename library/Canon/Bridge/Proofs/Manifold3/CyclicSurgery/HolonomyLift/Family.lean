/-
The deformations of the lifted holonomy of a hyperbolic manifold with one cusp.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.HolonomyLift.Analytic
import Canon.Hyperbolic.GeneralizedDehnSurgery.Proofs
import Canon.Lemmas.Hyperbolic.CuspBound
import Canon.Lemmas.Hyperbolic.CuspTubeLift

/-!
# The analytic arc of lifted holonomies

Let `M` be an orientable manifold whose interior has a complete hyperbolic structure of finite
volume with one cusp, let `π` map a finitely generated group `G` onto the group of the structure
and let `L` lift `π` to `SL(2, ℂ)`; the group may be the fundamental group, if its holonomy lifts,
or the preimage of the group in `SL(2, ℂ)`.  Then the structures near the complete one lift too:
there is an analytic arc of representations of `G` along which a preimage of the element
`m ^ a * l ^ b` of the cusp has trace `± 2 cosh ((a z + b v z) / 2)`, where `v' 0` is not real,
and which starts at an irreducible representation.

## Main results

* `Hyperbolic.CompleteStructure.CuspBasis.exists_trace_commutator_ne_two`: a lift of the holonomy
  of a structure with one cusp has a commutator of trace other than `2`.
* `Hyperbolic.CompleteStructure.CuspBasis.exists_analytic_holonomyFamily`: the arc.
-/

noncomputable section

open Filter Metric Set Topology
open scoped Manifold ContDiff MatrixGroups

namespace Hyperbolic

/-- The commutator of a signed translation and its conjugate by `B` has trace `2 + (a c) ^ 4`,
where `c` is the lower left entry of `B`. -/
theorem trace_commutator_conj_translationMatrix {A : SL(2, ℂ)} {a : ℂ} (B : SL(2, ℂ))
    (hA : A = translationMatrix a ∨ A = -translationMatrix a) :
    (A * (B * A * B⁻¹) * A⁻¹ * (B * A * B⁻¹)⁻¹).1.trace = 2 + (a * B 1 0) ^ 4 := by
  have hneg : ∀ X Y : SL(2, ℂ), -X * (Y * -X * Y⁻¹) * (-X)⁻¹ * (Y * -X * Y⁻¹)⁻¹ =
      X * (Y * X * Y⁻¹) * X⁻¹ * (Y * X * Y⁻¹)⁻¹ := fun X Y => by simp [mul_assoc]
  have key : (translationMatrix a * (B * translationMatrix a * B⁻¹) * (translationMatrix a)⁻¹ *
      (B * translationMatrix a * B⁻¹)⁻¹).1.trace = 2 + (a * B 1 0) ^ 4 := by
    obtain ⟨h00, h01, h10, h11⟩ := conj_translationMatrix_apply B a
    generalize B * translationMatrix a * B⁻¹ = P at h00 h01 h10 h11 ⊢
    have hT : (translationMatrix a).1 = !![1, a; 0, 1] := rfl
    have hP : P.1 = !![P 0 0, P 0 1; P 1 0, P 1 1] := Matrix.eta_fin_two _
    rw [h00, h01, h10, h11] at hP
    simp [Matrix.adjugate_fin_two, Matrix.trace_fin_two, hT, hP]
    ring
  rcases hA with rfl | rfl
  · exact key
  · rw [hneg, key]

namespace CompleteStructure.CuspBasis

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {G : Type*} [Group G]

/-- A lift to `SL(2, ℂ)` of the group of a structure with one cusp has a commutator of trace other
than `2`: otherwise all its elements would fix the centre of the cusp. -/
theorem exists_trace_commutator_ne_two (c : S.CuspBasis 1) (π : G →* S.Γ)
    (hπ : Function.Surjective π) (L : G →* SL(2, ℂ)) (hL : ∀ γ, moebius (L γ) = π γ) :
    ∃ γ δ : G, (L (γ * δ * γ⁻¹ * δ⁻¹)).1.trace ≠ 2 := by
  obtain ⟨g, a, b, hab, hm, hl, hmem, K, hK, hcov⟩ := c.isCuspBasis
  have ha : a 0 ≠ 0 := (hab 0).ne_zero 0
  obtain ⟨μ, hμ⟩ := hπ (c.meridian 0)
  set B : G → SL(2, ℂ) := fun γ => (g 0)⁻¹ * L γ * g 0
  have hact : ∀ (γ : G) p, (π γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g 0 • p) = g 0 • B γ • p := by
    intro γ p
    conv_lhs => rw [← hL γ]
    show L γ • g 0 • p = _
    simp [B, smul_smul, mul_assoc]
  obtain ⟨γ, hγ⟩ : ∃ γ, B γ 1 0 ≠ 0 := by
    by_contra! h
    have hsc : ∀ (γ : G) (p : UpperHalfSpace), (B γ • p).t = p.t / Complex.normSq (B γ 1 1) := fun γ p => by
      rw [smul_t_eq, h γ]
      simp
    have ht : ∀ (γ : G) (p : UpperHalfSpace), (B γ • p).t = p.t := by
      intro γ p
      set s := Complex.normSq (B γ 1 1)
      have hs : 0 < s := by
        have h1 := (B γ • p).t_pos
        rw [hsc] at h1
        exact (div_pos_iff_of_pos_left p.t_pos).1 h1
      set q := UpperHalfSpace.mk 0 (s + 1) (by linarith)
      have hne : ((π γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) '' horoball (g 0) ∩
          horoball (g 0)).Nonempty := by
        refine ⟨_, ⟨g 0 • q, ⟨q, by simp [q, hs], rfl⟩, rfl⟩, B γ • q, ?_, (hact γ q).symm⟩
        show 1 < (B γ • q).t
        rw [hsc, one_lt_div hs]
        simp [q, s]
      obtain ⟨w, hw⟩ := exists_shift_of_mem_closure (hm 0) (hl 0) (hmem 0 0 _ (π γ).2 hne).2
      have := smul_left_cancel (g 0) ((hact γ p).symm.trans (hw p))
      rw [this]
      simp [UpperHalfSpace.shift]
    obtain ⟨ε, hε, hKε⟩ : ∃ ε > (0 : ℝ), ∀ q ∈ K, ε ≤ ((g 0)⁻¹ • q).t := by
      rcases K.eq_empty_or_nonempty with rfl | hne
      · exact ⟨1, one_pos, by simp⟩
      · obtain ⟨q, hq, hmin⟩ := hK.exists_isMinOn hne
          (f := fun q => ((g 0)⁻¹ • q).t)
          ((continuous_snd.comp UpperHalfSpace.continuous_coords).comp
            (continuous_const_smul (g 0)⁻¹)).continuousOn
        exact ⟨_, ((g 0)⁻¹ • q).t_pos, fun x hx => hmin hx⟩
    have hr : 0 < min ε 1 / 2 := by positivity
    obtain ⟨γ, hγ, hp⟩ := hcov (g 0 • UpperHalfSpace.mk 0 (min ε 1 / 2) hr)
    obtain ⟨δ, hδ⟩ := hπ ⟨γ, hγ⟩
    rw [show γ = (π δ : UpperHalfSpace ≃ᵢ UpperHalfSpace) by rw [hδ], hact δ] at hp
    rcases hp with hp | hp
    · have := hKε _ hp
      rw [inv_smul_smul, ht] at this
      simp at this
      linarith [min_le_left ε 1]
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hp
      rw [Subsingleton.elim i 0] at hi
      obtain ⟨q, hq : 1 < q.t, he⟩ := hi
      rw [smul_left_cancel (g 0) he, ht] at hq
      simp at hq
      linarith [min_le_right ε 1]
  refine ⟨μ, γ * μ * γ⁻¹, ?_⟩
  set C := (g 0)⁻¹ * L μ * g 0 with hCdef
  have hC : C = translationMatrix (a 0) ∨ C = -translationMatrix (a 0) := by
    refine eq_or_eq_neg_of_moebius_eq ?_
    rw [hCdef, map_mul, map_mul, map_inv, hL, hμ, eq_conj_translation (hm 0),
      moebius_translationMatrix]
    group
  have key := trace_commutator_conj_translationMatrix (B γ) hC
  intro h2
  have he : C * (B γ * C * (B γ)⁻¹) * C⁻¹ * (B γ * C * (B γ)⁻¹)⁻¹ = (g 0)⁻¹ *
      L (μ * (γ * μ * γ⁻¹) * μ⁻¹ * (γ * μ * γ⁻¹)⁻¹) * g 0 := by
    simp only [B, hCdef, map_mul, map_inv]
    group
  rw [he, Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm,
    ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel_left, h2] at key
  exact mul_ne_zero ha hγ (pow_eq_zero_iff (by norm_num) |>.1 (left_eq_add.1 key))

/-- **The analytic arc of lifted holonomies.** For an orientable manifold whose interior has a
complete structure of finite volume with one cusp, a lift of its group to `SL(2, ℂ)` extends to
an analytic arc of representations, parametrised by the complex length `z` of the meridian, with
`v z` that of the longitude, in which `m ^ a * l ^ b` has trace
`± 2 cosh ((a z + b v z) / 2)`; the derivative of `v` at `0` is not real, and the representation
at `0` has a commutator of trace other than `2`. -/
theorem exists_analytic_holonomyFamily {M : Type*} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (hor : Manifold.IsOrientableB (𝓡∂ 3) M) {S : CompleteStructure ((𝓡∂ 3).interior M)}
    (hvol : S.volume < ⊤) (c : S.CuspBasis 1) [Group.FG G] (π : G →* S.Γ)
    (hπ : Function.Surjective π) (L : G →* SL(2, ℂ)) (hL : ∀ γ, moebius (L γ) = π γ) :
    ∃ r > 0, ∃ (R : ℂ → G →* SL(2, ℂ)) (v : ℂ → ℂ), R 0 = L ∧
      (∀ γ i j, AnalyticOnNhd ℂ (fun z => R z γ i j) (ball 0 r)) ∧
      AnalyticOnNhd ℂ v (ball 0 r) ∧ v 0 = 0 ∧ (deriv v 0).im ≠ 0 ∧
      (∀ z ∈ ball (0 : ℂ) r, ∀ (a b : ℤ) (γ : G),
        π γ = c.meridian 0 ^ a * c.longitude 0 ^ b →
        (R z γ).1.trace = 2 * Complex.cosh ((a * z + b * v z) / 2) ∨
          (R z γ).1.trace = -(2 * Complex.cosh ((a * z + b * v z) / 2))) ∧
      ∃ γ δ : G, (R 0 (γ * δ * γ⁻¹ * δ⁻¹)).1.trace ≠ 2 := by
  obtain ⟨U, ρ, v', d, D, σ, ⟨hU, h0U, -, hρ0, -, hρ, hlen, hv', hv0, -, -, -⟩, ⟨-, -, hd⟩, -⟩ :=
    exists_analytic_parametrisation_complexLengths_proved hor S hvol c
  let j : ℂ →L[ℂ] (Fin 1 → ℂ) := ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℂ ℂ
  have hj0 : j 0 = 0 := map_zero j
  have hjU : ∀ᶠ z in 𝓝 (0 : ℂ), j z ∈ U :=
    j.continuous.continuousAt.eventually_mem (hU.mem_nhds (hj0.symm ▸ h0U))
  have hρj : ∀ γ : G, ∃ A : ℂ → SL(2, ℂ), (∀ i k, AnalyticAt ℂ (fun z => A z i k) 0) ∧
      ∀ᶠ z in 𝓝 0, (ρ (j z)).hol (π γ) = moebius (A z) := by
    intro γ
    obtain ⟨A, hA, hAρ⟩ := hρ 0 h0U (π γ)
    exact ⟨fun z => A (j z), fun i k => (hA i k).comp_of_eq (j.analyticAt 0) hj0,
      (hj0 ▸ j.continuous.continuousAt.tendsto).eventually hAρ⟩
  obtain ⟨r₀, hr₀, R, hR0, hRρ, hRa⟩ := exists_analyticOnNhd_lift (fun z => ((ρ (j z)).hol).comp π) hρj L
    fun γ => by
      simp only [hj0, hρ0]
      exact hL γ
  obtain ⟨r₁, hr₁, hball⟩ := eventually_nhds_iff_ball.1 hjU
  set v : ℂ → ℂ := fun z => v' (j z) 0
  have hva : AnalyticOnNhd ℂ v (ball 0 r₁) := fun z hz =>
    ((ContinuousLinearMap.proj 0 : (Fin 1 → ℂ) →L[ℂ] ℂ).analyticAt _).comp
      ((hv' _ (hball z hz)).comp (j.analyticAt z))
  have hvz : v 0 = 0 := by simp [v, hj0, hv0]
  set r := min r₀ r₁
  have hr : 0 < r := lt_min hr₀ hr₁
  have hsub₀ : ball (0 : ℂ) r ⊆ ball 0 r₀ := ball_subset_ball (min_le_left _ _)
  have hsub₁ : ball (0 : ℂ) r ⊆ ball 0 r₁ := ball_subset_ball (min_le_right _ _)
  have hoff : ∀ z ∈ ball (0 : ℂ) r, z ≠ 0 → ∀ (a b : ℤ) (γ : G),
      π γ = c.meridian 0 ^ a * c.longitude 0 ^ b → (R z γ).1.trace ^ 2 =
        (2 * Complex.cosh ((a * z + b * v z) / 2)) ^ 2 := by
    intro z hz hz0 a b γ hγ
    obtain ⟨g, Λ, ⟨-, hΛ⟩, hu, hv⟩ := hlen _ (hball z (hsub₁ hz)) 0
    rcases hΛ with ⟨rfl, -⟩ | ⟨-, h, ζ, -, -, -, -, hax⟩
    · exact absurd hu.symm hz0
    · have hlin : Λ (a, b) = a * z + b * v z := by
        rw [show ((a : ℝ), (b : ℝ)) = (a : ℝ) • ((1 : ℝ), (0 : ℝ)) + (b : ℝ) • ((0 : ℝ), (1 : ℝ))
          by simp, map_add, map_smul, map_smul, hu, hv, Complex.real_smul, Complex.real_smul]
        norm_cast
      have h2 : Complex.exp (Λ (a, b) / 2) + Complex.exp (-(Λ (a, b) / 2)) =
          2 * Complex.cosh ((a * z + b * v z) / 2) := by
        rw [Complex.cosh, hlin]
        ring
      rw [← h2]
      refine sq_eq_sq_iff_eq_or_eq_neg.2 (trace_eq_or_of_forall_moebius_smul (g := g) (c := 0)
        fun p => ?_)
      rw [hRρ z (hsub₀ hz), MonoidHom.comp_apply, hγ, (hax a b).1 p, axial_eq_affineMatrix_smul]
  refine ⟨r, hr, R, v, hR0, fun γ i k => (hRa γ i k).mono hsub₀, hva.mono hsub₁, hvz, ?_,
    fun z hz a b γ hγ => ?_, ?_⟩
  · refine deriv_im_ne_zero_of_eventually_ne (hva 0 (mem_ball_self hr₁)) hvz ?_
    rw [eventually_nhdsWithin_iff]
    filter_upwards [hjU] with z hzU hz0 t ht
    obtain ⟨-, heq, huniq, -⟩ := hd (j z) hzU 0 hz0
    have := huniq ((d (j z) 0).1 + t) ((d (j z) 0).2 - 1) (by
      rw [← heq]
      change _ * z + _ * v z = _ * z + _ * v z
      push_cast
      rw [ht]
      ring)
    linarith [congrArg Prod.snd this]
  · refine sq_eq_sq_iff_eq_or_eq_neg.1 ?_
    rcases eq_or_ne z 0 with rfl | hz0
    · have hf : ContinuousAt
          (fun w => (R w γ).1.trace ^ 2) 0 := by
        simp only [Matrix.trace_fin_two]
        exact ((((hRa _ 0 0) 0 (mem_ball_self hr₀)).continuousAt).add
          (((hRa _ 1 1) 0 (mem_ball_self hr₀)).continuousAt)).pow 2
      have hvc : ContinuousAt v 0 := (hva 0 (mem_ball_self hr₁)).continuousAt
      have hg : ContinuousAt (fun w => (2 * Complex.cosh ((a * w + b * v w) / 2)) ^ 2) 0 :=
        ((Complex.continuous_cosh.continuousAt.comp'
          (((continuousAt_const.mul continuousAt_id).add (continuousAt_const.mul hvc)).div_const 2)
          ).const_mul 2).pow 2
      refine tendsto_nhds_unique (hf.mono_left nhdsWithin_le_nhds)
        ((hg.mono_left nhdsWithin_le_nhds).congr' ?_) (l := 𝓝[≠] (0 : ℂ))
      filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds 0 hr), self_mem_nhdsWithin] with w hw hw0
      exact (hoff w hw hw0 a b γ hγ).symm
    · exact hoff z hz hz0 a b γ hγ
  · rw [hR0]
    exact c.exists_trace_commutator_ne_two π hπ L hL

end CompleteStructure.CuspBasis

end Hyperbolic

end
