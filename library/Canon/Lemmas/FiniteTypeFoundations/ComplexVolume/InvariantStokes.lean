/-
The theorem of Stokes for invariant forms with support compact modulo the group.
-/
import Canon.Lemmas.FiniteTypeFoundations.ComplexVolume.InvariantIntegral
import Canon.Lemmas.FiniteTypeFoundations.ComplexVolume.Periodisation

/-!
# The theorem of Stokes on a fundamental domain

Let a 2-form be a sum of wedges of invariant 1-forms and vanish outside the translates of a
compact set. With a function `ψ` whose translates sum to one there, the integral of its exterior
derivative over a fundamental domain is that over the space of `ψ` times the derivative, and so
minus that of `dψ` times the form; the latter has translates summing to zero.

## Main results

* `FiniteTypeFoundations.setIntegral_divergence_eq_zero`.
-/

noncomputable section

open MeasureTheory Set Filter Topology Matrix Hyperbolic Hyperbolic.UpperHalfSpace
open scoped ContDiff

namespace FiniteTypeFoundations

/-- The gradient of a finite sum. -/
theorem gradient_sum {ι : Type*} (s : Finset ι) {f : ι → ℂ × ℝ → ℂ} {x : ℂ × ℝ}
    (hf : ∀ k ∈ s, DifferentiableAt ℝ (f k) x) :
    gradient (fun y => ∑ k ∈ s, f k y) x = ∑ k ∈ s, gradient (f k) x := by
  funext i
  simp [gradient, covector, fderiv_fun_sum hf, Finset.sum_apply]

/-- Functions that agree near a point have one gradient there. -/
theorem gradient_congr {f g : ℂ × ℝ → ℂ} {x : ℂ × ℝ} (h : f =ᶠ[𝓝 x] g) :
    gradient f x = gradient g x := congrArg covector h.fderiv_eq

/-- Fields that agree near a point have one divergence there. -/
theorem divergence_congr {V W : ℂ × ℝ → Fin 3 → ℂ} {x : ℂ × ℝ} (h : V =ᶠ[𝓝 x] W) :
    divergence V x = divergence W x :=
  Finset.sum_congr rfl fun i _ => congrFun (gradient_congr (h.mono fun _ hy => congrFun hy i)) i

/-- The open half-space. -/
theorem isOpen_halfSpace : IsOpen {x : ℂ × ℝ | 0 < x.2} :=
  isOpen_lt continuous_const continuous_snd

/-- A continuously differentiable field has continuous divergence. -/
theorem continuousOn_divergence {V : ℂ × ℝ → Fin 3 → ℂ}
    (hV : ContDiffOn ℝ 1 V {x | 0 < x.2}) : ContinuousOn (divergence V) {x | 0 < x.2} :=
  continuousOn_finsetSum _ fun i _ =>
    (((contDiffOn_pi.1 hV i).continuousOn_fderiv_of_isOpen isOpen_halfSpace le_rfl).clm_apply
      continuousOn_const : _)

/-- A function that is continuous on the half-space is continuous on hyperbolic space. -/
theorem continuous_comp_coords {Y : Type*} [TopologicalSpace Y] {f : ℂ × ℝ → Y}
    (hf : ContinuousOn f {x | 0 < x.2}) : Continuous fun p : UpperHalfSpace => f (coords p) :=
  hf.comp_continuous continuous_coords fun p => p.t_pos

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}

/-- **Stokes on a fundamental domain.** -/
theorem setIntegral_divergence_eq_zero (hor : S.Γ ≤ moebius.range) {F : Set UpperHalfSpace}
    (hF : IsFundamentalDomain S.Γ F) {ι : Type*} [Fintype ι]
    {α β : ι → ℂ × ℝ → Fin 3 → ℂ} (hα : ∀ k, ContDiffOn ℝ 1 (α k) {x | 0 < x.2})
    (hβ : ∀ k, ContDiffOn ℝ 1 (β k) {x | 0 < x.2}) (hαi : ∀ k, IsInvariantForm S.Γ (α k))
    (hβi : ∀ k, IsInvariantForm S.Γ (β k))
    (hdiv : ∀ γ ∈ S.Γ, ∀ p,
      heightCube (γ p) * divergence (fun x => ∑ k, α k x ⨯₃ β k x) (coords (γ p)) =
        heightCube p * divergence (fun x => ∑ k, α k x ⨯₃ β k x) (coords p))
    {K : Set UpperHalfSpace} (hK : IsCompact K)
    (hsupp : ∀ p, (∀ γ ∈ S.Γ, γ p ∉ K) → ∑ k, α k (coords p) ⨯₃ β k (coords p) = 0) :
    IntegrableOn (fun p => heightCube p * divergence (fun x => ∑ k, α k x ⨯₃ β k x) (coords p)) F ∧
      ∫ p in F, heightCube p * divergence (fun x => ∑ k, α k x ⨯₃ β k x) (coords p) = 0 := by
  set V : ℂ × ℝ → Fin 3 → ℂ := fun x => ∑ k, α k x ⨯₃ β k x
  have hV : ContDiffOn ℝ 1 V {x | 0 < x.2} := ContDiffOn.sum fun k _ => contDiffOn_pi.2 fun i => by
    have ha := contDiffOn_pi.1 (hα k)
    have hb := contDiffOn_pi.1 (hβ k)
    fin_cases i <;> simp only [cross_apply] <;>
      exact ((ha _).mul (hb _)).sub ((ha _).mul (hb _))
  have hVd : ∀ p : UpperHalfSpace, DifferentiableAt ℝ V (coords p) := fun p =>
    (hV.contDiffAt (isOpen_halfSpace.mem_nhds p.t_pos)).differentiableAt one_ne_zero
  obtain ⟨ψ, C, hψ, hψ0, hC, hCsupp, hψ1⟩ := exists_periodisation_eq_one (S := S) hK
  have hψC : ∀ p, p ∉ C → ψ (coords p) = 0 := fun p hp => by
    by_contra h
    obtain ⟨q, hq, hqp⟩ := hCsupp (subset_tsupport ψ h)
    exact hp (coords_injective hqp ▸ hq)
  set ψC : ℂ × ℝ → ℂ := fun x => (ψ x : ℂ)
  have hψC1 : ContDiff ℝ 1 ψC :=
    Complex.ofRealCLM.contDiff.comp (hψ.of_le (by exact_mod_cast le_top))
  have hψCd : ∀ x, DifferentiableAt ℝ ψC x := fun x => hψC1.differentiable one_ne_zero x
  have hCc : IsCompact (coords '' C) := hC.image continuous_coords
  have hCU : coords '' C ⊆ {x | 0 < x.2} := image_subset_iff.2 fun p _ => p.t_pos
  have hout : ∀ x, x ∉ coords '' C → ψC x = 0 ∧ gradient ψC x = 0 := fun x hx => by
    have hev : ψC =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hCc.isClosed.isOpen_compl.mem_nhds hx] with y hy
      simp [ψC, image_eq_zero_of_notMem_tsupport fun h => hy (hCsupp h)]
    exact ⟨hev.self_of_nhds, (gradient_congr hev).trans (gradient_const 0)⟩
  -- the field times the cut-off
  set W : ℂ × ℝ → Fin 3 → ℂ := fun x => ψC x • V x
  have hW : ContDiff ℝ 1 W := contDiff_iff_contDiffAt.2 fun x => by
    by_cases hx : x ∈ coords '' C
    · exact hψC1.contDiffAt.smul (hV.contDiffAt (isOpen_halfSpace.mem_nhds (hCU hx)))
    · refine contDiffAt_const (c := (0 : Fin 3 → ℂ)) |>.congr_of_eventuallyEq ?_
      filter_upwards [hCc.isClosed.isOpen_compl.mem_nhds hx] with y hy
      simp [W, (hout y hy).1]
  have hWc : HasCompactSupport W := HasCompactSupport.intro hCc fun x hx => by
    simp [W, (hout x hx).1]
  set f₁ : UpperHalfSpace → ℂ := fun p =>
    ψC (coords p) * (heightCube p * divergence V (coords p))
  set f₂ : UpperHalfSpace → ℂ := fun p =>
    heightCube p * (gradient ψC (coords p) ⬝ᵥ V (coords p))
  have hdivc : Continuous fun p : UpperHalfSpace => divergence V (coords p) :=
    continuous_comp_coords (continuousOn_divergence hV)
  have hgradc : Continuous fun p : UpperHalfSpace => gradient ψC (coords p) :=
    continuous_pi fun i => ((hψC1.continuous_fderiv one_ne_zero).clm_apply continuous_const).comp
      continuous_coords
  have hf₁c : Continuous f₁ := (hψC1.continuous.comp continuous_coords).mul
    (continuous_heightCube.mul hdivc)
  have hf₂c : Continuous f₂ := continuous_heightCube.mul
    (hgradc.dotProduct (continuous_comp_coords hV.continuousOn))
  have hoff : ∀ p, p ∉ C → coords p ∉ coords '' C := fun p hp ⟨q, hq, hqp⟩ =>
    hp (coords_injective hqp ▸ hq)
  have hf₁ : Integrable f₁ := hf₁c.integrable_of_hasCompactSupport
    (HasCompactSupport.intro hC fun p hp => by simp [f₁, (hout _ (hoff p hp)).1])
  have hf₂ : Integrable f₂ := hf₂c.integrable_of_hasCompactSupport
    (HasCompactSupport.intro hC fun p hp => by simp [f₂, (hout _ (hoff p hp)).2])
  have hsum0 : (∫ p, f₁ p) + ∫ p, f₂ p = 0 := by
    rw [← integral_add hf₁ hf₂, ← integral_divergence_eq_zero hW hWc]
    rw [integral_eq_integral_heightCube fun q hq => ?_]
    · refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      show f₁ p + f₂ p = heightCube p * divergence (fun y => ψC y • V y) (coords p)
      rw [divergence_smul (hψCd _) (hVd p)]
      simp only [f₁, f₂]
      ring
    · have hq' : q ∉ coords '' C := fun h => absurd (hCU h) (not_lt.2 hq)
      rw [divergence_congr (W := fun _ => 0)]
      · simp [divergence, gradient_const]
      · filter_upwards [hCc.isClosed.isOpen_compl.mem_nhds hq'] with y hy
        simp [W, (hout y hy).1]
  -- near each point the translates sum to one or the field vanishes
  have hcase : ∀ p, (∀ᶠ y in 𝓝 (coords p), periodisation S ψ y = 1) ∨
      ∀ᶠ y in 𝓝 (coords p), V y = 0 := fun p => by
    by_cases h : ∃ γ ∈ S.Γ, γ p ∈ K
    · exact Or.inl (hψ1 p h)
    · push Not at h
      exact Or.inr (eventually_nhds_coords ((eventually_forall_notMem hK h).mono fun q hq =>
        hsupp q hq))
  -- the translates of the first function sum to the invariant one
  have h₁ : ∀ p, ∑' γ : S.Γ, f₁ ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p) =
      heightCube p * divergence V (coords p) := fun p => by
    simp only [f₁, hdiv _ (Subtype.coe_prop _)]
    rw [tsum_mul_right]
    rcases hcase p with h | h
    · have e : (∑' γ : S.Γ, ψC (coords ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p))) = 1 := by
        rw [show (1 : ℂ) = ((periodisation S ψ (coords p) : ℝ) : ℂ) by simp [h.self_of_nhds],
          periodisation, Complex.ofReal_tsum]
        simp [ψC, coordinateMap_coords]
      rw [e, one_mul]
    · have e0 : divergence V (coords p) = 0 := (divergence_congr h).trans
        (by simp [divergence, gradient_const])
      simp [e0]
  -- the translates of the second function sum to zero
  have h₂ : ∀ p, ∑' γ : S.Γ, f₂ ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p) = 0 := fun p => by
    have hk : ∀ γ : S.Γ, f₂ ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p) = heightCube p *
        (gradient (fun x => ψC (coordinateMap (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) x)) (coords p)
          ⬝ᵥ V (coords p)) := fun γ => by
      simp only [f₂, V, dotProduct_sum, Finset.mul_sum, heightCube]
      exact Finset.sum_congr rfl fun k _ => t_pow_three_mul_triple_eq (hor γ.2)
        (gradient_comp γ.1 p (hψCd _)).symm (hαi k γ γ.2 p) (hβi k γ γ.2 p)
    simp only [hk]
    obtain ⟨s, hs⟩ := exists_periodisation_eq_sum (S := S) hC hψC p
    have hz : ∀ γ : S.Γ, γ ∉ s → gradient (fun x =>
        ψC (coordinateMap (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) x)) (coords p) = 0 :=
      fun γ hγ => by
      rw [gradient_congr (g := fun _ => 0) (hs.mono fun y hy => by simp [ψC, hy.1 γ hγ]),
        gradient_const]
    rw [tsum_eq_sum (s := s) fun γ hγ => by simp [hz γ hγ], ← Finset.mul_sum]
    rcases hcase p with h | h
    · have hd : ∀ γ ∈ s, DifferentiableAt ℝ (fun x =>
          ψC (coordinateMap (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) x)) (coords p) := fun γ _ =>
        (hψCd _).comp _ ((contDiffAt_coordinateMap _ p.t_pos).differentiableAt (by norm_num))
      rw [← sum_dotProduct, ← gradient_sum s hd,
        gradient_congr (g := fun _ => 1) ((hs.and h).mono fun y hy => by
          simp only [ψC, ← Complex.ofReal_sum, ← hy.1.2, hy.2, Complex.ofReal_one]),
        gradient_const, zero_dotProduct, mul_zero]
    · simp [h.self_of_nhds]
  obtain ⟨hi₁, he₁⟩ := setIntegral_tsum_apply hF hf₁
  obtain ⟨-, he₂⟩ := setIntegral_tsum_apply hF hf₂
  simp only [h₁] at hi₁ he₁
  simp only [h₂, integral_zero] at he₂
  exact ⟨hi₁, by rw [he₁]; linear_combination hsum0 + he₂⟩

end FiniteTypeFoundations

end
