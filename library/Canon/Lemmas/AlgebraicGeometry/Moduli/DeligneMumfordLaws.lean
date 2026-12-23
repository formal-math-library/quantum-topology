/-
Values on the Deligne–Mumford spaces of types (0, 3) and (0, 4).
-/
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.PointIntegral
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Model.Final
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Assembly
import Canon.Lemmas.StableMappingClass.Recon.Givental.PsiIntegral

/-!
# Values on the smallest Deligne–Mumford spaces

On Deligne–Mumford data `∫_{M(0,3)} 1 = 1` and `∫_{M(0,4)} ψ_1 = 1`, which fixes the sign of the
cotangent classes.  A one-parameter family of four-pointed spheres with pairwise different
curves, which may be rescaled around each of its members, is a local universal family.

## Main results

* `ModuliIntersectionData.IsDeligneMumford.integral_one_zero_three`.
* `ModuliIntersectionData.IsDeligneMumford.integral_psiClass_zero_four`.
* `StableNodalCurve.isLocalFamily_of_injective`.
-/

open Set Filter Topology Metric Function StableMappingClass.Moduli AlgebraicTopology

noncomputable section

namespace ModuliIntersectionData.IsDeligneMumford

variable {M : ModuliIntersectionData.{1}}

/-- **The three-pointed sphere counts once.** -/
theorem integral_one_zero_three (hM : M.IsDeligneMumford) : M.integral 0 3 1 = 1 :=
  (integralFacts_of_isDeligneMumford hM).integral_one

/-- **`∫_{M(0,4)} ψ_1 = 1`**: cotangent lines have positive degree. -/
theorem integral_psiClass_zero_four (hM : M.IsDeligneMumford) :
    M.integral 0 4 (M.psiClass (0 : Fin 4)) = 1 := by
  obtain ⟨e, -⟩ := id hM
  obtain ⟨B, -⟩ := exists_threePointedSphere
  exact (congrArg (M.integral 0 4) (pow_one _).symm).trans
    (StableMappingClass.Recon.integral_psiClass_zero_pow hM
      (StableMappingClass.Recon.forgetFacts_of_isDeligneMumford hM)
      ((e 0 3).symm (StableNodalCurve.Moduli.mk B)) 1)

end ModuliIntersectionData.IsDeligneMumford

namespace StableNodalCurve

/-- **Criterion for a local universal family of four-pointed spheres.**  A holomorphic family over
the disc whose curves are pairwise different is a local universal family if around each point it
rescales to a family over the disc. -/
theorem isLocalFamily_of_injective {B : ball (0 : Fin 1 → ℂ) 1 → StableNodalCurve 0 4}
    (hB : IsBallFamily 1 B) (hinj : Injective fun b => Moduli.mk (B b))
    (hres : ∀ b₀ : ball (0 : Fin 1 → ℂ) 1, ∃ r > (0 : ℝ),
      ∃ B' : ball (0 : Fin 1 → ℂ) 1 → StableNodalCurve 0 4, IsBallFamily 1 B' ∧
        ∀ b : ball (0 : Fin 1 → ℂ) 1, ∃ b' : ball (0 : Fin 1 → ℂ) 1,
          (b' : Fin 1 → ℂ) = b₀ + (r : ℂ) • (b : Fin 1 → ℂ) ∧
            Moduli.mk (B' b) = Moduli.mk (B b')) :
    IsLocalFamily 1 (fun b => Moduli.mk (B b)) B := by
  set φ := fun b => Moduli.mk (B b)
  have key : ∀ b₀, ContinuousAt φ b₀ ∧ 𝓝 (φ b₀) ≤ map φ (𝓝 b₀) := by
    intro b₀
    obtain ⟨r, hr, B', hB', hBB'⟩ := hres b₀
    obtain ⟨c, hc0, hlift⟩ : ∃ c : OrbifoldChart 1 (Moduli 0 4),
        c.toFun 0 = Moduli.mk (B b₀) ∧ LiftsFamilies c :=
      (exists_orbifoldChart (g := 0) (n := 4) (by norm_num) (B b₀)).imp fun _ hc =>
        ⟨hc.1, hc.2.2.2.1⟩
    have hcentre : c.toFun 0 = Moduli.mk (B' ⟨0, mem_ball_self one_pos⟩) := by
      obtain ⟨b', hb', he⟩ := hBB' ⟨0, mem_ball_self one_pos⟩
      rw [he, hc0]
      exact congrArg (fun b => Moduli.mk (B b)) (Subtype.ext (by simpa using hb'.symm))
    obtain ⟨ρ, hρ, ψ, hψ, hψs, hψ0, hψc⟩ := hlift B' hB' 0 c.zero_mem hcentre
    set σ := min ρ 1
    have hσ : 0 < σ := lt_min hρ one_pos
    have hval : ∀ b : ball (0 : Fin 1 → ℂ) 1, (b : Fin 1 → ℂ) ∈ ball b₀.1 (r * σ) →
        (r : ℂ)⁻¹ • ((b : Fin 1 → ℂ) - b₀) ∈ ball (0 : Fin 1 → ℂ) σ ∧
          φ b = c.toFun (ψ ((r : ℂ)⁻¹ • ((b : Fin 1 → ℂ) - b₀))) := by
      intro b hb
      have hmem : (r : ℂ)⁻¹ • ((b : Fin 1 → ℂ) - b₀) ∈ ball (0 : Fin 1 → ℂ) σ := by
        rw [mem_ball_iff_norm] at hb
        rw [mem_ball_zero_iff, norm_smul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg hr.le, inv_mul_lt_iff₀ hr]
        exact hb
      have h1 := ball_subset_ball (min_le_right ρ 1) hmem
      refine ⟨hmem, ?_⟩
      obtain ⟨b', hb', he⟩ := hBB' ⟨_, h1⟩
      rw [hψc _ h1 (ball_subset_ball (min_le_left ρ 1) hmem), he]
      refine congrArg (fun b => Moduli.mk (B b)) (Subtype.ext (hb'.trans ?_).symm)
      rw [smul_inv_smul₀ (Complex.ofReal_ne_zero.2 hr.ne'), add_sub_cancel]
    have hnear : ∀ᶠ b : ball (0 : Fin 1 → ℂ) 1 in 𝓝 b₀, (b : Fin 1 → ℂ) ∈ ball b₀.1 (r * σ) :=
      continuous_subtype_val.continuousAt.preimage_mem_nhds (ball_mem_nhds _ (mul_pos hr hσ))
    constructor
    · refine ContinuousAt.congr ?_ (hnear.mono fun b hb => (hval b hb).2.symm)
      have h0 : (r : ℂ)⁻¹ • ((b₀ : Fin 1 → ℂ) - b₀) = 0 := by simp
      refine ContinuousAt.comp (g := c.toFun ∘ ψ) ?_ (by fun_prop)
      rw [h0]
      exact ((c.continuousOn.comp (hψ.continuousOn) hψs).continuousAt (ball_mem_nhds 0 hρ))
    · intro S hS
      obtain ⟨U, hUS, hUo, hU⟩ := _root_.mem_nhds_iff.1 (mem_map.1 hS)
      obtain ⟨O, hO, hOU⟩ := isOpen_induced_iff.1 hUo
      let L : ℂ → Fin 1 → ℂ := fun z _ => z
      let f : ℂ → ℂ := fun z => ψ (L z) 0
      have hL : ∀ z, ‖L z‖ = ‖z‖ := fun z => pi_norm_const z
      have hLball : ∀ {z s}, z ∈ ball (0 : ℂ) s → L z ∈ ball (0 : Fin 1 → ℂ) s := fun hz => by
        rwa [mem_ball_zero_iff, hL, ← mem_ball_zero_iff]
      have hf : DifferentiableOn ℂ f (ball 0 σ) :=
        (differentiableOn_pi.1 hψ 0).comp
          (differentiable_pi.2 fun _ => differentiable_id).differentiableOn
          fun z hz => ball_subset_ball (min_le_left ρ 1) (hLball hz)
      have hLψ : ∀ z, ψ (L z) = L (f z) := fun z => funext fun i => by rw [Subsingleton.elim i 0]
      let A : Set ℂ := ball 0 σ ∩ (fun z => (b₀ : Fin 1 → ℂ) + (r : ℂ) • L z) ⁻¹' O
      have hA : IsOpen A := isOpen_ball.inter (hO.preimage (by fun_prop))
      have himage : ∀ z ∈ ball (0 : ℂ) σ, ∃ b : ball (0 : Fin 1 → ℂ) 1,
          (b : Fin 1 → ℂ) = b₀ + (r : ℂ) • L z ∧ φ b = c.toFun (L (f z)) := by
        intro z hz
        obtain ⟨b, hb, -⟩ := hBB' ⟨L z, ball_subset_ball (min_le_right ρ 1) (hLball hz)⟩
        refine ⟨b, hb, ?_⟩
        have hb' : (b : Fin 1 → ℂ) ∈ ball b₀.1 (r * σ) := by
          rw [mem_ball_iff_norm, hb, add_sub_cancel_left, norm_smul, Complex.norm_real,
            Real.norm_of_nonneg hr.le, hL]
          exact mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 hz) hr
        rw [(hval b hb').2, hb, add_sub_cancel_left,
          inv_smul_smul₀ (Complex.ofReal_ne_zero.2 hr.ne'), hLψ]
      have hfinj : InjOn f (ball 0 σ) := fun z hz w hw hzw => by
        obtain ⟨b, hb, hφb⟩ := himage z hz
        obtain ⟨b', hb', hφb'⟩ := himage w hw
        have e : b = b' := hinj (by rw [show φ b = _ from hφb, hzw, ← hφb'])
        rw [e, hb'] at hb
        exact congrFun (smul_right_injective _ (Complex.ofReal_ne_zero.2 hr.ne')
          (add_left_cancel hb)).symm 0
      have hfA : IsOpen (f '' A) := by
        rcases (hf.analyticOnNhd isOpen_ball).is_constant_or_isOpen
          (convex_ball (0 : ℂ) σ).isPreconnected with ⟨w, hw⟩ | hopen
        · have h2 : ((σ / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) σ := by
            rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
            linarith
          refine absurd (hfinj h2 (mem_ball_self hσ)
            ((hw _ h2).trans (hw 0 (mem_ball_self hσ)).symm)) ?_
          exact Complex.ofReal_ne_zero.2 (by positivity)
        · exact hopen A inter_subset_left hA
      have hsource : L '' (f '' A) ⊆ c.source := by
        rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        rw [← hLψ]
        exact hψs (ball_subset_ball (min_le_left ρ 1) (hLball hz.1))
      have hopen' : IsOpen (c.toFun '' (L '' (f '' A))) := c.isOpen_image _ hsource
        ((Homeomorph.funUnique (Fin 1) ℂ).symm.isOpenMap _ hfA)
      refine Filter.mem_of_superset (hopen'.mem_nhds ?_) ?_
      · refine ⟨L (f 0), ⟨f 0, ⟨0, ⟨mem_ball_self hσ, ?_⟩, rfl⟩, rfl⟩, ?_⟩
        · show (b₀ : Fin 1 → ℂ) + (r : ℂ) • L 0 ∈ O
          rw [show L 0 = 0 from rfl, smul_zero, add_zero]
          exact (hOU ▸ hU : b₀ ∈ Subtype.val ⁻¹' O)
        · rw [← hLψ, show L 0 = 0 from rfl, hψ0, hc0]
      · rintro _ ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
        obtain ⟨b, hb, hφb⟩ := himage z hz.1
        rw [← hφb]
        refine hUS (hOU ▸ ?_ : b ∈ U)
        show (b : Fin 1 → ℂ) ∈ O
        rw [hb]
        exact hz.2
  exact ⟨IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_iff_continuousAt.2 fun b => (key b).1) hinj
    (isOpenMap_iff_nhds_le.2 fun b => (key b).2), fun _ => rfl, hB⟩

end StableNodalCurve

end
