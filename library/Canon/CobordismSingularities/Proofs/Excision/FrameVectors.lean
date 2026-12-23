import Canon.CobordismSingularities.Stratum
import Canon.Lemmas.Bordism.Higher.StrHomeomorph

/-!
# The vectors of a framing on an orthant

A continuous map on the vertical vectors over an orthant which is a linear isomorphism at each
point has continuous preimages: the vertical vector with a given image moves continuously with
the point.

## Main results

* `CobordismSingularities.Excision.continuous_preimage_framing`: the continuity.
-/

open Bundle Filter Set HigherBord
open scoped Topology

noncomputable section

namespace CobordismSingularities.Excision

variable {n N l c : ℕ}

/-- A section `f` of the vertical vectors with a constant image under a map which is linear and
injective on each fibre is continuous. -/
theorem continuous_preimage_framing {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {r' : ℕ} {K' : Fin n → ℕ} (σ : PBordSimplex r' N n K' l) (F : cornerBundle σ.M c → V)
    (hF : Continuous F)
    (hlin : ∀ x ∈ σ.M, (∀ p : Fin r', (p : ℕ) < c → 0 ≤ x.1 p) →
      ∃ e : verticalSpace σ.M x →ₗ[ℝ] V, Function.Injective e ∧
        ∀ q : cornerBundle σ.M c, ∀ hq : q.1.1 = x, F q = e ⟨q.1.2, hq ▸ q.2.1.2⟩)
    {P : Type*} [TopologicalSpace P] (g : P → Total r' n l) (hg : Continuous g)
    (f : P → (Fin r' → ℝ) × (Fin n → ℝ)) (hf : ∀ p, (g p, f p) ∈ cornerBundle σ.M c) (w : V)
    (hw : ∀ p, F ⟨_, hf p⟩ = w) : Continuous f := by
  refine continuous_iff_continuousAt.2 fun p₀ ↦ tendsto_iff_ultrafilter _ _ _ |>.2 fun 𝒰 h𝒰 ↦ ?_
  let t : P → ℝ := fun p ↦ (max 1 ‖f p‖)⁻¹
  let u : P → (Fin r' → ℝ) × (Fin n → ℝ) := fun p ↦ t p • f p
  have ht0 : ∀ p, 0 < t p := fun p ↦ inv_pos.2 (one_pos.trans_le (le_max_left _ _))
  have ht1 : ∀ p, t p ≤ 1 := fun p ↦ inv_le_one_of_one_le₀ (le_max_left _ _)
  have hnorm : ∀ p, max ‖u p‖ (t p) = 1 := fun p ↦ by
    have h : max ‖u p‖ (t p) = t p * max 1 ‖f p‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (ht0 p),
        mul_max_of_nonneg _ _ (ht0 p).le, mul_one, max_comm]
    exact h.trans (inv_mul_cancel₀ (ne_of_gt (one_pos.trans_le (le_max_left _ _))))
  have hK := (isCompact_closedBall (0 : (Fin r' → ℝ) × (Fin n → ℝ)) 1).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))
  obtain ⟨⟨us, ts⟩, -, hlim⟩ := hK.ultrafilter_le_nhds (𝒰.map fun p ↦ (u p, t p)) (by
    rw [Ultrafilter.coe_map]
    refine le_principal_iff.2 (mem_map.2 (Eventually.of_forall fun p ↦ ⟨?_, (ht0 p).le, ht1 p⟩))
    exact mem_closedBall_zero_iff.2 ((le_max_left _ _).trans (hnorm p).le))
  have hu : Tendsto u 𝒰 (𝓝 us) := (continuous_fst.tendsto (us, ts)).comp hlim
  have ht : Tendsto t 𝒰 (𝓝 ts) := (continuous_snd.tendsto (us, ts)).comp hlim
  have hg₀ : Tendsto g 𝒰 (𝓝 (g p₀)) := (hg.tendsto p₀).mono_left h𝒰
  have hus : us ∈ verticalSpace σ.M (g p₀) :=
    σ.mem_verticalSpace_of_tendsto (hf p₀).1.1 hg₀ (Eventually.of_forall fun p ↦ (hf p).1.1)
      (Eventually.of_forall fun p ↦ Submodule.smul_mem _ _ (hf p).1.2) hu
  -- the images of the rescaled vectors
  let q' : P → cornerBundle σ.M c := fun p ↦
    ⟨(g p, u p), ⟨(hf p).1.1, Submodule.smul_mem _ _ (hf p).1.2⟩, (hf p).2⟩
  let qs : cornerBundle σ.M c := ⟨(g p₀, us), ⟨(hf p₀).1.1, hus⟩, (hf p₀).2⟩
  have hFu : ∀ p, F (q' p) = t p • w := fun p ↦ by
    obtain ⟨e, -, he⟩ := hlin (g p) (hf p).1.1 (hf p).2
    rw [he (q' p) rfl, ← hw p, he ⟨_, hf p⟩ rfl, ← map_smul]
    rfl
  have hlimF : F qs = ts • w := tendsto_nhds_unique
    (((hF.tendsto qs).comp (tendsto_subtype_rng.2 (hg₀.prodMk_nhds hu))).congr hFu)
    (ht.smul_const w)
  obtain ⟨e, he, hFe⟩ := hlin (g p₀) (hf p₀).1.1 (hf p₀).2
  have hus' : us = ts • f p₀ := by
    rw [hFe qs rfl, ← hw p₀, hFe ⟨_, hf p₀⟩ rfl, ← map_smul] at hlimF
    exact congrArg Subtype.val (he hlimF)
  have hts : ts ≠ 0 := fun h0 ↦ by
    have h := tendsto_nhds_unique (hu.norm.max ht)
      (tendsto_const_nhds.congr fun p ↦ (hnorm p).symm)
    simp [hus', h0] at h
  have := (ht.inv₀ hts).smul hu
  rw [hus', smul_smul, inv_mul_cancel₀ hts, one_smul] at this
  exact this.congr fun p ↦ by simp [u, smul_smul, inv_mul_cancel₀ (ht0 p).ne']

end CobordismSingularities.Excision
