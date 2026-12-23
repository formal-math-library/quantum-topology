import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.BandRetraction
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.InclChart
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.BlendMap

/-!
# Pushing points of a surface forward in the last time

On a compact part of a member whose tangent planes map onto the last time, and onto both times
where the first time is in a closed band, a retraction turns a small translation in the last time
into a motion inside the member.  It moves the last time exactly, keeps the first time in the
band and moves it as little as wanted elsewhere.

## Main results

* `CobordismProgram.Noncompact.exists_push`
-/

open Set Filter Canon Canon.Bordism
open scoped Topology

noncomputable section

namespace CobordismProgram.Noncompact

variable {l : ℕ} {k : Fin 2 → ℕ} {I : IntervalGrid k l} {M : Set (Point 2 l)}

/-- **Pushing forward in the last time.** -/
theorem exists_push (hM : IsBordismFamily I M) {s : TopologicalSimplex l} {K : Set (Ambient 2)}
    (hK : IsCompact K) (hKM : K ⊆ fibre M s) {B : Set ℝ} (hB : IsClosed B)
    (hτ : ∀ x ∈ K, ∀ w : Fin 2 → ℝ, ∃ v ∈ verticalTangent M (x, s),
      (x.2 0 ∈ B → v.2 0 = w 0) ∧ v.2 1 = w 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ g : Ambient 2 × ℝ → Ambient 2, ContinuousOn g (K ×ˢ Icc 0 δ) ∧
      ∀ x ∈ K, g (x, 0) = x ∧ ∀ u ∈ Icc 0 δ, g (x, u) ∈ fibre M s ∧
        (g (x, u)).2 1 = x.2 1 + u ∧ (x.2 0 ∈ B → (g (x, u)).2 0 = x.2 0) ∧
        |(g (x, u)).2 0 - x.2 0| < ε := by
  obtain ⟨N, hN, hfam⟩ := hM.exists_chart
  let emb : Ambient 2 → ((Fin N → ℝ) × (Fin 2 → ℝ)) × TopologicalSimplex l :=
    fun x ↦ (projLinear 2 N x, s)
  have hemb : Continuous emb := (projLinear 2 N).continuous.prodMk continuous_const
  have hincl : ∀ x ∈ K, inclPoint N (emb x) = (x, s) := fun x hx ↦
    inclPoint_projLinear (p := (x, s)) (hN _ (hKM hx))
  let bands : Fin 2 → Set ℝ := fun i ↦ if i = 0 then B else univ
  obtain ⟨U, r, hr, hKU, hband⟩ := hfam.exists_band_retraction bands
    (fun i ↦ by dsimp only [bands]; split_ifs <;> [exact hB; exact isClosed_univ])
    (hK.image hemb) (image_subset_iff.2 fun x hx ↦ show inclPoint N (emb x) ∈ M from
      (hincl x hx).symm ▸ hKM hx) (by
      rintro _ ⟨x, hx, rfl⟩ w
      obtain ⟨v, hv, hv0, hv1⟩ := hτ x hx w
      rw [← hincl x hx, verticalTangent_inclPoint hN] at hv
      obtain ⟨u, hu, rfl⟩ := hv
      refine ⟨u, hu, fun i hi ↦ ?_⟩
      fin_cases i
      · exact hv0 hi
      · exact hv1)
  let e : (Fin N → ℝ) × (Fin 2 → ℝ) := (0, Pi.single 1 1)
  let shift : Ambient 2 × ℝ → ((Fin N → ℝ) × (Fin 2 → ℝ)) × TopologicalSimplex l :=
    fun z ↦ ((emb z.1).1 + z.2 • e, s)
  have hshift : Continuous shift := by fun_prop
  let g : Ambient 2 × ℝ → Ambient 2 := fun z ↦ inclLinear 2 N (r (shift z))
  have hshift0 : ∀ x, shift (x, 0) = emb x := fun x ↦ by simp [shift, emb]
  have hg0 : ∀ x ∈ K, g (x, 0) = x := fun x hx ↦ by
    have hS : emb x ∈ inclPoint N ⁻¹' M := show inclPoint N (emb x) ∈ M from
      (hincl x hx).symm ▸ hKM hx
    have h := congrArg Prod.fst (hincl x hx)
    rw [inclPoint_eq] at h
    show inclLinear 2 N (r (shift (x, 0))) = x
    rw [hshift0, hr.2.2.2 _ (hKU ⟨x, hx, rfl⟩) hS]
    exact h
  have hgc : ContinuousOn g (shift ⁻¹' U) :=
    (inclLinear 2 N).continuous.comp_continuousOn
      (hr.2.1.continuousOn.comp hshift.continuousOn fun _ h ↦ h)
  have hUo : IsOpen (shift ⁻¹' U) := hr.1.preimage hshift
  have hev : ∀ᶠ u : ℝ in 𝓝 0, ∀ x ∈ K,
      (x, u) ∈ shift ⁻¹' U ∧ |(g (x, u)).2 0 - x.2 0| < ε := by
    refine hK.eventually_forall_of_forall_eventually fun x hx ↦ ?_
    have hmem : (x, (0 : ℝ)) ∈ shift ⁻¹' U := by
      show shift (x, 0) ∈ U
      rw [hshift0]
      exact hKU ⟨x, hx, rfl⟩
    have hc : ContinuousAt (fun z : Ambient 2 × ℝ ↦ |(g z).2 0 - z.1.2 0|) (x, 0) :=
      ((continuousAt_pi.1 (hgc.continuousAt (hUo.mem_nhds hmem)).snd 0).sub
        (((continuous_apply 0).comp (continuous_snd.comp continuous_fst)).continuousAt)).abs
    have h : ∀ᶠ z in 𝓝 (x, (0 : ℝ)), z ∈ shift ⁻¹' U ∧ |(g z).2 0 - z.1.2 0| < ε :=
      (hUo.eventually_mem hmem).and (hc.eventually (eventually_lt_nhds (by
        show |(g (x, 0)).2 0 - x.2 0| < ε
        simpa [hg0 x hx] using hε)))
    exact (continuous_swap.tendsto ((0 : ℝ), x)).eventually h
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hsmall : ∀ u ∈ Icc 0 (δ / 2), ∀ x ∈ K,
      (x, u) ∈ shift ⁻¹' U ∧ |(g (x, u)).2 0 - x.2 0| < ε := fun u hu ↦
    hball (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hu.1]; linarith [hu.2])
  refine ⟨δ / 2, half_pos hδ, g, hgc.mono fun z hz ↦ (hsmall _ hz.2 _ hz.1).1,
    fun x hx ↦ ⟨hg0 x hx, fun u hu ↦ ?_⟩⟩
  obtain ⟨hU, habs⟩ := hsmall u hu x hx
  have htime : ∀ i, (g (x, u)).2 i = (r (shift (x, u))).2 i := fun _ ↦ rfl
  refine ⟨?_, ?_, fun hxB ↦ ?_, habs⟩
  · show (g (x, u), s) ∈ M
    have h := (hr.2.2.1 _ hU).1
    rwa [mem_preimage, inclPoint_eq] at h
  · rw [htime, hband _ hU 1 (by simp [bands])]
    simp [shift, emb, e, projLinear]
  · rw [htime, hband _ hU 0 (by simpa [bands, shift, emb, e, projLinear] using hxB)]
    simp [shift, emb, e, projLinear]

end CobordismProgram.Noncompact
