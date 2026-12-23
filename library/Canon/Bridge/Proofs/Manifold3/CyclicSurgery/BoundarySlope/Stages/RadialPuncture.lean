/-
Discs removed from a space and their centres.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Separation.Hausdorff

/-!
# Discs removed and points removed

Finitely many disjoint open discs in a Hausdorff space: the complement of the closed unit discs is
the complement of the centres, by a homeomorphism that changes nothing outside the discs of radius
two.

## Main results

* `CyclicSurgery.exists_rescale`: radial maps between the complements of concentric discs.
* `CyclicSurgery.exists_homeomorph_compl_discs`
-/

noncomputable section

open Set Topology Metric Function Filter

namespace CyclicSurgery

variable {S : Type*} [TopologicalSpace S] [T2Space S] {ι : Type*} [Finite ι] {d : ι → ℂ → S}

/-- A change of radius in each disc, the identity from radius two on, maps the complement of the
discs of one radius continuously into that of another. -/
theorem exists_rescale (hd : ∀ i, IsOpenEmbedding (d i))
    (hdis : Pairwise fun i j => Disjoint (range (d i)) (range (d j))) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) {f : ℝ → ℝ} (hf : Continuous f) (hmap : ∀ r, a < r → b < f r)
    (hid : ∀ r, 2 ≤ r → f r = r) :
    ∃ F : C(↥((⋃ i, d i '' closedBall 0 a)ᶜ), ↥((⋃ i, d i '' closedBall 0 b)ᶜ)),
      (∀ i z (h : d i z ∈ (⋃ k, d k '' closedBall 0 a)ᶜ),
        (F ⟨d i z, h⟩ : S) = d i ((f ‖z‖ / ‖z‖) • z)) ∧
      ∀ x : ↥((⋃ i, d i '' closedBall 0 a)ᶜ),
        (∀ i, (x : S) ∉ d i '' closedBall 0 2) → (F x : S) = x := by
  classical
  have huniq : ∀ {i k z z'}, d i z = d k z' → i = k ∧ z = z' := fun {i k z z'} h => by
    obtain rfl : i = k := by
      by_contra hne
      exact disjoint_left.1 (hdis hne) ⟨z, rfl⟩ ⟨z', h.symm⟩
    exact ⟨rfl, (hd i).injective h⟩
  have hin : ∀ {i z c}, d i z ∈ (⋃ k, d k '' closedBall 0 c)ᶜ ↔ c < ‖z‖ := fun {i z c} => by
    simp only [mem_compl_iff, mem_iUnion, mem_image, mem_closedBall_zero_iff]
    refine ⟨fun h => not_le.1 fun hz => h ⟨i, z, hz, rfl⟩, ?_⟩
    rintro hz ⟨k, z', hz', he⟩
    exact (huniq he).2 ▸ hz' |>.not_gt hz
  let sc : ℂ → ℂ := fun z => (f ‖z‖ / ‖z‖) • z
  have hsc : ∀ z, a < ‖z‖ → ‖sc z‖ = f ‖z‖ := fun z hz => by
    have h1 : 0 < ‖z‖ := ha.trans_lt hz
    have h2 : 0 ≤ f ‖z‖ := hb.trans (hmap _ hz).le
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg h2 h1.le), div_mul_cancel₀ _ h1.ne']
  have hsc2 : ∀ z, 2 ≤ ‖z‖ → sc z = z := fun z hz => by
    simp only [sc, hid _ hz, div_self (by linarith : ‖z‖ ≠ 0), one_smul]
  let F₀ : S → S := fun x =>
    if h : ∃ p : ι × ℂ, d p.1 p.2 = x then d h.choose.1 (sc h.choose.2) else x
  have hF₀ : ∀ i z, F₀ (d i z) = d i (sc z) := fun i z => by
    have h : ∃ p : ι × ℂ, d p.1 p.2 = d i z := ⟨(i, z), rfl⟩
    show dite _ _ _ = _
    rw [dif_pos h, (huniq h.choose_spec).1, (huniq h.choose_spec).2]
  have hoff : ∀ x, (∀ i, x ∉ d i '' closedBall 0 2) → F₀ x = x := fun x hx => by
    by_cases h : ∃ p : ι × ℂ, d p.1 p.2 = x
    · obtain ⟨⟨i, z⟩, rfl⟩ := h
      rw [hF₀, hsc2 z (le_of_not_ge fun hz => hx i ⟨z, mem_closedBall_zero_iff.2 hz, rfl⟩)]
    · exact dif_neg h
  have hmaps : ∀ x ∈ (⋃ i, d i '' closedBall 0 a)ᶜ, F₀ x ∈ (⋃ i, d i '' closedBall 0 b)ᶜ := by
    intro x hx
    by_cases h : ∃ p : ι × ℂ, d p.1 p.2 = x
    · obtain ⟨⟨i, z⟩, rfl⟩ := h
      rw [hF₀, hin, hsc z (hin.1 hx)]
      exact hmap _ (hin.1 hx)
    · rw [show F₀ x = x from dif_neg h]
      simp only [mem_compl_iff, mem_iUnion]
      exact fun ⟨i, z, _, hz⟩ => h ⟨(i, z), hz⟩
  have hclosed : IsClosed (⋃ i, d i '' closedBall (0 : ℂ) 2) :=
    isClosed_iUnion_of_finite fun i =>
      ((isCompact_closedBall _ _).image (hd i).continuous).isClosed
  have hcont : ContinuousOn F₀ (⋃ i, d i '' closedBall 0 a)ᶜ := fun x hx => by
    refine ContinuousAt.continuousWithinAt ?_
    by_cases h : ∃ p : ι × ℂ, d p.1 p.2 = x
    · obtain ⟨⟨i, z⟩, rfl⟩ := h
      have hz : ‖z‖ ≠ 0 := (ha.trans_lt (hin.1 hx)).ne'
      refine ((hd i).continuousAt_iff).1 ?_
      rw [show F₀ ∘ d i = d i ∘ sc from funext (hF₀ i)]
      exact (hd i).continuous.continuousAt.comp
        (((hf.comp continuous_norm).continuousAt.div continuous_norm.continuousAt hz).smul
          continuousAt_id)
    · refine continuousAt_id.congr ?_
      filter_upwards [hclosed.isOpen_compl.mem_nhds (x := x) fun hx' => by
        obtain ⟨i, z, _, hz⟩ := mem_iUnion.1 hx'
        exact h ⟨(i, z), hz⟩] with y hy
      exact (hoff y fun i hi => hy (mem_iUnion.2 ⟨i, hi⟩)).symm
  exact ⟨⟨fun x => ⟨F₀ x, hmaps x x.2⟩, hcont.domRestrict.subtype_mk _⟩,
    fun i z _ => hF₀ i z, fun x hx => hoff x hx⟩

/-- **Discs and points.** The complement of finitely many disjoint closed discs is that of their
centres, by a homeomorphism fixed outside twice as large discs. -/
theorem exists_homeomorph_compl_discs (hd : ∀ i, IsOpenEmbedding (d i))
    (hdis : Pairwise fun i j => Disjoint (range (d i)) (range (d j))) :
    ∃ h : ↥((⋃ i, d i '' closedBall 0 1)ᶜ) ≃ₜ ↥((range fun i => d i 0)ᶜ),
      ∀ x : ↥((⋃ i, d i '' closedBall 0 1)ᶜ),
        (∀ i, (x : S) ∉ d i '' closedBall 0 2) → (h x : S) = x := by
  obtain ⟨F, hF, hF'⟩ := exists_rescale hd hdis zero_le_one le_rfl
    (f := fun r => min (2 * r - 2) r) (by fun_prop) (fun r hr => lt_min (by linarith) (by linarith))
    (fun r hr => min_eq_right (by linarith))
  obtain ⟨G, hG, hG'⟩ := exists_rescale hd hdis le_rfl zero_le_one
    (f := fun r => max (r / 2 + 1) r) (by fun_prop)
    (fun r hr => lt_max_iff.2 (.inl (by linarith))) (fun r hr => max_eq_right (by linarith))
  have hout : ∀ (x : S) (c : ℝ), (∀ i, x ∉ range (d i)) → ∀ i, x ∉ d i '' closedBall 0 c :=
    fun x c hx i ⟨z, _, hz⟩ => hx i ⟨z, hz⟩
  have key : ∀ (f g : ℝ → ℝ) (z : ℂ), z ≠ 0 → 0 < f ‖z‖ → g (f ‖z‖) = ‖z‖ →
      (g ‖(f ‖z‖ / ‖z‖) • z‖ / ‖(f ‖z‖ / ‖z‖) • z‖) • ((f ‖z‖ / ‖z‖) • z) = z := by
    intro f g z hz hfz hgf
    have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hfz.le hn.le), div_mul_cancel₀ _ hn.ne', hgf,
      smul_smul, div_mul_div_cancel₀ hfz.ne', div_self hn.ne', one_smul]
  have hin : ∀ {i z} {c : ℝ}, d i z ∈ (⋃ k, d k '' closedBall 0 c)ᶜ → c < ‖z‖ :=
    fun {i z c} h => not_le.1 fun hz => h (mem_iUnion.2 ⟨i, z, mem_closedBall_zero_iff.2 hz, rfl⟩)
  let h : ↥((⋃ i, d i '' closedBall 0 1)ᶜ) ≃ₜ ↥((⋃ i, d i '' closedBall 0 0)ᶜ) :=
    { toFun := F
      invFun := G
      left_inv := fun ⟨x, hx⟩ => Subtype.ext <| by
        by_cases h : ∃ i, x ∈ range (d i)
        · obtain ⟨i, z, rfl⟩ := h
          have hz := hin hx
          rw [show F ⟨d i z, hx⟩ = ⟨_, hF i z hx ▸ (F ⟨d i z, hx⟩).2⟩ from
            Subtype.ext (hF i z hx), hG]
          refine congrArg (d i) (key (fun r => min (2 * r - 2) r) (fun r => max (r / 2 + 1) r) z
            (norm_pos_iff.1 (by linarith)) (lt_min (by linarith) (by linarith)) ?_)
          rcases le_total ‖z‖ 2 with h2 | h2
          · rw [min_eq_left (by linarith), max_eq_left (by linarith)]; ring
          · rw [min_eq_right (by linarith), max_eq_right (by linarith)]
        · push Not at h
          rw [hG' _ fun i => by rw [hF' _ (hout x 2 h)]; exact hout x 2 h i]
          exact hF' _ (hout x 2 h)
      right_inv := fun ⟨x, hx⟩ => Subtype.ext <| by
        by_cases h : ∃ i, x ∈ range (d i)
        · obtain ⟨i, z, rfl⟩ := h
          have hz := hin hx
          rw [show G ⟨d i z, hx⟩ = ⟨_, hG i z hx ▸ (G ⟨d i z, hx⟩).2⟩ from
            Subtype.ext (hG i z hx), hF]
          refine congrArg (d i) (key (fun r => max (r / 2 + 1) r) (fun r => min (2 * r - 2) r) z
            (norm_pos_iff.1 hz) (lt_max_iff.2 (.inr hz)) ?_)
          rcases le_total ‖z‖ 2 with h2 | h2
          · rw [max_eq_left (by linarith), min_eq_left (by linarith)]; ring
          · rw [max_eq_right (by linarith), min_eq_right (by linarith)]
        · push Not at h
          rw [hF' _ fun i => by rw [hG' _ (hout x 2 h)]; exact hout x 2 h i]
          exact hG' _ (hout x 2 h)
      continuous_toFun := F.continuous
      continuous_invFun := G.continuous }
  have h0 : (⋃ i, d i '' closedBall (0 : ℂ) 0) = range fun i => d i 0 := by
    simp only [closedBall_zero, image_singleton, iUnion_singleton_eq_range]
  exact ⟨h.trans (Homeomorph.setCongr (congrArg compl h0)), fun x hx => hF' x hx⟩

end CyclicSurgery

end
