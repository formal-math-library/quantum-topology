/-
A map that is locally conjugate to a three-fold model is a three-fold model.
-/
import Canon.Lemmas.BranchedCover.ThreeFold.Model
import Canon.Lemmas.Topology.BranchedCover.BranchingIndex

/-!
# Three-fold models are local in the base

If every point of the base has an open neighbourhood over which a map `p'` is conjugate, by
homeomorphisms above and below that match the branch sets, to a three-fold model, then `p'` is a
three-fold model.

## Main results

* `BranchedCover.IsThreeFoldModel.of_locally_conj`.
-/

open Set Topology

noncomputable section

namespace BranchedCover

variable {M M' X X' : Type*} [TopologicalSpace M] [TopologicalSpace M'] [TopologicalSpace X]
  [TopologicalSpace X'] {p : M → X} {p' : M' → X'} {K : Set X} {K' : Set X'}

/-- The fibre over the image is the image of the fibre. -/
theorem image_fibre_eq {e : OpenPartialHomeomorph M M'} {g : OpenPartialHomeomorph X X'}
    (hes : e.source = p ⁻¹' g.source) (het : e.target = p' ⁻¹' g.target)
    (hcomm : ∀ x ∈ e.source, p' (e x) = g (p x)) {z : X} (hz : z ∈ g.source) :
    p' ⁻¹' {g z} = e '' (p ⁻¹' {z}) := by
  refine Subset.antisymm (fun x hx => ?_) ?_
  · have hxt : x ∈ e.target := by
      rw [het]
      exact mem_preimage.2 ((show p' x = g z from hx) ▸ g.map_source hz)
    have h1 := hcomm _ (e.map_target hxt)
    rw [e.right_inv hxt] at h1
    refine ⟨e.symm x, g.injOn ?_ hz (h1.symm.trans hx), e.right_inv hxt⟩
    have := e.map_target hxt
    rwa [hes] at this
  · rintro _ ⟨x, hx, rfl⟩
    rw [mem_preimage, hcomm x (by rw [hes]; exact mem_preimage.2 ((show p x = z from hx) ▸ hz))]
    rw [show p x = z from hx]
    rfl

/-- **Models are local in the base.** -/
theorem IsThreeFoldModel.of_locally_conj (h : IsThreeFoldModel p K)
    (H : ∀ y, ∃ (e : OpenPartialHomeomorph M M') (g : OpenPartialHomeomorph X X'),
      y ∈ g.target ∧ e.source = p ⁻¹' g.source ∧ e.target = p' ⁻¹' g.target ∧
      (∀ x ∈ e.source, p' (e x) = g (p x)) ∧ ∀ z ∈ g.source, (g z ∈ K' ↔ z ∈ K)) :
    IsThreeFoldModel p' K' where
  continuous := continuous_iff_continuousAt.2 fun x => by
    obtain ⟨e, g, hy, hes, het, hcomm, -⟩ := H (p' x)
    have hxt : x ∈ e.target := by rw [het]; exact hy
    have hev : (fun u => g (p (e.symm u))) =ᶠ[𝓝 x] p' := by
      filter_upwards [e.open_target.mem_nhds hxt] with u hu
      rw [← hcomm _ (e.map_target hu), e.right_inv hu]
    refine ContinuousAt.congr ?_ hev
    refine (g.continuousAt ?_).comp (h.continuous.continuousAt.comp (e.continuousAt_symm hxt))
    have := e.map_target hxt
    rwa [hes] at this
  isCoveringMapOn := fun y hy => by
    obtain ⟨e, g, hyt, hes, het, hcomm, hK⟩ := H y
    set z := g.symm y
    have hzs : z ∈ g.source := g.map_target hyt
    have hzK : z ∉ K := fun hz => hy (g.right_inv hyt ▸ (hK z hzs).2 hz)
    have h2 := (((h.isCoveringMapOn z hzK).restrictPreimage g.source hzs).homeomorph_comp
      g.toHomeomorphSourceTarget).comp_homeomorph
      (((Homeomorph.setCongr het.symm).trans e.toHomeomorphSourceTarget.symm).trans
        (Homeomorph.setCongr hes))
    have heq : g.toHomeomorphSourceTarget ∘ g.source.restrictPreimage p ∘
        (((Homeomorph.setCongr het.symm).trans e.toHomeomorphSourceTarget.symm).trans
          (Homeomorph.setCongr hes)) = g.target.restrictPreimage p' := by
      funext u
      refine Subtype.ext ?_
      have hu : u.1 ∈ e.target := by rw [het]; exact u.2
      show g (p (e.symm u.1)) = p' u.1
      rw [← hcomm _ (e.map_target hu), e.right_inv hu]
    rw [← Function.comp_assoc] at heq
    rw [heq] at h2
    have hz' : g.toHomeomorphSourceTarget ⟨z, hzs⟩ = ⟨y, hyt⟩ :=
      Subtype.ext (g.right_inv hyt)
    rw [hz'] at h2
    exact ((h2.subtypeVal_comp _ g.open_target).comp_subtypeVal _ g.open_target
      (het ▸ e.open_target) hyt).to_isEvenlyCovered_preimage
  card_fiber := fun y hy => by
    obtain ⟨e, g, hyt, hes, het, hcomm, hK⟩ := H y
    have hzs := g.map_target hyt
    have hzK : g.symm y ∉ K := fun hz => hy (g.right_inv hyt ▸ (hK _ hzs).2 hz)
    rw [← g.right_inv hyt, image_fibre_eq hes het hcomm hzs, ← h.card_fiber _ hzK]
    exact Nat.card_image_of_injOn (e.injOn.mono (by rw [hes]; exact preimage_mono (by simpa)))
  exists_pair := fun y hy => by
    obtain ⟨e, g, hyt, hes, het, hcomm, hK⟩ := H y
    have hzs := g.map_target hyt
    have hzK : g.symm y ∈ K := (hK _ hzs).1 ((g.right_inv hyt).symm ▸ hy)
    obtain ⟨x₁, x₂, hne, hfib, h₁, h₂⟩ := h.exists_pair _ hzK
    have hmem : ∀ x, x ∈ ({x₁, x₂} : Set M) → x ∈ e.source := fun x hx => by
      rw [hes]
      rw [← hfib] at hx
      exact mem_preimage.2 ((show p x = g.symm y from hx) ▸ hzs)
    have key : ∀ x ∈ e.source, ∀ m, HasBranchingIndex ℝ p K x m →
        HasBranchingIndex ℝ p' K' (e x) m := by
      rintro x hx m ⟨hm, a, b, hmaps, -, hxa, -, -, hax, hab, hbK⟩
      refine HasBranchingIndex.of_charts hm (e := e.symm.trans a) (e' := g.symm.trans b) ?_ ?_ ?_
        ?_ ?_
      · simp [e.map_source hx, e.left_inv hx, hxa]
      · simp [e.left_inv hx, hax]
      · intro u hu
        simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
          mem_inter_iff, mem_preimage] at hu ⊢
        have hs := e.map_target hu.1
        have hpu : p' u = g (p (e.symm u)) := by rw [← hcomm _ hs, e.right_inv hu.1]
        have hps : p (e.symm u) ∈ g.source := by rwa [hes] at hs
        exact ⟨hpu ▸ g.map_source hps, by rw [hpu, g.left_inv hps]; exact hmaps hu.2⟩
      · intro u hu
        simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
          mem_inter_iff, mem_preimage] at hu
        have hs := e.map_target hu.1
        have hpu : p' u = g (p (e.symm u)) := by rw [← hcomm _ hs, e.right_inv hu.1]
        have hps : p (e.symm u) ∈ g.source := by rwa [hes] at hs
        simp [hpu, g.left_inv hps, hab _ hu.2]
      · intro u hu
        simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
          mem_inter_iff, mem_preimage] at hu
        have := hK _ (g.map_target hu.1)
        rw [g.right_inv hu.1] at this
        rw [this, hbK _ hu.2]
        rfl
    refine ⟨e x₁, e x₂, fun he => hne (e.injOn (hmem _ (by simp)) (hmem _ (by simp)) he), ?_,
      key _ (hmem _ (by simp)) 2 h₁, key _ (hmem _ (by simp)) 1 h₂⟩
    rw [← g.right_inv hyt, image_fibre_eq hes het hcomm hzs, hfib, image_pair]

end BranchedCover
