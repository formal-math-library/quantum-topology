/-
Maps from a gluing of bordisms to a vector space: smoothness, smooth domains, planar embeddings.
-/
import Canon.Lemmas.Bordism.GluingDesc
import Canon.Lemmas.Bordism.GluingUnique
import Canon.Lemmas.Bordism.SmoothDomain
import Canon.Lemmas.Bordism.TwoDim

/-!
# Gluings of bordisms inside a vector space

Let `X` be a gluing of the bordisms `W₁` and `W₂` along `N`, and let `f₁`, `f₂` be maps out of
the two pieces which agree along the seam, so that they determine a map out of `X`
(`BordismB.IsGluing.desc`).  This file shows that the map out of `X` inherits the properties of
`f₁` and `f₂`, the behaviour across the seam being controlled by the bicollar `ℝ × N → Y` made of
the out-collar of `W₁` and the in-collar of `W₂`.

## Main results

* `BordismB.IsGluing.contMDiff_desc`: the map is smooth when `f₁`, `f₂` and the bicollar are.
* `BordismB.IsGluing.isSmoothDomain_desc`: two smooth domains of a vector space which meet exactly
  along the seam, with a bicollar that is a local diffeomorphism, glue to a smooth domain.
* `BordismB.IsGluing.preserves_desc`: the map preserves orientation when `f₁` and `f₂` do.
* `BordismB.IsGluing.exists_isPlanarEmbedding`: a gluing of two planar bordisms is planar, with
  image the union of the two images and the collars of the pieces.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
  {H₁ : Type*} [TopologicalSpace H₁]
  {H₂ : Type*} [TopologicalSpace H₂]
  {H₃ : Type*} [TopologicalSpace H₃]
  {I : ModelWithCorners 𝕜 E H₁} {J : ModelWithCorners 𝕜 F H₂} {K : ModelWithCorners 𝕜 F' H₃}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H₁ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H₂ N]
  {P : Type*} [TopologicalSpace P] [ChartedSpace H₃ P] {n : WithTop ℕ∞}

/-- Right cancellation for smoothness: if `j` is a local diffeomorphism at `w` and `ψ ∘ j` is
smooth at `w`, then `ψ` is smooth at `j w`. -/
theorem contMDiffAt_of_comp_isLocalDiffeomorphAt {j : M → N} {ψ : N → P} {w : M}
    (hj : IsLocalDiffeomorphAt I J n j w) (hψj : ContMDiffAt I K n (ψ ∘ j) w) :
    ContMDiffAt J K n ψ (j w) := by
  have h2 : hj.localInverse (j w) = w := hj.localInverse_left_inv hj.localInverse_mem_target
  have h3 : ContMDiffAt J K n ((ψ ∘ j) ∘ hj.localInverse) (j w) :=
    ContMDiffAt.comp (j w) (by rw [h2]; exact hψj) hj.localInverse_contMDiffAt
  refine h3.congr_of_eventuallyEq ?_
  filter_upwards [hj.localInverse_eventuallyEq_right] with y hy
  change ψ y = ψ (j (hj.localInverse y))
  have hy' : j (hj.localInverse y) = y := hy
  rw [hy']

/-- Lifting smoothness through a local diffeomorphism: a map `f` into `N` that is continuous at
`z`, with `f z = j w` for a local diffeomorphism `j` at `w`, is smooth at `z` as soon as its
composite with the local inverse of `j` is. -/
theorem contMDiffAt_of_localInverse_comp {j : M → N} {w : M}
    (hj : IsLocalDiffeomorphAt I J n j w) {f : P → N} {z : P} (hc : ContinuousAt f z)
    (hz : f z = j w) (hf : ContMDiffAt K I n (hj.localInverse ∘ f) z) :
    ContMDiffAt K J n f z := by
  have h2 : hj.localInverse (j w) = w := hj.localInverse_left_inv hj.localInverse_mem_target
  have hjs : ContMDiffAt I J n j ((hj.localInverse ∘ f) z) := by
    change ContMDiffAt I J n j (hj.localInverse (f z))
    rw [hz, h2]
    exact hj.contMDiffAt
  have h3 : ContMDiffAt K J n (j ∘ (hj.localInverse ∘ f)) z := ContMDiffAt.comp z hjs hf
  refine h3.congr_of_eventuallyEq ?_
  have hs : hj.localInverse.source ∈ 𝓝 (f z) :=
    hj.localInverse.open_source.mem_nhds (hz ▸ hj.localInverse_mem_source)
  filter_upwards [hc hs] with y hy
  exact (hj.localInverse_right_inv hy).symm

end Manifold

namespace BordismB

variable {m : ℕ} {M N P : ClosedOrientedManifold m}

namespace IsGluing

variable {W₁ : BordismB M N} {W₂ : BordismB N P} {X : BordismB M P}
  {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}

section Smooth

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {Y : Type*} [TopologicalSpace Y]
  [ChartedSpace H' Y] {f₁ : W₁.carrier → Y} {f₂ : W₂.carrier → Y}

/-- The map out of a gluing given by two smooth maps which agree along the seam, and whose
bicollar is smooth at the points of the seam, is smooth. -/
theorem contMDiff_desc (h : IsGluing W₁ W₂ X j₁ j₂)
    (hf : ∀ y, f₁ (W₁.outCollar (Manifold.halfLineMk 0, y)) =
      f₂ (W₂.inCollar (Manifold.halfLineMk 0, y)))
    (h₁ : ContMDiff (𝓡∂ (m + 1)) J ∞ f₁) (h₂ : ContMDiff (𝓡∂ (m + 1)) J ∞ f₂)
    (hb : ∀ y : N.carrier,
      ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 m)) J ∞ (bicollar W₁ W₂ f₁ f₂) (0, y)) :
    ContMDiff (𝓡∂ (m + 1)) J ∞ (h.desc f₁ f₂) := by
  have hseam : ∀ y, ContMDiffAt (𝓡∂ (m + 1)) J ∞ (h.desc f₁ f₂)
      (j₁ (W₁.outCollar (Manifold.halfLineMk 0, y))) := by
    intro y
    rw [← h.bicollar_zero y]
    refine Manifold.contMDiffAt_of_comp_isLocalDiffeomorphAt (h.isLocalDiffeomorphAt_bicollar y) ?_
    have hfun : h.desc f₁ f₂ ∘ bicollar W₁ W₂ j₁ j₂ = bicollar W₁ W₂ f₁ f₂ :=
      funext (h.desc_bicollar hf)
    rw [hfun]
    exact hb y
  intro x
  rcases h.exists_eq x with ⟨w, rfl⟩ | ⟨w, rfl⟩
  · by_cases hw : w ∈ W₁.outCollar '' {p | p.1.1 0 = 0}
    · obtain ⟨y, rfl⟩ := (mem_outSeam_iff W₁ w).mp hw
      exact hseam y
    · refine Manifold.contMDiffAt_of_comp_isLocalDiffeomorphAt
        (h.isLocalDiffeomorphAt_left w hw) ?_
      have hfun : h.desc f₁ f₂ ∘ j₁ = f₁ := funext (h.desc_left f₁ f₂)
      rw [hfun]
      exact h₁ w
  · by_cases hw : w ∈ W₂.inCollar '' {p | p.1.1 0 = 0}
    · obtain ⟨y, rfl⟩ := (mem_inSeam_iff W₂ w).mp hw
      have : j₂ (W₂.inCollar (Manifold.halfLineMk 0, y)) =
          j₁ (W₁.outCollar (Manifold.halfLineMk 0, y)) :=
        ((h.eq_iff _ _).mpr ⟨y, rfl, rfl⟩).symm
      rw [this]
      exact hseam y
    · refine Manifold.contMDiffAt_of_comp_isLocalDiffeomorphAt
        (h.isLocalDiffeomorphAt_right w hw) ?_
      have hfun : h.desc f₁ f₂ ∘ j₂ = f₂ := funext (h.desc_right hf)
      rw [hfun]
      exact h₂ w

end Smooth

section Domain

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {ι₁ : W₁.carrier → V} {ι₂ : W₂.carrier → V}

/-- A gluing of two smooth domains of a vector space is a smooth domain: if the two inclusions
meet exactly along the seam and their bicollar is a local diffeomorphism at the points of the
seam, the map out of the gluing which they determine realises it as a smooth domain. -/
theorem isSmoothDomain_desc (h : IsGluing W₁ W₂ X j₁ j₂)
    (h₁ : Manifold.IsSmoothDomain (𝓡∂ (m + 1)) ι₁) (h₂ : Manifold.IsSmoothDomain (𝓡∂ (m + 1)) ι₂)
    (hmeet : ∀ w₁ w₂, ι₁ w₁ = ι₂ w₂ ↔ ∃ y : N.carrier,
      w₁ = W₁.outCollar (Manifold.halfLineMk 0, y) ∧
        w₂ = W₂.inCollar (Manifold.halfLineMk 0, y))
    (hb : ∀ y : N.carrier, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) 𝓘(ℝ, V) ∞
      (bicollar W₁ W₂ ι₁ ι₂) (0, y)) :
    Manifold.IsSmoothDomain (𝓡∂ (m + 1)) (h.desc ι₁ ι₂) := by
  have hf : ∀ y, ι₁ (W₁.outCollar (Manifold.halfLineMk 0, y)) =
      ι₂ (W₂.inCollar (Manifold.halfLineMk 0, y)) := fun y => (hmeet _ _).2 ⟨y, rfl, rfl⟩
  have hinj : Injective (h.desc ι₁ ι₂) :=
    h.injective_desc hf h₁.injective h₂.injective fun w₁ w₂ => (hmeet w₁ w₂).1
  have hsm : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, V) ∞ (h.desc ι₁ ι₂) :=
    h.contMDiff_desc hf h₁.contMDiff h₂.contMDiff fun y => (hb y).contMDiffAt
  have hind : IsInducing (h.desc ι₁ ι₂) :=
    (hsm.continuous.isClosedEmbedding hinj).isInducing
  refine ⟨hinj, hsm, ?_⟩
  intro E' _ _ H' _ J Z _ _ f z₀ hfz
  have hc : ContinuousAt f z₀ := hind.continuousAt_iff.2 hfz.continuousAt
  have hseam : ∀ y, f z₀ = j₁ (W₁.outCollar (Manifold.halfLineMk 0, y)) →
      ContMDiffAt J (𝓡∂ (m + 1)) ∞ f z₀ := by
    intro y hy
    have hB := h.isLocalDiffeomorphAt_bicollar y
    have hy' : f z₀ = bicollar W₁ W₂ j₁ j₂ (0, y) := hy.trans (h.bicollar_zero y).symm
    refine Manifold.contMDiffAt_of_localInverse_comp hB hc hy' ?_
    -- the lift to the bicollar
    have h2 : hB.localInverse (bicollar W₁ W₂ j₁ j₂ (0, y)) = (0, y) :=
      hB.localInverse_left_inv hB.localInverse_mem_target
    have hgc : ContinuousAt (hB.localInverse ∘ f) z₀ := by
      refine ContinuousAt.comp ?_ hc
      rw [hy']
      exact hB.localInverse_contMDiffAt.continuousAt
    have hg0 : (hB.localInverse ∘ f) z₀ = (0, y) := by
      change hB.localInverse (f z₀) = (0, y)
      rw [hy', h2]
    have hs : hB.localInverse.source ∈ 𝓝 (f z₀) :=
      hB.localInverse.open_source.mem_nhds (hy' ▸ hB.localInverse_mem_source)
    have hb' := hb y
    have h3 : (hb'.localInverse ∘ bicollar W₁ W₂ ι₁ ι₂) ∘ (hB.localInverse ∘ f) =ᶠ[𝓝 z₀]
        hB.localInverse ∘ f := by
      have ht : hb'.localInverse.target ∈ 𝓝 ((hB.localInverse ∘ f) z₀) := by
        rw [hg0]
        exact hb'.localInverse.open_target.mem_nhds hb'.localInverse_mem_target
      filter_upwards [hgc ht] with z hz
      exact hb'.localInverse_left_inv hz
    have h4 : (hb'.localInverse ∘ bicollar W₁ W₂ ι₁ ι₂) ∘ (hB.localInverse ∘ f) =ᶠ[𝓝 z₀]
        hb'.localInverse ∘ (h.desc ι₁ ι₂ ∘ f) := by
      filter_upwards [hc hs] with z hz
      change hb'.localInverse (bicollar W₁ W₂ ι₁ ι₂ (hB.localInverse (f z))) =
        hb'.localInverse (h.desc ι₁ ι₂ (f z))
      rw [← h.desc_bicollar hf, hB.localInverse_right_inv hz]
    have h5 : ContMDiffAt J (𝓘(ℝ, ℝ).prod (𝓡 m)) ∞
        (hb'.localInverse ∘ (h.desc ι₁ ι₂ ∘ f)) z₀ := by
      refine ContMDiffAt.comp z₀ ?_ hfz
      have e : (h.desc ι₁ ι₂ ∘ f) z₀ = bicollar W₁ W₂ ι₁ ι₂ (0, y) := by
        change h.desc ι₁ ι₂ (f z₀) = _
        rw [hy', h.desc_bicollar hf]
      rw [e]
      exact hb'.localInverse_contMDiffAt
    exact (h5.congr_of_eventuallyEq h4).congr_of_eventuallyEq h3.symm
  rcases h.exists_eq (f z₀) with ⟨w, hw⟩ | ⟨w, hw⟩
  · by_cases hws : w ∈ W₁.outCollar '' {p | p.1.1 0 = 0}
    · obtain ⟨y, rfl⟩ := (mem_outSeam_iff W₁ w).mp hws
      exact hseam y hw.symm
    · have hj := h.isLocalDiffeomorphAt_left w hws
      refine Manifold.contMDiffAt_of_localInverse_comp hj hc hw.symm ?_
      refine h₁.lift J _ z₀ ?_
      refine hfz.congr_of_eventuallyEq ?_
      have hs : hj.localInverse.source ∈ 𝓝 (f z₀) :=
        hj.localInverse.open_source.mem_nhds (hw ▸ hj.localInverse_mem_source)
      filter_upwards [hc hs] with z hz
      change ι₁ (hj.localInverse (f z)) = h.desc ι₁ ι₂ (f z)
      rw [← h.desc_left ι₁ ι₂, hj.localInverse_right_inv hz]
  · by_cases hws : w ∈ W₂.inCollar '' {p | p.1.1 0 = 0}
    · obtain ⟨y, rfl⟩ := (mem_inSeam_iff W₂ w).mp hws
      refine hseam y (hw.symm.trans ?_)
      exact ((h.eq_iff _ _).mpr ⟨y, rfl, rfl⟩).symm
    · have hj := h.isLocalDiffeomorphAt_right w hws
      refine Manifold.contMDiffAt_of_localInverse_comp hj hc hw.symm ?_
      refine h₂.lift J _ z₀ ?_
      refine hfz.congr_of_eventuallyEq ?_
      have hs : hj.localInverse.source ∈ 𝓝 (f z₀) :=
        hj.localInverse.open_source.mem_nhds (hw ▸ hj.localInverse_mem_source)
      filter_upwards [hc hs] with z hz
      change ι₂ (hj.localInverse (f z)) = h.desc ι₁ ι₂ (f z)
      rw [← h.desc_right hf, hj.localInverse_right_inv hz]

end Domain

section Orientation

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {Y : Type*} [TopologicalSpace Y]
  [ChartedSpace H' Y] [IsManifold J 1 Y] {oY : Manifold.Orientation J Y}
  {f₁ : W₁.carrier → Y} {f₂ : W₂.carrier → Y}

/-- The map out of a gluing given by two orientation-preserving maps which agree along the seam
preserves orientation, provided it is differentiable and the bicollar of the two maps is a local
diffeomorphism at the points of the seam. -/
theorem preserves_desc (h : IsGluing W₁ W₂ X j₁ j₂)
    (hf : ∀ y, f₁ (W₁.outCollar (Manifold.halfLineMk 0, y)) =
      f₂ (W₂.inCollar (Manifold.halfLineMk 0, y)))
    (hd : ∀ x, MDifferentiableAt (𝓡∂ (m + 1)) J (h.desc f₁ f₂) x)
    (ho₁ : W₁.orientation.Preserves oY f₁) (ho₂ : W₂.orientation.Preserves oY f₂)
    (hb : ∀ y : N.carrier, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) J ∞
      (bicollar W₁ W₂ f₁ f₂) (0, y)) :
    X.orientation.Preserves oY (h.desc f₁ f₂) := by
  have hright : ∀ w, w ∉ W₂.inCollar '' {p | p.1.1 0 = 0} →
      X.orientation.PreservesAt oY (h.desc f₁ f₂) (j₂ w) := by
    intro w hw
    refine Manifold.Orientation.PreservesAt.of_comp_right (h.preservesAt_right w hw) ?_
      (hd (j₂ w)) ((h.isLocalDiffeomorphAt_right w hw).mdifferentiableAt (by simp))
    have hfun : h.desc f₁ f₂ ∘ j₂ = f₂ := funext (h.desc_right hf)
    rw [hfun]
    exact ho₂ w
  have hseam : ∀ y, X.orientation.PreservesAt oY (h.desc f₁ f₂)
      (j₁ (W₁.outCollar (Manifold.halfLineMk 0, y))) := by
    intro y
    refine Manifold.Orientation.preservesAt_of_mem_closure_of_isLocalDiffeomorphAt
      (n := ∞) (by simp) (h.isLocalDiffeomorphAt_desc_seam hf y (hb y)) ?_
    refine closure_mono ?_ (h.seam_mem_closure y)
    rintro _ ⟨w, hw, rfl⟩
    exact hright w hw
  intro x
  rcases h.exists_eq x with ⟨w, rfl⟩ | ⟨w, rfl⟩
  · by_cases hw : w ∈ W₁.outCollar '' {p | p.1.1 0 = 0}
    · obtain ⟨y, rfl⟩ := (mem_outSeam_iff W₁ w).mp hw
      exact hseam y
    · refine Manifold.Orientation.PreservesAt.of_comp_right (h.preservesAt_left w hw) ?_
        (hd (j₁ w)) ((h.isLocalDiffeomorphAt_left w hw).mdifferentiableAt (by simp))
      have hfun : h.desc f₁ f₂ ∘ j₁ = f₁ := funext (h.desc_left f₁ f₂)
      rw [hfun]
      exact ho₁ w
  · by_cases hw : w ∈ W₂.inCollar '' {p | p.1.1 0 = 0}
    · obtain ⟨y, rfl⟩ := (mem_inSeam_iff W₂ w).mp hw
      have : j₂ (W₂.inCollar (Manifold.halfLineMk 0, y)) =
          j₁ (W₁.outCollar (Manifold.halfLineMk 0, y)) :=
        ((h.eq_iff _ _).mpr ⟨y, rfl, rfl⟩).symm
      rw [this]
      exact hseam y
    · exact hright w hw

end Orientation

end IsGluing

end BordismB

namespace BordismB

section Planar

variable {M N P : ClosedOrientedManifold 1} {W₁ : BordismB M N} {W₂ : BordismB N P}
  {X : BordismB M P} {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}
  {ι₁ : W₁.carrier → ℂ} {ι₂ : W₂.carrier → ℂ}

/-- **A gluing of planar bordisms is planar.**  Let `X` be a gluing of two bordisms with planar
embeddings which meet exactly along the seam and whose bicollar is a local diffeomorphism at
the points of the seam.  Then `X` has a planar embedding which restricts to the two given ones;
its image is the union of their images, and near the boundary its collars are theirs. -/
theorem IsGluing.exists_isPlanarEmbedding (h : IsGluing W₁ W₂ X j₁ j₂)
    (h₁ : W₁.IsPlanarEmbedding ι₁) (h₂ : W₂.IsPlanarEmbedding ι₂)
    (hmeet : ∀ w₁ w₂, ι₁ w₁ = ι₂ w₂ ↔ ∃ y : N.carrier,
      w₁ = W₁.outCollar (Manifold.halfLineMk 0, y) ∧
        w₂ = W₂.inCollar (Manifold.halfLineMk 0, y))
    (hb : ∀ y : N.carrier, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞
      (bicollar W₁ W₂ ι₁ ι₂) (0, y)) :
    ∃ ι : X.carrier → ℂ, X.IsPlanarEmbedding ι ∧ (∀ w, ι (j₁ w) = ι₁ w) ∧
      (∀ w, ι (j₂ w) = ι₂ w) ∧ range ι = range ι₁ ∪ range ι₂ ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
        ι (X.inCollar p) = ι₁ (W₁.inCollar p)) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × P.carrier, p.1.1 0 < ε →
        ι (X.outCollar p) = ι₂ (W₂.outCollar p) := by
  have hf : ∀ y, ι₁ (W₁.outCollar (Manifold.halfLineMk 0, y)) =
      ι₂ (W₂.inCollar (Manifold.halfLineMk 0, y)) := fun y => (hmeet _ _).2 ⟨y, rfl, rfl⟩
  have hdom := h.isSmoothDomain_desc h₁.isSmoothDomain h₂.isSmoothDomain hmeet hb
  have hpres : X.orientation.Preserves PlanarDomain.planeOrientation (h.desc ι₁ ι₂) :=
    h.preserves_desc hf (fun x => (hdom.contMDiff x).mdifferentiableAt (by simp))
      h₁.preserves h₂.preserves hb
  refine ⟨h.desc ι₁ ι₂, isPlanarEmbedding_iff.2 ⟨hdom, hpres⟩, h.desc_left ι₁ ι₂,
    h.desc_right hf, h.range_desc hf, ?_, ?_⟩
  · obtain ⟨ε, hε, hc⟩ := h.exists_inCollar
    exact ⟨ε, hε, fun p hp => by rw [← hc p hp, h.desc_left]⟩
  · obtain ⟨ε, hε, hc⟩ := h.exists_outCollar
    exact ⟨ε, hε, fun p hp => by rw [← hc p hp, h.desc_right hf]⟩

end Planar

end BordismB
