/-
Tower pairs from the data of one of their two domains, and the slices of the other one.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.Proofs.OutsideHomology

/-!
# Transporting tower data

The second tower domain of a pair is determined by the first and the two maps of the directions:
its functions are those of the first carried by the maps, capped at `3` off the slabs.  Its slices
are homeomorphic to those of the first, compatibly with their inclusions, so they satisfy the
hypotheses on connectedness and homology as soon as those of the first do.

## Main definitions and results

* `FarFloer.HaydenSundberg.transport`: a capped function carried by a map of the directions.
* `FarFloer.HaydenSundberg.IsTowerTransport.isTowerPair`: the pair of the carried functions.
* `FarFloer.HaydenSundberg.IsTowerPair.domain_homology_of_slices'`: the second domain.
-/

open AlgebraicTopology CategoryTheory Set Metric Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarFloer.HaydenSundberg

open SingularHomology
open SimplyConnectedFour.Forms (H₂)

/-- The four-dimensional Euclidean space, in which the ball lies. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The first integral homology functor. -/
private abbrev F₁ : TopCat.{0} ⥤ ModuleCat.{0} ℤ :=
  (singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))

/-- A set of directions. -/
private abbrev dirs (F : E4 → ℝ) (c : ℝ) : Set E4 :=
  sphere (0 : E4) 1 ∩ {u | F u < c}

/-- The value `t`, replaced smoothly by `3` between `2 + δ` and `2 + 2 * δ`. -/
def capThree (δ t : ℝ) : ℝ :=
  blend (sliceStep (2 + δ) (2 + 2 * δ) t) t 3

section cap

variable {δ t : ℝ} (hδ : 0 < δ)

include hδ in
/-- Below `2 + δ` nothing is capped. -/
theorem capThree_of_le (ht : t ≤ 2 + δ) : capThree δ t = t := by
  rw [capThree, sliceStep_eq_zero (by linarith) ht, blend_zero]

include hδ in
/-- Above `2 + 2 * δ` the value is `3`. -/
theorem capThree_eq_three (ht : 2 + 2 * δ ≤ t) : capThree δ t = 3 := by
  rw [capThree, sliceStep_eq_one (by linarith) ht, blend_one]

/-- Above `2 + δ` the capped value stays there. -/
theorem le_capThree (hδ' : δ ≤ 1) (ht : 2 + δ ≤ t) : 2 + δ ≤ capThree δ t :=
  le_blend_of_le (sliceStep_nonneg _ _ _) (sliceStep_le_one _ _ _) ht (by linarith)

include hδ in
/-- Capping keeps the values below `2 + δ` and only them. -/
theorem lt_of_capThree_lt (hδ' : δ ≤ 1) (ht : capThree δ t < 2 + δ) :
    t < 2 + δ ∧ capThree δ t = t := by
  have h : t < 2 + δ := lt_of_not_ge fun h => not_lt.2 (le_capThree hδ' h) ht
  exact ⟨h, capThree_of_le hδ h.le⟩

include hδ in
/-- Capped values stay between `0` and `4`. -/
theorem capThree_mem_Ioo (hδ' : δ ≤ 1) (ht : t ∈ Ioo (0 : ℝ) 4) :
    capThree δ t ∈ Ioo (0 : ℝ) 4 := by
  rcases le_total t (2 + δ) with h | h
  · rwa [capThree_of_le hδ h]
  · exact ⟨by linarith [le_capThree hδ' h],
      (blend_le_of_le (sliceStep_nonneg _ _ _) (sliceStep_le_one _ _ _) (le_max_left t 3)
        (le_max_right t 3)).trans_lt (max_lt ht.2 (by norm_num))⟩

/-- Capping is smooth. -/
theorem contDiff_capThree : ContDiff ℝ ∞ (capThree δ) :=
  ((contDiff_const.sub contDiff_sliceStep).mul contDiff_id).add
    (contDiff_sliceStep.mul contDiff_const)

end cap

/-- Two maps that are inverse to each other and continuous on two sets give a homeomorphism. -/
def homeomorphOfInvOn {A B : Set E4} (f f' : E4 → E4) (hf : MapsTo f A B)
    (hf' : MapsTo f' B A) (hcf : ContinuousOn f A) (hcf' : ContinuousOn f' B)
    (h₁ : LeftInvOn f' f A) (h₂ : LeftInvOn f f' B) : A ≃ₜ B where
  toFun x := ⟨f x, hf x.2⟩
  invFun y := ⟨f' y, hf' y.2⟩
  left_inv x := Subtype.ext (h₁ x.2)
  right_inv y := Subtype.ext (h₂ y.2)
  continuous_toFun := (continuousOn_iff_continuous_domRestrict.1 hcf).subtype_mk _
  continuous_invFun := (continuousOn_iff_continuous_domRestrict.1 hcf').subtype_mk _

/-- Generation of the first homology by two subsets passes along compatible homeomorphisms. -/
theorem exists_add_eq_of_homeomorph {G G' A A' B B' : Set E4} {hA : A ⊆ G} {hB : B ⊆ G}
    {hA' : A' ⊆ G'} {hB' : B' ⊆ G'} (ΦG : G ≃ₜ G') (ΦA : A ≃ₜ A') (ΦB : B ≃ₜ B')
    (hcA : ∀ a, (ΦA a : E4) = ΦG (Set.inclusion hA a))
    (hcB : ∀ b, (ΦB b : E4) = ΦG (Set.inclusion hB b))
    (hgen : ∀ x, ∃ a b, (F₁.map (subspaceInclusion hA)).hom a +
      (F₁.map (subspaceInclusion hB)).hom b = x) (x : F₁.obj (TopCat.of G')) :
    ∃ a b, (F₁.map (subspaceInclusion hA')).hom a + (F₁.map (subspaceInclusion hB')).hom b = x := by
  let eG := (F₁.mapIso (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _) ΦG)).toLinearEquiv
  obtain ⟨a, b, hab⟩ := hgen (eG.symm x)
  refine ⟨(F₁.map (TopCat.ofHom (ΦA : C(A, A')))).hom a,
    (F₁.map (TopCat.ofHom (ΦB : C(B, B')))).hom b, ?_⟩
  have h₁ : subspaceInclusion hA ≫ TopCat.ofHom (ΦG : C(G, G')) =
      TopCat.ofHom (ΦA : C(A, A')) ≫ subspaceInclusion hA' :=
    TopCat.hom_ext (ContinuousMap.ext fun y => Subtype.ext (hcA y).symm)
  have h₂ : subspaceInclusion hB ≫ TopCat.ofHom (ΦG : C(G, G')) =
      TopCat.ofHom (ΦB : C(B, B')) ≫ subspaceInclusion hB' :=
    TopCat.hom_ext (ContinuousMap.ext fun y => Subtype.ext (hcB y).symm)
  rw [← eG.apply_symm_apply x, ← hab, map_add]
  show _ = (F₁.map (TopCat.ofHom (ΦG : C(G, G')))).hom _ +
    (F₁.map (TopCat.ofHom (ΦG : C(G, G')))).hom _
  rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply, ← ModuleCat.comp_apply,
    ← ModuleCat.comp_apply, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp,
    ← Functor.map_comp, h₁, h₂]

open scoped Classical in
/-- The capped function `F` carried by the map of directions whose inverse, on `U'`, is `χ'`. -/
def transport (δ : ℝ) (U' : Set E4) (χ' : E4 → E4) (F : E4 → ℝ) (u : E4) : ℝ :=
  if sliceDir u ∈ U' then capThree δ (F (χ' (sliceDir u))) else 3

/-- Maps of the directions that are inverse to each other on two open sets of them. -/
structure IsDirDiffeo (U U' : Set E4) (χ χ' : E4 → E4) : Prop where
  /-- The source is open. -/
  isOpen : IsOpen U
  /-- The target is open. -/
  isOpen' : IsOpen U'
  /-- The map. -/
  map : ∀ u, ‖u‖ = 1 → u ∈ U → ‖χ u‖ = 1 ∧ χ u ∈ U' ∧ χ' (χ u) = u ∧ ContDiffAt ℝ ∞ χ u
  /-- The inverse. -/
  map' : ∀ u, ‖u‖ = 1 → u ∈ U' → ‖χ' u‖ = 1 ∧ χ' u ∈ U ∧ χ (χ' u) = u ∧ ContDiffAt ℝ ∞ χ' u

namespace IsDirDiffeo

variable {δ : ℝ} {U U' : Set E4} {χ χ' : E4 → E4} {F : E4 → ℝ}

/-- At a unit vector of the target the carried function is the capped one. -/
theorem transport_apply {u : E4} (hu : ‖u‖ = 1) (h : u ∈ U') :
    transport δ U' χ' F u = capThree δ (F (χ' u)) := by
  rw [transport, sliceDir_of_norm hu, if_pos h]

/-- Off the target it is `3`. -/
theorem transport_of_notMem {u : E4} (hu : ‖u‖ = 1) (h : u ∉ U') :
    transport δ U' χ' F u = 3 := by
  rw [transport, sliceDir_of_norm hu, if_neg h]

variable (H : IsDirDiffeo U U' χ χ')

include H in
/-- A carried function below `2 + δ` has its point in the target, and is not capped there. -/
theorem of_transport_lt (hδ : 0 < δ) (hδ' : δ ≤ 1/4) {u : E4} (hu : ‖u‖ = 1)
    (h : transport δ U' χ' F u < 2 + δ) :
    u ∈ U' ∧ F (χ' u) < 2 + δ ∧ transport δ U' χ' F u = F (χ' u) ∧ ‖χ' u‖ = 1 ∧ χ' u ∈ U ∧
      χ (χ' u) = u := by
  have hU : u ∈ U' := by
    by_contra hn
    rw [transport_of_notMem hu hn] at h
    linarith
  rw [transport_apply hu hU] at h ⊢
  obtain ⟨a, b⟩ := lt_of_capThree_lt hδ (by linarith) h
  obtain ⟨c, d, e, -⟩ := H.map' u hu hU
  exact ⟨hU, a, b, c, d, e⟩

include H in
/-- Below `2 + δ` the carried function takes at the image the value at the point. -/
theorem transport_map (hδ : 0 < δ) {u : E4} (hu : ‖u‖ = 1) (h : u ∈ U) (hF : F u ≤ 2 + δ) :
    transport δ U' χ' F (χ u) = F u := by
  obtain ⟨a, b, c, -⟩ := H.map u hu h
  rw [transport_apply a b, c, capThree_of_le hδ hF]

include H in
/-- The carried function is smooth along the sphere. -/
theorem contDiffAt_transport (hδ : 0 < δ) (hF : ∀ u, ‖u‖ = 1 → ContDiffAt ℝ ∞ F u)
    (hsub : ∀ u, ‖u‖ = 1 → F u ≤ 2 + 2 * δ → u ∈ U) {u : E4} (hu : ‖u‖ = 1) :
    ContDiffAt ℝ ∞ (transport δ U' χ' F) u := by
  have h0 : u ≠ 0 := fun h => by simp [h] at hu
  have hd : sliceDir u = u := sliceDir_of_norm hu
  by_cases hU : u ∈ U'
  · obtain ⟨hn, -, -, hc⟩ := H.map' u hu hU
    have hc' : ContDiffAt ℝ ∞ (F ∘ χ' ∘ sliceDir) u := ContDiffAt.comp u
      (by rw [Function.comp_apply, hd]; exact hF _ hn)
      (ContDiffAt.comp u (by rw [hd]; exact hc) (contDiffAt_sliceDir h0))
    refine ((contDiff_capThree (δ := δ)).contDiffAt.comp u hc').congr_of_eventuallyEq ?_
    filter_upwards [(contDiffAt_sliceDir h0).continuousAt.preimage_mem_nhds
      (hd.symm ▸ H.isOpen'.mem_nhds hU)] with z (hz : sliceDir z ∈ U')
    exact if_pos hz
  · have hFc : ContinuousOn F (sphere 0 1) := fun z hz =>
      (hF z (mem_sphere_zero_iff_norm.1 hz)).continuousAt.continuousWithinAt
    have hS : IsCompact (sphere (0 : E4) 1 ∩ F ⁻¹' Iic (2 + 2 * δ)) :=
      (isCompact_sphere _ _).of_isClosed_subset
        (hFc.preimage_isClosed_of_isClosed isClosed_sphere isClosed_Iic) inter_subset_left
    have hK : IsClosed (χ '' (sphere (0 : E4) 1 ∩ F ⁻¹' Iic (2 + 2 * δ))) :=
      (hS.image_of_continuousOn fun z ⟨hz, hz'⟩ => (H.map z (mem_sphere_zero_iff_norm.1 hz)
        (hsub z (mem_sphere_zero_iff_norm.1 hz) hz')).2.2.2.continuousAt.continuousWithinAt)
        |>.isClosed
    have hn : sliceDir u ∉ χ '' (sphere (0 : E4) 1 ∩ F ⁻¹' Iic (2 + 2 * δ)) := by
      rw [hd]
      rintro ⟨z, ⟨hz, hz'⟩, rfl⟩
      exact hU (H.map z (mem_sphere_zero_iff_norm.1 hz)
        (hsub z (mem_sphere_zero_iff_norm.1 hz) hz')).2.1
    refine (contDiffAt_const (c := (3 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(contDiffAt_sliceDir h0).continuousAt.preimage_mem_nhds
      (hK.isOpen_compl.mem_nhds hn), isOpen_ne.mem_nhds h0] with z (hz : sliceDir z ∉ _) hz0
    simp only [transport]
    split_ifs with hU'
    · refine capThree_eq_three hδ (le_of_not_ge fun hle => hz ?_)
      obtain ⟨a, -, b, -⟩ := H.map' _ (norm_sliceDir hz0) hU'
      exact ⟨_, ⟨mem_sphere_zero_iff_norm.2 a, hle⟩, b⟩
    · rfl

include H in
/-- A regular value below `2 + δ` is regular for the carried function. -/
theorem fderiv_transport_ne_zero (hδ : 0 < δ) (hδ' : δ ≤ 1/4)
    (hF : ∀ u, ‖u‖ = 1 → ContDiffAt ℝ ∞ F u) (hsub : ∀ u, ‖u‖ = 1 → F u ≤ 2 + 2 * δ → u ∈ U)
    {u : E4} (hu : ‖u‖ = 1) (hlt : transport δ U' χ' F u < 2 + δ)
    (hreg : fderiv ℝ (F ∘ sliceDir) (χ' u) ≠ 0) :
    fderiv ℝ (transport δ U' χ' F ∘ sliceDir) u ≠ 0 := by
  obtain ⟨hU', hlt', -, hv, hvU, hχ⟩ := H.of_transport_lt hδ hδ' hu hlt
  have hv0 : χ' u ≠ 0 := fun h => by simp [h] at hv
  have hvd : sliceDir (χ' u) = χ' u := sliceDir_of_norm hv
  intro h0
  have hcT : ContDiffAt ℝ ∞ (transport δ U' χ' F ∘ sliceDir) ((χ ∘ sliceDir) (χ' u)) := by
    rw [Function.comp_apply, hvd, hχ]
    exact ContDiffAt.comp u
      (by rw [sliceDir_of_norm hu]; exact H.contDiffAt_transport hδ hF hsub hu)
      (contDiffAt_sliceDir (fun h => by simp [h] at hu))
  have hcχ : ContDiffAt ℝ ∞ (χ ∘ sliceDir) (χ' u) :=
    ContDiffAt.comp (χ' u) (by rw [hvd]; exact (H.map _ hv hvU).2.2.2) (contDiffAt_sliceDir hv0)
  have he : F ∘ sliceDir =ᶠ[𝓝 (χ' u)]
      (transport δ U' χ' F ∘ sliceDir) ∘ (χ ∘ sliceDir) := by
    filter_upwards [(contDiffAt_sliceDir hv0).continuousAt.preimage_mem_nhds
        (hvd.symm ▸ H.isOpen.mem_nhds hvU),
      ((hF _ hv).continuousAt.comp_of_eq (contDiffAt_sliceDir hv0).continuousAt
        hvd).preimage_mem_nhds
        (Iio_mem_nhds (show F (sliceDir (χ' u)) < 2 + δ by rw [hvd]; exact hlt')),
      isOpen_ne.mem_nhds hv0] with z (hz : sliceDir z ∈ U) (hz' : F (sliceDir z) < 2 + δ) hz0
    simp only [Function.comp_apply]
    rw [sliceDir_of_norm (H.map _ (norm_sliceDir hz0) hz).1,
      H.transport_map hδ (norm_sliceDir hz0) hz hz'.le]
  apply hreg
  rw [he.fderiv_eq, fderiv_comp _ (hcT.differentiableAt (by simp))
    (hcχ.differentiableAt (by simp)), Function.comp_apply, hvd, hχ, h0,
    ContinuousLinearMap.zero_comp]

include H in
/-- Below a level up to `2` the directions of a function and of the carried one correspond. -/
theorem exists_homeomorph_dirs (hδ : 0 < δ) (hδ' : δ ≤ 1/4)
    (hsub : ∀ u, ‖u‖ = 1 → F u ≤ 2 + 2 * δ → u ∈ U) {c : ℝ} (hc : c ≤ 2) :
    ∃ Φ : dirs F c ≃ₜ dirs (transport δ U' χ' F) c,
      ∀ u, (Φ u : E4) = χ u ∧ χ' (χ u) = u := by
  have hU : ∀ {u}, u ∈ dirs F c → ‖u‖ = 1 ∧ u ∈ U ∧ F u ≤ 2 + δ := fun {u} hu => by
    have hu' : F u < c := hu.2
    exact ⟨mem_sphere_zero_iff_norm.1 hu.1,
      hsub u (mem_sphere_zero_iff_norm.1 hu.1) (by linarith), by linarith⟩
  have hU' : ∀ {u}, u ∈ dirs (transport δ U' χ' F) c →
      ‖u‖ = 1 ∧ transport δ U' χ' F u < 2 + δ := fun {u} hu =>
    ⟨mem_sphere_zero_iff_norm.1 hu.1,
      by linarith [show transport δ U' χ' F u < c from hu.2]⟩
  refine ⟨homeomorphOfInvOn χ χ' (fun u hu => ?_) (fun u hu => ?_) (fun u hu => ?_) (fun u hu => ?_)
    (fun u hu => (H.map u (hU hu).1 (hU hu).2.1).2.2.1)
    (fun u hu => (H.of_transport_lt hδ hδ' (hU' hu).1 (hU' hu).2).2.2.2.2.2), fun u =>
    ⟨rfl, (H.map u (hU u.2).1 (hU u.2).2.1).2.2.1⟩⟩
  · obtain ⟨a, b, c⟩ := hU hu
    refine ⟨mem_sphere_zero_iff_norm.2 (H.map u a b).1, ?_⟩
    show transport δ U' χ' F (χ u) < _
    rw [H.transport_map hδ a b c]
    exact hu.2
  · obtain ⟨-, -, ev, hn, -⟩ := H.of_transport_lt hδ hδ' (hU' hu).1 (hU' hu).2
    refine ⟨mem_sphere_zero_iff_norm.2 hn, ?_⟩
    show F (χ' u) < _
    rw [← ev]
    exact hu.2
  · exact (H.map u (hU hu).1 (hU hu).2.1).2.2.2.continuousAt.continuousWithinAt
  · exact (H.map' u (hU' hu).1 (H.of_transport_lt hδ hδ' (hU' hu).1 (hU' hu).2).1).2.2.2
      |>.continuousAt.continuousWithinAt

include H in
/-- The inverse maps. -/
theorem symm : IsDirDiffeo U' U χ' χ where
  isOpen := H.isOpen'
  isOpen' := H.isOpen
  map := H.map'
  map' := H.map

include H in
/-- Composite maps. -/
theorem trans {W : Set E4} {η η' : E4 → E4} (K : IsDirDiffeo U' W η η') :
    IsDirDiffeo U W (η ∘ χ) (χ' ∘ η') where
  isOpen := H.isOpen
  isOpen' := K.isOpen'
  map u hu hU := by
    obtain ⟨a, b, c, d⟩ := H.map u hu hU
    obtain ⟨a', b', c', d'⟩ := K.map _ a b
    exact ⟨a', b', (congrArg χ' c').trans c, d'.comp u d⟩
  map' u hu hW := by
    obtain ⟨a, b, c, d⟩ := K.map' u hu hW
    obtain ⟨a', b', c', d'⟩ := H.map' _ a b
    exact ⟨a', b', (congrArg η c').trans c, d'.comp u d⟩

end IsDirDiffeo

/-- The data of one tower domain and the two maps of its slices onto those of another. -/
structure IsTowerTransport (δ : ℝ) (e k g h : E4 → ℝ) (U U' V V' : Set E4)
    (χ χ' ψ ψ' : E4 → E4) : Prop where
  /-- The margin is positive. -/
  pos : 0 < δ
  /-- The margin is small. -/
  small : δ ≤ 1/4
  /-- The functions are smooth along the sphere. -/
  contDiff : ∀ u, ‖u‖ = 1 → ∀ F ∈ [e, k, g, h], ContDiffAt ℝ ∞ F u
  /-- The values lie between `0` and `4`. -/
  range : ∀ u, ‖u‖ = 1 → ∀ F ∈ [e, k, g, h], F u ∈ Ioo (0 : ℝ) 4
  /-- The levels `1` and `2` are regular. -/
  regular : ∀ u, ‖u‖ = 1 → ∀ F ∈ [e, k, g], F u = 1 ∨ F u = 2 → fderiv ℝ (F ∘ sliceDir) u ≠ 0
  /-- The outer column is regular. -/
  regular_top : ∀ u, ‖u‖ = 1 → h u = 1 → fderiv ℝ (h ∘ sliceDir) u ≠ 0
  /-- On the middle column the inner functions and the maps agree. -/
  low : ∀ u, ‖u‖ = 1 → e u < 1 + δ ∨ k u < 1 + δ → e u = k u ∧ χ u = ψ u
  /-- Near the boundary of the outer slab the two functions of it agree. -/
  mid : ∀ u, ‖u‖ = 1 →
    g u = k u ∨ (g u ≤ 2 - δ ∧ k u ≤ 2 - δ) ∨ (2 + δ ≤ g u ∧ 2 + δ ≤ k u)
  /-- On the outer column nothing moves. -/
  top : ∀ u, ‖u‖ = 1 → g u < 1 + δ ∨ h u < 1 + δ → g u = h u ∧ ψ u = u
  /-- The inner map. -/
  inner : IsDirDiffeo U U' χ χ'
  /-- The inner map is defined on the inner slab. -/
  inner_subset : ∀ u, ‖u‖ = 1 → e u ≤ 2 + 2 * δ → u ∈ U
  /-- The outer map. -/
  outer : IsDirDiffeo V V' ψ ψ'
  /-- The outer map is defined on the outer slab. -/
  outer_subset : ∀ u, ‖u‖ = 1 → g u ≤ 2 + 2 * δ ∨ k u ≤ 2 + 2 * δ → u ∈ V

/-- **A tower pair from one side**: the second functions are carried by the two maps. -/
theorem IsTowerTransport.isTowerPair {δ : ℝ} {e k g h : E4 → ℝ} {U U' V V' : Set E4}
    {χ χ' ψ ψ' : E4 → E4} (H : IsTowerTransport δ e k g h U U' V V' χ χ' ψ ψ') :
    IsTowerPair δ e (transport δ U' χ' e) k (transport δ V' ψ' k) g (transport δ V' ψ' g) h
      χ χ' ψ ψ' := by
  have hδ := H.pos
  have hδ' := H.small
  have he : ∀ u, ‖u‖ = 1 → ContDiffAt ℝ ∞ e u := fun u hu => H.contDiff u hu e (by simp)
  have hk : ∀ u, ‖u‖ = 1 → ContDiffAt ℝ ∞ k u := fun u hu => H.contDiff u hu k (by simp)
  have hg : ∀ u, ‖u‖ = 1 → ContDiffAt ℝ ∞ g u := fun u hu => H.contDiff u hu g (by simp)
  have hsk : ∀ u, ‖u‖ = 1 → k u ≤ 2 + 2 * δ → u ∈ V := fun u hu h => H.outer_subset u hu (Or.inr h)
  have hsg : ∀ u, ‖u‖ = 1 → g u ≤ 2 + 2 * δ → u ∈ V := fun u hu h => H.outer_subset u hu (Or.inl h)
  have hrange : ∀ {U' : Set E4} {U χ χ'} (_ : IsDirDiffeo U U' χ χ') {F : E4 → ℝ},
      (∀ u, ‖u‖ = 1 → F u ∈ Ioo (0 : ℝ) 4) →
      ∀ u, ‖u‖ = 1 → transport δ U' χ' F u ∈ Ioo (0 : ℝ) 4 := fun {U'} _ _ χ' D F hF u hu => by
    by_cases hU : u ∈ U'
    · rw [IsDirDiffeo.transport_apply hu hU]
      exact capThree_mem_Ioo hδ (by linarith) (hF _ (D.map' u hu hU).1)
    · rw [IsDirDiffeo.transport_of_notMem hu hU]
      norm_num
  -- below `1 + δ` the maps agree, and the functions with them
  have low' : ∀ u, ‖u‖ = 1 →
      transport δ U' χ' e u < 1 + δ ∨ transport δ V' ψ' k u < 1 + δ →
      transport δ U' χ' e u = transport δ V' ψ' k u ∧ χ' u = ψ' u := by
    rintro u hu (hlt | hlt)
    · obtain ⟨-, -, ev, hv, -, hχ⟩ := H.inner.of_transport_lt hδ hδ' hu (by linarith)
      obtain ⟨hek, hm⟩ := H.low _ hv (Or.inl (by linarith))
      have hV : χ' u ∈ V := hsk _ hv (by linarith)
      have huv : ψ (χ' u) = u := hm ▸ hχ
      have hψ' : ψ' u = χ' u := by
        conv_lhs => rw [← huv]
        exact (H.outer.map _ hv hV).2.2.1
      refine ⟨?_, hψ'.symm⟩
      rw [ev, hek]
      conv_rhs => rw [← huv]
      exact (H.outer.transport_map hδ hv hV (by linarith)).symm
    · obtain ⟨-, -, ev, hv, -, hψ⟩ := H.outer.of_transport_lt hδ hδ' hu (by linarith)
      obtain ⟨hek, hm⟩ := H.low _ hv (Or.inr (by linarith))
      have hU : ψ' u ∈ U := H.inner_subset _ hv (by linarith)
      have huv : χ (ψ' u) = u := hm.trans hψ
      have hχ' : χ' u = ψ' u := by
        conv_lhs => rw [← huv]
        exact (H.inner.map _ hv hU).2.2.1
      refine ⟨?_, hχ'⟩
      rw [ev, ← hek]
      conv_lhs => rw [← huv]
      exact H.inner.transport_map hδ hv hU (by linarith)
  have top' : ∀ u, ‖u‖ = 1 → g u < 1 + δ ∨ transport δ V' ψ' g u < 1 + δ ∨ h u < 1 + δ →
      g u = h u ∧ transport δ V' ψ' g u = h u ∧ ψ u = u ∧ ψ' u = u := by
    intro u hu hlt
    obtain ⟨h₁, h₂⟩ : g u < 1 + δ ∧ g u = h u ∧ ψ u = u := by
      rcases hlt with hlt | hlt | hlt
      · exact ⟨hlt, H.top u hu (Or.inl hlt)⟩
      · obtain ⟨-, -, ev, hv, -, hψ⟩ := H.outer.of_transport_lt hδ hδ' hu (by linarith)
        obtain ⟨a, b⟩ := H.top _ hv (Or.inl (by linarith))
        rw [show ψ' u = u from b.symm.trans hψ] at ev a b
        exact ⟨by linarith, a, b⟩
      · obtain ⟨a, b⟩ := H.top u hu (Or.inr hlt)
        exact ⟨by linarith, a, b⟩
    have hV : u ∈ V := hsg u hu (by linarith)
    have hψ' : ψ' u = u := by
      conv_lhs => rw [← h₂.2]
      exact (H.outer.map u hu hV).2.2.1
    refine ⟨h₂.1, ?_, h₂.2, hψ'⟩
    rw [← h₂.1]
    conv_lhs => rw [← h₂.2]
    exact H.outer.transport_map hδ hu hV (by linarith)
  have mid' : ∀ u, ‖u‖ = 1 →
      transport δ V' ψ' g u = transport δ V' ψ' k u ∨
      (transport δ V' ψ' g u ≤ 2 - δ ∧ transport δ V' ψ' k u ≤ 2 - δ) ∨
      (2 + δ ≤ transport δ V' ψ' g u ∧ 2 + δ ≤ transport δ V' ψ' k u) := fun u hu => by
    by_cases hV : u ∈ V'
    · rw [IsDirDiffeo.transport_apply hu hV, IsDirDiffeo.transport_apply hu hV]
      rcases H.mid _ (H.outer.map' u hu hV).1 with a | ⟨a, b⟩ | ⟨a, b⟩
      · exact Or.inl (by rw [a])
      · exact Or.inr (Or.inl ⟨by rw [capThree_of_le hδ (by linarith)]; exact a,
          by rw [capThree_of_le hδ (by linarith)]; exact b⟩)
      · exact Or.inr (Or.inr ⟨le_capThree (by linarith) a, le_capThree (by linarith) b⟩)
    · exact Or.inl (by
        rw [IsDirDiffeo.transport_of_notMem hu hV, IsDirDiffeo.transport_of_notMem hu hV])
  refine
    { pos := hδ, contDiff := ?_, range := ?_, regular := ?_, regular_top := H.regular_top,
      low := H.low, low' := low', mid := H.mid, mid' := mid', top := top', map := ?_, map' := ?_,
      map_mid := ?_, map_mid' := ?_ }
  · intro u hu F hF
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
    rcases hF with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [he u hu, H.inner.contDiffAt_transport hδ he H.inner_subset hu, hk u hu,
      H.outer.contDiffAt_transport hδ hk hsk hu, hg u hu,
      H.outer.contDiffAt_transport hδ hg hsg hu, H.contDiff u hu F (by simp)]
  · intro u hu F hF
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
    rcases hF with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [H.range u hu F (by simp), hrange H.inner (fun v hv => H.range v hv e (by simp)) u hu,
      H.range u hu F (by simp), hrange H.outer (fun v hv => H.range v hv k (by simp)) u hu,
      H.range u hu F (by simp), hrange H.outer (fun v hv => H.range v hv g (by simp)) u hu,
      H.range u hu F (by simp)]
  · intro u hu F hF hval
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
    have hlt : F u < 2 + δ := by rcases hval with a | a <;> linarith
    rcases hF with rfl | rfl | rfl | rfl | rfl | rfl
    · exact H.regular u hu F (by simp) hval
    · obtain ⟨-, -, ev, hv, -⟩ := H.inner.of_transport_lt hδ hδ' hu hlt
      rw [ev] at hval
      exact H.inner.fderiv_transport_ne_zero hδ hδ' he H.inner_subset hu hlt
        (H.regular _ hv e (by simp) hval)
    · exact H.regular u hu F (by simp) hval
    · obtain ⟨-, -, ev, hv, -⟩ := H.outer.of_transport_lt hδ hδ' hu hlt
      rw [ev] at hval
      exact H.outer.fderiv_transport_ne_zero hδ hδ' hk hsk hu hlt
        (H.regular _ hv k (by simp) hval)
    · exact H.regular u hu F (by simp) hval
    · obtain ⟨-, -, ev, hv, -⟩ := H.outer.of_transport_lt hδ hδ' hu hlt
      rw [ev] at hval
      exact H.outer.fderiv_transport_ne_zero hδ hδ' hg hsg hu hlt
        (H.regular _ hv g (by simp) hval)
  · intro u hu hlt
    have hU := H.inner_subset u hu (by linarith)
    obtain ⟨a, -, c, d⟩ := H.inner.map u hu hU
    exact ⟨a, H.inner.transport_map hδ hu hU hlt.le, c, d⟩
  · intro u hu hlt
    obtain ⟨hU, -, ev, a, -, c⟩ := H.inner.of_transport_lt hδ hδ' hu hlt
    exact ⟨a, ev.symm, c, (H.inner.map' u hu hU).2.2.2⟩
  · intro u hu hlt
    have hV := H.outer_subset u hu (hlt.imp (fun h => by linarith) fun h => by linarith)
    obtain ⟨a, b, c, d⟩ := H.outer.map u hu hV
    have hgk : g u ≤ 2 + δ ∧ k u ≤ 2 + δ ∨ g u = k u := by
      rcases H.mid u hu with e | ⟨e, f⟩ | ⟨e, f⟩
      · exact Or.inr e
      · exact Or.inl ⟨by linarith, by linarith⟩
      · rcases hlt with h | h <;> linarith
    obtain ⟨e₁, e₂⟩ : g u ≤ 2 + δ ∧ k u ≤ 2 + δ := by
      rcases hgk with e | e
      · exact e
      · rcases hlt with h | h <;> constructor <;> linarith
    exact ⟨a, H.outer.transport_map hδ hu hV e₁, H.outer.transport_map hδ hu hV e₂, c, d⟩
  · intro u hu hlt
    obtain ⟨hV, e₁, e₂⟩ : u ∈ V' ∧ g (ψ' u) ≤ 2 + δ ∧ k (ψ' u) ≤ 2 + δ := by
      obtain ⟨hV, hl⟩ : u ∈ V' ∧ (g (ψ' u) < 2 + δ ∨ k (ψ' u) < 2 + δ) := by
        rcases hlt with h | h
        · obtain ⟨a, b, -⟩ := H.outer.of_transport_lt hδ hδ' hu h
          exact ⟨a, Or.inl b⟩
        · obtain ⟨a, b, -⟩ := H.outer.of_transport_lt hδ hδ' hu h
          exact ⟨a, Or.inr b⟩
      refine ⟨hV, ?_⟩
      rcases H.mid _ (H.outer.map' u hu hV).1 with a | ⟨a, b⟩ | ⟨a, b⟩
      · rcases hl with h | h <;> constructor <;> linarith
      · constructor <;> linarith
      · rcases hl with h | h <;> linarith
    obtain ⟨a, -, c, d⟩ := H.outer.map' u hu hV
    exact ⟨a, by rw [IsDirDiffeo.transport_apply hu hV, capThree_of_le hδ e₁],
      by rw [IsDirDiffeo.transport_apply hu hV, capThree_of_le hδ e₂], c, d⟩

namespace IsTowerPair

variable {δ : ℝ} {e e' k k' g g' h : E4 → ℝ} {χ χ' ψ ψ' : E4 → E4}
  (H : IsTowerPair δ e e' k k' g g' h χ χ' ψ ψ')

include H in
/-- The inner map carries the inner slab onto the other one. -/
theorem mapsTo_inner : MapsTo χ (dirs e 2) (dirs e' 2) ∧ ContinuousOn χ (dirs e 2) ∧
    LeftInvOn χ' χ (dirs e 2) := by
  have hd : ∀ {u}, u ∈ dirs e 2 → ‖u‖ = 1 ∧ e u < 2 + δ := fun hu =>
    ⟨mem_sphere_zero_iff_norm.1 hu.1, by linarith [show e _ < 2 from hu.2, H.pos]⟩
  refine ⟨fun u hu => ?_, fun u hu => ?_, fun u hu => (H.map u (hd hu).1 (hd hu).2).2.2.1⟩
  · obtain ⟨a, b, -⟩ := H.map u (hd hu).1 (hd hu).2
    exact ⟨mem_sphere_zero_iff_norm.2 a, show e' (χ u) < 2 by rw [b]; exact hu.2⟩
  · exact (H.map u (hd hu).1 (hd hu).2).2.2.2.continuousAt.continuousWithinAt

include H in
/-- The outer map carries the outer slab and the middle column onto the others, and is the inner
one on the middle column. -/
theorem mapsTo_outer : MapsTo ψ (dirs g 2) (dirs g' 2) ∧ ContinuousOn ψ (dirs g 2) ∧
    LeftInvOn ψ' ψ (dirs g 2) ∧ MapsTo ψ (dirs k 1) (dirs k' 1) ∧ EqOn χ ψ (dirs k 1) := by
  have hd : ∀ {u}, u ∈ dirs g 2 → ‖u‖ = 1 ∧ (g u < 2 + δ ∨ k u < 2 + δ) := fun hu =>
    ⟨mem_sphere_zero_iff_norm.1 hu.1, Or.inl (by linarith [show g _ < 2 from hu.2, H.pos])⟩
  refine ⟨fun u hu => ?_, fun u hu => ?_, fun u hu => (H.map_mid u (hd hu).1 (hd hu).2).2.2.2.1,
    fun u hu => ?_, fun u hu => ?_⟩
  · obtain ⟨a, b, -⟩ := H.map_mid u (hd hu).1 (hd hu).2
    exact ⟨mem_sphere_zero_iff_norm.2 a, show g' (ψ u) < 2 by rw [b]; exact hu.2⟩
  · exact (H.map_mid u (hd hu).1 (hd hu).2).2.2.2.2.continuousAt.continuousWithinAt
  · obtain ⟨a, -, b, -⟩ := H.map_mid u (hd (H.column_subset_outer hu)).1
      (hd (H.column_subset_outer hu)).2
    exact ⟨mem_sphere_zero_iff_norm.2 a, show k' (ψ u) < 1 by rw [b]; exact hu.2⟩
  · exact (H.low u (mem_sphere_zero_iff_norm.1 hu.1)
      (Or.inr (by linarith [show k u < 1 from hu.2, H.pos]))).2

include H in
/-- **The homology hypotheses of the second domain from the slices of the first**: the slices of
the two domains are homeomorphic, compatibly with their inclusions. -/
theorem domain_homology_of_slices' [SimplyConnectedSpace {y | 0 ≤ towerFun e' k' g' h y}]
    [PathConnectedSpace (dirs h 1)] [PathConnectedSpace (dirs g 2)]
    (he₁ : Subsingleton (F₁.obj (TopCat.of (dirs e 2))))
    (hπ : ∀ u ∈ dirs k 1, ∀ v ∈ dirs k 1, JoinedIn (dirs e 2) u v → JoinedIn (dirs k 1) u v)
    (hmeet : ∀ u ∈ dirs e 2, ∃ v ∈ dirs k 1, JoinedIn (dirs e 2) u v)
    (hgen : ∀ x, ∃ a b, (F₁.map (subspaceInclusion H.top_column_subset_outer)).hom a +
      (F₁.map (subspaceInclusion H.column_subset_outer)).hom b = x) :
    ConnectedSpace {y | towerFun e' k' g' h y = 0} ∧
    Subsingleton (F₁.obj (TopCat.of {y | towerFun e' k' g' h y = 0})) ∧
    Subsingleton (H₂ {y | 0 ≤ towerFun e' k' g' h y}) := by
  obtain ⟨mE, cE, iE⟩ := H.mapsTo_inner
  obtain ⟨mE', cE', iE'⟩ := H.symm.mapsTo_inner
  obtain ⟨mG, cG, iG, mK, eK⟩ := H.mapsTo_outer
  obtain ⟨mG', cG', iG', mK', eK'⟩ := H.symm.mapsTo_outer
  have hkG := H.column_subset_outer
  have hkG' := H.symm.column_subset_outer
  let ΦE := homeomorphOfInvOn χ χ' mE mE' cE cE' iE iE'
  let ΦG := homeomorphOfInvOn ψ ψ' mG mG' cG cG' iG iG'
  let ΦK := homeomorphOfInvOn ψ ψ' mK mK' (cG.mono hkG) (cG'.mono hkG') (iG.mono hkG)
    (iG'.mono hkG')
  have : PathConnectedSpace (dirs g' 2) := ΦG.symm.toHomotopyEquiv.pathConnectedSpace
  have he₁' : Subsingleton (F₁.obj (TopCat.of (dirs e' 2))) :=
    (F₁.mapIso (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _) ΦE)).toLinearEquiv
      |>.symm.injective.subsingleton
  refine H.symm.domain_homology_of_slices he₁' (fun u hu v hv huv => ?_) (fun u hu => ?_)
    fun x => ?_
  · have h₁ := (huv.map_continuousOn cE').mono mE'.image_subset
    rw [eK' hu, eK' hv] at h₁
    have h₂ := ((hπ _ (mK' hu) _ (mK' hv) h₁).map_continuousOn (cG.mono hkG)).mono mK.image_subset
    rwa [iG' (hkG' hu), iG' (hkG' hv)] at h₂
  · obtain ⟨v, hv, huv⟩ := hmeet _ (mE' hu)
    have h₁ := (huv.map_continuousOn cE).mono mE.image_subset
    rw [iE' hu, eK hv] at h₁
    exact ⟨_, mK hv, h₁⟩
  · refine exists_add_eq_of_homeomorph ΦG (Homeomorph.refl _) ΦK (fun y => ?_) (fun y => rfl)
      hgen x
    exact (H.top y.1 (mem_sphere_zero_iff_norm.1 y.2.1)
      (Or.inr (Or.inr (by linarith [show h y.1 < 1 from y.2.2, H.pos])))).2.2.1.symm

end IsTowerPair

end FarFloer.HaydenSundberg

end
