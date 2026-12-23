/-
Functions of the projection of a product structure.
-/
import Canon.Bridge.Proofs.Sutured.Product.Height
import Canon.Lemmas.Manifold.OntoComp

/-!
# Functions of the projection of a product structure

A smooth function of the boundary of a sutured manifold that does not change across the bands is
pulled back along the projection to `R₊` of a smooth product structure.  The result is smooth up to
the boundary, and it and its restriction to the boundary are regular where the function is.

## Main results

* `Sutured.SuturedManifold.IsSmoothProduct.contMDiff_comp_proj`
* `Sutured.SuturedManifold.IsSmoothProduct.mfderiv_comp_proj_ne_zero`
* `Sutured.SuturedManifold.IsSmoothProduct.mfderiv_comp_proj_boundary_ne_zero`
-/

open scoped Manifold ContDiff
open Set Filter Function
open Manifold (halfLineCoord halfLineMk mfderiv_comp_eq_zero_iff)
open Topology

noncomputable section

namespace Sutured.SuturedManifold

attribute [local instance] boundaryCharts isManifold_boundaryCharts

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {E : M ≃ₜ γ.rPlus × HeightInterval}
  {ψ : (𝓡∂ 3).boundary M ≃ₜ (𝓡∂ 3).boundary M}
  {c : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M → M} {N : Set M}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : (𝓡∂ 3).boundary M → V}

/-- On the boundary the projection is that of depth zero. -/
theorem IsSmoothProduct.proj_boundary (hE : γ.IsSmoothProduct E ψ c N) (y : (𝓡∂ 3).boundary M) :
    γ.rPlusToBoundary (E y).1 = γ.cornerProj ψ 0 y := by
  have h := hE.proj (halfLineMk 0) y (by
    rw [hE.collar_zero]
    exact hE.boundary_subset y.2)
  rwa [hE.collar_zero, Manifold.halfLineCoord_mk_of_nonneg le_rfl] at h

/-- The projection rests on `R₊`. -/
theorem IsSmoothProduct.proj_rPlus (hE : γ.IsSmoothProduct E ψ c N) {y : (𝓡∂ 3).boundary M}
    (hy : (y : M) ∈ γ.rPlus) : γ.rPlusToBoundary (E y).1 = y := by
  rw [hE.proj_boundary]
  by_cases h : y ∈ γ.innerBand
  · obtain ⟨i, ⟨z, t⟩, ⟨-, ht⟩, rfl⟩ := mem_iUnion.1 h
    have h1 : 1 ≤ t := (γ.collarToBoundary_mem_rPlus_iff i z t).1 hy
    rw [γ.cornerProj_band 0 i z ((abs_le.2 ht).trans_lt (by norm_num)), cornerPos_zero,
      abs_of_nonneg (by linarith), max_eq_left h1]
  · exact γ.cornerProj_plus 0 hy h

/-- The projection is the inverse of the bottom map on `R₋`. -/
theorem IsSmoothProduct.proj_rMinus (hE : γ.IsSmoothProduct E ψ c N) {y : (𝓡∂ 3).boundary M}
    (hy : (y : M) ∈ γ.rMinus) : γ.rPlusToBoundary (E y).1 = ψ.symm y := by
  rw [hE.proj_boundary]
  by_cases h : y ∈ γ.innerBand
  · obtain ⟨i, ⟨z, t⟩, ⟨-, ht⟩, rfl⟩ := mem_iUnion.1 h
    have h1 : t ≤ -1 := (γ.collarToBoundary_mem_rMinus_iff i z t).1 hy
    rw [γ.cornerProj_band 0 i z ((abs_le.2 ht).trans_lt (by norm_num)), cornerPos_zero,
      abs_of_nonpos (by linarith), max_eq_left (by linarith), eq_comm, ψ.symm_apply_eq,
      hE.bottom_band i z (-t) (by linarith) (by linarith [ht.1]), neg_neg]
  · exact γ.cornerProj_minus hE.bottom_band 0 hy h

/-- The differential in a band does not depend on the position across it. -/
theorem mfderiv_band_iff (hgs : ContMDiff (𝓡 2) 𝓘(ℝ, V) ∞ g)
    (hg : ∀ i z t, |t| < 5 / 2 →
      g (γ.collarToBoundary i (z, t)) = g (γ.collarToBoundary i (z, 0)))
    (i : Fin γ.numAnnuli) (z : Circle) {t : ℝ} (ht : |t| < 5 / 2) :
    mfderiv (𝓡 2) 𝓘(ℝ, V) g (γ.collarToBoundary i (z, t)) = 0 ↔
      mfderiv (𝓡 1) 𝓘(ℝ, V) (fun w => g (γ.collarToBoundary i (w, 0))) z = 0 := by
  have hc := γ.isLocalDiffeomorph_collarToBoundary i
  have h1 := mfderiv_comp_eq_zero_iff ((hc (z, t)).mdifferentiableAt (by simp))
    ((hc (z, t)).mfderivToContinuousLinearEquiv (by simp)).surjective
    ((hgs _).mdifferentiableAt (by simp)) (f' := fun p : Circle × ℝ =>
      g (γ.collarToBoundary i (p.1, 0))) (by
      filter_upwards [((isOpen_lt continuous_abs continuous_const).preimage
        continuous_snd).mem_nhds (show ((z, t) : Circle × ℝ) ∈ Prod.snd ⁻¹' {s : ℝ | |s| < 5 / 2}
          from ht)] with q hq using hg i q.1 q.2 hq)
  have h0 : ContMDiff (𝓡 1) 𝓘(ℝ, V) ∞ fun w => g (γ.collarToBoundary i (w, 0)) :=
    hgs.comp ((γ.contMDiff_collarToBoundary i).comp (contMDiff_id.prodMk contMDiff_const))
  exact h1.symm.trans (mfderiv_comp_eq_zero_iff (I := (𝓡 1).prod 𝓘(ℝ, ℝ)) (x := (z, t))
    mdifferentiableAt_fst (by
      rw [mfderiv_fst]
      exact fun v => ⟨(v, 0), rfl⟩) ((h0 z).mdifferentiableAt (by simp)) (.of_forall fun _ => rfl))

/-- A narrower band is kept by the projection. -/
private theorem cornerPos_lt {x t : ℝ} (hx : |x| ≤ 1) (ht : |t| < 5 / 2) :
    |cornerPos x t| < 5 / 2 := by
  rw [abs_of_nonneg (zero_le_one.trans (one_le_cornerPos _ _))]
  rcases lt_or_ge |t| (3 / 2) with h | h
  · exact (cornerPos_le_two hx h).trans_lt (by norm_num)
  · rwa [cornerPos_of_ge h]

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
/-- On the boundary the pulled back function is the function itself in the bands and over the upper
part, and the function after the inverse of the bottom map over the lower part. -/
private theorem IsSmoothProduct.boundary_cases (hE : γ.IsSmoothProduct E ψ c N) (hT : γ.tori = ∅)
    (hg : ∀ i z t, |t| < 5 / 2 →
      g (γ.collarToBoundary i (z, t)) = g (γ.collarToBoundary i (z, 0)))
    (y : (𝓡∂ 3).boundary M) :
    ((fun u : (𝓡∂ 3).boundary M => g (γ.rPlusToBoundary (E u).1)) =ᶠ[𝓝 y] g ∧
      ((∃ i z t, |t| ≤ 2 ∧ y = γ.collarToBoundary i (z, t)) ∨
        γ.rPlusToBoundary (E y).1 = y)) ∨
    (IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ ψ.symm y ∧ γ.rPlusToBoundary (E y).1 = ψ.symm y ∧
      (fun u : (𝓡∂ 3).boundary M => g (γ.rPlusToBoundary (E u).1)) =ᶠ[𝓝 y] g ∘ ψ.symm) := by
  rcases γ.innerBand_or_far hT y with ⟨i, z, t, ht, rfl⟩ | hy | hy
  · refine .inl ⟨?_, .inl ⟨i, z, t, ht, rfl⟩⟩
    filter_upwards [(γ.isOpenEmbedding_collarToBoundary i).isOpenMap.image_mem_nhds
      (((isOpen_lt continuous_abs continuous_const).preimage continuous_snd).mem_nhds
        (show ((z, t) : Circle × ℝ) ∈ Prod.snd ⁻¹' {s : ℝ | |s| < 5 / 2} from
          ht.trans_lt (by norm_num)))] with u hu
    obtain ⟨⟨w, s⟩, hs, rfl⟩ := hu
    change |s| < 5 / 2 at hs
    rw [hE.proj_boundary, γ.cornerProj_band 0 i w (hs.trans (by norm_num)), hg i w s hs,
      hg i w _ (cornerPos_lt (by simp) hs)]
  · refine .inl ⟨?_, .inr ?_⟩
    · filter_upwards [(γ.isOpen_farPlus hT).mem_nhds hy] with u hu
      rw [hE.proj_boundary, γ.cornerProj_plus 0 hu.1 hu.2]
    · rw [hE.proj_boundary, γ.cornerProj_plus 0 hy.1 hy.2]
  · have hu : (ψ.symm y : M) ∈ γ.rPlus := by
      rw [← hE.bottom_mem, ψ.apply_symm_apply]
      exact hy.1
    have hua : (ψ.symm y : M) ∉ γ.annuli := by
      have h := γ.cornerProj_notMem_annuli hT hE.bottom_band hE.bottom_mem one_ne_zero y
      rwa [γ.cornerProj_minus hE.bottom_band 1 hy.1 hy.2] at h
    have hψs := isLocalDiffeomorphAt_symm_apply ψ (hE.bottom_regular _ hu hua)
    rw [ψ.apply_symm_apply] at hψs
    refine .inr ⟨hψs, ?_, ?_⟩
    · rw [hE.proj_boundary, γ.cornerProj_minus hE.bottom_band 0 hy.1 hy.2]
    · filter_upwards [(γ.isOpen_farMinus hT).mem_nhds hy] with u hu
      rw [hE.proj_boundary, γ.cornerProj_minus hE.bottom_band 0 hu.1 hu.2]
      rfl

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
/-- In the collar the pulled back function does not depend on the depth. -/
private theorem IsSmoothProduct.comp_collar (hE : γ.IsSmoothProduct E ψ c N) (hT : γ.tori = ∅)
    (hg : ∀ i z t, |t| < 5 / 2 →
      g (γ.collarToBoundary i (z, t)) = g (γ.collarToBoundary i (z, 0)))
    (y : (𝓡∂ 3).boundary M) :
    (fun q => g (γ.rPlusToBoundary (E q).1)) ∘ c =ᶠ[𝓝 (halfLineMk 0, y)]
      fun p => g (γ.rPlusToBoundary (E p.2).1) := by
  have h1 : ∀ᶠ p : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M in 𝓝 (halfLineMk 0, y), c p ∈ N :=
    hE.isLocalDiffeomorph.contMDiff.continuous.continuousAt.eventually (hE.isOpen.mem_nhds (by
      rw [hE.collar_zero]
      exact hE.boundary_subset y.2))
  have h2 : ∀ᶠ p : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M in 𝓝 (halfLineMk 0, y),
      halfLineCoord p.1 < 1 :=
    (Manifold.continuous_halfLineCoord.comp continuous_fst).continuousAt.eventually
      (gt_mem_nhds (by
        show halfLineCoord (halfLineMk 0) < 1
        rw [Manifold.halfLineCoord_mk_of_nonneg le_rfl]
        exact zero_lt_one))
  filter_upwards [h1, h2] with ⟨r, u⟩ hN hr
  show g (γ.rPlusToBoundary (E (c (r, u))).1) = g (γ.rPlusToBoundary (E u).1)
  rw [hE.proj r u hN, hE.proj_boundary]
  rcases γ.innerBand_or_far hT u with ⟨i, z, t, ht, rfl⟩ | hu | hu
  · have ht' : |t| < 5 / 2 := ht.trans_lt (by norm_num)
    have key : ∀ x : ℝ, |x| ≤ 1 → g (γ.cornerProj ψ x (γ.collarToBoundary i (z, t))) =
        g (γ.collarToBoundary i (z, 0)) := fun x hx => by
      rw [γ.cornerProj_band x i z (ht'.trans (by norm_num)), hg i z _ (cornerPos_lt hx ht')]
    rw [key _ (by
      rw [abs_of_nonneg (Manifold.halfLineCoord_nonneg r)]
      exact le_of_lt hr), key 0 (by simp)]
  · rw [γ.cornerProj_plus _ hu.1 hu.2, γ.cornerProj_plus _ hu.1 hu.2]
  · rw [γ.cornerProj_minus hE.bottom_band _ hu.1 hu.2,
      γ.cornerProj_minus hE.bottom_band _ hu.1 hu.2]

/-- The restriction of the pulled back function to the boundary is smooth. -/
theorem IsSmoothProduct.contMDiff_comp_proj_boundary (hE : γ.IsSmoothProduct E ψ c N)
    (hT : γ.tori = ∅) (hgs : ContMDiff (𝓡 2) 𝓘(ℝ, V) ∞ g)
    (hg : ∀ i z t, |t| < 5 / 2 →
      g (γ.collarToBoundary i (z, t)) = g (γ.collarToBoundary i (z, 0))) :
    ContMDiff (𝓡 2) 𝓘(ℝ, V) ∞
      fun u : (𝓡∂ 3).boundary M => g (γ.rPlusToBoundary (E u).1) := fun y => by
  rcases hE.boundary_cases hT hg y with ⟨h, -⟩ | ⟨hψ, -, h⟩
  · exact (hgs y).congr_of_eventuallyEq h
  · exact ((hgs _).comp y hψ.contMDiffAt).congr_of_eventuallyEq h

/-- **A function of the projection is smooth**, up to the boundary. -/
theorem IsSmoothProduct.contMDiff_comp_proj (hE : γ.IsSmoothProduct E ψ c N)
    (hT : γ.tori = ∅) (hgs : ContMDiff (𝓡 2) 𝓘(ℝ, V) ∞ g)
    (hg : ∀ i z t, |t| < 5 / 2 →
      g (γ.collarToBoundary i (z, t)) = g (γ.collarToBoundary i (z, 0))) :
    ContMDiff (𝓡∂ 3) 𝓘(ℝ, V) ∞ fun q => g (γ.rPlusToBoundary (E q).1) := fun q => by
  by_cases hq : q ∈ (𝓡∂ 3).boundary M
  · have h := hE.isLocalDiffeomorph (halfLineMk 0, ⟨q, hq⟩)
    have h0 : c (halfLineMk 0, ⟨q, hq⟩) = q := hE.collar_zero ⟨q, hq⟩
    rw [← h0]
    exact h.contMDiffAt_comp_iff.1 ((((hE.contMDiff_comp_proj_boundary hT hgs hg).comp
      (contMDiff_snd (I := 𝓡∂ 1) (J := 𝓡 2))) _).congr_of_eventuallyEq
        (hE.comp_collar hT hg ⟨q, hq⟩))
  · exact (hgs _).comp q (contMDiffAt_fst.comp q (hE.regular q hq).contMDiffAt)

/-- **The restriction to the boundary of a function of the projection is regular** where the
function is. -/
theorem IsSmoothProduct.mfderiv_comp_proj_boundary_ne_zero (hE : γ.IsSmoothProduct E ψ c N)
    (hT : γ.tori = ∅) (hgs : ContMDiff (𝓡 2) 𝓘(ℝ, V) ∞ g)
    (hg : ∀ i z t, |t| < 5 / 2 →
      g (γ.collarToBoundary i (z, t)) = g (γ.collarToBoundary i (z, 0)))
    {y : (𝓡∂ 3).boundary M} (h : mfderiv (𝓡 2) 𝓘(ℝ, V) g (γ.rPlusToBoundary (E y).1) ≠ 0) :
    mfderiv (𝓡 2) 𝓘(ℝ, V)
      (fun u : (𝓡∂ 3).boundary M => g (γ.rPlusToBoundary (E u).1)) y ≠ 0 := by
  rcases hE.boundary_cases hT hg y with ⟨h', ⟨i, z, t, ht, rfl⟩ | h0⟩ | ⟨hψ, h0, h'⟩
  · rw [h'.mfderiv_eq]
    have ht' : |t| < 5 / 2 := ht.trans_lt (by norm_num)
    rw [hE.proj_boundary, γ.cornerProj_band 0 i z (ht'.trans (by norm_num))] at h
    exact (mfderiv_band_iff hgs hg i z ht').not.2
      ((mfderiv_band_iff hgs hg i z (cornerPos_lt (by simp) ht')).not.1 h)
  · rw [h'.mfderiv_eq]
    rwa [h0] at h
  · rw [h0] at h
    exact (mfderiv_comp_eq_zero_iff (hψ.mdifferentiableAt (by simp))
      (hψ.mfderivToContinuousLinearEquiv (by simp)).surjective
      ((hgs _).mdifferentiableAt (by simp)) h'.symm).not.2 h

/-- **A function of the projection is regular** where the function is. -/
theorem IsSmoothProduct.mfderiv_comp_proj_ne_zero (hE : γ.IsSmoothProduct E ψ c N)
    (hT : γ.tori = ∅) (hgs : ContMDiff (𝓡 2) 𝓘(ℝ, V) ∞ g)
    (hg : ∀ i z t, |t| < 5 / 2 →
      g (γ.collarToBoundary i (z, t)) = g (γ.collarToBoundary i (z, 0)))
    {q : M} (h : mfderiv (𝓡 2) 𝓘(ℝ, V) g (γ.rPlusToBoundary (E q).1) ≠ 0) :
    mfderiv (𝓡∂ 3) 𝓘(ℝ, V) (fun p => g (γ.rPlusToBoundary (E p).1)) q ≠ 0 := by
  by_cases hq : q ∈ (𝓡∂ 3).boundary M
  · have hc := hE.isLocalDiffeomorph (halfLineMk 0, ⟨q, hq⟩)
    have h0 : c (halfLineMk 0, ⟨q, hq⟩) = q := hE.collar_zero ⟨q, hq⟩
    have h1 := mfderiv_comp_eq_zero_iff (hc.mdifferentiableAt (by simp))
      (hc.mfderivToContinuousLinearEquiv (by simp)).surjective
      ((hE.contMDiff_comp_proj hT hgs hg _).mdifferentiableAt (by simp))
      (hE.comp_collar hT hg ⟨q, hq⟩)
    rw [h0] at h1
    refine h1.not.1 ((mfderiv_comp_eq_zero_iff (I := (𝓡∂ 1).prod (𝓡 2)) mdifferentiableAt_snd (by
      rw [mfderiv_snd]
      exact fun v => ⟨(0, v), rfl⟩) ((hE.contMDiff_comp_proj_boundary hT hgs hg
        _).mdifferentiableAt (by simp)) (.of_forall fun _ => rfl)).not.2 ?_)
    exact hE.mfderiv_comp_proj_boundary_ne_zero hT hgs hg h
  · have hF := hE.regular q hq
    refine (mfderiv_comp_eq_zero_iff (hF.mdifferentiableAt (by simp))
      (hF.mfderivToContinuousLinearEquiv (by simp)).surjective
      (f := fun p : (𝓡∂ 3).boundary M × ℝ => g p.1)
      (((hgs _).mdifferentiableAt (by simp)).comp _ mdifferentiableAt_fst)
      (.of_forall fun _ => rfl)).not.2 ?_
    exact (mfderiv_comp_eq_zero_iff (I := (𝓡 2).prod 𝓘(ℝ, ℝ)) mdifferentiableAt_fst (by
      rw [mfderiv_fst]
      exact fun v => ⟨(v, 0), rfl⟩) ((hgs _).mdifferentiableAt (by simp))
        (.of_forall fun _ => rfl)).not.2 h

end Sutured.SuturedManifold
