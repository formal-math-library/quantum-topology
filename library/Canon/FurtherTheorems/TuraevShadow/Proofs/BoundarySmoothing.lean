/-
Smoothings of the boundary by a given manifold.
-/
import Canon.Lemmas.Manifold.Orientation.Basic
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Smoothing.Existence
import Canon.Topology.ThreeManifold.SmoothUniqueness.Proofs
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Smoothings of the boundary by a given manifold

The boundary of an oriented combinatorial 4-manifold is smoothed by every oriented 3-manifold that
is homeomorphic to it, after a change of the orientation on some components.

Route: homeomorphic smooth 3-manifolds are diffeomorphic.

## Main definitions

* `FurtherTheorems.ShadowExistence.signChange`: the orientation changed on some components.

## Main results

* `FurtherTheorems.ShadowExistence.isBoundarySmoothing_trans`: a smoothing may be followed by a
  diffeomorphism that preserves the orientations.
* `FurtherTheorems.ShadowExistence.exists_isBoundarySmoothing_of_homeomorph`
-/

open Set Geometry Geometry.SimplicialComplex Geometry.SimplicialComplex.Orientation Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheorems.ShadowExistence

section SignChange

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E] {W : SimplicialComplex ℝ E}
  {n : ℕ}

/-- An orientation with its signs changed on some components. -/
def signChange (oW : W.Orientation n) (σ : E → Bool)
    (hσ : ∀ s ∈ W.faces, ∀ x ∈ s, ∀ y ∈ s, σ x = σ y) : W.Orientation n where
  toFun v := if σ (v 0) then oW.toFun v else -oW.toFun v
  toFun_eq_zero v hv := by simp [oW.toFun_eq_zero v hv]
  toFun_eq_one_or v hv := by
    have := oW.toFun_eq_one_or v hv
    split_ifs <;> omega
  toFun_comp_perm v π := by
    by_cases hv : W.IsOrderedFace v
    · have h : σ ((v ∘ π) 0) = σ (v 0) := hσ _ hv.2 _ (Finset.mem_image_of_mem v
        (Finset.mem_univ _)) _ (Finset.mem_image_of_mem v (Finset.mem_univ _))
      rw [h, oW.toFun_comp_perm]
      split_ifs
      · rfl
      · rw [mul_neg]
    · simp [oW.toFun_comp_perm, oW.toFun_eq_zero v hv]
  opposite a b g hab hg ha hb := by
    obtain ⟨x, hx⟩ := W.nonempty_of_mem_faces hg
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    have h : ∀ c, W.IsOrderedFace (Fin.cons c g : Fin (n + 1) → E) → σ c = σ (g i) := fun c hc =>
      hσ _ hc.2 _ (Finset.mem_image.2 ⟨0, Finset.mem_univ _, rfl⟩) _
        (Finset.mem_image.2 ⟨i.succ, Finset.mem_univ _, rfl⟩)
    rw [Fin.cons_zero, Fin.cons_zero, h a ha, h b hb, oW.opposite a b g hab hg ha hb]
    split_ifs <;> rfl

end SignChange

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {W : SimplicialComplex ℝ E} {d n : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
  [IsManifold (𝓡 d) ∞ M] {M' : Type*} [TopologicalSpace M']
  [ChartedSpace (EuclideanSpace ℝ (Fin d)) M'] [IsManifold (𝓡 d) ∞ M']
  {o : Manifold.Orientation (𝓡 d) M} {o' : Manifold.Orientation (𝓡 d) M'}

/-- An oriented smoothing of a boundary, followed by a diffeomorphism that preserves the
orientations, is one. -/
theorem isBoundarySmoothing_trans {oW : W.Orientation (n + 1)}
    {h : (W.boundary (n + 1)).space ≃ₜ M} (hs : oW.IsBoundarySmoothing h o)
    (Φ : M ≃ₘ⟮𝓡 d, 𝓡 d⟯ M') (hΦ : o.Preserves o' Φ) :
    oW.IsBoundarySmoothing (h.trans Φ.toHomeomorph) o' := by
  obtain ⟨hn, hs⟩ := hs
  refine ⟨hn, fun a u hu hau x hx => ?_⟩
  obtain ⟨g, U, hU, hg, hgy, b, hb, hbo⟩ := hs a u hu hau x hx
  obtain ⟨A, hA, hAo⟩ := hΦ (h x)
  -- the diffeomorphism read in charts
  set ψ := writtenInExtChartAt (𝓡 d) (𝓡 d) (h x) Φ with hψdef
  set V := (extChartAt (𝓡 d) (h x)).target ∩
    (extChartAt (𝓡 d) (h x)).symm ⁻¹' (Φ ⁻¹' (extChartAt (𝓡 d) (Φ (h x))).source) with hVdef
  have hψ : ContDiffOn ℝ ∞ ψ V := (contMDiff_iff.1 Φ.contMDiff).2 (h x) (Φ (h x))
  obtain ⟨hxs, hgx⟩ := hgy x ⟨mem_of_mem_nhds hU, hx⟩
  have hV : V ∈ 𝓝 (g x) := by
    rw [hgx]
    refine Filter.inter_mem (extChartAt_target_mem_nhds _)
      ((continuousAt_extChartAt_symm (h x)).preimage_mem_nhds ?_)
    rw [extChartAt_to_inv]
    exact Φ.continuous.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds _)
  have hg' : ContinuousAt g x := (hg.contDiffAt hU).continuousAt
  change ∃ g' : E → EuclideanSpace ℝ (Fin d), ∃ U' ∈ 𝓝 (x : E), ContDiffOn ℝ ∞ g' U' ∧
    (∀ y : (W.boundary (n + 1)).space, (y : E) ∈ U' ∩ convexHull ℝ (range u) →
      Φ (h y) ∈ (extChartAt (𝓡 d) (Φ (h x))).source ∧
        g' y = extChartAt (𝓡 d) (Φ (h x)) (Φ (h y))) ∧
    ∃ b' : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin d)))) ℝ (TangentSpace (𝓡 d) (Φ (h x))),
      (∀ i, b' i = fderiv ℝ g' x (u (Fin.cast hn i).succ - u 0)) ∧
        b'.orientation = if oW.toFun (Fin.cons a u : Fin (n + 2) → E) = 1 then o'.toFun (Φ (h x))
          else -o'.toFun (Φ (h x))
  refine ⟨ψ ∘ g, U ∩ g ⁻¹' V, Filter.inter_mem hU (hg' hV),
    hψ.comp (hg.mono inter_subset_left) fun y hy => hy.2, fun y hy => ?_,
    b.map A, fun i => ?_, ?_⟩
  · obtain ⟨hys, hgy'⟩ := hgy y ⟨hy.1.1, hy.2⟩
    have h1 : (extChartAt (𝓡 d) (h x)).symm (g y) = h y := by
      rw [hgy', (extChartAt (𝓡 d) (h x)).left_inv hys]
    have h2 := hy.1.2.2
    rw [mem_preimage, mem_preimage, h1] at h2
    exact ⟨h2, congrArg (fun z => extChartAt (𝓡 d) (Φ (h x)) (Φ z)) h1⟩
  · have h1 : fderiv ℝ (ψ ∘ g) (x : E) = (fderiv ℝ ψ (g x)).comp (fderiv ℝ g x) :=
      fderiv_comp (x : E) ((hψ.contDiffAt hV).differentiableAt (by simp))
        ((hg.contDiffAt hU).differentiableAt (by simp))
    have h2 : mfderiv (𝓡 d) (𝓡 d) Φ (h x) = fderiv ℝ ψ (g x) := by
      rw [hgx]
      exact (Φ.mdifferentiable (by simp) (h x)).mfderiv.trans (fderivWithin_of_mem_nhds (by simp))
    rw [h1]
    refine (b.map_apply A i).trans ((congrArg A (hb i)).trans ((hA _).trans ?_))
    rw [h2]
    rfl
  · rw [Basis.orientation_map, hbo]
    have h1 : _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin d)))) A
        (o.toFun (h x)) = o'.toFun (Φ (h x)) := by
      rw [← hAo]
      exact (DFunLike.congr_fun (_root_.Orientation.reindex_refl ..) _).symm
    split_ifs
    · exact h1
    · rw [_root_.Orientation.map_neg, h1]

/-- **The boundary is smoothed by any manifold homeomorphic to it**, with any orientation, when
signs on the boundary extend over the manifold. -/
theorem exists_isBoundarySmoothing_of_homeomorph {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [DecidableEq E] {W : SimplicialComplex ℝ E} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) (hW : W.IsCombinatorialManifoldWithBoundary 4)
    (oW : W.Orientation 4) (e : (W.boundary 4).space ≃ₜ M)
    (hext : ∀ s : (W.boundary 4).space → Bool, Continuous s → ∃ S : E → Bool,
      ContinuousOn S W.space ∧ ∀ x : (W.boundary 4).space, S x = s x) :
    ∃ (oW' : W.Orientation 4) (h : (W.boundary 4).space ≃ₜ M), oW'.IsBoundarySmoothing h o := by
  obtain ⟨M₀, _, _, _, o₀, h₀, hs⟩ := exists_isBoundarySmoothing oW hW
  have : CompactSpace (W.boundary 4).space :=
    isCompact_iff_compactSpace.1 (isCompact_space_of_finite_faces (hW.1.subset fun s hs => hs.1))
  have : CompactSpace M := e.compactSpace
  have : CompactSpace M₀ := h₀.compactSpace
  have : T2Space M := e.t2Space
  have : T2Space M₀ := h₀.t2Space
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  have : SecondCountableTopology M₀ :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M₀
  obtain ⟨Φ⟩ := Manifold3.munkresWhitehead_nonempty_diffeomorph_proved (h₀.symm.trans e)
  -- the orientation carried to the given one, and its sign against the present one
  have hΦ : ∀ x, Function.Bijective (mfderiv (𝓡 3) (𝓡 3) Φ x) := fun x =>
    (Φ.mfderivToContinuousLinearEquiv (by simp) x).bijective
  set o₁ := o.comap Φ (Φ.contMDiff.of_le (by simp)) hΦ
  have ho₁ : o₁.Preserves o Φ := o.preserves_comap _ _ _
  classical
  have hcl : IsClopen {y : M₀ | o₁.toFun y = o₀.toFun y} := by
    refine ⟨⟨?_⟩, o₁.isOpen_setOf_eq o₀⟩
    convert o₁.isOpen_setOf_eq_neg o₀ using 1
    ext y
    exact ⟨(o₁.toFun_eq_or_eq_neg o₀ y).resolve_left, fun h h' =>
      Module.Ray.ne_neg_self _ (h'.symm.trans h)⟩
  obtain ⟨S, hS, hSs⟩ := hext (fun x => decide (o₁.toFun (h₀ x) = o₀.toFun (h₀ x))) (by
    refine (continuous_bool_rng true).2 ?_
    convert hcl.preimage h₀.continuous using 1
    ext x
    simp)
  have hconst : ∀ s ∈ W.faces, ∀ x ∈ convexHull ℝ (s : Set E), ∀ y ∈ convexHull ℝ (s : Set E),
      S x = S y := fun s hs x hx y hy =>
    (((convex_convexHull ℝ _).isPreconnected.image S
      (hS.mono (W.convexHull_subset_space hs))).subsingleton) ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
  refine ⟨signChange oW S fun s hs x hx y hy => hconst s hs x (subset_convexHull ℝ _ hx) y
    (subset_convexHull ℝ _ hy), h₀.trans Φ.toHomeomorph, isBoundarySmoothing_trans ?_ Φ ho₁⟩
  obtain ⟨hn, hs⟩ := hs
  refine ⟨hn, fun a u hu hau x hx => ?_⟩
  obtain ⟨g, U, hU, hg, hgy, b, hb, hbo⟩ := hs a u hu hau x hx
  refine ⟨g, U, hU, hg, hgy, b, hb, hbo.trans ?_⟩
  have hax : S a = decide (o₁.toFun (h₀ x) = o₀.toFun (h₀ x)) := by
    rw [← hSs x]
    refine hconst _ hau.2 _ (subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image.2
      ⟨0, Finset.mem_univ _, rfl⟩))) _ (convexHull_mono ?_ hx)
    rintro _ ⟨i, rfl⟩
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨i.succ, Finset.mem_univ _, rfl⟩)
  have h1 := oW.toFun_eq_one_or _ hau
  by_cases hy : o₁.toFun (h₀ x) = o₀.toFun (h₀ x)
  · rw [decide_eq_true hy] at hax
    simp [signChange, hax, hy]
  · rw [decide_eq_false hy] at hax
    rw [(o₁.toFun_eq_or_eq_neg o₀ (h₀ x)).resolve_left hy]
    rcases h1 with h1 | h1
    · simp only [signChange, Fin.cons_zero, hax, h1]
      exact (neg_neg (o₀.toFun (h₀ x))).symm
    · simp [signChange, hax, h1]

end FurtherTheorems.ShadowExistence
