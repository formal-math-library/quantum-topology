import Canon.AlgebraicTopology.TQFT.TangleHypothesis.Braided
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic


noncomputable section

namespace Manifold.CubeTangleAgreement

open Set Filter Topology
open scoped Manifold ContDiff

variable {n : ℕ}

theorem card_zero_coords_le_of_mem_contDiffGroupoid
    {τ : OpenPartialHomeomorph (EuclideanQuadrant n) (EuclideanQuadrant n)}
    (hτ : τ ∈ contDiffGroupoid ∞ (modelWithCornersEuclideanQuadrant n))
    {y : EuclideanQuadrant n} (hy : y ∈ τ.source) :
    (Finset.univ.filter fun i : Fin n => (τ y).1 i = 0).card ≤
      (Finset.univ.filter fun i : Fin n => y.1 i = 0).card := by
  set P : EuclideanSpace ℝ (Fin n) → Submodule ℝ (EuclideanSpace ℝ (Fin n)) := fun q =>
    LinearMap.ker (LinearMap.pi fun j : {i : Fin n // q i = 0} =>
      EuclideanSpace.projₗ (𝕜 := ℝ) j.1) with hPdef
  have hPmem : ∀ q v, v ∈ P q ↔ ∀ i, q i = 0 → v i = 0 := by
    intro q v
    simp [P, funext_iff]
  have hPdim : ∀ q, Module.finrank ℝ (P q) +
      (Finset.univ.filter fun i : Fin n => q i = 0).card = n := by
    intro q
    have hsurj : Function.Surjective
        (LinearMap.pi fun j : {i : Fin n // q i = 0} => EuclideanSpace.projₗ (𝕜 := ℝ) j.1) := by
      intro w
      refine ⟨WithLp.toLp 2 fun i => if h : q i = 0 then w ⟨i, h⟩ else 0, ?_⟩
      funext j
      simp [j.2]
    have h := LinearMap.finrank_range_add_finrank_ker
      (LinearMap.pi fun j : {i : Fin n // q i = 0} => EuclideanSpace.projₗ (𝕜 := ℝ) j.1)
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_fintype_fun_eq_card,
      finrank_euclideanSpace_fin, Fintype.card_subtype] at h
    rw [add_comm]
    exact h
  set I := modelWithCornersEuclideanQuadrant n with hI
  set F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := I ∘ τ ∘ I.symm with hFdef
  set G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := I ∘ τ.symm ∘ I.symm with hGdef
  set O := I.symm ⁻¹' τ.source with hOdef
  set s := O ∩ range I with hsdef
  set t := I.symm ⁻¹' τ.target ∩ range I with htdef
  have hF : ContDiffOn ℝ ∞ F s := hτ.1
  have hG : ContDiffOn ℝ ∞ G t := hτ.2
  have hOopen : IsOpen O := I.continuous_symm.isOpen_preimage _ τ.open_source
  have hyR : y.1 ∈ range I := ⟨y, rfl⟩
  have hIy : I.symm y.1 = y := I.left_inv y
  have hyO : y.1 ∈ O := by
    show I.symm y.1 ∈ τ.source
    rw [hIy]
    exact hy
  have hys : y.1 ∈ s := ⟨hyO, hyR⟩
  have hFy : F y.1 = (τ y).1 := by
    show I (τ (I.symm y.1)) = (τ y).1
    rw [hIy]
    rfl
  have hFR : ∀ x, ∀ i, 0 ≤ F x i := fun x i => (τ (I.symm x)).2 i
  have huniq : UniqueDiffWithinAt ℝ s y.1 := by
    have h := (I.uniqueDiffOn y.1 hyR).inter (hOopen.mem_nhds hyO)
    rwa [inter_comm] at h
  have hFd : HasFDerivWithinAt F (fderivWithin ℝ F s y.1) s y.1 :=
    ((hF y.1 hys).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hFt : MapsTo F s t := by
    intro x hx
    refine ⟨?_, ⟨τ (I.symm x), rfl⟩⟩
    show I.symm (I (τ (I.symm x))) ∈ τ.target
    rw [I.left_inv]
    exact τ.map_source hx.1
  have hGd : HasFDerivWithinAt G (fderivWithin ℝ G t (F y.1)) t (F y.1) :=
    ((hG (F y.1) (hFt hys)).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hGF : ∀ x ∈ s, G (F x) = x := by
    intro x hx
    show I (τ.symm (I.symm (I (τ (I.symm x))))) = x
    rw [I.left_inv, τ.left_inv hx.1, I.right_inv hx.2]
  have hcomp : HasFDerivWithinAt (G ∘ F)
      ((fderivWithin ℝ G t (F y.1)).comp (fderivWithin ℝ F s y.1)) s y.1 :=
    hGd.comp y.1 hFd hFt
  have hid : HasFDerivWithinAt (G ∘ F) (ContinuousLinearMap.id ℝ _) s y.1 :=
    (hasFDerivWithinAt_id y.1 s).congr (fun x hx => hGF x hx) (hGF y.1 hys)
  have hinv : ∀ v, fderivWithin ℝ G t (F y.1) (fderivWithin ℝ F s y.1 v) = v := by
    intro v
    have h := huniq.eq hcomp hid
    exact congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => L v) h
  have hline : ∀ v ∈ P y.1, ∀ᶠ r : ℝ in 𝓝 0, y.1 + r • v ∈ s := by
    intro v hv
    have hc : Continuous fun r : ℝ => y.1 + r • v := by fun_prop
    have hO' : ∀ᶠ r : ℝ in 𝓝 0, y.1 + r • v ∈ O := by
      have hyO0 : y.1 + (0 : ℝ) • v ∈ O := by
        rw [zero_smul, add_zero]
        exact hyO
      exact hc.continuousAt.preimage_mem_nhds (hOopen.mem_nhds hyO0)
    have hpos : ∀ᶠ r : ℝ in 𝓝 0, ∀ i, 0 ≤ (y.1 + r • v) i := by
      rw [eventually_all]
      intro i
      by_cases hi : y.1 i = 0
      · exact Eventually.of_forall fun r => by
          simp [hi, ((hPmem _ _).1 hv) i hi]
      · have h0 : 0 < y.1 i + (0 : ℝ) * v i := by
          simpa using lt_of_le_of_ne (y.2 i) (Ne.symm hi)
        have hci : Continuous fun r : ℝ => y.1 i + r * v i := by fun_prop
        exact ((hci.tendsto 0).eventually (lt_mem_nhds h0)).mono fun r hr => by
          simpa using hr.le
    filter_upwards [hO', hpos] with r h1 h2
    exact ⟨h1, ⟨⟨y.1 + r • v, h2⟩, rfl⟩⟩
  have hlineD : ∀ v, HasDerivAt (fun r : ℝ => y.1 + r • v) v 0 := by
    intro v
    simpa using HasDerivAt.const_add y.1 (HasDerivAt.smul_const (hasDerivAt_id (0 : ℝ)) v)
  have hmaps : ∀ v ∈ P y.1, fderivWithin ℝ F s y.1 v ∈ P (τ y).1 := by
    intro v hv
    refine (hPmem _ _).2 ?_
    intro i hi
    have hD : HasDerivAt (fun r : ℝ => F (y.1 + r • v) i) (fderivWithin ℝ F s y.1 v i) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (hFd.comp_hasDerivAt_of_eq 0 (hlineD v) (hline v hv) (by simp))
    have hmin : IsLocalMin (fun r : ℝ => F (y.1 + r • v) i) 0 := by
      refine Eventually.of_forall fun r => ?_
      show F (y.1 + (0 : ℝ) • v) i ≤ F (y.1 + r • v) i
      rw [zero_smul, add_zero, hFy, hi]
      exact hFR _ i
    exact hmin.hasDerivAt_eq_zero hD
  have hinj : Function.Injective ((fderivWithin ℝ F s y.1).toLinearMap.restrict
      (p := P y.1) (q := P (τ y).1) hmaps) := by
    intro a b hab
    apply Subtype.ext
    have h := congrArg (fun w : P (τ y).1 => fderivWithin ℝ G t (F y.1) w.1) hab
    change fderivWithin ℝ G t (F y.1) (fderivWithin ℝ F s y.1 a.1) =
      fderivWithin ℝ G t (F y.1) (fderivWithin ℝ F s y.1 b.1) at h
    rwa [hinv, hinv] at h
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  have e1 := hPdim y.1
  have e2 := hPdim (τ y).1
  omega

theorem cornerIndex_eq_chartAt_of_mem_maximalAtlas {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanQuadrant n) M] [IsManifold (modelWithCornersEuclideanQuadrant n) ∞ M]
    (e : OpenPartialHomeomorph M (EuclideanQuadrant n))
    (he : e ∈ IsManifold.maximalAtlas (modelWithCornersEuclideanQuadrant n) ∞ M)
    {p : M} (hp : p ∈ e.source) :
    e.cornerIndex p = (chartAt (EuclideanQuadrant n) p).cornerIndex p := by
  set c := chartAt (EuclideanQuadrant n) p with hc
  have hcA : c ∈ IsManifold.maximalAtlas (modelWithCornersEuclideanQuadrant n) ∞ M :=
    IsManifold.chart_mem_maximalAtlas p
  have hcp : p ∈ c.source := mem_chart_source _ p
  have h1 := card_zero_coords_le_of_mem_contDiffGroupoid
    (IsManifold.compatible_of_mem_maximalAtlas he hcA) (y := e p)
    (by simp [e.map_source hp, e.left_inv hp, hcp])
  have h2 := card_zero_coords_le_of_mem_contDiffGroupoid
    (IsManifold.compatible_of_mem_maximalAtlas hcA he) (y := c p)
    (by simp [c.map_source hcp, c.left_inv hcp, hp])
  have ht1 : (e.symm.trans c) (e p) = c p := by
    simp [e.left_inv hp]
  have ht2 : (c.symm.trans e) (c p) = e p := by
    simp [c.left_inv hcp]
  rw [ht1] at h1
  rw [ht2] at h2
  unfold OpenPartialHomeomorph.cornerIndex
  omega

end Manifold.CubeTangleAgreement
