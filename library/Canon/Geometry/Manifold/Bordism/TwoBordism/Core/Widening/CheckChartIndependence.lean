import Canon.Geometry.Manifold.Bordism.TwoBordism.Core
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic

open Set Filter Topology Manifold
open scoped ContDiff

noncomputable section

local notation "𝓠" m:max => modelWithCornersEuclideanQuadrant m

namespace CornerDepthInvariance

variable {m : ℕ}

/-- A vector `v` of `ℝ^m` lies in the kernel of the projection onto the coordinates where `p`
vanishes exactly when the coordinates of `v` vanish wherever those of `p` do. -/
theorem mem_ker_pi_proj_iff {p v : EuclideanSpace ℝ (Fin m)} :
    v ∈ LinearMap.ker (LinearMap.pi fun j : {i : Fin m // p i = 0} =>
      EuclideanSpace.projₗ (𝕜 := ℝ) j.1) ↔ ∀ i, p i = 0 → v i = 0 := by
  simp [funext_iff]

/-- The vectors of `ℝ^m` whose coordinates vanish wherever those of `p` do form a subspace of
dimension `m` less the number of vanishing coordinates of `p`. -/
theorem finrank_ker_pi_proj_add_card (p : EuclideanSpace ℝ (Fin m)) :
    Module.finrank ℝ (LinearMap.ker (LinearMap.pi fun j : {i : Fin m // p i = 0} =>
      EuclideanSpace.projₗ (𝕜 := ℝ) j.1)) +
      (Finset.univ.filter fun i : Fin m => p i = 0).card = m := by
  have hsurj : Function.Surjective
      (LinearMap.pi fun j : {i : Fin m // p i = 0} => EuclideanSpace.projₗ (𝕜 := ℝ) j.1) := by
    intro w
    refine ⟨WithLp.toLp 2 fun i => if h : p i = 0 then w ⟨i, h⟩ else 0, ?_⟩
    funext j
    simp [j.2]
  have h := LinearMap.finrank_range_add_finrank_ker
    (LinearMap.pi fun j : {i : Fin m // p i = 0} => EuclideanSpace.projₗ (𝕜 := ℝ) j.1)
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_fintype_fun_eq_card,
    finrank_euclideanSpace_fin, Fintype.card_subtype] at h
  rw [add_comm]
  exact h

/-- Let `F` map a set `S ⊆ ℝ^m` into a set `S'`, with values in the closed quadrant, and let `G`
undo `F` on `S`. Let `F` be differentiable within `S` at `p ∈ S`, `G` within `S'` at `F p`, and let
every direction `v` whose coordinates vanish wherever those of `p` do keep `p + τ v` in `S` for all
small `τ` of either sign. Then `F p` has at most as many vanishing coordinates as `p`. -/
theorem card_zero_le_of_leftInvOn {S S' : Set (EuclideanSpace ℝ (Fin m))}
    {F G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} {p : EuclideanSpace ℝ (Fin m)}
    (hF : DifferentiableWithinAt ℝ F S p) (hG : DifferentiableWithinAt ℝ G S' (F p))
    (hFS : MapsTo F S S') (hGF : ∀ z ∈ S, G (F z) = z) (hFnn : ∀ z i, 0 ≤ F z i)
    (hline : ∀ v : EuclideanSpace ℝ (Fin m), (∀ i, p i = 0 → v i = 0) →
      ∀ᶠ τ : ℝ in 𝓝 0, p + τ • v ∈ S) :
    (Finset.univ.filter fun i : Fin m => F p i = 0).card ≤
      (Finset.univ.filter fun i : Fin m => p i = 0).card := by
  have hFd : HasFDerivWithinAt F (fderivWithin ℝ F S p) S p := hF.hasFDerivWithinAt
  have hGd : HasFDerivWithinAt G (fderivWithin ℝ G S' (F p)) S' (F p) := hG.hasFDerivWithinAt
  have hlineD : ∀ v, HasDerivAt (fun τ : ℝ => p + τ • v) v 0 := by
    intro v
    simpa using HasDerivAt.const_add p (HasDerivAt.smul_const (hasDerivAt_id (0 : ℝ)) v)
  have hFl : ∀ v, HasDerivWithinAt (F ∘ fun τ : ℝ => p + τ • v) (fderivWithin ℝ F S p v)
      ((fun τ : ℝ => p + τ • v) ⁻¹' S) 0 := fun v =>
    hFd.comp_hasDerivWithinAt_of_eq 0 (hlineD v).hasDerivWithinAt (mapsTo_preimage _ _)
      (by simp)
  have hmaps : ∀ v, (∀ i, p i = 0 → v i = 0) → ∀ i, F p i = 0 →
      fderivWithin ℝ F S p v i = 0 := by
    intro v hv i hi
    have hD : HasDerivAt (fun τ : ℝ => F (p + τ • v) i) (fderivWithin ℝ F S p v i) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        ((hFl v).hasDerivAt (hline v hv))
    have hmin : IsLocalMin (fun τ : ℝ => F (p + τ • v) i) 0 := by
      unfold IsLocalMin IsMinFilter
      refine Eventually.of_forall fun τ => ?_
      show F (p + (0 : ℝ) • v) i ≤ F (p + τ • v) i
      rw [zero_smul, add_zero, hi]
      exact hFnn _ i
    exact hmin.hasDerivAt_eq_zero hD
  have hinvD : ∀ v, (∀ i, p i = 0 → v i = 0) →
      fderivWithin ℝ G S' (F p) (fderivWithin ℝ F S p v) = v := by
    intro v hv
    have h1 : HasDerivAt (G ∘ F ∘ fun τ : ℝ => p + τ • v)
        (fderivWithin ℝ G S' (F p) (fderivWithin ℝ F S p v)) 0 :=
      (hGd.comp_hasDerivWithinAt_of_eq 0 (hFl v) (fun τ hτ => hFS hτ)
        (by simp)).hasDerivAt (hline v hv)
    have h2 : (G ∘ F ∘ fun τ : ℝ => p + τ • v) =ᶠ[𝓝 0] fun τ => p + τ • v := by
      filter_upwards [hline v hv] with τ hτ
      exact hGF _ hτ
    exact (h1.congr_of_eventuallyEq h2.symm).unique (hlineD v)
  have hmapsV : ∀ v ∈ LinearMap.ker (LinearMap.pi fun j : {i : Fin m // p i = 0} =>
      EuclideanSpace.projₗ (𝕜 := ℝ) j.1),
      fderivWithin ℝ F S p v ∈ LinearMap.ker (LinearMap.pi fun j : {i : Fin m // F p i = 0} =>
        EuclideanSpace.projₗ (𝕜 := ℝ) j.1) := fun v hv =>
    mem_ker_pi_proj_iff.2 (hmaps v (mem_ker_pi_proj_iff.1 hv))
  have hinj : Function.Injective ((fderivWithin ℝ F S p).toLinearMap.restrict hmapsV) := by
    intro a b hab
    apply Subtype.ext
    have h := congrArg (fun w => fderivWithin ℝ G S' (F p) w.1) hab
    change fderivWithin ℝ G S' (F p) (fderivWithin ℝ F S p a.1) =
      fderivWithin ℝ G S' (F p) (fderivWithin ℝ F S p b.1) at h
    rwa [hinvD _ (mem_ker_pi_proj_iff.1 a.2), hinvD _ (mem_ker_pi_proj_iff.1 b.2)] at h
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  have e1 := finrank_ker_pi_proj_add_card p
  have e2 := finrank_ker_pi_proj_add_card (F p)
  omega

/-- A `C^∞` local diffeomorphism `T` of `ℝ^m_+` (a member of the groupoid of `C^∞` transformations
read through the model `ℝ^m_+ ⊆ ℝ^m`) does not raise the number of vanishing coordinates: at each
`y` of its source, `T y` has at most as many vanishing coordinates as `y`. -/
theorem card_zero_le_of_mem_contDiffGroupoid
    {T : OpenPartialHomeomorph (EuclideanQuadrant m) (EuclideanQuadrant m)}
    (hT : T ∈ contDiffGroupoid ∞ (𝓠 m)) {y : EuclideanQuadrant m} (hy : y ∈ T.source) :
    (Finset.univ.filter fun i : Fin m => (T y).1 i = 0).card ≤
      (Finset.univ.filter fun i : Fin m => y.1 i = 0).card := by
  have hF : ContDiffOn ℝ ∞ ((𝓠 m) ∘ T ∘ (𝓠 m).symm)
      ((𝓠 m).symm ⁻¹' T.source ∩ range (𝓠 m)) := hT.1
  have hG : ContDiffOn ℝ ∞ ((𝓠 m) ∘ T.symm ∘ (𝓠 m).symm)
      ((𝓠 m).symm ⁻¹' T.target ∩ range (𝓠 m)) := hT.2
  have hrange : ∀ z : EuclideanSpace ℝ (Fin m), (∀ i, 0 ≤ z i) → z ∈ range (𝓠 m) :=
    fun z hz => ⟨⟨z, hz⟩, rfl⟩
  have hyy : (𝓠 m).symm y.1 = y := (𝓠 m).left_inv y
  have hpS : y.1 ∈ (𝓠 m).symm ⁻¹' T.source ∩ range (𝓠 m) := by
    refine ⟨?_, mem_range_self y⟩
    show (𝓠 m).symm y.1 ∈ T.source
    rw [hyy]
    exact hy
  have hFp : ((𝓠 m) ∘ T ∘ (𝓠 m).symm) y.1 = (T y).1 := by
    show (𝓠 m) (T ((𝓠 m).symm y.1)) = (T y).1
    rw [hyy]
    rfl
  have hFS : MapsTo ((𝓠 m) ∘ T ∘ (𝓠 m).symm) ((𝓠 m).symm ⁻¹' T.source ∩ range (𝓠 m))
      ((𝓠 m).symm ⁻¹' T.target ∩ range (𝓠 m)) := by
    intro z hz
    refine ⟨?_, mem_range_self _⟩
    show (𝓠 m).symm ((𝓠 m) (T ((𝓠 m).symm z))) ∈ T.target
    rw [(𝓠 m).left_inv]
    exact T.map_source hz.1
  have hGF : ∀ z ∈ (𝓠 m).symm ⁻¹' T.source ∩ range (𝓠 m),
      ((𝓠 m) ∘ T.symm ∘ (𝓠 m).symm) (((𝓠 m) ∘ T ∘ (𝓠 m).symm) z) = z := by
    intro z hz
    show (𝓠 m) (T.symm ((𝓠 m).symm ((𝓠 m) (T ((𝓠 m).symm z))))) = z
    rw [(𝓠 m).left_inv, T.left_inv hz.1, (𝓠 m).right_inv hz.2]
  have hnn : ∀ z i, 0 ≤ ((𝓠 m) ∘ T ∘ (𝓠 m).symm) z i := fun z i => (T ((𝓠 m).symm z)).2 i
  have hline : ∀ v : EuclideanSpace ℝ (Fin m), (∀ i, y.1 i = 0 → v i = 0) →
      ∀ᶠ τ : ℝ in 𝓝 0, y.1 + τ • v ∈ (𝓠 m).symm ⁻¹' T.source ∩ range (𝓠 m) := by
    intro v hv
    have hc : Continuous fun τ : ℝ => (𝓠 m).symm (y.1 + τ • v) :=
      (𝓠 m).continuous_symm.comp (by fun_prop)
    have hsrc : ∀ᶠ τ : ℝ in 𝓝 0, (𝓠 m).symm (y.1 + τ • v) ∈ T.source := by
      have h0 : (𝓠 m).symm (y.1 + (0 : ℝ) • v) ∈ T.source := by
        rw [zero_smul, add_zero, hyy]
        exact hy
      exact hc.continuousAt.preimage_mem_nhds (T.open_source.mem_nhds h0)
    have hpos : ∀ᶠ τ : ℝ in 𝓝 0, ∀ i, 0 ≤ (y.1 + τ • v) i := by
      rw [eventually_all]
      intro i
      by_cases hi : y.1 i = 0
      · exact Eventually.of_forall fun τ => by simp [hi, hv i hi]
      · have h0 : 0 < y.1 i + (0 : ℝ) * v i := by
          simpa using lt_of_le_of_ne (y.2 i) (Ne.symm hi)
        have hci : Continuous fun τ : ℝ => y.1 i + τ * v i := by fun_prop
        exact ((hci.tendsto 0).eventually (lt_mem_nhds h0)).mono fun τ hτ => by
          simpa using hτ.le
    filter_upwards [hsrc, hpos] with τ h1 h2
    exact ⟨h1, hrange _ h2⟩
  have key := card_zero_le_of_leftInvOn ((hF _ hpS).differentiableWithinAt (by simp))
    ((hG _ (hFS hpS)).differentiableWithinAt (by simp)) hFS hGF hnn hline
  rw [hFp] at key
  exact key

/-- On a `C^∞` manifold with corners `X` modelled on `ℝ^m_+`, two charts `e, e'` of the maximal
`C^∞` atlas give a point `x` of both sources the same number of vanishing coordinates:
`e.cornerIndex x = e'.cornerIndex x`. So the index (the depth) of a point does not depend on the
chart of the smooth structure in which it is read.
Catalogue: qt-def-chart-manifold-with-corners. -/
theorem cornerIndex_eq_of_mem_maximalAtlas {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanQuadrant m) X] [IsManifold (𝓠 m) ∞ X]
    {e e' : OpenPartialHomeomorph X (EuclideanQuadrant m)}
    (he : e ∈ IsManifold.maximalAtlas (𝓠 m) ∞ X) (he' : e' ∈ IsManifold.maximalAtlas (𝓠 m) ∞ X)
    {x : X} (hx : x ∈ e.source ∩ e'.source) :
    e.cornerIndex x = e'.cornerIndex x := by
  have key : ∀ ψ ψ' : OpenPartialHomeomorph X (EuclideanQuadrant m),
      ψ ∈ IsManifold.maximalAtlas (𝓠 m) ∞ X → ψ' ∈ IsManifold.maximalAtlas (𝓠 m) ∞ X →
      x ∈ ψ.source → x ∈ ψ'.source → ψ'.cornerIndex x ≤ ψ.cornerIndex x := by
    intro ψ ψ' hψ hψ' hs hs'
    have hy : ψ x ∈ (ψ.symm.trans ψ').source := by
      rw [OpenPartialHomeomorph.trans_source]
      refine ⟨ψ.map_source hs, ?_⟩
      show ψ.symm (ψ x) ∈ ψ'.source
      rw [ψ.left_inv hs]
      exact hs'
    have hle := card_zero_le_of_mem_contDiffGroupoid
      (IsManifold.compatible_of_mem_maximalAtlas hψ hψ') hy
    have hxx : (ψ.symm.trans ψ') (ψ x) = ψ' x := by
      show ψ' (ψ.symm (ψ x)) = ψ' x
      rw [ψ.left_inv hs]
    rw [hxx] at hle
    exact hle
  exact le_antisymm (key e' e he' he hx.2 hx.1) (key e e' he he' hx.1 hx.2)

/-- On a `C^∞` manifold with corners `X` modelled on `ℝ^m_+`, the index `c(x)` read in the
preferred chart, `ChartedSpace.cornerIndex x`, is the number of vanishing coordinates of `x` in
any chart `e` of the maximal `C^∞` atlas whose source contains `x`.
Catalogue: qt-def-n-manifold-j-nich. -/
theorem cornerIndex_eq_chart_cornerIndex {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanQuadrant m) X] [IsManifold (𝓠 m) ∞ X]
    {e : OpenPartialHomeomorph X (EuclideanQuadrant m)}
    (he : e ∈ IsManifold.maximalAtlas (𝓠 m) ∞ X) {x : X} (hx : x ∈ e.source) :
    ChartedSpace.cornerIndex (m := m) x = e.cornerIndex x :=
  cornerIndex_eq_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x) he
    ⟨mem_chart_source _ x, hx⟩

end CornerDepthInvariance
