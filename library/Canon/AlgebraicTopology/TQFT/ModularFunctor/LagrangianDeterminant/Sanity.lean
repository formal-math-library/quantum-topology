import Canon.AlgebraicTopology.TQFT.ModularFunctor.LagrangianDeterminant
import Canon.Lemmas.ComplementaryLemmas.BorderedSurface
import Canon.Lemmas.ComplementaryLemmas.FlatTorus.Integral
import Canon.Lemmas.ExtendedSurface.CrossingVanishing
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.TensorPower.Basic
import Mathlib.Topology.Homotopy.Affine
import Mathlib.Topology.Homotopy.Lifting

noncomputable section

namespace LHSurface

open Set Filter Topology ComplementaryLemmas EuclideanHalfSpace BorderedRiemannSurface
open scoped Manifold ContDiff

variable {L : Type}

/-- A parametrised boundary point of an lh-surface is not an interior point.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-def-lh-surface. -/
theorem param_not_mem_interior (S : LHSurface L) (i : S.boundaryIndex) (z : Circle) :
    S.param i z ∉ (𝓡∂ 2).interior S.carrier := fun h =>
  Set.disjoint_left.1 (ModelWithCorners.disjoint_interior_boundary (I := 𝓡∂ 2) (M := S.carrier))
    h (S.iUnion_range_param ▸ mem_iUnion.2 ⟨i, z, rfl⟩)

/-- A boundary point of an lh-surface lies on only one parametrised circle.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-def-lh-surface. -/
theorem eq_of_param_eq (S : LHSurface L) {i j : S.boundaryIndex} (z w : Circle)
    (h : S.param i z = S.param j w) : i = j := by
  by_contra hij
  exact Set.disjoint_left.1 (S.param_disjoint hij) ⟨z, rfl⟩ ⟨w, h.symm⟩

/-- Every boundary point of an lh-surface lies on a parametrised circle.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-def-lh-surface. -/
theorem exists_param_eq (S : LHSurface L) {x : S.carrier} (hx : x ∈ (𝓡∂ 2).boundary S.carrier) :
    ∃ i z, S.param i z = x := by
  rw [← S.iUnion_range_param] at hx
  exact mem_iUnion.1 hx

/-- The pullback of a holomorphic function along a morphism is holomorphic.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-def-lh-surface. -/
theorem IsHolomorphicOn.comp {S₁ S₂ : LHSurface L} (f : S₁.Hom S₂) {F : S₂.carrier → ℂ}
    {U : Set S₂.carrier} (hU : IsOpen U) (hF : S₂.IsHolomorphicOn F U) :
    S₁.IsHolomorphicOn (F ∘ f.toHomeomorph) (f.toHomeomorph ⁻¹' U) := by
  refine ⟨hF.1.comp f.toHomeomorph.continuous.continuousOn fun _ h => h, fun c hc z hz => ?_⟩
  obtain ⟨hzim, hzt, hzU⟩ := hz
  have he := f.isBiholomorphism.1
  set e := f.toDiffeomorph
  set p := c.symm (ofComplex z) with hp
  set d := chartAt (EuclideanHalfSpace 2) (e p) with hd
  have hd' : d ∈ atlas (EuclideanHalfSpace 2) S₂.carrier := chart_mem_atlas _ _
  have hde : e p ∈ d.source := mem_chart_source _ _
  have hwim : 0 < (toComplex (d (e p))).im := toComplex_chart_im_pos hd' hde
    ((apply_mem_interior_iff e p).2 (symm_ofComplex_mem_interior hc hzim hzt))
  set G : ℂ → ℂ := toComplex ∘ (d ∘ e ∘ c.symm) ∘ ofComplex with hG
  have hopen : ∀ {V : Set (EuclideanHalfSpace 2)}, IsOpen V →
      IsOpen {u : ℂ | 0 < u.im ∧ ofComplex u ∈ V} := fun hV =>
    (isOpen_lt continuous_const Complex.continuous_im).inter (hV.preimage continuous_ofComplex)
  have hGd : DifferentiableAt ℂ G z := by
    refine (he.2 c hc d hd' z ⟨hzim, hzt, hde⟩).differentiableAt ?_
    exact (hopen (c.continuousOn_symm.isOpen_inter_preimage c.open_target
      (d.open_source.preimage he.1))).mem_nhds ⟨hzim, hzt, hde⟩
  have hw : ofComplex (G z) = d (e p) := ofComplex_toComplex _
  have hFd : DifferentiableAt ℂ (F ∘ d.symm ∘ ofComplex) (G z) := by
    have hmem : (0 : ℝ) < (G z).im ∧ ofComplex (G z) ∈ d.target ∩ d.symm ⁻¹' U := by
      refine ⟨hwim, ?_⟩
      rw [hw]
      refine ⟨d.map_source hde, ?_⟩
      show d.symm (d (e p)) ∈ U
      rw [d.left_inv hde]
      exact hzU
    exact (hF.2 d hd' (G z) hmem).differentiableAt
      ((hopen (d.isOpen_inter_preimage_symm hU)).mem_nhds hmem)
  refine ((hFd.comp z hGd).congr_of_eventuallyEq ?_).differentiableWithinAt
  have hev : ∀ᶠ u in 𝓝 z, ofComplex u ∈ c.target ∩ c.symm ⁻¹' (e ⁻¹' d.source) :=
    continuous_ofComplex.continuousAt.eventually
      ((c.continuousOn_symm.isOpen_inter_preimage c.open_target
        (d.open_source.preimage he.1)).mem_nhds ⟨hzt, hde⟩)
  filter_upwards [hev] with u hu
  simp only [hG, Function.comp_apply, ofComplex_toComplex]
  rw [d.left_inv hu.2]
  rfl

/-- The pullback of an abelian integral of the first kind along a morphism is one.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-con-determinant-line-bundle-det-y. -/
theorem IsAbelianIntegral.comp {S₁ S₂ : LHSurface L} (f : S₁.Hom S₂)
    {I : ∀ x y : S₂.carrier, Path x y → ℂ} (hI : S₂.IsAbelianIntegral I) :
    S₁.IsAbelianIntegral fun _ _ γ => I _ _ (γ.map f.toHomeomorph.continuous) where
  trans γ δ := by rw [Path.map_trans, hI.trans]
  exists_primitive x := by
    obtain ⟨U, hU, hx, F, hF, h⟩ := hI.exists_primitive (f.toHomeomorph x)
    exact ⟨_, hU.preimage f.toHomeomorph.continuous, hx, _, hF.comp f hU,
      fun y z γ hγ => h _ _ _ hγ⟩
  exists_disk i := by
    obtain ⟨j, -, hj⟩ := f.map_param i
    obtain ⟨G, hG, h⟩ := hI.exists_disk j
    refine ⟨G, hG, fun z w γ hγ => ?_⟩
    rw [← h z w ((γ.map f.toHomeomorph.continuous).cast (hj z).symm (hj w).symm)]
    · exact IsPathIntegral.congr I _ _ fun _ => rfl
    · intro t
      obtain ⟨v, hv⟩ := hγ t
      exact ⟨v, (hj v).symm.trans (congrArg f.toHomeomorph hv)⟩

variable {S₁ S₂ : LHSurface L}

/-- The pullback of abelian integrals of the first kind, as a linear map.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-con-determinant-line-bundle-det-y. -/
def Hom.pullback (f : S₁.Hom S₂) : S₂.abelianIntegrals →ₗ[ℂ] S₁.abelianIntegrals where
  toFun I := ⟨_, IsAbelianIntegral.comp f I.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A morphism acts `ℂ`-linearly on `H₁(Σ; ℝ)/H₁(∂Σ; ℝ)`.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-con-determinant-line-bundle-det-y. -/
def Hom.periodsMap (f : S₁.Hom S₂) : S₁.periods →ₗ[ℂ] S₂.periods :=
  f.pullback.dualMap

/-- The class of a loop is natural. -/
theorem realH1Map_loopH1 {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) {x : X}
    (γ : Path x x) : realH1Map f (loopH1 γ) = loopH1 (γ.map f.continuous) := by
  have h : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ.map f.continuous)) =
      FundamentalGroup.map f x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) := rfl
  unfold loopH1
  rw [h]
  exact Hurewicz.loopClass_map (A₀ := ModuleCat.of ℝ ℝ) (LinearEquiv.refl ℝ ℝ) f x
    (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))

/-- The period map sends the class of a loop to the linear form which integrates along it.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-con-determinant-line-bundle-det-y. -/
theorem periodMap_loopH1 (S : LHSurface L) {x : S.carrier} (γ : Path x x) (I : S.abelianIntegrals) :
    (show Module.Dual ℂ S.abelianIntegrals from S.periodMap (loopH1 γ)) I = I.1 x x γ :=
  I.2.isPathIntegral.periodMap_loopH1 γ

/-- Linear maps on first homology which agree on the classes of loops are equal. -/
theorem realH1_ext {X V : Type} [TopologicalSpace X] [AddCommGroup V] [Module ℝ V]
    {P Q : realH1 X →ₗ[ℝ] V} (h : ∀ (x : X) (γ : Path x x), P (loopH1 γ) = Q (loopH1 γ)) : P = Q :=
  sub_eq_zero.1 (eq_zero_of_loopH1_eq_zero fun x γ => sub_eq_zero.2 (h x γ))

/-- The action of a morphism on `H₁(Σ; ℝ)/H₁(∂Σ; ℝ)` is the one on homology, so the complex structure
belongs to the Riemann surface.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-con-determinant-line-bundle-det-y. -/
theorem Hom.periodsMap_periodMap (f : S₁.Hom S₂) (x : realH1 S₁.carrier) :
    f.periodsMap (S₁.periodMap x) = S₂.periodMap (realH1MapHomeomorph f.toHomeomorph x) := by
  have h : f.periodsMap.restrictScalars ℝ ∘ₗ S₁.periodMap =
      S₂.periodMap ∘ₗ realH1MapHomeomorph f.toHomeomorph := by
    refine realH1_ext fun x γ => LinearMap.ext fun I => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, realH1Map_loopH1]
    exact (S₁.periodMap_loopH1 γ (f.pullback I)).trans (S₂.periodMap_loopH1 _ I).symm
  exact LinearMap.congr_fun h x

/-- The identity morphism of an lh-surface.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-def-lh-surface. -/
def Hom.refl (S : LHSurface L) : S.Hom S where
  toDiffeomorph := Diffeomorph.refl _ _ _
  isBiholomorphism := isBiholomorphism_refl
  map_param i := ⟨i, rfl, fun _ => rfl⟩

/-- The inverse of a morphism of lh-surfaces.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-def-lh-surface. -/
def Hom.symm (f : S₁.Hom S₂) : S₂.Hom S₁ where
  toDiffeomorph := f.toDiffeomorph.symm
  isBiholomorphism := f.isBiholomorphism.symm
  map_param j := by
    have h : f.toDiffeomorph.symm (S₂.param j 1) ∈ (𝓡∂ 2).boundary S₁.carrier :=
      (apply_mem_boundary_iff f.toDiffeomorph.symm _).2
        (S₂.iUnion_range_param ▸ mem_iUnion.2 ⟨j, 1, rfl⟩)
    obtain ⟨i, z, hz⟩ := S₁.exists_param_eq h
    obtain ⟨j', hl, hj⟩ := f.map_param i
    obtain rfl : j' = j := S₂.eq_of_param_eq z 1 <| by
      rw [← hj, hz, f.toDiffeomorph.apply_symm_apply]
    exact ⟨i, hl.symm, fun z => by rw [← hj, f.toDiffeomorph.symm_apply_apply]⟩

/-- A morphism acts injectively on `H₁(Σ; ℝ)/H₁(∂Σ; ℝ)`.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-con-determinant-line-bundle-det-y. -/
theorem Hom.periodsMap_injective (f : S₁.Hom S₂) : Function.Injective f.periodsMap := by
  refine Function.LeftInverse.injective (g := f.symm.periodsMap) fun v => LinearMap.ext fun I => ?_
  refine congrArg (show Module.Dual ℂ S₁.abelianIntegrals from v) (Subtype.ext ?_)
  exact funext fun x => funext fun y => funext fun γ =>
    IsPathIntegral.congr I.1 _ _ fun t => f.toDiffeomorph.symm_apply_apply (γ t)

/-- The boundary circles are zero in `H₁(Σ; ℝ)/H₁(∂Σ; ℝ)`.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-con-determinant-line-bundle-det-y. -/
theorem periodMap_comp_boundary (S : LHSurface L) :
    S.periodMap ∘ₗ realH1Map
      ⟨((↑) : (𝓡∂ 2).boundary S.carrier → S.carrier), continuous_subtype_val⟩ = 0 := by
  refine realH1_ext fun x γ => LinearMap.ext fun I => ?_
  rw [LinearMap.comp_apply, realH1Map_loopH1]
  refine (S.periodMap_loopH1 _ I).trans ?_
  obtain ⟨i, z, hz⟩ := S.exists_param_eq x.2
  have hcl (j : S.boundaryIndex) : IsClosed {t | (γ t : S.carrier) ∈ range (S.param j)} := by
    have h : range (S.param j) = (fun t : ℝ => S.param j (Circle.exp t)) '' Icc (-Real.pi) Real.pi := by
      refine Subset.antisymm ?_ (image_subset_iff.2 fun t _ => ⟨_, rfl⟩)
      rintro _ ⟨w, rfl⟩
      exact ⟨Complex.arg w, Ioc_subset_Icc_self (Complex.arg_mem_Ioc w),
        congrArg (S.param j) (Circle.exp_arg w)⟩
    rw [h]
    exact (isCompact_Icc.image (S.contMDiff_param j).continuous).isClosed.preimage
      (continuous_subtype_val.comp γ.continuous)
  have hop : IsOpen {t | (γ t : S.carrier) ∈ range (S.param i)} := by
    have h : {t | (γ t : S.carrier) ∈ range (S.param i)}ᶜ =
        ⋃ j : {j // j ≠ i}, {t | (γ t : S.carrier) ∈ range (S.param j)} := by
      ext t
      rw [mem_compl_iff, mem_iUnion]
      constructor
      · intro ht
        obtain ⟨j, hj⟩ := S.exists_param_eq (γ t).2
        exact ⟨⟨j, fun h => ht (h ▸ hj)⟩, hj⟩
      · rintro ⟨⟨j, hj⟩, w, hw⟩ ⟨v, hv⟩
        exact hj (S.eq_of_param_eq w v (hw.trans hv.symm))
    rw [← isClosed_compl_iff, h]
    exact isClosed_iUnion_of_finite fun j => hcl j
  have hall := IsClopen.eq_univ ⟨hcl i, hop⟩ ⟨0, z, hz.trans (congrArg Subtype.val γ.source.symm)⟩
  obtain ⟨G, -, h⟩ := I.2.exists_disk i
  have h0 := h z z ((γ.map continuous_subtype_val).cast hz hz) fun t =>
    eq_univ_iff_forall.1 hall t
  exact (IsPathIntegral.congr I.1 (γ.map continuous_subtype_val)
    ((γ.map continuous_subtype_val).cast hz hz) fun _ => rfl).trans (h0.trans (sub_self _))

section Torus

variable (τ : UpperHalfPlane)

/-- The flat torus `ℂ / (ℤ + τ ℤ)` as an lh-surface without boundary circles.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-def-lh-surface. -/
def torus : LHSurface L where
  carrier := FlatTorus τ
  boundaryIndex := Empty
  param := isEmptyElim
  contMDiff_param := isEmptyElim
  boundarySpeed_param_pos := isEmptyElim
  param_injective := isEmptyElim
  param_disjoint := isEmptyElim
  iUnion_range_param := by rw [FlatTorus.boundary_eq_empty, iUnion_of_empty]
  label := isEmptyElim

variable {τ}

/-- On the torus the integral of `dz` is an abelian integral of the first kind.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-con-determinant-line-bundle-det-y. -/
theorem isAbelianIntegral_integral :
    (torus τ : LHSurface L).IsAbelianIntegral (FlatTorus.integral (τ := τ)) where
  trans := FlatTorus.isFirstKind_integral.trans
  exists_primitive p := by
    obtain ⟨U, hU, hp, F, hF, h⟩ := FlatTorus.isFirstKind_integral.exists_potential p
    exact ⟨U, hU, hp, F,
      ⟨continuousOn_of_boundary_eq_empty (FlatTorus.boundary_eq_empty τ) hU hF, hF⟩, h⟩
  exists_disk := fun i => Empty.elim i

/-- On the torus every abelian integral of the first kind is a multiple of the integral of `dz`.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-con-determinant-line-bundle-det-y. -/
theorem torus_integral_eq {I : ∀ p q : FlatTorus τ, Path p q → ℂ}
    (hI : (torus τ : LHSurface L).IsAbelianIntegral I) {p q : FlatTorus τ} (γ : Path p q) :
    I p q γ = I _ _ (FlatTorus.fstCircle τ) * FlatTorus.integral p q γ :=
  FlatTorus.eq_mul_integral ⟨hI.trans, fun p => by
    obtain ⟨U, hU, hp, F, hF, h⟩ := hI.exists_primitive p
    exact ⟨U, hU, hp, F, hF.2, h⟩⟩ γ

/-- The complex structure of `H₁` of the torus `ℂ / (ℤ + τ ℤ)` is that of the Riemann surface: the
second circle is `τ` times the first.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-con-determinant-line-bundle-det-y. -/
theorem torus_periodMap_sndCircle :
    (torus τ : LHSurface L).periodMap (loopH1 (FlatTorus.sndCircle τ)) =
      (τ : ℂ) • (torus τ : LHSurface L).periodMap (loopH1 (FlatTorus.fstCircle τ)) := by
  refine LinearMap.ext fun I => ?_
  refine (periodMap_loopH1 _ _ I).trans ?_
  rw [torus_integral_eq I.2, FlatTorus.integral_sndCircle, mul_comm]
  exact congrArg ((τ : ℂ) * ·) (periodMap_loopH1 _ _ I).symm

/-- The first circle of the torus is not zero in `H₁`.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-con-determinant-line-bundle-det-y. -/
theorem torus_periodMap_fstCircle_ne_zero :
    (torus τ : LHSurface L).periodMap (loopH1 (FlatTorus.fstCircle τ)) ≠ 0 := by
  intro h
  have h' := (periodMap_loopH1 (torus τ : LHSurface L) (FlatTorus.fstCircle τ)
    ⟨_, isAbelianIntegral_integral⟩).symm.trans (LinearMap.congr_fun h _)
  exact one_ne_zero (FlatTorus.integral_fstCircle.symm.trans h')

/-- `H₁` of a torus has complex dimension one.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-con-determinant-line-bundle-det-y. -/
theorem torus_finrank_periods : Module.finrank ℂ (torus τ : LHSurface L).periods = 1 := by
  refine (Subspace.dual_finrank_eq (K := ℂ)).trans ?_
  refine finrank_eq_one (⟨_, isAbelianIntegral_integral⟩ : (torus τ : LHSurface L).abelianIntegrals)
    (fun h => one_ne_zero (FlatTorus.integral_fstCircle.symm.trans (congrFun (congrFun (congrFun
      (congrArg Subtype.val h) _) _) (FlatTorus.fstCircle τ)))) fun I => ?_
  exact ⟨I.1 _ _ (FlatTorus.fstCircle τ), Subtype.ext <| funext fun p => funext fun q =>
    funext fun γ => (torus_integral_eq I.2 γ).symm⟩

end Torus

section Disk

open Metric Canon.Models

/-- Two functions on the closed unit disc, holomorphic inside, which agree on the unit circle up to
inversion and a constant are constant: together they are a function on the sphere. -/
theorem eqOn_const_of_inv {f G : ℂ → ℂ} (hf : DiffContOnCl ℂ f (ball 0 1))
    (hG : DiffContOnCl ℂ G (ball 0 1))
    (h : ∀ z w : Circle, f w - f z = G (w⁻¹ : Circle) - G (z⁻¹ : Circle)) :
    EqOn f (fun _ => f 0) (closedBall 0 1) := by
  have hcl : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball _ one_ne_zero
  have hfr : frontier (ball (0 : ℂ) 1) = sphere 0 1 := frontier_ball _ one_ne_zero
  -- the conjugate of `f - f 0` on the circle extends to the disc as well
  let k (z : ℂ) : ℂ := starRingEnd ℂ (G (starRingEnd ℂ z) - G 1 + (f 1 - f 0))
  have hk : DiffContOnCl ℂ k (ball 0 1) := by
    refine ⟨fun z hz => ?_, ?_⟩
    · have hz' : starRingEnd ℂ z ∈ ball (0 : ℂ) 1 := by simpa using hz
      have h1 : DifferentiableAt ℂ (fun z => G z - G 1 + (f 1 - f 0)) (starRingEnd ℂ z) :=
        ((hG.differentiableAt isOpen_ball hz').sub_const _).add_const _
      have h2 := h1.conj_conj
      rw [Complex.conj_conj] at h2
      exact h2.differentiableWithinAt
    · rw [hcl]
      refine Complex.continuous_conj.comp_continuousOn (((ContinuousOn.comp (hcl ▸ hG.continuousOn)
        Complex.continuous_conj.continuousOn fun z hz => ?_).sub continuousOn_const).add
          continuousOn_const)
      simpa using hz
  have hke (z : ℂ) (hz : z ∈ sphere (0 : ℂ) 1) : k z = starRingEnd ℂ (f z - f 0) := by
    have h1 := h 1 ⟨z, hz⟩
    have h2 : ((⟨z, hz⟩ : Circle)⁻¹ : Circle) = (starRingEnd ℂ z : ℂ) :=
      Circle.coe_inv_eq_conj _
    rw [h2] at h1
    simp only [inv_one, Circle.coe_one] at h1
    simp only [k, ← h1]
    congr 1
    ring
  let H (z : ℂ) : ℂ := (f z - f 0) * k z
  have hH : DiffContOnCl ℂ (fun z => Complex.exp (-H z)) (ball 0 1) :=
    Complex.differentiable_exp.comp_diffContOnCl ((hf.sub_const (f 0)).smul hk).neg
  have hHe (z : ℂ) (hz : z ∈ sphere (0 : ℂ) 1) : H z = (‖f z - f 0‖ ^ 2 : ℝ) := by
    simp only [H, hke z hz]
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hle : ∀ z ∈ closure (ball (0 : ℂ) 1), ‖Complex.exp (-H z)‖ ≤ 1 :=
    fun z hz => Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hH (fun w hw => by
      rw [hfr] at hw
      rw [hHe w hw, ← Complex.ofReal_neg, Complex.norm_exp_ofReal]
      exact Real.exp_le_one_iff.2 (neg_nonpos.2 (sq_nonneg _))) hz
  have h0 : H 0 = 0 := by simp [H]
  have hone := Complex.eqOn_closure_of_isPreconnected_of_isMaxOn_norm
    (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball hH (mem_ball_self one_pos) (fun z hz => by
      simpa [h0] using hle z (subset_closure hz))
  have hcirc : EqOn f (fun _ => f 0) (frontier (ball 0 1)) := fun z hz => by
    have h1 := hone (frontier_subset_closure hz)
    rw [hfr] at hz
    simp only [Function.const_apply, h0, neg_zero, Complex.exp_zero, hHe z hz] at h1
    have h2 := congrArg norm h1
    rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal, norm_one, Real.exp_eq_one_iff,
      neg_eq_zero] at h2
    exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2))
  rw [← hcl]
  exact Complex.eqOn_closure_of_eqOn_frontier isBounded_ball hf diffContOnCl_const hcirc

/-- The closed unit disc as an lh-surface: its boundary circle is parametrised by itself and labelled
by `a`.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-def-lh-surface. -/
def disk (a : L) : LHSurface L where
  carrier := CayleyDisc.Surface
  boundaryIndex := Unit
  param _ := circlePoint
  contMDiff_param _ := contMDiff_circlePoint
  boundarySpeed_param_pos _ := boundarySpeed_circlePoint
  param_injective _ z w h := Subtype.ext (congrArg CayleyDisc.val h)
  param_disjoint _ _ h := absurd rfl h
  iUnion_range_param := by rw [iUnion_const, range_circlePoint]
  label _ := a

/-- The segment between two points of the disc. -/
def segment (p q : CayleyDisc.Surface) : Path p q where
  toFun t := ⟨AffineMap.lineMap (CayleyDisc.val p) (CayleyDisc.val q) (t : ℝ),
    (convex_closedBall (0 : ℂ) 1).lineMap_mem p.2 q.2 t.2⟩
  continuous_toFun := Continuous.subtype_mk
    (AffineMap.lineMap_continuous.comp continuous_subtype_val) _
  source' := CayleyDisc.val_injective (AffineMap.lineMap_apply_zero _ _)
  target' := CayleyDisc.val_injective (AffineMap.lineMap_apply_one _ _)

instance : SimplyConnectedSpace CayleyDisc.Surface :=
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  inferInstanceAs (SimplyConnectedSpace (closedBall (0 : ℂ) 1))

/-- The disc glued to the boundary circle turns the disc into a sphere, which has no abelian integrals
of the first kind.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-con-determinant-line-bundle-det-y. -/
theorem disk_integral_eq_zero {a : L} {I : ∀ p q : CayleyDisc.Surface, Path p q → ℂ}
    (hI : (disk a).IsAbelianIntegral I) {p q : CayleyDisc.Surface} (γ : Path p q) :
    I p q γ = 0 := by
  classical
  let o : CayleyDisc.Surface := ⟨0, mem_closedBall_self zero_le_one⟩
  let Φ (p : CayleyDisc.Surface) : ℂ := I o p (segment o p)
  have hΦ {p q : CayleyDisc.Surface} (γ : Path p q) : I p q γ = Φ q - Φ p := by
    have h := hI.isPathIntegral.eq_of_homotopic
      (SimplyConnectedSpace.paths_homotopic ((segment o p).trans γ) (segment o q))
    exact eq_sub_of_add_eq' ((hI.trans (segment o p) γ).symm.trans h)
  -- near each point `Φ` is a holomorphic function
  have hloc (p : CayleyDisc.Surface) : ∃ U, IsOpen U ∧ p ∈ U ∧ ∃ F, (disk a).IsHolomorphicOn F U ∧
      ∀ᶠ q in 𝓝 p, Φ q = F q - F p + Φ p := by
    obtain ⟨U, hU, hp, F, hF, h⟩ := hI.exists_primitive p
    refine ⟨U, hU, hp, F, hF, ?_⟩
    obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hU
    obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.1 hV _ hp
    filter_upwards [CayleyDisc.continuous_val.continuousAt.preimage_mem_nhds
      (Metric.ball_mem_nhds _ hr)] with q hq
    rw [← h p q (segment p q) fun t => hrV ((convex_ball _ r).lineMap_mem (mem_ball_self hr) hq t.2),
      hΦ, sub_add_cancel]
  have hcont : Continuous Φ := continuous_iff_continuousAt.2 fun p => by
    obtain ⟨U, hU, hp, F, hF, h⟩ := hloc p
    exact ContinuousAt.congr (((hF.1.continuousAt (hU.mem_nhds hp)).sub continuousAt_const).add
      continuousAt_const) (h.mono fun _ => Eq.symm)
  let f (w : ℂ) : ℂ := if h : w ∈ closedBall (0 : ℂ) 1 then Φ ⟨w, h⟩ else 0
  have hfval (p : CayleyDisc.Surface) : f (CayleyDisc.val p) = Φ p := dif_pos p.2
  have hf : DiffContOnCl ℂ f (ball 0 1) := by
    refine ⟨fun w hw => DifferentiableAt.differentiableWithinAt ?_, ?_⟩
    · let p : CayleyDisc.Surface := ⟨w, ball_subset_closedBall hw⟩
      obtain ⟨U, hU, hp, F, hF, h⟩ := hloc p
      have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
      have hne {u : ℂ} (hu : ‖u‖ < 1) : CayleyDisc.centre true - u ≠ 0 := sub_ne_zero.2 fun h =>
        absurd (h ▸ CayleyDisc.norm_centre true) hu.ne
      have him : 0 < (CayleyDisc.cayley true w).im := by
        rw [CayleyDisc.im_cayley]
        exact div_pos (by nlinarith [norm_nonneg w]) (pow_pos (norm_pos_iff.2 (hne hw1)) 2)
      have hinv (u : CayleyDisc.Surface) (hu : ‖CayleyDisc.val u‖ < 1) :
          (CayleyDisc.chart true).symm (ofComplex (CayleyDisc.cayley true (CayleyDisc.val u))) = u :=
        (CayleyDisc.chart true).left_inv fun h => hne hu (sub_eq_zero.2 h.symm)
      have hd := (hF.2 (CayleyDisc.chart true) ⟨true, rfl⟩).differentiableAt
        (x := CayleyDisc.cayley true w) (((isOpen_lt continuous_const Complex.continuous_im).inter
          (((CayleyDisc.chart true).isOpen_inter_preimage_symm hU).preimage
            continuous_ofComplex)).mem_nhds ⟨him, trivial, (congrArg (· ∈ U) (hinv p hw1)).mpr hp⟩)
      have hd' : DifferentiableAt ℂ (CayleyDisc.cayley true) w :=
        ((differentiableAt_id.const_add _).const_mul _).div (differentiableAt_id.const_sub _)
          (hne hw1)
      refine (((hd.comp w hd').sub_const (F p)).add_const (Φ p)).congr_of_eventuallyEq ?_
      have h' : ∀ᶠ u in 𝓝 w, ∀ q : CayleyDisc.Surface, CayleyDisc.val q = u →
          Φ q = F q - F p + Φ p := eventually_comap.1 (nhds_induced CayleyDisc.val p ▸ h)
      filter_upwards [h', isOpen_ball.mem_nhds hw] with u hu hub
      have hub1 : ‖u‖ < 1 := mem_ball_zero_iff.1 hub
      let q : CayleyDisc.Surface := ⟨u, ball_subset_closedBall hub⟩
      exact ((hfval q).trans (hu q rfl)).trans
        (congrArg (fun q => F q - F p + Φ p) (hinv q hub1).symm)
    · rw [closure_ball _ one_ne_zero, continuousOn_iff_continuous_domRestrict]
      exact hcont.congr fun p => (hfval p).symm
  obtain ⟨G, hG, h⟩ := hI.exists_disk ()
  have hfG (z w : Circle) : f w - f z = G (w⁻¹ : Circle) - G (z⁻¹ : Circle) := by
    have hc : Continuous circlePoint := Continuous.subtype_mk continuous_subtype_val _
    exact (congrArg₂ (· - ·) (hfval (circlePoint w)) (hfval (circlePoint z))).trans ((hΦ _).symm.trans
      (h z w ((PathConnectedSpace.somePath z w).map hc) fun t => ⟨_, rfl⟩))
  have key := eqOn_const_of_inv hf hG hfG
  have hf' (p : CayleyDisc.Surface) : Φ p = f 0 := (hfval p).symm.trans (key p.2)
  rw [hΦ, hf', hf', sub_self]

/-- The disc has no first homology modulo its boundary.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-con-determinant-line-bundle-det-y. -/
theorem subsingleton_disk_periods (a : L) : Subsingleton (disk a).periods :=
  ⟨fun v w => LinearMap.ext fun I => by
    have h : I = 0 := Subtype.ext (funext fun _ => funext fun _ => funext fun γ =>
      disk_integral_eq_zero I.2 γ)
    rw [h]
    exact (map_zero (show Module.Dual ℂ (disk a).abelianIntegrals from v)).trans
      (map_zero (show Module.Dual ℂ (disk a).abelianIntegrals from w)).symm⟩

end Disk

end LHSurface

section MarkedStructures

open Set TensorProduct LinearAlgebra.Projectivization
open scoped Manifold

variable {L : Type}

/-- An lh-surface with empty underlying surface has no boundary circles.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-def-lh-surface. -/
theorem LHSurface.isEmpty_boundaryIndex (S : LHSurface L) [IsEmpty S.carrier] :
    IsEmpty S.boundaryIndex :=
  ⟨fun i => isEmptyElim (S.param i 1)⟩

/-- The empty lh-surface.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-def-lh-surface. -/
def LHSurface.empty : LHSurface L :=
  letI : ChartedSpace (EuclideanHalfSpace 2) Empty := ChartedSpace.empty _ _
  haveI : BorderedRiemannSurface Empty :=
    { toIsManifold := inferInstance
      toT2Space := inferInstance
      isHolomorphicInside := fun _ h => absurd h (notMem_empty _) }
  { carrier := Empty
    boundaryIndex := Empty
    param := fun i => isEmptyElim i
    contMDiff_param := fun i => isEmptyElim i
    boundarySpeed_param_pos := fun i => isEmptyElim i
    param_injective := fun i => isEmptyElim i
    param_disjoint := fun i => isEmptyElim i
    iUnion_range_param := Subsingleton.elim _ _
    label := fun i => isEmptyElim i }

/-- The fields of an lh-surface are jointly satisfiable: the empty lh-surface exists.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-def-lh-surface. -/
theorem LHSurface.exists_isEmpty_carrier : ∃ S : LHSurface L, IsEmpty S.carrier :=
  ⟨LHSurface.empty, inferInstanceAs (IsEmpty Empty)⟩

variable [ModularFunctor.LabelSet L]

section HMF

variable [Finite L] (E : HolomorphicModularFunctor L)

/-- (2.4) for lh-surfaces: `E(∅) ≅ ℂ`.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered (Axiom (2.4) for
lh-surfaces).
Catalogue: qt-def-modular-functor-4. -/
theorem HolomorphicModularFunctor.nonempty_linearEquiv_of_isEmpty (S : LHSurface L)
    (hS : IsEmpty S.carrier) : Nonempty (E.space S ≃ₗ[ℂ] ℂ) := by
  have := E.finiteDimensional S
  exact ⟨LinearEquiv.ofFinrankEq _ _ (by rw [E.emptySurface S hS, Module.finrank_self])⟩

/-- (2.5) for lh-surfaces: `E` of a disk labelled `a ≠ 1` is zero.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered (Axiom (2.5) for
lh-surfaces).
Catalogue: qt-def-modular-functor-4. -/
theorem HolomorphicModularFunctor.subsingleton_of_isDisk (S : LHSurface L) (hS : S.IsDisk)
    (i : S.boundaryIndex) (hi : S.label i ≠ ModularFunctor.LabelSet.one) :
    Subsingleton (E.space S) := by
  have := E.finiteDimensional S
  exact Module.finrank_zero_iff.1 ((E.disk S hS i).2 hi)

/-- (2.1) for lh-surfaces: `dim E(Σ₁ ⊔ Σ₂) = dim E(Σ₁) · dim E(Σ₂)`.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered (Axiom (2.1) for
lh-surfaces).
Catalogue: qt-def-modular-functor-4. -/
theorem HolomorphicModularFunctor.finrank_of_isDisjointUnionVia {S₁ S₂ S : LHSurface L}
    (e : S.carrier ≃ₜ S₁.carrier ⊕ S₂.carrier) (he : S₁.IsDisjointUnionVia S₂ S e) :
    Module.finrank ℂ (E.space S) =
      Module.finrank ℂ (E.space S₁) * Module.finrank ℂ (E.space S₂) := by
  have := E.finiteDimensional S₁
  have := E.finiteDimensional S₂
  rw [(E.disjointUnion e he).finrank_eq, Module.finrank_tensorProduct]

end HMF

variable {φ : PLCircleEquiv} {Y : LabeledExtendedSurface L}

/-- `∼` is reflexive: `(Σ, h) ∼ (Σ, h)` through the identity.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-def-space-of-lh-structures-c-y. -/
theorem LHStructure.rel_refl (p : LHStructure φ Y) : p.Rel p :=
  ⟨LHSurface.Hom.refl _, ⟨ContinuousMap.HomotopyRel.refl _ _⟩⟩

namespace LHStructure

/-- The complex numbers `c` with `b = c a` in `H₁(Y; ℝ)/H₁(∂Y; ℝ)`, for the complex structure which
the marked Riemann surface puts on it.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-def-space-of-lh-structures-c-y. -/
def quotients (p : LHStructure φ Y) (a b : realH1 Y.toExtendedSurface.carrier) : Set ℂ :=
  {c | p.surface.periodMap (realH1MapHomeomorph p.marking.symm b) =
    c • p.surface.periodMap (realH1MapHomeomorph p.marking.symm a)}

/-- Homotopic maps have the same effect on first homology. -/
theorem realH1Map_eq_of_homotopy {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]
    {f g : C(X, Z)} (H : f.Homotopy g) : realH1Map f = realH1Map g :=
  congrArg ModuleCat.Hom.hom
    (TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor (C := ModuleCat.{0} ℝ)
      (f := TopCat.ofHom f) (g := TopCat.ofHom g) H (ModuleCat.of ℝ ℝ) 1)

/-- A homeomorphism and its inverse have inverse effects on first homology. -/
theorem realH1MapHomeomorph_symm_apply {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]
    (e : X ≃ₜ Z) (y : realH1 X) :
    realH1MapHomeomorph e.symm (realH1MapHomeomorph e y) = y := by
  rw [← LinearMap.comp_apply, ← realH1MapHomeomorph_trans, e.self_trans_symm,
    realH1MapHomeomorph_refl, LinearMap.id_apply]

/-- The complex structure of `H₁(Y; ℝ)/H₁(∂Y; ℝ)` depends only on the point of `C(Y)`.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-def-space-of-lh-structures-c-y. -/
theorem Rel.quotients_eq {p q : LHStructure φ Y} (h : p.Rel q)
    (a b : realH1 Y.toExtendedSurface.carrier) : p.quotients a b = q.quotients a b := by
  obtain ⟨g, ⟨H⟩⟩ := h
  have hm (x : realH1 Y.toExtendedSurface.carrier) :
      q.surface.periodMap (realH1MapHomeomorph q.marking.symm x) =
        g.periodsMap (p.surface.periodMap (realH1MapHomeomorph p.marking.symm x)) := by
    rw [g.periodsMap_periodMap]
    refine congrArg _ ?_
    have h : realH1MapHomeomorph q.marking ∘ₗ realH1MapHomeomorph g.toHomeomorph =
        realH1MapHomeomorph p.marking := by
      rw [← realH1MapHomeomorph_trans]
      exact realH1Map_eq_of_homotopy H.toHomotopy
    have h' := LinearMap.congr_fun h (realH1MapHomeomorph p.marking.symm x)
    rw [LinearMap.comp_apply] at h'
    rw [← realH1MapHomeomorph_symm_apply q.marking (realH1MapHomeomorph g.toHomeomorph _), h']
    exact congrArg _ (realH1MapHomeomorph_symm_apply p.marking.symm x).symm
  ext c
  rw [quotients, quotients, mem_ofPred_eq, mem_ofPred_eq, hm, hm, ← map_smul g.periodsMap,
    g.periodsMap_injective.eq_iff]

end LHStructure

/-- The complex numbers `c` with `b = c a` in `H₁(Y; ℝ)/H₁(∂Y; ℝ)`, as a function on `C(Y)`.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-def-space-of-lh-structures-c-y. -/
def LHStructureSpace.quotients (x : LHStructureSpace φ Y)
    (a b : realH1 Y.toExtendedSurface.carrier) : Set ℂ :=
  Quot.lift (fun p => p.quotients a b) (fun _ _ h => h.quotients_eq a b) x

/-- On a torus `Y` the number `τ` can be read off the point of `C(Y)` which the marked flat torus
`ℂ / (ℤ + τ ℤ)` gives: the second circle is `τ` times the first. So tori with different `τ` and
markings which agree on homology give different points.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-def-space-of-lh-structures-c-y. -/
theorem LHStructureSpace.quotients_torus {τ : UpperHalfPlane}
    (h : (LHSurface.torus τ : LHSurface L).carrier ≃ₜ Y.toExtendedSurface.carrier) (ho) (hm) :
    LHStructureSpace.quotients (Quot.mk _ ⟨LHSurface.torus τ, h, ho, hm⟩ : LHStructureSpace φ Y)
      (realH1MapHomeomorph h (ComplementaryLemmas.loopH1 (ComplementaryLemmas.FlatTorus.fstCircle τ)))
      (realH1MapHomeomorph h (ComplementaryLemmas.loopH1 (ComplementaryLemmas.FlatTorus.sndCircle τ))) = {(τ : ℂ)} := by
  ext c
  show (LHSurface.torus τ : LHSurface L).periodMap (realH1MapHomeomorph h.symm _) =
    c • (LHSurface.torus τ : LHSurface L).periodMap (realH1MapHomeomorph h.symm _) ↔ _
  rw [LHStructure.realH1MapHomeomorph_symm_apply h, LHStructure.realH1MapHomeomorph_symm_apply h, LHSurface.torus_periodMap_sndCircle, mem_singleton_iff]
  exact (smul_left_injective ℂ LHSurface.torus_periodMap_fstCircle_ne_zero).eq_iff.trans eq_comm

/-- Isotopy through embeddings is symmetric (run the homotopy backwards).
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-def-space-of-lh-structures-c-y. -/
theorem isotopicThroughEmbeddings_symm {X : Type} [TopologicalSpace X]
    {c c' : C(stdPLTriangle, X)} (h : IsotopicThroughEmbeddings c c') :
    IsotopicThroughEmbeddings c' c := by
  obtain ⟨H, hH, h0, h1⟩ := h
  refine ⟨⟨fun p => H (unitInterval.symm p.1, p.2), by fun_prop⟩,
    fun t => hH (unitInterval.symm t), fun x => ?_, fun x => ?_⟩
  · simpa only [ContinuousMap.coe_mk, unitInterval.symm_zero] using h1 x
  · simpa only [ContinuousMap.coe_mk, unitInterval.symm_one] using h0 x

/-- Orientation exclusion: if `f` reverses the orientation of `Y` (no positive chart is carried,
up to isotopy through embeddings, to a positive chart), then `f ∘ h` is not an admissible marking
of `Σ` for any marked lh-structure `(Σ, h)` (as soon as `Σ°` has a positive chart). So `C(Y)`
contains no lh-structures on `-Y`.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-def-space-of-lh-structures-c-y. -/
theorem LHStructure.not_isOrientationPreserving_trans (p : LHStructure φ Y)
    (f : Y.toExtendedSurface.carrier ≃ₜ Y.toExtendedSurface.carrier)
    (hf : ∀ c, Y.toExtendedSurface.IsPositiveChart c →
      ∀ c', Y.toExtendedSurface.IsPositiveChart c' →
      ¬ Relation.ReflTransGen IsotopicThroughEmbeddings ((⟨f, f.continuous⟩ : C(_, _)).comp c) c')
    {c : C(stdPLTriangle, p.surface.carrier)} (hc : p.surface.IsPositiveChart c) :
    ¬ p.surface.IsOrientationPreserving Y.toExtendedSurface
      ⟨p.marking.trans f, (p.marking.trans f).continuous⟩ := by
  intro h
  obtain ⟨c₂, hc₂, h₂⟩ := h c hc
  obtain ⟨c₁, hc₁, h₁⟩ := p.isOrientationPreserving c hc
  let G : C(Y.toExtendedSurface.carrier, Y.toExtendedSurface.carrier) := ⟨f, f.continuous⟩
  have h₁' : Relation.ReflTransGen IsotopicThroughEmbeddings
      (G.comp ((⟨p.marking, p.marking.continuous⟩ : C(_, _)).comp c)) (G.comp c₁) :=
    Relation.ReflTransGen.lift G.comp (fun a b ⟨H, hH, h0, h1⟩ => ⟨G.comp H,
      fun t => f.isEmbedding.comp (hH t), fun x => congrArg G (h0 x),
      fun x => congrArg G (h1 x)⟩) _ _ h₁
  have hsymm : ∀ {a b : C(stdPLTriangle, Y.toExtendedSurface.carrier)},
      Relation.ReflTransGen IsotopicThroughEmbeddings a b →
      Relation.ReflTransGen IsotopicThroughEmbeddings b a := by
    intro a b h
    induction h with
    | refl => exact .refl
    | tail _ hbc ih => exact Relation.ReflTransGen.head (isotopicThroughEmbeddings_symm hbc) ih
  exact hf c₁ hc₁ c₂ hc₂ (Relation.ReflTransGen.trans (hsymm h₁') h₂)

/-- The fibre of `Det(Y)` is a complex line.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-con-determinant-line-bundle-det-y. -/
theorem LHStructure.finrank_detBundle (p : LHStructure φ Y) :
    Module.finrank ℂ p.detBundle = 1 := by
  show Module.finrank ℂ (⋀[ℂ]^(Module.finrank ℂ p.surface.periods) p.surface.periods) = 1
  by_cases h : Module.Finite ℂ p.surface.periods
  · rw [exteriorPower.finrank_eq, Nat.choose_self]
  · have key : ∀ n, n = 0 → Module.finrank ℂ (⋀[ℂ]^n p.surface.periods) = 1 := by
      rintro n rfl
      rw [(exteriorPower.zeroEquiv ℂ p.surface.periods).finrank_eq, Module.finrank_self]
    exact key _ (Module.finrank_of_not_finite h)

/-- The fibre of `Det(Y)` is nonzero.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-con-determinant-line-bundle-det-y. -/
theorem LHStructure.nontrivial_detBundle (p : LHStructure φ Y) : Nontrivial p.detBundle :=
  Module.nontrivial_of_finrank_eq_succ p.finrank_detBundle

/-- The fibre of `Det(Y)` is the determinant line of the periods, not a constant line: for complex
bases `b`, `b'` of the periods, `b'₁ ∧ ⋯ ∧ b'_g = det_b(b') · b₁ ∧ ⋯ ∧ b_g`.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-con-determinant-line-bundle-det-y. -/
theorem LHStructure.ιMulti_detBundle_eq_det_smul (p : LHStructure φ Y)
    (b b' : Module.Basis (Fin (Module.finrank ℂ p.surface.periods)) ℂ p.surface.periods) :
    (exteriorPower.ιMulti ℂ _ b' : p.detBundle) = b.det b' • exteriorPower.ιMulti ℂ _ b := by
  have hg : exteriorPower.ιMulti ℂ _ (M := p.surface.periods) =
      b.det.smulRight (exteriorPower.ιMulti ℂ _ b) := by
    refine Module.Basis.ext_alternating b fun i h => ?_
    let τ : Equiv.Perm (Fin (Module.finrank ℂ p.surface.periods)) :=
      Equiv.ofBijective i (Finite.injective_iff_bijective.1 h)
    change exteriorPower.ιMulti ℂ _ (b ∘ τ) =
      (b.det.smulRight (exteriorPower.ιMulti ℂ _ b)) (b ∘ τ)
    rw [AlternatingMap.smulRight_apply, AlternatingMap.map_perm, AlternatingMap.map_perm,
      Module.Basis.det_self, Units.smul_def, Units.smul_def, zsmul_eq_mul, mul_one,
      Int.cast_smul_eq_zsmul]
  conv_lhs => rw [hg]
  rfl

/-- In `Det₁(Y)` a vector and its negative give different points (only `ℝ₊` is divided out).
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-con-unit-determinant-line-bundle-det1-y-and-its-square. -/
theorem LHStructure.unitDet_ne_neg (p : LHStructure φ Y) (v : p.surface.detLine) (hv : v ≠ 0) :
    (rayOfNeZero ℝ v hv : p.unitDetBundle) ≠ rayOfNeZero ℝ (-v) (neg_ne_zero.2 hv) := by
  intro h
  obtain ⟨r, hr, hrv⟩ := ((ray_eq_iff hv (neg_ne_zero.2 hv)).1 h).exists_nonneg_left hv
  have h0 : (r + 1) • v = 0 := by rw [add_smul, hrv, one_smul, neg_add_cancel]
  rcases smul_eq_zero.1 h0 with h1 | h1
  · linarith
  · exact hv h1

/-- In `Det₁(Y)²` a vector and its negative give the same point (`Det₁² = Det₁/±1`).
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-con-unit-determinant-line-bundle-det1-y-and-its-square. -/
theorem LHStructure.unitDetSq_neg (p : LHStructure φ Y) (v : p.surface.detLine) (hv : v ≠ 0) :
    (Projectivization.mk ℝ (-v) (neg_ne_zero.2 hv) : p.unitDetSqBundle) =
      Projectivization.mk ℝ v hv :=
  (Projectivization.mk_eq_mk_iff ℝ _ _ _ _).2
    ⟨-1, by simp only [Units.smul_def, Units.val_neg, Units.val_one, neg_smul, one_smul]⟩

/-- `Det(L)` is the class of `a₁ ∧ ⋯ ∧ a_g` for a complex basis `a` of the periods made of
vectors of the lagrangian image `W`.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-con-section-det-l-of-det1-y-determined-by-a-maximal-isotropic-su. -/
theorem LHStructure.detLagrangian_spec (p : LHStructure φ Y) (hp : p.IsTotallyReal) :
    ∃ b : Module.Basis (Fin (Module.finrank ℂ p.surface.periods)) ℂ p.surface.periods,
      (∀ k, b k ∈ p.lagrangianImage) ∧ ∃ h, p.detLagrangian hp = Projectivization.mk ℝ
        (exteriorPower.ιMulti_family ℂ _ b (Set.powersetCard.ofCard (Finset.card_fin _))) h :=
  ⟨p.lagrangianBasis hp, fun k => by
    simp only [LHStructure.lagrangianBasis, coe_basisOfTopLeSpanOfCardEqFinrank,
      Function.comp_apply]
    exact Submodule.coe_mem _, _, rfl⟩

/-- `Det(L)` does not depend on the real basis of `W`: for every real basis `b` of `W` (a complex
basis of the periods), `Det(L)` is the class of `b₁ ∧ ⋯ ∧ b_g` (the real change-of-basis
determinant is a nonzero real scalar on `⋀^top`).
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-con-section-det-l-of-det1-y-determined-by-a-maximal-isotropic-su. -/
theorem LHStructure.detLagrangian_eq_of_basis (p : LHStructure φ Y) (hp : p.IsTotallyReal)
    (b : Module.Basis (Fin (Module.finrank ℂ p.surface.periods)) ℝ p.lagrangianImage) :
    ∃ h, p.detLagrangian hp = Projectivization.mk ℝ (exteriorPower.ιMulti_family ℂ _
      (fun k => (b k : p.surface.periods)) (Set.powersetCard.ofCard (Finset.card_fin _)) :
        p.surface.detLine) h := by
  have := hp.1
  set a := p.lagrangianBasis hp
  set b₀ := Module.finBasisOfFinrankEq ℝ p.lagrangianImage hp.2.2
  set s : Set.powersetCard (Fin (Module.finrank ℂ p.surface.periods))
    (Module.finrank ℂ p.surface.periods) := Set.powersetCard.ofCard (Finset.card_fin _)
  have ha : ∀ k, a k = (b₀ k : p.surface.periods) := fun k => by
    simp only [a, b₀, LHStructure.lagrangianBasis, coe_basisOfTopLeSpanOfCardEqFinrank,
      Function.comp_apply, Submodule.subtype_apply]
  have hrepr : ∀ (w : p.lagrangianImage) j,
      a.repr (w : p.surface.periods) j = (b₀.repr w j : ℂ) := by
    intro w j
    conv_lhs => rw [← b₀.sum_repr w]
    have : ((∑ i, b₀.repr w i • b₀ i : p.lagrangianImage) : p.surface.periods) =
        ∑ i, ((b₀.repr w i : ℝ) : ℂ) • a i := by
      simp only [Submodule.coe_sum, Submodule.coe_smul, ha, Complex.coe_smul]
    rw [this, a.repr_sum_self]
  let emb := Set.powersetCard.ofFinEmbEquiv.symm s
  let σ : Fin (Module.finrank ℂ p.surface.periods) ≃ Fin (Module.finrank ℂ p.surface.periods) :=
    Equiv.ofBijective emb (Finite.injective_iff_bijective.1 emb.injective)
  let g := (exteriorPower.ιMulti ℂ _ (M := p.surface.periods)).domDomCongr σ
  have hg : g = a.det.smulRight (g a) := by
    refine Module.Basis.ext_alternating a fun i h => ?_
    let τ : Equiv.Perm (Fin (Module.finrank ℂ p.surface.periods)) :=
      Equiv.ofBijective i (Finite.injective_iff_bijective.1 h)
    change g (a ∘ τ) = (a.det.smulRight (g a)) (a ∘ τ)
    rw [AlternatingMap.smulRight_apply, AlternatingMap.map_perm, AlternatingMap.map_perm,
      Module.Basis.det_self, Units.smul_def, Units.smul_def, zsmul_eq_mul, mul_one,
      Int.cast_smul_eq_zsmul]
  set d := b₀.det b
  have hd : d ≠ 0 := (b₀.isUnit_det b).ne_zero
  have hdet : a.det (fun k => (b k : p.surface.periods)) = (d : ℂ) := by
    rw [Module.Basis.det_apply]
    have hM : a.toMatrix (fun k => (b k : p.surface.periods)) =
        (b₀.toMatrix b).map (Complex.ofRealHom : ℝ →+* ℂ) := by
      ext i j
      simp only [Module.Basis.toMatrix_apply, Matrix.map_apply, hrepr, Complex.ofRealHom_eq_coe]
    rw [hM, ← RingHom.mapMatrix_apply, ← RingHom.map_det, Complex.ofRealHom_eq_coe]
    exact congrArg _ (Module.Basis.det_apply b₀ b).symm
  have hgb : g (fun k => (b k : p.surface.periods)) = d • g a := by
    conv_lhs => rw [hg]
    rw [AlternatingMap.smulRight_apply, hdet, Complex.coe_smul]
    rfl
  have hga : g a ≠ 0 := (exteriorPower.ιMulti_family_linearIndependent_ofBasis ℂ _ a).ne_zero s
  refine ⟨?_, ?_⟩
  · change g (fun k => (b k : p.surface.periods)) ≠ 0
    rw [hgb]
    exact smul_ne_zero hd hga
  · refine ((Projectivization.mk_eq_mk_iff ℝ _ _ _ _).2 ⟨Units.mk0 d hd, ?_⟩).symm
    change Units.mk0 d hd • g a = g (fun k => (b k : p.surface.periods))
    rw [Units.smul_mk0, hgb]

/-- Genus `0`: the periods vanish and `Det(L)` is the class of `1 ∈ ⋀⁰ = ℂ`.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-con-section-det-l-of-det1-y-determined-by-a-maximal-isotropic-su. -/
theorem LHStructure.detLagrangian_of_finrank_eq_zero (p : LHStructure φ Y) (hp : p.IsTotallyReal)
    (h0 : Module.finrank ℂ p.surface.periods = 0) (w : p.surface.detLine)
    (hw : ((show ⋀[ℂ]^(Module.finrank ℂ p.surface.periods) p.surface.periods from w) :
      ExteriorAlgebra ℂ p.surface.periods) = 1) :
    ∃ h, p.detLagrangian hp = Projectivization.mk ℝ w h := by
  have key : ∀ (n : ℕ) (f : Fin n → p.surface.periods), n = 0 →
      ExteriorAlgebra.ιMulti ℂ n f = 1 := by
    rintro n f rfl
    exact ExteriorAlgebra.ιMulti_zero_apply f
  have hv : w = exteriorPower.ιMulti_family ℂ _ (p.lagrangianBasis hp)
      (Set.powersetCard.ofCard (Finset.card_fin _)) :=
    Subtype.ext (hw.trans (key _ _ h0).symm)
  subst hv
  exact ⟨_, rfl⟩

namespace Projectivization

variable {D : Type} [AddCommGroup D] [Module ℂ D]

/-- The circle action on `Det₁²` has period `π/2`: `[e^{iπ} v] = [-v] = [v]`.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-con-fiberwise-universal-cover-of-det1-y-based-at-det-l. -/
theorem rotate_pi_div_two (y : ℙ ℝ D) : rotate (Real.pi / 2) y = y := by
  have he : Complex.exp (2 * ((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = -1 := by
    rw [← Complex.exp_pi_mul_I]; congr 1; push_cast; ring
  conv_rhs => rw [← y.mk_rep]
  unfold rotate
  rw [mk_eq_mk_iff]
  exact ⟨-1, by rw [he]; simp only [Units.smul_def, Units.val_neg, Units.val_one, neg_smul,
    one_smul]⟩

/-- `rotate 0` is the identity.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-con-fiberwise-universal-cover-of-det1-y-based-at-det-l. -/
theorem rotate_zero (y : ℙ ℝ D) : rotate 0 y = y := by
  conv_rhs => rw [← y.mk_rep]
  unfold rotate
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_smul]

variable [TopologicalSpace D] [ContinuousSMul ℂ D]

/-- `u ↦ rotate u y` is continuous.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-con-fiberwise-universal-cover-of-det1-y-based-at-det-l. -/
theorem continuous_rotate (y : ℙ ℝ D) : Continuous fun u : ℝ => rotate u y :=
  continuous_quotient_mk'.comp (Continuous.subtype_mk (by fun_prop) _)

/-- Helper term (not a new notion): `[v] ↦ ℓ v / (ℓ v)‾`, the squared phase of `[v]` read through
an injective continuous `ℂ`-linear `ℓ : D → ℂ`.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-con-fiberwise-universal-cover-of-det1-y-based-at-det-l. -/
def phaseSq (ℓ : D →L[ℂ] ℂ) (hℓ : Function.Injective ℓ) : C(ℙ ℝ D, {z : ℂ // z ≠ 0}) where
  toFun := Projectivization.lift (fun v => ⟨ℓ v / starRingEnd ℂ (ℓ v), div_ne_zero
      ((map_ne_zero_iff ℓ hℓ).2 v.2) ((map_ne_zero _).2 ((map_ne_zero_iff ℓ hℓ).2 v.2))⟩)
    (fun v w t hvw => by
      have ht : (t : ℂ) ≠ 0 := by
        rintro h
        rw [Complex.ofReal_eq_zero.1 h, zero_smul] at hvw
        exact v.2 hvw
      refine Subtype.ext ?_
      simp only [hvw, ← Complex.coe_smul, map_smul, smul_eq_mul, map_mul, Complex.conj_ofReal]
      exact mul_div_mul_left _ _ ht)
  continuous_toFun := by
    refine continuous_quot_lift _ (Continuous.subtype_mk ?_ _)
    have h1 : Continuous fun v : {v : D // v ≠ 0} => ℓ v := ℓ.continuous.comp continuous_subtype_val
    exact h1.div (Complex.continuous_conj.comp h1) fun v =>
      (map_ne_zero _).2 ((map_ne_zero_iff ℓ hℓ).2 v.2)

variable (ℓ : D →L[ℂ] ℂ) (hℓ : Function.Injective ℓ)

omit [ContinuousSMul ℂ D] in
/-- The squared phase has modulus `1`.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-con-fiberwise-universal-cover-of-det1-y-based-at-det-l. -/
theorem norm_phaseSq (y : ℙ ℝ D) : ‖(phaseSq ℓ hℓ y : ℂ)‖ = 1 := by
  rw [← y.mk_rep]
  show ‖ℓ y.rep / starRingEnd ℂ (ℓ y.rep)‖ = 1
  rw [norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.2 ((map_ne_zero_iff ℓ hℓ).2
    y.rep_nonzero))]

omit [ContinuousSMul ℂ D] in
/-- Rotating by `u` multiplies the squared phase by `e^{4iu}`.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-con-fiberwise-universal-cover-of-det1-y-based-at-det-l. -/
theorem phaseSq_rotate (u : ℝ) (y : ℙ ℝ D) :
    (phaseSq ℓ hℓ (rotate u y) : ℂ) = Complex.exp (4 * u * Complex.I) * phaseSq ℓ hℓ y := by
  conv_rhs => rw [← y.mk_rep]
  show ℓ (Complex.exp (2 * u * Complex.I) • y.rep) /
      starRingEnd ℂ (ℓ (Complex.exp (2 * u * Complex.I) • y.rep)) =
    Complex.exp (4 * u * Complex.I) * (ℓ y.rep / starRingEnd ℂ (ℓ y.rep))
  have hx : starRingEnd ℂ (ℓ y.rep) ≠ 0 :=
    (map_ne_zero _).2 ((map_ne_zero_iff ℓ hℓ).2 y.rep_nonzero)
  have hc : starRingEnd ℂ (Complex.exp (2 * u * Complex.I)) =
      (Complex.exp (2 * u * Complex.I))⁻¹ := by
    rw [← Complex.exp_conj, ← Complex.exp_neg, map_mul, map_mul, Complex.conj_I,
      Complex.conj_ofReal, map_ofNat]
    ring_nf
  have h4 : Complex.exp (4 * u * Complex.I) =
      Complex.exp (2 * u * Complex.I) * Complex.exp (2 * u * Complex.I) := by
    rw [← Complex.exp_add]; ring_nf
  rw [map_smul, smul_eq_mul, map_mul, hc, h4]
  field_simp

omit [ContinuousSMul ℂ D] in
/-- The squared phase is injective on `ℙ ℝ D`.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-con-fiberwise-universal-cover-of-det1-y-based-at-det-l. -/
theorem phaseSq_injective : Function.Injective (phaseSq ℓ hℓ) := by
  intro y y' h
  rw [← y.mk_rep, ← y'.mk_rep] at h ⊢
  have h' : ℓ y.rep / starRingEnd ℂ (ℓ y.rep) = ℓ y'.rep / starRingEnd ℂ (ℓ y'.rep) :=
    congrArg Subtype.val h
  have ha := (map_ne_zero_iff ℓ hℓ).2 y.rep_nonzero
  have hb := (map_ne_zero_iff ℓ hℓ).2 y'.rep_nonzero
  rw [div_eq_div_iff ((map_ne_zero _).2 ha) ((map_ne_zero _).2 hb)] at h'
  have hreal : starRingEnd ℂ (ℓ y.rep / ℓ y'.rep) = ℓ y.rep / ℓ y'.rep := by
    rw [map_div₀, div_eq_div_iff ((map_ne_zero _).2 hb) hb]
    linear_combination h'.symm
  set r := (ℓ y.rep / ℓ y'.rep).re
  have hr : ((r : ℝ) : ℂ) = ℓ y.rep / ℓ y'.rep := Complex.conj_eq_iff_re.1 hreal
  have hv : y.rep = r • y'.rep := hℓ (by
    rw [← Complex.coe_smul, map_smul, smul_eq_mul, hr, div_mul_cancel₀ _ hb])
  have hr0 : r ≠ 0 := by
    rintro h0
    rw [h0, zero_smul] at hv
    exact y.rep_nonzero hv
  exact (mk_eq_mk_iff ℝ _ _ _ _).2 ⟨Units.mk0 r hr0, by rw [Units.smul_mk0, hv]⟩

/-- The base point `(x₀, [const])` of the universal cover.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-con-fiberwise-universal-cover-of-det1-y-based-at-det-l. -/
def UniversalCover.base (x₀ : ℙ ℝ D) : UniversalCover x₀ :=
  ⟨x₀, Path.Homotopic.Quotient.mk (Path.refl x₀)⟩

/-- Helper term (not a new notion): the lifted argument of a point `(y, [δ])` of the universal
cover: `¼ Im` of the displacement of the lift of `phaseSq ∘ δ` through `exp : ℂ → ℂˣ` from `w₀`.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-con-fiberwise-universal-cover-of-det1-y-based-at-det-l. -/
def UniversalCover.angle {x₀ : ℙ ℝ D} (w₀ : ℂ)
    (hw₀ : (⟨Complex.exp w₀, Complex.exp_ne_zero w₀⟩ : {z : ℂ // z ≠ 0}) = phaseSq ℓ hℓ x₀)
    (a : UniversalCover x₀) : ℝ :=
  (((Complex.isCoveringMap_exp.monodromy (a.2.map (phaseSq ℓ hℓ)) ⟨w₀, hw₀⟩ : ℂ)) - w₀).im / 4

end Projectivization

namespace Projectivization

variable {D : Type} [AddCommGroup D] [Module ℂ D] [TopologicalSpace D] [ContinuousSMul ℂ D]
  (ℓ : D →L[ℂ] ℂ) (hℓ : Function.Injective ℓ)

/-- Along the orbit path of `t` the lift of the squared phase moves by `4it`.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-con-fiberwise-universal-cover-of-det1-y-based-at-det-l. -/
theorem monodromy_rotatePath (t : ℝ) (y : ℙ ℝ D)
    (e : (fun z : ℂ ↦ (⟨Complex.exp z, Complex.exp_ne_zero z⟩ : {z : ℂ // z ≠ 0})) ⁻¹'
      {phaseSq ℓ hℓ y}) :
    (Complex.isCoveringMap_exp.monodromy
      ((Path.Homotopic.Quotient.mk (rotatePath t y)).map (phaseSq ℓ hℓ)) e : ℂ) =
      e + 4 * t * Complex.I := by
  rw [← Path.Homotopic.Quotient.mk_map]
  have he : Complex.exp (e : ℂ) = phaseSq ℓ hℓ y := congrArg Subtype.val e.2
  let Γ : C(unitInterval, ℂ) :=
    ⟨fun s => (e : ℂ) + 4 * (((s : ℝ) * t : ℝ) : ℂ) * Complex.I, by fun_prop⟩
  have hΓ : Γ = Complex.isCoveringMap_exp.liftPath
      ((rotatePath t y).map (phaseSq ℓ hℓ).continuous) (e : ℂ)
      (((rotatePath t y).map (phaseSq ℓ hℓ).continuous).source.trans e.2.symm) := by
    refine (Complex.isCoveringMap_exp.eq_liftPath_iff' _).2 ⟨funext fun s => ?_, ?_⟩
    · refine Subtype.ext ?_
      change Complex.exp ((e : ℂ) + 4 * (((s : ℝ) * t : ℝ) : ℂ) * Complex.I) =
        (phaseSq ℓ hℓ (rotate ((s : ℝ) * t) y) : ℂ)
      rw [phaseSq_rotate, Complex.exp_add, he, mul_comm]
    · change (e : ℂ) + 4 * ((((0 : unitInterval) : ℝ) * t : ℝ) : ℂ) * Complex.I = e
      simp only [Set.Icc.coe_zero, zero_mul, Complex.ofReal_zero, mul_zero, add_zero]
  change (Complex.isCoveringMap_exp.liftPath ((rotatePath t y).map (phaseSq ℓ hℓ).continuous)
    (e : ℂ) (((rotatePath t y).map (phaseSq ℓ hℓ).continuous).source.trans e.2.symm) 1) = _
  rw [← hΓ]
  change (e : ℂ) + 4 * ((((1 : unitInterval) : ℝ) * t : ℝ) : ℂ) * Complex.I = _
  simp only [Set.Icc.coe_one, one_mul]

variable {x₀ : ℙ ℝ D} (w₀ : ℂ)
  (hw₀ : (⟨Complex.exp w₀, Complex.exp_ne_zero w₀⟩ : {z : ℂ // z ≠ 0}) = phaseSq ℓ hℓ x₀)

/-- Translation by `t` moves the lifted argument by `t`.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-con-fiberwise-universal-cover-of-det1-y-based-at-det-l. -/
theorem UniversalCover.angle_translate (t : ℝ) (a : UniversalCover x₀) :
    UniversalCover.angle ℓ hℓ w₀ hw₀ (a.translate t) = UniversalCover.angle ℓ hℓ w₀ hw₀ a + t := by
  obtain ⟨y, q⟩ := a
  induction q with
  | mk δ =>
  have hmap : ((Path.Homotopic.Quotient.mk δ).trans
      (Path.Homotopic.Quotient.mk (rotatePath t y))).map (phaseSq ℓ hℓ) =
      ((Path.Homotopic.Quotient.mk δ).map (phaseSq ℓ hℓ)).trans
        ((Path.Homotopic.Quotient.mk (rotatePath t y)).map (phaseSq ℓ hℓ)) := by
    rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_map,
      ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_map, Path.map_trans,
      Path.Homotopic.Quotient.mk_trans]
  change (((Complex.isCoveringMap_exp.monodromy (((Path.Homotopic.Quotient.mk δ).trans
      (Path.Homotopic.Quotient.mk (rotatePath t y))).map (phaseSq ℓ hℓ)) ⟨w₀, hw₀⟩ : ℂ)) -
        w₀).im / 4 = (((Complex.isCoveringMap_exp.monodromy
      ((Path.Homotopic.Quotient.mk δ).map (phaseSq ℓ hℓ)) ⟨w₀, hw₀⟩ : ℂ)) - w₀).im / 4 + t
  rw [hmap, IsCoveringMap.monodromy_trans_apply, monodromy_rotatePath]
  simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.re_ofNat,
    Complex.ofReal_re, Complex.im_ofNat, Complex.ofReal_im, mul_zero, sub_zero, Complex.I_im,
    mul_one, zero_mul, add_zero, Complex.I_re]
  ring

omit [ContinuousSMul ℂ D] in
/-- The base point has lifted argument `0`.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-con-fiberwise-universal-cover-of-det1-y-based-at-det-l. -/
theorem UniversalCover.angle_base :
    UniversalCover.angle ℓ hℓ w₀ hw₀ (UniversalCover.base x₀) = 0 := by
  have hr : (Path.refl x₀).map (phaseSq ℓ hℓ).continuous = Path.refl _ := by ext; rfl
  change (((Complex.isCoveringMap_exp.monodromy ((Path.Homotopic.Quotient.mk
    (Path.refl x₀)).map (phaseSq ℓ hℓ)) ⟨w₀, hw₀⟩ : ℂ)) - w₀).im / 4 = 0
  rw [← Path.Homotopic.Quotient.mk_map, hr, Path.Homotopic.Quotient.mk_refl,
    IsCoveringMap.monodromy_refl]
  simp only [id, sub_self, Complex.zero_im, zero_div]

omit [ContinuousSMul ℂ D] in
/-- A point `(y, [δ])` with `δ = rotate (u ·) x₀`, `u` from `0` to `t`, is the translate by `t` of
the base point.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-con-fiberwise-universal-cover-of-det1-y-based-at-det-l. -/
theorem UniversalCover.mk_eq_translate [ContinuousSMul ℂ D] (u : C(unitInterval, ℝ)) (t : ℝ)
    (hu0 : u 0 = 0) (hu1 : u 1 = t) {y : ℙ ℝ D} (δ : Path x₀ y)
    (hδ : ∀ s, δ s = rotate (u s) x₀) :
    (⟨y, Path.Homotopic.Quotient.mk δ⟩ : UniversalCover x₀) =
      (UniversalCover.base x₀).translate t := by
  have hy : y = rotate t x₀ := by rw [← δ.target, hδ, hu1]
  subst hy
  refine congrArg (Sigma.mk _) ?_
  change Path.Homotopic.Quotient.mk δ = (Path.Homotopic.Quotient.mk (Path.refl x₀)).trans
    (Path.Homotopic.Quotient.mk (rotatePath t x₀))
  rw [← Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.eq]
  let O : C(ℝ, ℙ ℝ D) := ⟨fun r => rotate r x₀, continuous_rotate x₀⟩
  have h0 : x₀ = O 0 := (rotate_zero x₀).symm
  let U : Path (0 : ℝ) t := ⟨u, hu0, hu1⟩
  let V : Path (0 : ℝ) t := ⟨⟨fun s => (s : ℝ) * t, by fun_prop⟩,
    by simp only [Set.Icc.coe_zero, zero_mul], by simp only [Set.Icc.coe_one, one_mul]⟩
  have hUV : U.Homotopic V := by
    refine ⟨{ toHomotopy := (ContinuousMap.Homotopy.affine U.toContinuousMap
      V.toContinuousMap), prop' := ?_ }⟩
    rintro σ x (rfl | rfl)
    · simp only [ContinuousMap.toFun_eq_coe, ContinuousMap.Homotopy.coe_toContinuousMap,
        ContinuousMap.Homotopy.affine_apply, ContinuousMap.coe_mk, hu0, Icc.coe_zero, zero_mul,
        AffineMap.lineMap_same, AffineMap.const_apply, U, V]
    · simp only [ContinuousMap.toFun_eq_coe, ContinuousMap.Homotopy.coe_toContinuousMap,
        ContinuousMap.Homotopy.affine_apply, ContinuousMap.coe_mk, hu1, Icc.coe_one, one_mul,
        AffineMap.lineMap_same, AffineMap.const_apply, U, V]
  have hδ' : δ = ((U.map O.continuous).cast h0 rfl) := by
    ext s
    exact hδ s
  have hρ : rotatePath t x₀ = ((V.map O.continuous).cast h0 rfl) := by
    ext s
    rfl
  refine Path.Homotopic.trans ?_ (Path.Homotopic.symm ⟨Path.Homotopy.reflTrans _⟩)
  rw [hδ', hρ, ← Path.Homotopic.Quotient.eq, Path.Homotopic.Quotient.mk_cast,
    Path.Homotopic.Quotient.mk_cast, Path.Homotopic.Quotient.eq.2 (hUV.map O)]

end Projectivization

namespace Projectivization

variable {D : Type} [AddCommGroup D] [Module ℂ D] [TopologicalSpace D] [ContinuousSMul ℂ D]
  (ℓ : D →L[ℂ] ℂ) (hℓ : Function.Injective ℓ) {x₀ : ℙ ℝ D} (w₀ : ℂ)
  (hw₀ : (⟨Complex.exp w₀, Complex.exp_ne_zero w₀⟩ : {z : ℂ // z ≠ 0}) = phaseSq ℓ hℓ x₀)

/-- Transitivity: every point of the universal cover (of `ℙ ℝ D`, `D` a line) is the translate of
the base point by its lifted argument.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-con-fiberwise-universal-cover-of-det1-y-based-at-det-l. -/
theorem UniversalCover.eq_translate_angle (a : UniversalCover x₀) :
    a = (UniversalCover.base x₀).translate (UniversalCover.angle ℓ hℓ w₀ hw₀ a) := by
  obtain ⟨y, q⟩ := a
  induction q with
  | mk δ =>
  have hre : ∀ (z : ℂ) (y' : ℙ ℝ D), Complex.exp z = phaseSq ℓ hℓ y' → z.re = 0 := by
    intro z y' h
    have h1 := norm_phaseSq ℓ hℓ y'
    rw [← h, Complex.norm_exp] at h1
    exact Real.exp_eq_one_iff _ |>.1 h1
  let γ : Path (phaseSq ℓ hℓ x₀) (phaseSq ℓ hℓ y) := δ.map (phaseSq ℓ hℓ).continuous
  let Γ := Complex.isCoveringMap_exp.liftPath γ w₀ (γ.source.trans hw₀.symm)
  have hΓ : ∀ s, Complex.exp (Γ s) = phaseSq ℓ hℓ (δ s) := fun s => congrArg Subtype.val
    (congrFun (Complex.isCoveringMap_exp.liftPath_lifts γ w₀ (γ.source.trans hw₀.symm)) s)
  have hw : Complex.exp w₀ = phaseSq ℓ hℓ x₀ := congrArg Subtype.val hw₀
  let u : C(unitInterval, ℝ) := ⟨fun s => (Γ s - w₀).im / 4, by fun_prop⟩
  have hu0 : u 0 = 0 := by
    change (Γ 0 - w₀).im / 4 = 0
    rw [Complex.isCoveringMap_exp.liftPath_zero]
    simp only [sub_self, Complex.zero_im, zero_div]
  refine UniversalCover.mk_eq_translate u _ hu0 rfl δ fun s => phaseSq_injective ℓ hℓ ?_
  refine Subtype.ext ?_
  rw [phaseSq_rotate, ← hΓ s, ← hw, ← Complex.exp_add]
  congr 1
  have h1 := hre _ _ (hΓ s)
  have h2 := hre _ _ hw
  apply Complex.ext
  · simp only [h1, Complex.sub_im, ContinuousMap.coe_mk, Complex.ofReal_div, Complex.ofReal_sub,
      Complex.ofReal_ofNat, Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.div_ofNat_re,
      Complex.sub_re, Complex.ofReal_re, Complex.im_ofNat, Complex.div_ofNat_im, Complex.ofReal_im,
      sub_self, zero_div, mul_zero, sub_zero, Complex.I_re, Complex.mul_im, zero_mul, add_zero,
      Complex.I_im, mul_one, h2, u]
  · simp only [Complex.sub_im, ContinuousMap.coe_mk, Complex.ofReal_div, Complex.ofReal_sub,
      Complex.ofReal_ofNat, Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.re_ofNat,
      Complex.div_ofNat_re, Complex.sub_re, Complex.ofReal_re, Complex.im_ofNat,
      Complex.div_ofNat_im, Complex.ofReal_im, sub_self, zero_div, mul_zero, sub_zero,
      Complex.I_im, mul_one, zero_mul, add_zero, Complex.I_re, u]
    ring

/-- The lifted argument is injective.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-con-fiberwise-universal-cover-of-det1-y-based-at-det-l. -/
theorem UniversalCover.angle_injective :
    Function.Injective (UniversalCover.angle ℓ hℓ w₀ hw₀) := fun a b h => by
  rw [UniversalCover.eq_translate_angle ℓ hℓ w₀ hw₀ a,
    UniversalCover.eq_translate_angle ℓ hℓ w₀ hw₀ b, h]

omit [ContinuousSMul ℂ D] in
/-- A complex line carries an injective continuous linear functional.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-con-fiberwise-universal-cover-of-det1-y-based-at-det-l. -/
theorem exists_injective_continuousLinearMap [IsModuleTopology ℂ D]
    (hD : Module.finrank ℂ D = 1) : ∃ ℓ : D →L[ℂ] ℂ, Function.Injective ℓ := by
  have : FiniteDimensional ℂ D := Module.finite_of_finrank_eq_succ hD
  let e := LinearEquiv.ofFinrankEq D ℂ (by rw [hD, Module.finrank_self])
  exact ⟨⟨e.toLinearMap, IsModuleTopology.continuous_of_linearMap _⟩, e.injective⟩

omit [ContinuousSMul ℂ D] in
/-- Freeness: on the universal cover of `ℙ ℝ D` (`D` a complex line), translation by `t ≠ 0` moves
every point.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-con-fiberwise-universal-cover-of-det1-y-based-at-det-l. -/
theorem UniversalCover.translate_ne [ContinuousSMul ℂ D] [IsModuleTopology ℂ D]
    (hD : Module.finrank ℂ D = 1) (a : UniversalCover x₀) {t : ℝ} (ht : t ≠ 0) :
    a.translate t ≠ a := by
  obtain ⟨ℓ, hℓ⟩ := exists_injective_continuousLinearMap hD
  intro h
  have := congrArg (UniversalCover.angle ℓ hℓ _
    (Subtype.ext (Complex.exp_log (phaseSq ℓ hℓ x₀).2))) h
  rw [UniversalCover.angle_translate] at this
  exact ht (by linarith)

omit [ContinuousSMul ℂ D] in
/-- Freeness at a full turn: `translate (π/2) a ≠ a`, although `rotate (π/2) y = y`.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-con-fiberwise-universal-cover-of-det1-y-based-at-det-l. -/
theorem UniversalCover.translate_pi_div_two_ne [ContinuousSMul ℂ D] [IsModuleTopology ℂ D]
    (hD : Module.finrank ℂ D = 1) (a : UniversalCover x₀) :
    a.translate (Real.pi / 2) ≠ a :=
  UniversalCover.translate_ne hD a (by positivity)

omit [ContinuousSMul ℂ D] in
/-- Translation by `0` is the identity.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-con-fiberwise-universal-cover-of-det1-y-based-at-det-l. -/
theorem UniversalCover.translate_zero [ContinuousSMul ℂ D] [IsModuleTopology ℂ D]
    (hD : Module.finrank ℂ D = 1) (a : UniversalCover x₀) : a.translate 0 = a := by
  obtain ⟨ℓ, hℓ⟩ := exists_injective_continuousLinearMap hD
  refine UniversalCover.angle_injective ℓ hℓ _
    (Subtype.ext (Complex.exp_log (phaseSq ℓ hℓ x₀).2)) ?_
  rw [UniversalCover.angle_translate, add_zero]

omit [ContinuousSMul ℂ D] in
/-- Translation is an action of `ℝ`: `translate (s + t) = translate s ∘ translate t`.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-con-fiberwise-universal-cover-of-det1-y-based-at-det-l. -/
theorem UniversalCover.translate_add [ContinuousSMul ℂ D] [IsModuleTopology ℂ D]
    (hD : Module.finrank ℂ D = 1) (s t : ℝ) (a : UniversalCover x₀) :
    a.translate (s + t) = (a.translate t).translate s := by
  obtain ⟨ℓ, hℓ⟩ := exists_injective_continuousLinearMap hD
  refine UniversalCover.angle_injective ℓ hℓ _
    (Subtype.ext (Complex.exp_log (phaseSq ℓ hℓ x₀).2)) ?_
  rw [UniversalCover.angle_translate, UniversalCover.angle_translate,
    UniversalCover.angle_translate]
  ring

omit [ContinuousSMul ℂ D] in
/-- `Det^{-c}` is a complex line (`D` a complex line): `f ↦ f(base)` is an isomorphism to `ℂ`.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-con-fractional-power-determinant-line-bundle-det-y-c. -/
theorem nonempty_fractionalLine_equiv [ContinuousSMul ℂ D] [IsModuleTopology ℂ D]
    (hD : Module.finrank ℂ D = 1) (c : ℝ) (x₀ : ℙ ℝ D) :
    Nonempty (fractionalLine c x₀ ≃ₗ[ℂ] ℂ) := by
  obtain ⟨ℓ, hℓ⟩ := exists_injective_continuousLinearMap hD
  have hw₀ : (⟨Complex.exp (Complex.log (phaseSq ℓ hℓ x₀)), Complex.exp_ne_zero _⟩ :
      {z : ℂ // z ≠ 0}) = phaseSq ℓ hℓ x₀ := Subtype.ext (Complex.exp_log (phaseSq ℓ hℓ x₀).2)
  let θ := UniversalCover.angle ℓ hℓ _ hw₀
  let b := UniversalCover.base x₀
  refine ⟨{ toFun := fun f => f.1 b
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl
            invFun := fun z => ⟨fun a => Complex.exp (2 * c * θ a * Complex.I) * z, fun t a => ?_⟩
            left_inv := fun f => Subtype.ext (funext fun a => ?_)
            right_inv := fun z => ?_ }⟩
  · change Complex.exp (2 * c * (UniversalCover.angle ℓ hℓ _ hw₀ (a.translate t) : ℝ) *
      Complex.I) * z = Complex.exp (2 * c * t * Complex.I) *
        (Complex.exp (2 * c * (θ a : ℝ) * Complex.I) * z)
    rw [UniversalCover.angle_translate, ← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  · have hf : ∀ (t : ℝ) a, f.1 (a.translate t) = Complex.exp (2 * c * t * Complex.I) * f.1 a :=
      f.2
    change Complex.exp (2 * c * θ a * Complex.I) * f.1 b = f.1 a
    conv_rhs => rw [UniversalCover.eq_translate_angle ℓ hℓ _ hw₀ a]
    exact (hf (θ a) b).symm
  · change Complex.exp (2 * c * θ b * Complex.I) * z = z
    rw [show θ b = 0 from UniversalCover.angle_base ℓ hℓ _ hw₀]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul]

/-- In `Det₁^{-c}` translation by `-π/c` is trivial.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-con-fractional-power-determinant-line-bundle-det-y-c. -/
theorem FractionalCircle.mk_translate (c : ℝ) {x₀ : ℙ ℝ D} (a : UniversalCover x₀) :
    (Quot.mk _ (a.translate (-Real.pi / c)) : FractionalCircle c x₀) = Quot.mk _ a :=
  (Quot.sound ⟨1, by rw [Int.cast_one, one_mul]⟩).symm

/-- Sections of `Det^{-c}` are invariant under translation by `-π/c` (`c ≠ 0`).
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-con-fractional-power-determinant-line-bundle-det-y-c. -/
theorem fractionalLine_translate {c : ℝ} (hc : c ≠ 0) {x₀ : ℙ ℝ D} {f : UniversalCover x₀ → ℂ}
    (hf : f ∈ fractionalLine c x₀) (a : UniversalCover x₀) :
    f (a.translate (-Real.pi / c)) = f a := by
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc
  have he : (2 * (c : ℂ) * ((-Real.pi / c : ℝ) : ℂ) * Complex.I) =
      -(2 * Real.pi * Complex.I) := by
    push_cast; field_simp
  rw [hf (-Real.pi / c) a, he, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, one_mul]

/-- For `c = 0`, `Det^{0}` consists of the translation-invariant functions.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-con-fractional-power-determinant-line-bundle-det-y-c. -/
theorem mem_fractionalLine_zero {x₀ : ℙ ℝ D} (f : UniversalCover x₀ → ℂ) :
    f ∈ fractionalLine 0 x₀ ↔ ∀ (t : ℝ) a, f (a.translate t) = f a := by
  show (∀ (t : ℝ) a, f (a.translate t) = Complex.exp (2 * ((0 : ℝ) : ℂ) * t * Complex.I) * f a) ↔ _
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul]

/-- Helper term (not a new notion): the lifted representative `ũ(a) = e^{2iθ(a)} u₀` of a point
`a` of the universal cover, with `θ` its lifted argument and `u₀` the chosen representative of
`x₀`. It lies over the image of `a` in `ℙ ℝ D`, and `ũ(t · a) = e^{2it} ũ(a)`.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-def-value-v-y-of-the-reconstructed-pl-modular-functor. -/
def UniversalCover.liftRep (a : UniversalCover x₀) : D :=
  Complex.exp (2 * (UniversalCover.angle ℓ hℓ w₀ hw₀ a : ℂ) * Complex.I) • x₀.rep

omit [ContinuousSMul ℂ D] in
/-- The lifted representative is nonzero.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-def-value-v-y-of-the-reconstructed-pl-modular-functor. -/
theorem UniversalCover.liftRep_ne_zero (a : UniversalCover x₀) :
    UniversalCover.liftRep ℓ hℓ w₀ hw₀ a ≠ 0 :=
  smul_ne_zero (Complex.exp_ne_zero _) x₀.rep_nonzero

/-- `ũ(t · a) = e^{2it} ũ(a)`.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-def-value-v-y-of-the-reconstructed-pl-modular-functor. -/
theorem UniversalCover.liftRep_translate (t : ℝ) (a : UniversalCover x₀) :
    UniversalCover.liftRep ℓ hℓ w₀ hw₀ (a.translate t) =
      Complex.exp (2 * t * Complex.I) • UniversalCover.liftRep ℓ hℓ w₀ hw₀ a := by
  rw [UniversalCover.liftRep, UniversalCover.liftRep, UniversalCover.angle_translate, smul_smul,
    ← Complex.exp_add]
  congr 2
  push_cast
  ring

omit [ContinuousSMul ℂ D] in
/-- At the base point, `ũ` is the chosen representative of `x₀`.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-def-value-v-y-of-the-reconstructed-pl-modular-functor. -/
theorem UniversalCover.liftRep_base :
    UniversalCover.liftRep ℓ hℓ w₀ hw₀ (UniversalCover.base x₀) = x₀.rep := by
  rw [UniversalCover.liftRep, UniversalCover.angle_base]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_smul]

/-- `ũ(a)` lies over the image of `a` in `ℙ ℝ D`.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-def-value-v-y-of-the-reconstructed-pl-modular-functor. -/
theorem UniversalCover.mk_liftRep (a : UniversalCover x₀) :
    mk ℝ (UniversalCover.liftRep ℓ hℓ w₀ hw₀ a) (UniversalCover.liftRep_ne_zero ℓ hℓ w₀ hw₀ a) =
      a.1 := by
  conv_rhs => rw [UniversalCover.eq_translate_angle ℓ hℓ w₀ hw₀ a]
  rfl

/-- Helper term (not a new notion): `Φ v = (a ↦ v / ũ(a))`, the ratio in the line `D` of `v`
to the lifted representative, read through `ℓ`.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-def-value-v-y-of-the-reconstructed-pl-modular-functor. -/
def ratioLiftRep : D →ₗ[ℂ] (UniversalCover x₀ → ℂ) where
  toFun v a := ℓ v / ℓ (UniversalCover.liftRep ℓ hℓ w₀ hw₀ a)
  map_add' v w := funext fun a => by simp only [map_add, add_div, Pi.add_apply]
  map_smul' z v := funext fun a => by
    simp only [map_smul, smul_eq_mul, mul_div_assoc, RingHom.id_apply, Pi.smul_apply]

omit [ContinuousSMul ℂ D] in
/-- The value of `Φ v` at `a`.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-def-value-v-y-of-the-reconstructed-pl-modular-functor. -/
theorem ratioLiftRep_apply (v : D) (a : UniversalCover x₀) :
    ratioLiftRep ℓ hℓ w₀ hw₀ v a = ℓ v / ℓ (UniversalCover.liftRep ℓ hℓ w₀ hw₀ a) := rfl

/-- Equivariance with the sign: `Φ v (t · a) = e^{-2it} Φ v a`.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-def-value-v-y-of-the-reconstructed-pl-modular-functor. -/
theorem ratioLiftRep_translate (v : D) (t : ℝ) (a : UniversalCover x₀) :
    ratioLiftRep ℓ hℓ w₀ hw₀ v (a.translate t) =
      Complex.exp (-(2 * t * Complex.I)) * ratioLiftRep ℓ hℓ w₀ hw₀ v a := by
  have h := (map_ne_zero_iff ℓ hℓ).2 (UniversalCover.liftRep_ne_zero ℓ hℓ w₀ hw₀ a)
  rw [ratioLiftRep_apply, ratioLiftRep_apply, UniversalCover.liftRep_translate, map_smul,
    smul_eq_mul, Complex.exp_neg]
  field_simp

omit [ContinuousSMul ℂ D] in
/-- `Φ v a` is the ratio of `v` to `ũ(a)`: `Φ v a • ũ(a) = v`.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-def-value-v-y-of-the-reconstructed-pl-modular-functor. -/
theorem ratioLiftRep_smul (v : D) (a : UniversalCover x₀) :
    ratioLiftRep ℓ hℓ w₀ hw₀ v a • UniversalCover.liftRep ℓ hℓ w₀ hw₀ a = v := by
  have h := (map_ne_zero_iff ℓ hℓ).2 (UniversalCover.liftRep_ne_zero ℓ hℓ w₀ hw₀ a)
  apply hℓ
  rw [map_smul, smul_eq_mul, ratioLiftRep_apply, div_mul_cancel₀ _ h]

omit [ContinuousSMul ℂ D] in
/-- `Φ u₀ a = e^{-2iθ(a)}` for the chosen representative `u₀` of `x₀`.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-def-value-v-y-of-the-reconstructed-pl-modular-functor. -/
theorem ratioLiftRep_rep (a : UniversalCover x₀) :
    ratioLiftRep ℓ hℓ w₀ hw₀ x₀.rep a =
      Complex.exp (-(2 * (UniversalCover.angle ℓ hℓ w₀ hw₀ a : ℂ) * Complex.I)) := by
  have h := (map_ne_zero_iff ℓ hℓ).2 x₀.rep_nonzero
  rw [ratioLiftRep_apply, UniversalCover.liftRep, map_smul, smul_eq_mul, Complex.exp_neg]
  field_simp

/-- `Φ v` is a section of `Det^{1}`, the fractional line at `c = -1`.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-def-value-v-y-of-the-reconstructed-pl-modular-functor. -/
theorem ratioLiftRep_mem (v : D) : ratioLiftRep ℓ hℓ w₀ hw₀ v ∈ fractionalLine (-1) x₀ :=
  fun t a => by
    rw [ratioLiftRep_translate]
    congr 2
    push_cast
    ring

/-- At `c = -1`: `Φ : D ≃ Det^{1}`, `v ↦ (a ↦ v / ũ(a))`, with inverse
`f ↦ f(base) u₀`.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-def-value-v-y-of-the-reconstructed-pl-modular-functor. -/
def fractionalLineNegOneEquiv : D ≃ₗ[ℂ] fractionalLine (-1) x₀ where
  toFun v := ⟨ratioLiftRep ℓ hℓ w₀ hw₀ v, ratioLiftRep_mem ℓ hℓ w₀ hw₀ v⟩
  map_add' v w := Subtype.ext (map_add _ v w)
  map_smul' z v := Subtype.ext (map_smul _ z v)
  invFun f := f.1 (UniversalCover.base x₀) • x₀.rep
  left_inv v := by
    change ratioLiftRep ℓ hℓ w₀ hw₀ v (UniversalCover.base x₀) • x₀.rep = v
    conv_lhs => rw [← UniversalCover.liftRep_base ℓ hℓ w₀ hw₀]
    exact ratioLiftRep_smul ℓ hℓ w₀ hw₀ v _
  right_inv f := by
    refine Subtype.ext (funext fun a => ?_)
    change ratioLiftRep ℓ hℓ w₀ hw₀ (f.1 (UniversalCover.base x₀) • x₀.rep) a = f.1 a
    rw [map_smul, Pi.smul_apply, ratioLiftRep_rep, smul_eq_mul]
    conv_rhs => rw [UniversalCover.eq_translate_angle ℓ hℓ w₀ hw₀ a,
      f.2 (UniversalCover.angle ℓ hℓ w₀ hw₀ a) (UniversalCover.base x₀)]
    rw [mul_comm]
    congr 2
    push_cast
    ring

/-- Helper term (not a new notion): `v₁ ⊗ ⋯ ⊗ v_k ↦ (a ↦ ∏ᵢ vᵢ / ũ(a))` on the `k`-th tensor
power of `D`.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-def-value-v-y-of-the-reconstructed-pl-modular-functor. -/
def tensorPowerRatioLiftRep (k : ℕ) : (⨂[ℂ]^k D) →ₗ[ℂ] (UniversalCover x₀ → ℂ) :=
  LinearMap.pi fun a => PiTensorProduct.lift
    ((MultilinearMap.mkPiAlgebra ℂ (Fin k) ℂ).compLinearMap
      fun _ => (LinearMap.proj a).comp (ratioLiftRep ℓ hℓ w₀ hw₀))

omit [ContinuousSMul ℂ D] in
/-- The value on `v₁ ⊗ ⋯ ⊗ v_k` is `∏ᵢ Φ vᵢ`.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-def-value-v-y-of-the-reconstructed-pl-modular-functor. -/
theorem tensorPowerRatioLiftRep_tprod (k : ℕ) (v : Fin k → D) (a : UniversalCover x₀) :
    tensorPowerRatioLiftRep ℓ hℓ w₀ hw₀ k (PiTensorProduct.tprod ℂ v) a =
      ∏ i, ratioLiftRep ℓ hℓ w₀ hw₀ (v i) a := by
  simp only [tensorPowerRatioLiftRep, LinearMap.pi_apply, PiTensorProduct.lift.tprod,
    MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply, LinearMap.coe_comp,
    Function.comp_apply, LinearMap.coe_proj, Function.eval]

/-- The image lies in `Det^{k}`, the fractional line at `c = -k`.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-def-value-v-y-of-the-reconstructed-pl-modular-functor. -/
theorem tensorPowerRatioLiftRep_mem (k : ℕ) (x : ⨂[ℂ]^k D) :
    tensorPowerRatioLiftRep ℓ hℓ w₀ hw₀ k x ∈ fractionalLine (-(k : ℝ)) x₀ := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod z v =>
    rw [map_smul]
    refine Submodule.smul_mem _ z fun t a => ?_
    rw [tensorPowerRatioLiftRep_tprod, tensorPowerRatioLiftRep_tprod]
    simp only [ratioLiftRep_translate, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← Complex.exp_nat_mul]
    congr 2
    push_cast
    ring
  | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy

/-- At `c = -k`: `Det^{k} ≅ D^{⊗k}`, `v₁ ⊗ ⋯ ⊗ v_k ↦ (a ↦ ∏ᵢ vᵢ / ũ(a))`, with
inverse `f ↦ f(base) u₀^{⊗k}`.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-def-value-v-y-of-the-reconstructed-pl-modular-functor. -/
def tensorPowerEquivFractionalLine (k : ℕ) :
    (⨂[ℂ]^k D) ≃ₗ[ℂ] fractionalLine (-(k : ℝ)) x₀ where
  toFun x := ⟨tensorPowerRatioLiftRep ℓ hℓ w₀ hw₀ k x, tensorPowerRatioLiftRep_mem ℓ hℓ w₀ hw₀ k x⟩
  map_add' x y := Subtype.ext (map_add _ x y)
  map_smul' z x := Subtype.ext (map_smul _ z x)
  invFun f := f.1 (UniversalCover.base x₀) • PiTensorProduct.tprod ℂ fun _ => x₀.rep
  left_inv x := by
    change tensorPowerRatioLiftRep ℓ hℓ w₀ hw₀ k x (UniversalCover.base x₀) •
      PiTensorProduct.tprod ℂ (fun _ => x₀.rep) = x
    have h : ((LinearMap.proj (UniversalCover.base x₀)).comp
        (tensorPowerRatioLiftRep ℓ hℓ w₀ hw₀ k)).smulRight
        (PiTensorProduct.tprod ℂ fun _ : Fin k => x₀.rep) = LinearMap.id := by
      refine PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
      simp only [LinearMap.compMultilinearMap_apply, LinearMap.smulRight_apply,
        LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_proj, Function.eval,
        tensorPowerRatioLiftRep_tprod, LinearMap.id_apply]
      rw [← MultilinearMap.map_smul_univ]
      congr 1
      funext i
      conv_rhs => rw [← ratioLiftRep_smul ℓ hℓ w₀ hw₀ (v i) (UniversalCover.base x₀),
        UniversalCover.liftRep_base]
    exact LinearMap.congr_fun h x
  right_inv f := by
    refine Subtype.ext (funext fun a => ?_)
    change tensorPowerRatioLiftRep ℓ hℓ w₀ hw₀ k (f.1 (UniversalCover.base x₀) •
      PiTensorProduct.tprod ℂ fun _ => x₀.rep) a = f.1 a
    rw [map_smul, Pi.smul_apply, tensorPowerRatioLiftRep_tprod, smul_eq_mul]
    simp only [ratioLiftRep_rep, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Complex.exp_nat_mul]
    conv_rhs => rw [UniversalCover.eq_translate_angle ℓ hℓ w₀ hw₀ a,
      f.2 (UniversalCover.angle ℓ hℓ w₀ hw₀ a) (UniversalCover.base x₀)]
    rw [mul_comm]
    congr 2
    push_cast
    ring

end Projectivization

/-- Fibrewise, at `c = 0`: `Det(Y)^0` is the trivial line.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-def-value-v-y-of-the-reconstructed-pl-modular-functor. -/
theorem LHStructure.nonempty_fractionalDet_zero_equiv (p : LHStructure φ Y)
    (hp : p.IsTotallyReal) : Nonempty (p.fractionalDet 0 hp ≃ₗ[ℂ] ℂ) :=
  Projectivization.nonempty_fractionalLine_equiv p.finrank_detBundle 0 _

/-- Fibrewise, at `c = -1`: `Det(Y)^{1} ≅ Det(Σ)`.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-def-value-v-y-of-the-reconstructed-pl-modular-functor. -/
theorem LHStructure.nonempty_fractionalDet_neg_one_equiv (p : LHStructure φ Y)
    (hp : p.IsTotallyReal) : Nonempty (p.fractionalDet (-1) hp ≃ₗ[ℂ] p.surface.detLine) := by
  obtain ⟨e⟩ := Projectivization.nonempty_fractionalLine_equiv p.finrank_detBundle (-1)
    (p.detLagrangian hp)
  have : FiniteDimensional ℂ p.surface.detLine :=
    Module.finite_of_finrank_eq_succ p.finrank_detBundle
  exact ⟨e.trans (LinearEquiv.ofFinrankEq ℂ _ (by rw [Module.finrank_self, p.finrank_detBundle]))⟩

/-- At `c = -1`, sign-sensitive: `Det(Σ) ≃ Det(Y)^{1}` at `(Σ, h)`, `v ↦ (a ↦ v / ũ(a))`,
`ũ(a)` the lifted representative of `a`
(see `LHStructure.exists_liftRep_detLineEquivFractionalDet`).
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-def-value-v-y-of-the-reconstructed-pl-modular-functor. -/
def LHStructure.detLineEquivFractionalDet (p : LHStructure φ Y) (hp : p.IsTotallyReal) :
    p.surface.detLine ≃ₗ[ℂ] p.fractionalDet (-1) hp :=
  let h := Projectivization.exists_injective_continuousLinearMap p.finrank_detBundle
  Projectivization.fractionalLineNegOneEquiv h.choose h.choose_spec _
    (Subtype.ext (Complex.exp_log (Projectivization.phaseSq h.choose h.choose_spec _).2))

/-- Equivariance of `Φ : Det(Σ) ≃ Det(Y)^{1}`: `Φ v (t · a) = e^{-2it} Φ v a`.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-def-value-v-y-of-the-reconstructed-pl-modular-functor. -/
theorem LHStructure.detLineEquivFractionalDet_translate (p : LHStructure φ Y)
    (hp : p.IsTotallyReal) (v : p.surface.detLine) (t : ℝ) (a : p.detUniversalCover hp) :
    (p.detLineEquivFractionalDet hp v : p.detUniversalCover hp → ℂ) (a.translate t) =
      Complex.exp (-(2 * t * Complex.I)) * (p.detLineEquivFractionalDet hp v : _ → ℂ) a :=
  Projectivization.ratioLiftRep_translate _ _ _ _ v t a

/-- `Φ v a` is the ratio of `v` to a lifted representative: there are `ũ(a) ∈ Det(Σ)` over the
image of `a` in `Det₁(Y)²`, with `ũ(t · a) = e^{2it} ũ(a)`, such that `Φ v a • ũ(a) = v`.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-def-value-v-y-of-the-reconstructed-pl-modular-functor. -/
theorem LHStructure.exists_liftRep_detLineEquivFractionalDet (p : LHStructure φ Y)
    (hp : p.IsTotallyReal) :
    ∃ (u : p.detUniversalCover hp → p.surface.detLine) (hu : ∀ a, u a ≠ 0),
      (∀ a, Projectivization.mk ℝ (u a) (hu a) = a.1) ∧
      (∀ (t : ℝ) a, u (a.translate t) = Complex.exp (2 * t * Complex.I) • u a) ∧
      ∀ v a, (p.detLineEquivFractionalDet hp v : p.detUniversalCover hp → ℂ) a • u a = v :=
  ⟨_, Projectivization.UniversalCover.liftRep_ne_zero _ _ _ _,
    Projectivization.UniversalCover.mk_liftRep _ _ _ _,
    Projectivization.UniversalCover.liftRep_translate _ _ _ _,
    Projectivization.ratioLiftRep_smul _ _ _ _⟩

/-- At `c = -k`: `Det(Σ)^{⊗k} ≃ Det(Y)^{k}` at `(Σ, h)`.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-def-value-v-y-of-the-reconstructed-pl-modular-functor. -/
def LHStructure.tensorPowerEquivFractionalDet (k : ℕ) (p : LHStructure φ Y)
    (hp : p.IsTotallyReal) : (⨂[ℂ]^k p.surface.detLine) ≃ₗ[ℂ] p.fractionalDet (-(k : ℝ)) hp :=
  let h := Projectivization.exists_injective_continuousLinearMap p.finrank_detBundle
  Projectivization.tensorPowerEquivFractionalLine h.choose h.choose_spec _
    (Subtype.ext (Complex.exp_log (Projectivization.phaseSq h.choose h.choose_spec _).2)) k

/-- `Det(Σ)^{⊗k} ≃ Det(Y)^{k}` is the product of the `c = -1` isomorphisms:
`v₁ ⊗ ⋯ ⊗ v_k ↦ ∏ᵢ Φ vᵢ`.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-def-value-v-y-of-the-reconstructed-pl-modular-functor. -/
theorem LHStructure.tensorPowerEquivFractionalDet_tprod (k : ℕ) (p : LHStructure φ Y)
    (hp : p.IsTotallyReal) (v : Fin k → p.surface.detLine) (a : p.detUniversalCover hp) :
    (p.tensorPowerEquivFractionalDet k hp (PiTensorProduct.tprod ℂ v) :
      p.detUniversalCover hp → ℂ) a = ∏ i, (p.detLineEquivFractionalDet hp (v i) : _ → ℂ) a :=
  Projectivization.tensorPowerRatioLiftRep_tprod _ _ _ _ k v a

section HMF'

variable [Finite L] (E : HolomorphicModularFunctor L)

/-- The descent isomorphism `E(g) : E(Σ₁) → E(Σ₂)` of `E(Y)` along `(Σ₁, h₁) ∼ (Σ₂, h₂)` depends
only on the underlying map of `g`.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-con-vector-bundle-e-y-over-c-y. -/
theorem HolomorphicModularFunctor.vacuaBundle_descent_eq {p q : LHStructure φ Y}
    (g g' : p.surface.Hom q.surface) (h : g.toHomeomorph = g'.toHomeomorph) :
    (E.map g : E.vacuaBundle p ≃ₗ[ℂ] E.vacuaBundle q) = E.map g' := by
  rw [E.map_comp g (LHSurface.Hom.refl _) g' (by rw [← h]; rfl),
    E.map_id (LHSurface.Hom.refl _) rfl]
  rfl

/-- Equivalent marked lh-structures have isomorphic fibres of `E(Y)`, via `E(g)`.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-con-vector-bundle-e-y-over-c-y. -/
theorem HolomorphicModularFunctor.nonempty_vacuaBundle_equiv {p q : LHStructure φ Y}
    (h : p.Rel q) : Nonempty (E.vacuaBundle p ≃ₗ[ℂ] E.vacuaBundle q) := by
  obtain ⟨g, _⟩ := h
  exact ⟨E.map g⟩

/-- The fibrewise case `c = -1`: `V(Y) ≅ E(Σ) ⊗ Det(Σ)`.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-def-value-v-y-of-the-reconstructed-pl-modular-functor. -/
theorem HolomorphicModularFunctor.nonempty_reconstructedValue_neg_one_equiv
    (p : LHStructure φ Y) (hp : p.IsTotallyReal) :
    Nonempty (E.reconstructedValue (-1) p hp ≃ₗ[ℂ] E.vacuaBundle p ⊗[ℂ] p.surface.detLine) := by
  obtain ⟨e⟩ := p.nonempty_fractionalDet_neg_one_equiv hp
  exact ⟨TensorProduct.congr (LinearEquiv.refl ℂ _) e⟩

/-- `dim V(Y) = dim E(Σ)`: the fractional line is a line.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-def-value-v-y-of-the-reconstructed-pl-modular-functor. -/
theorem HolomorphicModularFunctor.finrank_reconstructedValue (c : ℝ) (p : LHStructure φ Y)
    (hp : p.IsTotallyReal) :
    Module.finrank ℂ (E.reconstructedValue c p hp) = Module.finrank ℂ (E.space p.surface) := by
  obtain ⟨e⟩ := Projectivization.nonempty_fractionalLine_equiv p.finrank_detBundle c
    (p.detLagrangian hp)
  exact ((TensorProduct.congr (LinearEquiv.refl ℂ (E.vacuaBundle p)) e).trans
    (TensorProduct.rid ℂ _)).finrank_eq

/-- At `c = -k`: `V(Y) ≅ E(Σ) ⊗ Det(Σ)^{⊗k}` at `(Σ, h)`, through
`LHStructure.tensorPowerEquivFractionalDet`.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-def-value-v-y-of-the-reconstructed-pl-modular-functor. -/
def HolomorphicModularFunctor.reconstructedValueEquivTensorPower (k : ℕ) (p : LHStructure φ Y)
    (hp : p.IsTotallyReal) :
    E.vacuaBundle p ⊗[ℂ] (⨂[ℂ]^k p.surface.detLine) ≃ₗ[ℂ] E.reconstructedValue (-(k : ℝ)) p hp :=
  TensorProduct.congr (LinearEquiv.refl ℂ _) (p.tensorPowerEquivFractionalDet k hp)

/-- `V(Y) ≅ E(Σ) ⊗ Det(Σ)^{⊗k}` is `id ⊗ (v₁ ⊗ ⋯ ⊗ v_k ↦ ∏ᵢ Φ vᵢ)`.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-def-value-v-y-of-the-reconstructed-pl-modular-functor. -/
theorem HolomorphicModularFunctor.reconstructedValueEquivTensorPower_tmul (k : ℕ)
    (p : LHStructure φ Y) (hp : p.IsTotallyReal) (x : E.vacuaBundle p)
    (v : Fin k → p.surface.detLine) :
    E.reconstructedValueEquivTensorPower k p hp (x ⊗ₜ PiTensorProduct.tprod ℂ v) =
      x ⊗ₜ p.tensorPowerEquivFractionalDet k hp (PiTensorProduct.tprod ℂ v) := rfl

end HMF'

namespace PLCircleEquiv

/-- Helper term (not a new notion): the vertex `eⱼ` of `Δ²`.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-def-space-of-lh-structures-c-y. -/
abbrev vtx (j : Fin (2 + 1)) : Fin (2 + 1) →₀ ℝ := Finsupp.single j 1

/-- Helper term (not a new notion): the tent map `ℝ/3ℤ → ℝ³`, `θ ↦ (max 0 (1 - ‖θ - k‖))ₖ`.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-def-space-of-lh-structures-c-y. -/
def tri (θ : AddCircle (3 : ℝ)) : Fin (2 + 1) →₀ ℝ :=
  Finsupp.equivFunOnFinite.symm fun k =>
    max 0 (1 - ‖θ - (((k : ℕ) : ℝ) : AddCircle (3 : ℝ))‖)

/-- The coordinates of `tri`.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-def-space-of-lh-structures-c-y. -/
theorem tri_apply (θ : AddCircle (3 : ℝ)) (k : Fin (2 + 1)) :
    tri θ k = max 0 (1 - ‖θ - (((k : ℕ) : ℝ) : AddCircle (3 : ℝ))‖) := rfl

/-- `‖y + 3n‖ = |y|` in `ℝ/3ℤ` for `|y| ≤ 3/2`.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-def-space-of-lh-structures-c-y. -/
theorem norm_coe_add (y : ℝ) (n : ℤ) (hy : |y| ≤ 3 / 2) :
    ‖((y + n * 3 : ℝ) : AddCircle (3 : ℝ))‖ = |y| := by
  have : ((y + n * 3 : ℝ) : AddCircle (3 : ℝ)) = (y : AddCircle (3 : ℝ)) := by
    rw [AddCircle.coe_add, ← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero,
      add_zero]
  rw [this, AddCircle.norm_coe_eq_abs_iff _ (by norm_num : (3 : ℝ) ≠ 0)]
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 3)]; exact hy

/-- `‖x‖ = |y|` in `ℝ/3ℤ` for `x = y + 3n` and `|y| ≤ 3/2`.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-def-space-of-lh-structures-c-y. -/
theorem norm_coe_eq (x y : ℝ) (n : ℤ) (h : x = y + n * 3) (hy : |y| ≤ 3 / 2) :
    ‖(x : AddCircle (3 : ℝ))‖ = |y| := h ▸ norm_coe_add y n hy

/-- `1 ≤ ‖x‖` in `ℝ/3ℤ` when `x - 3n ∈ [1, 2]`.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-def-space-of-lh-structures-c-y. -/
theorem one_le_norm_coe (x : ℝ) (n : ℤ) (h₁ : 1 ≤ x - n * 3) (h₂ : x - n * 3 ≤ 2) :
    1 ≤ ‖(x : AddCircle (3 : ℝ))‖ := by
  rcases le_total (x - n * 3) (3 / 2) with h | h
  · rw [norm_coe_eq x (x - n * 3) n (by ring) (by rw [abs_le]; constructor <;> linarith),
      abs_of_pos (by linarith)]
    exact h₁
  · rw [norm_coe_eq x (x - n * 3 - 3) (n + 1) (by push_cast; ring)
      (by rw [abs_le]; constructor <;> linarith), abs_of_neg (by linarith)]
    linarith

/-- `3m + x = x` in `ℝ/3ℤ`.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-def-space-of-lh-structures-c-y. -/
theorem coe_add_mul (x : ℝ) (m : ℤ) :
    ((m * 3 + x : ℝ) : AddCircle (3 : ℝ)) = (x : AddCircle (3 : ℝ)) := by
  rw [add_comm, AddCircle.coe_add, ← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period,
    smul_zero, add_zero]

/-- `tri` is affine on each edge: `tri (3m + j + r) = (1 - r) eⱼ + r eⱼ₊₁` for `r ∈ [0, 1]`.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-def-space-of-lh-structures-c-y. -/
theorem tri_edge (m : ℤ) (j : Fin (2 + 1)) (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    tri ((m * 3 + ((j : ℕ) + r) : ℝ) : AddCircle (3 : ℝ)) =
      AffineMap.lineMap (vtx j) (vtx (j + 1)) r := by
  rw [coe_add_mul]
  ext k
  rw [tri_apply, ← AddCircle.coe_sub, AffineMap.lineMap_apply_module]
  generalize hx : ((j : ℕ) : ℝ) + r - ((k : ℕ) : ℝ) = x
  fin_cases j <;> fin_cases k <;> simp only [CharP.cast_eq_zero, zero_add, sub_zero, Nat.reduceAdd,
    Fin.zero_eta, Fin.isValue, Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_sub,
    Finsupp.coe_add, Finsupp.coe_sub, Pi.add_apply, Pi.sub_apply, Finsupp.single_eq_same, ne_eq,
    zero_ne_one, not_false_eq_true, Finsupp.single_eq_of_ne, add_zero, Nat.cast_one, Fin.mk_one,
    one_ne_zero, sub_self, Nat.cast_ofNat, Fin.reduceFinMk, Fin.reduceEq, sup_eq_left,
    tsub_le_iff_right, Fin.reduceAdd, add_sub_cancel_left] at hx ⊢
  · rw [norm_coe_eq x r 0 (by simp only [hx, Int.cast_zero, zero_mul, add_zero])
      (by rw [abs_le]; constructor <;> linarith),
      abs_of_nonneg h0, max_eq_right (by linarith)]
  · rw [norm_coe_eq x (r - 1) 0 (by simp only [hx, Int.cast_zero, zero_mul, add_zero])
      (by rw [abs_le]; constructor <;> linarith),
      abs_of_nonpos (by linarith), max_eq_right (by linarith)]; ring
  · exact one_le_norm_coe x (-1) (by push_cast; linarith) (by push_cast; linarith)
  · exact one_le_norm_coe x 0 (by push_cast; linarith) (by push_cast; linarith)
  · rw [norm_coe_eq x r 0 (by simp only [hx, Int.cast_zero, zero_mul, add_zero])
      (by rw [abs_le]; constructor <;> linarith),
      abs_of_nonneg h0, max_eq_right (by linarith)]
  · rw [norm_coe_eq x (r - 1) 0 (by rw [← hx]; ring)
      (by rw [abs_le]; constructor <;> linarith), abs_of_nonpos (by linarith),
      max_eq_right (by linarith)]; ring
  · rw [norm_coe_eq x (r - 1) 1 (by rw [← hx]; push_cast; ring)
      (by rw [abs_le]; constructor <;> linarith), abs_of_nonpos (by linarith),
      max_eq_right (by linarith)]; ring
  · exact one_le_norm_coe x 0 (by push_cast; linarith) (by push_cast; linarith)
  · rw [norm_coe_eq x r 0 (by simp only [hx, Int.cast_zero, zero_mul, add_zero])
      (by rw [abs_le]; constructor <;> linarith),
      abs_of_nonneg h0, max_eq_right (by linarith)]

/-- Every real is `3m + j + r` with `j ∈ {0, 1, 2}` and `r ∈ [0, 1)`.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-def-space-of-lh-structures-c-y. -/
theorem exists_decomp (u : ℝ) : ∃ (m : ℤ) (j : Fin (2 + 1)) (r : ℝ),
    0 ≤ r ∧ r < 1 ∧ u = m * 3 + ((j : ℕ) + r) := by
  have h₁ := Int.floor_le (u / 3)
  have h₂ := Int.lt_floor_add_one (u / 3)
  refine ⟨⌊u / 3⌋, ?_⟩
  rcases lt_or_ge (u - ⌊u / 3⌋ * 3) 1 with h | h
  · exact ⟨0, u - ⌊u / 3⌋ * 3, by linarith, h, by
      simp only [Nat.reduceAdd, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod,
        CharP.cast_eq_zero, zero_add, add_sub_cancel]⟩
  rcases lt_or_ge (u - ⌊u / 3⌋ * 3) 2 with h' | h'
  · exact ⟨1, u - ⌊u / 3⌋ * 3 - 1, by linarith, by linarith, by
      simp only [Nat.reduceAdd, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.one_mod, Nat.cast_one,
        add_sub_cancel]⟩
  · exact ⟨2, u - ⌊u / 3⌋ * 3 - 2, by linarith, by linarith, by
      simp only [Nat.reduceAdd, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.mod_succ, Nat.cast_ofNat,
        add_sub_cancel]⟩

/-- A point of the edge `eⱼeⱼ₊₁` lies on `∂Δ²`.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-def-space-of-lh-structures-c-y. -/
theorem lineMap_mem (j : Fin (2 + 1)) (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    AffineMap.lineMap (vtx j) (vtx (j + 1)) r ∈
      (Geometry.SimplicialComplex.stdSimplexBoundary 2).space := by
  rw [Geometry.SimplicialComplex.mem_space_iff]
  refine ⟨({j, j + 1} : Finset (Fin (2 + 1))).image vtx, ⟨{j, j + 1},
    ⟨by simp only [Nat.reduceAdd, Fin.isValue, Finset.insert_nonempty], ?_⟩, rfl⟩, ?_⟩
  · fin_cases j <;> decide
  · rw [Finset.coe_image, Finset.coe_pair, image_pair, convexHull_pair,
      segment_eq_image_lineMap]
    exact ⟨r, ⟨h0, h1⟩, rfl⟩

/-- `tri` takes values in `∂Δ²`.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-def-space-of-lh-structures-c-y. -/
theorem tri_mem (θ : AddCircle (3 : ℝ)) :
    tri θ ∈ (Geometry.SimplicialComplex.stdSimplexBoundary 2).space := by
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective θ
  obtain ⟨m, j, r, h0, h1, rfl⟩ := exists_decomp u
  exact tri_edge m j r h0 h1.le ▸ lineMap_mem j r h0 h1.le

/-- `tri` is onto `∂Δ²`.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-def-space-of-lh-structures-c-y. -/
theorem exists_tri_eq (p : stdPLCircle) : ∃ θ, tri θ = p := by
  obtain ⟨p, hp⟩ := p
  obtain ⟨t, ⟨u, ⟨-, hu⟩, rfl⟩, hp⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hp
  obtain ⟨k, hk⟩ : ∃ k, k ∉ u := by
    by_contra h
    push Not at h
    exact hu (Finset.eq_univ_iff_forall.2 h)
  have hsub : u ⊆ {k + 1, k + 1 + 1} := by
    intro i hi
    have : i ≠ k := fun h => hk (h ▸ hi)
    fin_cases k <;> fin_cases i <;> simp_all only [Nat.reduceAdd, ne_eq,
      Finset.coe_image, Fin.zero_eta, Fin.isValue, Fin.mk_one, one_ne_zero, not_false_eq_true,
      zero_add, Fin.reduceAdd, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_false,
      Fin.reduceFinMk, or_true, zero_ne_one]
  have hp' :=
    convexHull_mono (𝕜 := ℝ) (Finset.coe_subset.2 (Finset.image_subset_image hsub)) hp
  rw [Finset.coe_image, Finset.coe_pair, image_pair, convexHull_pair,
    segment_eq_image_lineMap] at hp'
  obtain ⟨r, ⟨h0, h1⟩, hr⟩ := hp'
  exact ⟨_, (tri_edge 0 (k + 1) r h0 h1).trans hr⟩

/-- Helper term (not a new notion): the inverse of `tri`, reading the position on the edge
`e₀e₁`, `e₁e₂` or `e₂e₀` off the coordinates.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-def-space-of-lh-structures-c-y. -/
def invTri (p : Fin (2 + 1) →₀ ℝ) : AddCircle (3 : ℝ) :=
  if p 2 = 0 then (p 1 : ℝ) else if p 0 = 0 then ((1 + p 2 : ℝ)) else ((2 + p 0 : ℝ))

/-- `invTri` is a left inverse of `tri`.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-def-space-of-lh-structures-c-y. -/
theorem invTri_tri (θ : AddCircle (3 : ℝ)) : invTri (tri θ) = θ := by
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective θ
  obtain ⟨m, j, r, h0, h1, rfl⟩ := exists_decomp u
  rw [tri_edge m j r h0 h1.le, coe_add_mul, invTri, AffineMap.lineMap_apply_module]
  fin_cases j <;> simp only [Nat.reduceAdd, Fin.zero_eta, Fin.isValue, Finsupp.smul_single,
    smul_eq_mul, mul_one, Finsupp.single_sub, zero_add, Finsupp.coe_add, Finsupp.coe_sub,
    Pi.add_apply, Pi.sub_apply, ne_eq, Fin.reduceEq, not_false_eq_true, Finsupp.single_eq_of_ne,
    sub_self, add_zero, ↓reduceIte, one_ne_zero, Finsupp.single_eq_same, CharP.cast_eq_zero,
    Fin.mk_one, Fin.reduceAdd, QuotientAddGroup.mk_sub, zero_ne_one, QuotientAddGroup.mk_add,
    Nat.cast_one, ite_eq_right_iff, Fin.reduceFinMk, QuotientAddGroup.mk_zero, Nat.cast_ofNat]
  · intro h
    simp only [h, QuotientAddGroup.mk_zero, sub_zero, add_zero]
  · rw [if_neg (by linarith)]
    split_ifs with h
    · subst h
      rw [← AddCircle.coe_sub, ← AddCircle.coe_add, ← AddCircle.coe_add]
      norm_num
    · rfl

/-- Helper term (not a new notion): `tri` as a bijection `ℝ/3ℤ ≃ ∂Δ²`.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-def-space-of-lh-structures-c-y. -/
def triEquiv : AddCircle (3 : ℝ) ≃ stdPLCircle where
  toFun θ := ⟨tri θ, tri_mem θ⟩
  invFun p := invTri p
  left_inv := invTri_tri
  right_inv p := by
    obtain ⟨θ, hθ⟩ := exists_tri_eq p
    exact Subtype.ext (show tri (invTri p) = p by rw [← hθ, invTri_tri])

/-- Helper term (not a new notion): the angle map `S¹ ≅ ℝ/2πℤ ≅ ℝ/3ℤ`, `exp(is) ↦ 3s/2π`.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-def-space-of-lh-structures-c-y. -/
def angle : Circle ≃ₜ AddCircle (3 : ℝ) :=
  (AddCircle.homeomorphCircle').symm.trans
    (AddCircle.homeomorphAddCircle (2 * Real.pi) 3 (by positivity) (by norm_num))

/-- `angle (exp(is)) = 3s/2π`.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-def-space-of-lh-structures-c-y. -/
theorem angle_exp (s : ℝ) :
    angle (Circle.exp s) = ((s * ((2 * Real.pi)⁻¹ * 3) : ℝ) : AddCircle (3 : ℝ)) := by
  rw [angle, Homeomorph.trans_apply,
    (Homeomorph.symm_apply_eq _).2 (AddCircle.homeomorphCircle'_apply_mk s).symm]
  rfl

/-- The standard orientation-preserving identification `φ : S¹ ≅ ∂Δ²`: the counter-clockwise
third of `S¹` from `exp(2πij/3)` to `exp(2πi(j+1)/3)` goes linearly onto the edge `eⱼeⱼ₊₁`.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-def-space-of-lh-structures-c-y. -/
def standard : PLCircleEquiv where
  toEquiv := angle.toEquiv.trans triEquiv
  continuous_coord := continuous_pi fun k =>
    continuous_const.max (continuous_const.sub ((angle.continuous.sub continuous_const).norm))
  isForward s := by
    obtain ⟨m, j, r, h0, h1, hu⟩ := exists_decomp (s * ((2 * Real.pi)⁻¹ * 3))
    have hc : (0 : ℝ) < (2 * Real.pi)⁻¹ * 3 := by positivity
    refine ⟨(1 - r) / ((2 * Real.pi)⁻¹ * 3), div_pos (by linarith) hc, fun t hst hts => ?_⟩
    have hts' : (t - s) * ((2 * Real.pi)⁻¹ * 3) < 1 - r := by
      rw [← lt_div_iff₀ hc]; linarith
    have hst' : 0 < (t - s) * ((2 * Real.pi)⁻¹ * 3) := mul_pos (by linarith) hc
    refine ⟨j, r, r + (t - s) * ((2 * Real.pi)⁻¹ * 3), h0, by linarith, by linarith, ?_, ?_⟩
    · change tri (angle (Circle.exp s)) = _
      rw [angle_exp, hu, tri_edge m j r h0 h1.le]
    · change tri (angle (Circle.exp t)) = _
      rw [angle_exp, show t * ((2 * Real.pi)⁻¹ * 3) =
        m * 3 + ((j : ℕ) + (r + (t - s) * ((2 * Real.pi)⁻¹ * 3))) by linear_combination hu,
        tri_edge m j _ (by linarith) (by linarith)]

end PLCircleEquiv

/-- Helper term (not a new notion): the label set with one self-dual label.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-def-modular-functor-4. -/
local instance unitLabelSet : ModularFunctor.LabelSet Unit where
  dual _ := ()
  dual_dual _ := rfl
  one := ()
  dual_one := rfl

/-- Helper term (not a new notion): with one label, a gluing has exactly one labeling.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-def-modular-functor-4. -/
instance LHSurface.uniqueGluingLabelingsUnit (S : LHSurface Unit) (τ : Equiv.Perm S.boundaryIndex)
    (S' : LHSurface Unit) (q : S.carrier → S'.carrier) : Unique (S.GluingLabelings τ S' q) where
  default := ⟨fun _ => (), fun _ _ => rfl, fun _ _ _ _ => rfl⟩
  uniq _ := Subtype.ext (funext fun _ => rfl)

/-- The constant holomorphic modular functor `E(Σ) = ℂ` over one self-dual label: every `E(g)` is
the identity, (2.1) and (2.2) are the unit isomorphisms `ℂ ≅ ℂ ⊗ ℂ` and `ℂ ≅ ⊕_{pt} ℂ`, and the
duality pairing (2.3) is multiplication, with `S = 1`.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-def-modular-functor-4. -/
def HolomorphicModularFunctor.const : HolomorphicModularFunctor Unit where
  space _ := ModuleCat.of ℂ ℂ
  finiteDimensional _ := inferInstanceAs (FiniteDimensional ℂ ℂ)
  map _ := LinearEquiv.refl ℂ ℂ
  map_id _ _ := rfl
  map_comp _ _ _ _ := rfl
  disjointUnion _ _ := (TensorProduct.lid ℂ ℂ).symm
  disjointUnion_naturality _ _ _ _ _ _ _ _ x := by
    change (TensorProduct.lid ℂ ℂ).symm x =
      TensorProduct.map LinearMap.id LinearMap.id ((TensorProduct.lid ℂ ℂ).symm x)
    rw [TensorProduct.map_id, LinearMap.id_apply]
  disjointUnion_assoc _ _ _ _ _ _ _ _ _ x := by
    change TensorProduct.assoc ℂ ℂ ℂ ℂ (TensorProduct.map (TensorProduct.lid ℂ ℂ).symm.toLinearMap
      LinearMap.id ((TensorProduct.lid ℂ ℂ).symm x)) = TensorProduct.map LinearMap.id
      (TensorProduct.lid ℂ ℂ).symm.toLinearMap ((TensorProduct.lid ℂ ℂ).symm x)
    simp only [TensorProduct.lid_symm_apply, TensorProduct.map_tmul, LinearEquiv.coe_coe,
      LinearMap.id_apply, TensorProduct.assoc_tmul]
  gluing _ _ := (DirectSum.lid ℂ ℂ _).symm
  gluing_naturality _ _ _ _ _ _ _ _ _ x := by
    simp only [DirectSum.lid_symm_apply, DirectSum.lof_eq_of, Unique.eq_default (α := _),
      DirectSum.of_eq_same]
  gluing_assoc _ _ _ _ _ _ x m₂ _ m₁ m hm := by
    rw [eqRec_eq_cast]
    refine (cast_eq _ _).trans ?_
    simp only [DirectSum.lid_symm_apply, DirectSum.lof_eq_of]
    rw [@Unique.eq_default _ (LHSurface.uniqueGluingLabelingsUnit _ _ _ _) m₁,
      @Unique.eq_default _ (LHSurface.uniqueGluingLabelingsUnit _ _ _ _) m,
      @Unique.eq_default _ (LHSurface.uniqueGluingLabelingsUnit _ _ _ _) m₂]
    simp only [DirectSum.of_eq_same]
  dualityScalar _ := 1
  pairing _ _ := LinearMap.mul ℂ ℂ
  pairing_bijective _ _ := by
    change Function.Bijective (LinearMap.mul ℂ ℂ)
    refine ⟨fun x y h => ?_, fun f => ⟨f 1, LinearMap.ext_ring ?_⟩⟩
    · simpa only [LinearMap.mul_apply', mul_one] using LinearMap.congr_fun h 1
    · simp only [LinearMap.mul_apply', mul_one]
  pairing_symm _ _ _ x y := mul_comm x y
  pairing_map _ _ _ _ _ _ _ _ _ := rfl
  pairing_disjointUnion _ _ _ _ _ _ _ _ _ _ _ α₁ α₂ β₁ β₂ := by
    change (TensorProduct.lid ℂ ℂ) (α₁ ⊗ₜ α₂) * (TensorProduct.lid ℂ ℂ) (β₁ ⊗ₜ β₂) =
      α₁ * β₁ * (α₂ * β₂)
    simp only [TensorProduct.lid_tmul, smul_eq_mul]
    ring
  pairing_gluing _ _ _ _ _ _ _ _ r _ C _ _ α β := by
    change α * β = ∑ᶠ m, (∏ᶠ i ∈ C, ((1 : ℂˣ) : ℂ)) *
      ((DirectSum.lid ℂ ℂ _).symm α m * (DirectSum.lid ℂ ℂ _).symm β (r m))
    rw [finsum_unique]
    simp only [Units.val_one, finprod_mem_one, one_mul, DirectSum.lid_symm_apply,
      DirectSum.lof_eq_of, Unique.eq_default (α := _), DirectSum.of_eq_same]
  emptySurface _ _ := Module.finrank_self ℂ
  disk _ _ _ := ⟨fun _ => Module.finrank_self ℂ, fun h => absurd rfl h⟩
  annulus _ _ _ _ _ := ⟨fun _ => Module.finrank_self ℂ, fun h => absurd rfl h⟩

namespace PLCircleEquiv

/-- Helper term (not a new notion): the standard identification `S¹ ≅ ∂Δ²` precomposed with the
half-turn `z ↦ z · exp(iπ) = -z` of `S¹`; the counter-clockwise third of `S¹` from
`exp(2πij/3 + iπ)` goes linearly onto the edge `eⱼeⱼ₊₁`. A second, non-identity inhabitant.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-def-space-of-lh-structures-c-y. -/
def halfTurn : PLCircleEquiv where
  toEquiv := (Equiv.mulRight (Circle.exp Real.pi)).trans standard.toEquiv
  continuous_coord := standard.continuous_coord.comp (continuous_id.mul continuous_const)
  isForward s := by
    obtain ⟨ε, hε, h⟩ := standard.isForward (s + Real.pi)
    refine ⟨ε, hε, fun t hst hts => ?_⟩
    have := h (t + Real.pi) (by linarith) (by linarith)
    rw [Circle.exp_add, Circle.exp_add] at this
    exact this

/-- `halfTurn 1 = standard (exp(iπ))`.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-def-space-of-lh-structures-c-y. -/
theorem halfTurn_toEquiv_one : halfTurn.toEquiv 1 = standard.toEquiv (Circle.exp Real.pi) := by
  show standard.toEquiv (1 * Circle.exp Real.pi) = _
  rw [one_mul]

/-- The two inhabitants differ (`exp(iπ) ≠ 1` and `standard` is injective).
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-def-space-of-lh-structures-c-y. -/
theorem halfTurn_ne_standard : halfTurn ≠ standard := fun h => Circle.exp_pi_ne_one <|
  standard.toEquiv.injective (by rw [← halfTurn_toEquiv_one, h])

end PLCircleEquiv

namespace LagrangianDeterminantSanity

/-- Helper term (not a new notion): the empty simplicial complex as a PL 2-manifold on `Empty`.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-def-space-of-lh-structures-c-y. -/
def emptyPL : PLManifold 2 Empty :=
  haveI : IsEmpty ↥(⊥ : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 0))).space :=
    ⟨fun x => by have := x.2; simp [Geometry.SimplicialComplex.space_bot] at this⟩
  PLManifold.mk 0 ⊥ (by
    unfold Geometry.SimplicialComplex.IsCombinatorialManifoldWithBoundary
    refine ⟨by simp [Geometry.SimplicialComplex.faces_bot], fun v hv => ?_⟩
    exact absurd hv (by
      simp [Geometry.SimplicialComplex.mem_vertices, Geometry.SimplicialComplex.faces_bot]))
    Homeomorph.empty

/-- Helper term (not a new notion): the zero orientation of the empty complex.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-def-space-of-lh-structures-c-y. -/
def emptyOrientation : emptyPL.complex.Orientation 2 :=
  ⟨fun _ => 0, fun _ _ => rfl,
    fun f hf => by
      simp only [emptyPL, Geometry.SimplicialComplex.IsOrderedFace,
        Geometry.SimplicialComplex.faces_bot] at hf
      exact ((Set.mem_empty_iff_false _).1 hf.2).elim,
    fun _ _ => by simp,
    fun _ _ _ _ _ _ _ => by simp⟩

/-- Helper term (not a new notion): the empty extended surface (no points, no circles, zero
form, `L = ⊤ = 0`).
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-def-space-of-lh-structures-c-y. -/
def emptyExtendedSurface : ExtendedSurface where
  carrier := Empty
  pl := emptyPL
  orientation := emptyOrientation
  boundaryIndex := Empty
  param i := i.elim
  param_injective i := i.elim
  param_isPLMap i := i.elim
  param_disjoint i := i.elim
  param_orientation i := i.elim
  iUnion_range_param := by ext x; exact (x : Empty).elim
  form := 0
  form_isAlt := fun _ => by simp
  form_isPLIntersectionForm :=
    haveI : IsEmpty (PLIntersection.DualEdge emptyPL) := ⟨fun f => by
      have h := f.2.1
      simp only [emptyPL, Geometry.SimplicialComplex.faces_bot] at h
      exact (Set.mem_empty_iff_false _).1 h⟩
    PLIntersection.isPLIntersectionForm_zero _ _
  lagrangian := ⊤
  maximal_isotropic := ⟨fun _ _ _ _ => by simp, fun _ _ _ => le_top⟩

/-- Helper term (not a new notion): the empty le-surface over the one-label set.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-def-space-of-lh-structures-c-y. -/
def emptyLabeledUnit : LabeledExtendedSurface Unit := ⟨emptyExtendedSurface, fun i => i.elim⟩

/-- See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-def-lh-surface. -/
def emptyLHSurfaceUnit : LHSurface Unit := LHSurface.empty

/-- The empty lh-surface has no points.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-def-lh-surface. -/
instance isEmpty_emptyLHSurfaceUnit_carrier : IsEmpty emptyLHSurfaceUnit.carrier :=
  inferInstanceAs (IsEmpty Empty)

/-- The empty lh-surface has no boundary circles.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-def-lh-surface. -/
instance isEmpty_emptyLHSurfaceUnit_boundaryIndex : IsEmpty emptyLHSurfaceUnit.boundaryIndex :=
  inferInstanceAs (IsEmpty Empty)

/-- Helper term (not a new notion): the identity of the empty lh-surface (the degenerate witness
of `LHSurface.Hom`).
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-def-lh-surface. -/
def emptyHomUnit : emptyLHSurfaceUnit.Hom emptyLHSurfaceUnit := LHSurface.Hom.refl _

/-- Helper term (not a new notion): the empty lh-surface marked onto the empty le-surface (the
degenerate witness of `LHStructure`): no chart to carry, no circle to match.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-def-space-of-lh-structures-c-y. -/
def emptyLHStructure : LHStructure PLCircleEquiv.standard emptyLabeledUnit where
  surface := emptyLHSurfaceUnit
  marking :=
    haveI : IsEmpty emptyLabeledUnit.toExtendedSurface.carrier := inferInstanceAs (IsEmpty Empty)
    Homeomorph.empty
  isOrientationPreserving := fun _ hc => by
    obtain ⟨ψ, hψ, -⟩ := hc
    exact absurd hψ (notMem_empty ψ)
  map_param := fun i => isEmptyElim i

end LagrangianDeterminantSanity

end MarkedStructures
