/-
Lifts of diffeomorphisms of manifolds with boundary to regions `t² ≤ h` and their boundaries.
-/
import Canon.AlgebraicTopology.SingularCohomology.Functor
import Canon.Lemmas.DefectTQFT.Manifold.BoundaryRatio
import Canon.Lemmas.Manifold.ImmersionComposite
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Lifting diffeomorphisms to the regions below regular equations of the boundary

For a diffeomorphism `f : X → Y` of manifolds with boundary and regular equations `h`, `h'` of the
boundaries there is a positive smooth `r` with `h' ∘ f = r² h`, so `(x, t) ↦ (f x, r x t)` carries
the region `t² ≤ h` onto `t² ≤ h'` and `t² = h` onto `t² = h'`.  A diffeomorphism of ambient
manifolds which carries the image of one compact immersed manifold onto that of another restricts
to a diffeomorphism of the two.

## Main results

* `Manifold.HalfSpace.exists_regionDiffeomorph`: the diffeomorphism of the products with `ℝ`.
* `Manifold.exists_diffeomorph_comp_eq`: restriction to immersed compact manifolds.
* `Manifold.HalfSpace.dense_setOf_snd_ne_zero`: the points off `t = 0` are dense in `t² = h`.
* `AlgebraicTopology.singularCohomologyB.map_range_eq_of_homeomorph`: the classes that extend to a
  region are carried to the classes that extend to the region's image.
-/

open Set Filter Function AlgebraicTopology
open scoped Manifold ContDiff Topology

noncomputable section

namespace AlgebraicTopology.singularCohomologyB

variable {K : Type} [CommRing K] {S S' R R' : Type} [TopologicalSpace S] [TopologicalSpace S']
  [TopologicalSpace R] [TopologicalSpace R']

/-- For a commutative square with a homeomorphism below, pulling back along the upper map carries
the classes that extend to `R'` onto those that extend to `R`. -/
theorem map_range_eq_of_homeomorph (g : C(S, S')) (j : C(S, R)) (j' : C(S', R')) (Φ : R ≃ₜ R')
    (h : j'.comp g = (Φ : C(R, R')).comp j) (M : Type) [AddCommGroup M] [Module K M] (n : ℕ) :
    (LinearMap.range (singularCohomologyB.map K M n j')).map (singularCohomologyB.map K M n g) =
      LinearMap.range (singularCohomologyB.map K M n j) := by
  have hsurj : Function.Surjective (singularCohomologyB.map K M n (Φ : C(R, R'))) := fun x => by
    refine ⟨singularCohomologyB.map K M n (Φ.symm : C(R', R)) x, ?_⟩
    rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp]
    have hid : (Φ.symm : C(R', R)).comp (Φ : C(R, R')) = ContinuousMap.id R := by ext; simp
    rw [hid, singularCohomologyB.map_id, LinearMap.id_apply]
  rw [← LinearMap.range_comp, ← singularCohomologyB.map_comp, h, singularCohomologyB.map_comp,
    LinearMap.range_comp, LinearMap.range_eq_top.2 hsurj, Submodule.map_top]

end AlgebraicTopology.singularCohomologyB

namespace Manifold

section Restrict

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [CompactSpace S]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace H' S'] [IsManifold I' ∞ S'] [CompactSpace S']
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {Q : Type*} [TopologicalSpace Q] [T2Space Q] [ChartedSpace G Q] [IsManifold J ∞ Q]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {G' : Type*} [TopologicalSpace G'] {J' : ModelWithCorners ℝ F' G'}
  {Q' : Type*} [TopologicalSpace Q'] [T2Space Q'] [ChartedSpace G' Q'] [IsManifold J' ∞ Q']

omit [T2Space Q] in
/-- A diffeomorphism which carries the image of one compact immersed manifold onto the image of
another restricts to a diffeomorphism of the two. -/
theorem exists_diffeomorph_comp_eq {i : S → Q} (hi : ContMDiff I J ∞ i) (hinj : Injective i)
    (hd : ∀ y, Injective (mfderiv I J i y)) {i' : S' → Q'} (hi' : ContMDiff I' J' ∞ i')
    (hinj' : Injective i') (hd' : ∀ y, Injective (mfderiv I' J' i' y)) (Φ : Q ≃ₘ⟮J, J'⟯ Q')
    (hrange : Φ '' range i = range i') :
    ∃ g : S ≃ₘ⟮I, I'⟯ S', ∀ s, i' (g s) = Φ (i s) := by
  have : T2Space Q := Φ.toHomeomorph.symm.t2Space
  have h1 : ∀ s, ∃ y, i' y = Φ (i s) := fun s =>
    (hrange ▸ mem_image_of_mem Φ (mem_range_self s) : Φ (i s) ∈ range i')
  have h2 : ∀ y, ∃ s, i s = Φ.symm (i' y) := fun y => by
    obtain ⟨_, ⟨s, rfl⟩, hs⟩ := (hrange.symm ▸ mem_range_self y : i' y ∈ Φ '' range i)
    exact ⟨s, by rw [← hs, Φ.symm_apply_apply]⟩
  choose g hg using h1
  choose g' hg' using h2
  have hgc : Continuous g := by
    rw [(hi'.continuous.isClosedEmbedding hinj').isEmbedding.continuous_iff]
    exact (Φ.continuous.comp hi.continuous).congr fun s => (hg s).symm
  have hg'c : Continuous g' := by
    rw [(hi.continuous.isClosedEmbedding hinj).isEmbedding.continuous_iff]
    exact (Φ.symm.continuous.comp hi'.continuous).congr fun y => (hg' y).symm
  refine ⟨⟨⟨g, g', fun s => hinj ?_, fun y => hinj' ?_⟩, ?_, ?_⟩, hg⟩
  · rw [hg', hg, Φ.symm_apply_apply]
  · rw [hg, hg', Φ.apply_symm_apply]
  · exact contMDiff_of_comp_immersion hi' hd' hgc
      ((Φ.contMDiff.comp hi).congr fun s => hg s)
  · exact contMDiff_of_comp_immersion hi hd hg'c
      ((Φ.symm.contMDiff.comp hi').congr fun y => hg' y)

end Restrict

namespace HalfSpace

variable {n : ℕ} [NeZero n] {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace n) X] [IsManifold (𝓡∂ n) ∞ X]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace n) Y]
  [IsManifold (𝓡∂ n) ∞ Y]

omit [IsManifold (𝓡∂ n) ∞ X] [IsManifold (𝓡∂ n) ∞ Y] in
/-- A regular equation of the boundary pulls back along a diffeomorphism to one. -/
theorem regularEquation_comp [IsManifold (𝓡∂ n) ∞ Y] (f : X ≃ₘ⟮𝓡∂ n, 𝓡∂ n⟯ Y) {h : Y → ℝ}
    (hs : ContMDiff (𝓡∂ n) 𝓘(ℝ, ℝ) ∞ h) (hzero : ∀ y, h y = 0 ↔ y ∈ (𝓡∂ n).boundary Y)
    (hreg : ∀ y ∈ (𝓡∂ n).boundary Y, mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) h y ≠ 0) :
    (∀ x, h (f x) = 0 ↔ x ∈ (𝓡∂ n).boundary X) ∧
      ∀ x ∈ (𝓡∂ n).boundary X, mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) (h ∘ f) x ≠ 0 := by
  have hb : ∀ x, f x ∈ (𝓡∂ n).boundary Y ↔ x ∈ (𝓡∂ n).boundary X := fun x => by
    rw [← IsLocalDiffeomorph.preimage_boundary (by simp) f.isLocalDiffeomorph, mem_preimage]
  refine ⟨fun x => (hzero _).trans (hb x), fun x hx h0 => hreg _ ((hb x).2 hx) ?_⟩
  rw [mfderiv_comp x (hs.mdifferentiableAt (by simp)) (f.mdifferentiable (by simp) x)] at h0
  ext v
  obtain ⟨w, rfl⟩ :=
    (f.mfderivToContinuousLinearEquiv (by simp) x).surjective v
  exact congrArg (fun L => L w) h0

/-- **The lift to the regions.**  For an orientation preserving diffeomorphism `f` and regular
equations `h`, `h'` of the boundaries there is a positive smooth `r` with `h' ∘ f = r² h`, and
`(x, t) ↦ (f x, r x * t)` is an orientation preserving diffeomorphism of the products with the
line. -/
theorem exists_regionDiffeomorph (oX : Orientation (𝓡∂ n) X) (oY : Orientation (𝓡∂ n) Y)
    (o : Orientation 𝓘(ℝ, ℝ) ℝ) (f : X ≃ₘ⟮𝓡∂ n, 𝓡∂ n⟯ Y) (hf : oX.Preserves oY f)
    {h : X → ℝ} (hs : ContMDiff (𝓡∂ n) 𝓘(ℝ, ℝ) ∞ h) (hnn : ∀ y, 0 ≤ h y)
    (hzero : ∀ y, h y = 0 ↔ y ∈ (𝓡∂ n).boundary X)
    (hreg : ∀ y ∈ (𝓡∂ n).boundary X, mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) h y ≠ 0)
    {h' : Y → ℝ} (hs' : ContMDiff (𝓡∂ n) 𝓘(ℝ, ℝ) ∞ h') (hnn' : ∀ y, 0 ≤ h' y)
    (hzero' : ∀ y, h' y = 0 ↔ y ∈ (𝓡∂ n).boundary Y)
    (hreg' : ∀ y ∈ (𝓡∂ n).boundary Y, mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) h' y ≠ 0) :
    ∃ (r : X → ℝ) (Φ : (X × ℝ) ≃ₘ⟮(𝓡∂ n).prod 𝓘(ℝ, ℝ), (𝓡∂ n).prod 𝓘(ℝ, ℝ)⟯ (Y × ℝ)),
      ContMDiff (𝓡∂ n) 𝓘(ℝ, ℝ) ∞ r ∧ (∀ x, 0 < r x) ∧
      (∀ p, Φ p = (f p.1, r p.1 * p.2)) ∧ (∀ x, h' (f x) = r x ^ 2 * h x) ∧
      (oX.prod o).Preserves (oY.prod o) Φ := by
  obtain ⟨hz, hr⟩ := regularEquation_comp f hs' hzero' hreg'
  obtain ⟨q, hq, hqpos, hqe⟩ := exists_contMDiff_pos_eq_mul hs hnn hzero hreg
    (h' := h' ∘ f) (hs'.comp f.contMDiff) (fun x => hnn' _) hz hr
  set r : X → ℝ := fun x => Real.sqrt (q x) with hrdef
  have hrpos : ∀ x, 0 < r x := fun x => Real.sqrt_pos.2 (hqpos x)
  have hrs : ContMDiff (𝓡∂ n) 𝓘(ℝ, ℝ) ∞ r := fun x =>
    (Real.contDiffAt_sqrt (hqpos x).ne').comp_contMDiffAt (hq x)
  have hri : ContMDiff (𝓡∂ n) 𝓘(ℝ, ℝ) ∞ fun x => (r x)⁻¹ := fun x =>
    (contDiffAt_inv ℝ (hrpos x).ne').comp_contMDiffAt (hrs x)
  have hfst : ContMDiff ((𝓡∂ n).prod 𝓘(ℝ, ℝ)) (𝓡∂ n) ∞ (Prod.fst : Y × ℝ → Y) := contMDiff_fst
  let Φ : (X × ℝ) ≃ₘ⟮(𝓡∂ n).prod 𝓘(ℝ, ℝ), (𝓡∂ n).prod 𝓘(ℝ, ℝ)⟯ (Y × ℝ) :=
    { toFun := fun p => (f p.1, r p.1 * p.2)
      invFun := fun p => (f.symm p.1, (r (f.symm p.1))⁻¹ * p.2)
      left_inv := fun p => by
        refine Prod.ext (f.symm_apply_apply _) ?_
        simp [(hrpos p.1).ne']
      right_inv := fun p => by
        refine Prod.ext (f.apply_symm_apply _) ?_
        simp [(hrpos (f.symm p.1)).ne']
      contMDiff_toFun := (f.contMDiff.comp contMDiff_fst).prodMk
        (ContMDiff.mul (hrs.comp contMDiff_fst) contMDiff_snd)
      contMDiff_invFun := (f.symm.contMDiff.comp hfst).prodMk
        (ContMDiff.mul (hri.comp (f.symm.contMDiff.comp hfst)) contMDiff_snd) }
  refine ⟨r, Φ, hrs, hrpos, fun p => rfl, fun x => ?_, fun p => ?_⟩
  · rw [hrdef, Real.sq_sqrt (hqpos x).le]
    exact hqe x
  -- along the line through `p` the differential is bijective, and at `t = 0` it is `df × r`
  refine Orientation.PreservesAt.of_isPreconnected (U := range fun t : ℝ => (p.1, t))
    (isPreconnected_range (Continuous.prodMk_right p.1))
    (fun y _ => Φ.contMDiff.contMDiffAt.of_le (by simp))
    (fun y _ => (Φ.mfderivToContinuousLinearEquiv (by simp) y).bijective)
    (x₀ := (p.1, (0 : ℝ))) ⟨0, rfl⟩ ?_ ⟨p.2, rfl⟩
  have hdl : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => r p.1 * t) 0 =
      (r p.1 • ContinuousLinearMap.id ℝ ℝ : ℝ →L[ℝ] ℝ) := by
    rw [mfderiv_eq_fderiv]
    exact ((hasFDerivAt_id (0 : ℝ)).const_mul (r p.1)).fderiv
  have ho : o.PreservesAt o (fun t : ℝ => r p.1 * t) 0 := by
    let A : ℝ ≃ₗ[ℝ] ℝ := LinearEquiv.smulOfNeZero ℝ ℝ (r p.1) (hrpos p.1).ne'
    refine ⟨A, fun v => ?_, ?_⟩
    · rw [hdl]
      rfl
    · have hdet : 0 < LinearMap.det (A : ℝ →ₗ[ℝ] ℝ) := by
        have hA : (A : ℝ →ₗ[ℝ] ℝ) = r p.1 • LinearMap.id := rfl
        rw [hA, LinearMap.det_smul, LinearMap.det_id, mul_one, Module.finrank_self, pow_one]
        exact hrpos p.1
      refine (Orientation.reindex_finCongr_self _ _).trans ?_
      refine ((_root_.Orientation.map_eq_iff_det_pos
        (show _root_.Orientation ℝ ℝ (Fin (Module.finrank ℝ ℝ)) from o.toFun 0) A
        (by simp)).2 hdet).trans ?_
      show o.toFun 0 = o.toFun (r p.1 * 0)
      rw [mul_zero]
  have hprod := Orientation.PreservesAt.prodMap (o₁ := oX) (o₂ := o) (p := (p.1, (0 : ℝ)))
    (hf p.1) ho (f.mdifferentiable (by simp) _)
    ((hasFDerivAt_id (0 : ℝ)).const_mul (r p.1)).differentiableAt.mdifferentiableAt
  obtain ⟨A, hA, hAo⟩ := hprod
  refine ⟨A, fun v => (hA v).trans ?_, hAo⟩
  -- the two differentials agree, as `t = 0`
  have hΦ : HasMFDerivAt ((𝓡∂ n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (fun q : X × ℝ => r q.1 * q.2) (p.1, 0)
      (r p.1 • ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ) := by
    have h1 := ((hrs.mdifferentiableAt (by simp) (x := p.1)).hasMFDerivAt.comp (p.1, (0 : ℝ))
      (hasMFDerivAt_fst (p.1, (0 : ℝ)))).mul (hasMFDerivAt_snd (I := 𝓡∂ n) (p.1, (0 : ℝ)))
    refine h1.congr_mfderiv (ContinuousLinearMap.ext fun v => ?_)
    show r p.1 • v.2 + (0 : ℝ) • _ = r p.1 • v.2
    rw [zero_smul, add_zero]
  rw [mfderiv_prodMap (f.mdifferentiable (by simp) _)
    ((hasFDerivAt_id (0 : ℝ)).const_mul (r p.1)).differentiableAt.mdifferentiableAt]
  have hΦd := ((f.mdifferentiable (by simp) p.1).hasMFDerivAt.comp (p.1, (0 : ℝ))
    (hasMFDerivAt_fst (p.1, (0 : ℝ)))).prodMk hΦ
  refine Eq.trans ?_ (congrArg (fun L => L v) hΦd.mfderiv).symm
  refine Prod.ext rfl ?_
  show mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => r p.1 * t) 0 v.2 = r p.1 • v.2
  rw [hdl]
  rfl

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin n)) S]

omit [IsManifold (𝓡∂ n) ∞ X] in
/-- In a manifold immersed onto `t² = h`, for a regular equation `h` of the boundary, the points
with `t ≠ 0` are dense: where `t` vanishes identically the projection has no surjective
differential, as `h` would be stationary. -/
theorem dense_setOf_snd_ne_zero [IsManifold (𝓡∂ n) ∞ X] {h : X → ℝ}
    (hs : ContMDiff (𝓡∂ n) 𝓘(ℝ, ℝ) ∞ h)
    (hzero : ∀ y, h y = 0 → y ∈ (𝓡∂ n).boundary X)
    (hreg : ∀ y ∈ (𝓡∂ n).boundary X, mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) h y ≠ 0)
    {i : S → X × ℝ} (hi : ContMDiff (𝓡 n) ((𝓡∂ n).prod 𝓘(ℝ, ℝ)) ∞ i)
    (hd : ∀ s, Injective (mfderiv (𝓡 n) ((𝓡∂ n).prod 𝓘(ℝ, ℝ)) i s))
    (hlevel : ∀ s, (i s).2 ^ 2 = h (i s).1) : Dense {s | (i s).2 ≠ 0} := by
  intro s
  by_contra hs'
  rw [mem_closure_iff_frequently, not_frequently] at hs'
  replace hs' : ∀ᶠ y in 𝓝 s, (i y).2 = 0 := hs'.mono fun y hy => not_not.1 hy
  have hb : (i s).1 ∈ (𝓡∂ n).boundary X :=
    hzero _ (by rw [← hlevel, hs'.self_of_nhds]; simp)
  have hzero' : (fun y => h (i y).1) =ᶠ[𝓝 s] fun _ => 0 :=
    hs'.mono fun y hy => by
      show h (i y).1 = 0
      rw [← hlevel, hy]; simp
  have hsnd : (fun y => (i y).2) =ᶠ[𝓝 s] fun _ => (0 : ℝ) := hs'
  have hdi := (hi.mdifferentiableAt (by simp) (x := s)).hasMFDerivAt
  have h1 := (hasMFDerivAt_fst (i s)).comp s hdi
  have h2 := (hasMFDerivAt_snd (i s)).comp s hdi
  have hsnd0 : ∀ v, (mfderiv (𝓡 n) ((𝓡∂ n).prod 𝓘(ℝ, ℝ)) i s v).2 = 0 := fun v => by
    have h3 : mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (fun y => (i y).2) s = 0 :=
      hsnd.mfderiv_eq.trans mfderiv_const
    exact congrArg (fun L => L v) (h2.mfderiv.symm.trans h3)
  let P : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ).comp
      (mfderiv (𝓡 n) ((𝓡∂ n).prod 𝓘(ℝ, ℝ)) i s)) :
        EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
  have hP : Function.Surjective P := by
    refine LinearMap.injective_iff_surjective.1 fun a b hab => hd s (Prod.ext hab ?_)
    exact (hsnd0 a).trans (hsnd0 b).symm
  refine hreg _ hb ?_
  have h4 : mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (fun y => h (i y).1) s = 0 :=
    hzero'.mfderiv_eq.trans mfderiv_const
  have h5 := ((hs.mdifferentiableAt (by simp)).hasMFDerivAt.comp s h1).mfderiv.symm.trans h4
  ext v
  obtain ⟨w, rfl⟩ := hP v
  exact congrArg (fun L => L w) h5

end HalfSpace

end Manifold
