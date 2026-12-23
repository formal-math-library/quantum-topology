/-
Tests for the graphic of a map: the image of its singular locus; for jets, multijets and the
coincidence locus of the multijet space; and for flag charts of `ℝ² × I → ℝ × I → I`.
-/
import Canon.Geometry.Manifold.GenericMap.Singularity
import Canon.Lemmas.Geometry.Manifold.JetBundle.Multijet
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Analysis.Calculus.Taylor
import Canon.Geometry.Manifold.Jet.Space.Sanity
import Canon.Geometry.Manifold.Jet.Multijet
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Tests for `Manifold.graphic`

The graphic of a map is the image of its singular locus, the set of points at which the
differential is not onto.

* `graphic_eq_image_fderiv`, `graphic_eq_image_deriv`: for maps of normed spaces the differential
  is the Fréchet derivative, and for functions of one variable the singular points are the zeros
  of the derivative, so the graphic is the set of critical values.
* `graphic_subset_range`, `graphic_eq_empty_iff`: the graphic lies in the image, and it is empty
  exactly when the map is a submersion.
* `graphic_eq_image_finrank_range_lt`, `graphic_eq_image_not_injective`: into a space of finite
  dimension the singular points are those at which the rank of the differential is less than the
  dimension of the target; between spaces of one finite dimension, those at which the
  differential is not injective.
* Examples in the plane: the fold `(x, y) ↦ (x², y)` has the line `x = 0` for singular locus and
  for graphic; the cusp `(x, y) ↦ (x³ + x y, y)` has the parabola `3 x² + y = 0` for singular
  locus and the semicubical parabola `27 u² + 4 v³ = 0` for graphic.
* Examples on the line: the graphic of `x ↦ x²` is `{0}` and that of `x ↦ x³ - 3 x` is `{-2, 2}`.
* A parameter: the graphic of `(p, t) ↦ (f p, t)` is the graphic of `f` times the line of
  parameters; the fold swept through a parameter, `(x, y, t) ↦ (x², y, t)`, a map of a `3`-fold
  to a `3`-fold, has the plane `u = 0` for graphic.
* Below the dimension of the target every point is singular: the graphic of the inclusion of the
  line in the plane is the whole line.
* The identity and the projection of the plane to a line are submersions, with empty graphic,
  although the differential of the projection is not injective; a constant map to the line has
  its value for graphic.
-/

namespace Manifold.GraphicSanity

open Set
open scoped Manifold

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E']

/-! ### General properties -/

/-- The graphic of a map lies in its image. -/
theorem graphic_subset_range {H H' M N : Type*} [TopologicalSpace H] [TopologicalSpace H']
    (I : ModelWithCorners ℝ E H) (I' : ModelWithCorners ℝ E' H') [TopologicalSpace M]
    [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N] (f : M → N) :
    graphic I I' f ⊆ range f :=
  image_subset_range f _

/-- The graphic of a map is empty exactly when the map is a submersion: its differential is
onto at every point. -/
theorem graphic_eq_empty_iff {H H' M N : Type*} [TopologicalSpace H] [TopologicalSpace H']
    (I : ModelWithCorners ℝ E H) (I' : ModelWithCorners ℝ E' H') [TopologicalSpace M]
    [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N] (f : M → N) :
    graphic I I' f = ∅ ↔ ∀ x, Function.Surjective (mfderiv I I' f x) := by
  rw [graphic, image_eq_empty, criticalSet, eq_empty_iff_forall_notMem]
  exact forall_congr' fun x => not_not

/-- For a map of normed spaces the singular locus is the set of points at which the Fréchet
derivative is not onto. -/
theorem criticalSet_eq_fderiv (f : E → E') :
    criticalSet 𝓘(ℝ, E) 𝓘(ℝ, E') f = {x | ¬ Function.Surjective (fderiv ℝ f x)} := by
  simp only [criticalSet, mfderiv_eq_fderiv]
  rfl

/-- For a map of normed spaces the graphic is the image of the set of points at which the
Fréchet derivative is not onto. -/
theorem graphic_eq_image_fderiv (f : E → E') :
    graphic 𝓘(ℝ, E) 𝓘(ℝ, E') f = f '' {x | ¬ Function.Surjective (fderiv ℝ f x)} := by
  simp only [graphic, criticalSet, mfderiv_eq_fderiv]
  rfl

/-- For a function of one real variable the graphic is the set of critical values: the values at
the zeros of the derivative. -/
theorem graphic_eq_image_deriv (f : ℝ → ℝ) :
    graphic 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f = f '' {x | deriv f x = 0} := by
  rw [graphic_eq_image_fderiv]
  congr 1
  ext x
  simp only [mem_ofPred_eq]
  constructor
  · intro h
    by_contra hne
    refine h fun y => ⟨y / deriv f x, ?_⟩
    rw [fderiv_eq_smul_deriv, smul_eq_mul, div_mul_cancel₀ _ hne]
  · intro h hs
    obtain ⟨y, hy⟩ := hs 1
    rw [fderiv_eq_smul_deriv, h, smul_zero] at hy
    exact zero_ne_one hy

/-- Into a space of finite dimension the graphic is the image of the points at which the rank of
the differential is less than the dimension of the target: for a source of at least that
dimension, the points at which the differential has not maximal rank. -/
theorem graphic_eq_image_finrank_range_lt [FiniteDimensional ℝ E'] (f : E → E') :
    graphic 𝓘(ℝ, E) 𝓘(ℝ, E') f =
      f '' {x | Module.finrank ℝ (fderiv ℝ f x).range < Module.finrank ℝ E'} := by
  rw [graphic_eq_image_fderiv]
  congr 1
  ext x
  simp only [mem_ofPred_eq]
  constructor
  · intro hx
    exact Submodule.finrank_lt fun htop => hx (LinearMap.range_eq_top.1 htop)
  · intro hx hs
    have htop : (fderiv ℝ f x).range = ⊤ := LinearMap.range_eq_top.2 hs
    rw [htop, finrank_top] at hx
    exact lt_irrefl _ hx

/-- Between spaces of one finite dimension, the cases of the source (a surface to the plane, a
`3`-fold to a `3`-fold), the differential is onto exactly when it is injective, that is, of
maximal rank: the graphic is the image of the points at which the differential is not
injective. -/
theorem graphic_eq_image_not_injective [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (h : Module.finrank ℝ E = Module.finrank ℝ E') (f : E → E') :
    graphic 𝓘(ℝ, E) 𝓘(ℝ, E') f = f '' {x | ¬ Function.Injective (fderiv ℝ f x)} := by
  rw [graphic_eq_image_fderiv]
  congr 1
  ext x
  exact not_congr (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h).symm

/-! ### Submersions and constant maps -/

/-- The identity map has empty graphic. -/
theorem graphic_id : graphic 𝓘(ℝ, E) 𝓘(ℝ, E) (id : E → E) = ∅ := by
  rw [graphic_eq_image_fderiv, image_eq_empty, eq_empty_iff_forall_notMem]
  intro x hx
  exact hx (by rw [fderiv_id]; exact Function.surjective_id)

/-- The projection of the plane to the line is a submersion, so its graphic is empty, although
its differential is nowhere injective. -/
theorem graphic_fst : graphic 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (Prod.fst : ℝ × ℝ → ℝ) = ∅ := by
  rw [graphic_eq_image_fderiv, image_eq_empty, eq_empty_iff_forall_notMem]
  intro x hx
  refine hx ?_
  rw [(hasFDerivAt_fst (𝕜 := ℝ) (p := x)).fderiv]
  exact fun y => ⟨(y, 0), rfl⟩

/-- Every point is singular for a constant map to the line, so its graphic is its value. -/
theorem graphic_const (c : ℝ) : graphic 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : ℝ => c) = {c} := by
  rw [graphic_eq_image_deriv]
  simp

/-! ### Functions of one variable -/

/-- The graphic of `x ↦ x²` is its only critical value `0`. -/
theorem graphic_sq : graphic 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun x : ℝ => x ^ 2) = {0} := by
  rw [graphic_eq_image_deriv]
  ext y
  simp only [mem_image, mem_ofPred_eq, mem_singleton_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have h : deriv (fun x : ℝ => x ^ 2) x = 2 * x := by simp
    rw [h] at hx
    have hx0 : x = 0 := by linarith
    simp [hx0]
  · rintro rfl
    exact ⟨0, by simp, by simp⟩

/-- The graphic of `x ↦ x³ - 3 x` consists of its two critical values `-2` and `2`, taken at
`x = 1` and at `x = -1`. -/
theorem graphic_cubic : graphic 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun x : ℝ => x ^ 3 - 3 * x) = {-2, 2} := by
  rw [graphic_eq_image_deriv]
  have hd : ∀ x : ℝ, deriv (fun x : ℝ => x ^ 3 - 3 * x) x = 3 * x ^ 2 - 3 := fun x => by
    have h : HasDerivAt (fun x : ℝ => x ^ 3 - 3 * x) (3 * x ^ 2 - 3 * 1) x :=
      (hasDerivAt_pow 3 x).sub ((hasDerivAt_id' x).const_mul 3)
    rw [h.deriv, mul_one]
  ext y
  simp only [mem_image, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, hd]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have h : (x - 1) * (x + 1) = 0 := by nlinarith
    rcases mul_eq_zero.1 h with h1 | h1
    · left
      have : x = 1 := by linarith
      subst this
      norm_num
    · right
      have : x = -1 := by linarith
      subst this
      norm_num
  · rintro (rfl | rfl)
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨-1, by norm_num, by norm_num⟩

/-! ### The fold and the cusp -/

/-- The linear map `(u, v) ↦ (a u + b v, v)` of the plane is onto exactly when `a ≠ 0`. -/
theorem surjective_prod_snd_iff (a b : ℝ) :
    Function.Surjective ((a • ContinuousLinearMap.fst ℝ ℝ ℝ +
      b • ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) ↔ a ≠ 0 := by
  constructor
  · rintro h rfl
    obtain ⟨⟨u, v⟩, huv⟩ := h (1, 0)
    have h1 := congrArg Prod.fst huv
    have h2 := congrArg Prod.snd huv
    simp at h1 h2
    rw [h2] at h1
    simp at h1
  · intro ha q
    refine ⟨((q.1 - b * q.2) / a, q.2), ?_⟩
    ext
    · simp
      field_simp
      ring
    · simp

/-- The derivative of the fold `(x, y) ↦ (x², y)`. -/
theorem hasFDerivAt_fold (p : ℝ × ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ => (p.1 ^ 2, p.2))
      (((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (0 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
  have h1 : HasFDerivAt (fun p : ℝ × ℝ => p.1 ^ 2)
      ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ + (0 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).pow 2
    refine h.congr_fderiv ?_
    ext <;> simp
  exact h1.prodMk hasFDerivAt_snd

/-- The singular locus of the fold `(x, y) ↦ (x², y)` is the line `x = 0`. -/
theorem criticalSet_fold :
    criticalSet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun p : ℝ × ℝ => (p.1 ^ 2, p.2)) = {p | p.1 = 0} := by
  rw [criticalSet_eq_fderiv]
  ext p
  rw [mem_ofPred_eq, mem_ofPred_eq, (hasFDerivAt_fold p).fderiv, surjective_prod_snd_iff]
  simp

/-- The graphic of the fold `(x, y) ↦ (x², y)` is the line `u = 0`: the fold line. -/
theorem graphic_fold :
    graphic 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun p : ℝ × ℝ => (p.1 ^ 2, p.2)) = {q | q.1 = 0} := by
  rw [graphic, criticalSet_fold]
  ext q
  simp only [mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨p, hp, rfl⟩
    simp [hp]
  · intro hq
    exact ⟨(0, q.2), rfl, by ext <;> simp [hq]⟩

/-- The derivative of the cusp `(x, y) ↦ (x³ + x y, y)`. -/
theorem hasFDerivAt_cusp (p : ℝ × ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ => (p.1 ^ 3 + p.1 * p.2, p.2))
      (((3 * p.1 ^ 2 + p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        p.1 • ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
  have h1 : HasFDerivAt (fun p : ℝ × ℝ => p.1 ^ 3 + p.1 * p.2)
      ((3 * p.1 ^ 2 + p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        p.1 • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have h := ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).pow 3).add
      ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).mul (hasFDerivAt_snd (𝕜 := ℝ) (p := p)))
    refine h.congr_fderiv ?_
    ext <;> simp
  exact h1.prodMk hasFDerivAt_snd

/-- The singular locus of the cusp `(x, y) ↦ (x³ + x y, y)` is the parabola `3 x² + y = 0`. -/
theorem criticalSet_cusp :
    criticalSet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun p : ℝ × ℝ => (p.1 ^ 3 + p.1 * p.2, p.2)) =
      {p | 3 * p.1 ^ 2 + p.2 = 0} := by
  rw [criticalSet_eq_fderiv]
  ext p
  rw [mem_ofPred_eq, mem_ofPred_eq, (hasFDerivAt_cusp p).fderiv, surjective_prod_snd_iff]
  simp

/-- The graphic of the cusp `(x, y) ↦ (x³ + x y, y)` is the semicubical parabola
`27 u² + 4 v³ = 0`. -/
theorem graphic_cusp :
    graphic 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun p : ℝ × ℝ => (p.1 ^ 3 + p.1 * p.2, p.2)) =
      {q | 27 * q.1 ^ 2 + 4 * q.2 ^ 3 = 0} := by
  rw [graphic, criticalSet_cusp]
  ext q
  simp only [mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨a, b⟩, hp, rfl⟩
    have hb : b = -3 * a ^ 2 := by
      simp only at hp
      linarith
    subst hb
    ring
  · obtain ⟨u, v⟩ := q
    intro hq
    simp only at hq
    by_cases hv : v = 0
    · subst hv
      have hu : u = 0 := by
        have : u ^ 2 = 0 := by nlinarith
        exact pow_eq_zero_iff (two_ne_zero) |>.1 this
      subst hu
      exact ⟨(0, 0), by simp, by simp⟩
    · have ha2 : (3 * u / (2 * v)) ^ 2 = -v / 3 := by
        field_simp
        nlinarith
      have ha3 : (3 * u / (2 * v)) ^ 3 = 3 * u / (2 * v) * (-v / 3) := by
        rw [← ha2]
        ring
      refine ⟨(3 * u / (2 * v), v), ?_, ?_⟩
      · simp only
        rw [ha2]
        ring
      · ext
        · simp only
          rw [ha3]
          field_simp
          ring
        · rfl

/-! ### A parameter, and sources of smaller dimension -/

/-- Sweeping a map through a parameter: the singular locus of `(p, t) ↦ (f p, t)` is the singular
locus of `f` times the line of parameters. -/
theorem criticalSet_prodMap_id {f : E → E'} (hf : Differentiable ℝ f) :
    criticalSet 𝓘(ℝ, E × ℝ) 𝓘(ℝ, E' × ℝ) (Prod.map f (id : ℝ → ℝ)) =
      criticalSet 𝓘(ℝ, E) 𝓘(ℝ, E') f ×ˢ univ := by
  rw [criticalSet_eq_fderiv, criticalSet_eq_fderiv]
  ext z
  have h : HasFDerivAt (Prod.map f (id : ℝ → ℝ))
      ((fderiv ℝ f z.1).prodMap (ContinuousLinearMap.id ℝ ℝ)) z :=
    (hf z.1).hasFDerivAt.prodMap z (hasFDerivAt_id z.2)
  rw [mem_ofPred_eq, h.fderiv]
  change ¬ Function.Surjective (Prod.map (fderiv ℝ f z.1) (ContinuousLinearMap.id ℝ ℝ)) ↔ _
  rw [Prod.map_surjective]
  simp [Function.surjective_id]

/-- Sweeping a map through a parameter: the graphic of `(p, t) ↦ (f p, t)` is the graphic of `f`
times the line of parameters. -/
theorem graphic_prodMap_id {f : E → E'} (hf : Differentiable ℝ f) :
    graphic 𝓘(ℝ, E × ℝ) 𝓘(ℝ, E' × ℝ) (Prod.map f (id : ℝ → ℝ)) =
      graphic 𝓘(ℝ, E) 𝓘(ℝ, E') f ×ˢ univ := by
  rw [graphic, criticalSet_prodMap_id hf, graphic, prodMap_image_prod, image_id]

/-- The fold swept through a parameter, `(x, y, t) ↦ (x², y, t)`, a map of a `3`-fold to a
`3`-fold as for `Σ × I → ℝ² × I`: its graphic is the plane `u = 0`, the fold line at every
time. -/
theorem graphic_fold_prod :
    graphic 𝓘(ℝ, (ℝ × ℝ) × ℝ) 𝓘(ℝ, (ℝ × ℝ) × ℝ)
      (fun z : (ℝ × ℝ) × ℝ => ((z.1.1 ^ 2, z.1.2), z.2)) = {w | w.1.1 = 0} := by
  have hf : Differentiable ℝ (fun p : ℝ × ℝ => (p.1 ^ 2, p.2)) := fun p =>
    (hasFDerivAt_fold p).differentiableAt
  have h := graphic_prodMap_id hf
  rw [graphic_fold] at h
  refine Eq.trans ?_ (h.trans ?_)
  · rfl
  · ext w
    simp

/-- Below the dimension of the target no differential is onto: for the inclusion `x ↦ (x, 0)` of
the line in the plane every point is singular and the graphic is the whole image, the line
`v = 0`.  The source's maps go from a surface to the plane and from a `3`-fold to a `3`-fold. -/
theorem graphic_inl :
    criticalSet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun x : ℝ => (x, (0 : ℝ))) = univ ∧
      graphic 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun x : ℝ => (x, (0 : ℝ))) = {q | q.2 = 0} := by
  have hc : criticalSet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun x : ℝ => (x, (0 : ℝ))) = univ := by
    rw [criticalSet_eq_fderiv, eq_univ_iff_forall]
    intro x hs
    have h : HasFDerivAt (fun x : ℝ => (x, (0 : ℝ)))
        ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ)) x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const 0 x)
    rw [h.fderiv] at hs
    obtain ⟨y, hy⟩ := hs (0, 1)
    have := congrArg Prod.snd hy
    simp at this
  refine ⟨hc, ?_⟩
  rw [graphic, hc, image_univ]
  ext q
  constructor
  · rintro ⟨x, rfl⟩
    rfl
  · intro hq
    exact ⟨q.1, Prod.ext rfl hq.symm⟩

end Manifold.GraphicSanity

/-!
# Tests for `Manifold.jet`, `Manifold.multijet` and `Manifold.MultijetSpace.coincidenceLocus`

* `jet_eq_jet_iff`, `ends_jet`, `exists_jet_eq`: a jet remembers its point and the map up to
  agreement to its order there; every point of the jet space is a jet.
* `multijet_source`, `multijet_target`, `multijet_eq_multijet_iff`: the multijet of `f` is a
  section over the configurations of distinct points, its target points are the values of `f`,
  and it remembers `f` at the `i`-th point exactly to the `i`-th order.
* The charts (`agreeToOrder_iff_of_mem_maximalAtlas`, `jet_eq_jet_iff_of_mem_maximalAtlas`,
  `multijet_eq_multijet_iff_of_mem_maximalAtlas`): jets are read in the preferred charts at the
  point and at its image, and on smooth manifolds this choice does not matter: two smooth maps
  have the same jet at `x` exactly when they take the same value and have the same derivatives of
  order at most `k` there in any charts of the maximal atlases around `x` and its image; for
  multijets, in any charts around each point of the configuration.
* First order (`jet_one_eq_iff_mfderiv`): a `1`-jet is a value and a differential, the
  differential `mfderiv` of the manifold.
* Between normed spaces (`agreeToOrder_vectorSpace_iff`, `jet_vectorSpace_eq_iff`): a jet is the
  Taylor polynomial, the iterated derivatives of order at most `k`. A map of a surface to the
  plane (`jet_one_fold_eq`, `jet_two_fold_ne`): at a point of its fold line the fold
  `(x, y) ↦ (x², y)` has the `1`-jet but not the `2`-jet of the linear map `(x, y) ↦ (0, y)`.
* On the line (`agreeToOrder_line_iff`, `jet_line_eq_iff`): agreement to order `k` is equality of
  the derivatives of order at most `k`. `x²` has the `1`-jet but not the `2`-jet of the zero map
  at the origin. The source's example of a double multijet of a function, at the configuration
  `(0, 1)`: `x²` and `x³` have the same multijet of orders `(1, 0)` and different multijets of
  orders `(1, 1)`.
* The multijet space (`range_source_multijetSpace`, `exists_multijetSpace_jet`,
  `not_exists_multijetSpace_jet_jet`, `isEmpty_multijetSpace_of_subsingleton`,
  `bijective_multijetSpace_one`, `not_exists_multijetSpace_zero_one_zero`): it lies over the
  configurations of pairwise distinct points, with the whole product of the jet fibres over each;
  two jets at one point, or jets at the points `0, 1, 0` of the line, are not points of it; it is
  empty for two or more jets on a one-point manifold and is the jet space for one jet.
* `multijet_mem_coincidenceLocus_iff`: the multijet of `f` is in the coincidence locus exactly
  when `f` takes one value on the configuration; a constant map is in it, the identity at
  `(0, 1)` is not; for at most one point the locus is everything.
-/

namespace Manifold.MultijetSanity

open Set
open scoped Manifold ContDiff

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H') {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- Two jets are equal exactly when they sit at the same point and the two maps agree there to
the order of the jet. -/
theorem jet_eq_jet_iff (k : ℕ) (f g : C^∞⟮I, M; I', N⟯) (x y : M) :
    jet I I' k f x = jet I I' k g y ↔ x = y ∧ AgreeToOrder I I' k x f g :=
  JetSpace.jet_eq_jet_iff I I' k f g x y

/-- The source and the target of the jet of `f` at `x` are `x` and `f x`. -/
theorem ends_jet (k : ℕ) (f : C^∞⟮I, M; I', N⟯) (x : M) : (jet I I' k f x).ends = (x, f x) :=
  JetSpace.ends_jet I I' k f x

/-- Every point of the jet space is the jet of a smooth map at a point. -/
theorem exists_jet_eq (k : ℕ) (p : JetSpace I I' M N k) :
    ∃ (f : C^∞⟮I, M; I', N⟯) (x : M), jet I I' k f x = p :=
  JetSpace.exists_jet_eq I I' k p

/-- The multijet is a section of the projection to the configuration space: the source points of
`j^k f (x₁, …, x_s)` are `x₁, …, x_s`. -/
theorem multijet_source {s : ℕ} (k : Fin s → ℕ) (f : C^∞⟮I, M; I', N⟯) (x : Fin s ↪ M) :
    (fun i => ((multijet I I' k f x).1 i).ends.1) = x :=
  rfl

/-- The target points of `j^k f (x₁, …, x_s)` are `f x₁, …, f x_s`. -/
theorem multijet_target {s : ℕ} (k : Fin s → ℕ) (f : C^∞⟮I, M; I', N⟯) (x : Fin s ↪ M) :
    (fun i => ((multijet I I' k f x).1 i).ends.2) = f ∘ x :=
  rfl

/-- Two multijets are equal exactly when they sit over the same configuration and the two maps
agree at the `i`-th point to the `i`-th order, for every `i`. -/
theorem multijet_eq_multijet_iff {s : ℕ} (k : Fin s → ℕ) (f g : C^∞⟮I, M; I', N⟯)
    (x y : Fin s ↪ M) :
    multijet I I' k f x = multijet I I' k g y ↔
      x = y ∧ ∀ i, AgreeToOrder I I' (k i) (x i) f g := by
  constructor
  · intro h
    have h' : ∀ i, jet I I' (k i) f (x i) = jet I I' (k i) g (y i) := fun i =>
      congrFun (congrArg (fun p : MultijetSpace I I' M N k => p.1) h) i
    exact ⟨DFunLike.ext _ _ fun i => ((jet_eq_jet_iff I I' _ f g _ _).1 (h' i)).1,
      fun i => ((jet_eq_jet_iff I I' _ f g _ _).1 (h' i)).2⟩
  · rintro ⟨rfl, h⟩
    exact Subtype.ext (funext fun i => (jet_eq_jet_iff I I' _ f g _ _).2 ⟨rfl, h i⟩)

/-- The multijet of `f` lies in the coincidence locus exactly when `f` takes one value at all the
points of the configuration. -/
theorem multijet_mem_coincidenceLocus_iff {s : ℕ} (k : Fin s → ℕ) (f : C^∞⟮I, M; I', N⟯)
    (x : Fin s ↪ M) :
    multijet I I' k f x ∈ MultijetSpace.coincidenceLocus I I' M N k ↔ ∀ i j, f (x i) = f (x j) :=
  Iff.rfl

/-- For at most one point there is no condition: the coincidence locus is everything. -/
theorem coincidenceLocus_eq_univ {s : ℕ} (hs : s ≤ 1) (k : Fin s → ℕ) :
    MultijetSpace.coincidenceLocus I I' M N k = univ := by
  have : Subsingleton (Fin s) := Fin.subsingleton_iff_le_one.2 hs
  refine eq_univ_of_forall fun p i j => ?_
  rw [Subsingleton.elim i j]

end General

/-! ### The multijet space -/

section Space

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H') {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- The base of the multijet space is the configuration space `M^(s)`: the source points of its
points are exactly the tuples of pairwise distinct points of `M` (for `N` not empty). -/
theorem range_source_multijetSpace [Nonempty N] {s : ℕ} (k : Fin s → ℕ) :
    range (fun (p : MultijetSpace I I' M N k) (i : Fin s) => (p.1 i).ends.1) =
      {x | Function.Injective x} := by
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    exact p.2
  · intro hx
    obtain ⟨c⟩ := ‹Nonempty N›
    exact ⟨multijet I I' k (ContMDiffMap.const c) ⟨x, hx⟩, rfl⟩

/-- The fibres of the multijet space are the whole products of the fibres of the jet spaces, not
only the multijets of one map: the jets of any maps `f₁, …, f_s` at pairwise distinct points
form a point of it. -/
theorem exists_multijetSpace_jet {s : ℕ} (k : Fin s → ℕ) (f : Fin s → C^∞⟮I, M; I', N⟯)
    (x : Fin s ↪ M) :
    ∃ p : MultijetSpace I I' M N k, ∀ i, p.1 i = jet I I' (k i) (f i) (x i) :=
  ⟨⟨fun i => jet I I' (k i) (f i) (x i), x.injective⟩, fun _ => rfl⟩

/-- Two jets at one point do not form a multijet: the diagonal is removed from the product. -/
theorem not_exists_multijetSpace_jet_jet (k : Fin 2 → ℕ) (f g : C^∞⟮I, M; I', N⟯) (x : M) :
    ¬ ∃ p : MultijetSpace I I' M N k,
      p.1 0 = jet I I' (k 0) f x ∧ p.1 1 = jet I I' (k 1) g x := by
  rintro ⟨p, h0, h1⟩
  have h : (p.1 0).ends.1 = (p.1 1).ends.1 := by rw [h0, h1]; rfl
  exact absurd (p.2 h) (by decide)

/-- On a manifold with at most one point there are no multijets of two or more jets: the space
of configurations of `s ≥ 2` distinct points is empty. -/
theorem isEmpty_multijetSpace_of_subsingleton [Subsingleton M] {s : ℕ} (k : Fin (s + 2) → ℕ) :
    IsEmpty (MultijetSpace I I' M N k) :=
  ⟨fun p => absurd (p.2 (Subsingleton.elim ((p.1 0).ends.1) ((p.1 1).ends.1)))
    (by simp)⟩

/-- Pigeonhole: on a manifold with fewer than `s` points there are no multijets of `s` jets,
because all the `s` source points are distinct, not only neighbouring ones. -/
theorem isEmpty_multijetSpace_of_card_lt [Finite M] {s : ℕ} (k : Fin s → ℕ)
    (h : Nat.card M < s) : IsEmpty (MultijetSpace I I' M N k) :=
  ⟨fun p => absurd (Nat.card_le_card_of_injective _ p.2) (by simpa using h)⟩

/-- With one jet the multijet space is the jet space. -/
theorem bijective_multijetSpace_one (k : Fin 1 → ℕ) :
    Function.Bijective fun p : MultijetSpace I I' M N k => p.1 0 :=
  ⟨fun p q h => Subtype.ext (funext fun i => by rw [Subsingleton.elim i 0]; exact h),
    fun j => ⟨⟨fun i => by rw [Subsingleton.elim i 0]; exact j,
      Function.injective_of_subsingleton _⟩, rfl⟩⟩

end Space

/-! ### The charts -/

section ChartChange

open Filter IsManifold
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H') {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- The preferred charts in `AgreeToOrder` are a harmless choice on smooth manifolds: two smooth
maps agree to order `k` at `x` exactly when they take the same value there and have the same
derivatives of order at most `k` at `x` when written in any charts `e`, `e'` of the maximal
atlases around `x` and around the common value. -/
theorem agreeToOrder_iff_of_mem_maximalAtlas [IsManifold I ∞ M] [IsManifold I' ∞ N] (k : ℕ)
    (f g : C^∞⟮I, M; I', N⟯) {x : M} {e : OpenPartialHomeomorph M H}
    {e' : OpenPartialHomeomorph N H'} (he : e ∈ maximalAtlas I ∞ M)
    (he' : e' ∈ maximalAtlas I' ∞ N) (hx : x ∈ e.source) (hy : f x ∈ e'.source) :
    AgreeToOrder I I' k x f g ↔ f x = g x ∧ ∀ m ≤ k,
      iteratedFDerivWithin ℝ m (e'.extend I' ∘ f ∘ (e.extend I).symm) (range I) (e.extend I x) =
        iteratedFDerivWithin ℝ m (e'.extend I' ∘ g ∘ (e.extend I).symm) (range I)
          (e.extend I x) :=
  JetSpace.agreeToOrder_iff_of_mem_maximalAtlas I I' k f g he he' hx hy

/-- The jet of a smooth map of smooth manifolds does not depend on the charts: `j^k f (x)` and
`j^k g (x)` are equal exactly when `f x = g x` and the derivatives of order at most `k` of `f`
and `g` at `x` agree in any charts of the maximal atlases around `x` and `f x`. -/
theorem jet_eq_jet_iff_of_mem_maximalAtlas [IsManifold I ∞ M] [IsManifold I' ∞ N] (k : ℕ)
    (f g : C^∞⟮I, M; I', N⟯) {x : M} {e : OpenPartialHomeomorph M H}
    {e' : OpenPartialHomeomorph N H'} (he : e ∈ maximalAtlas I ∞ M)
    (he' : e' ∈ maximalAtlas I' ∞ N) (hx : x ∈ e.source) (hy : f x ∈ e'.source) :
    jet I I' k f x = jet I I' k g x ↔ f x = g x ∧ ∀ m ≤ k,
      iteratedFDerivWithin ℝ m (e'.extend I' ∘ f ∘ (e.extend I).symm) (range I) (e.extend I x) =
        iteratedFDerivWithin ℝ m (e'.extend I' ∘ g ∘ (e.extend I).symm) (range I)
          (e.extend I x) :=
  JetSpace.jet_eq_jet_iff_of_mem_maximalAtlas I I' k f g he he' hx hy

/-- The multijet of a smooth map of smooth manifolds does not depend on the charts: the
multijets of `f` and `g` over a configuration `x₁, …, x_s` are equal exactly when, for every `i`,
`f x_i = g x_i` and the derivatives of order at most `k_i` of `f` and `g` at `x_i` agree in any
charts of the maximal atlases around `x_i` and `f x_i`, chosen freely for each `i`. -/
theorem multijet_eq_multijet_iff_of_mem_maximalAtlas [IsManifold I ∞ M] [IsManifold I' ∞ N]
    {s : ℕ} (k : Fin s → ℕ) (f g : C^∞⟮I, M; I', N⟯) (x : Fin s ↪ M)
    {e : Fin s → OpenPartialHomeomorph M H} {e' : Fin s → OpenPartialHomeomorph N H'}
    (he : ∀ i, e i ∈ maximalAtlas I ∞ M) (he' : ∀ i, e' i ∈ maximalAtlas I' ∞ N)
    (hx : ∀ i, x i ∈ (e i).source) (hy : ∀ i, f (x i) ∈ (e' i).source) :
    multijet I I' k f x = multijet I I' k g x ↔ ∀ i, f (x i) = g (x i) ∧ ∀ m ≤ k i,
      iteratedFDerivWithin ℝ m ((e' i).extend I' ∘ f ∘ ((e i).extend I).symm) (range I)
          ((e i).extend I (x i)) =
        iteratedFDerivWithin ℝ m ((e' i).extend I' ∘ g ∘ ((e i).extend I).symm) (range I)
          ((e i).extend I (x i)) :=
  (multijet_eq_multijet_iff I I' k f g x x).trans <| (and_iff_right rfl).trans <|
    forall_congr' fun i =>
      agreeToOrder_iff_of_mem_maximalAtlas I I' (k i) f g (he i) (he' i) (hx i) (hy i)

end ChartChange

/-! ### First order -/

section FirstOrder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H') {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- A `1`-jet is a value and a differential: two smooth maps have the same `1`-jet at `x` exactly
when they take the same value at `x` and have the same differential `mfderiv` there. -/
theorem jet_one_eq_iff_mfderiv (f g : C^∞⟮I, M; I', N⟯) (x : M) :
    jet I I' 1 f x = jet I I' 1 g x ↔
      f x = g x ∧ (mfderiv I I' f x : E →L[ℝ] E') = (mfderiv I I' g x : E →L[ℝ] E') := by
  have hf : MDifferentiableAt I I' f x := (f.contMDiff x).mdifferentiableAt (by simp)
  have hg : MDifferentiableAt I I' g x := (g.contMDiff x).mdifferentiableAt (by simp)
  have hu : UniqueDiffWithinAt ℝ (range I) (extChartAt I x x) :=
    I.uniqueDiffOn _ (mem_range_self _)
  rw [jet_eq_jet_iff, hf.mfderiv, hg.mfderiv]
  simp only [true_and]
  refine and_congr_right fun h0 => ?_
  constructor
  · intro h
    ext v
    have h1 := congrArg (fun φ => φ fun _ => v) (h 1 le_rfl)
    simpa only [iteratedFDerivWithin_one_apply hu] using h1
  · intro h m hm
    interval_cases m
    · ext v
      simp only [iteratedFDerivWithin_zero_apply, writtenInExtChartAt, Function.comp_apply,
        (extChartAt I x).left_inv (mem_extChartAt_source x), h0]
    · ext v
      rw [iteratedFDerivWithin_one_apply hu, iteratedFDerivWithin_one_apply hu, h]

end FirstOrder

/-! ### Between normed spaces -/

section VectorSpace

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E']

/-- Between normed spaces, with their one chart, two maps agree to order `k` at `x` exactly when
their iterated derivatives of order at most `k` agree at `x`. -/
theorem agreeToOrder_vectorSpace_iff (k : ℕ) (x : E) (f g : E → E') :
    AgreeToOrder 𝓘(ℝ, E) 𝓘(ℝ, E') k x f g ↔
      ∀ m ≤ k, iteratedFDeriv ℝ m f x = iteratedFDeriv ℝ m g x := by
  have key : ∀ (h : E → E') (m : ℕ), iteratedFDerivWithin ℝ m
      (writtenInExtChartAt 𝓘(ℝ, E) 𝓘(ℝ, E') x h) (range 𝓘(ℝ, E)) (extChartAt 𝓘(ℝ, E) x x) =
      iteratedFDeriv ℝ m h x := by
    intro h m
    rw [writtenInExtChartAt_model_space, ModelWithCorners.range_eq_univ, iteratedFDerivWithin_univ]
    rfl
  constructor
  · rintro ⟨_, h⟩ m hm
    have := h m hm
    rwa [key, key] at this
  · intro h
    refine ⟨?_, fun m hm => by rw [key, key]; exact h m hm⟩
    have h0 := congrArg (fun φ => φ 0) (h 0 (Nat.zero_le _))
    simpa only [iteratedFDeriv_zero_apply] using h0

/-- The jets of two smooth maps of normed spaces at one point are equal exactly when the iterated
derivatives up to the order of the jet agree there: the jet is the Taylor polynomial. -/
theorem jet_vectorSpace_eq_iff (k : ℕ) (f g : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, E'), E'⟯) (x : E) :
    jet 𝓘(ℝ, E) 𝓘(ℝ, E') k f x = jet 𝓘(ℝ, E) 𝓘(ℝ, E') k g x ↔
      ∀ m ≤ k, iteratedFDeriv ℝ m f x = iteratedFDeriv ℝ m g x := by
  rw [jet_eq_jet_iff, agreeToOrder_vectorSpace_iff]
  simp

/-- The fold `(x, y) ↦ (x², y)` of the plane, as a smooth map. -/
def foldMap : C^∞⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; 𝓘(ℝ, ℝ × ℝ), ℝ × ℝ⟯ :=
  ⟨fun p => (p.1 ^ 2, p.2),
    (by fun_prop : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1 ^ 2, p.2)).contMDiff⟩

/-- The linear map `(x, y) ↦ (0, y)` of the plane, the differential of the fold at the origin. -/
def foldLinear : C^∞⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; 𝓘(ℝ, ℝ × ℝ), ℝ × ℝ⟯ :=
  ⟨fun p => (0, p.2), (by fun_prop : ContDiff ℝ ∞ fun p : ℝ × ℝ => ((0 : ℝ), p.2)).contMDiff⟩

/-- The derivative of `(x, y) ↦ (0, y)`. -/
theorem hasFDerivAt_foldLinear (p : ℝ × ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ => ((0 : ℝ), p.2))
      ((0 : ℝ × ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
  (hasFDerivAt_const (0 : ℝ) p).prodMk hasFDerivAt_snd

/-- A map of a surface to the plane. At the origin, a point of its fold line, the fold
`(x, y) ↦ (x², y)` has the `1`-jet of the linear map `(x, y) ↦ (0, y)`: the same value and the
same differential. -/
theorem jet_one_fold_eq :
    jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) 1 foldMap 0 =
      jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) 1 foldLinear 0 := by
  rw [jet_one_eq_iff_mfderiv]
  refine ⟨by simp [foldMap, foldLinear], ?_⟩
  rw [mfderiv_eq_fderiv, mfderiv_eq_fderiv]
  change fderiv ℝ (fun p : ℝ × ℝ => (p.1 ^ 2, p.2)) 0 = fderiv ℝ (fun p : ℝ × ℝ => ((0 : ℝ), p.2)) 0
  rw [(GraphicSanity.hasFDerivAt_fold 0).fderiv, (hasFDerivAt_foldLinear 0).fderiv]
  ext <;> simp

/-- The `2`-jet of the fold at the origin is not that of its differential: the second derivative
of the fold in the direction of the kernel is `(2, 0)`, that of a linear map is zero. -/
theorem jet_two_fold_ne :
    jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) 2 foldMap 0 ≠
      jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) 2 foldLinear 0 := by
  rw [Ne, jet_vectorSpace_eq_iff]
  intro h
  have h2 := congrArg (fun φ => φ ![((1 : ℝ), (0 : ℝ)), ((1 : ℝ), (0 : ℝ))]) (h 2 le_rfl)
  simp only [iteratedFDeriv_two_apply] at h2
  have hF : fderiv ℝ (foldMap : ℝ × ℝ → ℝ × ℝ) = fun p : ℝ × ℝ =>
      p.1 • (((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (0 : ℝ × ℝ →L[ℝ] ℝ)) +
        (0 : ℝ × ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ) := by
    funext p
    change fderiv ℝ (fun p : ℝ × ℝ => (p.1 ^ 2, p.2)) p = _
    rw [(GraphicSanity.hasFDerivAt_fold p).fderiv]
    ext <;> simp
    ring
  have hL : fderiv ℝ (foldLinear : ℝ × ℝ → ℝ × ℝ) = fun _ : ℝ × ℝ =>
      (0 : ℝ × ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ) := by
    funext p
    change fderiv ℝ (fun p : ℝ × ℝ => ((0 : ℝ), p.2)) p = _
    exact (hasFDerivAt_foldLinear p).fderiv
  rw [hF, hL, ((hasFDerivAt_fst (𝕜 := ℝ) (p := (0 : ℝ × ℝ))).smul_const
    (((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (0 : ℝ × ℝ →L[ℝ] ℝ))).add_const _ |>.fderiv,
    (hasFDerivAt_const _ _).fderiv] at h2
  simp at h2

end VectorSpace

/-! ### On the line -/

/-- On the line, with its one chart, two functions agree to order `k` at `x` exactly when their
derivatives of order at most `k` agree at `x`. -/
theorem agreeToOrder_line_iff (k : ℕ) (x : ℝ) (f g : ℝ → ℝ) :
    AgreeToOrder 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) k x f g ↔ ∀ m ≤ k, iteratedDeriv m f x = iteratedDeriv m g x := by
  have key : ∀ (h : ℝ → ℝ) (m : ℕ), iteratedFDerivWithin ℝ m
      (writtenInExtChartAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) x h) (range 𝓘(ℝ, ℝ)) (extChartAt 𝓘(ℝ, ℝ) x x) =
      iteratedFDeriv ℝ m h x := by
    intro h m
    rw [writtenInExtChartAt_model_space, ModelWithCorners.range_eq_univ, iteratedFDerivWithin_univ]
    rfl
  constructor
  · rintro ⟨h0, h⟩ m hm
    have := h m hm
    rw [key, key] at this
    rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv, this]
  · intro h
    refine ⟨by simpa using h 0 (Nat.zero_le _), fun m hm => ?_⟩
    rw [key, key]
    refine ContinuousMultilinearMap.ext fun v => ?_
    rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod,
      iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod,
      h m hm]

/-- The smooth map `x ↦ x ^ n` of the line. -/
def powMap (n : ℕ) : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯ :=
  ⟨fun x => x ^ n, (contDiff_id.pow n).contMDiff⟩

/-- The constant smooth map of the line with value `c`. -/
def constMap (c : ℝ) : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯ :=
  ⟨fun _ => c, contMDiff_const⟩

/-- The jets of two maps of the line at one point are equal exactly when the derivatives up to
the order of the jet agree there. -/
theorem jet_line_eq_iff (k : ℕ) (f g : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯) (x : ℝ) :
    jet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) k f x = jet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) k g x ↔
      ∀ m ≤ k, iteratedDeriv m f x = iteratedDeriv m g x := by
  rw [jet_eq_jet_iff, agreeToOrder_line_iff]
  simp

/-- At the origin `x ↦ x²` has the `1`-jet of the zero map: value `0` and derivative `0`. -/
theorem jet_one_sq_eq :
    jet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 (powMap 2) 0 = jet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 (constMap 0) 0 := by
  rw [jet_line_eq_iff]
  intro m hm
  interval_cases m
  · simp [powMap, constMap]
  · simp [powMap, constMap]

/-- At the origin the `2`-jet of `x ↦ x²` is not that of the zero map: the second derivative is
`2`. -/
theorem jet_two_sq_ne :
    jet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 2 (powMap 2) 0 ≠ jet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 2 (constMap 0) 0 := by
  rw [Ne, jet_line_eq_iff]
  intro h
  have h2 := h 2 le_rfl
  simp [powMap, constMap] at h2

/-- Jets at different points are different, whatever the maps. -/
theorem jet_ne_of_ne (k : ℕ) (f g : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯) {x y : ℝ} (h : x ≠ y) :
    jet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) k f x ≠ jet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) k g y :=
  fun e => h ((jet_eq_jet_iff _ _ k f g x y).1 e).1

/-- The configuration `(0, 1)` of two distinct points of the line. -/
def zeroOne : Fin 2 ↪ ℝ := ⟨![0, 1], by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all⟩

theorem zeroOne_zero : zeroOne 0 = 0 := rfl

theorem zeroOne_one : zeroOne 1 = 1 := rfl

/-- The source's example `s = 2`, target `ℝ`: the double multijets of `x²` and `x³` at `(0, 1)`.
With orders `(1, 0)` they are equal: at `0` both maps have value `0` and derivative `0`, at `1`
both have value `1`. -/
theorem multijet_one_zero_eq :
    multijet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ![1, 0] (powMap 2) zeroOne =
      multijet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ![1, 0] (powMap 3) zeroOne := by
  rw [multijet_eq_multijet_iff]
  refine ⟨rfl, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
  · rw [agreeToOrder_line_iff, zeroOne_zero]
    intro m hm
    have hm' : m ≤ 1 := hm
    interval_cases m
    · simp [powMap]
    · simp [powMap]
  · rw [agreeToOrder_line_iff, zeroOne_one]
    intro m hm
    have hm' : m ≤ 0 := hm
    interval_cases m
    simp [powMap]

/-- With orders `(1, 1)`, the source's example, the double multijets of `x²` and `x³` at `(0, 1)`
differ: the derivatives at `1` are `2` and `3`. -/
theorem multijet_one_one_ne :
    multijet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ![1, 1] (powMap 2) zeroOne ≠
      multijet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ![1, 1] (powMap 3) zeroOne := by
  rw [Ne, multijet_eq_multijet_iff]
  rintro ⟨-, h⟩
  have h1 := (agreeToOrder_line_iff _ _ _ _).1 (h 1) 1 le_rfl
  rw [zeroOne_one] at h1
  simp [powMap] at h1

/-- The multijet of a constant map lies in the coincidence locus. -/
theorem multijet_const_mem_coincidenceLocus (c : ℝ) :
    multijet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ![1, 1] (constMap c) zeroOne ∈
      MultijetSpace.coincidenceLocus 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ ![1, 1] :=
  fun _ _ => rfl

/-- The multijet of `x ↦ x` at `(0, 1)` is not in the coincidence locus: the values are `0`, `1`;
that of `x ↦ x²` at `(-1, 1)` would be. -/
theorem multijet_id_notMem_coincidenceLocus :
    multijet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ![1, 1] (powMap 1) zeroOne ∉
      MultijetSpace.coincidenceLocus 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ ![1, 1] := by
  rw [multijet_mem_coincidenceLocus_iff]
  intro h
  have := h 0 1
  rw [zeroOne_zero, zeroOne_one] at this
  simp [powMap] at this

/-- The `1`-jets of `x ↦ x` at the points `0, 1, 0` of the line do not form a multijet: the first
and the last source point coincide, although neighbouring ones are distinct. -/
theorem not_exists_multijetSpace_zero_one_zero :
    ¬ ∃ p : MultijetSpace 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ ![1, 1, 1],
      ∀ i, (p.1 i).ends.1 = (![0, 1, 0] : Fin 3 → ℝ) i := by
  rintro ⟨p, hp⟩
  have h : (p.1 0).ends.1 = (p.1 2).ends.1 := by rw [hp 0, hp 2]; rfl
  exact absurd (p.2 h) (by decide)

end Manifold.MultijetSanity

/-!
# Tests for the structure of `Manifold.JetSpace` and of `Manifold.MultijetSpace`

The jet space `J^k(M, N)` is a topological space, and so is the multijet space. For manifolds
without boundary, `M` Hausdorff of finite dimension, the jet space is a smooth manifold
(`Manifold.JetSpace.instChartedSpace`, `Manifold.JetSpace.instIsManifold`), and so is the
multijet space (`Manifold.MultijetSpace.instChartedSpace`, `Manifold.MultijetSpace.instIsManifold`).

* `jetCoord_apply`, `mem_chartSet_iff`, `instTopologicalSpace_eq_generateFrom`: the coordinates
  of a jet in charts, the basic sets and the topology, written out.
* `jetCoord_eq_of_jet_eq`, `jet_mem_chartSet_iff`: on smooth manifolds the coordinates of a jet
  in charts of the maximal atlases do not depend on the map that represents it.
* `continuous_ends`, `continuous_jet`: the projection to `M × N` by source and target is
  continuous, and the jets `j^k f` of a smooth map form a continuous section over `M`.
* `jet_eq_of_eventuallyEq`: a jet only depends on the germ of the map at the point.
* `isHomeomorph_ends_zero`: the jets of order `0` form the space `M × N`.
* The charts (`isOpen_iff_exists_chartSet`): over the domains of any pair of charts of the
  maximal atlases the topology is the topology of the coordinates in that one pair.
* The smooth structure (`isManifold_jetSpace`, `chart_source`, `chart_jet`, `chart_target`,
  `chart_mem_maximalAtlas_jetSpace`): the jet space of two manifolds without boundary is a
  smooth manifold; a chart of `M` and a chart of `N` give a chart of it, which takes a jet over
  their domains to the point and the derivatives of order `0, …, k`, read in the two charts, onto
  an open set of the model with no condition on the derivatives of order `1, …, k`.
* The bundle (`ends_chart_symm`, `contMDiff_ends`, `surjective_mfderiv_ends`, `contMDiff_jet`,
  `exists_jetCoord_eq`): the projection to `M × N` is smooth, in the charts it is the linear
  projection to the point and the term of order `0`, and it is a submersion; the jets `j^k f` of
  a smooth map form a smooth section over `M`; every family of symmetric multilinear maps is the
  family of derivatives, in charts, of a smooth map `M → N` at a given point.
* The dimension (`jetSpace_line_dimension`, `jetSpace_one_dimension`,
  `jetSpace_one_plane_dimension`): `J^k(ℝ, ℝ)` has dimension `k + 2`, so that the source's
  example `J^1(ℝ, ℝ)` has dimension `3`; `J^1(M, N)` has dimension `m + n + m n`, which is `8`
  for maps of the plane to the plane.
* The smooth structure of the multijet space (`isManifold_multijetSpace`,
  `contMDiff_multijetSpace_val`, `contMDiff_multijetSpace_jet`, `contMDiff_multijetSpace_ends`,
  `contMDiff_multijetSpace_target`, `surjective_mfderiv_multijetSpace_target`,
  `multijetSpace_one_one_target_submersion`, `multijetSpace_one_plane_dimension`): the multijet
  space of two manifolds without boundary is a smooth manifold, an open submanifold of the
  product of the jet spaces; its projections to `M` and to `N` are smooth; for maps to a normed
  space the map `β` to the tuples of target points is a smooth submersion, as in the source's
  example `J^{(1,1)}(X, ℝ)`; for a surface and maps to the plane `J^{(1,1)}` has dimension `16`
  and `J^{(1,1,1)}` dimension `24`.
* The multijet section (`contMDiff_multijet`): the multijet `j^k f` of a smooth map is a smooth
  section of the multijet space over the open set `M^(s)` of `M^s`.
* Jets of order `2` of maps of the plane (`symTwoPlaneEval_bijective`,
  `finrank_symMultilinear_two_plane`, `jetSpace_two_plane_dimension`,
  `multijetSpace_two_plane_dimension`): a symmetric bilinear map of the plane is given by three
  values, `J^2` of maps of the plane to the plane has dimension `14`, and the source's multijet
  spaces `J^{(1,2)}` and `J^{(2,2)}` of a surface and maps to the plane have dimensions `22` and
  `28`.
* Between normed spaces (`isHomeomorph_jetOneData`, `exists_homeomorph_jet_one_line`): a `1`-jet
  is a point, a value and a derivative, and `J^1(E, E')` is the space `E × E' × Hom(E, E')`; the
  source's example `J^1(ℝ, ℝ)` is the space `ℝ³` of the triples `(x, f x, f' x)`.
  The projection of `J^1(E, E')` to `E × E'` is open (`isOpenMap_ends_one`).
* The multijet space (`continuous_multijetSpace_source`, `continuous_multijetSpace_target`,
  `isOpenEmbedding_multijetSpace_val`, `continuous_multijet`): its projections to the tuples of
  source points and of target points are continuous; over a Hausdorff manifold it is an open
  subspace of the product of the jet spaces; the multijet of a smooth map is a continuous
  section over the tuples of pairwise distinct points.
* Multijets of maps of normed spaces (`isOpenEmbedding_multijetOneData`,
  `isOpenMap_multijetSpace_target_one`, `multijetSpace_target_one_one`): for orders `(1, …, 1)`
  the multijet space is an open subspace of a product of spaces `E × E' × Hom(E, E')`, and the
  map `β` to the target points is open; in the source's example `J^{(1,1)}(X, ℝ)` it is a
  continuous open surjection to `ℝ × ℝ`.
* Jets of germs (`exists_contMDiffMap_eventuallyEq`, `existsUnique_jet_of_germ`): a germ of a
  smooth map into a normed space has one `k`-jet, that of any smooth map on the whole manifold
  with this germ.
* The multijet bundle of maps of normed spaces (`range_multijetOneData`,
  `multijetSpace_ends_one_eq_linear`): for orders `(1, …, 1)` the multijets are the tuples of
  points, values and derivatives with pairwise distinct points, a trivial bundle over these
  tuples of points, and the projection to the source points and the map `β` are restrictions of
  surjective linear maps.
* The coincidence locus is closed (`isClosed_coincidenceLocus`), and it is a submanifold of the
  multijet space (`coincidenceLocus_eq_linear_in_chart`): in the preferred chart at any of its
  points it is the linear subspace of the model on which the terms of order `0` coincide.
* The source's values for a surface and maps to the plane, over a chart
  (`range_multijetSpace_source_one`, `multijetSpace_base_two_plane`,
  `multijetSpace_base_three_plane`, `mem_coincidenceLocus_one_iff`, `finrank_range_eq_one_iff`,
  `mem_coincidenceLocus_and_rank_one_iff`, `tripleFoldEquations_independent`): the multijet
  space lies over the tuples of distinct points, open in a space of dimension `4` for two
  points and `6` for three; the coincidence locus is cut out by the diagonal of `(ℝ²)³`, of
  codimension `4`; the jets of rank one are cut out by the determinant; and at every multijet
  of the triple coincidence of folds the seven equations are independent, their derivative
  being onto a space of dimension `7 = 4 + 1 + 1 + 1`.
-/

namespace Manifold.JetBundleSanity

open Set Filter IsManifold Manifold.MultijetSanity
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H') {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

omit [ChartedSpace H M] [ChartedSpace H' N] in
/-- The coordinates of the jet of `f` at `x` in charts `e`, `e'`, written out: the point `e x`,
and in order `m ≤ k` the derivative of order `m` of `f` read in the two charts; `0` above `k`. -/
theorem jetCoord_apply (e : OpenPartialHomeomorph M H) (e' : OpenPartialHomeomorph N H') (k : ℕ)
    (f : M → N) (x : M) :
    jetCoord I I' e e' k f x = (e.extend I x, fun m => if m ≤ k then
      iteratedFDerivWithin ℝ m (e'.extend I' ∘ f ∘ (e.extend I).symm) (range I) (e.extend I x)
      else 0) :=
  rfl

/-- The basic sets of the topology, written out: the jets `j^k f (x)` with `x` in the domain of
`e`, `f x` in the domain of `e'` and coordinates in `W`. -/
theorem mem_chartSet_iff (k : ℕ) (e : OpenPartialHomeomorph M H)
    (e' : OpenPartialHomeomorph N H') (W : Set (E × ∀ m : ℕ, E [×m]→L[ℝ] E'))
    (σ : JetSpace I I' M N k) :
    σ ∈ JetSpace.chartSet I I' k e e' W ↔ ∃ (f : C^∞⟮I, M; I', N⟯) (x : M),
      jet I I' k f x = σ ∧ x ∈ e.source ∧ f x ∈ e'.source ∧ jetCoord I I' e e' k f x ∈ W :=
  Iff.rfl

/-- The topology of the jet space, written out: it is generated by the basic sets given by the
charts of the maximal atlases of `M` and `N` and the open sets of coordinates. -/
theorem instTopologicalSpace_eq_generateFrom (k : ℕ) :
    (JetSpace.instTopologicalSpace I I' k : TopologicalSpace (JetSpace I I' M N k)) =
      TopologicalSpace.generateFrom {S | ∃ e ∈ maximalAtlas I ∞ M, ∃ e' ∈ maximalAtlas I' ∞ N,
        ∃ W, IsOpen W ∧ S = JetSpace.chartSet I I' k e e' W} :=
  rfl

/-- The coordinates of a jet of smooth manifolds in charts of the maximal atlases do not depend on
the smooth map that represents it. -/
theorem jetCoord_eq_of_jet_eq [IsManifold I ∞ M] [IsManifold I' ∞ N] {k : ℕ}
    {f g : C^∞⟮I, M; I', N⟯} {x : M} {e : OpenPartialHomeomorph M H}
    {e' : OpenPartialHomeomorph N H'} (he : e ∈ maximalAtlas I ∞ M)
    (he' : e' ∈ maximalAtlas I' ∞ N) (hx : x ∈ e.source) (hy : f x ∈ e'.source)
    (h : jet I I' k f x = jet I I' k g x) :
    jetCoord I I' e e' k f x = jetCoord I I' e e' k g x :=
  JetSpace.jetCoord_eq_of_jet_eq I I' he he' hx hy h

/-- On smooth manifolds the jet of `f` at `x` lies in a basic set of the topology, given by charts
`e`, `e'` of the maximal atlases and a set `W` of coordinates, exactly when `x` and `f x` lie in
the domains of the charts and the coordinates of `f` at `x` lie in `W`. -/
theorem jet_mem_chartSet_iff [IsManifold I ∞ M] [IsManifold I' ∞ N] (k : ℕ)
    (f : C^∞⟮I, M; I', N⟯) (x : M) {e : OpenPartialHomeomorph M H}
    {e' : OpenPartialHomeomorph N H'} (he : e ∈ maximalAtlas I ∞ M)
    (he' : e' ∈ maximalAtlas I' ∞ N) (W : Set (E × ∀ m : ℕ, E [×m]→L[ℝ] E')) :
    jet I I' k f x ∈ JetSpace.chartSet I I' k e e' W ↔
      x ∈ e.source ∧ f x ∈ e'.source ∧ jetCoord I I' e e' k f x ∈ W :=
  JetSpace.jet_mem_chartSet_iff I I' k f x he he' W

/-- The sets of jets whose coordinates in charts of the maximal atlases lie in an open set are
open. -/
theorem isOpen_chartSet (k : ℕ) {e : OpenPartialHomeomorph M H}
    {e' : OpenPartialHomeomorph N H'} (he : e ∈ maximalAtlas I ∞ M)
    (he' : e' ∈ maximalAtlas I' ∞ N) {W : Set (E × ∀ m : ℕ, E [×m]→L[ℝ] E')} (hW : IsOpen W) :
    IsOpen (JetSpace.chartSet I I' k e e' W) :=
  JetSpace.isOpen_chartSet I I' k he he' hW

/-- The coordinates of the jets of a smooth map, in charts of the maximal atlases, depend
continuously on the point. -/
theorem continuousAt_jetCoord [IsManifold I ∞ M] [IsManifold I' ∞ N] (k : ℕ)
    (f : C^∞⟮I, M; I', N⟯) {e : OpenPartialHomeomorph M H} {e' : OpenPartialHomeomorph N H'}
    (he : e ∈ maximalAtlas I ∞ M) (he' : e' ∈ maximalAtlas I' ∞ N) {x : M} (hx : x ∈ e.source)
    (hy : f x ∈ e'.source) : ContinuousAt (jetCoord I I' e e' k f) x :=
  JetSpace.continuousAt_jetCoord I I' k f he he' hx hy

/-- The jet prolongation `j^k f : M → J^k(M, N)` of a smooth map of smooth manifolds is
continuous. -/
theorem continuous_jet [IsManifold I ∞ M] [IsManifold I' ∞ N] (k : ℕ) (f : C^∞⟮I, M; I', N⟯) :
    Continuous (jet I I' k f) := by
  refine continuous_generateFrom_iff.2 ?_
  rintro S ⟨e, he, e', he', W, hW, rfl⟩
  refine isOpen_iff_mem_nhds.2 fun x hx => ?_
  obtain ⟨hxe, hye, hxW⟩ := (jet_mem_chartSet_iff I I' k f x he he' W).1 hx
  have h1 : ∀ᶠ y in 𝓝 x, y ∈ e.source := e.open_source.mem_nhds hxe
  have h2 : ∀ᶠ y in 𝓝 x, f y ∈ e'.source :=
    f.contMDiff.continuous.continuousAt.preimage_mem_nhds (e'.open_source.mem_nhds hye)
  have h3 : ∀ᶠ y in 𝓝 x, jetCoord I I' e e' k f y ∈ W :=
    (continuousAt_jetCoord I I' k f he he' hxe hye).preimage_mem_nhds (hW.mem_nhds hxW)
  filter_upwards [h1, h2, h3] with y hy1 hy2 hy3
  exact (jet_mem_chartSet_iff I I' k f y he he' W).2 ⟨hy1, hy2, hy3⟩

/-- The projection of the jet space to `M × N`, by the source and the target of a jet, is
continuous. -/
theorem continuous_ends [IsManifold I ∞ M] [IsManifold I' ∞ N] (k : ℕ) :
    Continuous (JetSpace.ends I I' : JetSpace I I' M N k → M × N) :=
  JetSpace.continuous_ends I I' k

/-- The jet of a smooth map at a point only depends on the germ of the map there: two smooth
maps that agree near `x` have the same `k`-jet at `x`, for every `k`. -/
theorem jet_eq_of_eventuallyEq (k : ℕ) {f g : C^∞⟮I, M; I', N⟯} {x : M}
    (h : (f : M → N) =ᶠ[𝓝 x] g) : jet I I' k f x = jet I I' k g x := by
  have hx : f x = g x := h.self_of_nhds
  refine (jet_eq_jet_iff I I' k f g x x).2 ⟨rfl, hx, fun m _ => ?_⟩
  have hw : writtenInExtChartAt I I' x f =ᶠ[𝓝 (extChartAt I x x)] writtenInExtChartAt I I' x g := by
    have ht : Tendsto (extChartAt I x).symm (𝓝 (extChartAt I x x)) (𝓝 x) := by
      have := continuousAt_extChartAt_symm (I := I) x
      rwa [ContinuousAt, extChartAt_to_inv] at this
    filter_upwards [ht.eventually h] with y hy
    simp only [writtenInExtChartAt, Function.comp_apply, hy, hx]
  exact (hw.filter_mono nhdsWithin_le_nhds).iteratedFDerivWithin_eq hw.self_of_nhds m

/-- Two smooth maps have the same `0`-jet at `x` exactly when they take the same value there. -/
theorem jet_zero_eq_iff (f g : C^∞⟮I, M; I', N⟯) (x : M) :
    jet I I' 0 f x = jet I I' 0 g x ↔ f x = g x := by
  rw [jet_eq_jet_iff]
  refine ⟨fun h => h.2.1, fun h => ⟨rfl, h, fun m hm => ?_⟩⟩
  obtain rfl : m = 0 := Nat.le_zero.1 hm
  ext v
  simp only [iteratedFDerivWithin_zero_apply, writtenInExtChartAt, Function.comp_apply, h,
    (extChartAt I x).left_inv (mem_extChartAt_source x)]

omit [ChartedSpace H M] [ChartedSpace H' N] in
/-- The term of order `0` of the coordinates of a jet is its target point, read in the chart. -/
theorem jetCoord_snd_zero (k : ℕ) (f : M → N) {x : M} {e : OpenPartialHomeomorph M H}
    (e' : OpenPartialHomeomorph N H') (hx : x ∈ e.source) :
    (jetCoord I I' e e' k f x).2 0 =
      (continuousMultilinearCurryFin0 ℝ E E').symm (e'.extend I' (f x)) :=
  JetSpace.jetCoord_snd_zero I I' k f e' hx

omit [ChartedSpace H M] [ChartedSpace H' N] in
/-- The term of order `0` of the coordinates of a jet, evaluated, is its target point read in
the chart. -/
theorem jetCoord_snd_zero_apply (k : ℕ) (f : M → N) {x : M} {e : OpenPartialHomeomorph M H}
    (e' : OpenPartialHomeomorph N H') (hx : x ∈ e.source) :
    (jetCoord I I' e e' k f x).2 0 0 = e'.extend I' (f x) :=
  JetSpace.jetCoord_snd_zero_apply I I' k f e' hx

/-- A jet of order `0` is a point of `M` and a point of `N`: on smooth manifolds the projection
of `J^0(M, N)` to `M × N` is a homeomorphism. -/
theorem isHomeomorph_ends_zero [IsManifold I ∞ M] [IsManifold I' ∞ N] :
    IsHomeomorph (JetSpace.ends I I' : JetSpace I I' M N 0 → M × N) := by
  have hinv : Continuous fun p : M × N => jet I I' 0 (ContMDiffMap.const p.2) p.1 := by
    refine continuous_generateFrom_iff.2 ?_
    rintro S ⟨e, he, e', he', W, hW, rfl⟩
    refine isOpen_iff_mem_nhds.2 fun p hp => ?_
    obtain ⟨hxe, hye, hxW⟩ := (jet_mem_chartSet_iff I I' 0 _ p.1 he he' W).1 hp
    have hye' : p.2 ∈ e'.source := hye
    have hc : ContinuousAt (fun q : M × N =>
        jetCoord I I' e e' 0 (ContMDiffMap.const q.2 : C^∞⟮I, M; I', N⟯) q.1) p := by
      refine ContinuousAt.prodMk ((e.continuousAt_extend hxe).comp continuousAt_fst)
        (continuousAt_pi.2 fun m => ?_)
      by_cases hm : m ≤ 0
      · obtain rfl : m = 0 := Nat.le_zero.1 hm
        have hfun : (fun q : M × N => if 0 ≤ 0 then iteratedFDerivWithin ℝ 0
            (e'.extend I' ∘ (ContMDiffMap.const q.2 : C^∞⟮I, M; I', N⟯) ∘ (e.extend I).symm)
            (range I) (e.extend I q.1) else 0) =
            fun q : M × N => (continuousMultilinearCurryFin0 ℝ E E').symm (e'.extend I' q.2) := by
          funext q
          rw [if_pos le_rfl, iteratedFDerivWithin_zero_eq_comp]
          rfl
        rw [hfun]
        exact (LinearIsometryEquiv.continuous _).continuousAt.comp
          ((e'.continuousAt_extend hye').comp continuousAt_snd)
      · simp only [if_neg hm]
        exact continuousAt_const
    have h1 : ∀ᶠ q in 𝓝 p, q.1 ∈ e.source :=
      continuousAt_fst.preimage_mem_nhds (e.open_source.mem_nhds hxe)
    have h2 : ∀ᶠ q in 𝓝 p, q.2 ∈ e'.source :=
      continuousAt_snd.preimage_mem_nhds (e'.open_source.mem_nhds hye')
    filter_upwards [h1, h2, hc.preimage_mem_nhds (hW.mem_nhds hxW)] with q hq1 hq2 hq3
    exact (jet_mem_chartSet_iff I I' 0 _ q.1 he he' W).2 ⟨hq1, hq2, hq3⟩
  have hleft : ∀ σ : JetSpace I I' M N 0,
      jet I I' 0 (ContMDiffMap.const (JetSpace.ends I I' σ).2) (JetSpace.ends I I' σ).1 = σ := by
    intro σ
    obtain ⟨f, x, rfl⟩ := exists_jet_eq I I' 0 σ
    exact (jet_zero_eq_iff I I' _ f x).2 rfl
  exact (Homeomorph.mk ⟨JetSpace.ends I I', fun p => jet I I' 0 (ContMDiffMap.const p.2) p.1,
    hleft, fun _ => rfl⟩ (continuous_ends I I' 0) hinv).isHomeomorph

/-! ### Change of charts -/

/-- On smooth manifolds the topology of the jet space, over the domains of a pair of charts of
the maximal atlases, is the topology of the coordinates in these charts: a set of jets with
source and target in the two domains is open exactly when it is given by an open condition on
the coordinates. In particular the topology does not depend on the charts used. -/
theorem isOpen_iff_exists_chartSet [IsManifold I ∞ M] [IsManifold I' ∞ N] (k : ℕ)
    {e : OpenPartialHomeomorph M H} {e' : OpenPartialHomeomorph N H'}
    (he : e ∈ maximalAtlas I ∞ M) (he' : e' ∈ maximalAtlas I' ∞ N)
    {S : Set (JetSpace I I' M N k)} (hS : S ⊆ JetSpace.chartSet I I' k e e' univ) :
    IsOpen S ↔ ∃ W, IsOpen W ∧ S = JetSpace.chartSet I I' k e e' W :=
  JetSpace.isOpen_iff_exists_chartSet I I' k he he' hS

/-! ### Jets of maps of normed spaces -/

section VectorSpace

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E']

/-- Between normed spaces, in the identity charts, the coordinates of the jet of `f` at `x` are
the point `x` and the iterated derivatives of `f` at `x` of order at most `k`. -/
theorem jetCoord_refl (k : ℕ) (f : E → E') (x : E) :
    jetCoord 𝓘(ℝ, E) 𝓘(ℝ, E') (OpenPartialHomeomorph.refl E) (OpenPartialHomeomorph.refl E') k
      f x = (x, fun m => if m ≤ k then iteratedFDeriv ℝ m f x else 0) := by
  have h : ((OpenPartialHomeomorph.refl E').extend 𝓘(ℝ, E') ∘ f ∘
      ((OpenPartialHomeomorph.refl E).extend 𝓘(ℝ, E)).symm) = f := by
    funext y
    simp
  simp only [jetCoord, h, ModelWithCorners.range_eq_univ, iteratedFDerivWithin_univ]
  simp

/-- Between normed spaces every jet has source and target in the domains of the identity
charts. -/
theorem chartSet_refl_univ (k : ℕ) :
    JetSpace.chartSet 𝓘(ℝ, E) 𝓘(ℝ, E') k (OpenPartialHomeomorph.refl E)
      (OpenPartialHomeomorph.refl E') univ = univ := by
  refine eq_univ_of_forall fun σ => ?_
  obtain ⟨f, x, rfl⟩ := exists_jet_eq 𝓘(ℝ, E) 𝓘(ℝ, E') k σ
  exact ⟨f, x, rfl, mem_univ _, mem_univ _, mem_univ _⟩

/-- The affine map `z ↦ y + L (z - x)`, as a smooth map. -/
noncomputable def affineMap (x : E) (y : E') (L : E →L[ℝ] E') : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, E'), E'⟯ :=
  ⟨fun z => y + L (z - x), (contDiff_const.add (L.contDiff.comp (contDiff_id.sub
    contDiff_const))).contMDiff⟩

theorem affineMap_apply (x : E) (y : E') (L : E →L[ℝ] E') (z : E) :
    affineMap x y L z = y + L (z - x) := rfl

/-- The derivative of the affine map `z ↦ y + L (z - x)` is `L`. -/
theorem fderiv_affineMap (x : E) (y : E') (L : E →L[ℝ] E') (z : E) :
    fderiv ℝ (affineMap x y L) z = L := by
  have h : HasFDerivAt (fun z : E => y + L (z - x)) L z :=
    (L.hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const x)).const_add y
  exact h.fderiv

/-- A `1`-jet of maps of normed spaces is a point, a value and a derivative: two smooth maps
have the same `1`-jet at `x` exactly when they have the same value and the same derivative
there. -/
theorem jet_one_vectorSpace_eq_iff (f g : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, E'), E'⟯) (x : E) :
    jet 𝓘(ℝ, E) 𝓘(ℝ, E') 1 f x = jet 𝓘(ℝ, E) 𝓘(ℝ, E') 1 g x ↔
      f x = g x ∧ fderiv ℝ f x = fderiv ℝ g x := by
  rw [jet_vectorSpace_eq_iff]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have h0 := congrArg (fun φ => φ 0) (h 0 zero_le_one)
      simpa only [iteratedFDeriv_zero_apply] using h0
    · ext v
      have h1 := congrArg (fun φ => φ fun _ => v) (h 1 le_rfl)
      simpa only [iteratedFDeriv_one_apply] using h1
  · rintro ⟨h0, h1⟩ m hm
    interval_cases m
    · ext v
      simp only [iteratedFDeriv_zero_apply, h0]
    · ext v
      simp only [iteratedFDeriv_one_apply, h1]

/-- The point, the value and the derivative of a `1`-jet of maps of normed spaces. -/
noncomputable def jetOneData : JetSpace 𝓘(ℝ, E) 𝓘(ℝ, E') E E' 1 → E × E' × (E →L[ℝ] E') :=
  Quotient.lift (fun p : E × C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, E'), E'⟯ => (p.1, p.2 p.1, fderiv ℝ p.2 p.1))
    (by
      rintro ⟨x, f⟩ ⟨y, g⟩ h
      obtain ⟨rfl, hfg⟩ : x = y ∧ AgreeToOrder 𝓘(ℝ, E) 𝓘(ℝ, E') 1 x f g := h
      have := (jet_one_vectorSpace_eq_iff f g x).1
        ((jet_eq_jet_iff 𝓘(ℝ, E) 𝓘(ℝ, E') 1 f g x x).2 ⟨rfl, hfg⟩)
      simp only [this.1, this.2])

theorem jetOneData_jet (f : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, E'), E'⟯) (x : E) :
    jetOneData (jet 𝓘(ℝ, E) 𝓘(ℝ, E') 1 f x) = (x, f x, fderiv ℝ f x) := rfl

/-- The coordinates of a `1`-jet of maps of normed spaces, in the identity charts, are those of
the affine map with its point, value and derivative. -/
theorem jetCoord_refl_eq_affineMap (f : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, E'), E'⟯) (x : E) :
    jetCoord 𝓘(ℝ, E) 𝓘(ℝ, E') (OpenPartialHomeomorph.refl E) (OpenPartialHomeomorph.refl E') 1
        f x =
      jetCoord 𝓘(ℝ, E) 𝓘(ℝ, E') (OpenPartialHomeomorph.refl E) (OpenPartialHomeomorph.refl E') 1
        (affineMap x (f x) (fderiv ℝ f x)) x := by
  have hjet : jet 𝓘(ℝ, E) 𝓘(ℝ, E') 1 f x =
      jet 𝓘(ℝ, E) 𝓘(ℝ, E') 1 (affineMap x (f x) (fderiv ℝ f x)) x := by
    rw [jet_one_vectorSpace_eq_iff, fderiv_affineMap, affineMap_apply]
    simp
  exact jetCoord_eq_of_jet_eq 𝓘(ℝ, E) 𝓘(ℝ, E')
    (contDiffGroupoid ∞ 𝓘(ℝ, E)).id_mem_maximalAtlas
    (contDiffGroupoid ∞ 𝓘(ℝ, E')).id_mem_maximalAtlas (mem_univ _) (mem_univ _) hjet

/-- The coordinates, in the identity charts, of the `1`-jet of the affine map with point `x`,
value `y` and derivative `L` depend continuously on `(x, y, L)`. -/
theorem continuous_jetCoord_affineMap :
    Continuous fun p : E × E' × (E →L[ℝ] E') =>
      jetCoord 𝓘(ℝ, E) 𝓘(ℝ, E') (OpenPartialHomeomorph.refl E) (OpenPartialHomeomorph.refl E') 1
        (affineMap p.1 p.2.1 p.2.2) p.1 := by
  simp only [jetCoord_refl]
  refine continuous_fst.prodMk (continuous_pi fun m => ?_)
  rcases m with _ | _ | m
  · have h : (fun p : E × E' × (E →L[ℝ] E') => if 0 ≤ 1 then
        iteratedFDeriv ℝ 0 (affineMap p.1 p.2.1 p.2.2) p.1 else 0) =
        fun p => (continuousMultilinearCurryFin0 ℝ E E').symm p.2.1 := by
      funext p
      ext v
      simp [affineMap_apply]
    rw [h]
    exact (LinearIsometryEquiv.continuous _).comp (continuous_fst.comp continuous_snd)
  · have h : (fun p : E × E' × (E →L[ℝ] E') => if 0 + 1 ≤ 1 then
        iteratedFDeriv ℝ (0 + 1) (affineMap p.1 p.2.1 p.2.2) p.1 else 0) =
        fun p => (continuousMultilinearCurryFin1 ℝ E E').symm p.2.2 := by
      funext p
      ext v
      simp [fderiv_affineMap]
    rw [h]
    exact (LinearIsometryEquiv.continuous _).comp (continuous_snd.comp continuous_snd)
  · have h : ¬ m + 1 + 1 ≤ 1 := by omega
    simp only [if_neg h]
    exact continuous_const

/-- The `1`-jet space of maps of normed spaces is the product `E × E' × Hom(E, E')`: sending a
jet to its point, its value and its derivative is a homeomorphism. -/
theorem isHomeomorph_jetOneData :
    IsHomeomorph (jetOneData : JetSpace 𝓘(ℝ, E) 𝓘(ℝ, E') E E' 1 → E × E' × (E →L[ℝ] E')) := by
  have he : OpenPartialHomeomorph.refl E ∈ maximalAtlas 𝓘(ℝ, E) ∞ E :=
    (contDiffGroupoid ∞ 𝓘(ℝ, E)).id_mem_maximalAtlas
  have he' : OpenPartialHomeomorph.refl E' ∈ maximalAtlas 𝓘(ℝ, E') ∞ E' :=
    (contDiffGroupoid ∞ 𝓘(ℝ, E')).id_mem_maximalAtlas
  have hmem : ∀ (f : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, E'), E'⟯) (x : E)
      (W : Set (E × ∀ m : ℕ, E [×m]→L[ℝ] E')),
      jet 𝓘(ℝ, E) 𝓘(ℝ, E') 1 f x ∈ JetSpace.chartSet 𝓘(ℝ, E) 𝓘(ℝ, E') 1
        (OpenPartialHomeomorph.refl E) (OpenPartialHomeomorph.refl E') W ↔
      jetCoord 𝓘(ℝ, E) 𝓘(ℝ, E') (OpenPartialHomeomorph.refl E) (OpenPartialHomeomorph.refl E') 1
        (affineMap x (f x) (fderiv ℝ f x)) x ∈ W := by
    intro f x W
    rw [jet_mem_chartSet_iff 𝓘(ℝ, E) 𝓘(ℝ, E') 1 f x he he', ← jetCoord_refl_eq_affineMap]
    simp
  -- the affine coordinates `ι` and a continuous retraction `ρ` of them
  set ι : E × E' × (E →L[ℝ] E') → E × ∀ m : ℕ, E [×m]→L[ℝ] E' := fun p =>
    jetCoord 𝓘(ℝ, E) 𝓘(ℝ, E') (OpenPartialHomeomorph.refl E) (OpenPartialHomeomorph.refl E') 1
      (affineMap p.1 p.2.1 p.2.2) p.1 with hι
  have hιc : Continuous ι := continuous_jetCoord_affineMap
  set ρ : (E × ∀ m : ℕ, E [×m]→L[ℝ] E') → E × E' × (E →L[ℝ] E') := fun q =>
    (q.1, q.2 0 0, continuousMultilinearCurryFin1 ℝ E E' (q.2 1)) with hρ
  have hρc : Continuous ρ :=
    continuous_fst.prodMk (((continuous_eval_const (0 : Fin 0 → E)).comp
      ((continuous_apply 0).comp continuous_snd)).prodMk
      ((LinearIsometryEquiv.continuous _).comp ((continuous_apply 1).comp continuous_snd)))
  have hρι : ∀ p, ρ (ι p) = p := by
    rintro ⟨x, y, L⟩
    simp only [hρ, hι, jetCoord_refl]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · simp [affineMap_apply]
    · ext v
      simp [fderiv_affineMap]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- continuity
    refine continuous_def.2 fun O hO => ?_
    have hset : jetOneData ⁻¹' O = JetSpace.chartSet 𝓘(ℝ, E) 𝓘(ℝ, E') 1
        (OpenPartialHomeomorph.refl E) (OpenPartialHomeomorph.refl E') (ρ ⁻¹' O) := by
      ext σ
      obtain ⟨f, x, rfl⟩ := exists_jet_eq 𝓘(ℝ, E) 𝓘(ℝ, E') 1 σ
      rw [hmem f x, mem_preimage, mem_preimage, jetOneData_jet]
      exact (congrArg (· ∈ O) (hρι (x, f x, fderiv ℝ f x))).to_iff.symm
    rw [hset]
    exact isOpen_chartSet 𝓘(ℝ, E) 𝓘(ℝ, E') 1 he he' (hO.preimage hρc)
  · -- openness
    intro S hS
    obtain ⟨W, hW, rfl⟩ := (isOpen_iff_exists_chartSet 𝓘(ℝ, E) 𝓘(ℝ, E') 1 he he'
      (by rw [chartSet_refl_univ]; exact subset_univ _)).1 hS
    have himg : jetOneData '' JetSpace.chartSet 𝓘(ℝ, E) 𝓘(ℝ, E') 1
        (OpenPartialHomeomorph.refl E) (OpenPartialHomeomorph.refl E') W = ι ⁻¹' W := by
      ext ⟨x, y, L⟩
      constructor
      · rintro ⟨σ, hσ, hσeq⟩
        obtain ⟨f, x', rfl⟩ := exists_jet_eq 𝓘(ℝ, E) 𝓘(ℝ, E') 1 σ
        rw [jetOneData_jet] at hσeq
        rw [← hσeq]
        exact (hmem f x' W).1 hσ
      · intro h
        refine ⟨jet 𝓘(ℝ, E) 𝓘(ℝ, E') 1 (affineMap x y L) x, (hmem _ x W).2 ?_, ?_⟩
        · simpa [hι, affineMap_apply, fderiv_affineMap] using h
        · rw [jetOneData_jet]
          simp [affineMap_apply, fderiv_affineMap]
    rw [himg]
    exact hW.preimage hιc
  · -- injectivity
    intro σ τ h
    obtain ⟨f, x, rfl⟩ := exists_jet_eq 𝓘(ℝ, E) 𝓘(ℝ, E') 1 σ
    obtain ⟨g, y, rfl⟩ := exists_jet_eq 𝓘(ℝ, E) 𝓘(ℝ, E') 1 τ
    rw [jetOneData_jet, jetOneData_jet] at h
    obtain ⟨rfl, h'⟩ := Prod.mk.inj h
    obtain ⟨h0, h1⟩ := Prod.mk.inj h'
    exact (jet_one_vectorSpace_eq_iff f g x).2 ⟨h0, h1⟩
  · -- surjectivity
    rintro ⟨x, y, L⟩
    refine ⟨jet 𝓘(ℝ, E) 𝓘(ℝ, E') 1 (affineMap x y L) x, ?_⟩
    rw [jetOneData_jet]
    simp [affineMap_apply, fderiv_affineMap]

/-- The source's example `J^1(ℝ, ℝ)`: it is the space `ℝ³` of the triples `(x, f x, f' x)`. -/
theorem exists_homeomorph_jet_one_line :
    ∃ h : JetSpace 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ 1 ≃ₜ ℝ × ℝ × ℝ,
      ∀ (f : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯) (x : ℝ),
        h (jet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 f x) = (x, f x, deriv f x) := by
  let ev : (ℝ →L[ℝ] ℝ) ≃ₜ ℝ :=
    { toFun := fun L => L 1
      invFun := fun c => c • ContinuousLinearMap.id ℝ ℝ
      left_inv := fun L => by
        ext
        simp
      right_inv := fun c => by simp
      continuous_toFun := continuous_eval_const (1 : ℝ)
      continuous_invFun := continuous_id.smul continuous_const }
  refine ⟨(isHomeomorph_jetOneData (E := ℝ) (E' := ℝ)).homeomorph.trans
    ((Homeomorph.refl ℝ).prodCongr ((Homeomorph.refl ℝ).prodCongr ev)), fun f x => ?_⟩
  rfl

/-- Between normed spaces the projection of the `1`-jet space to the pairs of a source and a
target point is an open map: a neighbourhood of a jet contains jets at all nearby points with
all nearby values. -/
theorem isOpenMap_ends_one :
    IsOpenMap (JetSpace.ends 𝓘(ℝ, E) 𝓘(ℝ, E') : JetSpace 𝓘(ℝ, E) 𝓘(ℝ, E') E E' 1 → E × E') := by
  have h : (JetSpace.ends 𝓘(ℝ, E) 𝓘(ℝ, E') : JetSpace 𝓘(ℝ, E) 𝓘(ℝ, E') E E' 1 → E × E') =
      (fun p : E × E' × (E →L[ℝ] E') => (p.1, p.2.1)) ∘ jetOneData := by
    funext σ
    obtain ⟨f, x, rfl⟩ := exists_jet_eq 𝓘(ℝ, E) 𝓘(ℝ, E') 1 σ
    rfl
  rw [h]
  exact (IsOpenMap.prodMap IsOpenMap.id isOpenMap_fst).comp isHomeomorph_jetOneData.isOpenMap

end VectorSpace

/-! ### The multijet space -/

section Multijet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H') {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- The projection of the multijet space to the tuples of points of `M`, by the source points,
is continuous. -/
theorem continuous_multijetSpace_source [IsManifold I ∞ M] [IsManifold I' ∞ N] {s : ℕ}
    (k : Fin s → ℕ) :
    Continuous fun (p : MultijetSpace I I' M N k) (i : Fin s) => (p.1 i).ends.1 :=
  continuous_pi fun i => continuous_fst.comp
    ((continuous_ends I I' (k i)).comp ((continuous_apply i).comp continuous_subtype_val))

/-- The map `β` of the multijet space to the tuples of points of `N`, by the target points, is
continuous. -/
theorem continuous_multijetSpace_target [IsManifold I ∞ M] [IsManifold I' ∞ N] {s : ℕ}
    (k : Fin s → ℕ) :
    Continuous fun (p : MultijetSpace I I' M N k) (i : Fin s) => (p.1 i).ends.2 :=
  continuous_pi fun i => continuous_snd.comp
    ((continuous_ends I I' (k i)).comp ((continuous_apply i).comp continuous_subtype_val))

/-- Over a Hausdorff manifold `M` the multijet space is an open subspace of the product of the
jet spaces: the pullback of the product along the inclusion of the open set of tuples of
pairwise distinct points. -/
theorem isOpenEmbedding_multijetSpace_val [T2Space M] [IsManifold I ∞ M] [IsManifold I' ∞ N]
    {s : ℕ} (k : Fin s → ℕ) :
    Topology.IsOpenEmbedding
      (Subtype.val : MultijetSpace I I' M N k → ∀ i, JetSpace I I' M N (k i)) := by
  refine IsOpen.isOpenEmbedding_subtypeVal ?_
  have hc : Continuous fun (p : ∀ i, JetSpace I I' M N (k i)) (i : Fin s) => (p i).ends.1 :=
    continuous_pi fun i => continuous_fst.comp
      ((continuous_ends I I' (k i)).comp (continuous_apply i))
  exact (MultijetSpace.isOpen_setOf_injective s).preimage hc

/-- The multijet `j^k f` of a smooth map of smooth manifolds is a continuous section of the
multijet space over the tuples of pairwise distinct points of `M`. -/
theorem continuous_multijet [IsManifold I ∞ M] [IsManifold I' ∞ N] {s : ℕ} (k : Fin s → ℕ)
    (f : C^∞⟮I, M; I', N⟯) :
    Continuous fun x : {x : Fin s → M // Function.Injective x} =>
      multijet I I' k f ⟨x.1, x.2⟩ :=
  Continuous.subtype_mk (continuous_pi fun i =>
    (continuous_jet I I' (k i) f).comp ((continuous_apply i).comp continuous_subtype_val)) _

end Multijet

/-! ### Multijets of maps of normed spaces -/

section MultijetVectorSpace

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E']

/-- The multijet space of orders `(1, …, 1)` of maps of normed spaces is, by the point, the value
and the derivative of each jet, an open subspace of the product of the spaces
`E × E' × Hom(E, E')`. -/
theorem isOpenEmbedding_multijetOneData (s : ℕ) :
    Topology.IsOpenEmbedding fun (p : MultijetSpace 𝓘(ℝ, E) 𝓘(ℝ, E') E E' fun _ : Fin s => 1)
      (i : Fin s) => jetOneData (p.1 i) := by
  have h1 := isOpenEmbedding_multijetSpace_val 𝓘(ℝ, E) 𝓘(ℝ, E') (M := E) (N := E')
    (fun _ : Fin s => 1)
  have h2 : Topology.IsOpenEmbedding
      (fun (q : ∀ _ : Fin s, JetSpace 𝓘(ℝ, E) 𝓘(ℝ, E') E E' 1) (i : Fin s) =>
        jetOneData (q i)) :=
    (Homeomorph.piCongrRight fun _ : Fin s =>
      (isHomeomorph_jetOneData (E := E) (E' := E')).homeomorph).isOpenEmbedding
  exact h2.comp h1

/-- The map `β` of the multijet space of orders `(1, …, 1)` of maps of normed spaces to the
tuples of target points is an open map. -/
theorem isOpenMap_multijetSpace_target_one (s : ℕ) :
    IsOpenMap fun (p : MultijetSpace 𝓘(ℝ, E) 𝓘(ℝ, E') E E' fun _ : Fin s => 1) (i : Fin s) =>
      (p.1 i).ends.2 := by
  have hπ : IsOpenMap fun (q : Fin s → E × E' × (E →L[ℝ] E')) (i : Fin s) => (q i).2.1 := by
    refine IsOpenMap.of_sections fun q => ⟨fun y i => ((q i).1, y i, (q i).2.2), ?_, rfl,
      fun y => rfl⟩
    exact (continuous_pi fun i => (continuous_const.prodMk
      ((continuous_apply i).prodMk continuous_const))).continuousAt
  have h : (fun (p : MultijetSpace 𝓘(ℝ, E) 𝓘(ℝ, E') E E' fun _ : Fin s => 1) (i : Fin s) =>
      (p.1 i).ends.2) = (fun (q : Fin s → E × E' × (E →L[ℝ] E')) (i : Fin s) => (q i).2.1) ∘
      fun p i => jetOneData (p.1 i) := by
    funext p i
    obtain ⟨f, x, hfx⟩ := exists_jet_eq 𝓘(ℝ, E) 𝓘(ℝ, E') 1 (p.1 i)
    simp only [Function.comp_apply, ← hfx]
    rfl
  rw [h]
  exact hπ.comp (isOpenEmbedding_multijetOneData s).isOpenMap

/-- The source's example `J^{(1,1)}(X, ℝ)`, for `X` a normed space with more than one point: the
map `β` to `ℝ × ℝ`, by the two target points, is a continuous open surjection. -/
theorem multijetSpace_target_one_one [Nontrivial E] :
    Continuous (fun (p : MultijetSpace 𝓘(ℝ, E) 𝓘(ℝ, ℝ) E ℝ fun _ : Fin 2 => 1) (i : Fin 2) =>
      (p.1 i).ends.2) ∧
    IsOpenMap (fun (p : MultijetSpace 𝓘(ℝ, E) 𝓘(ℝ, ℝ) E ℝ fun _ : Fin 2 => 1) (i : Fin 2) =>
      (p.1 i).ends.2) ∧
    Function.Surjective (fun (p : MultijetSpace 𝓘(ℝ, E) 𝓘(ℝ, ℝ) E ℝ fun _ : Fin 2 => 1)
      (i : Fin 2) => (p.1 i).ends.2) := by
  refine ⟨continuous_multijetSpace_target 𝓘(ℝ, E) 𝓘(ℝ, ℝ) _, isOpenMap_multijetSpace_target_one 2,
    fun y => ?_⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hinj : Function.Injective (![0, v] : Fin 2 → E) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  refine ⟨⟨fun i => jet 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 (ContMDiffMap.const (y i)) (![0, v] i), hinj⟩, ?_⟩
  funext i
  rfl

end MultijetVectorSpace

/-! ### Jets of germs -/

section Germ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A map into a normed space that is smooth on a neighbourhood of a point `c` of a
finite-dimensional Hausdorff manifold agrees near `c` with a smooth map defined on the whole
manifold. -/
theorem exists_contMDiffMap_eventuallyEq {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]
    (g : M → G) (c : M) {U : Set M} (hU : U ∈ 𝓝 c) (hg : ContMDiffOn I 𝓘(ℝ, G) ∞ g U) :
    ∃ f : C^∞⟮I, M; 𝓘(ℝ, G), G⟯, (f : M → G) =ᶠ[𝓝 c] g := by
  obtain ⟨φ, hφ, -⟩ := (SmoothBumpFunction.nhds_basis_support (I := I)
    (interior_mem_nhds.2 hU)).mem_iff.1 (interior_mem_nhds.2 hU)
  have hsm : ContMDiff I 𝓘(ℝ, G) ∞ fun x => φ x • g x := by
    refine contMDiff_of_tsupport fun x hx => ?_
    have hxU : x ∈ interior U := hφ (tsupport_smul_subset_left φ g hx)
    exact (φ.contMDiff.contMDiffAt.of_le le_rfl).smul
      (hg.contMDiffAt (mem_interior_iff_mem_nhds.1 hxU))
  refine ⟨⟨fun x => φ x • g x, hsm⟩, ?_⟩
  filter_upwards [φ.eventuallyEq_one] with y hy
  change φ y • g y = g y
  rw [hy, Pi.one_apply, one_smul]

/-- Every germ of a smooth map into a normed space has a `k`-jet: among the smooth maps on the
whole manifold there is one with the given germ at `c`, and all of them have one and the same
`k`-jet at `c`. -/
theorem existsUnique_jet_of_germ {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]
    (g : M → G) (c : M) {U : Set M} (hU : U ∈ 𝓝 c) (hg : ContMDiffOn I 𝓘(ℝ, G) ∞ g U) (k : ℕ) :
    ∃! σ : JetSpace I 𝓘(ℝ, G) M G k, ∃ f : C^∞⟮I, M; 𝓘(ℝ, G), G⟯,
      (f : M → G) =ᶠ[𝓝 c] g ∧ jet I 𝓘(ℝ, G) k f c = σ := by
  obtain ⟨f, hf⟩ := exists_contMDiffMap_eventuallyEq I g c hU hg
  refine ⟨jet I 𝓘(ℝ, G) k f c, ⟨f, hf, rfl⟩, ?_⟩
  rintro σ ⟨f', hf', rfl⟩
  exact jet_eq_of_eventuallyEq I 𝓘(ℝ, G) k (hf'.trans hf.symm)

end Germ

/-! ### The multijet bundle of maps of normed spaces -/

section MultijetBundle

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E']

/-- The point and the value of a `1`-jet of maps of normed spaces are its source and target. -/
theorem jetOneData_ends (σ : JetSpace 𝓘(ℝ, E) 𝓘(ℝ, E') E E' 1) :
    ((jetOneData σ).1, (jetOneData σ).2.1) = σ.ends := by
  obtain ⟨f, x, rfl⟩ := exists_jet_eq 𝓘(ℝ, E) 𝓘(ℝ, E') 1 σ
  rfl

/-- The multijet space of orders `(1, …, 1)` of maps of normed spaces is the trivial bundle over
the tuples of pairwise distinct points, with fibre the tuples of values and derivatives: the
points, values and derivatives of the jets of a multijet are exactly the tuples `(xᵢ, yᵢ, Lᵢ)`
whose points `xᵢ` are pairwise distinct. -/
theorem range_multijetOneData (s : ℕ) :
    range (fun (p : MultijetSpace 𝓘(ℝ, E) 𝓘(ℝ, E') E E' fun _ : Fin s => 1) (i : Fin s) =>
      jetOneData (p.1 i)) =
      {q : Fin s → E × E' × (E →L[ℝ] E') | Function.Injective fun i => (q i).1} := by
  ext q
  constructor
  · rintro ⟨p, rfl⟩ i j hij
    refine p.2 ?_
    have hi := jetOneData_ends (p.1 i)
    have hj := jetOneData_ends (p.1 j)
    change (p.1 i).ends.1 = (p.1 j).ends.1
    rw [← hi, ← hj]
    exact hij
  · intro hq
    refine ⟨⟨fun i => jet 𝓘(ℝ, E) 𝓘(ℝ, E') 1 (affineMap (q i).1 (q i).2.1 (q i).2.2) (q i).1,
      hq⟩, ?_⟩
    funext i
    change jetOneData (jet 𝓘(ℝ, E) 𝓘(ℝ, E') 1 (affineMap (q i).1 (q i).2.1 (q i).2.2) (q i).1) =
      q i
    rw [jetOneData_jet]
    simp [affineMap_apply, fderiv_affineMap]

/-- In these coordinates the projection to the source points and the map `β` to the target
points are restrictions of surjective continuous linear maps: the models of submersions. -/
theorem multijetSpace_ends_one_eq_linear (s : ℕ) :
    ∃ (π : (Fin s → E × E' × (E →L[ℝ] E')) →L[ℝ] (Fin s → E))
      (β : (Fin s → E × E' × (E →L[ℝ] E')) →L[ℝ] (Fin s → E')),
      Function.Surjective π ∧ Function.Surjective β ∧
      ∀ p : MultijetSpace 𝓘(ℝ, E) 𝓘(ℝ, E') E E' fun _ : Fin s => 1,
        (fun i => (p.1 i).ends.1) = π (fun i => jetOneData (p.1 i)) ∧
        (fun i => (p.1 i).ends.2) = β (fun i => jetOneData (p.1 i)) := by
  refine ⟨ContinuousLinearMap.pi fun i => (ContinuousLinearMap.fst ℝ E (E' × (E →L[ℝ] E'))).comp
      (ContinuousLinearMap.proj i),
    ContinuousLinearMap.pi fun i => ((ContinuousLinearMap.fst ℝ E' (E →L[ℝ] E')).comp
      (ContinuousLinearMap.snd ℝ E (E' × (E →L[ℝ] E')))).comp (ContinuousLinearMap.proj i),
    fun x => ⟨fun i => (x i, 0, 0), rfl⟩, fun y => ⟨fun i => (0, y i, 0), rfl⟩, fun p => ⟨?_, ?_⟩⟩
  · funext i
    exact (congrArg Prod.fst (jetOneData_ends (p.1 i))).symm
  · funext i
    exact (congrArg Prod.snd (jetOneData_ends (p.1 i))).symm

/-- The source points of the multijets of orders `(1, …, 1)` of maps of normed spaces are exactly
the tuples of pairwise distinct points: the multijet space lies over all of them. -/
theorem range_multijetSpace_source_one (s : ℕ) :
    range (fun (p : MultijetSpace 𝓘(ℝ, E) 𝓘(ℝ, E') E E' fun _ : Fin s => 1) (i : Fin s) =>
      (p.1 i).ends.1) = {x : Fin s → E | Function.Injective x} := by
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    exact p.2
  · intro hx
    have hq : (fun i => (x i, (0 : E'), (0 : E →L[ℝ] E'))) ∈
        {q : Fin s → E × E' × (E →L[ℝ] E') | Function.Injective fun i => (q i).1} := hx
    rw [← range_multijetOneData] at hq
    obtain ⟨p, hp⟩ := hq
    refine ⟨p, funext fun i => ?_⟩
    have h1 := congrArg Prod.fst (jetOneData_ends (p.1 i))
    have h2 := congrArg Prod.fst (congrFun hp i)
    exact h1.symm.trans h2

end MultijetBundle

/-! ### The coincidence locus -/

section Coincidence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H') {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- The coincidence locus `β⁻¹(Δ_N)` is a closed subset of the multijet space when `N` is a
Hausdorff manifold. -/
theorem isClosed_coincidenceLocus [T2Space N] [IsManifold I ∞ M] [IsManifold I' ∞ N] {s : ℕ}
    (k : Fin s → ℕ) : IsClosed (MultijetSpace.coincidenceLocus I I' M N k) := by
  have h : MultijetSpace.coincidenceLocus I I' M N k =
      ⋂ (i : Fin s) (j : Fin s), {p | (p.1 i).ends.2 = (p.1 j).ends.2} := by
    ext p
    simp [MultijetSpace.coincidenceLocus]
  rw [h]
  have hc := continuous_multijetSpace_target I I' (M := M) (N := N) k
  exact isClosed_iInter fun i => isClosed_iInter fun j =>
    isClosed_eq ((continuous_apply i).comp hc) ((continuous_apply j).comp hc)

end Coincidence

/-! ### The values of the source for a surface -/

section Values

/-- The constant triples of points of the plane: the diagonal `Δ` of `(ℝ²)³`. -/
def diagonalThree : Submodule ℝ (Fin 3 → ℝ × ℝ) :=
  LinearMap.range (LinearMap.pi fun _ : Fin 3 => (LinearMap.id : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ))

theorem mem_diagonalThree (y : Fin 3 → ℝ × ℝ) : y ∈ diagonalThree ↔ ∀ i j, y i = y j := by
  constructor
  · rintro ⟨c, rfl⟩ i j
    rfl
  · intro h
    exact ⟨y 0, funext fun i => h 0 i⟩

/-- The numbers of the source for triples of points of a surface `Σ` and maps to the plane: over
a chart the base `Σ^(3)` is open in a space of dimension `6`, and the diagonal of `(ℝ²)³` has
codimension `6 - 2 = 4`. -/
theorem configuration_three_plane :
    IsOpen {x : Fin 3 → ℝ × ℝ | Function.Injective x} ∧
      Module.finrank ℝ (Fin 3 → ℝ × ℝ) = 6 ∧ Module.finrank ℝ diagonalThree = 2 := by
  refine ⟨MultijetSpace.isOpen_setOf_injective 3, ?_, ?_⟩
  · rw [Module.finrank_pi_fintype]
    simp [Module.finrank_prod]
  · have hinj : Function.Injective
        (LinearMap.pi fun _ : Fin 3 => (LinearMap.id : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ)) := by
      intro a b hab
      exact congrFun hab 0
    rw [diagonalThree, LinearMap.finrank_range_of_inj hinj]
    simp [Module.finrank_prod]

/-- In the coordinates of `isOpenEmbedding_multijetOneData` the coincidence locus of the
multijets of orders `(1, 1, 1)` of maps of the plane is cut out by the diagonal: a multijet lies
in it exactly when its triple of values lies in `Δ`. -/
theorem mem_coincidenceLocus_one_iff
    (p : MultijetSpace 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) (ℝ × ℝ) fun _ : Fin 3 => 1) :
    p ∈ MultijetSpace.coincidenceLocus 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) (ℝ × ℝ)
        (fun _ : Fin 3 => 1) ↔
      (fun i => (jetOneData (p.1 i)).2.1) ∈ diagonalThree := by
  rw [mem_diagonalThree]
  have h : ∀ i, (jetOneData (p.1 i)).2.1 = (p.1 i).ends.2 := fun i =>
    congrArg Prod.snd (jetOneData_ends (p.1 i))
  simp only [h]
  rfl

/-- The source's value for the base of the multijet spaces of a surface, in a chart: the
multijets of orders `(1, 1)` of maps of the plane lie over the pairs of distinct points of the
plane, which form an open set of a space of dimension `2 + 2 = 4`. -/
theorem multijetSpace_base_two_plane :
    range (fun (p : MultijetSpace 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) (ℝ × ℝ) fun _ : Fin 2 => 1)
        (i : Fin 2) => (p.1 i).ends.1) = {x : Fin 2 → ℝ × ℝ | Function.Injective x} ∧
      IsOpen {x : Fin 2 → ℝ × ℝ | Function.Injective x} ∧ Module.finrank ℝ (Fin 2 → ℝ × ℝ) = 4 := by
  refine ⟨range_multijetSpace_source_one 2, MultijetSpace.isOpen_setOf_injective 2, ?_⟩
  rw [Module.finrank_pi_fintype]
  simp [Module.finrank_prod]

/-- For three points: the multijets of orders `(1, 1, 1)` of maps of the plane lie over the
triples of distinct points of the plane, an open set of a space of dimension `6`, and their
triples of target points range over a space in which the diagonal has dimension `2`, hence
codimension `6 - 2 = 4`. -/
theorem multijetSpace_base_three_plane :
    range (fun (p : MultijetSpace 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) (ℝ × ℝ) fun _ : Fin 3 => 1)
        (i : Fin 3) => (p.1 i).ends.1) = {x : Fin 3 → ℝ × ℝ | Function.Injective x} ∧
      IsOpen {x : Fin 3 → ℝ × ℝ | Function.Injective x} ∧ Module.finrank ℝ (Fin 3 → ℝ × ℝ) = 6 ∧
      Module.finrank ℝ diagonalThree = 2 := by
  obtain ⟨h1, h2, h3⟩ := configuration_three_plane
  exact ⟨range_multijetSpace_source_one 3, h1, h2, h3⟩

end Values

/-! ### The codimension of the triple coincidence of folds -/

section Codimension

open Module

/-- The determinant of a linear map of the plane, written in its four entries. -/
def detTwo (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) : ℝ :=
  (L (1, 0)).1 * (L (0, 1)).2 - (L (0, 1)).1 * (L (1, 0)).2

theorem detTwo_eq_det (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) :
    detTwo L = LinearMap.det (L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) := by
  rw [← LinearMap.det_toMatrix (Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [detTwo, LinearMap.toMatrix_apply, Basis.finTwoProd]

/-- A linear map of the plane has rank one exactly when its determinant vanishes and it is not
zero: the differentials of the `1`-jets of corank one, the jets of the folds. -/
theorem finrank_range_eq_one_iff (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) :
    finrank ℝ (LinearMap.range (L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ)) = 1 ↔ detTwo L = 0 ∧ L ≠ 0 := by
  have hrk := LinearMap.finrank_range_add_finrank_ker (L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ)
  have h2 : finrank ℝ (ℝ × ℝ) = 2 := by simp
  rw [h2] at hrk
  rw [detTwo_eq_det, LinearMap.det_eq_zero_iff_ker_ne_bot]
  constructor
  · intro h
    refine ⟨fun hk => ?_, fun h0 => ?_⟩
    · rw [hk, finrank_bot] at hrk
      omega
    · subst h0
      rw [ContinuousLinearMap.toLinearMap_zero, LinearMap.range_zero, finrank_bot] at h
      exact zero_ne_one h
  · rintro ⟨hk, h0⟩
    have h1 : finrank ℝ (LinearMap.ker (L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ)) ≠ 0 := by
      rwa [Ne, Submodule.finrank_eq_zero]
    have h3 : finrank ℝ (LinearMap.range (L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ)) ≠ 0 := by
      rw [Ne, Submodule.finrank_eq_zero, LinearMap.range_eq_bot]
      exact fun h => h0 (ContinuousLinearMap.coe_injective h)
    omega

/-- An entry of a linear map of the plane, a continuous linear functional. -/
noncomputable def entry (v : ℝ × ℝ) (π : ℝ × ℝ →L[ℝ] ℝ) : (ℝ × ℝ →L[ℝ] ℝ × ℝ) →L[ℝ] ℝ :=
  π.comp (ContinuousLinearMap.apply ℝ (ℝ × ℝ) v)

/-- The derivative of the determinant at a linear map `L` of the plane. -/
noncomputable def detTwoDeriv (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) : (ℝ × ℝ →L[ℝ] ℝ × ℝ) →L[ℝ] ℝ :=
  ((L (1, 0)).1 • entry (0, 1) (ContinuousLinearMap.snd ℝ ℝ ℝ) +
      (L (0, 1)).2 • entry (1, 0) (ContinuousLinearMap.fst ℝ ℝ ℝ)) -
    ((L (0, 1)).1 • entry (1, 0) (ContinuousLinearMap.snd ℝ ℝ ℝ) +
      (L (1, 0)).2 • entry (0, 1) (ContinuousLinearMap.fst ℝ ℝ ℝ))

theorem hasStrictFDerivAt_detTwo (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) :
    HasStrictFDerivAt detTwo (detTwoDeriv L) L := by
  have a := (entry (1, 0) (ContinuousLinearMap.fst ℝ ℝ ℝ)).hasStrictFDerivAt (x := L)
  have b := (entry (0, 1) (ContinuousLinearMap.fst ℝ ℝ ℝ)).hasStrictFDerivAt (x := L)
  have c := (entry (1, 0) (ContinuousLinearMap.snd ℝ ℝ ℝ)).hasStrictFDerivAt (x := L)
  have d := (entry (0, 1) (ContinuousLinearMap.snd ℝ ℝ ℝ)).hasStrictFDerivAt (x := L)
  exact (a.mul d).sub (b.mul c)

/-- The determinant is a submersion at every linear map other than zero: the rank one maps form
a hypersurface, of codimension `1`. -/
theorem detTwoDeriv_surjective {L : ℝ × ℝ →L[ℝ] ℝ × ℝ} (hL : L ≠ 0) :
    Function.Surjective (detTwoDeriv L) := by
  obtain ⟨K, hK⟩ : ∃ K, detTwoDeriv L K ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hL
    have ha := hcon ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod 0)
    have hb := hcon ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0)
    have hc := hcon ((0 : ℝ × ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ))
    have hd := hcon ((0 : ℝ × ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))
    simp [detTwoDeriv, entry] at ha hb hc hd
    ext <;> simp [ha, hb, hc, hd]
  intro t
  refine ⟨(t / detTwoDeriv L K) • K, ?_⟩
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hK]

/-- The equations of the coincidence of three folds in the coordinates of
`isOpenEmbedding_multijetOneData`, three triples of a point, a value and a differential: the
differences of the values and the determinants of the differentials. -/
noncomputable def tripleFoldEquations
    (q : Fin 3 → (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ →L[ℝ] ℝ × ℝ)) : (ℝ × ℝ) × (ℝ × ℝ) × (Fin 3 → ℝ) :=
  ((q 1).2.1 - (q 0).2.1, (q 2).2.1 - (q 0).2.1, fun i => detTwo (q i).2.2)

/-- Where the three differentials are not zero the equations form a submersion: they have a
derivative, and it is onto. -/
theorem exists_hasStrictFDerivAt_tripleFoldEquations
    (q : Fin 3 → (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ →L[ℝ] ℝ × ℝ)) (hq : ∀ i, (q i).2.2 ≠ 0) :
    ∃ D : (Fin 3 → (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ →L[ℝ] ℝ × ℝ)) →L[ℝ]
        (ℝ × ℝ) × (ℝ × ℝ) × (Fin 3 → ℝ),
      HasStrictFDerivAt tripleFoldEquations D q ∧ Function.Surjective D := by
  let val : Fin 3 → (Fin 3 → (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ →L[ℝ] ℝ × ℝ)) →L[ℝ] ℝ × ℝ := fun i =>
    (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ →L[ℝ] ℝ × ℝ)).comp
      ((ContinuousLinearMap.snd ℝ (ℝ × ℝ) ((ℝ × ℝ) × (ℝ × ℝ →L[ℝ] ℝ × ℝ))).comp
        (ContinuousLinearMap.proj i))
  let dif : Fin 3 → (Fin 3 → (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ →L[ℝ] ℝ × ℝ)) →L[ℝ]
      (ℝ × ℝ →L[ℝ] ℝ × ℝ) := fun i =>
    (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ →L[ℝ] ℝ × ℝ)).comp
      ((ContinuousLinearMap.snd ℝ (ℝ × ℝ) ((ℝ × ℝ) × (ℝ × ℝ →L[ℝ] ℝ × ℝ))).comp
        (ContinuousLinearMap.proj i))
  refine ⟨(val 1 - val 0).prod ((val 2 - val 0).prod
    (ContinuousLinearMap.pi fun i => (detTwoDeriv (q i).2.2).comp (dif i))), ?_, ?_⟩
  · refine ((val 1 - val 0).hasStrictFDerivAt).prodMk
      (((val 2 - val 0).hasStrictFDerivAt).prodMk ?_)
    refine hasStrictFDerivAt_pi.2 fun i => ?_
    exact (hasStrictFDerivAt_detTwo (q i).2.2).comp q (dif i).hasStrictFDerivAt
  · rintro ⟨u, v, t⟩
    choose K hK using fun i => detTwoDeriv_surjective (hq i) (t i)
    refine ⟨![(0, 0, K 0), (0, u, K 1), (0, v, K 2)], ?_⟩
    refine Prod.ext ?_ (Prod.ext ?_ (funext fun i => ?_))
    · simp [val]
    · simp [val]
    · fin_cases i <;> simp [dif, hK]

/-- The equations take their values in a space of dimension `7 = 2 + 2 + 3`. -/
theorem finrank_tripleFoldEquations : finrank ℝ ((ℝ × ℝ) × (ℝ × ℝ) × (Fin 3 → ℝ)) = 7 := by
  simp [Module.finrank_prod]

/-- The source's value for three points of a surface and maps to the plane. The triple
coincidence of folds `(S₁ × S₁ × S₁) ∩ β⁻¹(Δ)` in the multijet space of orders `(1, 1, 1)`, the
multijets in the coincidence locus whose three differentials have rank one, is in the
coordinates of `isOpenEmbedding_multijetOneData` the zero set of `tripleFoldEquations` among the
multijets with nonzero differentials. By `exists_hasStrictFDerivAt_tripleFoldEquations` these
equations form a submersion to a space of dimension `7` there, so the locus has codimension
`7 = 4 + 1 + 1 + 1`, more than the dimension `6` of the triples of points
(`configuration_three_plane`). -/
theorem mem_coincidenceLocus_and_rank_one_iff
    (p : MultijetSpace 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) (ℝ × ℝ) fun _ : Fin 3 => 1) :
    (p ∈ MultijetSpace.coincidenceLocus 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) (ℝ × ℝ)
          (fun _ : Fin 3 => 1) ∧
        ∀ i, finrank ℝ (LinearMap.range
          ((jetOneData (p.1 i)).2.2 : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ)) = 1) ↔
      (∀ i, (jetOneData (p.1 i)).2.2 ≠ 0) ∧
        tripleFoldEquations (fun i => jetOneData (p.1 i)) = 0 := by
  have h : ∀ i, (jetOneData (p.1 i)).2.1 = (p.1 i).ends.2 := fun i =>
    congrArg Prod.snd (jetOneData_ends (p.1 i))
  have hc : p ∈ MultijetSpace.coincidenceLocus 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) (ℝ × ℝ)
      (fun _ : Fin 3 => 1) ↔ (jetOneData (p.1 1)).2.1 - (jetOneData (p.1 0)).2.1 = 0 ∧
        (jetOneData (p.1 2)).2.1 - (jetOneData (p.1 0)).2.1 = 0 := by
    rw [h 0, h 1, h 2, sub_eq_zero, sub_eq_zero]
    constructor
    · intro hp
      exact ⟨hp 1 0, hp 2 0⟩
    · rintro ⟨h1, h2⟩ i j
      fin_cases i <;> fin_cases j <;> simp_all
  simp only [hc, finrank_range_eq_one_iff, tripleFoldEquations, Prod.ext_iff, Prod.fst_zero,
    Prod.snd_zero, funext_iff, Pi.zero_apply, forall_and]
  tauto

/-- The source's value `7`, at the multijets themselves. At every multijet of orders `(1, 1, 1)`
of maps of the plane whose three differentials are not zero, so at every point of the triple
coincidence of folds, the seven equations `tripleFoldEquations` are independent: in the
coordinates of `isOpenEmbedding_multijetOneData`, a space of dimension `24`, they have a
derivative which is onto a space of dimension `7 = 4 + 1 + 1 + 1`. -/
theorem tripleFoldEquations_independent
    (p : MultijetSpace 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) (ℝ × ℝ) fun _ : Fin 3 => 1)
    (hp : ∀ i, (jetOneData (p.1 i)).2.2 ≠ 0) :
    (∃ D : (Fin 3 → (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ →L[ℝ] ℝ × ℝ)) →L[ℝ]
        (ℝ × ℝ) × (ℝ × ℝ) × (Fin 3 → ℝ),
      HasStrictFDerivAt tripleFoldEquations D (fun i => jetOneData (p.1 i)) ∧
        Function.Surjective D) ∧
      finrank ℝ ((ℝ × ℝ) × (ℝ × ℝ) × (Fin 3 → ℝ)) = 7 ∧
      finrank ℝ (Fin 3 → (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ →L[ℝ] ℝ × ℝ)) = 24 := by
  refine ⟨exists_hasStrictFDerivAt_tripleFoldEquations _ hp, finrank_tripleFoldEquations, ?_⟩
  have h4 : finrank ℝ (ℝ × ℝ →L[ℝ] ℝ × ℝ) = 4 := by
    rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := ℝ × ℝ) (F' := ℝ × ℝ)).finrank_eq,
      Module.finrank_linearMap]
    simp [Module.finrank_prod]
  rw [Module.finrank_pi_fintype]
  simp [Module.finrank_prod, h4]

end Codimension

/-! ### The smooth structure -/

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H') [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]

/-- The jet space `J^k(M, N)` of two manifolds without boundary, `M` Hausdorff of finite
dimension, is a smooth manifold. Its model is the normed space of a point of `E` and, in each
order `0, …, k`, a symmetric multilinear map from `E` to `E'`. -/
theorem isManifold_jetSpace (k : ℕ) :
    IsManifold 𝓘(ℝ, JetSpace.Model E E' k) ∞ (JetSpace I I' M N k) :=
  inferInstance

/-- The domain of the chart of the jet space given by a chart `φ` of `M` and a chart `ψ` of `N`:
the jets with source in the domain of `φ` and target in the domain of `ψ`. -/
theorem chart_source (k : ℕ) [Nonempty (JetSpace I I' M N k)] {φ : OpenPartialHomeomorph M H}
    {ψ : OpenPartialHomeomorph N H'} (hφ : φ ∈ maximalAtlas I ∞ M)
    (hψ : ψ ∈ maximalAtlas I' ∞ N) :
    (JetSpace.chart I I' k hφ hψ).source = JetSpace.ends I I' ⁻¹' (φ.source ×ˢ ψ.source) := by
  ext σ
  obtain ⟨f, x, rfl⟩ := exists_jet_eq I I' k σ
  change jet I I' k f x ∈ JetSpace.chartSet I I' k φ ψ univ ↔ _
  rw [jet_mem_chartSet_iff I I' k f x hφ hψ]
  simp only [mem_univ, and_true, mem_preimage, ends_jet, mem_prod]

/-- The chart of the jet space given by `φ` and `ψ` takes the jet of `f` at `x` to its
coordinates: the point `φ x` and the derivatives of order `0, …, k` at that point of `f` read in
the two charts. -/
theorem chart_jet (k : ℕ) [Nonempty (JetSpace I I' M N k)] {φ : OpenPartialHomeomorph M H}
    {ψ : OpenPartialHomeomorph N H'} (hφ : φ ∈ maximalAtlas I ∞ M)
    (hψ : ψ ∈ maximalAtlas I' ∞ N) (f : C^∞⟮I, M; I', N⟯) {x : M} (hx : x ∈ φ.source)
    (hy : f x ∈ ψ.source) :
    (JetSpace.chart I I' k hφ hψ (jet I I' k f x)).1 = φ.extend I x ∧
      ∀ m : Fin (k + 1), ((JetSpace.chart I I' k hφ hψ (jet I I' k f x)).2 m : E [×m]→L[ℝ] E') =
        iteratedFDerivWithin ℝ m (ψ.extend I' ∘ f ∘ (φ.extend I).symm) (range I)
          (φ.extend I x) := by
  have h := JetSpace.incl_coord_jet I I' k f hφ hψ hx hy
  refine ⟨JetSpace.coord_jet_fst I I' k f hφ hψ hx hy, fun m => ?_⟩
  have hm := congrFun (congrArg Prod.snd h) m
  rw [JetSpace.Model.incl_snd] at hm
  rw [show (JetSpace.chart I I' k hφ hψ (jet I I' k f x)) =
    JetSpace.coord I I' φ ψ k (jet I I' k f x) from rfl, hm]
  simp only [jetCoord, if_pos (Nat.lt_succ_iff.1 m.2)]

/-- The image of the chart of the jet space given by `φ` and `ψ` is an open set of the model,
with no condition on the derivatives: the point lies in the image of `φ`, the term of order `0`
is a point of the image of `ψ`, and the terms of order `1, …, k` are arbitrary symmetric
multilinear maps. -/
theorem chart_target (k : ℕ) [Nonempty (JetSpace I I' M N k)] {φ : OpenPartialHomeomorph M H}
    {ψ : OpenPartialHomeomorph N H'} (hφ : φ ∈ maximalAtlas I ∞ M)
    (hψ : ψ ∈ maximalAtlas I' ∞ N) :
    (JetSpace.chart I I' k hφ hψ).target =
      {q | q.1 ∈ (φ.extend I).target ∧ (q.2 0).1 0 ∈ (ψ.extend I').target} := by
  ext q
  change _ ∧ JetSpace.Model.value k q ∈ _ ↔ _
  rw [JetSpace.Model.value_eq]
  rfl

/-- The charts of the jet space given by the charts of the maximal atlases of `M` and of `N` are
charts of its smooth structure. -/
theorem chart_mem_maximalAtlas_jetSpace (k : ℕ) [Nonempty (JetSpace I I' M N k)]
    {φ : OpenPartialHomeomorph M H} {ψ : OpenPartialHomeomorph N H'}
    (hφ : φ ∈ maximalAtlas I ∞ M) (hψ : ψ ∈ maximalAtlas I' ∞ N) :
    JetSpace.chart I I' k hφ hψ ∈
      maximalAtlas 𝓘(ℝ, JetSpace.Model E E' k) ∞ (JetSpace I I' M N k) :=
  JetSpace.mem_maximalAtlas_chart I I' k hφ hψ

/-- Read through the inverse of the chart of the jet space given by `φ` and `ψ`, the projection
to `M × N` takes a point `(a, A₀, …, A_k)` of the model to the points with coordinates `a` and
`A₀`. -/
theorem ends_chart_symm (k : ℕ) [Nonempty (JetSpace I I' M N k)] {φ : OpenPartialHomeomorph M H}
    {ψ : OpenPartialHomeomorph N H'} (hφ : φ ∈ maximalAtlas I ∞ M)
    (hψ : ψ ∈ maximalAtlas I' ∞ N) {q : JetSpace.Model E E' k}
    (hq : q ∈ (JetSpace.chart I I' k hφ hψ).target) :
    JetSpace.ends I I' ((JetSpace.chart I I' k hφ hψ).symm q) =
      ((φ.extend I).symm q.1, (ψ.extend I').symm ((q.2 0).1 0)) := by
  have hσ := (JetSpace.chart I I' k hφ hψ).map_target hq
  have hval : JetSpace.coord I I' φ ψ k ((JetSpace.chart I I' k hφ hψ).symm q) = q :=
    (JetSpace.chart I I' k hφ hψ).right_inv hq
  obtain ⟨f, x, hfx⟩ := exists_jet_eq I I' k ((JetSpace.chart I I' k hφ hψ).symm q)
  rw [← hfx] at hσ hval ⊢
  obtain ⟨hx, hy, -⟩ := (jet_mem_chartSet_iff I I' k f x hφ hψ univ).1 hσ
  rw [ends_jet, ← JetSpace.Model.value_eq, ← hval, JetSpace.coord_jet_fst I I' k f hφ hψ hx hy,
    JetSpace.value_coord_jet I I' k f hφ hψ hx hy, φ.extend_left_inv hx, ψ.extend_left_inv hy]

/-- The projection of the jet space to `M × N`, by the source and the target of a jet, is
smooth. -/
theorem contMDiff_ends (k : ℕ) :
    ContMDiff 𝓘(ℝ, JetSpace.Model E E' k) (I.prod I') ∞
      (JetSpace.ends I I' : JetSpace I I' M N k → M × N) := by
  intro σ
  have : Nonempty (JetSpace I I' M N k) := ⟨σ⟩
  obtain ⟨f, x, rfl⟩ := exists_jet_eq I I' k σ
  have hφ : chartAt H x ∈ maximalAtlas I ∞ M := chart_mem_maximalAtlas x
  have hψ : chartAt H' (f x) ∈ maximalAtlas I' ∞ N := chart_mem_maximalAtlas (f x)
  have he := JetSpace.mem_maximalAtlas_chart I I' k hφ hψ
  have he' : (chartAt H x).prod (chartAt H' (f x)) ∈ maximalAtlas (I.prod I') ∞ (M × N) :=
    chart_mem_maximalAtlas (I := I.prod I') (x, f x)
  have hx := mem_chart_source H x
  have hy := mem_chart_source H' (f x)
  have hsrc : jet I I' k f x ∈ (JetSpace.chart I I' k hφ hψ).source :=
    (jet_mem_chartSet_iff I I' k f x hφ hψ univ).2 ⟨hx, hy, mem_univ _⟩
  have hsrc' : JetSpace.ends I I' (jet I I' k f x) ∈
      ((chartAt H x).prod (chartAt H' (f x))).source := ⟨hx, hy⟩
  rw [contMDiffAt_iff_of_mem_maximalAtlas he he' hsrc hsrc']
  refine ⟨(continuous_ends I I' k).continuousAt, ?_⟩
  have hL : ContDiff ℝ ∞ fun q : JetSpace.Model E E' k => (q.1, JetSpace.Model.value k q) :=
    contDiff_fst.prodMk (JetSpace.Model.contDiff_value k)
  have htar : (JetSpace.chart I I' k hφ hψ).target ∈
      𝓝 (JetSpace.chart I I' k hφ hψ (jet I I' k f x)) :=
    (JetSpace.chart I I' k hφ hψ).open_target.mem_nhds
      ((JetSpace.chart I I' k hφ hψ).map_source hsrc)
  refine hL.contDiffAt.contDiffWithinAt.congr_of_eventuallyEq_of_mem ?_ (mem_range_self _)
  filter_upwards [mem_nhdsWithin_of_mem_nhds htar] with q hq
  simp only [Function.comp_apply, OpenPartialHomeomorph.extend_coe_symm,
    modelWithCornersSelf_coe_symm, id_eq, OpenPartialHomeomorph.extend_coe,
    ModelWithCorners.prod_apply]
  rw [ends_chart_symm I I' k hφ hψ hq, JetSpace.Model.value_eq]
  refine Prod.ext ?_ ?_
  · exact ((chartAt H x).extend I).right_inv hq.1
  · have h2 := ((chartAt H' (f x)).extend I').right_inv hq.2
    rwa [JetSpace.Model.value_eq] at h2

/-- The projection of the jet space to `M × N` is a submersion: its differential at every jet is
onto. -/
theorem surjective_mfderiv_ends (k : ℕ) (σ : JetSpace I I' M N k) :
    Function.Surjective
      (mfderiv 𝓘(ℝ, JetSpace.Model E E' k) (I.prod I') (JetSpace.ends I I') σ) := by
  have : Nonempty (JetSpace I I' M N k) := ⟨σ⟩
  have hmd : MDifferentiableAt 𝓘(ℝ, JetSpace.Model E E' k) (I.prod I') (JetSpace.ends I I') σ :=
    (contMDiff_ends I I' k σ).mdifferentiableAt (by simp)
  obtain ⟨f, x, rfl⟩ := exists_jet_eq I I' k σ
  have hφ : chartAt H x ∈ maximalAtlas I ∞ M := chart_mem_maximalAtlas x
  have hψ : chartAt H' (f x) ∈ maximalAtlas I' ∞ N := chart_mem_maximalAtlas (f x)
  have hsrc : jet I I' k f x ∈ (JetSpace.chart I I' k hφ hψ).source :=
    (jet_mem_chartSet_iff I I' k f x hφ hψ univ).2
      ⟨mem_chart_source H x, mem_chart_source H' (f x), mem_univ _⟩
  have htar : (JetSpace.chart I I' k hφ hψ).target ∈
      𝓝 (JetSpace.chart I I' k hφ hψ (jet I I' k f x)) :=
    (JetSpace.chart I I' k hφ hψ).open_target.mem_nhds
      ((JetSpace.chart I I' k hφ hψ).map_source hsrc)
  set L : JetSpace.Model E E' k →L[ℝ] E × E' :=
    (ContinuousLinearMap.fst ℝ E _).prod (JetSpace.Model.valueL k) with hL
  have hev : writtenInExtChartAt 𝓘(ℝ, JetSpace.Model E E' k) (I.prod I') (jet I I' k f x)
      (JetSpace.ends I I') =ᶠ[𝓝 (JetSpace.chart I I' k hφ hψ (jet I I' k f x))] L := by
    filter_upwards [htar] with q hq
    change (extChartAt (I.prod I') (x, f x)) (JetSpace.ends I I'
      ((JetSpace.chart I I' k hφ hψ).symm q)) = _
    rw [ends_chart_symm I I' k hφ hψ hq]
    refine Prod.ext ?_ ?_
    · exact ((chartAt H x).extend I).right_inv hq.1
    · have h2 := ((chartAt H' (f x)).extend I').right_inv hq.2
      rw [JetSpace.Model.value_eq] at h2
      exact h2.trans (JetSpace.Model.value_eq k q).symm
  rw [hmd.mfderiv]
  have hpt : extChartAt 𝓘(ℝ, JetSpace.Model E E' k) (jet I I' k f x) (jet I I' k f x) =
      JetSpace.chart I I' k hφ hψ (jet I I' k f x) := rfl
  rw [modelWithCornersSelf_coe, range_id, fderivWithin_univ, hpt, hev.fderiv_eq, L.fderiv]
  intro p
  obtain ⟨q, hq1, hq2⟩ := JetSpace.Model.exists_fst_eq_value_eq (F := E') k p.1 p.2
  exact ⟨q, Prod.ext hq1 hq2⟩

/-- The jet prolongation `j^k f : M → J^k(M, N)` of a smooth map is smooth: it is a smooth
section of the projection of the jet space to `M`. -/
theorem contMDiff_jet (k : ℕ) (f : C^∞⟮I, M; I', N⟯) :
    ContMDiff I 𝓘(ℝ, JetSpace.Model E E' k) ∞ (jet I I' k f) := by
  intro x
  have : Nonempty (JetSpace I I' M N k) := ⟨jet I I' k f x⟩
  have hφ : chartAt H x ∈ maximalAtlas I ∞ M := chart_mem_maximalAtlas x
  have hψ : chartAt H' (f x) ∈ maximalAtlas I' ∞ N := chart_mem_maximalAtlas (f x)
  have he := JetSpace.mem_maximalAtlas_chart I I' k hφ hψ
  have hx := mem_chart_source H x
  have hy := mem_chart_source H' (f x)
  have hsrc : jet I I' k f x ∈ (JetSpace.chart I I' k hφ hψ).source :=
    (jet_mem_chartSet_iff I I' k f x hφ hψ univ).2 ⟨hx, hy, mem_univ _⟩
  rw [contMDiffAt_iff_of_mem_maximalAtlas hφ he hx hsrc]
  refine ⟨(continuous_jet I I' k f).continuousAt, ?_⟩
  set F : E → E' := (chartAt H' (f x)).extend I' ∘ f ∘ ((chartAt H x).extend I).symm with hF
  have hFd : ContDiffWithinAt ℝ ∞ F (range I) ((chartAt H x).extend I x) :=
    ((contMDiffAt_iff_of_mem_maximalAtlas hφ hψ hx hy).1 f.contMDiff.contMDiffAt).2
  have hmem : (chartAt H x).extend I x ∈ range I := by
    rw [OpenPartialHomeomorph.extend_coe]; exact mem_range_self _
  -- the jet prolongation in the charts: the point and the derivatives of `f` in the charts
  have hg : ContDiffWithinAt ℝ ∞ (fun a : E => ((a, fun m : Fin (k + 1) =>
      JetSpace.symRetract E E' m (iteratedFDerivWithin ℝ m F (range I) a)) :
        JetSpace.Model E E' k)) (range I) ((chartAt H x).extend I x) :=
    contDiffWithinAt_id.prodMk (contDiffWithinAt_pi.2 fun m =>
      (JetSpace.symRetract E E' m).contDiff.contDiffWithinAt.comp _
        (hFd.iteratedFDerivWithin_right I.uniqueDiffOn (m := ∞) (i := m) (by norm_cast) hmem)
        (mapsTo_univ _ _))
  have hU : (chartAt H x).source ∩ f ⁻¹' (chartAt H' (f x)).source ∈ 𝓝 x :=
    inter_mem ((chartAt H x).open_source.mem_nhds hx)
      (f.contMDiff.continuous.continuousAt.preimage_mem_nhds
        ((chartAt H' (f x)).open_source.mem_nhds hy))
  have hpt : ∀ a, ((chartAt H x).extend I).symm a ∈
      (chartAt H x).source ∩ f ⁻¹' (chartAt H' (f x)).source → a ∈ ((chartAt H x).extend I).target →
      ((JetSpace.chart I I' k hφ hψ).extend 𝓘(ℝ, JetSpace.Model E E' k) ∘ jet I I' k f ∘
        ((chartAt H x).extend I).symm) a = (a, fun m : Fin (k + 1) =>
          JetSpace.symRetract E E' m (iteratedFDerivWithin ℝ m F (range I) a)) := by
    intro a ha hat
    simp only [Function.comp_apply, OpenPartialHomeomorph.extend_coe, modelWithCornersSelf_coe,
      id_eq]
    change JetSpace.coord I I' _ _ k _ = _
    rw [JetSpace.coord_jet I I' k f hφ hψ ha.1 ha.2]
    refine Prod.ext (((chartAt H x).extend I).right_inv hat) (funext fun m => ?_)
    simp only [JetSpace.Model.ofCoord, jetCoord, if_pos (Nat.lt_succ_iff.1 m.2)]
    rw [((chartAt H x).extend I).right_inv hat]
  refine hg.congr_of_eventuallyEq_of_mem ?_ hmem
  have htar : ((chartAt H x).extend I).target ∈ 𝓝[range I] ((chartAt H x).extend I x) :=
    (chartAt H x).extend_target_mem_nhdsWithin hx
  filter_upwards [mem_nhdsWithin_of_mem_nhds
    ((chartAt H x).extend_preimage_mem_nhds (I := I) hx hU), htar] with a ha hat
  exact hpt a ha hat

/-- Every family of coordinates is the family of coordinates of a jet: given charts `φ` of `M`
and `ψ` of `N`, a point `a` of the image of `φ` and symmetric multilinear maps `A₀, …, A_k`
from `E` to `E'`, with `A₀` a point of the image of `ψ`, there is a smooth map `M → N` whose
derivatives of order `0, …, k` at the point `φ⁻¹ a`, read in the two charts, are
`A₀, …, A_k`. -/
theorem exists_jetCoord_eq (k : ℕ) {φ : OpenPartialHomeomorph M H}
    {ψ : OpenPartialHomeomorph N H'} (hφ : φ ∈ maximalAtlas I ∞ M)
    (hψ : ψ ∈ maximalAtlas I' ∞ N) {a : E} (ha : a ∈ (φ.extend I).target)
    (A : ∀ m : ℕ, E [×m]→L[ℝ] E')
    (hA : ∀ (m : ℕ) (σ : Equiv.Perm (Fin m)) (v : Fin m → E), A m (v ∘ σ) = A m v)
    (hA0 : A 0 0 ∈ (ψ.extend I').target) :
    ∃ f : C^∞⟮I, M; I', N⟯, f ((φ.extend I).symm a) ∈ ψ.source ∧
      jetCoord I I' φ ψ k f ((φ.extend I).symm a) = (a, fun m => if m ≤ k then A m else 0) := by
  set p : E × ∀ m : ℕ, E [×m]→L[ℝ] E' := (a, fun m => if m ≤ k then A m else 0) with hp
  have hincl : JetSpace.Model.incl k (JetSpace.Model.ofCoord k p) = p := by
    refine JetSpace.Model.incl_ofCoord (fun m hm => ?_) fun m hm => ?_
    · simp only [hp, if_pos hm]
      exact hA m
    · simp only [hp, if_neg (not_le.2 hm)]
  have hval : JetSpace.Model.value k (JetSpace.Model.ofCoord k p) = A 0 0 := by
    rw [JetSpace.Model.value, hincl]
    simp only [hp, if_pos (Nat.zero_le k)]
  obtain ⟨f, hf, hfc⟩ := JetSpace.exists_jetCoord_eq_incl I I' k hφ hψ
    (q := JetSpace.Model.ofCoord k p) ha (hval ▸ hA0)
  exact ⟨f, hf, hfc.trans hincl⟩

end Smooth

/-! ### The dimension of the jet space -/

section Dimension

open Module

/-- The symmetric multilinear maps of `m` real variables with real values form a line. -/
noncomputable def symLineEquiv (m : ℕ) : ℝ ≃ₗ[ℝ] JetSpace.symMultilinear ℝ ℝ m :=
  (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin m) ℝ).toLinearEquiv.trans
    (LinearEquiv.ofTop (JetSpace.symMultilinear ℝ ℝ m) (by
      refine eq_top_iff.2 fun A _ σ v => ?_
      have h : ∀ w : Fin m → ℝ, A w = (∏ i, w i) • A fun _ => 1 := fun w => by
        rw [← A.map_smul_univ]; simp
      rw [h, h v, Function.comp_def, Equiv.prod_comp σ v])).symm

/-- The source's example `J^1(ℝ, ℝ)`, and the jets of any order of functions of one variable:
`J^k(ℝ, ℝ)` is a smooth manifold of dimension `k + 2`. -/
theorem jetSpace_line_dimension (k : ℕ) :
    IsManifold 𝓘(ℝ, JetSpace.Model ℝ ℝ k) ∞ (JetSpace 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ k) ∧
      finrank ℝ (JetSpace.Model ℝ ℝ k) = k + 2 := by
  refine ⟨inferInstance, ?_⟩
  have hfin : ∀ m : ℕ, Module.Finite ℝ (JetSpace.symMultilinear ℝ ℝ m) := fun m =>
    Module.Finite.equiv (symLineEquiv m)
  have h1 : ∀ m : Fin (k + 1), finrank ℝ (JetSpace.symMultilinear ℝ ℝ m) = 1 := fun m => by
    rw [← (symLineEquiv (m : ℕ)).finrank_eq, finrank_self]
  rw [finrank_prod, finrank_pi_fintype, finrank_self, Finset.sum_congr rfl fun m _ => h1 m]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  omega

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H') [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]

variable (E E') in
/-- The multilinear maps of no variable are symmetric: they are the points of `E'`. -/
noncomputable def symZeroEquiv : E' ≃ₗ[ℝ] JetSpace.symMultilinear E E' 0 :=
  (continuousMultilinearCurryFin0 ℝ E E').symm.toLinearEquiv.trans
    (LinearEquiv.ofTop (JetSpace.symMultilinear E E' 0)
      (eq_top_iff.2 fun A _ _ _ => congrArg A (Subsingleton.elim _ _))).symm

variable (E E') in
/-- The multilinear maps of one variable are symmetric: they are the linear maps. -/
noncomputable def symOneEquiv : (E →ₗ[ℝ] E') ≃ₗ[ℝ] JetSpace.symMultilinear E E' 1 :=
  LinearMap.toContinuousLinearMap.trans
    ((continuousMultilinearCurryFin1 ℝ E E').symm.toLinearEquiv.trans
      (LinearEquiv.ofTop (JetSpace.symMultilinear E E' 1)
        (eq_top_iff.2 fun A _ σ v => by rw [Subsingleton.elim σ 1]; rfl)).symm)

/-- The space `J^1(M, N)` of `1`-jets of maps from a manifold of dimension `m` to a manifold of
dimension `n` is a smooth manifold of dimension `m + n + m n`: a point, a value and a
differential. -/
theorem jetSpace_one_dimension :
    IsManifold 𝓘(ℝ, JetSpace.Model E E' 1) ∞ (JetSpace I I' M N 1) ∧
      finrank ℝ (JetSpace.Model E E' 1) =
        finrank ℝ E + (finrank ℝ E' + finrank ℝ E * finrank ℝ E') := by
  refine ⟨inferInstance, ?_⟩
  have h0 : finrank ℝ (JetSpace.symMultilinear E E' ((0 : Fin (1 + 1)) : ℕ)) = finrank ℝ E' :=
    (symZeroEquiv E E').finrank_eq.symm
  have h1 : finrank ℝ (JetSpace.symMultilinear E E' ((1 : Fin (1 + 1)) : ℕ)) =
      finrank ℝ E * finrank ℝ E' := by
    rw [← finrank_linearMap ℝ ℝ E E']
    exact (symOneEquiv E E').finrank_eq.symm
  have hfin : ∀ m : Fin (1 + 1), Module.Finite ℝ (JetSpace.symMultilinear E E' m) := by
    intro m
    fin_cases m
    · exact Module.Finite.equiv (symZeroEquiv E E')
    · exact Module.Finite.equiv (symOneEquiv E E')
  rw [finrank_prod, finrank_pi_fintype, Fin.sum_univ_two, h0, h1]

/-- For maps between surfaces, the case of the source: `J^1` of maps of the plane to the plane
is a smooth manifold of dimension `8`. -/
theorem jetSpace_one_plane_dimension :
    IsManifold 𝓘(ℝ, JetSpace.Model (ℝ × ℝ) (ℝ × ℝ) 1) ∞
        (JetSpace 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) (ℝ × ℝ) 1) ∧
      finrank ℝ (JetSpace.Model (ℝ × ℝ) (ℝ × ℝ) 1) = 8 := by
  refine ⟨inferInstance, ?_⟩
  rw [(jetSpace_one_dimension 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (M := ℝ × ℝ) (N := ℝ × ℝ)).2,
    finrank_prod, finrank_self]

section TwoPlane

variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The values of a symmetric bilinear map of the plane at the pairs `(e₁, e₁)`, `(e₁, e₂)` and
`(e₂, e₂)` of vectors of the standard basis. -/
noncomputable def symTwoPlaneEval : JetSpace.symMultilinear (ℝ × ℝ) F 2 →ₗ[ℝ] F × F × F where
  toFun A := (A.1 ![(1, 0), (1, 0)], A.1 ![(1, 0), (0, 1)], A.1 ![(0, 1), (0, 1)])
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A symmetric bilinear map of the plane is given by its values at `(e₁, e₁)`, `(e₁, e₂)` and
`(e₂, e₂)`, which are arbitrary. -/
theorem symTwoPlaneEval_bijective : Function.Bijective (symTwoPlaneEval F) := by
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨A, hA⟩ h
    have h11 : A ![(1, 0), (1, 0)] = 0 := congrArg Prod.fst h
    have h12 : A ![(1, 0), (0, 1)] = 0 := congrArg (fun x => x.2.1) h
    have h22 : A ![(0, 1), (0, 1)] = 0 := congrArg (fun x => x.2.2) h
    have h21 : A ![(0, 1), (1, 0)] = 0 := by
      have := hA (Equiv.swap 0 1) ![(1, 0), (0, 1)]
      rw [h12] at this
      rw [← this]
      congr 1
      funext i
      fin_cases i <;> simp
    have key : ∀ i j : Fin 2, A ![Basis.finTwoProd ℝ i, Basis.finTwoProd ℝ j] = 0 := by
      intro i j
      fin_cases i <;> fin_cases j
      · change A ![Basis.finTwoProd ℝ 0, Basis.finTwoProd ℝ 0] = 0
        rw [Basis.finTwoProd_zero]
        exact h11
      · change A ![Basis.finTwoProd ℝ 0, Basis.finTwoProd ℝ 1] = 0
        rw [Basis.finTwoProd_zero, Basis.finTwoProd_one]
        exact h12
      · change A ![Basis.finTwoProd ℝ 1, Basis.finTwoProd ℝ 0] = 0
        rw [Basis.finTwoProd_zero, Basis.finTwoProd_one]
        exact h21
      · change A ![Basis.finTwoProd ℝ 1, Basis.finTwoProd ℝ 1] = 0
        rw [Basis.finTwoProd_one]
        exact h22
    refine Subtype.ext (ContinuousMultilinearMap.toMultilinearMap_injective ?_)
    refine Basis.ext_multilinear (fun _ => Basis.finTwoProd ℝ) fun v => ?_
    have hv : (fun i => Basis.finTwoProd ℝ (v i)) =
        ![Basis.finTwoProd ℝ (v 0), Basis.finTwoProd ℝ (v 1)] := by
      funext i
      fin_cases i <;> rfl
    change A (fun i => Basis.finTwoProd ℝ (v i)) = 0
    rw [hv]
    exact key (v 0) (v 1)
  · rintro ⟨a, b, c⟩
    -- the bilinear map with the given values
    let π₁ := ContinuousLinearMap.fst ℝ ℝ ℝ
    let π₂ := ContinuousLinearMap.snd ℝ ℝ ℝ
    let B : ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] F :=
      π₁.smulRight (π₁.smulRight a + π₂.smulRight b) +
        π₂.smulRight (π₁.smulRight b + π₂.smulRight c)
    let A : (ℝ × ℝ) [×2]→L[ℝ] F :=
      ContinuousLinearMap.uncurryLeft
        (((continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) F).symm :
          (ℝ × ℝ →L[ℝ] F) →L[ℝ] (ℝ × ℝ) [×1]→L[ℝ] F).comp B)
    have hA : ∀ v : Fin 2 → ℝ × ℝ, A v = (v 0).1 • ((v 1).1 • a + (v 1).2 • b) +
        (v 0).2 • ((v 1).1 • b + (v 1).2 • c) := fun v => rfl
    refine ⟨⟨A, fun σ v => ?_⟩, ?_⟩
    · rw [hA, hA]
      have hne : (σ 0 : ℕ) ≠ σ 1 := fun h => absurd (σ.injective (Fin.ext h)) (by decide)
      have h0 := (σ 0).isLt
      have h1 := (σ 1).isLt
      simp only [Function.comp_apply]
      rcases (by omega : ((σ 0 : ℕ) = 0 ∧ (σ 1 : ℕ) = 1) ∨ ((σ 0 : ℕ) = 1 ∧ (σ 1 : ℕ) = 0)) with
        ⟨a0, a1⟩ | ⟨a0, a1⟩
      · rw [show σ 0 = 0 from Fin.ext a0, show σ 1 = 1 from Fin.ext a1]
      · rw [show σ 0 = 1 from Fin.ext a0, show σ 1 = 0 from Fin.ext a1]
        module
    · change (A ![(1, 0), (1, 0)], A ![(1, 0), (0, 1)], A ![(0, 1), (0, 1)]) = (a, b, c)
      simp [hA]

/-- The symmetric bilinear maps of the plane with values in a space of dimension `n` form a
space of dimension `3 n`. -/
theorem finrank_symMultilinear_two_plane [FiniteDimensional ℝ F] :
    finrank ℝ (JetSpace.symMultilinear (ℝ × ℝ) F 2) = 3 * finrank ℝ F := by
  rw [(LinearEquiv.ofBijective (symTwoPlaneEval F) (symTwoPlaneEval_bijective F)).finrank_eq,
    finrank_prod, finrank_prod]
  ring

end TwoPlane

/-- The jets of order `2` of maps of the plane to the plane, the case of a surface and maps to
the plane: `J^2` is a smooth manifold of dimension `2 + 2 + 4 + 6 = 14`. -/
theorem jetSpace_two_plane_dimension :
    IsManifold 𝓘(ℝ, JetSpace.Model (ℝ × ℝ) (ℝ × ℝ) 2) ∞
        (JetSpace 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) (ℝ × ℝ) 2) ∧
      finrank ℝ (JetSpace.Model (ℝ × ℝ) (ℝ × ℝ) 2) = 14 := by
  refine ⟨inferInstance, ?_⟩
  have h0 : finrank ℝ (JetSpace.symMultilinear (ℝ × ℝ) (ℝ × ℝ) ((0 : Fin (2 + 1)) : ℕ)) = 2 := by
    have h := (symZeroEquiv (ℝ × ℝ) (ℝ × ℝ)).finrank_eq
    rw [finrank_prod, finrank_self] at h
    exact h.symm
  have h1 : finrank ℝ (JetSpace.symMultilinear (ℝ × ℝ) (ℝ × ℝ) ((1 : Fin (2 + 1)) : ℕ)) = 4 := by
    have h := (symOneEquiv (ℝ × ℝ) (ℝ × ℝ)).finrank_eq
    rw [finrank_linearMap, finrank_prod, finrank_self] at h
    exact h.symm
  have h2 : finrank ℝ (JetSpace.symMultilinear (ℝ × ℝ) (ℝ × ℝ) ((2 : Fin (2 + 1)) : ℕ)) = 6 := by
    have h := finrank_symMultilinear_two_plane (ℝ × ℝ)
    rw [finrank_prod, finrank_self] at h
    exact h
  have hfin : ∀ m : Fin (2 + 1),
      Module.Finite ℝ (JetSpace.symMultilinear (ℝ × ℝ) (ℝ × ℝ) m) := by
    intro m
    fin_cases m
    · exact Module.Finite.equiv (symZeroEquiv (ℝ × ℝ) (ℝ × ℝ))
    · exact Module.Finite.equiv (symOneEquiv (ℝ × ℝ) (ℝ × ℝ))
    · exact Module.Finite.equiv
        (LinearEquiv.ofBijective (symTwoPlaneEval (ℝ × ℝ)) (symTwoPlaneEval_bijective (ℝ × ℝ))).symm
  rw [finrank_prod, finrank_pi_fintype, Fin.sum_univ_three, h0, h1, h2, finrank_prod, finrank_self]
  norm_num

end Dimension

/-! ### The smooth structure of the multijet space -/

section MultijetSmooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H') [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]

/-- The multijet space `J^{(k₁, …, k_s)}(M, N)` of two manifolds without boundary, `M` Hausdorff
of finite dimension, is a smooth manifold, modelled on the product of the models of the jet
spaces `J^{k_i}(M, N)`. -/
theorem isManifold_multijetSpace {s : ℕ} (k : Fin s → ℕ) :
    IsManifold (ModelWithCorners.pi fun i => 𝓘(ℝ, JetSpace.Model E E' (k i))) ∞
      (MultijetSpace I I' M N k) :=
  inferInstance

/-- The multijet space is an open submanifold of the product of the jet spaces: the inclusion is
smooth (and an open embedding, `isOpenEmbedding_multijetSpace_val`). -/
theorem contMDiff_multijetSpace_val {s : ℕ} (k : Fin s → ℕ) :
    ContMDiff (ModelWithCorners.pi fun i => 𝓘(ℝ, JetSpace.Model E E' (k i)))
      (ModelWithCorners.pi fun i => 𝓘(ℝ, JetSpace.Model E E' (k i))) ∞
      fun p : MultijetSpace I I' M N k => (p.1 : ∀ i, JetSpace I I' M N (k i)) :=
  contMDiff_subtype_val (U := MultijetSpace.opens I I' k)

/-- Each of the jets of a multijet depends smoothly on the multijet. -/
theorem contMDiff_multijetSpace_jet {s : ℕ} (k : Fin s → ℕ) (i : Fin s) :
    ContMDiff (ModelWithCorners.pi fun i => 𝓘(ℝ, JetSpace.Model E E' (k i)))
      𝓘(ℝ, JetSpace.Model E E' (k i)) ∞ fun p : MultijetSpace I I' M N k => p.1 i :=
  (contMDiff_pi_apply (fun i => 𝓘(ℝ, JetSpace.Model E E' (k i))) i).comp
    (contMDiff_multijetSpace_val I I' k)

/-- The sources and the targets of the jets of a multijet depend smoothly on the multijet: the
projections of the multijet space to `M` and to `N` are smooth. -/
theorem contMDiff_multijetSpace_ends {s : ℕ} (k : Fin s → ℕ) (i : Fin s) :
    ContMDiff (ModelWithCorners.pi fun i => 𝓘(ℝ, JetSpace.Model E E' (k i))) (I.prod I') ∞
      fun p : MultijetSpace I I' M N k => (p.1 i).ends :=
  (contMDiff_ends I I' (k i)).comp (contMDiff_multijetSpace_jet I I' k i)

/-- For maps to a normed space `E'` the map `β`, from the multijet space to the tuples of target
points, is smooth. -/
theorem contMDiff_multijetSpace_target {s : ℕ} (k : Fin s → ℕ) :
    ContMDiff (ModelWithCorners.pi fun i => 𝓘(ℝ, JetSpace.Model E E' (k i))) 𝓘(ℝ, Fin s → E') ∞
      fun (p : MultijetSpace I 𝓘(ℝ, E') M E' k) (i : Fin s) => (p.1 i).ends.2 :=
  contMDiff_pi_space.2 fun i =>
    contMDiff_snd.comp (contMDiff_multijetSpace_ends I 𝓘(ℝ, E') k i)

/-- For maps to a normed space `E'` the map `β`, from the multijet space to the tuples of target
points, is a submersion: its differential at every multijet is onto. So the coincidence locus
`β⁻¹(Δ)`, the preimage of the diagonal, a linear subspace, is a submanifold. -/
theorem surjective_mfderiv_multijetSpace_target {s : ℕ} (k : Fin s → ℕ)
    (p : MultijetSpace I 𝓘(ℝ, E') M E' k) :
    Function.Surjective
      (mfderiv (ModelWithCorners.pi fun i => 𝓘(ℝ, JetSpace.Model E E' (k i))) 𝓘(ℝ, Fin s → E')
        (fun (p : MultijetSpace I 𝓘(ℝ, E') M E' k) (i : Fin s) => (p.1 i).ends.2) p) := by
  have hmd := (contMDiff_multijetSpace_target I k p).mdifferentiableAt (by simp)
  set L : (∀ i, JetSpace.Model E E' (k i)) →L[ℝ] (Fin s → E') :=
    ContinuousLinearMap.pi fun i => (JetSpace.Model.valueL (k i)).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun i => JetSpace.Model E E' (k i)) i) with hL
  have hrange : range (ModelWithCorners.pi fun i => 𝓘(ℝ, JetSpace.Model E E' (k i))) = univ :=
    range_eq_univ.2 fun x => ⟨x, rfl⟩
  have hev : writtenInExtChartAt (ModelWithCorners.pi fun i => 𝓘(ℝ, JetSpace.Model E E' (k i)))
      𝓘(ℝ, Fin s → E') p (fun (p : MultijetSpace I 𝓘(ℝ, E') M E' k) (i : Fin s) =>
        (p.1 i).ends.2) =ᶠ[𝓝 (extChartAt
          (ModelWithCorners.pi fun i => 𝓘(ℝ, JetSpace.Model E E' (k i))) p p)] L := by
    have hnhds := extChartAt_target_mem_nhdsWithin
      (I := ModelWithCorners.pi fun i => 𝓘(ℝ, JetSpace.Model E E' (k i))) p
    rw [hrange, nhdsWithin_univ] at hnhds
    filter_upwards [hnhds] with q hq
    funext i
    have hq' : q ∈ (chartAt (ModelPi fun i => JetSpace.Model E E' (k i)) p).target := hq.2
    have hqpi : q ∈ (OpenPartialHomeomorph.pi fun i =>
        chartAt (JetSpace.Model E E' (k i)) (p.1 i)).target :=
      OpenPartialHomeomorph.subtypeRestr_target_subset _ _ hq'
    have hval : ((chartAt (ModelPi fun i => JetSpace.Model E E' (k i)) p).symm q).1 =
        (OpenPartialHomeomorph.pi fun i =>
          chartAt (JetSpace.Model E E' (k i)) (p.1 i)).symm q :=
      (OpenPartialHomeomorph.subtypeRestr_symm_eqOn _ _ hq').symm
    have hqi : q i ∈ (chartAt (JetSpace.Model E E' (k i)) (p.1 i)).target := hqpi i (mem_univ i)
    change (JetSpace.ends I 𝓘(ℝ, E')
      (((chartAt (ModelPi fun i => JetSpace.Model E E' (k i)) p).symm q).1 i)).2 = _
    rw [hval]
    have : Nonempty (JetSpace I 𝓘(ℝ, E') M E' (k i)) := ⟨p.1 i⟩
    have h1 := ends_chart_symm I 𝓘(ℝ, E') (k i)
      (chart_mem_maximalAtlas (I := I) (n := ∞) (JetSpace.ends I 𝓘(ℝ, E') (p.1 i)).1)
      (chart_mem_maximalAtlas (I := 𝓘(ℝ, E')) (n := ∞) (JetSpace.ends I 𝓘(ℝ, E') (p.1 i)).2) hqi
    change (JetSpace.ends I 𝓘(ℝ, E')
      ((chartAt (JetSpace.Model E E' (k i)) (p.1 i)).symm (q i))).2 = _
    rw [show (chartAt (JetSpace.Model E E' (k i)) (p.1 i)) = JetSpace.chart I 𝓘(ℝ, E') (k i)
      (chart_mem_maximalAtlas (I := I) (n := ∞) (JetSpace.ends I 𝓘(ℝ, E') (p.1 i)).1)
      (chart_mem_maximalAtlas (I := 𝓘(ℝ, E')) (n := ∞) (JetSpace.ends I 𝓘(ℝ, E') (p.1 i)).2)
      from rfl, h1]
    change _ = JetSpace.Model.valueL (k i) (q i)
    rw [JetSpace.Model.valueL_apply, JetSpace.Model.value_eq]
    rfl
  rw [hmd.mfderiv, hrange, fderivWithin_univ, hev.fderiv_eq, L.fderiv]
  intro y
  choose q _ hq using fun i => JetSpace.Model.exists_fst_eq_value_eq (E := E) (k i) 0 (y i)
  refine ⟨q, funext fun i => ?_⟩
  change JetSpace.Model.valueL (k i) (q i) = y i
  rw [JetSpace.Model.valueL_apply, hq]

/-- The source's example `J^{(1,1)}(X, ℝ)`: the map `β` to the pairs of values is a smooth
submersion to the plane of pairs of real numbers. -/
theorem multijetSpace_one_one_target_submersion
    (p : MultijetSpace I 𝓘(ℝ, ℝ) M ℝ fun _ : Fin 2 => 1) :
    ContMDiff (ModelWithCorners.pi fun _ : Fin 2 => 𝓘(ℝ, JetSpace.Model E ℝ 1))
        𝓘(ℝ, Fin 2 → ℝ) ∞
        (fun (p : MultijetSpace I 𝓘(ℝ, ℝ) M ℝ fun _ : Fin 2 => 1) (i : Fin 2) =>
          (p.1 i).ends.2) ∧
      Function.Surjective
        (mfderiv (ModelWithCorners.pi fun _ : Fin 2 => 𝓘(ℝ, JetSpace.Model E ℝ 1))
          𝓘(ℝ, Fin 2 → ℝ)
          (fun (p : MultijetSpace I 𝓘(ℝ, ℝ) M ℝ fun _ : Fin 2 => 1) (i : Fin 2) =>
            (p.1 i).ends.2) p) :=
  ⟨contMDiff_multijetSpace_target I _, surjective_mfderiv_multijetSpace_target I _ p⟩

/-- The multijet `j^k f` of a smooth map is a smooth section of the multijet space over the open
set `M^(s)` of the tuples of pairwise distinct points of `M`. -/
theorem contMDiff_multijet {s : ℕ} (k : Fin s → ℕ) (f : C^∞⟮I, M; I', N⟯) :
    ContMDiff (ModelWithCorners.pi fun _ : Fin s => I)
      (ModelWithCorners.pi fun i => 𝓘(ℝ, JetSpace.Model E E' (k i))) ∞
      fun x : (⟨{x : Fin s → M | Function.Injective x}, MultijetSpace.isOpen_setOf_injective s⟩ :
        TopologicalSpace.Opens (Fin s → M)) => multijet I I' k f ⟨x.1, x.2⟩ := by
  intro x
  rw [contMDiffAt_iff_target]
  refine ⟨(continuous_multijet I I' k f).continuousAt, ?_⟩
  have h := contMDiff_pi (fun i => 𝓘(ℝ, JetSpace.Model E E' (k i)))
    (J := ModelWithCorners.pi fun _ : Fin s => I)
    (f := fun (x : (⟨{x : Fin s → M | Function.Injective x},
      MultijetSpace.isOpen_setOf_injective s⟩ : TopologicalSpace.Opens (Fin s → M))) i =>
        jet I I' (k i) f (x.1 i))
    (fun i => (contMDiff_jet I I' (k i) f).comp
      ((contMDiff_pi_apply (fun _ : Fin s => I) i).comp contMDiff_subtype_val))
  exact (contMDiffAt_iff_target.1 (h x)).2

/-- The coincidence locus `β⁻¹(Δ_N)` is a submanifold of the multijet space: in the preferred
chart of the multijet space at any of its points it is a linear subspace of the model, the one on
which the terms of order `0` of the `s` components, the target points read in a chart of `N`,
coincide. -/
theorem coincidenceLocus_eq_linear_in_chart {s : ℕ} (k : Fin s → ℕ)
    {p₀ : MultijetSpace I I' M N k} (hp₀ : p₀ ∈ MultijetSpace.coincidenceLocus I I' M N k)
    {p : MultijetSpace I I' M N k}
    (hp : p ∈ (chartAt (ModelPi fun i => JetSpace.Model E E' (k i)) p₀).source) :
    p ∈ MultijetSpace.coincidenceLocus I I' M N k ↔
      ∀ i j, ((chartAt (ModelPi fun i => JetSpace.Model E E' (k i)) p₀ p i).2 0).1 0 =
        ((chartAt (ModelPi fun i => JetSpace.Model E E' (k i)) p₀ p j).2 0).1 0 := by
  -- the components of `p` lie over the charts of `M` and `N` at the ends of those of `p₀`
  have hsrc : ∀ i, p.1 i ∈ (chartAt (JetSpace.Model E E' (k i)) (p₀.1 i)).source := fun i =>
    hp.2 i (mem_univ i)
  have hcomp : ∀ i, chartAt (ModelPi fun i => JetSpace.Model E E' (k i)) p₀ p i =
      chartAt (JetSpace.Model E E' (k i)) (p₀.1 i) (p.1 i) := fun i => rfl
  have key : ∀ i, (p.1 i).ends.2 ∈ (chartAt H' (p₀.1 i).ends.2).source ∧
      ((chartAt (JetSpace.Model E E' (k i)) (p₀.1 i) (p.1 i)).2 0).1 0 =
        (chartAt H' (p₀.1 i).ends.2).extend I' (p.1 i).ends.2 := by
    intro i
    have : Nonempty (JetSpace I I' M N (k i)) := ⟨p.1 i⟩
    obtain ⟨f, x, hfx⟩ := exists_jet_eq I I' (k i) (p.1 i)
    have h := hsrc i
    rw [← hfx] at h ⊢
    obtain ⟨hx, hy, -⟩ := (jet_mem_chartSet_iff I I' (k i) f x
      (chart_mem_maximalAtlas (I := I) (n := ∞) (p₀.1 i).ends.1)
      (chart_mem_maximalAtlas (I := I') (n := ∞) (p₀.1 i).ends.2) univ).1 h
    refine ⟨hy, ?_⟩
    rw [← JetSpace.Model.value_eq]
    exact JetSpace.value_coord_jet I I' (k i) f (chart_mem_maximalAtlas _)
      (chart_mem_maximalAtlas _) hx hy
  have hψ : ∀ i j, chartAt H' (p₀.1 i).ends.2 = chartAt H' (p₀.1 j).ends.2 := fun i j =>
    congrArg (chartAt H') (hp₀ i j)
  simp only [hcomp, (key _).2]
  constructor
  · intro h i j
    rw [hψ i j, h i j]
  · intro h i j
    have hij := h i j
    rw [hψ i j] at hij
    have hi := (key i).1
    rw [hψ i j] at hi
    exact ((chartAt H' (p₀.1 j).ends.2).extend I').injOn
      (by rwa [OpenPartialHomeomorph.extend_source])
      (by rw [OpenPartialHomeomorph.extend_source]; exact (key j).1) hij

end MultijetSmooth

section MultijetDimension

open Module

/-- The source's values for a surface and maps to the plane: `J^{(1,1)}` is a smooth manifold of
dimension `16` and `J^{(1,1,1)}` one of dimension `24`, over the pairs and the triples of distinct
points, of dimensions `4` and `6`. -/
theorem multijetSpace_one_plane_dimension (s : ℕ) :
    IsManifold (ModelWithCorners.pi fun _ : Fin s => 𝓘(ℝ, JetSpace.Model (ℝ × ℝ) (ℝ × ℝ) 1)) ∞
        (MultijetSpace 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) (ℝ × ℝ) fun _ : Fin s => 1) ∧
      finrank ℝ (Fin s → JetSpace.Model (ℝ × ℝ) (ℝ × ℝ) 1) = s * 8 := by
  refine ⟨inferInstance, ?_⟩
  have hfin : ∀ m : Fin (1 + 1),
      Module.Finite ℝ (JetSpace.symMultilinear (ℝ × ℝ) (ℝ × ℝ) m) := by
    intro m
    fin_cases m
    · exact Module.Finite.equiv (symZeroEquiv (ℝ × ℝ) (ℝ × ℝ))
    · exact Module.Finite.equiv (symOneEquiv (ℝ × ℝ) (ℝ × ℝ))
  rw [finrank_pi_fintype]
  simp only [jetSpace_one_plane_dimension.2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]

/-- The models of `J^1` and `J^2` of maps of the plane to the plane are of finite dimension. -/
theorem finite_model_plane :
    Module.Finite ℝ (JetSpace.Model (ℝ × ℝ) (ℝ × ℝ) 1) ∧
      Module.Finite ℝ (JetSpace.Model (ℝ × ℝ) (ℝ × ℝ) 2) := by
  have hfin1 : ∀ m : Fin (1 + 1),
      Module.Finite ℝ (JetSpace.symMultilinear (ℝ × ℝ) (ℝ × ℝ) m) := by
    intro m
    fin_cases m
    · exact Module.Finite.equiv (symZeroEquiv (ℝ × ℝ) (ℝ × ℝ))
    · exact Module.Finite.equiv (symOneEquiv (ℝ × ℝ) (ℝ × ℝ))
  have hfin2 : ∀ m : Fin (2 + 1),
      Module.Finite ℝ (JetSpace.symMultilinear (ℝ × ℝ) (ℝ × ℝ) m) := by
    intro m
    fin_cases m
    · exact Module.Finite.equiv (symZeroEquiv (ℝ × ℝ) (ℝ × ℝ))
    · exact Module.Finite.equiv (symOneEquiv (ℝ × ℝ) (ℝ × ℝ))
    · exact Module.Finite.equiv
        (LinearEquiv.ofBijective (symTwoPlaneEval (ℝ × ℝ)) (symTwoPlaneEval_bijective (ℝ × ℝ))).symm
  exact ⟨inferInstanceAs (Module.Finite ℝ
      ((ℝ × ℝ) × ∀ m : Fin (1 + 1), JetSpace.symMultilinear (ℝ × ℝ) (ℝ × ℝ) m)),
    inferInstanceAs (Module.Finite ℝ
      ((ℝ × ℝ) × ∀ m : Fin (2 + 1), JetSpace.symMultilinear (ℝ × ℝ) (ℝ × ℝ) m))⟩

/-- The source's multijet spaces of a surface and maps to the plane, over a chart: `J^{(1,2)}` is
a smooth manifold of dimension `8 + 14 = 22` and `J^{(2,2)}` one of dimension `14 + 14 = 28`. -/
theorem multijetSpace_two_plane_dimension :
    (IsManifold
        (ModelWithCorners.pi fun i : Fin 2 => 𝓘(ℝ, JetSpace.Model (ℝ × ℝ) (ℝ × ℝ) (![1, 2] i))) ∞
        (MultijetSpace 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) (ℝ × ℝ) ![1, 2]) ∧
      finrank ℝ (∀ i : Fin 2, JetSpace.Model (ℝ × ℝ) (ℝ × ℝ) (![1, 2] i)) = 22) ∧
    (IsManifold (ModelWithCorners.pi fun _ : Fin 2 => 𝓘(ℝ, JetSpace.Model (ℝ × ℝ) (ℝ × ℝ) 2)) ∞
        (MultijetSpace 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) (ℝ × ℝ) fun _ : Fin 2 => 2) ∧
      finrank ℝ (Fin 2 → JetSpace.Model (ℝ × ℝ) (ℝ × ℝ) 2) = 28) := by
  obtain ⟨hM1, hM2⟩ := finite_model_plane
  have hM : ∀ i : Fin 2, Module.Finite ℝ (JetSpace.Model (ℝ × ℝ) (ℝ × ℝ) (![1, 2] i)) := by
    intro i
    fin_cases i
    · exact hM1
    · exact hM2
  refine ⟨⟨inferInstance, ?_⟩, inferInstance, ?_⟩
  · rw [finrank_pi_fintype, Fin.sum_univ_two]
    exact congrArg₂ (· + ·) jetSpace_one_plane_dimension.2 jetSpace_two_plane_dimension.2
  · rw [finrank_pi_fintype]
    simp only [jetSpace_two_plane_dimension.2, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]

end MultijetDimension

end Manifold.JetBundleSanity

/-!
# The jets of maps defined near a point

`RJet` is the set of jets of maps defined near a point, read by the maps they induce on truncated
algebras of germs. On the line it is the jet space of this file (`exists_equiv_rJet_line`).
-/

namespace Manifold.MultijetSanity

open Set Filter Asymptotics
open scoped Manifold ContDiff Topology

/-- A smooth function of the line vanishes to order `r` at `x`, with its derivatives, exactly
when it is `O((s - x) ^ (r + 1))` near `x`. -/
theorem iteratedDeriv_eq_zero_iff_isBigO {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (x : ℝ) (r : ℕ) :
    (∀ m ≤ r, iteratedDeriv m h x = 0) ↔ h =O[𝓝 x] fun s => (s - x) ^ (r + 1) := by
  have hn : ∀ n : ℕ, ContDiff ℝ n h := fun n => hh.of_le (by exact_mod_cast le_top)
  have top : ∀ n : ℕ, (∀ m < n, iteratedDeriv m h x = 0) →
      (fun s => h s - ((n.factorial : ℝ)⁻¹ * iteratedDeriv n h x) * (s - x) ^ n)
        =o[𝓝 x] fun s => (s - x) ^ n := by
    intro n hz
    refine (taylor_isLittleO_univ (x₀ := x) (hn n)).congr_left fun s => ?_
    rw [taylor_within_apply, Finset.sum_eq_single n]
    · rw [iteratedDerivWithin_univ, smul_eq_mul]; ring
    · intro m hm hmn
      rw [iteratedDerivWithin_univ, hz m (by simp at hm; omega), smul_zero]
    · intro hmem; simp at hmem
  constructor
  · intro hz
    have h1 := (top (r + 1) fun m hm => hz m (by omega)).isBigO
    have h2 := (isBigO_refl (fun s => (s - x) ^ (r + 1)) (𝓝 x)).const_mul_left
      (((r + 1).factorial : ℝ)⁻¹ * iteratedDeriv (r + 1) h x)
    simpa using h1.add h2
  · intro hO m hm
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      have h1 : h =o[𝓝 x] fun s => (s - x) ^ m :=
        hO.trans_isLittleO (isLittleO_norm_norm.1 (by
          simpa only [norm_pow] using isLittleO_pow_sub_pow_sub x (Nat.lt_succ_of_le hm)))
      have h2 : (fun s => ((m.factorial : ℝ)⁻¹ * iteratedDeriv m h x) * (s - x) ^ m)
          =o[𝓝 x] fun s => (s - x) ^ m :=
        (h1.sub (top m fun j hj => ih j hj (by omega))).congr_left fun s => by ring
      by_contra hne
      have hc : ((m.factorial : ℝ)⁻¹ * iteratedDeriv m h x) ≠ 0 :=
        mul_ne_zero (inv_ne_zero (by exact_mod_cast m.factorial_ne_zero)) hne
      have h3 := (isLittleO_const_mul_left_iff hc).1 h2
      have h4 : ∀ᶠ s in 𝓝[≠] x, ((fun s : ℝ => (s - x) ^ m) s) ≠ 0 :=
        eventually_nhdsWithin_of_forall fun s hs => pow_ne_zero _ (sub_ne_zero.2 hs)
      exact isLittleO_irrefl h4.frequently (h3.mono nhdsWithin_le_nhds)

open JetGerm RJetSanity in
/-- On the line a jet is the same as a jet of maps defined near the point, read by the induced
maps of truncated germ algebras: two maps have the same `r`-jet in one sense exactly when they
have it in the other. -/
theorem rJet_ofMap_eq_iff_jet_eq (r : ℕ) (f g : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯) (x : ℝ) :
    RJet.ofMap r f x = RJet.ofMap r g x ↔
      jet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) r f x = jet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) r g x := by
  have hf : ContDiff ℝ ∞ f := f.contMDiff.contDiff
  have hg : ContDiff ℝ ∞ g := g.contMDiff.contDiff
  have h1 : RJet.ofMap r f x = RJet.mk r (lineTriple f hf x) := rfl
  have h2 : RJet.ofMap r g x = RJet.mk r (lineTriple g hg x) := rfl
  rw [h1, h2, mk_lineTriple_eq_iff_isBigO, ← iteratedDeriv_eq_zero_iff_isBigO (hf.sub hg),
    jet_line_eq_iff]
  refine forall₂_congr fun m _ => ?_
  rw [show (fun s => f s - g s) = (⇑f - ⇑g) from rfl,
    iteratedDeriv_sub ((hf.of_le (by exact_mod_cast le_top)).contDiffAt)
      ((hg.of_le (by exact_mod_cast le_top)).contDiffAt), sub_eq_zero]

open JetGerm RJetSanity in
/-- The two jet spaces of the line are one: `jet` and `RJet.ofMap` correspond under a bijection,
and every jet of a map defined near a point is the jet of a map defined on the whole line. -/
theorem exists_equiv_rJet_line (r : ℕ) :
    ∃ e : JetSpace 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ r ≃ RJet 𝓘(ℝ, ℝ) ℝ 𝓘(ℝ, ℝ) ℝ r,
      (∀ f x, e (jet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) r f x) = RJet.ofMap r f x) ∧
      ∀ σ, (RJet.source (e σ), RJet.target (e σ)) = σ.ends := by
  let Φ : JetSpace 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ r → RJet 𝓘(ℝ, ℝ) ℝ 𝓘(ℝ, ℝ) ℝ r :=
    Quotient.lift (fun p => RJet.ofMap r p.2 p.1) fun p q h => by
      obtain ⟨x, f⟩ := p; obtain ⟨y, g⟩ := q
      obtain ⟨rfl, ha⟩ := h
      exact (rJet_ofMap_eq_iff_jet_eq r f g x).2 (Quotient.sound ⟨rfl, ha⟩)
  have hΦ : ∀ f x, Φ (jet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) r f x) = RJet.ofMap r f x := fun f x => rfl
  have hb : Function.Bijective Φ := by
    constructor
    · intro a b hab
      obtain ⟨f, x, rfl⟩ := exists_jet_eq 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) r a
      obtain ⟨g, y, rfl⟩ := exists_jet_eq 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) r b
      rw [hΦ, hΦ] at hab
      obtain rfl : x = y := congrArg RJet.source hab
      exact (rJet_ofMap_eq_iff_jet_eq r f g x).1 hab
    · intro j
      obtain ⟨f, hf, t, rfl⟩ := exists_eq_mk_lineTriple r j
      exact ⟨jet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) r ⟨f, hf.contMDiff⟩ t, rfl⟩
  refine ⟨Equiv.ofBijective Φ hb, hΦ, fun σ => ?_⟩
  obtain ⟨f, x, rfl⟩ := exists_jet_eq 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) r σ
  rfl

/-- The coordinates of a `1`-jet hold nothing of order `2`: for `x ↦ x²` that term is `0`. -/
theorem jetCoord_one_sq_order_two :
    (jetCoord 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (OpenPartialHomeomorph.refl ℝ) (OpenPartialHomeomorph.refl ℝ) 1
      (fun x : ℝ => x ^ 2) 0).2 2 = 0 := by
  simp [jetCoord]

end Manifold.MultijetSanity

namespace GenericMap.FlagChartSanity

open Set Filter
open scoped ContDiff Topology

/-- The identity is a flag chart at every point. -/
theorem isFlagChartAt_id (b : Fin 3 → ℝ) : IsFlagChartAt id b :=
  { contDiffOn := ⟨univ, univ_mem, contDiffOn_id⟩
    hasFDerivAt := ⟨ContinuousLinearEquiv.refl ℝ _, hasFDerivAt_id b⟩
    comp_two := fun _ _ h => h
    comp_one := fun _ _ h _ => h
    pos := fun i => by rw [fderiv_id]; simp }

/-- A linear change of coordinates that is triangular for `ℝ² × I → ℝ × I → I`, with positive
diagonal, is a flag chart. -/
theorem isFlagChartAt_shear (b : Fin 3 → ℝ) :
    IsFlagChartAt (fun y => ![2 * y 0 + y 1 - y 2, 3 * y 1 + y 2, y 2]) b := by
  let f : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun y => ![2 * y 0 + y 1 - y 2, 3 * y 1 + y 2, y 2]
      map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c y => by ext i; fin_cases i <;> simp <;> ring }
  have hf : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro y h
    have h0 : 2 * y 0 + y 1 - y 2 = 0 := congrFun h 0
    have h1 : 3 * y 1 + y 2 = 0 := congrFun h 1
    have h2 : y 2 = 0 := congrFun h 2
    ext i; fin_cases i <;> simp <;> linarith
  let e : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) :=
    (LinearEquiv.ofInjectiveEndo f hf).toContinuousLinearEquiv
  have he : (fun y : Fin 3 → ℝ => ![2 * y 0 + y 1 - y 2, 3 * y 1 + y 2, y 2]) = ⇑e := rfl
  rw [he]
  refine ⟨⟨univ, univ_mem, e.contDiff.contDiffOn⟩, ⟨e, e.hasFDerivAt⟩, fun y y' h => ?_,
    fun y y' h h' => ?_, fun i => ?_⟩
  · exact h
  · show 3 * y 1 + y 2 = 3 * y' 1 + y' 2
    rw [h, h']
  · rw [e.hasFDerivAt.fderiv]
    show 0 < f (Pi.single i 1) i
    fin_cases i <;> simp [f]

/-- A change of coordinates that is not linear and changes time: `t ↦ 5 t + 7` on `I`. -/
theorem isFlagChartAt_quadratic :
    IsFlagChartAt (fun y => ![2 * y 0 + y 1 ^ 2, 3 * y 1 + y 2 ^ 2, 5 * y 2 + 7]) 0 := by
  let f : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun y => ![2 * y 0, 3 * y 1, 5 * y 2]
      map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c y => by ext i; fin_cases i <;> simp <;> ring }
  have hf : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro y h
    have h0 : 2 * y 0 = 0 := congrFun h 0
    have h1 : 3 * y 1 = 0 := congrFun h 1
    have h2 : 5 * y 2 = 0 := congrFun h 2
    ext i; fin_cases i <;> simp <;> linarith
  let e : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) :=
    (LinearEquiv.ofInjectiveEndo f hf).toContinuousLinearEquiv
  have hp : ∀ i : Fin 3, HasFDerivAt (fun y : Fin 3 → ℝ => y i)
      (ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ) 0 :=
    fun i => hasFDerivAt_apply i 0
  have hd : HasFDerivAt (fun y : Fin 3 → ℝ =>
      ![2 * y 0 + y 1 ^ 2, 3 * y 1 + y 2 ^ 2, 5 * y 2 + 7]) (e : _ →L[ℝ] _) 0 := by
    refine hasFDerivAt_pi'.2 fun i => ?_
    fin_cases i
    · exact (((hp 0).const_mul 2).add ((hp 1).pow 2)).congr_fderiv
        (ContinuousLinearMap.ext fun v => by simp [e, f])
    · exact (((hp 1).const_mul 3).add ((hp 2).pow 2)).congr_fderiv
        (ContinuousLinearMap.ext fun v => by simp [e, f])
    · exact (((hp 2).const_mul 5).add_const 7).congr_fderiv
        (ContinuousLinearMap.ext fun v => by simp [e, f])
  refine ⟨⟨univ, univ_mem, (contDiff_pi.2 fun i => ?_).contDiffOn⟩, ⟨e, hd⟩, fun y y' h => ?_,
    fun y y' h h' => ?_, fun i => ?_⟩
  · fin_cases i <;> simp <;> fun_prop
  · simp [h]
  · simp [h, h']
  · rw [hd.fderiv]
    show 0 < f (Pi.single i 1) i
    fin_cases i <;> simp [f]

/-- The derivative of a component that is constant along a line vanishes on its direction. -/
theorem fderiv_apply_eq_zero {ψ : (Fin 3 → ℝ) → Fin 3 → ℝ} {b v : Fin 3 → ℝ} {i : Fin 3}
    (hd : DifferentiableAt ℝ ψ b) (hc : ∀ t : ℝ, ψ (b + t • v) i = ψ b i) :
    fderiv ℝ ψ b v i = 0 := by
  have h : HasFDerivAt (fun y => ψ y i) ((ContinuousLinearMap.proj i).comp (fderiv ℝ ψ b))
      (b + (0 : ℝ) • v) := by
    rw [zero_smul, add_zero]; exact hasFDerivAt_pi'.1 hd.hasFDerivAt i
  have hl : HasDerivAt (fun t : ℝ => b + t • v) v 0 :=
    (hasDerivAt_const_add_iff b).2
      (by simpa using HasDerivAt.smul_const (hasDerivAt_id (0 : ℝ)) v)
  have h' : HasDerivAt (fun t : ℝ => ψ (b + t • v) i) (fderiv ℝ ψ b v i) 0 := by
    simpa [Function.comp_def] using HasFDerivAt.comp_hasDerivAt (0 : ℝ) h hl
  exact h'.unique (by simpa only [hc] using hasDerivAt_const (0 : ℝ) (ψ b i))

/-- Changes of coordinates compatible with the two projections compose. -/
theorem isFlagChartAt_comp {ψ χ : (Fin 3 → ℝ) → Fin 3 → ℝ} {b : Fin 3 → ℝ}
    (hψ : IsFlagChartAt ψ b) (hχ : IsFlagChartAt χ (ψ b)) : IsFlagChartAt (χ ∘ ψ) b := by
  obtain ⟨U, hU, hs⟩ := hψ.contDiffOn
  obtain ⟨W, hW, hs'⟩ := hχ.contDiffOn
  obtain ⟨e, he⟩ := hψ.hasFDerivAt
  obtain ⟨e', he'⟩ := hχ.hasFDerivAt
  refine ⟨⟨U ∩ ψ ⁻¹' W, inter_mem hU ((hs.continuousOn.continuousAt hU).preimage_mem_nhds hW),
      hs'.comp (hs.mono inter_subset_left) fun y hy => hy.2⟩,
    ⟨e.trans e', he'.comp b he⟩,
    fun y y' h => hχ.comp_two _ _ (hψ.comp_two _ _ h),
    fun y y' h h' => hχ.comp_one _ _ (hψ.comp_one _ _ h h') (hψ.comp_two _ _ h'), fun i => ?_⟩
  rw [fderiv_comp b he'.differentiableAt he.differentiableAt]
  have ev : ∀ v : Fin 3 → ℝ, fderiv ℝ χ (ψ b) v i =
      v 0 * fderiv ℝ χ (ψ b) (Pi.single 0 1) i + v 1 * fderiv ℝ χ (ψ b) (Pi.single 1 1) i +
        v 2 * fderiv ℝ χ (ψ b) (Pi.single 2 1) i := fun v => by
    conv_lhs => rw [pi_eq_sum_univ' v]
    simp [Fin.sum_univ_three]
  show 0 < fderiv ℝ χ (ψ b) (fderiv ℝ ψ b (Pi.single i 1)) i
  rw [ev]
  have a20 := fderiv_apply_eq_zero (v := Pi.single 0 1) (i := 2) he'.differentiableAt
    fun t => hχ.comp_two _ _ (by simp)
  have a21 := fderiv_apply_eq_zero (v := Pi.single 1 1) (i := 2) he'.differentiableAt
    fun t => hχ.comp_two _ _ (by simp)
  have a10 := fderiv_apply_eq_zero (v := Pi.single 0 1) (i := 1) he'.differentiableAt
    fun t => hχ.comp_one _ _ (by simp) (by simp)
  have b20 := fderiv_apply_eq_zero (v := Pi.single 0 1) (i := 2) he.differentiableAt
    fun t => hψ.comp_two _ _ (by simp)
  have b21 := fderiv_apply_eq_zero (v := Pi.single 1 1) (i := 2) he.differentiableAt
    fun t => hψ.comp_two _ _ (by simp)
  have b10 := fderiv_apply_eq_zero (v := Pi.single 0 1) (i := 1) he.differentiableAt
    fun t => hψ.comp_one _ _ (by simp) (by simp)
  have p := hψ.pos i
  have q := hχ.pos i
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at p q ⊢
  · simpa only [b10, b20, zero_mul, add_zero] using mul_pos p q
  · simpa only [a10, b21, zero_mul, mul_zero, zero_add, add_zero] using mul_pos p q
  · simpa only [a20, a21, zero_mul, mul_zero, zero_add] using mul_pos p q

/-- Exchanging the coordinates of the plane does not cover a change of coordinates of `ℝ × I`. -/
theorem not_isFlagChartAt_swap :
    ¬ IsFlagChartAt (fun y => ![y 1, y 0, y 2]) 0 := fun h => by
  have := h.comp_one ![1, 0, 0] 0 (by simp) (by simp)
  simp at this

/-- A shear of the plane along the fibre of `ℝ² → ℝ`, with diagonal partials `1`, does not cover a
change of coordinates of `ℝ × I`. -/
theorem not_isFlagChartAt_planeShear :
    ¬ IsFlagChartAt (fun y => ![y 0, y 1 + y 0, y 2]) 0 := fun h => by
  have := h.comp_one ![1, 0, 0] 0 (by simp) (by simp)
  simp at this

/-- A shear of time by the plane, with diagonal partials `1`, does not cover a change of
coordinates of `I`. -/
theorem not_isFlagChartAt_timeShear :
    ¬ IsFlagChartAt (fun y => ![y 0, y 1, y 2 + y 1]) 0 := fun h => by
  have := h.comp_two ![0, 1, 0] 0 (by simp)
  simp at this

/-- Reflection reverses orientations. -/
theorem not_isFlagChartAt_neg : ¬ IsFlagChartAt (fun y => -y) 0 := fun h => by
  have := h.pos 0
  rw [fderiv_fun_neg, fderiv_fun_id] at this
  simp at this
  linarith

/-- `t ↦ t + t|t|` has derivative `1 + 2|t|`. -/
theorem hasDerivAt_kink (t : ℝ) : HasDerivAt (fun s : ℝ => s + s * |s|) (1 + 2 * |t|) t := by
  refine (hasDerivAt_id t).add ?_
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have h1 : HasDerivAt (fun s : ℝ => -(s * s)) (2 * |t|) t := by
      refine (((hasDerivAt_id t).mul (hasDerivAt_id t)).neg).congr_deriv ?_
      rw [abs_of_neg ht]; simp; ring
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [eventually_lt_nhds ht] with s hs
    rw [abs_of_neg hs]; ring
  · simp only [abs_zero, mul_zero]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have h0 : Tendsto (fun s : ℝ => |s|) (𝓝[≠] 0) (𝓝 0) := by
      simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    refine h0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs : s ≠ 0 := hs
    simp [hs]
  · have h1 : HasDerivAt (fun s : ℝ => s * s) (2 * |t|) t := by
      refine ((hasDerivAt_id t).mul (hasDerivAt_id t)).congr_deriv ?_
      rw [abs_of_pos ht]; simp; ring
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds ht] with s hs
    rw [abs_of_pos hs]

/-- Coordinates with invertible derivative but a jump in a second derivative are not smooth, so not
a flag chart. -/
theorem not_isFlagChartAt_kink :
    ¬ IsFlagChartAt (fun y => ![y 0, y 1, y 2 + y 2 * |y 2|]) 0 := fun h => by
  obtain ⟨U, hU, hd⟩ := h.contDiffOn
  have h2 : ContDiffAt ℝ 2 (fun t : ℝ => t + t * |t|) 0 := by
    have hl : ContDiffAt ℝ 2 (fun t : ℝ => ![(0 : ℝ), 0, t]) 0 :=
      contDiffAt_pi.2 fun i => by fin_cases i <;> simp <;> fun_prop
    have hψ : ContDiffAt ℝ 2 (fun y : Fin 3 → ℝ => ![y 0, y 1, y 2 + y 2 * |y 2|])
        ![(0 : ℝ), 0, 0] := by
      have h0 : ![(0 : ℝ), 0, 0] = 0 := by ext i; fin_cases i <;> rfl
      rw [h0]
      exact (hd.contDiffAt hU).of_le (WithTop.coe_le_coe.2 le_top)
    have hc := contDiffAt_pi.1 (ContDiffAt.comp (0 : ℝ) hψ hl) 2
    exact hc
  have h1 : DifferentiableAt ℝ (fun t => fderiv ℝ (fun t : ℝ => t + t * |t|) t 1) 0 :=
    ((h2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).clm_apply
      (differentiableAt_const _)
  have e : (fun t => fderiv ℝ (fun t : ℝ => t + t * |t|) t 1) = fun t => 1 + 2 * |t| :=
    funext fun t => (hasDerivAt_kink t).deriv
  rw [e] at h1
  have : DifferentiableAt ℝ (fun t : ℝ => ((1 + 2 * |t|) - 1) / 2) 0 :=
    (h1.sub_const 1).div_const 2
  exact not_differentiableAt_abs_zero (by simpa using this)

end GenericMap.FlagChartSanity
