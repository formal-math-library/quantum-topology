import Canon.Geometry.Manifold.Euclidean.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.RingTheory.Artinian.Module

open scoped ContDiff
open Set Filter Topology

namespace CoordinateSpace

variable {A B : Type*}

/-- The straight path `t ↦ x + t v` through `x` in `ℝ^A`. -/
noncomputable def straightPath (x v : A → ℝ) : SmoothPath (univ : Set (A → ℝ)) x where
  ε := 1
  ε_pos := one_pos
  toFun t := x + t • v
  smoothOn a := by
    show ContDiffOn ℝ ∞ (fun t : ℝ => x a + t * v a) _
    exact (contDiff_const.add (contDiff_id.mul contDiff_const)).contDiffOn
  mapsTo _ _ := mem_univ _
  map_zero := by simp

/-- The local parametrization of a subset of `ℝ^A` with at most one point by `ℝ⁰`. -/
noncomputable def pointParam {M : Set (A → ℝ)} [Subsingleton M] (x : M) :
    LocalParametrization M 0 where
  toOpenPartialHomeomorph :=
    (@Homeomorph.homeomorphOfUnique (Fin 0 → ℝ) M _ _ _
      ⟨⟨x⟩, fun _ => Subsingleton.elim _ _⟩).toOpenPartialHomeomorph
  smoothOn a := (contDiffOn_const (c := (x : A → ℝ) a)).congr fun _ _ =>
    congrFun (congrArg Subtype.val (Subsingleton.elim _ x)) a
  linearIndependent _ _ := linearIndependent_empty_type

/-- Every map on `ℝ⁰` is smooth. -/
theorem smoothOn_of_fin_zero (g : (Fin 0 → ℝ) → B → ℝ) (W : Set (Fin 0 → ℝ)) : SmoothOn g W :=
  fun b => (contDiffOn_const (c := g 0 b)).congr fun u _ => by rw [Subsingleton.elim u 0]

/-- A subset of `ℝ^A` with at most one point is a smooth `0`-manifold. -/
theorem isSmoothManifold_of_subsingleton {M : Set (A → ℝ)} [Subsingleton M] :
    IsSmoothManifold M 0 :=
  fun x hx => ⟨pointParam ⟨x, hx⟩, mem_univ _⟩

/-- The canonical map of a family of functions on a point has a one-point image. -/
theorem subsingleton_range_unit (F : Set (Unit → ℝ)) :
    Subsingleton (range (canonicalEmbedding F)) :=
  ⟨by rintro ⟨_, ⟨⟩, rfl⟩ ⟨_, ⟨⟩, rfl⟩; rfl⟩

/-- The straight path `t ↦ x + t v` has velocity `v`. -/
theorem straightPath_velocity (x v : A → ℝ) : (straightPath x v).velocity = v := by
  funext a
  have h := ((hasDerivAt_id' (x := (0 : ℝ))).mul_const (v a)).const_add (x a)
  show deriv (fun t : ℝ => x a + t * v a) 0 = v a
  exact h.deriv.trans (one_mul _)

/-- The tangent space of `ℝ^A` at any point is `ℝ^A`. -/
theorem tangentSpace_univ (x : A → ℝ) : tangentSpace (univ : Set (A → ℝ)) x = univ :=
  eq_univ_of_forall fun v => ⟨straightPath x v, straightPath_velocity x v⟩

/-- The tangent manifold of `ℝ^A` is all of `ℝ^A × ℝ^A`. -/
theorem tangentManifold_univ : tangentManifold (univ : Set (A → ℝ)) = univ :=
  eq_univ_of_forall fun _ => ⟨mem_univ _, by rw [tangentSpace_univ]; exact mem_univ _⟩

/-- The tangent space of a point `{x}` at `x` is `{0}`. -/
theorem tangentSpace_singleton (x : A → ℝ) : tangentSpace ({x} : Set (A → ℝ)) x = {0} := by
  ext v
  constructor
  · rintro ⟨p, rfl⟩
    funext a
    have hc : (fun t => p.toFun t a) =ᶠ[𝓝 0] fun _ => x a := by
      filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr p.ε_pos) p.ε_pos] with t ht
      exact congrFun (mem_singleton_iff.mp (p.mapsTo ht)) a
    show deriv (fun t => p.toFun t a) 0 = 0
    rw [hc.deriv_eq]
    exact deriv_const _ _
  · rintro rfl
    exact ⟨⟨1, one_pos, fun _ => x, fun _ => contDiffOn_const, fun _ _ => mem_singleton x, rfl⟩,
      funext fun a => deriv_const _ _⟩

/-- The tangent manifold of a point `{x}` is the single pair `(x, 0)`. -/
theorem tangentManifold_singleton (x : A → ℝ) :
    tangentManifold ({x} : Set (A → ℝ)) = {p | p ∘ Sum.inl = x ∧ p ∘ Sum.inr = 0} := by
  ext p
  simp only [tangentManifold, mem_ofPred_eq, mem_singleton_iff]
  constructor
  · rintro ⟨h1, h2⟩
    rw [h1, tangentSpace_singleton] at h2
    exact ⟨h1, mem_singleton_iff.mp h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rw [h1, tangentSpace_singleton, h2]
    exact mem_singleton _

/-- On a smooth manifold `M ⊆ ℝ^A`, the inclusion `M ↪ ℝ^A` is smooth at every point. -/
theorem smoothAt_val {M : Set (A → ℝ)} {n : ℕ} (hM : IsSmoothManifold M n) (x : M) :
    SmoothAt M (fun y => (y : A → ℝ)) x := by
  obtain ⟨φ, hx⟩ := hM x x.2
  exact ⟨n, φ, hx, φ.source, φ.open_source, φ.toOpenPartialHomeomorph.map_target hx,
    subset_rfl, φ.smoothOn⟩

/-- A map smooth at `x` is continuous at `x` (coordinatewise). -/
theorem SmoothAt.continuousAt {M : Set (A → ℝ)} {f : M → B → ℝ} {x : M} (h : SmoothAt M f x)
    (b : B) : ContinuousAt (fun y => f y b) x := by
  obtain ⟨n, φ, hx, W, hW, hxW, -, hf⟩ := h
  have h1 : ContinuousAt (fun u => f (φ.toOpenPartialHomeomorph u) b) (φ.chart x) :=
    (hf b).continuousOn.continuousAt (hW.mem_nhds hxW)
  have h2 : ContinuousAt φ.chart x := φ.toOpenPartialHomeomorph.continuousAt_symm hx
  refine (h1.comp h2).congr ?_
  filter_upwards [φ.toOpenPartialHomeomorph.open_target.mem_nhds hx] with y hy
  simp only [Function.comp_apply]
  rw [show φ.toOpenPartialHomeomorph (φ.chart y) = y from
    φ.toOpenPartialHomeomorph.right_inv hy]

/-- On a smooth manifold `M ⊆ ℝ^A`, the inclusion `M ↪ ℝ^A` is smooth. -/
theorem smooth_val {M : Set (A → ℝ)} {n : ℕ} (hM : IsSmoothManifold M n) :
    ∀ x, SmoothAt M (fun y => (y : A → ℝ)) x :=
  smoothAt_val hM

/-- Smooth maps are continuous. -/
theorem continuous_of_smoothAt {M : Set (A → ℝ)} {f : M → B → ℝ} (h : ∀ x, SmoothAt M f x) :
    Continuous f :=
  continuous_pi fun b => continuous_iff_continuousAt.mpr fun x => (h x).continuousAt b

/-- On a subset of `ℝ^A` with at most one point (a `0`-manifold), every map is smooth at every
point. -/
theorem smoothAt_of_subsingleton {M : Set (A → ℝ)} [Subsingleton M] (f : M → B → ℝ) (x : M) :
    SmoothAt M f x :=
  ⟨0, pointParam x, mem_univ _, univ, isOpen_univ, mem_univ _, subset_univ _,
    smoothOn_of_fin_zero _ _⟩

/-- On a subset of `ℝ^A` with at most one point (a `0`-manifold), every map is smooth. -/
theorem smooth_of_subsingleton {M : Set (A → ℝ)} [Subsingleton M] (f : M → B → ℝ) :
    ∀ x, SmoothAt M f x :=
  smoothAt_of_subsingleton f

/-- The coordinate functions of `ℝ^A` are smooth on a manifold `M ⊆ ℝ^A` and factor through the
canonical embedding: `x_a = i(x)(y ↦ y_a)`. -/
theorem exists_coord_canonicalEmbedding {M : Set (A → ℝ)} {n : ℕ} (hM : IsSmoothManifold M n)
    (a : A) : ∃ f : smoothFunctions M,
      ∀ x : M, canonicalEmbedding (smoothFunctions M) x f = (x : A → ℝ) a := by
  refine ⟨⟨fun y => (y : A → ℝ) a, fun x => ?_⟩, fun _ => rfl⟩
  obtain ⟨m, φ, hx, W, hW, hxW, hWs, hf⟩ := smoothAt_val hM x
  exact ⟨m, φ, hx, W, hW, hxW, hWs, fun _ => hf a⟩

/-- The canonical map of a smooth manifold into `ℝ^F`, `F = C^∞(M, ℝ)`, is injective. -/
theorem canonicalEmbedding_injective {M : Set (A → ℝ)} {n : ℕ} (hM : IsSmoothManifold M n) :
    Function.Injective (canonicalEmbedding (smoothFunctions M)) := by
  intro x y hxy
  apply Subtype.ext
  funext a
  obtain ⟨f, hf⟩ := exists_coord_canonicalEmbedding hM a
  rw [← hf x, ← hf y, hxy]

/-- The step function `y ↦ [y₀ = 0]` on `ℝ¹` is not a smooth function. -/
theorem step_not_mem_smoothFunctions :
    (fun y : (univ : Set (Fin 1 → ℝ)) => if (y : Fin 1 → ℝ) 0 = 0 then (1 : ℝ) else 0) ∉
      smoothFunctions (univ : Set (Fin 1 → ℝ)) := by
  intro h
  have hs : ∀ x, SmoothAt (univ : Set (Fin 1 → ℝ))
      (fun y (_ : Unit) => if (y : Fin 1 → ℝ) 0 = 0 then (1 : ℝ) else 0) x := h
  have hc : ContinuousAt
      (fun y : (univ : Set (Fin 1 → ℝ)) => if (y : Fin 1 → ℝ) 0 = 0 then (1 : ℝ) else 0)
      ⟨0, mem_univ _⟩ :=
    (hs ⟨0, mem_univ _⟩).continuousAt ()
  have hι : Continuous fun t : ℝ => (⟨fun _ => t, mem_univ _⟩ : (univ : Set (Fin 1 → ℝ))) :=
    (continuous_pi fun _ => continuous_id).subtype_mk _
  have h2 : ContinuousAt (fun t : ℝ => if t = 0 then (1 : ℝ) else 0) 0 :=
    hc.comp_of_eq (x := (0 : ℝ)) hι.continuousAt rfl
  have h4 : Tendsto (fun t : ℝ => if t = 0 then (1 : ℝ) else 0) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t ht => (if_neg ht).symm)
  have h5 := tendsto_nhds_unique (h2.tendsto.mono_left nhdsWithin_le_nhds) h4
  simp at h5

/-- The step function `y ↦ [y₀ = 0]` on `ℝ¹` is not smooth at the origin, although its value at
the origin alone is a number: smoothness at a point is a condition on a whole neighbourhood of the
point in a parametrization, not on the point. -/
theorem not_smoothAt_step :
    ¬ SmoothAt (univ : Set (Fin 1 → ℝ))
      (fun (y : (univ : Set (Fin 1 → ℝ))) (_ : Unit) =>
        if (y : Fin 1 → ℝ) 0 = 0 then (1 : ℝ) else 0) ⟨0, mem_univ _⟩ := by
  intro hs
  have hc : ContinuousAt
      (fun y : (univ : Set (Fin 1 → ℝ)) => if (y : Fin 1 → ℝ) 0 = 0 then (1 : ℝ) else 0)
      ⟨0, mem_univ _⟩ :=
    hs.continuousAt ()
  have hι : Continuous fun t : ℝ => (⟨fun _ => t, mem_univ _⟩ : (univ : Set (Fin 1 → ℝ))) :=
    (continuous_pi fun _ => continuous_id).subtype_mk _
  have h2 : ContinuousAt (fun t : ℝ => if t = 0 then (1 : ℝ) else 0) 0 :=
    hc.comp_of_eq (x := (0 : ℝ)) hι.continuousAt rfl
  have h4 : Tendsto (fun t : ℝ => if t = 0 then (1 : ℝ) else 0) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t ht => (if_neg ht).symm)
  have h5 := tendsto_nhds_unique (h2.tendsto.mono_left nhdsWithin_le_nhds) h4
  simp at h5

/-- On a subset of `ℝ^A` with at most one point (a `0`-manifold), every real function is smooth:
`C^∞(M, ℝ)` is all of `ℝ^M`. -/
theorem smoothFunctions_of_subsingleton {M : Set (A → ℝ)} [Subsingleton M] :
    smoothFunctions M = univ :=
  eq_univ_of_forall fun _ => smooth_of_subsingleton _

/-- On a point, every family of functions is a basis for a smoothness structure. -/
theorem isSmoothnessBasis_unit (F : Set (Unit → ℝ)) : IsSmoothnessBasis F := by
  have := subsingleton_range_unit F
  exact ⟨fun x y _ => Subsingleton.elim x y, 0, isSmoothManifold_of_subsingleton⟩

/-- The empty family on the two-point set `Bool` separates no points: it is no basis. -/
theorem not_isSmoothnessBasis_bool_empty : ¬ IsSmoothnessBasis (∅ : Set (Bool → ℝ)) := by
  intro h
  have := @h.1 true false (funext fun f => absurd f.2 (notMem_empty _))
  exact absurd this (by decide)

/-- On a point, the family of all real functions is a smoothness structure. -/
theorem isSmoothnessStructure_unit_univ : IsSmoothnessStructure (univ : Set (Unit → ℝ)) := by
  have := subsingleton_range_unit (univ : Set (Unit → ℝ))
  refine ⟨isSmoothnessBasis_unit _, Eq.symm (eq_univ_of_forall fun f => ?_)⟩
  exact ⟨fun _ => f (), smooth_of_subsingleton _, funext fun _ => rfl⟩

/-- On a point, the empty family is a basis but not a smoothness structure: the constant
functions are smooth. -/
theorem not_isSmoothnessStructure_unit_empty : ¬ IsSmoothnessStructure (∅ : Set (Unit → ℝ)) := by
  rintro ⟨-, h⟩
  have := subsingleton_range_unit (∅ : Set (Unit → ℝ))
  have hne : ((fun g => g ∘ rangeFactorization (canonicalEmbedding (∅ : Set (Unit → ℝ)))) ''
      smoothFunctions (range (canonicalEmbedding (∅ : Set (Unit → ℝ))))).Nonempty :=
    ⟨_, mem_image_of_mem _ (smooth_of_subsingleton fun _ (_ : Unit) => (0 : ℝ))⟩
  rw [← h] at hne
  exact not_nonempty_empty hne

/-- The identity parametrization of `ℝⁿ = univ ⊆ ℝ^(Fin n)` by `ℝⁿ`. -/
noncomputable def idParam_prepWitness (n : ℕ) :
    LocalParametrization (univ : Set (Fin n → ℝ)) n where
  toOpenPartialHomeomorph := (Homeomorph.Set.univ (Fin n → ℝ)).symm.toOpenPartialHomeomorph
  smoothOn a := (contDiff_apply ℝ ℝ a).contDiffOn
  linearIndependent u _ := by
    convert (Pi.basisFun ℝ (Fin n)).linearIndependent using 1
    funext i a
    rw [Pi.basisFun_apply]
    show fderiv ℝ (fun w : Fin n → ℝ => w a) u (Pi.single i 1) = _
    rw [(hasFDerivAt_apply (𝕜 := ℝ) a u).fderiv]
    rfl

/-- The reflection `x ↦ -x` of the line `ℝ¹ = univ ⊆ ℝ^(Fin 1)`, as a diffeomorphism of
`ℝ¹` onto itself: it is its own inverse, and it is smooth along the identity parametrization.
Original citation: Milnor, Stasheff, Characteristic Classes, §1.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297.
Catalogue: ht-def-diffeomorphism. -/
noncomputable def reflection_prepWitness :
    (univ : Set (Fin 1 → ℝ)) ≃ (univ : Set (Fin 1 → ℝ)) where
  toFun x := ⟨-(x : Fin 1 → ℝ), mem_univ _⟩
  invFun x := ⟨-(x : Fin 1 → ℝ), mem_univ _⟩
  left_inv _ := Subtype.ext (neg_neg _)
  right_inv _ := Subtype.ext (neg_neg _)

/-- The bijection `reflection_prepWitness` and its inverse are smooth. -/
theorem reflection_prepWitness_smooth :
    (∀ x, SmoothAt (univ : Set (Fin 1 → ℝ)) (fun z => (reflection_prepWitness z).1) x) ∧
      ∀ y, SmoothAt (univ : Set (Fin 1 → ℝ)) (fun z => (reflection_prepWitness.symm z).1) y :=
  ⟨fun _ => ⟨1, idParam_prepWitness 1, mem_univ _, univ, isOpen_univ, mem_univ _,
      subset_univ _, fun a => (contDiff_apply ℝ ℝ a).neg.contDiffOn⟩,
    fun _ => ⟨1, idParam_prepWitness 1, mem_univ _, univ, isOpen_univ, mem_univ _,
      subset_univ _, fun a => (contDiff_apply ℝ ℝ a).neg.contDiffOn⟩⟩

/-- The reflection is not the identity: it sends `1` to `-1`.
Catalogue: ht-def-diffeomorphism. -/
theorem reflection_prepWitness_ne_refl :
    reflection_prepWitness ≠ Equiv.refl _ := by
  intro h
  have := congrArg (fun e : (univ : Set (Fin 1 → ℝ)) ≃ (univ : Set (Fin 1 → ℝ)) =>
    ((e ⟨fun _ => 1, mem_univ _⟩ : (univ : Set (Fin 1 → ℝ))) : Fin 1 → ℝ) 0) h
  norm_num [reflection_prepWitness] at this

end CoordinateSpace

open scoped ContDiff
open Set Filter Topology

namespace EuclideanTerms

open CoordinateSpace

/-- The line `ℝ¹ = univ ⊆ ℝ^(Fin 1)`. -/
abbrev Line : Set (Fin 1 → ℝ) := univ

/-- Check (set-level composite): the bijection underlying the reflection, composed with itself,
is the identity of `ℝ¹`. -/
theorem reflection_trans_self :
    reflection_prepWitness.trans reflection_prepWitness = Equiv.refl Line := by
  ext x a
  simp [reflection_prepWitness]

/-- The reflection moves a point: it is no identity map. -/
theorem reflection_moves_one :
    ((reflection_prepWitness ⟨fun _ => 1, mem_univ _⟩ : Line) : Fin 1 → ℝ) 0 = -1 := by
  simp [reflection_prepWitness]

/-- The cube map `x ↦ x³` of `ℝ¹`. -/
def cube (x : Line) : Line := ⟨fun a => (x : Fin 1 → ℝ) a ^ 3, mem_univ _⟩

/-- The cube map of `ℝ¹` is smooth. -/
theorem smooth_cube : ∀ y, SmoothAt Line (fun x => ((cube x : Line) : Fin 1 → ℝ)) y := fun _ =>
  ⟨1, idParam_prepWitness 1, mem_univ _, univ, isOpen_univ, mem_univ _, subset_univ _,
    fun a => ((contDiff_apply ℝ ℝ a).pow 3).contDiffOn⟩

/-- The cube map of `ℝ¹` is a bijection. -/
theorem bijective_cube : Function.Bijective cube := by
  have hodd : Odd 3 := by decide
  constructor
  · intro x y h
    apply Subtype.ext
    funext a
    exact (hodd.strictMono_pow (R := ℝ)).injective (congrFun (congrArg Subtype.val h) a)
  · intro y
    have hs : Function.Surjective fun t : ℝ => t ^ 3 :=
      (continuous_pow 3).surjective (tendsto_pow_atTop (by norm_num))
        (by
          have h := (tendsto_pow_atTop (α := ℝ) (n := 3) (by norm_num)).comp tendsto_neg_atBot_atTop
          refine tendsto_neg_atTop_atBot.comp h |>.congr fun t => ?_
          simp [Function.comp, Odd.neg_pow hodd])
    obtain ⟨t, ht⟩ := hs ((y : Fin 1 → ℝ) 0)
    refine ⟨⟨fun _ => t, mem_univ _⟩, Subtype.ext (funext fun a => ?_)⟩
    rw [Subsingleton.elim a 0]
    exact ht

/-- The point `0` of the line. -/
abbrev lineZero : Line := ⟨0, mem_univ _⟩

/-- No cube root of a local parametrization of `ℝ¹` about `0` is differentiable at `0`: if
`g³` is the coordinate of `φ`, then `g` is not differentiable at the chart point of `0`. -/
theorem no_differentiable_cbrt {n : ℕ} (φ : LocalParametrization Line n)
    (hy0 : lineZero ∈ φ.target) (g : (Fin n → ℝ) → ℝ)
    (hcube : ∀ u, g u ^ 3 = ((φ.toOpenPartialHomeomorph u : Line) : Fin 1 → ℝ) 0)
    (hgd : DifferentiableAt ℝ g (φ.chart lineZero)) : False := by
  set y0 := lineZero
  set u0 := φ.chart y0
  have hφu0 : φ.toOpenPartialHomeomorph u0 = y0 := φ.toOpenPartialHomeomorph.right_inv hy0
  have hWs : u0 ∈ φ.source := φ.toOpenPartialHomeomorph.map_target hy0
  have hg0 : g u0 = 0 := by
    have h : g u0 ^ 3 = 0 := by
      rw [hcube, hφu0]
      rfl
    exact pow_eq_zero_iff (n := 3) (by norm_num) |>.mp h
  have hfun : (fun w => ((φ.toOpenPartialHomeomorph w : Line) : Fin 1 → ℝ) 0) =
      fun w => g w ^ 3 := funext fun w => (hcube w).symm
  have hzero : ∀ i : Fin n,
      partialDeriv (fun w => ((φ.toFun w : Line) : Fin 1 → ℝ)) i u0 = 0 := by
    intro i
    funext a
    rw [Subsingleton.elim a 0]
    show fderiv ℝ (fun w => ((φ.toOpenPartialHomeomorph w : Line) : Fin 1 → ℝ) 0) u0
      (Pi.single i 1) = 0
    have hd := (hasDerivAt_pow 3 (g u0)).comp_hasFDerivAt u0 hgd.hasFDerivAt
    rw [hfun, show (fun w => g w ^ 3) = (fun x : ℝ => x ^ 3) ∘ g from rfl, hd.fderiv, hg0]
    simp
  have hli := φ.linearIndependent u0 hWs
  cases n with
  | succ m => exact hli.ne_zero 0 (hzero 0)
  | zero =>
    have htgt : φ.target ⊆ {y0} := by
      intro y hy
      have := φ.toOpenPartialHomeomorph.right_inv hy
      rw [mem_singleton_iff]
      calc y = φ.toOpenPartialHomeomorph (φ.toOpenPartialHomeomorph.symm y) := this.symm
        _ = φ.toOpenPartialHomeomorph u0 := congrArg _ (Subsingleton.elim _ _)
        _ = y0 := hφu0
    have hopen : IsOpen ({y0} : Set Line) := by
      have : φ.target = {y0} := Subset.antisymm htgt (singleton_subset_iff.mpr hy0)
      exact this ▸ φ.open_target
    have hnhds : ({y0} : Set Line) ∈ 𝓝 y0 := hopen.mem_nhds rfl
    have hseq : Tendsto (fun k : ℕ => (⟨fun _ => 1 / ((k : ℝ) + 1), mem_univ _⟩ : Line))
        atTop (𝓝 y0) := by
      apply tendsto_subtype_rng.mpr
      exact tendsto_pi_nhds.mpr fun _ => tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨k, hk⟩ := (hseq.eventually hnhds).exists
    have h1 : (1 : ℝ) / ((k : ℝ) + 1) = 0 :=
      congrFun (congrArg Subtype.val (mem_singleton_iff.mp hk)) 0
    exact (by positivity : (1 : ℝ) / ((k : ℝ) + 1) ≠ 0) h1

/-- Separation: although the cube map of `ℝ¹` is a smooth bijection, no diffeomorphism of `ℝ¹`
has it as underlying map, since the cube root is not smooth at `0`. -/
theorem not_exists_smooth_inverse_cube :
    ¬ ∃ e : Line ≃ Line, (∀ y, SmoothAt Line (fun z => (e.symm z).1) y) ∧
      ∀ x, e x = cube x := by
  rintro ⟨e, hes, he⟩
  obtain ⟨n, φ, hy0, W, hW, hu0, -, hsm⟩ := hes lineZero
  refine no_differentiable_cbrt φ hy0
    (fun u => ((e.symm (φ.toOpenPartialHomeomorph u) : Line) : Fin 1 → ℝ) 0) (fun u => ?_)
    (((hsm 0).contDiffAt (hW.mem_nhds hu0)).differentiableAt (by simp))
  have h1 := he (e.symm (φ.toOpenPartialHomeomorph u))
  have h2 : e (e.symm (φ.toOpenPartialHomeomorph u)) = φ.toOpenPartialHomeomorph u :=
    e.apply_symm_apply _
  rw [h2] at h1
  exact (congrFun (congrArg Subtype.val h1) 0).symm

/-- The parametrization of a subset `M ⊆ ℝ^ι` containing every point, by `ℝⁿ` through a
relabelling `σ : ι ≃ Fin n` of the coordinates: `u ↦ u ∘ σ`. -/
noncomputable def relabelParam {ι : Type} {n : ℕ} (σ : ι ≃ Fin n) (M : Set (ι → ℝ))
    (hM : ∀ p, p ∈ M) : LocalParametrization M n where
  toOpenPartialHomeomorph :=
    ({ toFun := fun u => ⟨fun a => u (σ a), hM _⟩
       invFun := fun p i => (p : ι → ℝ) (σ.symm i)
       left_inv := fun u => funext fun i => by simp
       right_inv := fun p => Subtype.ext (funext fun a => by simp)
       continuous_toFun := (continuous_pi fun a => continuous_apply (σ a)).subtype_mk _
       continuous_invFun := continuous_pi fun i =>
         (continuous_apply (σ.symm i)).comp continuous_subtype_val } :
      (Fin n → ℝ) ≃ₜ M).toOpenPartialHomeomorph
  smoothOn a := (contDiff_apply ℝ ℝ (σ a)).contDiffOn
  linearIndependent u _ := by
    convert (Pi.basisFun ℝ (Fin n)).linearIndependent.map'
      (LinearEquiv.funCongrLeft ℝ ℝ σ).toLinearMap (LinearEquiv.ker _) using 1
    case e'_5 => rfl
    case e'_6 => rfl
    funext i a
    show fderiv ℝ (fun w : Fin n → ℝ => w (σ a)) u (Pi.single i 1) = _
    rw [(hasFDerivAt_apply (𝕜 := ℝ) (σ a) u).fderiv]
    simp [LinearEquiv.funCongrLeft_apply, LinearMap.funLeft]

/-- Every point of `ℝ¹ × ℝ¹ = ℝ^(Fin 1 ⊕ Fin 1)` lies in the tangent manifold `D ℝ¹`. -/
theorem mem_tangentManifold_line (p : Fin 1 ⊕ Fin 1 → ℝ) : p ∈ tangentManifold Line :=
  (tangentManifold_univ (A := Fin 1)) ▸ mem_univ p

/-- The derivative `D r : D ℝ¹ → D ℝ¹`, `(x, v) ↦ (-x, -v)`, of the reflection `r(x) = -x` of
the line, as a diffeomorphism of the tangent manifold `D ℝ¹ ⊆ ℝ^(Fin 1 ⊕ Fin 1)` onto itself.
Original citation: Milnor, Stasheff, Characteristic Classes, §1.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, §2.2: the derivative of a
diffeomorphism is a diffeomorphism; Martelli, An Introduction to Geometric Topology,
arXiv:1610.02592, Definition 1.1.5. -/
noncomputable def tangentReflection : (tangentManifold Line) ≃ (tangentManifold Line) where
  toFun p := ⟨-(p : Fin 1 ⊕ Fin 1 → ℝ), mem_tangentManifold_line _⟩
  invFun p := ⟨-(p : Fin 1 ⊕ Fin 1 → ℝ), mem_tangentManifold_line _⟩
  left_inv _ := Subtype.ext (neg_neg _)
  right_inv _ := Subtype.ext (neg_neg _)

/-- The bijection `tangentReflection` and its inverse are smooth. -/
theorem tangentReflection_smooth :
    (∀ x, SmoothAt (tangentManifold Line) (fun z => (tangentReflection z).1) x) ∧
      ∀ y, SmoothAt (tangentManifold Line) (fun z => (tangentReflection.symm z).1) y :=
  ⟨fun _ => ⟨1 + 1, relabelParam finSumFinEquiv _ mem_tangentManifold_line, mem_univ _,
      univ, isOpen_univ, mem_univ _, subset_univ _,
      fun a => (contDiff_apply ℝ ℝ (finSumFinEquiv a)).neg.contDiffOn⟩,
    fun _ => ⟨1 + 1, relabelParam finSumFinEquiv _ mem_tangentManifold_line, mem_univ _,
      univ, isOpen_univ, mem_univ _, subset_univ _,
      fun a => (contDiff_apply ℝ ℝ (finSumFinEquiv a)).neg.contDiffOn⟩⟩

/-- `D r` covers the reflection: its base point is the reflected base point. -/
theorem tangentReflection_base (p : tangentManifold Line) :
    (tangentReflection p : Fin 1 ⊕ Fin 1 → ℝ) ∘ Sum.inl =
      ((reflection_prepWitness ⟨(p : Fin 1 ⊕ Fin 1 → ℝ) ∘ Sum.inl, mem_univ _⟩ :
        Line) : Fin 1 → ℝ) := by
  funext a
  simp [tangentReflection, reflection_prepWitness]

/-- `D r` is linear on each fibre: it sends the tangent vector `v` to `-v`. -/
theorem tangentReflection_fibre (p : tangentManifold Line) :
    (tangentReflection p : Fin 1 ⊕ Fin 1 → ℝ) ∘ Sum.inr =
      -((p : Fin 1 ⊕ Fin 1 → ℝ) ∘ Sum.inr) := by
  funext a
  simp [tangentReflection]

/-- `D r` is not the identity: it moves the tangent vector `(0, 1)` to `(0, -1)`. -/
theorem tangentReflection_ne_refl : tangentReflection ≠ Equiv.refl _ := by
  intro h
  have := congrArg (fun e : tangentManifold Line ≃ tangentManifold Line =>
    ((e ⟨Sum.elim 0 1, mem_tangentManifold_line _⟩ : tangentManifold Line) :
      Fin 1 ⊕ Fin 1 → ℝ) (Sum.inr 0)) h
  norm_num [tangentReflection] at this

/-- The unit circle `S¹ = {x² + y² = 1} ⊆ ℝ^(Fin 2)`. -/
def circle : Set (Fin 2 → ℝ) := {p | p 0 ^ 2 + p 1 ^ 2 = 1}

/-- The clamp of `t` to `[-1, 1]`. -/
noncomputable def clamp (t : ℝ) : ℝ := max (-1) (min 1 t)

/-- The clamp lies in `[-1, 1]`: its square is at most `1`. -/
theorem clamp_sq_le (t : ℝ) : clamp t ^ 2 ≤ 1 := by
  unfold clamp
  have h1 : -1 ≤ max (-1) (min 1 t) := le_max_left _ _
  have h2 : max (-1) (min 1 t) ≤ 1 := max_le (by norm_num) (min_le_left _ _)
  nlinarith

/-- The clamp fixes the points of `[-1, 1]`. -/
theorem clamp_of_mem {t : ℝ} (h1 : -1 ≤ t) (h2 : t ≤ 1) : clamp t = t := by
  unfold clamp
  rw [min_eq_right h2, max_eq_right h1]

/-- The clamp is continuous. -/
theorem continuous_clamp : Continuous clamp :=
  continuous_const.max (continuous_const.min continuous_id)

/-- The graph point over the coordinate `i`: coordinate `i` is `clamp t`, the other coordinate is
`s √(1 - clamp t ²)`. -/
noncomputable def graphPt (i : Fin 2) (s t : ℝ) : Fin 2 → ℝ :=
  fun k => if k = i then clamp t else s * √(1 - clamp t ^ 2)

/-- In `Fin 2`, an index other than `i` is the index `j ≠ i`. -/
theorem fin2_other {i j k : Fin 2} (hij : i ≠ j) (hk : k ≠ i) : k = j := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all

/-- Membership in the circle, read through the two coordinates `i ≠ j`. -/
theorem circle_iff {i j : Fin 2} (hij : i ≠ j) (p : Fin 2 → ℝ) :
    p ∈ circle ↔ p i ^ 2 + p j ^ 2 = 1 := by
  show _ = _ ↔ _
  fin_cases i <;> fin_cases j <;> simp_all [add_comm]

/-- The graph points lie on the circle. -/
theorem graphPt_mem {i j : Fin 2} (hij : i ≠ j) {s : ℝ} (hs : s * s = 1) (t : ℝ) :
    graphPt i s t ∈ circle := by
  rw [circle_iff hij]
  have hji : j ≠ i := hij.symm
  simp only [graphPt, ↓reduceIte, if_neg hji]
  have h := clamp_sq_le t
  rw [mul_pow, Real.sq_sqrt (by linarith), sq s, hs]
  ring

/-- The graph chart of the circle over the coordinate `i`, on the open half `0 < s p_j`. -/
noncomputable def graphParam (i j : Fin 2) (hij : i ≠ j) (s : ℝ) (hs : s * s = 1) :
    LocalParametrization circle 1 where
  toFun u := ⟨graphPt i s (u 0), graphPt_mem hij hs _⟩
  invFun p := fun _ => (p : Fin 2 → ℝ) i
  source := {u | u 0 ∈ Ioo (-1) 1}
  target := {p | 0 < s * (p : Fin 2 → ℝ) j}
  map_source' u hu := by
    obtain ⟨h1, h2⟩ := hu
    show 0 < s * graphPt i s (u 0) j
    simp only [graphPt, if_neg hij.symm, clamp_of_mem h1.le h2.le]
    rw [← mul_assoc, hs, one_mul]
    apply Real.sqrt_pos.mpr
    nlinarith
  map_target' p hp := by
    have hc := (circle_iff hij _).mp p.2
    have hj : (p : Fin 2 → ℝ) j ≠ 0 := by
      intro h0; simp [h0] at hp
    have : 0 < (p : Fin 2 → ℝ) j ^ 2 := by positivity
    show (p : Fin 2 → ℝ) i ∈ Ioo (-1) 1
    constructor <;> nlinarith
  left_inv' u hu := by
    obtain ⟨h1, h2⟩ := hu
    funext a
    rw [Subsingleton.elim a 0]
    show graphPt i s (u 0) i = u 0
    simp only [graphPt, ↓reduceIte, clamp_of_mem h1.le h2.le]
  right_inv' p hp := by
    have hc := (circle_iff hij _).mp p.2
    have hi1 : -1 ≤ (p : Fin 2 → ℝ) i := by nlinarith
    have hi2 : (p : Fin 2 → ℝ) i ≤ 1 := by nlinarith
    apply Subtype.ext
    funext k
    show graphPt i s ((p : Fin 2 → ℝ) i) k = (p : Fin 2 → ℝ) k
    by_cases hk : k = i
    · subst hk; simp only [graphPt, ↓reduceIte, clamp_of_mem hi1 hi2]
    · have hkj := fin2_other hij hk
      subst hkj
      simp only [graphPt, if_neg hk, clamp_of_mem hi1 hi2]
      have hsq : 1 - (p : Fin 2 → ℝ) i ^ 2 = (s * (p : Fin 2 → ℝ) k) ^ 2 := by
        rw [mul_pow, sq s, hs]; linarith
      rw [hsq, Real.sqrt_sq (le_of_lt hp), ← mul_assoc, hs, one_mul]
  open_source := (isOpen_Ioo).preimage (continuous_apply 0)
  open_target := isOpen_lt continuous_const
    (continuous_const.mul ((continuous_apply j).comp continuous_subtype_val))
  continuousOn_toFun := by
    apply Continuous.continuousOn
    apply Continuous.subtype_mk
    refine continuous_pi fun k => ?_
    simp only [graphPt]
    split_ifs
    · exact continuous_clamp.comp (continuous_apply 0)
    · exact continuous_const.mul (Real.continuous_sqrt.comp
        (continuous_const.sub ((continuous_clamp.comp (continuous_apply 0)).pow 2)))
  continuousOn_invFun := (continuous_pi fun _ =>
    (continuous_apply i).comp continuous_subtype_val).continuousOn
  smoothOn k := by
    intro u hu
    obtain ⟨h1, h2⟩ := hu
    have hev : ∀ᶠ w in 𝓝 u, clamp (w 0) = w 0 := by
      filter_upwards [((isOpen_Ioo (a := (-1 : ℝ)) (b := 1)).preimage
        (continuous_apply 0)).mem_nhds (show u ∈ (fun w : Fin 1 → ℝ => w 0) ⁻¹' Ioo (-1) 1
          from ⟨h1, h2⟩)] with w hw
      exact clamp_of_mem hw.1.le hw.2.le
    apply ContDiffAt.contDiffWithinAt
    show ContDiffAt ℝ ∞ (fun w : Fin 1 → ℝ => graphPt i s (w 0) k) u
    simp only [graphPt]
    split_ifs
    · exact ((contDiff_apply ℝ ℝ 0).contDiffAt).congr_of_eventuallyEq hev
    · refine ContDiffAt.congr_of_eventuallyEq (f := fun w : Fin 1 → ℝ => s * √(1 - w 0 ^ 2))
        ?_ (hev.mono fun w hw => by simp only [hw])
      refine contDiffAt_const.mul (ContDiffAt.sqrt ?_ ?_)
      · exact contDiffAt_const.sub ((contDiff_apply ℝ ℝ 0).contDiffAt.pow 2)
      · nlinarith
  linearIndependent u hu := by
    obtain ⟨h1, h2⟩ := hu
    rw [linearIndependent_unique_iff]
    intro h0
    have hev : (fun w : Fin 1 → ℝ => graphPt i s (w 0) i) =ᶠ[𝓝 u] fun w => w 0 := by
      filter_upwards [((isOpen_Ioo (a := (-1 : ℝ)) (b := 1)).preimage
        (continuous_apply 0)).mem_nhds (show u ∈ (fun w : Fin 1 → ℝ => w 0) ⁻¹' Ioo (-1) 1
          from ⟨h1, h2⟩)] with w hw
      simp only [graphPt, ↓reduceIte]
      exact clamp_of_mem hw.1.le hw.2.le
    have := congrFun h0 i
    change fderiv ℝ (fun w : Fin 1 → ℝ => graphPt i s (w 0) i) u (Pi.single default 1) = 0
      at this
    rw [hev.fderiv_eq, (hasFDerivAt_apply (𝕜 := ℝ) 0 u).fderiv] at this
    simp at this

/-- The circle is a smooth `1`-manifold: the four graph charts cover it. -/
theorem isSmoothManifold_circle : IsSmoothManifold circle 1 := by
  intro p hp
  have hc : p 0 ^ 2 + p 1 ^ 2 = 1 := hp
  by_cases h1 : p 1 = 0
  · have h0 : p 0 ≠ 0 := by intro h; simp [h, h1] at hc
    rcases lt_or_gt_of_ne h0 with h | h
    · exact ⟨graphParam 1 0 (by decide) (-1) (by norm_num), show 0 < -1 * p 0 by linarith⟩
    · exact ⟨graphParam 1 0 (by decide) 1 (by norm_num), show 0 < 1 * p 0 by linarith⟩
  · rcases lt_or_gt_of_ne h1 with h | h
    · exact ⟨graphParam 0 1 (by decide) (-1) (by norm_num), show 0 < -1 * p 1 by linarith⟩
    · exact ⟨graphParam 0 1 (by decide) 1 (by norm_num), show 0 < 1 * p 1 by linarith⟩

/-- On a smooth manifold `M ⊆ ℝ^ι` (`ι` finite), the restriction of a `C^∞` map
`ℝ^ι → ℝ^B` is smooth. -/
theorem smooth_of_contDiff {ι B : Type} [Fintype ι] {M : Set (ι → ℝ)} {n : ℕ}
    (hM : IsSmoothManifold M n) (F : (ι → ℝ) → B → ℝ)
    (hF : ∀ b, ContDiff ℝ ∞ fun p => F p b) : ∀ y, SmoothAt M (fun x => F x) y := by
  intro x
  obtain ⟨φ, hx⟩ := hM x x.2
  have hφ : ContDiffOn ℝ ∞ (fun u => ((φ.toOpenPartialHomeomorph u : M) : ι → ℝ)) φ.source :=
    contDiffOn_pi.mpr φ.smoothOn
  exact ⟨n, φ, hx, φ.source, φ.open_source, φ.toOpenPartialHomeomorph.map_target hx,
    subset_rfl, fun b => (hF b).comp_contDiffOn hφ⟩

/-- The quarter turn `(x, y) ↦ (-y, x)`. -/
def quarter (p : Fin 2 → ℝ) : Fin 2 → ℝ := fun k => if k = 0 then -p 1 else p 0

/-- The inverse quarter turn `(x, y) ↦ (y, -x)`. -/
def quarterInv (p : Fin 2 → ℝ) : Fin 2 → ℝ := fun k => if k = 0 then p 1 else -p 0

/-- The quarter turn maps the circle to itself. -/
theorem quarter_mem {p : Fin 2 → ℝ} (hp : p ∈ circle) : quarter p ∈ circle := by
  show _ = _
  have : p 0 ^ 2 + p 1 ^ 2 = 1 := hp
  simp [quarter]; linarith

/-- The inverse quarter turn maps the circle to itself. -/
theorem quarterInv_mem {p : Fin 2 → ℝ} (hp : p ∈ circle) : quarterInv p ∈ circle := by
  show _ = _
  have : p 0 ^ 2 + p 1 ^ 2 = 1 := hp
  simp [quarterInv]; linarith

/-- The coordinates of the quarter turn are `C^∞`. -/
theorem contDiff_quarter (k : Fin 2) : ContDiff ℝ ∞ fun p : Fin 2 → ℝ => quarter p k := by
  simp only [quarter]
  split_ifs
  · exact (contDiff_apply ℝ ℝ 1).neg
  · exact contDiff_apply ℝ ℝ 0

/-- The coordinates of the inverse quarter turn are `C^∞`. -/
theorem contDiff_quarterInv (k : Fin 2) :
    ContDiff ℝ ∞ fun p : Fin 2 → ℝ => quarterInv p k := by
  simp only [quarterInv]
  split_ifs
  · exact contDiff_apply ℝ ℝ 1
  · exact (contDiff_apply ℝ ℝ 0).neg

/-- The rotation of the unit circle `S¹ ⊆ ℝ²` by a quarter turn, `(x, y) ↦ (-y, x)`, as a
diffeomorphism of `S¹` onto itself.
Original citation: Milnor, Stasheff, Characteristic Classes, §1.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, Chapter 2, opening, before
Definition 2.1, definition of diffeomorphism. -/
noncomputable def circleQuarterTurn : circle ≃ circle where
  toFun p := ⟨quarter p, quarter_mem p.2⟩
  invFun p := ⟨quarterInv p, quarterInv_mem p.2⟩
  left_inv p := Subtype.ext (funext fun k => by fin_cases k <;> simp [quarter, quarterInv])
  right_inv p := Subtype.ext (funext fun k => by fin_cases k <;> simp [quarter, quarterInv])

/-- The bijection `circleQuarterTurn` and its inverse are smooth. -/
theorem circleQuarterTurn_smooth :
    (∀ x, SmoothAt circle (fun z => (circleQuarterTurn z).1) x) ∧
      ∀ y, SmoothAt circle (fun z => (circleQuarterTurn.symm z).1) y :=
  ⟨smooth_of_contDiff isSmoothManifold_circle (fun p => quarter p)
      contDiff_quarter,
    smooth_of_contDiff isSmoothManifold_circle (fun p => quarterInv p)
      contDiff_quarterInv⟩

/-- The quarter turn of the circle has no fixed point. -/
theorem circleQuarterTurn_no_fixed (p : circle) : circleQuarterTurn p ≠ p := by
  intro h
  have h0 := congrFun (congrArg Subtype.val h) 0
  have h1 := congrFun (congrArg Subtype.val h) 1
  have hc : (p : Fin 2 → ℝ) 0 ^ 2 + (p : Fin 2 → ℝ) 1 ^ 2 = 1 := p.2
  simp [circleQuarterTurn, quarter] at h0 h1
  nlinarith

/-- Check (set-level composite): the bijection underlying the quarter turn, applied four times,
is the identity of `S¹`. -/
theorem circleQuarterTurn_four :
    (circleQuarterTurn.trans circleQuarterTurn).trans
      (circleQuarterTurn.trans circleQuarterTurn) = Equiv.refl circle := by
  ext p k
  fin_cases k <;> simp [circleQuarterTurn, quarter]

/-- The quarter turn applied twice is the antipodal map, which moves every point of `S¹`: the
quarter turn is not an involution. -/
theorem circleQuarterTurn_twice_no_fixed (p : circle) :
    (circleQuarterTurn.trans circleQuarterTurn) p ≠ p := by
  intro h
  have h0 := congrFun (congrArg Subtype.val h) 0
  have h1 := congrFun (congrArg Subtype.val h) 1
  have hc : (p : Fin 2 → ℝ) 0 ^ 2 + (p : Fin 2 → ℝ) 1 ^ 2 = 1 := p.2
  simp [circleQuarterTurn, quarter] at h0 h1
  nlinarith

/-- The tangent space of the circle at `x ∈ S¹` is the line `x^⊥`. -/
theorem tangentSpace_circle {x : Fin 2 → ℝ} (hx : x ∈ circle) :
    tangentSpace circle x = {v | x 0 * v 0 + x 1 * v 1 = 0} := by
  have hx' : x 0 ^ 2 + x 1 ^ 2 = 1 := hx
  ext v
  constructor
  · rintro ⟨p, rfl⟩
    have hI : Ioo (-p.ε) p.ε ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (neg_lt_zero.mpr p.ε_pos) p.ε_pos
    have hd : ∀ k, HasDerivAt (fun t => p.toFun t k) (p.velocity k) 0 := fun k =>
      (((p.smoothOn k).contDiffAt hI).differentiableAt (by simp)).hasDerivAt
    have hf := ((hd 0).pow 2).add ((hd 1).pow 2)
    have hc : (fun t => p.toFun t 0 ^ 2 + p.toFun t 1 ^ 2) =ᶠ[𝓝 0] fun _ => (1 : ℝ) := by
      filter_upwards [hI] with t ht
      exact p.mapsTo ht
    have h0 := hf.unique ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq hc)
    have hp0 : p.toFun 0 = x := p.map_zero
    simp only [hp0] at h0
    show x 0 * p.velocity 0 + x 1 * p.velocity 1 = 0
    simp at h0
    linarith
  · intro hv
    have hv' : x 0 * v 0 + x 1 * v 1 = 0 := hv
    set c := v 0 ^ 2 + v 1 ^ 2
    have hc0 : 0 ≤ c := by positivity
    have hpos : ∀ t : ℝ, 0 < 1 + t ^ 2 * c := fun t => by positivity
    let γ : ℝ → Fin 2 → ℝ := fun t k => (x k + t * v k) / √(1 + t ^ 2 * c)
    have hsqrt : ∀ t : ℝ, HasDerivAt (fun t : ℝ => √(1 + t ^ 2 * c))
        ((↑2 * t ^ (2 - 1) * c) / (2 * √(1 + t ^ 2 * c))) t := fun t =>
      (((hasDerivAt_pow 2 t).mul_const c).const_add 1).sqrt (hpos t).ne'
    refine ⟨⟨1, one_pos, γ, fun k => ?_, fun t _ => ?_, ?_⟩, ?_⟩
    · apply ContDiff.contDiffOn
      apply ContDiff.div
      · exact contDiff_const.add (contDiff_id.mul contDiff_const)
      · exact ContDiff.sqrt (contDiff_const.add ((contDiff_id.pow 2).mul contDiff_const))
          fun t => (hpos t).ne'
      · exact fun t => (Real.sqrt_pos.mpr (hpos t)).ne'
    · show (γ t 0) ^ 2 + (γ t 1) ^ 2 = 1
      simp only [γ, div_pow, Real.sq_sqrt (hpos t).le]
      rw [← add_div, div_eq_one_iff_eq (hpos t).ne']
      linear_combination hx' + 2 * t * hv'
    · funext k; simp [γ]
    · funext k
      show deriv (fun t => γ t k) 0 = v k
      have hnum : HasDerivAt (fun t : ℝ => x k + t * v k) (v k) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v k)).const_add (x k)
      have := hnum.div (hsqrt 0) (Real.sqrt_pos.mpr (hpos 0)).ne'
      rw [show (fun t => γ t k) = (fun t : ℝ => x k + t * v k) / fun t => √(1 + t ^ 2 * c)
        from rfl, this.deriv]
      simp

/-- The tangent manifold of the circle: pairs `(x, v)` with `x ∈ S¹` and `x ⊥ v`. -/
theorem mem_tangentManifold_circle (p : Fin 2 ⊕ Fin 2 → ℝ) :
    p ∈ tangentManifold circle ↔ p ∘ Sum.inl ∈ circle ∧
      p (Sum.inl 0) * p (Sum.inr 0) + p (Sum.inl 1) * p (Sum.inr 1) = 0 := by
  constructor
  · rintro ⟨h1, h2⟩
    rw [tangentSpace_circle h1] at h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rw [tangentSpace_circle h1]
    exact h2

/-- The tangent point over a graph chart: base `graphPt i s u`, vector `w (s √(1-u²), -u)` in the
coordinates `(i, j)`. -/
noncomputable def tgtPt (i j : Fin 2) (s u w : ℝ) : Fin 2 ⊕ Fin 2 → ℝ :=
  Sum.elim (graphPt i s u) fun k =>
    if k = i then w * (s * √(1 - clamp u ^ 2)) else w * (-clamp u)

/-- Tangent points lie in the tangent manifold of the circle. -/
theorem tgtPt_mem {i j : Fin 2} (hij : i ≠ j) {s : ℝ} (hs : s * s = 1) (u w : ℝ) :
    tgtPt i j s u w ∈ tangentManifold circle := by
  rw [mem_tangentManifold_circle]
  refine ⟨graphPt_mem hij hs u, ?_⟩
  have key : graphPt i s u i * (w * (s * √(1 - clamp u ^ 2))) +
      graphPt i s u j * (w * (-clamp u)) = 0 := by
    simp only [graphPt, ↓reduceIte, if_neg hij.symm]; ring
  have hji : j ≠ i := hij.symm
  fin_cases i <;> fin_cases j <;> simp_all [tgtPt] <;> linarith

/-- Orthogonality read in the coordinates `(i, j)`. -/
theorem orth_ij {i j : Fin 2} (hij : i ≠ j) {p : Fin 2 ⊕ Fin 2 → ℝ}
    (h : p ∈ tangentManifold circle) :
    p (Sum.inl i) * p (Sum.inr i) + p (Sum.inl j) * p (Sum.inr j) = 0 := by
  have h2 := ((mem_tangentManifold_circle p).mp h).2
  fin_cases i <;> fin_cases j <;> simp_all <;> linarith

/-- The chart of the tangent manifold `D S¹` over the graph chart of `S¹`. -/
noncomputable def tgtParam (i j : Fin 2) (hij : i ≠ j) (s : ℝ) (hs : s * s = 1) :
    LocalParametrization (tangentManifold circle) 2 where
  toFun z := ⟨tgtPt i j s (z 0) (z 1), tgtPt_mem hij hs _ _⟩
  invFun p := fun k => if k = 0 then (p : Fin 2 ⊕ Fin 2 → ℝ) (Sum.inl i)
    else (p : Fin 2 ⊕ Fin 2 → ℝ) (Sum.inr i) / (p : Fin 2 ⊕ Fin 2 → ℝ) (Sum.inl j)
  source := {z | z 0 ∈ Ioo (-1) 1}
  target := {p | 0 < s * (p : Fin 2 ⊕ Fin 2 → ℝ) (Sum.inl j)}
  map_source' z hz := by
    obtain ⟨h1, h2⟩ := hz
    show 0 < s * graphPt i s (z 0) j
    simp only [graphPt, if_neg hij.symm, clamp_of_mem h1.le h2.le]
    rw [← mul_assoc, hs, one_mul]
    apply Real.sqrt_pos.mpr
    nlinarith
  map_target' p hp := by
    have hc := (circle_iff hij _).mp ((mem_tangentManifold_circle _).mp p.2).1
    simp only [Function.comp] at hc
    have hj : (p : Fin 2 ⊕ Fin 2 → ℝ) (Sum.inl j) ≠ 0 := by
      intro h0; simp [h0] at hp
    have : 0 < (p : Fin 2 ⊕ Fin 2 → ℝ) (Sum.inl j) ^ 2 := by positivity
    show (if (0 : Fin 2) = 0 then _ else _) ∈ Ioo (-1) 1
    rw [if_pos rfl]
    constructor <;> nlinarith
  left_inv' z hz := by
    obtain ⟨h1, h2⟩ := hz
    have hK : s * √(1 - z 0 ^ 2) ≠ 0 := by
      have : 0 < √(1 - z 0 ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
      intro h0
      have := congrArg (s * ·) h0
      simp only [← mul_assoc, hs, one_mul, mul_zero] at this
      linarith
    funext k
    fin_cases k
    · show graphPt i s (z 0) i = z 0
      simp only [graphPt, ↓reduceIte, clamp_of_mem h1.le h2.le]
    · show (if (1 : Fin 2) = 0 then _ else _) = z 1
      rw [if_neg (by decide)]
      simp only [tgtPt, Sum.elim_inr, Sum.elim_inl, graphPt, ↓reduceIte, if_neg hij.symm,
        clamp_of_mem h1.le h2.le]
      exact mul_div_cancel_right₀ _ hK
  right_inv' p hp := by
    have hm := (mem_tangentManifold_circle _).mp p.2
    have hc := (circle_iff hij _).mp hm.1
    simp only [Function.comp] at hc
    have ho := orth_ij hij p.2
    set x := fun k => (p : Fin 2 ⊕ Fin 2 → ℝ) (Sum.inl k)
    set v := fun k => (p : Fin 2 ⊕ Fin 2 → ℝ) (Sum.inr k)
    have hp' : 0 < s * x j := hp
    have hj : x j ≠ 0 := by intro h0; simp [h0] at hp'
    have hi1 : -1 ≤ x i := by nlinarith
    have hi2 : x i ≤ 1 := by nlinarith
    have hsq : √(1 - x i ^ 2) = s * x j := by
      rw [show 1 - x i ^ 2 = (s * x j) ^ 2 by rw [mul_pow, sq s, hs]; linarith,
        Real.sqrt_sq hp'.le]
    apply Subtype.ext
    funext q
    rcases q with k | k
    · show graphPt i s (x i) k = x k
      by_cases hk : k = i
      · subst hk; simp only [graphPt, ↓reduceIte, clamp_of_mem hi1 hi2]
      · have hkj := fin2_other hij hk
        subst hkj
        simp only [graphPt, if_neg hk, clamp_of_mem hi1 hi2, hsq, ← mul_assoc, hs, one_mul]
    · show (if k = i then v i / x j * (s * √(1 - clamp (x i) ^ 2))
        else v i / x j * (-clamp (x i))) = v k
      rw [clamp_of_mem hi1 hi2, hsq, ← mul_assoc s, hs, one_mul]
      by_cases hk : k = i
      · subst hk; rw [if_pos rfl]; field_simp
      · have hkj := fin2_other hij hk
        subst hkj
        rw [if_neg hk]
        field_simp
        linarith
  open_source := (isOpen_Ioo).preimage (continuous_apply 0)
  open_target := isOpen_lt continuous_const
    (continuous_const.mul ((continuous_apply _).comp continuous_subtype_val))
  continuousOn_toFun := by
    apply Continuous.continuousOn
    apply Continuous.subtype_mk
    have hcl : Continuous fun z : Fin 2 → ℝ => clamp (z 0) :=
      continuous_clamp.comp (continuous_apply 0)
    have hsq : Continuous fun z : Fin 2 → ℝ => √(1 - clamp (z 0) ^ 2) :=
      Real.continuous_sqrt.comp (continuous_const.sub (hcl.pow 2))
    refine continuous_pi fun q => ?_
    rcases q with k | k
    · simp only [tgtPt, Sum.elim_inl, graphPt]
      split_ifs
      · exact hcl
      · exact continuous_const.mul hsq
    · simp only [tgtPt, Sum.elim_inr]
      split_ifs
      · exact (continuous_apply 1).mul (continuous_const.mul hsq)
      · exact (continuous_apply 1).mul hcl.neg
  continuousOn_invFun := by
    refine continuousOn_pi.mpr fun k => ?_
    by_cases hk : k = 0
    · simp only [hk, ↓reduceIte]
      exact ((continuous_apply _).comp continuous_subtype_val).continuousOn
    · simp only [hk, ↓reduceIte]
      refine ContinuousOn.div ((continuous_apply _).comp continuous_subtype_val).continuousOn
        ((continuous_apply _).comp continuous_subtype_val).continuousOn fun p hp h0 => ?_
      have hp' : 0 < s * (p : Fin 2 ⊕ Fin 2 → ℝ) (Sum.inl j) := hp
      simp [h0] at hp'
  smoothOn q := by
    intro z hz
    obtain ⟨h1, h2⟩ := hz
    have hev : ∀ᶠ w in 𝓝 z, clamp (w 0) = w 0 := by
      filter_upwards [((isOpen_Ioo (a := (-1 : ℝ)) (b := 1)).preimage
        (continuous_apply 0)).mem_nhds (show z ∈ (fun w : Fin 2 → ℝ => w 0) ⁻¹' Ioo (-1) 1
          from ⟨h1, h2⟩)] with w hw
      exact clamp_of_mem hw.1.le hw.2.le
    have hS : ContDiffAt ℝ ∞ (fun w : Fin 2 → ℝ => √(1 - w 0 ^ 2)) z :=
      ContDiffAt.sqrt (contDiffAt_const.sub ((contDiff_apply ℝ ℝ 0).contDiffAt.pow 2))
        (by nlinarith)
    apply ContDiffAt.contDiffWithinAt
    show ContDiffAt ℝ ∞ (fun w : Fin 2 → ℝ => tgtPt i j s (w 0) (w 1) q) z
    rcases q with k | k
    · simp only [tgtPt, Sum.elim_inl, graphPt]
      split_ifs
      · exact ((contDiff_apply ℝ ℝ 0).contDiffAt).congr_of_eventuallyEq hev
      · exact ((contDiffAt_const (c := s)).mul hS).congr_of_eventuallyEq
          (hev.mono fun w hw => by simp only [hw])
    · simp only [tgtPt, Sum.elim_inr]
      split_ifs
      · exact ((contDiff_apply ℝ ℝ 1).contDiffAt.mul
          ((contDiffAt_const (c := s)).mul hS)).congr_of_eventuallyEq
          (hev.mono fun w hw => by simp only [hw])
      · exact ((contDiff_apply ℝ ℝ 1).contDiffAt.mul
          (contDiff_apply ℝ ℝ 0).contDiffAt.neg).congr_of_eventuallyEq
          (hev.mono fun w hw => by simp only [hw])
  linearIndependent z hz := by
    obtain ⟨h1, h2⟩ := hz
    have hev : ∀ᶠ w in 𝓝 z, clamp (w 0) = w 0 := by
      filter_upwards [((isOpen_Ioo (a := (-1 : ℝ)) (b := 1)).preimage
        (continuous_apply 0)).mem_nhds (show z ∈ (fun w : Fin 2 → ℝ => w 0) ⁻¹' Ioo (-1) 1
          from ⟨h1, h2⟩)] with w hw
      exact clamp_of_mem hw.1.le hw.2.le
    have hne : 1 - z 0 ^ 2 ≠ 0 := by nlinarith
    have hA : HasFDerivAt (fun w : Fin 2 → ℝ => tgtPt i j s (w 0) (w 1) (Sum.inl i))
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0) z :=
      (hasFDerivAt_apply 0 z).congr_of_eventuallyEq
        (hev.mono fun w hw => by simp [tgtPt, graphPt, hw])
    have hK := ((((hasDerivAt_pow 2 (z 0)).const_sub 1).sqrt hne).const_mul s).comp_hasFDerivAt
      z (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 2 => ℝ) (0 : Fin 2) z)
    have hB : HasFDerivAt (fun w : Fin 2 → ℝ => tgtPt i j s (w 0) (w 1) (Sum.inr i)) _ z :=
      ((hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 2 => ℝ) (1 : Fin 2) z).mul
        hK).congr_of_eventuallyEq
        (hev.mono fun w hw => by simp [tgtPt, hw, Function.comp])
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have e0 := congrFun hg (Sum.inl i)
    have e1 := congrFun hg (Sum.inr i)
    simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul, partialDeriv,
      Pi.zero_apply] at e0 e1
    change g 0 * fderiv ℝ (fun w : Fin 2 → ℝ => tgtPt i j s (w 0) (w 1) (Sum.inl i)) z
        (Pi.single 0 1) + g 1 * fderiv ℝ (fun w : Fin 2 → ℝ => tgtPt i j s (w 0) (w 1)
          (Sum.inl i)) z (Pi.single 1 1) = 0 at e0
    change g 0 * fderiv ℝ (fun w : Fin 2 → ℝ => tgtPt i j s (w 0) (w 1) (Sum.inr i)) z
        (Pi.single 0 1) + g 1 * fderiv ℝ (fun w : Fin 2 → ℝ => tgtPt i j s (w 0) (w 1)
          (Sum.inr i)) z (Pi.single 1 1) = 0 at e1
    rw [hA.fderiv] at e0
    rw [hB.fderiv] at e1
    simp at e0
    rw [e0] at e1
    simp [Function.comp] at e1
    have hsq : 0 < √(1 - z 0 ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
    have hs0 : s ≠ 0 := by rintro rfl; simp at hs
    intro k
    fin_cases k
    · exact e0
    · show g 1 = 0
      rcases e1 with h | h
      · exact h
      · exact absurd h (by simp [hs0, hsq.ne'])

/-- The tangent manifold `D S¹ ⊆ ℝ^(Fin 2 ⊕ Fin 2)` is a smooth `2`-manifold. -/
theorem isSmoothManifold_tangentCircle : IsSmoothManifold (tangentManifold circle) 2 := by
  intro p hp
  have hc : p (Sum.inl 0) ^ 2 + p (Sum.inl 1) ^ 2 = 1 := ((mem_tangentManifold_circle p).mp hp).1
  by_cases h1 : p (Sum.inl 1) = 0
  · have h0 : p (Sum.inl 0) ≠ 0 := by intro h; simp [h, h1] at hc
    rcases lt_or_gt_of_ne h0 with h | h
    · exact ⟨tgtParam 1 0 (by decide) (-1) (by norm_num), show 0 < -1 * p (Sum.inl 0) by linarith⟩
    · exact ⟨tgtParam 1 0 (by decide) 1 (by norm_num), show 0 < 1 * p (Sum.inl 0) by linarith⟩
  · rcases lt_or_gt_of_ne h1 with h | h
    · exact ⟨tgtParam 0 1 (by decide) (-1) (by norm_num), show 0 < -1 * p (Sum.inl 1) by linarith⟩
    · exact ⟨tgtParam 0 1 (by decide) 1 (by norm_num), show 0 < 1 * p (Sum.inl 1) by linarith⟩

/-- The derivative of a linear map `L` of `ℝ²` on `ℝ² × ℝ²`: `(x, v) ↦ (L x, L v)`. -/
def tangentLift (L : (Fin 2 → ℝ) → Fin 2 → ℝ) (p : Fin 2 ⊕ Fin 2 → ℝ) : Fin 2 ⊕ Fin 2 → ℝ :=
  Sum.elim (L (p ∘ Sum.inl)) (L (p ∘ Sum.inr))

/-- The derivative of the quarter turn maps `D S¹` to itself. -/
theorem tangentLift_quarter_mem {p : Fin 2 ⊕ Fin 2 → ℝ} (hp : p ∈ tangentManifold circle) :
    tangentLift quarter p ∈ tangentManifold circle := by
  obtain ⟨h1, h2⟩ := (mem_tangentManifold_circle p).mp hp
  rw [mem_tangentManifold_circle]
  refine ⟨quarter_mem h1, ?_⟩
  simp [tangentLift, quarter]
  linarith

/-- The derivative of the inverse quarter turn maps `D S¹` to itself. -/
theorem tangentLift_quarterInv_mem {p : Fin 2 ⊕ Fin 2 → ℝ} (hp : p ∈ tangentManifold circle) :
    tangentLift quarterInv p ∈ tangentManifold circle := by
  obtain ⟨h1, h2⟩ := (mem_tangentManifold_circle p).mp hp
  rw [mem_tangentManifold_circle]
  refine ⟨quarterInv_mem h1, ?_⟩
  simp [tangentLift, quarterInv]
  linarith

/-- The coordinates of `tangentLift` of a map with `C^∞` coordinates are `C^∞`. -/
theorem contDiff_tangentLift {L : (Fin 2 → ℝ) → Fin 2 → ℝ}
    (hL : ∀ k, ContDiff ℝ ∞ fun p => L p k) (q : Fin 2 ⊕ Fin 2) :
    ContDiff ℝ ∞ fun p : Fin 2 ⊕ Fin 2 → ℝ => tangentLift L p q := by
  have hl : ContDiff ℝ ∞ fun p : Fin 2 ⊕ Fin 2 → ℝ => p ∘ Sum.inl :=
    contDiff_pi.mpr fun k => contDiff_apply ℝ ℝ (Sum.inl k)
  have hr : ContDiff ℝ ∞ fun p : Fin 2 ⊕ Fin 2 → ℝ => p ∘ Sum.inr :=
    contDiff_pi.mpr fun k => contDiff_apply ℝ ℝ (Sum.inr k)
  rcases q with k | k
  · exact (hL k).comp hl
  · exact (hL k).comp hr

/-- The derivative `D ρ : D S¹ → D S¹`, `(x, v) ↦ (ρ x, ρ v)`, of the quarter turn `ρ` of the
circle, as a diffeomorphism of the tangent manifold of `S¹` onto itself.
Original citation: Milnor, Stasheff, Characteristic Classes, §1.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, §2.2: the derivative of a
diffeomorphism is a diffeomorphism; Martelli, An Introduction to Geometric Topology,
arXiv:1610.02592, Definition 1.1.5. -/
noncomputable def tangentQuarterTurn : (tangentManifold circle) ≃ (tangentManifold circle) where
  toFun p := ⟨tangentLift quarter p, tangentLift_quarter_mem p.2⟩
  invFun p := ⟨tangentLift quarterInv p, tangentLift_quarterInv_mem p.2⟩
  left_inv p := Subtype.ext (funext fun q => by
    rcases q with k | k <;> fin_cases k <;> simp [tangentLift, quarter, quarterInv])
  right_inv p := Subtype.ext (funext fun q => by
    rcases q with k | k <;> fin_cases k <;> simp [tangentLift, quarter, quarterInv])

/-- The bijection `tangentQuarterTurn` and its inverse are smooth. -/
theorem tangentQuarterTurn_smooth :
    (∀ x, SmoothAt (tangentManifold circle) (fun z => (tangentQuarterTurn z).1) x) ∧
      ∀ y, SmoothAt (tangentManifold circle) (fun z => (tangentQuarterTurn.symm z).1) y :=
  ⟨smooth_of_contDiff isSmoothManifold_tangentCircle (fun p => tangentLift quarter p)
      (contDiff_tangentLift contDiff_quarter),
    smooth_of_contDiff isSmoothManifold_tangentCircle
      (fun p => tangentLift quarterInv p) (contDiff_tangentLift contDiff_quarterInv)⟩

/-- `D ρ` covers `ρ`: its base point is the image of the base point under the diffeomorphism
`circleQuarterTurn`. -/
theorem tangentQuarterTurn_base (p : tangentManifold circle) :
    (tangentQuarterTurn p : Fin 2 ⊕ Fin 2 → ℝ) ∘ Sum.inl =
      ((circleQuarterTurn ⟨(p : Fin 2 ⊕ Fin 2 → ℝ) ∘ Sum.inl, p.2.1⟩ : circle) :
        Fin 2 → ℝ) := by
  funext k
  simp [tangentQuarterTurn, tangentLift, circleQuarterTurn]

/-- `D ρ` acts on each fibre by the linear map `v ↦ ρ v`. -/
theorem tangentQuarterTurn_fibre (p : tangentManifold circle) :
    (tangentQuarterTurn p : Fin 2 ⊕ Fin 2 → ℝ) ∘ Sum.inr =
      quarter ((p : Fin 2 ⊕ Fin 2 → ℝ) ∘ Sum.inr) := by
  funext k
  simp [tangentQuarterTurn, tangentLift]

/-- `D ρ` fixes no point of `D S¹`. -/
theorem tangentQuarterTurn_no_fixed (p : tangentManifold circle) :
    tangentQuarterTurn p ≠ p := by
  intro h
  have h0 := congrFun (congrArg Subtype.val h) (Sum.inl 0)
  have h1 := congrFun (congrArg Subtype.val h) (Sum.inl 1)
  have hc : (p : Fin 2 ⊕ Fin 2 → ℝ) (Sum.inl 0) ^ 2 + (p : Fin 2 ⊕ Fin 2 → ℝ) (Sum.inl 1) ^ 2
      = 1 := ((mem_tangentManifold_circle _).mp p.2).1
  simp [tangentQuarterTurn, tangentLift, quarter] at h0 h1
  nlinarith

/-- The unit circle minus its north pole `(0, 1)`, as a subset of `ℝ^(Fin 2)`. -/
def puncturedCircle : Set (Fin 2 → ℝ) := {p | p 0 ^ 2 + p 1 ^ 2 = 1 ∧ p 1 ≠ 1}

/-- A point of the punctured circle is not on the line `y = 1`. -/
theorem puncturedCircle_ne {p : Fin 2 → ℝ} (hp : p ∈ puncturedCircle) : p 1 ≠ 1 := hp.2

/-- The stereographic projection formula `(x, y) ↦ x / (1 - y)`. -/
noncomputable def stereo (p : Fin 2 → ℝ) : ℝ := p 0 / (1 - p 1)

/-- The inverse formula `t ↦ (2t, t² - 1) / (t² + 1)`. -/
noncomputable def stereoInvPt (t : ℝ) : Fin 2 → ℝ :=
  fun k => if k = 0 then 2 * t / (t ^ 2 + 1) else (t ^ 2 - 1) / (t ^ 2 + 1)

/-- The first coordinate of the inverse formula. -/
theorem stereoInvPt_zero (t : ℝ) : stereoInvPt t 0 = 2 * t / (t ^ 2 + 1) := by
  simp [stereoInvPt]

/-- The second coordinate of the inverse formula. -/
theorem stereoInvPt_one (t : ℝ) : stereoInvPt t 1 = (t ^ 2 - 1) / (t ^ 2 + 1) := by
  simp [stereoInvPt]

/-- The inverse formula lands in the punctured circle. -/
theorem stereoInvPt_mem (t : ℝ) : stereoInvPt t ∈ puncturedCircle := by
  have h : t ^ 2 + 1 ≠ 0 := by positivity
  refine ⟨?_, ?_⟩
  · rw [stereoInvPt_zero, stereoInvPt_one]
    field_simp
    ring
  · rw [stereoInvPt_one]
    intro h1
    rw [div_eq_one_iff_eq h] at h1
    linarith

/-- Projecting the point with parameter `t` gives back `t`. -/
theorem stereo_stereoInvPt (t : ℝ) : stereo (stereoInvPt t) = t := by
  have h : t ^ 2 + 1 ≠ 0 := by positivity
  have h2 : 1 - (t ^ 2 - 1) / (t ^ 2 + 1) = 2 / (t ^ 2 + 1) := by
    field_simp
    ring
  rw [stereo, stereoInvPt_zero, stereoInvPt_one, h2]
  field_simp

/-- Every point of the punctured circle is the point with parameter its projection. -/
theorem stereoInvPt_stereo {p : Fin 2 → ℝ} (hp : p ∈ puncturedCircle) :
    stereoInvPt (stereo p) = p := by
  obtain ⟨hc, h1⟩ := hp
  have hd : 1 - p 1 ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  have ht : stereo p ^ 2 + 1 = 2 / (1 - p 1) := by
    rw [stereo]
    field_simp
    linear_combination hc
  have ht' : stereo p ^ 2 - 1 = 2 * p 1 / (1 - p 1) := by
    rw [stereo]
    field_simp
    linear_combination hc
  funext k
  fin_cases k
  · show stereoInvPt (stereo p) 0 = p 0
    rw [stereoInvPt_zero, ht, stereo]
    field_simp
  · show stereoInvPt (stereo p) 1 = p 1
    rw [stereoInvPt_one, ht', ht]
    field_simp

/-- The coordinates of the inverse formula are `C^∞` on all of `ℝ`. -/
theorem contDiff_stereoInvPt (k : Fin 2) : ContDiff ℝ ∞ fun t => stereoInvPt t k := by
  have h : ∀ t : ℝ, t ^ 2 + 1 ≠ 0 := fun t => by positivity
  simp only [stereoInvPt]
  split_ifs
  · exact (contDiff_const.mul contDiff_id).div ((contDiff_id.pow 2).add contDiff_const) h
  · exact ((contDiff_id.pow 2).sub contDiff_const).div
      ((contDiff_id.pow 2).add contDiff_const) h

/-- The projection formula is `C^∞` off the line `y = 1`. -/
theorem contDiffAt_stereo {p : Fin 2 → ℝ} (hp : p 1 ≠ 1) : ContDiffAt ℝ ∞ stereo p :=
  (contDiff_apply ℝ ℝ 0).contDiffAt.div
    (contDiffAt_const.sub (contDiff_apply ℝ ℝ 1).contDiffAt) (sub_ne_zero.mpr (Ne.symm hp))

/-- The homeomorphism `ℝ¹ ≃ S¹ ∖ {(0, 1)}`, `t ↦ (2t, t² - 1) / (t² + 1)`. -/
noncomputable def stereoHomeo : (Fin 1 → ℝ) ≃ₜ puncturedCircle where
  toFun u := ⟨stereoInvPt (u 0), stereoInvPt_mem _⟩
  invFun p := fun _ => stereo p
  left_inv u := funext fun a => by
    rw [Subsingleton.elim a 0]
    exact stereo_stereoInvPt _
  right_inv p := Subtype.ext (stereoInvPt_stereo p.2)
  continuous_toFun := (continuous_pi fun k => (contDiff_stereoInvPt k).continuous.comp
    (continuous_apply 0)).subtype_mk _
  continuous_invFun := continuous_pi fun _ => continuous_iff_continuousAt.mpr fun p =>
    (contDiffAt_stereo (puncturedCircle_ne p.2)).continuousAt.comp
      continuous_subtype_val.continuousAt

/-- The inverse of stereographic projection as a global local parametrization of the punctured
circle by `ℝ¹`. The rank condition follows from the chain rule, since the projection formula
undoes it. -/
noncomputable def stereoParam : LocalParametrization puncturedCircle 1 where
  toOpenPartialHomeomorph := stereoHomeo.toOpenPartialHomeomorph
  smoothOn a := ((contDiff_stereoInvPt a).comp (contDiff_apply ℝ ℝ 0)).contDiffOn
  linearIndependent u _ := by
    rw [linearIndependent_unique_iff]
    intro h0
    set G : (Fin 1 → ℝ) → Fin 2 → ℝ := fun w => stereoInvPt (w 0) with hGdef
    have hG : ∀ a, DifferentiableAt ℝ (fun w => G w a) u := fun a =>
      ((contDiff_stereoInvPt a).comp (contDiff_apply ℝ ℝ 0)).differentiable (by simp) u
    obtain ⟨Φ', hΦ', hz⟩ : ∃ Φ' : (Fin 1 → ℝ) →L[ℝ] (Fin 2 → ℝ),
        HasFDerivAt G Φ' u ∧ Φ' (Pi.single default 1) = 0 :=
      ⟨_, hasFDerivAt_pi (φ := fun a w => G w a).mpr fun a => (hG a).hasFDerivAt, h0⟩
    have hS : HasFDerivAt stereo (fderiv ℝ stereo (G u)) (G u) :=
      ((contDiffAt_stereo (puncturedCircle_ne (stereoInvPt_mem (u 0)))).differentiableAt
        (by simp)).hasFDerivAt
    have hcomp := hS.comp u hΦ'
    have heq : (stereo ∘ G) = fun w => w 0 := funext fun w => stereo_stereoInvPt _
    rw [heq] at hcomp
    have huniq := hcomp.unique (hasFDerivAt_apply (𝕜 := ℝ) 0 u)
    have h1 := congrArg (fun L : (Fin 1 → ℝ) →L[ℝ] ℝ => L (Pi.single default 1)) huniq
    simp only [ContinuousLinearMap.comp_apply, hz, map_zero] at h1
    simp at h1

/-- Stereographic projection `(x, y) ↦ x / (1 - y)` from the unit circle minus its north pole
`(0, 1)` in `ℝ²` onto the line `ℝ¹`, with inverse `t ↦ (2t, t² - 1) / (t² + 1)`, as a
diffeomorphism. The punctured circle is a smooth `1`-manifold through the inverse map, which is
a local parametrization in the usual sense (`stereoParam`).
Original citation: Milnor, Stasheff, Characteristic Classes.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, Example 2.9; Etingof, Lie
groups and Lie algebras, arXiv:2201.09397. -/
noncomputable def stereographic : puncturedCircle ≃ Line where
  toFun p := ⟨fun _ => stereo p, mem_univ _⟩
  invFun y := stereoHomeo (y : Fin 1 → ℝ)
  left_inv p := stereoHomeo.apply_symm_apply p
  right_inv y := Subtype.ext (stereoHomeo.symm_apply_apply (y : Fin 1 → ℝ))

/-- The bijection `stereographic` and its inverse are smooth. -/
theorem stereographic_smooth :
    (∀ x, SmoothAt puncturedCircle (fun z => (stereographic z).1) x) ∧
      ∀ y, SmoothAt Line (fun z => (stereographic.symm z).1) y :=
  ⟨fun _ => ⟨1, stereoParam, mem_univ _, univ, isOpen_univ, mem_univ _, subset_univ _,
      fun _ => (contDiff_apply ℝ ℝ 0).contDiffOn.congr fun u _ => stereo_stereoInvPt (u 0)⟩,
    fun _ => ⟨1, idParam_prepWitness 1, mem_univ _, univ, isOpen_univ, mem_univ _,
      subset_univ _, fun a => ((contDiff_stereoInvPt a).comp (contDiff_apply ℝ ℝ 0)).contDiffOn⟩⟩

/-- Stereographic projection sends the south pole `(0, -1)` to `0` and `(1, 0)` to `1`. -/
theorem stereographic_values :
    ((stereographic ⟨stereoInvPt 0, stereoInvPt_mem 0⟩ : Line) : Fin 1 → ℝ) 0 = 0 ∧
      ((stereographic ⟨stereoInvPt 1, stereoInvPt_mem 1⟩ : Line) : Fin 1 → ℝ) 0 = 1 :=
  ⟨stereo_stereoInvPt 0, stereo_stereoInvPt 1⟩

/-- A map out of the punctured circle is smooth as soon as it is `C^∞` in the stereographic
coordinate. -/
theorem smooth_puncturedCircle {B : Type} (f : puncturedCircle → B → ℝ)
    (hf : ∀ b, ContDiff ℝ ∞ fun t : ℝ => f (stereoHomeo fun _ => t) b) :
    ∀ x, SmoothAt puncturedCircle f x := fun _ =>
  ⟨1, stereoParam, mem_univ _, univ, isOpen_univ, mem_univ _, subset_univ _,
    fun b => ((hf b).comp (contDiff_apply ℝ ℝ 0)).contDiffOn.congr fun _ _ => rfl⟩

/-- A map out of the line is smooth as soon as it is `C^∞` in the coordinate. -/
theorem smooth_line {B : Type} (f : Line → B → ℝ)
    (hf : ∀ b, ContDiff ℝ ∞ fun t : ℝ => f ⟨fun _ => t, mem_univ _⟩ b) :
    ∀ x, SmoothAt Line f x := fun _ =>
  ⟨1, idParam_prepWitness 1, mem_univ _, univ, isOpen_univ, mem_univ _, subset_univ _,
    fun b => ((hf b).comp (contDiff_apply ℝ ℝ 0)).contDiffOn.congr fun u _ => by
      show f _ b = f _ b
      congr 1
      exact Subtype.ext (funext fun a => by rw [Subsingleton.elim a 0]; rfl)⟩

/-- Check (holds for every diffeomorphism: the two smoothness fields swapped): the inverse of
stereographic projection, `t ↦ (2t, t² - 1) / (t² + 1)`, as a diffeomorphism of the line onto the
punctured circle. -/
noncomputable def stereographicSymm : Line ≃ puncturedCircle :=
  stereographic.symm

/-- The bijection `stereographicSymm` and its inverse are smooth. -/
theorem stereographicSymm_smooth :
    (∀ x, SmoothAt Line (fun z => (stereographicSymm z).1) x) ∧
      ∀ y, SmoothAt puncturedCircle (fun z => (stereographicSymm.symm z).1) y :=
  ⟨stereographic_smooth.2,
    stereographic_smooth.1⟩

/-- Composites: stereographic projection followed by the reflection `x ↦ -x` of the line,
`(x, y) ↦ -x / (1 - y)`, is a diffeomorphism; its smoothness is proved through the
stereographic chart, not read off from the two factors.
Original citation: Milnor, Stasheff, Characteristic Classes, §1.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, Chapter 2, opening, before
Definition 2.1: composites of smooth maps are smooth. -/
noncomputable def stereographicReflect : puncturedCircle ≃ Line :=
  stereographic.trans reflection_prepWitness

/-- The bijection `stereographicReflect` and its inverse are smooth. -/
theorem stereographicReflect_smooth :
    (∀ x, SmoothAt puncturedCircle (fun z => (stereographicReflect z).1) x) ∧
      ∀ y, SmoothAt Line (fun z => (stereographicReflect.symm z).1) y :=
  ⟨smooth_puncturedCircle _ fun _ => contDiffOn_univ.mp
      ((contDiff_neg (𝕜 := ℝ) (F := ℝ)).contDiffOn.congr fun t _ => by
        simp [stereographicReflect, stereographic, reflection_prepWitness, stereoHomeo,
          stereo_stereoInvPt]),
    smooth_line _ fun b => contDiffOn_univ.mp
      (((contDiff_stereoInvPt b).comp (contDiff_neg (𝕜 := ℝ) (F := ℝ))).contDiffOn.congr
        fun t _ => by
          simp [stereographicReflect, stereographic, reflection_prepWitness, stereoHomeo])⟩

/-- The composite diffeomorphism has the composite of the two bijections as underlying map. -/
theorem stereographicReflect_toEquiv :
    stereographicReflect =
      stereographic.trans reflection_prepWitness := rfl

/-- Separation at the witness: stereographic projection followed by cubing on `ℝ¹` is a smooth
bijection of the punctured circle onto the line, but no diffeomorphism has it as underlying map,
because its inverse `t ↦ (2∛t, ∛t² - 1) / (∛t² + 1)` is not smooth at `0`. -/
theorem not_exists_smooth_inverse_cube_stereographic :
    ¬ ∃ e : puncturedCircle ≃ Line,
      (∀ y, SmoothAt Line (fun z => (e.symm z).1) y) ∧
      ∀ x, e x = cube (stereographic x) := by
  rintro ⟨e, hes, he⟩
  obtain ⟨n, φ, hy0, W, hW, hu0, -, hsm⟩ := hes lineZero
  set G : (Fin n → ℝ) → Fin 2 → ℝ := fun u =>
    ((e.symm (φ.toOpenPartialHomeomorph u) : puncturedCircle) : Fin 2 → ℝ) with hGdef
  have hG : ContDiffAt ℝ ∞ G (φ.chart lineZero) :=
    contDiffAt_pi.mpr fun a => (hsm a).contDiffAt (hW.mem_nhds hu0)
  have hS : ContDiffAt ℝ ∞ stereo (G (φ.chart lineZero)) :=
    contDiffAt_stereo (puncturedCircle_ne
      (e.symm (φ.toOpenPartialHomeomorph (φ.chart lineZero))).2)
  refine no_differentiable_cbrt φ hy0 (fun u => stereo (G u)) (fun u => ?_)
    ((hS.comp _ hG).differentiableAt (by simp))
  have h1 := he (e.symm (φ.toOpenPartialHomeomorph u))
  have h2 : e (e.symm (φ.toOpenPartialHomeomorph u)) = φ.toOpenPartialHomeomorph u :=
    e.apply_symm_apply _
  rw [h2] at h1
  exact (congrFun (congrArg Subtype.val h1) 0).symm

/-- The composite of stereographic projection with cubing is a smooth bijection. -/
theorem smooth_bijective_cube_stereographic :
    (∀ y, SmoothAt puncturedCircle
        (fun x => ((cube (stereographic x) : Line) : Fin 1 → ℝ)) y) ∧
      Function.Bijective fun x => cube (stereographic x) := by
  refine ⟨smooth_puncturedCircle _ fun _ => ?_, bijective_cube.comp stereographic.bijective⟩
  exact contDiffOn_univ.mp (((contDiff_id (𝕜 := ℝ) (E := ℝ)).pow 3).contDiffOn.congr
    fun t _ => by simp [cube, stereographic, stereoHomeo, stereo_stereoInvPt])

/-- The stereographic coordinate of a local parametrization of the punctured circle is `C^∞` on
its domain. -/
theorem contDiffAt_stereo_param {n : ℕ} (φ : LocalParametrization puncturedCircle n)
    {u0 : Fin n → ℝ} (hu0 : u0 ∈ φ.source) : ContDiffAt ℝ ∞
      (fun w => stereo ((φ.toOpenPartialHomeomorph w : puncturedCircle) : Fin 2 → ℝ)) u0 := by
  have hφc : ContDiffAt ℝ ∞
      (fun w => ((φ.toOpenPartialHomeomorph w : puncturedCircle) : Fin 2 → ℝ)) u0 :=
    contDiffAt_pi.mpr fun a => (φ.smoothOn a).contDiffAt (φ.open_source.mem_nhds hu0)
  have hS := contDiffAt_stereo (puncturedCircle_ne (φ.toOpenPartialHomeomorph u0).2)
  have h := hS.comp u0 hφc
  exact h

/-- Every local parametrization of the punctured circle factors through the stereographic
coordinate: its partial derivatives are multiples of one vector of `ℝ²`. -/
theorem partialDeriv_factor {n : ℕ} (φ : LocalParametrization puncturedCircle n) {u0 : Fin n → ℝ}
    (hu0 : u0 ∈ φ.source) (i : Fin n) :
    partialDeriv (fun w => ((φ.toFun w : puncturedCircle) : Fin 2 → ℝ)) i u0 =
      fderiv ℝ (fun w => stereo ((φ.toOpenPartialHomeomorph w : puncturedCircle) : Fin 2 → ℝ))
          u0 (Pi.single i 1) •
        fun a => deriv (fun t => stereoInvPt t a)
          (stereo ((φ.toOpenPartialHomeomorph u0 : puncturedCircle) : Fin 2 → ℝ)) := by
  have hψ := contDiffAt_stereo_param φ hu0
  funext a
  show fderiv ℝ (fun w => ((φ.toOpenPartialHomeomorph w : puncturedCircle) : Fin 2 → ℝ) a) u0
    (Pi.single i 1) = _
  have hfun : (fun w => ((φ.toOpenPartialHomeomorph w : puncturedCircle) : Fin 2 → ℝ) a) =
      fun w => stereoInvPt (stereo ((φ.toOpenPartialHomeomorph w : puncturedCircle) :
        Fin 2 → ℝ)) a :=
    funext fun w => by rw [stereoInvPt_stereo (φ.toOpenPartialHomeomorph w).2]
  have hc : HasDerivAt (fun t => stereoInvPt t a)
      (deriv (fun t => stereoInvPt t a)
        (stereo ((φ.toOpenPartialHomeomorph u0 : puncturedCircle) : Fin 2 → ℝ)))
      (stereo ((φ.toOpenPartialHomeomorph u0 : puncturedCircle) : Fin 2 → ℝ)) :=
    ((contDiff_stereoInvPt a).differentiable (by simp) _).hasDerivAt
  have hd := (hψ.differentiableAt (by simp)).hasFDerivAt
  have h3' := hc.comp_hasFDerivAt u0 hd
  have h3 : HasFDerivAt (fun w => stereoInvPt (stereo ((φ.toOpenPartialHomeomorph w :
      puncturedCircle) : Fin 2 → ℝ)) a) (deriv (fun t => stereoInvPt t a)
        (stereo ((φ.toOpenPartialHomeomorph u0 : puncturedCircle) : Fin 2 → ℝ)) •
      fderiv ℝ (fun w => stereo ((φ.toOpenPartialHomeomorph w : puncturedCircle) :
        Fin 2 → ℝ)) u0) u0 := h3'
  rw [hfun, h3.fderiv, ContinuousLinearMap.smul_apply, smul_eq_mul, Pi.smul_apply, smul_eq_mul,
    mul_comm]

/-- Chart independence on the punctured circle (Lemma 1.1 at this manifold): a real function
that is smooth at `x` along some local parametrization is `C^∞` in the stereographic coordinate
at `x`. -/
theorem contDiffAt_of_smoothAt {f : puncturedCircle → ℝ} {x : puncturedCircle}
    (hf : SmoothAt puncturedCircle (fun y (_ : Unit) => f y) x) :
    ContDiffAt ℝ ∞ (fun t : ℝ => f (stereoHomeo fun _ => t)) (stereo (x : Fin 2 → ℝ)) := by
  obtain ⟨n, φ, hx, W, hW, hu0, hWs, hsm⟩ := hf
  have hx' : stereoHomeo (fun _ => stereo (x : Fin 2 → ℝ)) = x := stereoHomeo.apply_symm_apply x
  obtain ⟨u0, hu0def⟩ : ∃ u0, φ.chart x = u0 := ⟨_, rfl⟩
  rw [hu0def] at hu0
  have hu0s : u0 ∈ φ.source := hWs hu0
  have hφu0 : φ.toOpenPartialHomeomorph u0 = x := by
    rw [← hu0def]
    exact φ.toOpenPartialHomeomorph.right_inv hx
  have hli := φ.linearIndependent u0 hu0s
  have hpd := partialDeriv_factor φ hu0s
  obtain ⟨ψ, hψdef⟩ : ∃ ψ : (Fin n → ℝ) → ℝ,
      (fun w => stereo ((φ.toOpenPartialHomeomorph w : puncturedCircle) : Fin 2 → ℝ)) = ψ :=
    ⟨_, rfl⟩
  rw [hψdef] at hpd
  have hψ : ∀ u ∈ φ.source, ContDiffAt ℝ ∞ ψ u := fun u hu =>
    hψdef ▸ contDiffAt_stereo_param φ hu
  have hn : n = 0 ∨ n = 1 ∨ ∃ m, n = m + 2 :=
    match n with
    | 0 => .inl rfl
    | 1 => .inr (.inl rfl)
    | m + 2 => .inr (.inr ⟨m, rfl⟩)
  rcases hn with rfl | rfl | ⟨m, rfl⟩
  · exfalso
    have htgt : φ.target ⊆ {x} := by
      intro y hy
      have := φ.toOpenPartialHomeomorph.right_inv hy
      rw [mem_singleton_iff]
      calc y = φ.toOpenPartialHomeomorph (φ.toOpenPartialHomeomorph.symm y) := this.symm
        _ = φ.toOpenPartialHomeomorph u0 := congrArg _ (Subsingleton.elim _ _)
        _ = x := hφu0
    have hopen : IsOpen ({x} : Set puncturedCircle) := by
      have : φ.target = {x} := Subset.antisymm htgt (singleton_subset_iff.mpr hx)
      exact this ▸ φ.open_target
    have hseq : Tendsto (fun k : ℕ => stereoHomeo fun _ => stereo (x : Fin 2 → ℝ) +
        1 / ((k : ℝ) + 1)) atTop (𝓝 (stereoHomeo fun _ => stereo (x : Fin 2 → ℝ))) := by
      refine (stereoHomeo.continuous.tendsto _).comp (tendsto_pi_nhds.mpr fun _ => ?_)
      have := (tendsto_const_nhds (x := stereo (x : Fin 2 → ℝ))).add
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using this
    rw [hx'] at hseq
    obtain ⟨k, hk⟩ := (hseq.eventually (hopen.mem_nhds rfl)).exists
    have h1 := congrArg (fun p : puncturedCircle => stereo (p : Fin 2 → ℝ))
      (mem_singleton_iff.mp hk)
    have h2 : stereo ((stereoHomeo fun _ => stereo (x : Fin 2 → ℝ) + 1 / ((k : ℝ) + 1) :
        puncturedCircle) : Fin 2 → ℝ) = stereo (x : Fin 2 → ℝ) + 1 / ((k : ℝ) + 1) :=
      stereo_stereoInvPt _
    have h3 : stereo ((stereoHomeo fun _ => stereo (x : Fin 2 → ℝ) + 1 / ((k : ℝ) + 1) :
        puncturedCircle) : Fin 2 → ℝ) = stereo (x : Fin 2 → ℝ) := h1
    have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    linarith
  swap
  · exfalso
    have h01 := hli.comp ![0, 1] (by
      intro i j h
      fin_cases i <;> fin_cases j <;> simp_all)
    have hpair : (fun i : Fin (m + 2) => partialDeriv
        (fun w => ((φ.toFun w : puncturedCircle) : Fin 2 → ℝ)) i u0) ∘ ![0, 1] =
        ![partialDeriv (fun w => ((φ.toFun w : puncturedCircle) : Fin 2 → ℝ)) 0 u0,
          partialDeriv (fun w => ((φ.toFun w : puncturedCircle) : Fin 2 → ℝ)) 1 u0] := by
      funext i
      fin_cases i <;> rfl
    rw [hpair, LinearIndependent.pair_iff, hpd, hpd] at h01
    obtain ⟨h1, h2⟩ := h01 (fderiv ℝ ψ u0 (Pi.single 1 1)) (-fderiv ℝ ψ u0 (Pi.single 0 1))
      (by rw [smul_smul, smul_smul, mul_comm, ← add_smul]; simp)
    have h0 := hli.ne_zero 0
    rw [hpd, neg_eq_zero.mp h2, zero_smul] at h0
    exact h0 rfl
  · have hconst : ∀ u : Fin 1 → ℝ, (fun _ : Fin 1 => u 0) = u := fun u =>
      funext fun a => by rw [Subsingleton.elim a 0]
    have hd0 : fderiv ℝ ψ u0 (Pi.single 0 1) ≠ 0 := by
      intro h0
      have := hli.ne_zero 0
      rw [hpd, h0, zero_smul] at this
      exact this rfl
    let T : OpenPartialHomeomorph ℝ ℝ :=
      { toFun := fun s => ψ fun _ => s
        invFun := fun t => φ.chart (stereoHomeo fun _ => t) 0
        source := (fun s : ℝ => (fun _ : Fin 1 => s)) ⁻¹' φ.source
        target := (fun t : ℝ => stereoHomeo fun _ => t) ⁻¹' φ.target
        map_source' := fun s hs => by
          show stereoHomeo (fun _ => ψ fun _ => s) ∈ φ.target
          rw [← hψdef]
          show stereoHomeo (stereoHomeo.symm (φ.toOpenPartialHomeomorph fun _ => s)) ∈ φ.target
          rw [stereoHomeo.apply_symm_apply]
          exact φ.toOpenPartialHomeomorph.map_source hs
        map_target' := fun t ht => by
          show (fun _ : Fin 1 => φ.chart (stereoHomeo fun _ => t) 0) ∈ φ.source
          rw [hconst]
          exact φ.toOpenPartialHomeomorph.map_target ht
        left_inv' := fun s hs => by
          show φ.chart (stereoHomeo fun _ => ψ fun _ => s) 0 = s
          rw [← hψdef]
          show φ.toOpenPartialHomeomorph.symm
            (stereoHomeo (stereoHomeo.symm (φ.toOpenPartialHomeomorph fun _ => s))) 0 = s
          rw [stereoHomeo.apply_symm_apply, φ.toOpenPartialHomeomorph.left_inv hs]
        right_inv' := fun t ht => by
          show ψ _ = t
          rw [← hψdef]
          show stereo ((φ.toOpenPartialHomeomorph
            (fun _ => φ.chart (stereoHomeo fun _ => t) 0) : puncturedCircle) : Fin 2 → ℝ) = t
          rw [hconst]
          show stereo ((φ.toOpenPartialHomeomorph (φ.toOpenPartialHomeomorph.symm
            (stereoHomeo fun _ => t)) : puncturedCircle) : Fin 2 → ℝ) = t
          rw [φ.toOpenPartialHomeomorph.right_inv ht]
          exact stereo_stereoInvPt t
        open_source := φ.open_source.preimage (continuous_pi fun _ => continuous_id)
        open_target := φ.open_target.preimage
          (stereoHomeo.continuous.comp (continuous_pi fun _ => continuous_id))
        continuousOn_toFun := fun s hs =>
          ((hψ _ hs).continuousAt.comp
            (continuous_pi fun _ => continuous_id).continuousAt).continuousWithinAt
        continuousOn_invFun := (continuous_apply 0).comp_continuousOn
          (φ.toOpenPartialHomeomorph.continuousOn_symm.comp
            (stereoHomeo.continuous.comp (continuous_pi fun _ => continuous_id)).continuousOn
            fun _ ht => ht) }
    have ha : stereo (x : Fin 2 → ℝ) ∈ T.target := by
      show stereoHomeo (fun _ => stereo (x : Fin 2 → ℝ)) ∈ φ.target
      rw [hx']
      exact hx
    have hsymm : (fun _ : Fin 1 => T.symm (stereo (x : Fin 2 → ℝ))) = u0 := by
      show (fun _ : Fin 1 => φ.chart (stereoHomeo fun _ => stereo (x : Fin 2 → ℝ)) 0) = u0
      rw [hconst, hx']
      exact hu0def
    have hemb : ∀ s : ℝ, HasDerivAt (fun r : ℝ => (fun _ : Fin 1 => r)) (fun _ => 1) s :=
      fun s => hasDerivAt_pi.mpr fun _ => hasDerivAt_id s
    have hψ0 : ContDiffAt ℝ ∞ ψ (fun _ : Fin 1 => T.symm (stereo (x : Fin 2 → ℝ))) := by
      rw [hsymm]; exact hψ u0 hu0s
    have hT' : HasDerivAt T (fderiv ℝ ψ u0 (Pi.single 0 1))
        (T.symm (stereo (x : Fin 2 → ℝ))) := by
      have h := (hψ0.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt _ (hemb _)
      have e : (fun _ : Fin 1 => (1 : ℝ)) = Pi.single 0 1 := by
        funext a
        rw [Subsingleton.elim a 0]
        simp
      rw [hsymm, e] at h
      exact h
    have hTc : ContDiffAt ℝ ∞ T (T.symm (stereo (x : Fin 2 → ℝ))) := by
      have h2 : ContDiffAt ℝ ∞ (fun r : ℝ => (fun _ : Fin 1 => r))
          (T.symm (stereo (x : Fin 2 → ℝ))) := contDiffAt_pi.mpr fun _ => contDiffAt_id
      have h3 := hψ0.comp _ h2
      exact h3
    have hinv := T.contDiffAt_symm_deriv hd0 ha hT' hTc
    have hg : ContDiffAt ℝ ∞ (fun u => f (φ.toOpenPartialHomeomorph u))
        (fun _ : Fin 1 => T.symm (stereo (x : Fin 2 → ℝ))) := by
      rw [hsymm]
      exact (hsm ()).contDiffAt (hW.mem_nhds hu0)
    refine (hg.comp _ (contDiffAt_pi.mpr fun _ => hinv)).congr_of_eventuallyEq ?_
    filter_upwards [T.open_target.mem_nhds ha] with t ht
    show f (stereoHomeo fun _ => t) =
      f (φ.toOpenPartialHomeomorph fun _ => φ.chart (stereoHomeo fun _ => t) 0)
    rw [hconst]
    exact congrArg f (φ.toOpenPartialHomeomorph.right_inv ht).symm

/-- Every smooth real function on the punctured circle is `C^∞` in the stereographic
coordinate. -/
theorem contDiff_of_mem_smoothFunctions {f : puncturedCircle → ℝ}
    (hf : f ∈ smoothFunctions puncturedCircle) :
    ContDiff ℝ ∞ fun t : ℝ => f (stereoHomeo fun _ => t) :=
  contDiff_iff_contDiffAt.mpr fun t => by
    have := contDiffAt_of_smoothAt (hf (stereoHomeo fun _ => t))
    rwa [show stereo ((stereoHomeo fun _ => t : puncturedCircle) : Fin 2 → ℝ) = t from
      stereo_stereoInvPt t] at this

/-- The stereographic coordinate, as an element of `F = C^∞(S¹ ∖ {(0, 1)}, ℝ)`. -/
noncomputable def stereoF : smoothFunctions puncturedCircle :=
  ⟨fun x => stereo (x : Fin 2 → ℝ), smooth_puncturedCircle _ fun _ =>
    contDiffOn_univ.mp (contDiff_id.contDiffOn.congr fun t _ => stereo_stereoInvPt t)⟩

/-- The image `M₁ = i(M) ⊆ ℝ^F` of the canonical embedding of the punctured circle. -/
abbrev canonicalImage : Set (smoothFunctions puncturedCircle → ℝ) :=
  range (canonicalEmbedding (smoothFunctions puncturedCircle))

/-- The canonical embedding, read in the stereographic coordinate, as a homeomorphism
`ℝ¹ ≃ M₁`. -/
noncomputable def canonicalHomeo : (Fin 1 → ℝ) ≃ₜ canonicalImage where
  toFun u := ⟨canonicalEmbedding _ (stereoHomeo u), mem_range_self _⟩
  invFun y := fun _ => (y : smoothFunctions puncturedCircle → ℝ) stereoF
  left_inv u := funext fun a => by
    rw [Subsingleton.elim a 0]
    exact stereo_stereoInvPt _
  right_inv := by
    rintro ⟨_, x, rfl⟩
    apply Subtype.ext
    show canonicalEmbedding _ (stereoHomeo fun _ => stereo (x : Fin 2 → ℝ)) = _
    rw [show (stereoHomeo fun _ => stereo (x : Fin 2 → ℝ)) = x from
      stereoHomeo.apply_symm_apply x]
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun f : smoothFunctions puncturedCircle => ?_) _
    have h := ((continuous_apply ()).comp (continuous_of_smoothAt f.2)).comp
      stereoHomeo.continuous
    exact h
  continuous_invFun := continuous_pi fun _ => (continuous_apply stereoF).comp continuous_subtype_val

/-- The canonical embedding read in the stereographic coordinate is a local parametrization of
`M₁ ⊆ ℝ^F`, by `ℝ¹`; the coordinate `stereoF` of `ℝ^F` gives the rank condition. -/
noncomputable def canonicalParam : LocalParametrization canonicalImage 1 where
  toOpenPartialHomeomorph := canonicalHomeo.toOpenPartialHomeomorph
  smoothOn f := by
    have h := (contDiff_of_mem_smoothFunctions f.2).comp (contDiff_apply ℝ ℝ (0 : Fin 1))
    exact h.contDiffOn
  linearIndependent u _ := by
    rw [linearIndependent_unique_iff]
    intro h0
    have h := congrFun h0 stereoF
    change fderiv ℝ (fun w : Fin 1 → ℝ => stereo (stereoInvPt (w 0))) u
      (Pi.single default 1) = (0 : smoothFunctions puncturedCircle → ℝ) stereoF at h
    rw [show (fun w : Fin 1 → ℝ => stereo (stereoInvPt (w 0))) = fun w => w 0 from
      funext fun w => stereo_stereoInvPt _, (hasFDerivAt_apply (𝕜 := ℝ) 0 u).fderiv] at h
    simp at h

/-- Lemma 1.5, first half, at the punctured circle: the image `M₁ ⊆ ℝ^F`, `F` the set of all
smooth real functions, is a smooth `1`-manifold. -/
theorem isSmoothManifold_canonicalImage : IsSmoothManifold canonicalImage 1 :=
  fun _ _ => ⟨canonicalParam, mem_univ _⟩

/-- The canonical embedding `i : M → M₁ ⊆ ℝ^F`, `i(x)(f) = f(x)`, of the punctured circle
`M = S¹ ∖ {(0, 1)} ⊆ ℝ²`, with `F = C^∞(M, ℝ)` the (infinite) set of all smooth real functions
on `M`, as a diffeomorphism onto its image (Lemma 1.5 at this manifold).
Original citation: Milnor, Stasheff, Characteristic Classes, §1.
See more: Dziewa-Dawidczyk–Pasternak-Winiarski, On differential completions and compactifications of a
differential space, arXiv:1103.5567, §2 (generator embedding). -/
noncomputable def canonicalDiffeo : puncturedCircle ≃ canonicalImage where
  toFun x := ⟨canonicalEmbedding _ x, mem_range_self x⟩
  invFun y := stereoHomeo fun _ => (y : smoothFunctions puncturedCircle → ℝ) stereoF
  left_inv x := stereoHomeo.apply_symm_apply x
  right_inv y := (canonicalHomeo.apply_symm_apply y : _)

/-- The bijection `canonicalDiffeo` and its inverse are smooth. -/
theorem canonicalDiffeo_smooth :
    (∀ x, SmoothAt puncturedCircle (fun z => (canonicalDiffeo z).1) x) ∧
      ∀ y, SmoothAt canonicalImage (fun z => (canonicalDiffeo.symm z).1) y :=
  ⟨smooth_puncturedCircle _ fun f => contDiff_of_mem_smoothFunctions f.2,
    fun _ => ⟨1, canonicalParam, mem_univ _, univ, isOpen_univ, mem_univ _,
      subset_univ _, fun k =>
        ((contDiff_stereoInvPt k).comp (contDiff_apply ℝ ℝ 0)).contDiffOn.congr fun u _ => by
          show stereoInvPt (stereo (stereoInvPt (u 0))) k = stereoInvPt (u 0) k
          rw [stereo_stereoInvPt]⟩⟩

/-- The constant functions are smooth on the punctured circle. -/
theorem const_mem_smoothFunctions (c : ℝ) :
    (fun _ : puncturedCircle => c) ∈ smoothFunctions puncturedCircle :=
  smooth_puncturedCircle _ fun _ => contDiff_const

/-- The index set `F = C^∞(M, ℝ)` of the canonical embedding of the punctured circle is
infinite (it contains every constant), so `M₁` lies in a coordinate space `ℝ^F` with no norm. -/
theorem infinite_smoothFunctions : Infinite (smoothFunctions puncturedCircle) :=
  Infinite.of_injective (fun c : ℝ => (⟨fun _ => c, const_mem_smoothFunctions c⟩ :
    smoothFunctions puncturedCircle)) fun _ _ h =>
      congrFun (congrArg Subtype.val h) ⟨stereoInvPt 0, stereoInvPt_mem 0⟩

/-- Composites, across an infinite index set: the inverse of stereographic projection followed
by the canonical embedding, `ℝ¹ → M₁ ⊆ ℝ^F`, is a diffeomorphism with the composite bijection
as underlying map; its smoothness is proved through the chart `canonicalParam`, not read off
from the two factors.
Original citation: Milnor, Stasheff, Characteristic Classes, §1.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297: composites of smooth maps
are smooth. -/
noncomputable def lineToCanonicalImage : Line ≃ canonicalImage :=
  stereographicSymm.trans canonicalDiffeo

/-- The bijection `lineToCanonicalImage` and its inverse are smooth. -/
theorem lineToCanonicalImage_smooth :
    (∀ x, SmoothAt Line (fun z => (lineToCanonicalImage z).1) x) ∧
      ∀ y, SmoothAt canonicalImage (fun z => (lineToCanonicalImage.symm z).1) y :=
  ⟨smooth_line _ fun f => contDiff_of_mem_smoothFunctions f.2,
    fun _ => ⟨1, canonicalParam, mem_univ _, univ, isOpen_univ, mem_univ _,
      subset_univ _, fun _ => (contDiff_apply ℝ ℝ 0).contDiffOn.congr fun u _ => by
        show stereo (stereoInvPt (stereo (stereoInvPt (u 0)))) = u 0
        rw [stereo_stereoInvPt, stereo_stereoInvPt]⟩⟩

/-- Check: the coordinate `stereoF` of the canonical embedding is stereographic projection. -/
theorem canonicalDiffeo_stereoF (x : puncturedCircle) :
    ((canonicalDiffeo x : canonicalImage) : smoothFunctions puncturedCircle → ℝ)
      stereoF = ((stereographic x : Line) : Fin 1 → ℝ) 0 := rfl

end EuclideanTerms

namespace CoordinateSpace

variable {B : Type*}

/-- At a global minimum `u₀` of `g : ℝ^n → ℝ` every directional derivative vanishes. -/
theorem fderiv_apply_eq_zero_of_forall_le {n : ℕ} {g : (Fin n → ℝ) → ℝ} {u₀ : Fin n → ℝ}
    (hg : ∀ u, g u₀ ≤ g u) (e : Fin n → ℝ) : fderiv ℝ g u₀ e = 0 := by
  by_cases hd : DifferentiableAt ℝ g u₀
  swap
  · rw [fderiv_zero_of_not_differentiableAt hd]
    rfl
  have hd' : HasFDerivAt g (fderiv ℝ g u₀) (u₀ + (0 : ℝ) • e) := by
    rw [zero_smul, add_zero]
    exact hd.hasFDerivAt
  have h1 : HasDerivAt (fun t : ℝ => u₀ + t • e) e 0 := by
    have h0 := ((hasDerivAt_id' (0 : ℝ)).smul_const e).const_add u₀
    rwa [one_smul] at h0
  have hh := hd'.comp_hasDerivAt (0 : ℝ) h1
  rw [hasDerivAt_iff_isLittleO] at hh
  by_contra hc
  have hcpos : 0 < |fderiv ℝ g u₀ e| / 2 := half_pos (abs_pos.mpr hc)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hh.def hcpos)
  have key : ∀ t : ℝ, |t| < δ → |g (u₀ + t • e) - g u₀ - t * fderiv ℝ g u₀ e| ≤
      |fderiv ℝ g u₀ e| / 2 * |t| := by
    intro t ht
    have := hball (show dist t 0 < δ by rw [Real.dist_0_eq_abs]; exact ht)
    simpa only [Function.comp_apply, zero_smul, add_zero, sub_zero, smul_eq_mul,
      Real.norm_eq_abs] using this
  rcases lt_or_gt_of_ne hc with hneg | hpos
  · have ht : |δ / 2| < δ := by rw [abs_of_pos (half_pos hδ)]; linarith
    have h2 := (abs_le.mp (key (δ / 2) ht)).2
    rw [abs_of_pos (half_pos hδ), abs_of_neg hneg] at h2
    have h3 := hg (u₀ + (δ / 2) • e)
    nlinarith
  · have ht : |-(δ / 2)| < δ := by rw [abs_neg, abs_of_pos (half_pos hδ)]; linarith
    have h2 := (abs_le.mp (key (-(δ / 2)) ht)).2
    rw [abs_neg, abs_of_pos (half_pos hδ), abs_of_pos hpos] at h2
    have h3 := hg (u₀ + (-(δ / 2)) • e)
    nlinarith

/-- The end point `0` of the half-line `{p ∈ ℝ¹ | 0 ≤ p 0}` (a boundary point) lies in the
coordinate neighbourhood of no local parametrization, of any dimension. -/
theorem not_mem_target_halfLine_zero {n : ℕ}
    (φ : LocalParametrization {p : Fin 1 → ℝ | 0 ≤ p 0} n) :
    (⟨0, le_refl (0 : ℝ)⟩ : {p : Fin 1 → ℝ | 0 ≤ p 0}) ∉ φ.target := by
  intro hx
  set x : {p : Fin 1 → ℝ | 0 ≤ p 0} := ⟨0, le_refl (0 : ℝ)⟩ with hxdef
  set u₀ := φ.chart x with hu₀
  have hu₀s : u₀ ∈ φ.source := φ.toOpenPartialHomeomorph.map_target hx
  have hφu₀ : φ.toOpenPartialHomeomorph u₀ = x := φ.toOpenPartialHomeomorph.right_inv hx
  rcases Nat.eq_zero_or_pos n with rfl | hn
  ·
    have htx : φ.target ⊆ {x} := by
      intro y hy
      rw [mem_singleton_iff, ← φ.toOpenPartialHomeomorph.right_inv hy, ← hφu₀]
      exact congrArg _ (Subsingleton.elim _ _)
    obtain ⟨t, ht, hpre⟩ := isOpen_induced_iff.mp φ.toOpenPartialHomeomorph.open_target
    have h0t : (0 : Fin 1 → ℝ) ∈ t := by
      have : x ∈ Subtype.val ⁻¹' t := hpre ▸ hx
      exact this
    have hc : Continuous fun s : ℝ => (fun _ : Fin 1 => s) := continuous_pi fun _ => continuous_id
    obtain ⟨ε, hε, hball⟩ :=
      Metric.isOpen_iff.mp (ht.preimage hc) 0 (show (fun _ : Fin 1 => (0 : ℝ)) ∈ t from h0t)
    have hmem : (fun _ : Fin 1 => ε / 2) ∈ t :=
      hball (by rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos (half_pos hε)]; linarith)
    have hy : (⟨fun _ => ε / 2, (half_pos hε).le⟩ : {p : Fin 1 → ℝ | 0 ≤ p 0}) ∈ φ.target := by
      rw [← hpre]; exact hmem
    have h2 : ε / 2 = 0 :=
      congrArg (fun y : {p : Fin 1 → ℝ | 0 ≤ p 0} => (y : Fin 1 → ℝ) 0) (htx hy)
    linarith [half_pos hε]
  ·
    have hmin : ∀ w, ((φ.toOpenPartialHomeomorph u₀ : _) : Fin 1 → ℝ) 0 ≤
        ((φ.toOpenPartialHomeomorph w : _) : Fin 1 → ℝ) 0 := fun w => by
      rw [hφu₀]
      exact (φ.toOpenPartialHomeomorph w).2
    refine (φ.linearIndependent u₀ hu₀s).ne_zero ⟨0, hn⟩ ?_
    funext a
    rw [Subsingleton.elim a 0]
    simp only [partialDeriv, Pi.zero_apply]
    exact fderiv_apply_eq_zero_of_forall_le
      (g := fun w => ((φ.toOpenPartialHomeomorph w : _) : Fin 1 → ℝ) 0) hmin _

/-- The local parametrization `u ↦ |u|` of the half-line `{p ∈ ℝ¹ | 0 ≤ p 0}` on its interior
`{u | 0 < u 0}`. -/
noncomputable def halfLineParam : LocalParametrization {p : Fin 1 → ℝ | 0 ≤ p 0} 1 where
  toFun u := ⟨fun k => |u k|, abs_nonneg (u 0)⟩
  invFun p := p.1
  source := {u | 0 < u 0}
  target := {p | 0 < p.1 0}
  map_source' u hu := show 0 < |u 0| from abs_pos.mpr (ne_of_gt hu)
  map_target' p hp := hp
  left_inv' u hu := funext fun k => by
    rw [Subsingleton.elim k 0]
    exact abs_of_pos hu
  right_inv' p hp := Subtype.ext <| funext fun k => by
    rw [Subsingleton.elim k 0]
    exact abs_of_pos hp
  open_source := isOpen_lt continuous_const (continuous_apply 0)
  open_target := isOpen_lt continuous_const ((continuous_apply 0).comp continuous_subtype_val)
  continuousOn_toFun :=
    ((continuous_pi fun k => (continuous_apply k).abs).subtype_mk _).continuousOn
  continuousOn_invFun := continuous_subtype_val.continuousOn
  smoothOn a := by
    refine (contDiff_apply ℝ ℝ a).contDiffOn.congr fun u hu => ?_
    show |u a| = u a
    rw [Subsingleton.elim a 0]
    exact abs_of_pos hu
  linearIndependent u hu := by
    refine linearIndependent_unique_iff.mpr fun h => ?_
    have h0 := congrFun h 0
    have heq : (fun w : Fin 1 → ℝ => |w 0|) =ᶠ[𝓝 u] fun w => w 0 := by
      filter_upwards [(isOpen_lt continuous_const (continuous_apply 0)).mem_nhds hu] with w hw
      exact abs_of_pos hw
    have hd : fderiv ℝ (fun w : Fin 1 → ℝ => |w 0|) u = ContinuousLinearMap.proj 0 :=
      heq.fderiv_eq.trans (hasFDerivAt_apply 0 u).fderiv
    simp only [partialDeriv, Pi.zero_apply] at h0
    rw [show (default : Fin 1) = 0 from Subsingleton.elim _ _, hd] at h0
    simp only [ContinuousLinearMap.proj_apply, Pi.single_eq_same] at h0
    exact one_ne_zero h0

/-- Inside `SmoothAt`'s domain (the half-line is no Milnor–Stasheff manifold): at the interior
point `1` of the half-line `{p ∈ ℝ¹ | 0 ≤ p 0}` the inclusion into `ℝ¹` is smooth. -/
theorem smoothAt_val_halfLine_one :
    SmoothAt {p : Fin 1 → ℝ | 0 ≤ p 0} (fun y => (y : Fin 1 → ℝ))
      ⟨fun _ => 1, (zero_le_one : (0 : ℝ) ≤ 1)⟩ := by
  have hx : (⟨fun _ => 1, (zero_le_one : (0 : ℝ) ≤ 1)⟩ : {p : Fin 1 → ℝ | 0 ≤ p 0}) ∈
      halfLineParam.target :=
    show (0 : ℝ) < 1 from one_pos
  exact ⟨1, halfLineParam, hx, halfLineParam.source, halfLineParam.open_source,
    halfLineParam.toOpenPartialHomeomorph.map_target hx, subset_rfl, halfLineParam.smoothOn⟩

/-- At the end point `0` of the half-line `{p ∈ ℝ¹ | 0 ≤ p 0}` (a boundary point), no map is
smooth. -/
theorem not_smoothAt_halfLine_zero (f : {p : Fin 1 → ℝ | 0 ≤ p 0} → B → ℝ) :
    ¬ SmoothAt {p : Fin 1 → ℝ | 0 ≤ p 0} f ⟨0, le_refl (0 : ℝ)⟩ := by
  rintro ⟨n, φ, hx, -⟩
  exact not_mem_target_halfLine_zero φ hx

/-- Boundary points are excluded: no map on the half-line `{p ∈ ℝ¹ | 0 ≤ p 0}` is smooth. -/
theorem not_smooth_halfLine (f : {p : Fin 1 → ℝ | 0 ≤ p 0} → B → ℝ) :
    ¬ ∀ x, SmoothAt {p : Fin 1 → ℝ | 0 ≤ p 0} f x :=
  fun h => not_smoothAt_halfLine_zero f (h _)

end CoordinateSpace

namespace CoordinateSpace

variable {A B : Type*}

/-- Transition maps are smooth: if `ψ` and `φ` are local parametrizations of `M ⊆ ℝ^A`, of any
dimensions `m` and `n`,
and `v ∈ U_φ` with `φ(v) ∈ V_ψ`, then `u ↦ ψ⁻¹(φ(u))` is `C^∞` at `v`. The proof picks finitely
many coordinates of `ℝ^A` in which the derivative of `ψ` at `ψ⁻¹(φ(v))` stays injective, and
inverts `ψ` locally through them by the inverse function theorem.
Original citation: Milnor, Stasheff, Characteristic Classes, §1.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297.
Catalogue: ht-def-smooth-map-at-a-point. -/
theorem contDiffAt_chart_comp {M : Set (A → ℝ)} {m n : ℕ} (ψ : LocalParametrization M m)
    (φ : LocalParametrization M n) {v : Fin n → ℝ} (hv : v ∈ φ.source)
    (hvψ : φ.toOpenPartialHomeomorph v ∈ ψ.target) :
    ContDiffAt ℝ ∞ (fun u => ψ.chart (φ.toOpenPartialHomeomorph u)) v := by
  classical
  set x := φ.toOpenPartialHomeomorph v with hx
  set u0 := ψ.chart x with hu0def
  have hu0 : u0 ∈ ψ.source := ψ.toOpenPartialHomeomorph.map_target hvψ
  let h : (Fin m → ℝ) → A → ℝ := fun w => ((ψ.toOpenPartialHomeomorph w : M) : A → ℝ)
  have hh : ∀ a, ContDiffAt ℝ ∞ (fun w => h w a) u0 := fun a =>
    (ψ.smoothOn a).contDiffAt (ψ.open_source.mem_nhds hu0)
  let D : A → (Fin m → ℝ) →L[ℝ] ℝ := fun a => fderiv ℝ (fun w => h w a) u0
  have hD : ∀ c : Fin m → ℝ, (∀ a, D a c = 0) → c = 0 := by
    intro c hc
    have hsum : ∑ i, c i • partialDeriv
        (fun w => ((ψ.toOpenPartialHomeomorph.toFun w : M) : A → ℝ)) i u0 = 0 := by
      funext a
      have hca := hc a
      have hc' : c = ∑ i, c i • (Pi.single i (1 : ℝ) : Fin m → ℝ) := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      rw [hc', map_sum] at hca
      simpa [partialDeriv, Finset.sum_apply, D, h] using hca
    funext i
    exact Fintype.linearIndependent_iff.mp (ψ.linearIndependent u0 hu0) c hsum i
  have hfin : ∃ S : Finset A, LinearMap.ker
      ((ContinuousLinearMap.pi fun a : S => D a : (Fin m → ℝ) →L[ℝ] (S → ℝ)) :
        (Fin m → ℝ) →ₗ[ℝ] (S → ℝ)) = ⊥ := by
    obtain ⟨K, ⟨S, rfl⟩, hmin⟩ := (wellFounded_lt (α := Submodule ℝ (Fin m → ℝ))).has_min
      (range fun S : Finset A => LinearMap.ker
        ((ContinuousLinearMap.pi fun a : S => D a : (Fin m → ℝ) →L[ℝ] (S → ℝ)) :
          (Fin m → ℝ) →ₗ[ℝ] (S → ℝ)))
      ⟨_, ⟨∅, rfl⟩⟩
    refine ⟨S, eq_bot_iff.mpr fun c hc => ?_⟩
    rw [Submodule.mem_bot]
    refine hD c fun a => ?_
    by_contra ha
    refine hmin _ ⟨insert a S, rfl⟩ (lt_of_le_of_ne ?_ ?_)
    · intro d hd
      rw [LinearMap.mem_ker] at hd ⊢
      funext b
      have := congrFun hd ⟨b.1, Finset.mem_insert_of_mem b.2⟩
      simpa using this
    · intro heq
      have hc' := hc
      dsimp only at heq
      rw [← heq, LinearMap.mem_ker] at hc'
      exact ha (by simpa using congrFun hc' ⟨a, Finset.mem_insert_self a S⟩)
  obtain ⟨S, hS⟩ := hfin
  let Q : (Fin m → ℝ) →L[ℝ] (S → ℝ) := ContinuousLinearMap.pi fun a : S => D a
  obtain ⟨P₀, hP₀⟩ :=
    LinearMap.exists_leftInverse_of_injective (Q : (Fin m → ℝ) →ₗ[ℝ] (S → ℝ)) hS
  let P : (S → ℝ) →L[ℝ] (Fin m → ℝ) := LinearMap.toContinuousLinearMap P₀
  let g : (Fin m → ℝ) → Fin m → ℝ := fun w => P fun a : S => h w a
  have hg : ContDiffAt ℝ ∞ g u0 :=
    P.contDiff.contDiffAt.comp u0 (contDiffAt_pi.mpr fun a => hh a)
  have hQ : HasFDerivAt (fun w (a : S) => h w a) Q u0 :=
    hasFDerivAt_pi.mpr fun a => ((hh a).differentiableAt (by simp)).hasFDerivAt
  have hg' : HasFDerivAt g
      ((ContinuousLinearEquiv.refl ℝ (Fin m → ℝ) : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ))) u0 := by
    refine (P.hasFDerivAt.comp u0 hQ).congr_fderiv (ContinuousLinearMap.ext fun c => ?_)
    have := LinearMap.congr_fun hP₀ c
    simp only [P, Q] at this ⊢
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
      LinearMap.coe_toContinuousLinearMap']
    exact this
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let Γ := hg.toOpenPartialHomeomorph g hg' hn
  have hΓ : Γ.source ∈ 𝓝 u0 :=
    Γ.open_source.mem_nhds (hg.mem_toOpenPartialHomeomorph_source hg' hn)
  have hinv : ContDiffAt ℝ ∞ Γ.symm (g u0) := hg.to_localInverse hg' hn
  have key : ∀ y : M, y ∈ ψ.target → ψ.chart y ∈ Γ.source →
      ψ.chart y = Γ.symm (P fun a : S => (y : A → ℝ) a) := by
    intro y hy hyΓ
    have hgy : g (ψ.chart y) = P (fun a : S => (y : A → ℝ) a) := by
      simp only [g, h]
      rw [show ψ.toOpenPartialHomeomorph (ψ.chart y) = y from
        ψ.toOpenPartialHomeomorph.right_inv hy]
    rw [← hgy]
    exact (Γ.left_inv hyΓ).symm
  have hcont : ContinuousAt (fun u => ψ.chart (φ.toOpenPartialHomeomorph u)) v := by
    have h2 : ContinuousAt ψ.chart x := ψ.toOpenPartialHomeomorph.continuousAt_symm hvψ
    exact h2.comp (φ.toOpenPartialHomeomorph.continuousAt hv)
  have hev : ∀ᶠ u in 𝓝 v, φ.toOpenPartialHomeomorph u ∈ ψ.target ∧
      ψ.chart (φ.toOpenPartialHomeomorph u) ∈ Γ.source :=
    ((φ.toOpenPartialHomeomorph.continuousAt hv).eventually
      (ψ.toOpenPartialHomeomorph.open_target.mem_nhds hvψ)).and (hcont.eventually hΓ)
  have hin : ContDiffAt ℝ ∞
      (fun u => P fun a : S => ((φ.toOpenPartialHomeomorph u : M) : A → ℝ) a) v :=
    P.contDiff.contDiffAt.comp v
      (contDiffAt_pi.mpr fun a => (φ.smoothOn a).contDiffAt (φ.open_source.mem_nhds hv))
  have hgv : (P fun a : S => ((φ.toOpenPartialHomeomorph v : M) : A → ℝ) a) = g u0 := by
    simp only [g, h, u0]
    rw [show ψ.toOpenPartialHomeomorph (ψ.chart x) = x from
      ψ.toOpenPartialHomeomorph.right_inv hvψ]
  have hk : ContDiffAt ℝ ∞
      (fun u => Γ.symm (P fun a : S => ((φ.toOpenPartialHomeomorph u : M) : A → ℝ) a)) v := by
    refine ContDiffAt.comp v ?_ hin
    rw [hgv]
    exact hinv
  refine hk.congr_of_eventuallyEq ?_
  filter_upwards [hev] with u hu
  exact key _ hu.1 hu.2

/-- Chart independence: on a smooth `n`-manifold `M ⊆ ℝ^A`, `SmoothAt M f x` holds iff for every
local parametrization `(U, V, h)` of `M` by `ℝ^n` with `x ∈ V` the composite `f ∘ h` is smooth
throughout an open neighbourhood `W ⊆ U` of `h⁻¹(x)`. So the existential choice of a
parametrization (of any dimension) in `SmoothAt` gives the notion of smoothness on a manifold.
Original citation: Milnor, Stasheff, Characteristic Classes, §1.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, Lemma 6.4; Petrunin–Zamora
Barrera, What is differential geometry: curves and surfaces, arXiv:2012.11814.
Catalogue: ht-def-smooth-map-at-a-point. -/
theorem smoothAt_iff_forall_param {M : Set (A → ℝ)} {n : ℕ} (hM : IsSmoothManifold M n)
    (f : M → B → ℝ) (x : M) :
    SmoothAt M f x ↔ ∀ φ : LocalParametrization M n, x ∈ φ.target →
      ∃ W : Set (Fin n → ℝ), IsOpen W ∧ φ.chart x ∈ W ∧ W ⊆ φ.source ∧
        SmoothOn (fun u => f (φ.toOpenPartialHomeomorph u)) W := by
  constructor
  · rintro ⟨m, ψ, hxψ, W, hW, hxW, -, hf⟩ φ hxφ
    refine ⟨φ.source ∩ φ.toOpenPartialHomeomorph ⁻¹' (ψ.target ∩ ψ.chart ⁻¹' W),
      φ.toOpenPartialHomeomorph.isOpen_inter_preimage (ψ.chart.isOpen_inter_preimage hW),
      ?_, inter_subset_left, ?_⟩
    · have h1 : φ.toOpenPartialHomeomorph (φ.chart x) = x :=
        φ.toOpenPartialHomeomorph.right_inv hxφ
      refine ⟨φ.toOpenPartialHomeomorph.map_target hxφ, ?_⟩
      rw [mem_preimage, h1]
      exact ⟨hxψ, hxW⟩
    · intro b u hu
      obtain ⟨hu1, hu2, hu3⟩ := hu
      have hT := contDiffAt_chart_comp ψ φ hu1 hu2
      have hF : ContDiffAt ℝ ∞ (fun w => f (ψ.toOpenPartialHomeomorph w) b)
          (ψ.chart (φ.toOpenPartialHomeomorph u)) :=
        (hf b).contDiffAt (hW.mem_nhds hu3)
      refine ((hF.comp u hT).congr_of_eventuallyEq ?_).contDiffWithinAt
      filter_upwards [(φ.toOpenPartialHomeomorph.continuousAt hu1).eventually
        (ψ.toOpenPartialHomeomorph.open_target.mem_nhds hu2)] with w hw
      simp only [Function.comp_apply]
      rw [show ψ.toOpenPartialHomeomorph (ψ.chart (φ.toOpenPartialHomeomorph w)) =
        φ.toOpenPartialHomeomorph w from ψ.toOpenPartialHomeomorph.right_inv hw]
  · intro h
    obtain ⟨φ, hφ⟩ := hM x x.2
    exact ⟨n, φ, hφ, h φ hφ⟩

end CoordinateSpace
