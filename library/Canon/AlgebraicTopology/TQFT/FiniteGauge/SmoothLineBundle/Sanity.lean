/-
Tests for multiplicative line bundles over Lie groups.
-/
import Canon.AlgebraicTopology.TQFT.FiniteGauge.SmoothLineBundle
import Canon.AlgebraicTopology.SingularHomology.Chains
import Canon.AlgebraicTopology.TQFT.FiniteGauge.Bundle
import Canon.AlgebraicTopology.TQFT.Equivariant.Basic
import Canon.AlgebraicTopology.TQFT.PushPull
import Canon.AlgebraicTopology.TQFT.FiniteGauge.MetrizedLine
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.Comma.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.LinearAlgebra.Contraction
import Mathlib.RepresentationTheory.Basic
import Canon.AlgebraicTopology.TQFT.Morse
import Canon.Lemmas.FiniteGauge.SmoothCocycle
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.GroupTheory.GroupExtension.Defs
import Mathlib.Topology.Instances.ZMod

/-!
# Tests for multiplicative line bundles over Lie groups

For `SmoothMultiplicativeLineBundle`:

* the smooth sections: the hermitian metric is smooth; the smooth sections are a module over the
  smooth functions; a smooth section which does not vanish at a point is a frame near the point,
  and the transition functions of such frames are smooth; with a frame on all of `G` the smooth
  sections are its products by the smooth functions; the law of local triviality comes with the
  characterisation of the smooth sections;
* the extension by the circle: the line over the identity has exactly one nonzero vector `e` with
  `θ (e ⊗ e) = e`, it has norm one and is a two-sided unit; nonzero vectors have inverses; the
  unit vectors of a line are a torsor under the circle group, and the multiples of `e` commute
  with every vector;
* the central extension: the unit vectors of the lines are a group under `θ`, and with the
  circle group of the unit vectors over the identity and the projection to `G` they form an
  extension of `G` by the circle group, which is central;
* the cocycle `c` of a smooth frame `s`, `θ (s x ⊗ s y) = c (x, y) s (x y)`: it is smooth, of
  modulus one for a frame of unit vectors, and satisfies the cocycle identity;
* examples: the line bundle of a smooth cocycle of modulus one, the trivial line bundle, and the
  Pauli extension of `ℤ/2 × ℤ/2`, a compact Lie group of dimension zero, with its product
  `(-1) ^ (x₂ y₁)` times the product of `ℂ`, the anticommutation of the vectors over `(1, 0)`
  and `(0, 1)`, and its group of unit vectors, which is not commutative;
* the link with `MultiplicativeLineBundle`: over a discrete group, a Lie group of dimension zero,
  every section is smooth and the multiplicative line bundles are the families of lines with an
  associative isometric product;
* what fails: over the circle group the sections of the trivial line bundle are not all smooth,
  and the coboundary of a function which is not continuous is not the cocycle of a smooth frame
  of any multiplicative line bundle.
-/

namespace SmoothLineBundleSanity

open scoped Manifold ContDiff InnerProductSpace TensorProduct Topology

open CategoryTheory.Groupoid.MultiplicativeLineBundle (complexLine scaledMul scaledMul_tmul
  signCircle pauliSign)

universe v w

section General

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type v} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] (K : SmoothMultiplicativeLineBundle.{v, w} I G)

/-! ### The smooth sections -/

/-- The hermitian metric is smooth: the hermitian product of two smooth sections is a smooth
function on `G`. -/
theorem contMDiff_inner {s t : ∀ x, K.line x} (hs : s ∈ K.smoothSections)
    (ht : t ∈ K.smoothSections) : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x => ⟪s x, t x⟫_ℂ :=
  (K.mem_smoothSections_iff t).1 ht s hs

/-- The zero section is smooth. -/
theorem zero_mem_smoothSections : (0 : ∀ x, K.line x) ∈ K.smoothSections := by
  rw [K.mem_smoothSections_iff]
  intro s _
  simp only [Pi.zero_apply, inner_zero_right]
  exact contMDiff_const

/-- The sum of two smooth sections is smooth. -/
theorem add_mem_smoothSections {s t : ∀ x, K.line x} (hs : s ∈ K.smoothSections)
    (ht : t ∈ K.smoothSections) : s + t ∈ K.smoothSections := by
  rw [K.mem_smoothSections_iff]
  intro u hu
  simp only [Pi.add_apply, inner_add_right]
  exact (contMDiff_inner K hu hs).add (contMDiff_inner K hu ht)

/-- The product of a smooth section by a smooth complex function is smooth: the smooth sections
are a module over the smooth functions. -/
theorem smul_mem_smoothSections {g : G → ℂ} (hg : ContMDiff I 𝓘(ℝ, ℂ) ∞ g) {s : ∀ x, K.line x}
    (hs : s ∈ K.smoothSections) : (fun x => g x • s x) ∈ K.smoothSections := by
  rw [K.mem_smoothSections_iff]
  intro u hu
  simp only [inner_smul_right]
  exact SmoothCocycle.contMDiff_mul hg (contMDiff_inner K hu hs)

omit [Group G] [LieGroup I ∞ G] in
/-- The law of local triviality comes with the characterisation of the smooth sections: a set of
sections of a family of lines which contains exactly the sections whose hermitian products with
its members are smooth has, at every point, a member which does not vanish there. -/
theorem exists_ne_zero_of_mem_iff (line : G → MetrizedLine.{w}) (S : Set (∀ x, line x))
    (hS : ∀ t : ∀ x, line x, t ∈ S ↔ ∀ s ∈ S, ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x => ⟪s x, t x⟫_ℂ)
    (x : G) : ∃ s ∈ S, s x ≠ 0 := by
  classical
  by_contra hcon
  push Not at hcon
  have : Nontrivial (line x) := Module.nontrivial_of_finrank_eq_succ (line x).finrank_eq_one
  obtain ⟨e, he⟩ := exists_ne (0 : line x)
  have ht : Function.update (0 : ∀ y, line y) x e ∈ S := by
    rw [hS]
    intro s hs
    have h0 : (fun y => ⟪s y, Function.update (0 : ∀ y, line y) x e y⟫_ℂ) = fun _ => 0 := by
      funext y
      by_cases hy : y = x
      · subst hy
        rw [hcon s hs, inner_zero_left]
      · rw [Function.update_of_ne hy, Pi.zero_apply, inner_zero_right]
    rw [h0]
    exact contMDiff_const
  exact he (by simpa using hcon _ ht)

/-- A smooth section does not vanish on an open subset of `G`. -/
theorem isOpen_setOf_ne_zero {s : ∀ x, K.line x} (hs : s ∈ K.smoothSections) :
    IsOpen {x | s x ≠ 0} := by
  have h : {x | s x ≠ 0} = (fun x => ⟪s x, s x⟫_ℂ) ⁻¹' {0}ᶜ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff,
      inner_self_eq_zero]
  rw [h]
  exact isOpen_compl_singleton.preimage (contMDiff_inner K hs hs).continuous

/-- Local triviality: a smooth section `s` which does not vanish at a point is a frame near this
point, every smooth section being near the point the product of `s` by a function smooth at the
point. -/
theorem exists_eventually_eq_smul {s t : ∀ x, K.line x} (hs : s ∈ K.smoothSections)
    (ht : t ∈ K.smoothSections) {x₀ : G} (h0 : s x₀ ≠ 0) :
    ∃ g : G → ℂ, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ g x₀ ∧ ∀ᶠ x in 𝓝 x₀, t x = g x • s x :=
  ⟨fun x => ⟪s x, t x⟫_ℂ / ⟪s x, s x⟫_ℂ,
    SmoothCocycle.contMDiffAt_div (contMDiff_inner K hs ht x₀) (contMDiff_inner K hs hs x₀)
      (inner_self_ne_zero.2 h0),
    Filter.eventually_of_mem ((isOpen_setOf_ne_zero K hs).mem_nhds h0) fun x hx =>
      (SmoothCocycle.inner_div_inner_smul (K.line x).finrank_eq_one hx (t x)).symm⟩

/-- The transition function of two smooth sections which do not vanish at a point is smooth at
this point. -/
theorem contMDiffAt_transition {s t : ∀ x, K.line x} (hs : s ∈ K.smoothSections)
    (ht : t ∈ K.smoothSections) {x₀ : G} (h0 : s x₀ ≠ 0) :
    ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun x => ⟪s x, t x⟫_ℂ / ⟪s x, s x⟫_ℂ) x₀ :=
  SmoothCocycle.contMDiffAt_div (contMDiff_inner K hs ht x₀) (contMDiff_inner K hs hs x₀)
    (inner_self_ne_zero.2 h0)

/-- A line bundle with a smooth frame is trivial: the smooth sections are the products of the
frame by the smooth functions. -/
theorem mem_smoothSections_iff_of_frame {s : ∀ x, K.line x} (hs : s ∈ K.smoothSections)
    (h0 : ∀ x, s x ≠ 0) (t : ∀ x, K.line x) :
    t ∈ K.smoothSections ↔ ∃ g : G → ℂ, ContMDiff I 𝓘(ℝ, ℂ) ∞ g ∧ t = fun x => g x • s x := by
  constructor
  · intro ht
    exact ⟨fun x => ⟪s x, t x⟫_ℂ / ⟪s x, s x⟫_ℂ,
      SmoothCocycle.contMDiff_div (contMDiff_inner K hs ht) (contMDiff_inner K hs hs)
        fun x => inner_self_ne_zero.2 (h0 x),
      funext fun x =>
        (SmoothCocycle.inner_div_inner_smul (K.line x).finrank_eq_one (h0 x) (t x)).symm⟩
  · rintro ⟨g, hg, rfl⟩
    exact smul_mem_smoothSections K hg hs

/-! ### The unit and the circle -/

/-- The product of nonzero vectors is nonzero. -/
theorem mul_tmul_ne_zero {x y z : G} (h : x * y = z) {a : K.line x} {b : K.line y} (ha : a ≠ 0)
    (hb : b ≠ 0) : K.mul h (a ⊗ₜ b) ≠ 0 := by
  rw [← norm_ne_zero_iff, K.norm_mul]
  exact mul_ne_zero (norm_ne_zero_iff.2 ha) (norm_ne_zero_iff.2 hb)

/-- The isomorphism `θ` is unitary: the hermitian product of two products is the product of the
hermitian products of the factors. -/
theorem inner_mul_tmul {x y z : G} (h : x * y = z) (a a' : K.line x) (b b' : K.line y) :
    ⟪K.mul h (a ⊗ₜ b), K.mul h (a' ⊗ₜ b')⟫_ℂ = ⟪a, a'⟫_ℂ * ⟪b, b'⟫_ℂ := by
  by_cases ha : a = 0
  · subst ha
    simp
  by_cases hb : b = 0
  · subst hb
    simp
  obtain ⟨c, rfl⟩ := exists_smul_eq_of_finrank_eq_one (K.line x).finrank_eq_one ha a'
  obtain ⟨d, rfl⟩ := exists_smul_eq_of_finrank_eq_one (K.line y).finrank_eq_one hb b'
  rw [TensorProduct.smul_tmul_smul, map_smul, inner_smul_right, inner_smul_right,
    inner_smul_right, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
    inner_self_eq_norm_sq_to_K, K.norm_mul]
  push_cast
  ring

/-- The unit: the line over the identity of `G` has exactly one nonzero vector `e` with
`θ (e ⊗ e) = e`. -/
theorem existsUnique_unit : ∃! e : K.line 1, e ≠ 0 ∧ K.mul (one_mul 1) (e ⊗ₜ e) = e := by
  have : Nontrivial (K.line 1) := Module.nontrivial_of_finrank_eq_succ (K.line 1).finrank_eq_one
  obtain ⟨a, ha⟩ := exists_ne (0 : K.line 1)
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one (K.line 1).finrank_eq_one ha
    (K.mul (one_mul 1) (a ⊗ₜ a))
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hc
    exact mul_tmul_ne_zero K _ ha ha hc.symm
  refine ⟨c⁻¹ • a, ⟨smul_ne_zero (inv_ne_zero hc0) ha, ?_⟩, ?_⟩
  · rw [TensorProduct.smul_tmul_smul, map_smul, ← hc, smul_smul, mul_assoc, inv_mul_cancel₀ hc0,
      mul_one]
  · rintro e' ⟨he', hee'⟩
    obtain ⟨d, rfl⟩ := exists_smul_eq_of_finrank_eq_one (K.line 1).finrank_eq_one ha e'
    have hd0 : d ≠ 0 := by
      rintro rfl
      exact he' (zero_smul _ _)
    rw [TensorProduct.smul_tmul_smul, map_smul, ← hc, smul_smul] at hee'
    have hd : d * d * c = d := smul_left_injective ℂ ha hee'
    have hdc : d = c⁻¹ := by
      field_simp
      exact mul_left_cancel₀ hd0 (by rw [← mul_assoc, hd, mul_one])
    rw [hdc]

/-- The unit has norm one. -/
theorem norm_unit {e : K.line 1} (he : e ≠ 0) (hee : K.mul (one_mul 1) (e ⊗ₜ e) = e) :
    ‖e‖ = 1 := by
  have h := congrArg norm hee
  rw [K.norm_mul] at h
  exact mul_left_cancel₀ (norm_ne_zero_iff.2 he) (h.trans (mul_one _).symm)

/-- The unit is a left unit of the product `θ`. -/
theorem mul_unit_left {e : K.line 1} (he : e ≠ 0) (hee : K.mul (one_mul 1) (e ⊗ₜ e) = e) {x : G}
    (a : K.line x) : K.mul (one_mul x) (e ⊗ₜ a) = a := by
  have hidem : K.mul (one_mul x) (e ⊗ₜ K.mul (one_mul x) (e ⊗ₜ a)) =
      K.mul (one_mul x) (e ⊗ₜ a) := by
    rw [← K.mul_assoc (one_mul 1) (one_mul x) (one_mul x) (one_mul x), hee]
  have h0 : ‖K.mul (one_mul x) (e ⊗ₜ (K.mul (one_mul x) (e ⊗ₜ a) - a))‖ = 0 := by
    rw [TensorProduct.tmul_sub, map_sub, hidem, sub_self, norm_zero]
  rw [K.norm_mul, mul_eq_zero] at h0
  exact sub_eq_zero.1 (norm_eq_zero.1 (h0.resolve_left (norm_ne_zero_iff.2 he)))

/-- The unit is a right unit of the product `θ`. -/
theorem mul_unit_right {e : K.line 1} (he : e ≠ 0) (hee : K.mul (one_mul 1) (e ⊗ₜ e) = e) {x : G}
    (a : K.line x) : K.mul (mul_one x) (a ⊗ₜ e) = a := by
  have hidem : K.mul (mul_one x) (K.mul (mul_one x) (a ⊗ₜ e) ⊗ₜ e) =
      K.mul (mul_one x) (a ⊗ₜ e) := by
    rw [K.mul_assoc (mul_one x) (one_mul 1) (mul_one x) (mul_one x), hee]
  have h0 : ‖K.mul (mul_one x) ((K.mul (mul_one x) (a ⊗ₜ e) - a) ⊗ₜ e)‖ = 0 := by
    rw [TensorProduct.sub_tmul, map_sub, hidem, sub_self, norm_zero]
  rw [K.norm_mul, mul_eq_zero] at h0
  exact sub_eq_zero.1 (norm_eq_zero.1 (h0.resolve_right (norm_ne_zero_iff.2 he)))

/-- Inverses: a nonzero vector over `x` has a right inverse over `x⁻¹`, of norm one when the
vector has norm one. -/
theorem exists_mul_eq {x : G} {a : K.line x} (ha : a ≠ 0) (e : K.line 1) :
    ∃ b : K.line x⁻¹, K.mul (mul_inv_cancel x) (a ⊗ₜ b) = e ∧ ‖a‖ * ‖b‖ = ‖e‖ := by
  have : FiniteDimensional ℂ (K.line x⁻¹) :=
    Module.finite_of_finrank_eq_succ (K.line x⁻¹).finrank_eq_one
  have : FiniteDimensional ℂ (K.line 1) :=
    Module.finite_of_finrank_eq_succ (K.line 1).finrank_eq_one
  let φ : K.line x⁻¹ →ₗ[ℂ] K.line 1 :=
    (K.mul (mul_inv_cancel x)).toLinearMap ∘ₗ TensorProduct.mk ℂ _ _ a
  have hφ : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro b hb
    by_contra hb0
    exact mul_tmul_ne_zero K _ ha hb0 hb
  obtain ⟨b, hb⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    ((K.line x⁻¹).finrank_eq_one.trans (K.line 1).finrank_eq_one.symm)).1 hφ e
  exact ⟨b, hb, by rw [← K.norm_mul (mul_inv_cancel x), ← hb]; rfl⟩

/-- The unit vectors of the line over a point are a torsor under the circle group: two of them
differ by exactly one complex number of modulus one. -/
theorem existsUnique_circle_smul {x : G} {a b : K.line x} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    ∃! z : Circle, (z : ℂ) • a = b := by
  have ha0 : a ≠ 0 := fun h => by simp [h] at ha
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one (K.line x).finrank_eq_one ha0 b
  have hnorm : ‖c‖ = 1 := by
    have h := congrArg norm hc
    rwa [norm_smul, ha, hb, mul_one] at h
  refine ⟨⟨c, mem_sphere_zero_iff_norm.2 hnorm⟩, hc, fun z hz => ?_⟩
  exact Subtype.ext (smul_left_injective ℂ ha0 (hz.trans hc.symm))

/-- The circle is central: the multiples of the unit commute with every vector. -/
theorem mul_smul_unit_comm {e : K.line 1} (he : e ≠ 0) (hee : K.mul (one_mul 1) (e ⊗ₜ e) = e)
    (z : ℂ) {x : G} (a : K.line x) :
    K.mul (one_mul x) ((z • e) ⊗ₜ a) = K.mul (mul_one x) (a ⊗ₜ (z • e)) := by
  rw [← TensorProduct.smul_tmul', map_smul, mul_unit_left K he hee, TensorProduct.tmul_smul,
    map_smul, mul_unit_right K he hee]

/-! ### The cocycle of a smooth frame -/

/-- The cocycle of a frame, with the product indexed by a proof of `x * y = z`. -/
theorem mul_frame {s : ∀ x, K.line x} {c : G × G → ℂ}
    (hc : ∀ x y, K.mul rfl (s x ⊗ₜ s y) = c (x, y) • s (x * y)) {x y z : G} (h : x * y = z) :
    K.mul h (s x ⊗ₜ s y) = c (x, y) • s z := by
  subst h
  exact hc x y

/-- The isomorphism `θ` is smooth: the cocycle `c` of a smooth frame `s` of the line bundle,
`θ (s x ⊗ s y) = c (x, y) s (x y)`, is a smooth function on `G × G`. -/
theorem contMDiff_cocycle {s : ∀ x, K.line x} (hs : s ∈ K.smoothSections) (h0 : ∀ x, s x ≠ 0)
    {c : G × G → ℂ} (hc : ∀ x y, K.mul rfl (s x ⊗ₜ s y) = c (x, y) • s (x * y)) :
    ContMDiff (I.prod I) 𝓘(ℝ, ℂ) ∞ c := by
  have hden : ContMDiff (I.prod I) 𝓘(ℝ, ℂ) ∞
      fun p : G × G => ⟪s (p.1 * p.2), s (p.1 * p.2)⟫_ℂ :=
    (contMDiff_inner K hs hs).comp (contMDiff_mul I ∞)
  have h := SmoothCocycle.contMDiff_div (K.contMDiff_mul s hs s hs s hs) hden
    fun p => inner_self_ne_zero.2 (h0 _)
  have hfun : c = fun p : G × G =>
      ⟪s (p.1 * p.2), K.mul rfl (s p.1 ⊗ₜ s p.2)⟫_ℂ / ⟪s (p.1 * p.2), s (p.1 * p.2)⟫_ℂ := by
    funext p
    rw [hc, inner_smul_right, mul_div_cancel_right₀ _ (inner_self_ne_zero.2 (h0 _))]
  rw [hfun]
  exact h

/-- The isomorphism `θ` is unitary: the cocycle of a frame of unit vectors has modulus one. -/
theorem norm_cocycle {s : ∀ x, K.line x} (h1 : ∀ x, ‖s x‖ = 1) {c : G × G → ℂ}
    (hc : ∀ x y, K.mul rfl (s x ⊗ₜ s y) = c (x, y) • s (x * y)) (x y : G) : ‖c (x, y)‖ = 1 := by
  have h := congrArg norm (hc x y)
  rw [K.norm_mul, norm_smul, h1, h1, h1, mul_one, mul_one] at h
  exact h.symm

/-- Associativity: the cocycle of a frame satisfies the cocycle identity. -/
theorem cocycle_mul_cocycle {s : ∀ x, K.line x} (h0 : ∀ x, s x ≠ 0) {c : G × G → ℂ}
    (hc : ∀ x y, K.mul rfl (s x ⊗ₜ s y) = c (x, y) • s (x * y)) (x y z : G) :
    c (x, y) * c (x * y, z) = c (y, z) * c (x, y * z) := by
  have h := K.mul_assoc (rfl : x * y = x * y) (rfl : y * z = y * z) (rfl : x * y * z = x * y * z)
    (mul_assoc x y z).symm (s x) (s y) (s z)
  rw [hc x y, hc y z, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_smul, map_smul,
    mul_frame K hc, mul_frame K hc, smul_smul, smul_smul] at h
  exact smul_left_injective ℂ (h0 _) h

/-! ### The central extension -/

/-- The unit vectors of the lines of `K`: the total space `G^τ` of the extension which `K`
encodes. -/
def UnitVectors (K : SmoothMultiplicativeLineBundle.{v, w} I G) : Type (max v w) :=
  Σ x : G, Metric.sphere (0 : K.line x) 1

namespace UnitVectors

variable {K}

/-- The unit of the line over the identity of `G`. -/
noncomputable def unit (K : SmoothMultiplicativeLineBundle.{v, w} I G) : K.line 1 :=
  Classical.choose (existsUnique_unit K).exists

theorem unit_ne_zero : unit K ≠ 0 :=
  (Classical.choose_spec (existsUnique_unit K).exists).1

theorem mul_unit_unit : K.mul (one_mul 1) (unit K ⊗ₜ unit K) = unit K :=
  (Classical.choose_spec (existsUnique_unit K).exists).2

theorem norm_unit_eq_one : ‖unit K‖ = 1 :=
  norm_unit K unit_ne_zero mul_unit_unit

theorem norm_vec (p : UnitVectors K) : ‖p.2.1‖ = 1 :=
  mem_sphere_zero_iff_norm.1 p.2.2

theorem vec_ne_zero (p : UnitVectors K) : p.2.1 ≠ 0 := fun h => by
  have := norm_vec p
  rw [h, norm_zero] at this
  exact zero_ne_one this

/-- The inverse of a unit vector over `x`: the vector over `x⁻¹` whose product with it is the
unit. -/
noncomputable def invVec (p : UnitVectors K) : K.line p.1⁻¹ :=
  Classical.choose (exists_mul_eq K (vec_ne_zero p) (unit K))

theorem mul_invVec (p : UnitVectors K) :
    K.mul (mul_inv_cancel p.1) (p.2.1 ⊗ₜ invVec p) = unit K :=
  (Classical.choose_spec (exists_mul_eq K (vec_ne_zero p) (unit K))).1

theorem norm_invVec (p : UnitVectors K) : ‖invVec p‖ = 1 := by
  have h : ‖p.2.1‖ * ‖invVec p‖ = ‖unit K‖ :=
    (Classical.choose_spec (exists_mul_eq K (vec_ne_zero p) (unit K))).2
  rwa [norm_vec, one_mul, norm_unit_eq_one] at h

/-- The unit vector `a` of the line over `x`, as a point of the total space. -/
def mk (x : G) (a : Metric.sphere (0 : K.line x) 1) : UnitVectors K :=
  Sigma.mk x a

/-- The product of unit vectors is the product `θ`. -/
noncomputable instance : Mul (UnitVectors K) :=
  ⟨fun p q => mk (p.1 * q.1) ⟨K.mul rfl (p.2.1 ⊗ₜ q.2.1), by
    rw [mem_sphere_zero_iff_norm, K.norm_mul, norm_vec, norm_vec, one_mul]⟩⟩

noncomputable instance : One (UnitVectors K) :=
  ⟨mk 1 ⟨unit K, mem_sphere_zero_iff_norm.2 norm_unit_eq_one⟩⟩

noncomputable instance : Inv (UnitVectors K) :=
  ⟨fun p => mk p.1⁻¹ ⟨invVec p, mem_sphere_zero_iff_norm.2 (norm_invVec p)⟩⟩

/-- The product of the unit vectors `a` over `x` and `b` over `y` is `θ (a ⊗ b)` over `x y`. -/
theorem mk_mul_mk {x y z : G} (h : x * y = z) (a : Metric.sphere (0 : K.line x) 1)
    (b : Metric.sphere (0 : K.line y) 1) (c : Metric.sphere (0 : K.line z) 1)
    (hc : K.mul h (a.1 ⊗ₜ b.1) = c.1) :
    mk x a * mk y b = mk z c := by
  subst h
  exact congrArg (mk (x * y)) (Subtype.ext hc)

/-- The unit vectors of the lines of `K` are a group under the product `θ`. -/
noncomputable instance : Group (UnitVectors K) :=
  Group.ofRightAxioms
    (fun p q r => (mk_mul_mk (mul_assoc p.1 q.1 r.1).symm p.2 (q * r).2 (p * q * r).2
      (K.mul_assoc rfl rfl rfl (mul_assoc p.1 q.1 r.1).symm p.2.1 q.2.1 r.2.1).symm).symm)
    (fun p => mk_mul_mk (mul_one p.1) p.2 (1 : UnitVectors K).2 p.2
      (mul_unit_right K unit_ne_zero mul_unit_unit p.2.1))
    (fun p => mk_mul_mk (mul_inv_cancel p.1) p.2 p⁻¹.2 (1 : UnitVectors K).2 (mul_invVec p))

/-- The multiple of the unit by a complex number of modulus one, a unit vector over the
identity. -/
noncomputable def circle (K : SmoothMultiplicativeLineBundle.{v, w} I G) :
    Circle →* UnitVectors K where
  toFun z := mk 1 ⟨(z : ℂ) • unit K, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Circle.norm_coe, one_mul, norm_unit_eq_one]⟩
  map_one' := congrArg (mk 1) (Subtype.ext
    (show ((1 : Circle) : ℂ) • unit K = unit K by rw [Circle.coe_one, one_smul]))
  map_mul' z w := (mk_mul_mk (one_mul 1) _ _ _ (by
    rw [TensorProduct.smul_tmul_smul, map_smul, mul_unit_unit]
    exact congrArg (fun c : ℂ => c • unit K) (Circle.coe_mul z w).symm)).symm

/-- The projection of the unit vectors to `G`. -/
noncomputable def proj (K : SmoothMultiplicativeLineBundle.{v, w} I G) : UnitVectors K →* G where
  toFun p := p.1
  map_one' := rfl
  map_mul' _ _ := rfl

variable (K) in
/-- The central extension `𝕋 → G^τ → G` which `K` encodes: `G^τ` is the group of the unit vectors
of the lines of `K`, the circle group is the group of the unit vectors over the identity, and
the projection carries a vector of the line over `x` to `x`. -/
noncomputable def extension : GroupExtension Circle (UnitVectors K) G where
  inl := circle K
  rightHom := proj K
  inl_injective z w h := by
    have h2 : (z : ℂ) • unit K = (w : ℂ) • unit K :=
      congrArg Subtype.val (eq_of_heq (Sigma.ext_iff.1 h).2)
    exact Subtype.ext (smul_left_injective ℂ unit_ne_zero h2)
  range_inl_eq_ker_rightHom := by
    ext p
    constructor
    · rintro ⟨z, rfl⟩
      exact MonoidHom.mem_ker.2 rfl
    · intro hp
      obtain ⟨x, a⟩ := p
      have hx : x = 1 := MonoidHom.mem_ker.1 hp
      subst hx
      obtain ⟨z, hz, -⟩ := existsUnique_circle_smul K norm_unit_eq_one
        (mem_sphere_zero_iff_norm.1 a.2)
      exact ⟨z, congrArg (mk 1) (Subtype.ext hz)⟩
  rightHom_surjective x := by
    have : Nontrivial (K.line x) := Module.nontrivial_of_finrank_eq_succ (K.line x).finrank_eq_one
    obtain ⟨a, ha⟩ := exists_ne (0 : K.line x)
    exact ⟨mk x ⟨(‖a‖ : ℂ)⁻¹ • a, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm ha)⟩, rfl⟩

/-- The extension is central: the circle commutes with every unit vector. -/
theorem commute_inl (z : Circle) (p : UnitVectors K) : Commute ((extension K).inl z) p := by
  have hz : ‖(z : ℂ) • p.2.1‖ = 1 := by
    rw [norm_smul, Circle.norm_coe, one_mul, norm_vec]
  have h1 : circle K z * p = mk p.1 ⟨(z : ℂ) • p.2.1, mem_sphere_zero_iff_norm.2 hz⟩ :=
    mk_mul_mk (one_mul p.1) _ p.2 _ (by
      rw [← TensorProduct.smul_tmul', map_smul, mul_unit_left K unit_ne_zero mul_unit_unit])
  have h2 : p * circle K z = mk p.1 ⟨(z : ℂ) • p.2.1, mem_sphere_zero_iff_norm.2 hz⟩ :=
    mk_mul_mk (mul_one p.1) p.2 _ _ (by
      rw [TensorProduct.tmul_smul, map_smul, mul_unit_right K unit_ne_zero mul_unit_unit])
  exact h1.trans h2.symm

end UnitVectors

/-! ### The line bundle of a smooth cocycle -/

/-- The multiplicative line bundle of a smooth cocycle `c` on `G` with values of modulus one:
every line is `ℂ`, the smooth sections are the smooth functions, and `θ_{x,y}` is the product of
`ℂ` times `c x y`. -/
noncomputable def ofCocycle (c : G → G → ℂ) (hc : ∀ x y, ‖c x y‖ = 1)
    (hsm : ContMDiff (I.prod I) 𝓘(ℝ, ℂ) ∞ fun p : G × G => c p.1 p.2)
    (hassoc : ∀ x y z, c x y * c (x * y) z = c y z * c x (y * z)) :
    SmoothMultiplicativeLineBundle.{v, 0} I G where
  line _ := complexLine
  smoothSections := {t : G → ℂ | ContMDiff I 𝓘(ℝ, ℂ) ∞ t}
  mem_smoothSections_iff t := SmoothCocycle.contMDiff_iff_inner t
  exists_ne_zero _ := ⟨fun _ => (1 : ℂ),
    (contMDiff_const : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun _ : G => (1 : ℂ)), (one_ne_zero : (1 : ℂ) ≠ 0)⟩
  mul {x y _} _ := scaledMul (c x y) (norm_ne_zero_iff.1 (by rw [hc]; exact one_ne_zero))
  norm_mul {x y _} _ a b := SmoothCocycle.norm_scaledMul (hc x y) _ a b
  contMDiff_mul _ hs _ ht _ hu := SmoothCocycle.contMDiff_inner_scaledMul
    (fun x y => norm_ne_zero_iff.1 (by rw [hc]; exact one_ne_zero)) hsm hs ht hu
  mul_assoc {x y z _ _ _} hxy hyz h₁ h₂ a b d := by
    subst hxy hyz h₁
    exact SmoothCocycle.scaledMul_assoc (hassoc x y z) _ _ _ _ a b d

variable (I G) in
/-- The trivial multiplicative line bundle over `G`: every line is `ℂ`, the smooth sections are
the smooth functions and `θ` is the product of `ℂ`.  It encodes the product `𝕋 × G`. -/
noncomputable def trivial : SmoothMultiplicativeLineBundle.{v, 0} I G :=
  ofCocycle (fun _ _ => 1) (fun _ _ => norm_one) contMDiff_const fun _ _ _ => rfl

/-- The product of the line bundle of a cocycle. -/
theorem ofCocycle_mul (c : G → G → ℂ) (hc : ∀ x y, ‖c x y‖ = 1)
    (hsm : ContMDiff (I.prod I) 𝓘(ℝ, ℂ) ∞ fun p : G × G => c p.1 p.2)
    (hassoc : ∀ x y z, c x y * c (x * y) z = c y z * c x (y * z)) {x y z : G} (h : x * y = z)
    (a b : ℂ) : (ofCocycle c hc hsm hassoc).mul h (a ⊗ₜ b) = c x y * (a * b) :=
  rfl

/-- The constant function `1` is a smooth frame of the line bundle of a cocycle `c`, and its
cocycle is `c`. -/
theorem one_mem_smoothSections_ofCocycle (c : G → G → ℂ) (hc : ∀ x y, ‖c x y‖ = 1)
    (hsm : ContMDiff (I.prod I) 𝓘(ℝ, ℂ) ∞ fun p : G × G => c p.1 p.2)
    (hassoc : ∀ x y z, c x y * c (x * y) z = c y z * c x (y * z)) :
    (fun _ => (1 : ℂ)) ∈ (ofCocycle c hc hsm hassoc).smoothSections :=
  show ContMDiff I 𝓘(ℝ, ℂ) ∞ fun _ : G => (1 : ℂ) from contMDiff_const

/-- The smooth sections of the trivial line bundle are the smooth functions. -/
theorem mem_smoothSections_trivial (t : G → ℂ) :
    t ∈ (trivial I G).smoothSections ↔ ContMDiff I 𝓘(ℝ, ℂ) ∞ t :=
  Iff.rfl

/-- The trivial line bundle encodes a commutative product when `G` is commutative. -/
theorem trivial_mul_comm {x y z : G} (h : x * y = z) (h' : y * x = z) (a b : ℂ) :
    (trivial I G).mul h (a ⊗ₜ b) = (trivial I G).mul h' (b ⊗ₜ a) :=
  show (1 : ℂ) * (a * b) = 1 * (b * a) by rw [mul_comm a b]

end General

/-! ### The circle group -/

section Circle

/-- Over the circle group, a compact Lie group of dimension one, the function which is `1` at the
identity and `-1` elsewhere is not a smooth section of the trivial line bundle: the smooth
sections are not all the sections. -/
theorem jump_notMem_smoothSections_trivial :
    SmoothCocycle.jump ∉ (trivial (𝓡 1) Circle).smoothSections := fun h =>
  SmoothCocycle.not_continuous_jump ((mem_smoothSections_trivial _).1 h).continuous

/-- What fails: the cocycle on the circle group which is the coboundary of the function which is
`1` at the identity and `-1` elsewhere is not continuous, and it is not the cocycle of a smooth
frame of any multiplicative line bundle over the circle group. -/
theorem not_exists_frame_jumpCocycle :
    ¬ ∃ (K : SmoothMultiplicativeLineBundle.{0, w} (𝓡 1) Circle) (s : ∀ x, K.line x),
      s ∈ K.smoothSections ∧ (∀ x, s x ≠ 0) ∧
        ∀ x y, K.mul rfl (s x ⊗ₜ s y) = SmoothCocycle.jumpCocycle x y • s (x * y) := by
  rintro ⟨K, s, hs, h0, hc⟩
  exact SmoothCocycle.not_continuous_jumpCocycle
    (contMDiff_cocycle K hs h0 (c := fun p => SmoothCocycle.jumpCocycle p.1 p.2) hc).continuous

end Circle

/-! ### Discrete groups -/

/-- A hermitian line has a nonzero vector. -/
theorem exists_ne_zero_line (L : MetrizedLine.{w}) : ∃ a : L, a ≠ 0 :=
  have : Nontrivial L := Module.nontrivial_of_finrank_eq_succ L.finrank_eq_one
  exists_ne 0

section Discrete

attribute [local instance] ChartedSpace.ofDiscreteTopology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Unique E] {G : Type v}
  [TopologicalSpace G] [DiscreteTopology G] [Group G]

attribute [local instance] SmoothCocycle.lieGroup_of_discreteTopology

/-- Over a discrete group, a Lie group of dimension zero, every section is smooth. -/
theorem smoothSections_eq_univ (K : SmoothMultiplicativeLineBundle.{v, w} 𝓘(ℝ, E) G) :
    K.smoothSections = Set.univ :=
  Set.eq_univ_of_forall fun t =>
    (K.mem_smoothSections_iff t).2 fun _ _ => contMDiff_of_discreteTopology

end Discrete

/-! ### The Pauli extension -/

section Pauli

open CategoryTheory.Groupoid.MultiplicativeLineBundle (pauliSign_mul_left pauliSign_mul_right)

attribute [local instance] ChartedSpace.ofDiscreteTopology

attribute [local instance] SmoothCocycle.lieGroup_of_discreteTopology

/-- The Pauli extension of `ℤ/2 × ℤ/2`, a compact Lie group of dimension zero: every line is `ℂ`
and `θ_{x,y}` is the product of `ℂ` times `(-1) ^ (x₂ y₁)`. -/
noncomputable def pauli :
    SmoothMultiplicativeLineBundle.{0, 0} (𝓡 0) (Multiplicative (ZMod 2 × ZMod 2)) :=
  ofCocycle (fun x y => (signCircle (pauliSign x y) : ℂ)) (fun _ _ => Circle.norm_coe _)
    contMDiff_of_discreteTopology fun x y z => by
      rw [pauliSign_mul_left, pauliSign_mul_right, map_mul, map_mul, Circle.coe_mul,
        Circle.coe_mul]
      ring

/-- The lines of the Pauli extension are `ℂ`. -/
theorem pauli_line (x : Multiplicative (ZMod 2 × ZMod 2)) : pauli.line x = complexLine :=
  rfl

/-- The product of the Pauli extension: `θ_{x,y}` is the product of `ℂ` times `(-1) ^ (x₂ y₁)`. -/
theorem pauli_mul {x y z : Multiplicative (ZMod 2 × ZMod 2)} (h : x * y = z) (a b : ℂ) :
    pauli.mul h (a ⊗ₜ b) = (-1) ^ (x.toAdd.2.val * y.toAdd.1.val) * (a * b) := by
  have hs : (signCircle (pauliSign x y) : ℂ) = (-1) ^ (x.toAdd.2.val * y.toAdd.1.val) := by
    have hu : pauliSign x y = (-1) ^ (x.toAdd.2.val * y.toAdd.1.val) := by
      revert x y z
      decide
    rw [hu, map_pow, Circle.coe_pow,
      CategoryTheory.Groupoid.MultiplicativeLineBundle.signCircle_neg_one]
    simp
  exact (congrArg (· * (a * b)) hs : _)

/-- In the Pauli extension the vectors over `(1, 0)` and `(0, 1)` anticommute, so that the
extension is not commutative. -/
theorem pauli_anticomm (a b : ℂ) :
    pauli.mul (rfl : Multiplicative.ofAdd ((0, 1) : ZMod 2 × ZMod 2) *
        Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2) = Multiplicative.ofAdd (1, 1)) (a ⊗ₜ b) =
      -pauli.mul (rfl : Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2) *
        Multiplicative.ofAdd ((0, 1) : ZMod 2 × ZMod 2) = Multiplicative.ofAdd (1, 1))
        (b ⊗ₜ a) := by
  rw [pauli_mul, pauli_mul]
  simp only [toAdd_ofAdd, ZMod.val_one, ZMod.val_zero, mul_one, mul_zero, pow_one, pow_zero]
  change (-1 : ℂ) * (a * b) = -((1 : ℂ) * (b * a))
  ring

/-- The group of the unit vectors of the Pauli extension is not commutative: the unit vectors `1`
over `(0, 1)` and over `(1, 0)` have the products `-1` and `1` over `(1, 1)`. -/
theorem pauli_not_commutative : ¬ ∀ p q : UnitVectors pauli, p * q = q * p := by
  intro H
  have h1 : ‖(1 : ℂ)‖ = 1 := norm_one
  have hm : ‖(-1 : ℂ)‖ = 1 := by rw [norm_neg, norm_one]
  have hpq := UnitVectors.mk_mul_mk (K := pauli)
    (rfl : Multiplicative.ofAdd ((0, 1) : ZMod 2 × ZMod 2) *
      Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2) = Multiplicative.ofAdd (1, 1))
    ⟨(1 : ℂ), mem_sphere_zero_iff_norm.2 h1⟩ ⟨(1 : ℂ), mem_sphere_zero_iff_norm.2 h1⟩
    ⟨(-1 : ℂ), mem_sphere_zero_iff_norm.2 hm⟩ (by
      rw [pauli_mul]
      simp only [toAdd_ofAdd, ZMod.val_one, mul_one, pow_one]
      exact mul_one (-1 : ℂ))
  have hqp := UnitVectors.mk_mul_mk (K := pauli)
    (rfl : Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2) *
      Multiplicative.ofAdd ((0, 1) : ZMod 2 × ZMod 2) = Multiplicative.ofAdd (1, 1))
    ⟨(1 : ℂ), mem_sphere_zero_iff_norm.2 h1⟩ ⟨(1 : ℂ), mem_sphere_zero_iff_norm.2 h1⟩
    ⟨(1 : ℂ), mem_sphere_zero_iff_norm.2 h1⟩ (by
      rw [pauli_mul]
      simp only [toAdd_ofAdd, ZMod.val_zero, mul_zero, pow_zero, mul_one]
      exact mul_one (1 : ℂ))
  have h := (hpq.symm.trans (H _ _)).trans hqp
  have h2 : (-1 : ℂ) = 1 := congrArg Subtype.val (eq_of_heq (Sigma.ext_iff.1 h).2)
  norm_num at h2

end Pauli

end SmoothLineBundleSanity
