/-
Tests for intersection data of moduli of pointed curves and for push-forward.
-/
import Canon.AlgebraicGeometry.Moduli.IntersectionData
import Canon.AlgebraicGeometry.Moduli.StableCurve.Topology.Sanity
import Canon.AlgebraicTopology.CohomologyRing.Sanity
import Canon.Lemmas.AlgebraicGeometry.Moduli.DeligneMumfordLaws
import Canon.Lemmas.FurtherTheory.DeligneMumford.Uniqueness
import Canon.Lemmas.FurtherTheory.LocalFamily.Torus
import Canon.Lemmas.FurtherTheory.Moduli.OneEdge
import Canon.Lemmas.FurtherTheory.Moduli.TautologicalRelations
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Existence
import Canon.Lemmas.StableMappingClass.Recon.Assembly.Duality
import Canon.Lemmas.StableMappingClass.Recon.Assembly.GlueGraph
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.Discharge.SectionSheets
import Canon.Lemmas.SingularCohomology.SphereClass
import Canon.Lemmas.SingularCohomology.SphereTorus
import Canon.Lemmas.SingularCohomology.TotallyDisconnected
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Tests for intersection data of moduli of pointed curves

* the cohomology `ComplexCohomology` is `ℂ` for a point and `ℂ²` for two points, sees the
  class of degree two of the sphere, and homotopy equivalent spaces have the same
  (`nonempty_algEquiv_point`, `nonempty_linearEquiv_bool`, `exists_of_two_ne_zero`,
  `bijective_pullback_homotopyEquiv`);
* the product is the cup product: it adds degrees, is graded commutative, and on a product of
  two spheres the two classes of degree two have a non-zero product (`of_mul_of`,
  `of_mul_of_comm`, `exists_mul_ne_zero`);
* a class on a point is its value (`pointValue_smul_one`);
* the push-forward along the identity is the class itself, and it is the only one at a point
  (`isPushforward_id`, `isPushforward_point_iff`);
* push-forwards compose, are linear, are unique for a nondegenerate target pairing, and to a
  point they are the integral (`isPushforward_comp`, `isPushforward_add_smul`,
  `isPushforward_unique`, `isPushforward_to_point`);
* the push-forward of `1` from two points to a point is `2`, not `1`
  (`isPushforward_two_points`, `not_isPushforward_two_points`);
* forgetting no point is the identity and forgetting one more composes with the forgetful map
  (`forgetMany_zero`, `forgetMany_succ`);
* the coordinate frame is a positive simplex in every dimension and becomes negative when two
  vertices are exchanged, affine simplices take the given values, a point with `a` automorphisms
  has the weight `1/a`, and the self-intersection comes with a minus sign
  (`isPositiveSimplex_frame`, `not_isPositiveSimplex_swap`, `isSimplexInChart_const`,
  `apply_vertex_of_isSimplexInChart`, `givesWeight_point_iff`, `isConormalClass_point_iff`);
* the helpers are the notions of `IsDeligneMumford` (`isModuliChart_iff`, `givesWeight_iff`,
  `isConormalClass_iff`);
* data with surfaces exactly for the stable types are those of the spaces of stable curves, that
  is, of the Deligne–Mumford spaces (`exists_gluesStableCurves_iff`, `isDeligneMumford_iff`);
* such data are unique up to isomorphism, with integral `1` over `M(0, 3)` and of `ψ_1` over
  `M(0, 4)`, and gluing on a sphere is a section of forgetting (`exists_equiv_data`,
  `integral_of_gluesStableCurves`, `forget_comp_pointSection`);
* none of them has all integrals, all `ψ_i` or all `κ_j` zero, or only constant forgetful or gluing
  maps (`exists_forall_integral_ne_zero`, `exists_forall_psi_ne_zero`,
  `exists_forall_kappa_ne_zero`, `exists_forall_forget_ne`, `exists_forall_glueGraph_ne`,
  `exists_forall_productIntegral_ne_zero`);
* on them gluing along a graph with one edge is separating or non-separating gluing
  (`glueGraph_bridgeGraph`, `glueGraph_loopGraph`);
* integration over `M̄_{g,n}` exists and is unique, and a general elliptic curve counts one half
  (`existsUnique_isOrbifoldIntegral`, `exists_isOrbifoldIntegral_zero_four`,
  `exists_integral_eq_half`);
* the moduli spaces of stable curves are such data, push-forward into them is a map, and `ψ_1`
  pushes forward to `1` along the universal curve of the three-pointed sphere
  (`exists_data_of_stableCurves`, `exists_integral_one_eq_one`,
  `existsUnique_isPushforward_of_isDeligneMumford`, `isPushforward_psiClass_zero_four`);
* on them `ψ_i` and `κ_j` obey the relations of the tautological classes: sections are right
  inverses of forgetting, `ψ_i = -σ_i^*D_i`, `D_i ψ_i = D_i ψ_{n+1} = 0`, the powers of `ψ_i`
  pull back up to a push-forward along the section, `ψ_i` restricts to `ψ_i` under gluing,
  `κ_j = φ^*κ_j + ψ_{n+1}^j`, `κ_j` is primitive, `κ₀ = 2g - 2 + n`, forgetting lowers degrees by
  two and `∫ψ_1^k = 1` in genus zero (`psi_sectionClass_relations`, `exists_psi_pow_correction`,
  `psi_glueSep`, `psi_glueNonsep`, `kappa_forget`, `kappa_primitive_glueSep`,
  `kappa_primitive_glueNonsep`, `kappa_zero_value`, `degree_pushforward_forget`,
  `integral_psi_pow_zero`);
* `κ_j` is the only push-forward of `ψ_{n+1}^{j+1}` and has degree `2j`
  (`isPushforward_iff_eq_kappa`, `exists_kappa_eq_of`).
-/

noncomputable section

namespace ModuliIntersectionData.Sanity

universe u
open AlgebraicTopology DirectSum CategoryTheory
open StableNodalCurve (Moduli)

variable {X : Type} [TopologicalSpace X]

/-- The value of a class on a space with one point. -/
def pointValue (X : Type) [TopologicalSpace X] [Subsingleton X] [Nonempty X] :
    ComplexCohomology X →ₗ[ℂ] ℂ :=
  ((AlgEquiv.ofBijective (Algebra.ofId ℂ (ComplexCohomology X))
    (CohomologyRingSanity.bijective_algebraMap (R := ℂ) (X := X))).symm).toLinearMap

/-- A class on a point is its value times `1`. -/
theorem pointValue_smul_one [Subsingleton X] [Nonempty X] (a : ComplexCohomology X) :
    pointValue X a • (1 : ComplexCohomology X) = a := by
  rw [← Algebra.algebraMap_eq_smul_one]
  exact (AlgEquiv.ofBijective (Algebra.ofId ℂ (ComplexCohomology X))
    (CohomologyRingSanity.bijective_algebraMap (R := ℂ) (X := X))).apply_symm_apply a

/-- The value of `1` is `1`. -/
theorem pointValue_one [Subsingleton X] [Nonempty X] : pointValue X 1 = 1 :=
  map_one (AlgEquiv.ofBijective (Algebra.ofId ℂ (ComplexCohomology X))
    (CohomologyRingSanity.bijective_algebraMap (R := ℂ) (X := X))).symm

/-- Pulling back along the identity does nothing. -/
theorem pullback_id (a : ComplexCohomology X) :
    ComplexCohomology.pullback (ContinuousMap.id X) a = a := by
  show singularCohomologyRingMap ℂ (ContinuousMap.id X) a = a
  rw [singularCohomologyRingMap_id]
  rfl

/-- Every class is its own push-forward along the identity. -/
theorem isPushforward_id (I : ComplexCohomology X →ₗ[ℂ] ℂ) (α : ComplexCohomology X) :
    IsPushforward (ContinuousMap.id X) I I α α := fun γ => by rw [pullback_id]

/-- At a point the push-forward along the identity is unique. -/
theorem isPushforward_point_iff [Subsingleton X] [Nonempty X] (α β : ComplexCohomology X) :
    IsPushforward (ContinuousMap.id X) (pointValue X) (pointValue X) α β ↔ β = α := by
  refine ⟨fun h => ?_, fun h => h ▸ isPushforward_id _ _⟩
  have h1 := h 1
  rw [map_one, mul_one, mul_one] at h1
  rw [← pointValue_smul_one β, h1, pointValue_smul_one]

/-- Integration over two points: the sum of the two values. -/
def twoPointIntegral : ComplexCohomology Bool →ₗ[ℂ] ℂ :=
  (pointValue PUnit).comp
    ((ComplexCohomology.pullback (ContinuousMap.const PUnit false)).toLinearMap +
      (ComplexCohomology.pullback (ContinuousMap.const PUnit true)).toLinearMap)

/-- The push-forward of `1` from two points to a point is `2`. -/
theorem isPushforward_two_points :
    IsPushforward (ContinuousMap.const Bool PUnit.unit) twoPointIntegral (pointValue PUnit)
      1 ((2 : ℂ) • 1) := by
  intro γ
  have e : ∀ b : Bool, ComplexCohomology.pullback (ContinuousMap.const PUnit b)
      (ComplexCohomology.pullback (ContinuousMap.const Bool PUnit.unit) γ) = γ := fun b => by
    show singularCohomologyRingMap ℂ _ (singularCohomologyRingMap ℂ _ γ) = γ
    rw [singularCohomologyRingMap_map]
    exact pullback_id γ
  rw [smul_mul_assoc, one_mul, one_mul]
  simp only [twoPointIntegral, LinearMap.comp_apply, LinearMap.add_apply,
    AlgHom.toLinearMap_apply, e, map_add, map_smul, smul_eq_mul]
  ring

/-- The push-forward of `1` from two points to a point is not `1`. -/
theorem not_isPushforward_two_points :
    ¬ IsPushforward (ContinuousMap.const Bool PUnit.unit) twoPointIntegral (pointValue PUnit)
      1 1 := by
  intro h
  have h1 := h 1
  simp only [map_one, mul_one, pointValue_one, twoPointIntegral, LinearMap.comp_apply,
    LinearMap.add_apply, AlgHom.toLinearMap_apply, map_add] at h1
  norm_num at h1

/-- Push-forwards compose: a class pushed along `f` and then along `g` is pushed along `g ∘ f`. -/
theorem isPushforward_comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {f : C(X, Y)} {g : C(Y, Z)} {I : ComplexCohomology X →ₗ[ℂ] ℂ}
    {J : ComplexCohomology Y →ₗ[ℂ] ℂ} {K : ComplexCohomology Z →ₗ[ℂ] ℂ}
    {α : ComplexCohomology X} {β : ComplexCohomology Y} {δ : ComplexCohomology Z}
    (hf : IsPushforward f I J α β) (hg : IsPushforward g J K β δ) :
    IsPushforward (g.comp f) I K α δ := by
  intro γ
  have e : ComplexCohomology.pullback f (ComplexCohomology.pullback g γ) =
      ComplexCohomology.pullback (g.comp f) γ := singularCohomologyRingMap_map ℂ g f γ
  exact (hg γ).trans ((hf _).trans (by rw [e]))

/-- Push-forwards are linear. -/
theorem isPushforward_add_smul {Y : Type} [TopologicalSpace Y] {f : C(X, Y)}
    {I : ComplexCohomology X →ₗ[ℂ] ℂ} {J : ComplexCohomology Y →ₗ[ℂ] ℂ}
    {α α' : ComplexCohomology X} {β β' : ComplexCohomology Y} (c : ℂ)
    (h : IsPushforward f I J α β) (h' : IsPushforward f I J α' β') :
    IsPushforward f I J (c • α + α') (c • β + β') := fun γ => by
  simp only [add_mul, smul_mul_assoc, map_add, map_smul, h γ, h' γ]

/-- Where the integral on the target pairs classes nondegenerately there is at most one
push-forward. -/
theorem isPushforward_unique {Y : Type} [TopologicalSpace Y] {f : C(X, Y)}
    {I : ComplexCohomology X →ₗ[ℂ] ℂ} {J : ComplexCohomology Y →ₗ[ℂ] ℂ}
    (hJ : ∀ β, (∀ γ, J (β * γ) = 0) → β = 0) {α : ComplexCohomology X}
    {β β' : ComplexCohomology Y} (h : IsPushforward f I J α β) (h' : IsPushforward f I J α β') :
    β = β' :=
  sub_eq_zero.1 (hJ _ fun γ => by rw [sub_mul, map_sub, h γ, h' γ, sub_self])

/-- A class pushed to a point is its integral: integration along the fibre, as in
`κ_j = φ_*(ψ^{j+1})`. -/
theorem isPushforward_to_point (I : ComplexCohomology X →ₗ[ℂ] ℂ) (α : ComplexCohomology X)
    (β : ComplexCohomology PUnit) :
    IsPushforward (ContinuousMap.const X PUnit.unit) I (pointValue PUnit) α β ↔
      β = I α • 1 := by
  refine ⟨fun h => ?_, ?_⟩
  · have h1 := h 1
    rw [mul_one, map_one, mul_one] at h1
    rw [← pointValue_smul_one β, h1]
  · rintro rfl γ
    rw [← pointValue_smul_one γ, map_smul, map_one, mul_smul_comm, mul_smul_comm, map_smul,
      map_smul, mul_one, mul_one, map_smul, pointValue_one]
    simp only [smul_eq_mul]
    ring

/-- Forgetting no point is the identity. -/
theorem forgetMany_zero (M : ModuliIntersectionData.{u}) {g n : ℕ} (h : 2 < 2 * g + n) :
    M.forgetMany h 0 = ContinuousMap.id _ := rfl

/-- Forgetting `m + 1` points forgets the last one, then `m`. -/
theorem forgetMany_succ (M : ModuliIntersectionData.{u}) {g n : ℕ} (h : 2 < 2 * g + n) (m : ℕ) :
    M.forgetMany h (m + 1) = (M.forgetMany h m).comp (M.forget (n := n + m) (by omega)) := rfl

/-- The sphere has a non-zero class of degree two. -/
theorem exists_degree_two :
    ∃ x : singularCohomologyB ℂ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ℂ 2, x ≠ 0 := by
  obtain ⟨x, e, hx⟩ := exists_isSphereClass_sphere ℂ 2
  refine ⟨x, fun h => ?_⟩
  subst h
  have h1 := hx.unique PUnit 0 0 (GradedMonoid.GOne.one : singularCohomologyB ℂ PUnit ℂ 0)
    (by simp only [map_zero, zero_add])
  refine one_ne_zero (α := ℂ) (CohomologyRingSanity.injective_algebraMap (X := PUnit) ?_)
  rw [map_one, map_zero]
  show DirectSum.of (fun k => singularCohomologyB ℂ PUnit ℂ k) 0 GradedMonoid.GOne.one = 0
  rw [h1, map_zero]

/-- Equal integrals do not make a push-forward along the identity: on the sphere `1` and `0`
have equal integrals, but differ against the class of degree two. -/
theorem exists_not_isPushforward_of_integral_eq :
    ∃ (X : Type) (_ : TopologicalSpace X) (I : ComplexCohomology X →ₗ[ℂ] ℂ)
      (α β : ComplexCohomology X), I β = I α ∧
        ¬ IsPushforward (ContinuousMap.id X) I I α β := by
  obtain ⟨x, hx⟩ := exists_degree_two
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero ℂ hx
  refine ⟨_, inferInstance, φ.comp (DirectSum.component ℂ ℕ _ 2), 0, 1, ?_, fun h => hφ ?_⟩
  · rw [map_zero, LinearMap.comp_apply]
    have : DirectSum.component ℂ ℕ _ 2 (1 : ComplexCohomology (Metric.sphere
        (0 : EuclideanSpace ℝ (Fin 3)) 1)) = 0 := by
      rw [← DirectSum.of_zero_one, ← DirectSum.apply_eq_component]
      exact DirectSum.of_eq_of_ne _ _ _ (by decide)
    rw [this, map_zero]
  · have h' := h (ComplexCohomology.of 2 x)
    rw [one_mul, zero_mul, map_zero, LinearMap.comp_apply] at h'
    simpa [ComplexCohomology.of] using h'

/-- Value. The cohomology of a point is `ℂ`, as algebras. -/
theorem nonempty_algEquiv_point [Subsingleton X] [Nonempty X] :
    Nonempty (ℂ ≃ₐ[ℂ] ComplexCohomology X) :=
  ⟨AlgEquiv.ofBijective (Algebra.ofId ℂ (ComplexCohomology X))
    (CohomologyRingSanity.bijective_algebraMap (R := ℂ) (X := X))⟩

/-- Value. The cohomology of two points is `ℂ²`, all in degree `0`. -/
theorem nonempty_linearEquiv_bool :
    Nonempty (ComplexCohomology Bool ≃ₗ[ℂ] (Bool → ℂ)) := by
  let F : ComplexCohomology Bool →ₗ[ℂ] (Bool → ℂ) :=
    (singularCohomologyZeroEquivFun ℂ Bool ℂ
      eq_of_joined_of_totallyDisconnectedSpace).toLinearMap.comp (DirectSum.component ℂ ℕ _ 0)
  refine ⟨LinearEquiv.ofBijective F ⟨fun a b h => ?_, fun v => ?_⟩⟩
  · refine DirectSum.ext_component ℂ fun n => ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact (singularCohomologyZeroEquivFun ℂ Bool ℂ
        eq_of_joined_of_totallyDisconnectedSpace).injective h
    · exact (subsingleton_singularCohomology_of_totallyDisconnectedSpace ℂ Bool ℂ
        hn.ne').elim _ _
  · refine ⟨ComplexCohomology.of 0 ((singularCohomologyZeroEquivFun ℂ Bool ℂ
      eq_of_joined_of_totallyDisconnectedSpace).symm v), ?_⟩
    simp [F, ComplexCohomology.of]

/-- Value. The sphere has a non-zero class of complex cohomology in degree two. -/
theorem exists_of_two_ne_zero :
    ∃ x : singularCohomologyB ℂ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ℂ 2,
      (ComplexCohomology.of 2 x : ComplexCohomology _) ≠ 0 := by
  obtain ⟨x, hx⟩ := exists_degree_two
  exact ⟨x, fun h => hx (DirectSum.of_injective (β := fun i => singularCohomologyB ℂ
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ℂ i) 2 (h.trans (map_zero _).symm))⟩

/-- Property. The product of two homogeneous classes is their cup product, in the sum of the
degrees. -/
theorem of_mul_of {k l : ℕ} (α : singularCohomologyB ℂ X ℂ k) (β : singularCohomologyB ℂ X ℂ l) :
    ComplexCohomology.of k α * ComplexCohomology.of l β =
      ComplexCohomology.of (k + l) (cupProductB (LinearMap.mul ℂ ℂ) α β) :=
  CohomologyRingSanity.of_mul_of α β

/-- Property. Homogeneous classes of degrees `k` and `l` commute up to `(-1) ^ (k l)`. -/
theorem of_mul_of_comm {k l : ℕ} (α : singularCohomologyB ℂ X ℂ k)
    (β : singularCohomologyB ℂ X ℂ l) :
    ComplexCohomology.of k α * ComplexCohomology.of l β =
      (-1 : ℤ) ^ (k * l) • (ComplexCohomology.of l β * ComplexCohomology.of k α) :=
  CohomologyRingSanity.of_mul_of_comm α β

open scoped DualNumber TensorProduct in
/-- Value. On the product of two spheres the pullbacks of a class of degree two from the two
factors have a non-zero product, which is the product of the two factors in `ℂ[ε] ⊗ ℂ[ε]`. -/
theorem exists_mul_ne_zero :
    ∃ (S : Type) (_ : TopologicalSpace S) (x : singularCohomologyB ℂ S ℂ 2),
      (ComplexCohomology.pullback (evalMap S (0 : Fin 2))) (ComplexCohomology.of 2 x) *
        (ComplexCohomology.pullback (evalMap S (1 : Fin 2))) (ComplexCohomology.of 2 x) ≠ 0 := by
  classical
  obtain ⟨x, e, hx⟩ := exists_isSphereClass_sphere ℂ 2
  refine ⟨_, inferInstance, x, fun h => ?_⟩
  have h0 := hx.torusHom_single even_two two_ne_zero (0 : Fin 2)
  have h1 := hx.torusHom_single even_two two_ne_zero (1 : Fin 2)
  have h' : hx.torusHom even_two two_ne_zero (Fin 2)
      (PiTensorProduct.singleAlgHom (R := ℂ) (A := fun _ : Fin 2 => ℂ[ε]) 0 ε *
        PiTensorProduct.singleAlgHom (R := ℂ) (A := fun _ : Fin 2 => ℂ[ε]) 1 ε) = 0 := by
    rw [map_mul, h0, h1]
    exact h
  have ht := (hx.torusHom_bijective even_two two_ne_zero (Fin 2)).1 (h'.trans (map_zero _).symm)
  have h2 := congrArg (PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra ℂ (Fin 2) ℂ).compLinearMap
    fun _ => TrivSqZeroExt.sndHom ℂ ℂ)) ht
  rw [PiTensorProduct.singleAlgHom_apply, PiTensorProduct.singleAlgHom_apply,
    PiTensorProduct.tprod_mul_tprod, PiTensorProduct.lift.tprod, map_zero] at h2
  simp [Fin.prod_univ_two, Pi.mulSingle_apply] at h2

/-- Property. Homotopy equivalent spaces have the same complex cohomology ring. -/
theorem bijective_pullback_homotopyEquiv {Y : Type} [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) :
    Function.Bijective (ComplexCohomology.pullback e.toFun) :=
  singularCohomologyRingMap_bijective ℂ e

/-! ### Orientation, weights and conormal classes -/

open Simplicial

/-- **The coordinate frame is positive** in every dimension: the vertices `e_1/2, ie_1/2, e_2/2, …`
with the vertex that makes their sum zero in front. -/
theorem isPositiveSimplex_frame (d : ℕ) :
    IsPositiveSimplex fun (j : Fin (2 * d + 1)) (k : Fin d) =>
      if j = 0 then -(1 + Complex.I) / 2
      else ((if j.val = 2 * k.val + 1 then 1 else 0) +
        (if j.val = 2 * k.val + 2 then Complex.I else 0)) / 2 := by
  refine ⟨fun j => ?_, ⟨fun _ => 1 / (2 * d + 1), fun _ => by positivity, ?_, ?_⟩, ?_⟩
  · rw [mem_ball_zero_iff, pi_norm_lt_iff one_pos]
    intro k
    dsimp only
    split_ifs <;> first | omega | simp [Complex.norm_def, Complex.normSq_apply]
    all_goals norm_num
    all_goals nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg (2 : ℝ)]
  · simp
    field_simp
  · funext k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, Pi.zero_apply]
    rw [Fin.sum_univ_succ, Finset.sum_congr rfl fun (a : Fin (2 * d)) _ =>
      if_neg (Fin.succ_ne_zero a), if_pos rfl, ← Finset.sum_div, Finset.sum_add_distrib,
      Finset.sum_eq_single (⟨2 * k.val, by omega⟩ : Fin (2 * d)) ?_ (by simp),
      Finset.sum_eq_single (⟨2 * k.val + 1, by omega⟩ : Fin (2 * d)) ?_ (by simp)]
    · simp
      exact Or.inr (by ring)
    all_goals intro a _ ha; rw [if_neg]; intro h; exact ha (Fin.ext (by simp at h ⊢; omega))
  · refine lt_of_lt_of_eq ?_ (congrArg Matrix.det (show (1 / 2 : ℝ) •
      ((1 : Matrix (Fin (2 * d)) (Fin (2 * d)) ℝ) +
        Matrix.replicateCol Unit (fun _ : Fin (2 * d) => (1 : ℝ)) *
          Matrix.replicateRow Unit fun _ => (1 : ℝ)) = _ from ?_))
    · rw [Matrix.det_smul, Matrix.det_one_add_replicateCol_mul_replicateRow]
      simp [dotProduct]
      positivity
    · ext a c
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply,
        Matrix.replicateCol_apply, Matrix.replicateRow_apply, Matrix.of_apply, Fin.succ_ne_zero,
        if_false, if_true, Fin.val_succ]
      rcases Nat.mod_two_eq_zero_or_one c.val with hc | hc <;> rw [hc] <;>
        simp only [one_ne_zero, if_true, if_false] <;> split_ifs <;>
          first
          | omega
          | (simp only [Fin.ext_iff] at *; omega)
          | (simp; try norm_num)

/-- Exchanging two vertices reverses the orientation. -/
theorem not_isPositiveSimplex_swap {d : ℕ} {p : Fin (2 * d + 1) → Fin d → ℂ}
    (hp : IsPositiveSimplex p) {i j : Fin (2 * d)} (h : i ≠ j) :
    ¬ IsPositiveSimplex (p ∘ Equiv.swap i.succ j.succ) := by
  rintro ⟨-, -, h'⟩
  refine lt_asymm hp.2.2 ?_
  have e (a : Fin (2 * d)) : Equiv.swap i.succ j.succ a.succ = (Equiv.swap i j a).succ := by
    rw [Equiv.swap_apply_def, Equiv.swap_apply_def]
    simp only [Fin.succ_inj]
    split_ifs <;> rfl
  have e0 : Equiv.swap i.succ j.succ 0 = 0 :=
    Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero i).symm (Fin.succ_ne_zero j).symm
  simp only [Function.comp_apply, e, e0] at h'
  have := Matrix.det_permute (Equiv.swap i j) (Matrix.of fun a c : Fin (2 * d) =>
    if c.val % 2 = 0 then (p a.succ ⟨c.val / 2, by omega⟩ - p 0 ⟨c.val / 2, by omega⟩).re
    else (p a.succ ⟨c.val / 2, by omega⟩ - p 0 ⟨c.val / 2, by omega⟩).im)
  rw [Equiv.Perm.sign_swap h, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
    neg_one_mul] at this
  exact neg_pos.1 (this ▸ h')

/-- The constant simplex at a point of a chart is the affine simplex with equal vertices. -/
theorem isSimplexInChart_const {d : ℕ} (φ : Metric.ball (0 : Fin d → ℂ) 1 → X)
    (c : Metric.ball (0 : Fin d → ℂ) 1) :
    IsSimplexInChart φ (fun _ => c)
      ((TopCat.toSSetObjEquiv (TopCat.of X) _).symm (ContinuousMap.const _ (φ c))) := by
  intro w h
  rw [Equiv.apply_symm_apply]
  refine congrArg φ (Subtype.ext ?_)
  show (c : Fin d → ℂ) = ∑ j, (w.1 j : ℂ) • (c : Fin d → ℂ)
  rw [← Finset.sum_smul, ← Complex.ofReal_sum, w.2.2, Complex.ofReal_one, one_smul]

/-- The affine simplex takes at its vertices the given points of the chart. -/
theorem apply_vertex_of_isSimplexInChart {d : ℕ} {φ : Metric.ball (0 : Fin d → ℂ) 1 → X}
    {p : Fin (2 * d + 1) → Fin d → ℂ} {s : (TopCat.toSSet.obj (TopCat.of X)) _⦋2 * d⦌}
    (h : IsSimplexInChart φ p s) (j : Fin (2 * d + 1)) (hj : p j ∈ Metric.ball 0 1) :
    TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op (SimplexCategory.mk (2 * d))) s
      (stdSimplex.vertex j) = φ ⟨p j, hj⟩ := by
  have e : ∑ i, (((stdSimplex.vertex j : stdSimplex ℝ (Fin (2 * d + 1))).1 i : ℝ) : ℂ) • p i =
      p j := by
    rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
    simp
  exact (h (stdSimplex.vertex j) (e ▸ hj)).trans (congrArg φ (Subtype.ext e))

/-- On a point the class of a cocycle of degree zero is its value times `1`. -/
theorem of_mk_eq_smul_one [Subsingleton X] (u : singularCocyclesB ℂ X ℂ 0) (v) :
    ComplexCohomology.of 0 (Submodule.Quotient.mk u) = u.1 v • (1 : ComplexCohomology X) := by
  have hu : ∀ w, u.1 w = u.1 v := fun w => congrArg u.1
    ((TopCat.toSSetObjEquiv (TopCat.of X) _).injective
      (ContinuousMap.ext fun _ => Subsingleton.elim _ _))
  rw [← Algebra.algebraMap_eq_smul_one]
  exact (CohomologyRingSanity.algebraMap_eq_of_mk _ u hu).symm

/-- Value.  A point with `a` automorphisms has the weight `1/a`. -/
theorem givesWeight_point_iff (a : ℕ) (I : ComplexCohomology PUnit.{1} →ₗ[ℂ] ℂ) :
    GivesWeight (fun _ : Metric.ball (0 : Fin 0 → ℂ) 1 => PUnit.unit) a I ↔ I 1 * a = 1 := by
  refine ⟨fun h => ?_, fun h p _ s _ u _ => ?_⟩
  · let s : (TopCat.toSSet.obj (TopCat.of PUnit.{1})) _⦋2 * 0⦌ :=
      (TopCat.toSSetObjEquiv _ _).symm (ContinuousMap.const _ PUnit.unit)
    have := h (fun _ => 0) ⟨fun _ => Metric.mem_ball_self one_pos, ⟨fun _ => 1, fun _ => one_pos,
      by simp, Subsingleton.elim _ _⟩, by simp⟩
      s (fun _ _ => Subsingleton.elim _ _)
      (constantCocycle ℂ PUnit (1 : ℂ)) (funext fun w => absurd (Subsingleton.elim _ _)
          (TopCat.toSSetObjEquiv (TopCat.of _) _ w (stdSimplex.vertex 0)).2)
    rw [of_mk_eq_smul_one _ s, map_smul, smul_eq_mul] at this
    simpa [mul_assoc, constantCocycle] using this
  · show I (ComplexCohomology.of 0 (Submodule.Quotient.mk u)) * a = u.1 s
    rw [of_mk_eq_smul_one u s, map_smul, smul_eq_mul, mul_assoc, h, mul_one]

/-- Value.  For the identity of a point the conormal class is minus the ratio of the integrals. -/
theorem isConormalClass_point_iff (I J : ComplexCohomology PUnit.{1} →ₗ[ℂ] ℂ) (hJ : J 1 ≠ 0)
    (c : ComplexCohomology PUnit.{1}) :
    IsConormalClass (ContinuousMap.id PUnit) I J c ↔ c = -((I 1 / J 1) • 1) := by
  refine ⟨fun ⟨D, hD, hc⟩ => ?_, fun hc => ⟨(I 1 / J 1) • 1, fun γ => ?_, ?_⟩⟩
  · have h1 := hD 1
    rw [mul_one, map_one, mul_one] at h1
    rw [hc, pullback_id, ← h1, ← pointValue_smul_one D, map_smul, smul_eq_mul,
      mul_div_cancel_right₀ _ hJ]
  · rw [pullback_id, smul_mul_assoc, one_mul, map_smul, smul_eq_mul, ← pointValue_smul_one γ,
      map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    field_simp
  · rw [hc, map_smul, pullback_id]

/-- Link.  The charts are the local universal families of smooth curves. -/
theorem isModuliChart_iff {g n d : ℕ} (φ : Metric.ball (0 : Fin d → ℂ) 1 → Moduli g n)
    (C : Metric.ball (0 : Fin d → ℂ) 1 → StableNodalCurve g n) :
    StableNodalCurve.IsModuliChart φ C ↔ StableNodalCurve.IsLocalFamily d φ C := Iff.rfl

/-- Link.  A point has the weight with which it is counted. -/
theorem givesWeight_iff {X : Type u} [TopologicalSpace X] {d : ℕ}
    (φ : Metric.ball (0 : Fin d → ℂ) 1 → X) (a : ℕ) (I : ComplexCohomology X →ₗ[ℂ] ℂ) :
    GivesWeight φ a I ↔ CountsPoint φ a I := Iff.rfl

/-- Link.  The conormal class is minus the normal class. -/
theorem isConormalClass_iff {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (s : C(X, Y))
    (I : ComplexCohomology X →ₗ[ℂ] ℂ) (J : ComplexCohomology Y →ₗ[ℂ] ℂ)
    (c : ComplexCohomology X) :
    IsConormalClass s I J c ↔ IsMinusNormalClass s I J c := Iff.rfl

/-! ### The source's case -/

/-- Example. The moduli spaces of stable curves are such data. -/
theorem exists_data_of_stableCurves : ∃ M : ModuliIntersectionData.{1}, M.IsDeligneMumford :=
  StableMappingClass.Moduli.exists_moduliIntersectionData_isDeligneMumford

/-- Example. On the spaces of stable curves the point `M(0, 3)` has the integral `1`. -/
theorem exists_integral_one_eq_one : ∃ M : ModuliIntersectionData.{1}, M.integral 0 3 1 = 1 :=
  exists_data_of_stableCurves.imp fun _ h => h.integral_one_zero_three

/-- **The source's notion.**  Data are those of the Deligne–Mumford spaces as soon as the spaces
with their relabelling and gluing maps are. -/
theorem isDeligneMumford_iff (M : ModuliIntersectionData.{1}) :
    M.IsDeligneMumford ↔ ∃ e, M.GluesStableCurves e := by
  refine ⟨fun ⟨e, h₁, h₂, h₃, _⟩ => ⟨e, h₁, h₂, h₃⟩, fun he => ?_⟩
  obtain ⟨e, ⟨h₁, h₂, h₃⟩, h₄, h₅, h₆, h₇, h₈⟩ := M.of_stableCurves he
  refine ⟨e, h₁, h₂, h₃, h₄, h₅, h₆, fun _ => h₇, fun g m i pt h s hs => ?_⟩
  obtain rfl : s = M.pointSection i pt := ContinuousMap.ext hs
  exact h₈ g m i pt h

/-- **The source's case is known from the types.**  The spaces are those of stable curves exactly if
there is a surface for the types with `2g - 2 + n > 0` and for no other. -/
theorem exists_gluesStableCurves_iff (M : ModuliIntersectionData.{u}) :
    (∃ e, M.GluesStableCurves e) ↔ ∀ g n, IsEmpty (M.space g n) ↔ 2 * g + n ≤ 2 := by
  refine ⟨fun ⟨e, _⟩ => ?_, M.exists_gluesStableCurves⟩
  obtain ⟨B, -⟩ := StableMappingClass.Moduli.exists_threePointedSphere
  have h0 (k : ℕ) : Nonempty (M.space 0 (k + 3)) := by
    induction k with
    | zero => exact ⟨(e 0 3).symm (.mk B)⟩
    | succ k ih =>
      exact ih.map fun x =>
        (M.glueSep (n₁ := k + 2) (n₂ := 2) rfl rfl).hom (x, (e 0 3).symm (.mk B))
  have h1 (g : ℕ) : ∀ n, 2 < 2 * g + n → Nonempty (M.space g n) := by
    induction g with
    | zero =>
      intro n hn
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ n by omega)
      exact h0 k
    | succ g ih => exact fun n hn => (ih (n + 2) (by omega)).map (M.glueNonsep rfl).hom
  refine fun g n => ⟨fun h => not_lt.1 fun hn => not_isEmpty_iff.2 (h1 g n hn) h, fun h => ?_⟩
  have := StableMappingClass.Moduli.isEmpty_moduli_of_le_two h
  exact (e g n).isEmpty

/-- Non-example.  No data on the spaces of stable curves give the point `M(0, 3)` another integral
than `1`, or `ψ_1` on `M(0, 4)`. -/
theorem integral_of_gluesStableCurves (M : ModuliIntersectionData.{1})
    (h : ∃ e, M.GluesStableCurves e) :
    M.integral 0 3 1 = 1 ∧ M.integral 0 4 (M.psiClass (g := 0) (0 : Fin 4)) = 1 :=
  ⟨((isDeligneMumford_iff M).2 h).integral_one_zero_three,
    ((isDeligneMumford_iff M).2 h).integral_psiClass_zero_four⟩

/-- The map that glues on a sphere is a section of the forgetful map of stable curves. -/
theorem forget_comp_pointSection (M : ModuliIntersectionData.{1})
    (h : ∃ e, M.GluesStableCurves e) {g m : ℕ} (hs : 2 < 2 * g + (m + 1)) (i : Fin (m + 1))
    (sphere : M.space 0 3) :
    (M.forget hs).comp (M.pointSection i sphere) = ContinuousMap.id _ :=
  FurtherTheory.Moduli.forget_comp_section ((isDeligneMumford_iff M).2 h) hs i sphere

/-- On some spaces with gluing maps, those of stable curves, no data have all integrals zero. -/
theorem exists_forall_integral_ne_zero :
    ∃ M : ModuliIntersectionData.{1}, ∀ M' : ModuliIntersectionData.{1},
      M'.toModularGluingData = M.toModularGluingData → ∃ g n, M'.integral g n ≠ 0 := by
  obtain ⟨M, hM⟩ := exists_data_of_stableCurves
  refine ⟨M, fun M' h => ⟨0, 3, fun h0 => zero_ne_one (α := ℂ) ?_⟩⟩
  rw [← (integral_of_gluesStableCurves M' (h ▸ (isDeligneMumford_iff M).1 hM)).1, h0,
    LinearMap.zero_apply]

/-- On some spaces with gluing maps no data have all cotangent classes zero. -/
theorem exists_forall_psi_ne_zero :
    ∃ M : ModuliIntersectionData.{1}, ∀ M' : ModuliIntersectionData.{1},
      M'.toModularGluingData = M.toModularGluingData →
        ∃ (g n : ℕ) (i : Fin n), M'.psi (g := g) i ≠ 0 := by
  obtain ⟨M, hM⟩ := exists_data_of_stableCurves
  refine ⟨M, fun M' h => ⟨0, 4, 0, fun h0 => zero_ne_one (α := ℂ) ?_⟩⟩
  rw [← (integral_of_gluesStableCurves M' (h ▸ (isDeligneMumford_iff M).1 hM)).2, psiClass, h0,
    map_zero, map_zero]

/-- On some spaces with gluing maps no data have a constant map forgetting the fifth point. -/
theorem exists_forall_forget_ne :
    ∃ M : ModuliIntersectionData.{1}, ∀ M' : ModuliIntersectionData.{1},
      M'.toModularGluingData = M.toModularGluingData →
        ∃ x y, M'.forget (g := 0) (n := 4) (by norm_num) x ≠ M'.forget (by norm_num) y := by
  obtain ⟨M, hM⟩ := exists_data_of_stableCurves
  refine ⟨M, fun M' h => ?_⟩
  have h' : ∃ e, M'.GluesStableCurves e := h ▸ (isDeligneMumford_iff M).1 hM
  obtain ⟨e, -⟩ := id h'
  obtain ⟨B, -⟩ := StableMappingClass.Moduli.exists_threePointedSphere
  have hs (x) := DFunLike.congr_fun (forget_comp_pointSection M' h' (g := 0) (m := 3)
    (by norm_num) 0 ((e 0 3).symm (.mk B))) x
  refine ⟨_, _, fun hxy => StableNodalCurve.TopologySanity.mk_fourPointSphere_ne (a := -1) (b := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ((e 0 4).symm.injective ((hs _).symm.trans (hxy.trans (hs _))))⟩

/-- On some spaces with gluing maps the gluing map of the graph with one vertex and four legs is
never constant: it is the identity. -/
theorem exists_forall_glueGraph_ne :
    ∃ M : ModuliIntersectionData.{1}, ∀ M' : ModuliIntersectionData.{1},
      M'.toModularGluingData = M.toModularGluingData →
        ∃ (Γ : StableGraph 0 4) (x y : ∀ v, M'.space (Γ.genus v) (Γ.valence v)),
          M'.glueGraph Γ x ≠ M'.glueGraph Γ y := by
  obtain ⟨M, hM⟩ := exists_data_of_stableCurves
  refine ⟨M, fun M' h => ?_⟩
  have hM' : M'.IsDeligneMumford := (isDeligneMumford_iff M').2 (h ▸ (isDeligneMumford_iff M).1 hM)
  obtain ⟨e, -⟩ := id hM'
  let Γ := StableMappingClass.Recon.smoothGraph 0 4 (by norm_num)
  let x (p : M'.space 0 4) (v) : M'.space (Γ.genus v) (Γ.valence v) := cast (congrArg
    (fun n => (M'.space 0 n : Type 1)) (StableMappingClass.Recon.valence_smoothGraph _ v).symm) p
  have hx (p) : M'.glueGraph Γ (x p) = p := eq_of_heq
    ((StableMappingClass.Recon.glueGraph_heq_of_noEdge hM' Γ rfl (x p)).trans (cast_heq _ _))
  refine ⟨Γ, x _, x _, fun hxy => StableNodalCurve.TopologySanity.mk_fourPointSphere_ne (a := -1)
    (b := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ((e 0 4).symm.injective ((hx _).symm.trans (hxy.trans (hx _))))⟩

/-- The stable graph with **one edge between two vertices** of genera `g₁` and `g₂`; the first `n₁`
legs are at the first vertex, the others at the second. -/
def bridgeGraph (g₁ n₁ g₂ n₂ : ℕ) (h₁ : 2 < 2 * g₁ + (n₁ + 1)) (h₂ : 2 < 2 * g₂ + (n₂ + 1)) :
    StableGraph (g₁ + g₂) (n₁ + n₂) where
  numVertices := 2
  numEdges := 1
  genus := ![g₁, g₂]
  endVertex _ b := cond b 1 0
  legVertex := Fin.addCases (fun _ => 0) fun _ => 1
  numVertices_pos := two_pos
  connected := by
    have h : Relation.EqvGen (fun a b : Fin 2 => ∃ _ : Fin 1, (0 : Fin 2) = a ∧ (1 : Fin 2) = b)
      0 1 := .rel _ _ ⟨0, rfl, rfl⟩
    intro v w
    fin_cases v <;> fin_cases w
    exacts [.refl _, h, h.symm, .refl _]
  genus_eq := by simp
  stable v := by
    have h : List.finRange 1 = [0] := rfl
    fin_cases v <;>
      simp [FurtherTheory.Moduli.finRange_add, List.filter_map, Function.comp_def, h] <;> omega

/-- **Gluing along the graph with one edge between two vertices is separating gluing.** -/
theorem glueGraph_bridgeGraph (M : ModuliIntersectionData.{1}) (hM : M.IsDeligneMumford)
    (g₁ n₁ g₂ n₂ : ℕ) (h₁ : 2 < 2 * g₁ + (n₁ + 1)) (h₂ : 2 < 2 * g₂ + (n₂ + 1))
    (x : ∀ v, M.space ((bridgeGraph g₁ n₁ g₂ n₂ h₁ h₂).genus v)
      ((bridgeGraph g₁ n₁ g₂ n₂ h₁ h₂).valence v))
    (y : M.space g₁ (n₁ + 1)) (z : M.space g₂ (n₂ + 1)) (hy : HEq (x (0 : Fin 2)) y)
    (hz : HEq (x (1 : Fin 2)) z) :
    M.glueGraph (bridgeGraph g₁ n₁ g₂ n₂ h₁ h₂) x = M.glueSep rfl rfl (y, z) := by
  have h : List.finRange 1 = [0] := rfl
  refine FurtherTheory.Moduli.glueGraph_eq_glueSep hM (v := (0 : Fin 2)) (w := (1 : Fin 2))
    (e := (0 : Fin 1)) (zero_ne_one (α := Fin 2)) (Fin.forall_fin_two.2 ⟨.inl rfl, .inr rfl⟩)
    (fun _ => Subsingleton.elim (α := Fin 1) _ _) rfl rfl ?_ ?_ x hy hz <;>
  simp [StableGraph.slots, bridgeGraph, FurtherTheory.Moduli.finRange_add, List.filter_map,
    Function.comp_def, h]

/-- The stable graph with **one vertex and one loop**. -/
def loopGraph (g n : ℕ) (h : 2 < 2 * g + (n + 2)) : StableGraph (g + 1) n where
  numVertices := 1
  numEdges := 1
  genus _ := g
  endVertex _ _ := 0
  legVertex _ := 0
  numVertices_pos := one_pos
  connected v w := by rw [Subsingleton.elim v w]; exact .refl w
  genus_eq := by simp
  stable v := by simp [Subsingleton.elim v 0]; omega

/-- **Gluing along the graph with one vertex and one loop is non-separating gluing.** -/
theorem glueGraph_loopGraph (M : ModuliIntersectionData.{1}) (hM : M.IsDeligneMumford)
    (g n : ℕ) (h : 2 < 2 * g + (n + 2))
    (x : ∀ v, M.space ((loopGraph g n h).genus v) ((loopGraph g n h).valence v))
    (y : M.space g (n + 2)) (hy : HEq (x (0 : Fin 1)) y) :
    M.glueGraph (loopGraph g n h) x = M.glueNonsep rfl y := by
  have h1 : List.finRange 1 = [0] := rfl
  exact FurtherTheory.Moduli.glueGraph_eq_glueNonsep hM (v := (0 : Fin 1)) (e := (0 : Fin 1))
    (fun _ => Subsingleton.elim (α := Fin 1) _ _) (fun _ => Subsingleton.elim (α := Fin 1) _ _) rfl
    (by simp [StableGraph.slots, loopGraph, h1]) x hy

/-- On some spaces with gluing maps no data have all integrals over products zero. -/
theorem exists_forall_productIntegral_ne_zero :
    ∃ M : ModuliIntersectionData.{1}, ∀ M' : ModuliIntersectionData.{1},
      M'.toModularGluingData = M.toModularGluingData →
        ∃ gs ns : Fin 2 → ℕ, M'.productIntegral gs ns ≠ 0 := by
  obtain ⟨M, hM⟩ := exists_data_of_stableCurves
  refine ⟨M, fun M' h => ⟨fun _ => 0, fun _ => 3, fun h0 => zero_ne_one (α := ℂ) ?_⟩⟩
  have hM' : ∃ e, M'.GluesStableCurves e := h ▸ (isDeligneMumford_iff M).1 hM
  obtain ⟨e, -, -, -, -, hP, -⟩ := M'.of_stableCurves hM'
  have h1 := hP (fun _ : Fin 2 => 0) (fun _ => 3) fun _ => 1
  rw [h0, LinearMap.zero_apply, (integral_of_gluesStableCurves M' hM').1,
    Finset.prod_const_one] at h1
  exact h1

/-- **The integral over `M̄_{g,n}` exists and is unique.** -/
theorem existsUnique_isOrbifoldIntegral (g n : ℕ) :
    ∃! I, IsOrbifoldIntegral (Homeomorph.refl (Moduli g n)) I :=
  FurtherTheory.DeligneMumford.existsUnique_integral g n

/-- Value.  On `M̄_{0,4}` some class of degree two has integral `1`. -/
theorem exists_isOrbifoldIntegral_zero_four :
    ∃ (I : ComplexCohomology (Moduli 0 4) →ₗ[ℂ] ℂ) (x : singularCohomologyB ℂ (Moduli 0 4) ℂ 2),
      IsOrbifoldIntegral (Homeomorph.refl (Moduli 0 4)) I ∧ I (ComplexCohomology.of 2 x) = 1 :=
  ⟨_, FurtherTheory.DeligneMumford.data.psi (g := 0) (0 : Fin 4),
    (FurtherTheory.DeligneMumford.existsUnique_integral 0 4).choose_spec.1,
    FurtherTheory.DeligneMumford.isDeligneMumford_data.integral_psiClass_zero_four⟩

open Simplicial StableMappingClass.Moduli in
/-- Value.  **A general elliptic curve counts one half** in `M̄_{1,1}`: a cocycle that vanishes off
the point of the curve and is `1` on a small positive simplex around it has the integral `1/2`. -/
theorem exists_integral_eq_half :
    ∃ (I : ComplexCohomology (Moduli 1 1) →ₗ[ℂ] ℂ)
      (φ : Metric.ball (0 : Fin 1 → ℂ) 1 → Moduli 1 1)
      (C : Metric.ball (0 : Fin 1 → ℂ) 1 → StableNodalCurve 1 1) (p : Fin 3 → Fin 1 → ℂ)
      (s : (TopCat.toSSet.obj (TopCat.of (Moduli 1 1))) _⦋2⦌)
      (u : singularCocyclesB ℂ (Moduli 1 1) ℂ 2),
      IsOrbifoldIntegral (Homeomorph.refl (Moduli 1 1)) I ∧ StableNodalCurve.IsModuliChart φ C ∧
        IsPositiveSimplex (d := 1) p ∧ IsSimplexInChart (d := 1) φ p s ∧
          u.1 ∈ relativeCochains ℂ (Moduli 1 1) ℂ {φ ⟨0, by simp⟩}ᶜ 2 ∧ u.1 s = 1 ∧
            I (ComplexCohomology.of 2 (Submodule.Quotient.mk u)) = 1 / 2 := by
  obtain ⟨τ, hτ, hgen⟩ := dense_isGenericModulus.inter_open_nonempty _
    (isOpen_lt continuous_const Complex.continuous_im)
    ⟨Complex.I, show (0 : ℝ) < Complex.I.im by simp⟩
  obtain ⟨φ, C, hφ, -, hC⟩ := FurtherTheory.exists_isLocalFamily_tori hτ hgen
  have := StableMappingClass.Moduli.t2Space 1 1
  have := compactSpace_moduli 1 1
  obtain ⟨_, _, h, -⟩ := FurtherTheory.DeligneMumford.exists_isOrbifoldAtlas_integral 1 1
  have hp := isPositiveSimplex_frame 1
  obtain ⟨s, hs⟩ := exists_isAffineSimplex hφ.1.continuous hp
  obtain ⟨u, hu, hu1⟩ := h.exists_pointCocycle one_ne_zero hφ.1 hp hs
  obtain ⟨I, hI, -⟩ := existsUnique_isOrbifoldIntegral 1 1
  refine ⟨I, φ, C, _, s, u, hI, hφ, hp, hs, hu, hu1, ?_⟩
  have h2 := hI.2 φ C hφ _ hp s hs u hu
  rw [hu1] at h2
  rw [eq_div_iff two_ne_zero, ← h2]
  exact congrArg (_ * ·) (congrArg Nat.cast (hC _)).symm

/-- **The push-forward is a map on the Deligne–Mumford spaces**: along every map into a stable
`M̄_{g,n}` each class has exactly one push-forward.  So the relation is the graph of `f_*`, in
particular of the integral `φ_*` along the universal curve. -/
theorem existsUnique_isPushforward_of_isDeligneMumford : ∀ (M : ModuliIntersectionData.{1}),
    M.IsDeligneMumford → ∀ (g n : ℕ), 2 < 2 * g + n → ∀ (X : Type 1) [TopologicalSpace X]
      (f : C(X, M.space g n)) (I : ComplexCohomology X →ₗ[ℂ] ℂ) (α : ComplexCohomology X),
      ∃! β, IsPushforward f I (M.integral g n) α β := by
  intro M hM g n hs X _ f I α
  obtain ⟨β, hβ⟩ := StableMappingClass.Recon.exists_isPushforward_space hM hs f I α
  exact ⟨β, hβ, fun β' h' => sub_eq_zero.1 (StableMappingClass.Recon.eq_zero_of_integral_mul hM hs
    fun γ => by rw [sub_mul, map_sub, h' γ, hβ γ, sub_self])⟩

/-- Value. Along the universal curve `M̄_{0,4} → M̄_{0,3}` the class `ψ_1` integrates to `1`: its
push-forward is `1`, with the sign of the cotangent lines. -/
theorem isPushforward_psiClass_zero_four : ∀ (M : ModuliIntersectionData.{1}),
    M.IsDeligneMumford → IsPushforward (M.forget (g := 0) (n := 3) (by norm_num))
      (M.integral 0 4) (M.integral 0 3) (M.psiClass (g := 0) (0 : Fin 4)) 1 := by
  intro M hM γ
  have := StableMappingClass.Moduli.subsingleton_space_zero_three hM
  obtain ⟨e, -⟩ := id hM
  obtain ⟨B, -⟩ := StableMappingClass.Moduli.exists_threePointedSphere
  rw [StableMappingClass.Recon.eq_valueAt_smul_one
      ((e 0 3).symm (StableNodalCurve.Moduli.mk B)) γ, map_smul, map_one, mul_smul_comm,
    mul_smul_comm, map_smul, map_smul, one_mul, mul_one, hM.integral_one_zero_three,
    hM.integral_psiClass_zero_four]

/-! ### The relations of the tautological classes on the moduli spaces -/

open StableMappingClass.Recon in
/-- **Sections.**  A sphere glued at the `i`-th point gives a right inverse `σ` of the forgetful
map with a class `D = σ_*1` for which `ψ_i = -σ^*D`, the first Chern class of the cotangent
line, and `D ψ_i = D ψ_{n+1} = 0`. -/
theorem psi_sectionClass_relations : ∀ (M : ModuliIntersectionData.{1}), M.IsDeligneMumford →
    ∀ (g m : ℕ) (h : 2 < 2 * g + (m + 1)) (i : Fin (m + 1)) (pt : M.space 0 3),
      (M.forget h).comp (sectionMap M i pt) = ContinuousMap.id _ ∧
      ∃ D, IsPushforward (sectionMap M i pt) (M.integral g (m + 1)) (M.integral g (m + 2)) 1 D ∧
        M.psiClass i = -ComplexCohomology.pullback (sectionMap M i pt) D ∧
        M.psiClass i.castSucc * D = 0 ∧ M.psiClass (Fin.last (m + 1)) * D = 0 := by
  intro M hM g m h i pt
  obtain ⟨D, hD, hψ⟩ := exists_sectionClass hM h i pt
  exact ⟨FurtherTheory.Moduli.forget_comp_section hM h i pt, D, hD, hψ,
    FurtherTheory.Moduli.psiClass_mul_sectionClass hM h i pt hD⟩

open StableMappingClass.Recon in
/-- **Comparison with the pullback.**  `ψ_i^k - φ^*ψ_i^k` is the push-forward of `ψ_i^{k-1}`
along the `i`-th section, for every positive `k`. -/
theorem exists_psi_pow_correction : ∀ (M : ModuliIntersectionData.{1}), M.IsDeligneMumford →
    ∀ (g m : ℕ) (h : 2 < 2 * g + (m + 1)) (i : Fin (m + 1)) (pt : M.space 0 3) (j : ℕ),
      ∃ E, IsPushforward (sectionMap M i pt) (M.integral g (m + 1)) (M.integral g (m + 2))
          (M.psiClass i ^ j) E ∧
        M.psiClass i.castSucc ^ (j + 1) =
          ComplexCohomology.pullback (M.forget h) (M.psiClass i ^ (j + 1)) + E :=
  fun _ hM _ _ h i pt j => FurtherTheory.Moduli.exists_psiClass_pow_succ hM h i pt j

/-- **`ψ` restricts to `ψ`** under separating gluing, at the points of either curve. -/
theorem psi_glueSep : ∀ (M : ModuliIntersectionData.{1}), M.IsDeligneMumford →
    ∀ (g₁ n₁ g₂ n₂ : ℕ), 2 < 2 * g₁ + (n₁ + 1) → 2 < 2 * g₂ + (n₂ + 1) →
      (∀ i : Fin n₁, ComplexCohomology.pullback (M.glueSep (g₁ := g₁) (g₂ := g₂) rfl rfl).hom
          (M.psiClass (Fin.castAdd n₂ i)) = ComplexCohomology.pullback (ContinuousMap.fst :
            C(M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1), M.space g₁ (n₁ + 1)))
              (M.psiClass i.castSucc)) ∧
        ∀ i : Fin n₂, ComplexCohomology.pullback (M.glueSep (g₁ := g₁) (g₂ := g₂) rfl rfl).hom
          (M.psiClass (Fin.natAdd n₁ i)) = ComplexCohomology.pullback (ContinuousMap.snd :
            C(M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1), M.space g₂ (n₂ + 1)))
              (M.psiClass i.castSucc) := by
  intro M hM g₁ n₁ g₂ n₂ h₁ h₂
  have hF := StableMappingClass.Recon.psiGluingFacts_of_isDeligneMumford hM
  exact ⟨hF.glueSep_left _ _ g₁ n₁ g₂ n₂ rfl rfl h₁ h₂,
    hF.glueSep_right _ _ g₁ n₁ g₂ n₂ rfl rfl h₁ h₂⟩

/-- **`ψ` restricts to `ψ`** under non-separating gluing. -/
theorem psi_glueNonsep : ∀ (M : ModuliIntersectionData.{1}), M.IsDeligneMumford →
    ∀ (g n : ℕ), 2 < 2 * g + (n + 2) → ∀ i : Fin n,
      ComplexCohomology.pullback (M.glueNonsep (g' := g) (n := n) rfl).hom (M.psiClass i) =
        M.psiClass i.castSucc.castSucc :=
  fun _ hM g n h =>
    (StableMappingClass.Recon.psiGluingFacts_of_isDeligneMumford hM).glueNonsep _ g n rfl h

/-- **`κ_j` is the push-forward** of `ψ_{n+1}^{j+1}` along the forgetful map, and the only one. -/
theorem isPushforward_iff_eq_kappa : ∀ (M : ModuliIntersectionData.{1}), M.IsDeligneMumford →
    ∀ (g n : ℕ) (h : 2 < 2 * g + n) (j : ℕ) (κ : ComplexCohomology (M.space g n)),
      IsPushforward (M.forget h) (M.integral g (n + 1)) (M.integral g n)
        (M.psiClass (Fin.last n) ^ (j + 1)) κ ↔ κ = M.kappa h j := by
  intro M hM g n h j κ
  obtain ⟨β, hβ, hu⟩ := existsUnique_isPushforward_of_isDeligneMumford M hM g n h _ (M.forget h)
    (M.integral g (n + 1)) (M.psiClass (Fin.last n) ^ (j + 1))
  have hκ := M.isPushforward_kappa h j β hβ
  exact ⟨fun h' => (hu κ h').trans (hu _ hκ).symm, fun h' => h' ▸ hκ⟩

/-- **In the source's case nothing is free.**  All data on the spaces of stable curves are
isomorphic to the definite ones: one identification carries the gluing maps of graphs, the
forgetful maps, the integrals and the classes `ψ_i` and `κ_j` to those of
`FurtherTheory.DeligneMumford.data`. -/
theorem exists_equiv_data (M : ModuliIntersectionData.{1}) (h : ∃ e, M.GluesStableCurves e) :
    ∃ e : ∀ g n, M.space g n ≃ₜ Moduli g n, M.GluesStableCurves e ∧
      (∀ {g n : ℕ} (Γ : StableGraph g n) x, e g n (M.glueGraph Γ x) =
        FurtherTheory.DeligneMumford.data.glueGraph Γ fun v => e _ _ (x v)) ∧
      (∀ {g n : ℕ} (hs : 2 < 2 * g + n) x, e g n (M.forget hs x) =
        FurtherTheory.DeligneMumford.data.forget hs (e g (n + 1) x)) ∧
      (∀ (g n : ℕ) x, M.integral g n (ComplexCohomology.pullback ⟨e g n, (e g n).continuous⟩ x) =
        FurtherTheory.DeligneMumford.data.integral g n x) ∧
      (∀ {N : ℕ} (gs ns : Fin N → ℕ) x, M.productIntegral gs ns (ComplexCohomology.pullback
        ⟨fun y v => e (gs v) (ns v) (y v), by fun_prop⟩ x) =
          FurtherTheory.DeligneMumford.data.productIntegral gs ns x) ∧
      (∀ {g n : ℕ} (i : Fin n), M.psiClass i = ComplexCohomology.pullback
        ⟨e g n, (e g n).continuous⟩ (FurtherTheory.DeligneMumford.data.psiClass i)) ∧
      ∀ {g n : ℕ} (hs : 2 < 2 * g + n) (j : ℕ), M.kappa hs j = ComplexCohomology.pullback
        ⟨e g n, (e g n).continuous⟩ (FurtherTheory.DeligneMumford.data.kappa hs j) := by
  obtain ⟨e, he, hΓ, hf, hI, hP, hψ⟩ := FurtherTheory.DeligneMumford.exists_equiv_data M h
  refine ⟨e, he, hΓ, hf, hI, hP, hψ, fun {g n} hs j =>
    ((isPushforward_iff_eq_kappa M ((isDeligneMumford_iff M).2 h) g n hs j _).1 fun γ => ?_).symm⟩
  obtain ⟨γ, rfl⟩ := (singularCohomologyRingMap_bijective ℂ (e g n).toHomotopyEquiv).2 γ
  have hd := (isPushforward_iff_eq_kappa _ FurtherTheory.DeligneMumford.isDeligneMumford_data
    g n hs j _).2 rfl γ
  refine ((congrArg (M.integral g n) (map_mul _ _ γ).symm).trans ((hI g n _).trans (hd.trans
    (hI g (n + 1) _).symm))).trans (congrArg (M.integral g (n + 1)) ((map_mul _ _ _).trans
      (congrArg₂ (· * ·) ((map_pow _ _ _).trans (congrArg (· ^ (j + 1)) (hψ _).symm)) ?_)))
  refine (singularCohomologyRingMap_map ℂ _ _ γ).trans (Eq.trans ?_
    (singularCohomologyRingMap_map ℂ _ _ γ).symm)
  exact congrArg (fun f => ComplexCohomology.pullback f γ)
    (ContinuousMap.ext fun x => (hf hs x).symm)

/-- **Forgetting and `κ`**: `κ_j = φ^*κ_j + ψ_{n+1}^j`. -/
theorem kappa_forget : ∀ (M : ModuliIntersectionData.{1}), M.IsDeligneMumford →
    ∀ (g n : ℕ) (h : 2 < 2 * g + n) (h' : 2 < 2 * g + (n + 1)) (j : ℕ),
      M.kappa h' j = ComplexCohomology.pullback (M.forget h) (M.kappa h j) +
        M.psiClass (Fin.last n) ^ j :=
  fun M hM g n h h' j => ((isPushforward_iff_eq_kappa M hM g (n + 1) h' j _).1
    (FurtherTheory.Moduli.isPushforward_forget_psiClass_pow_succ hM h h' j
      ((isPushforward_iff_eq_kappa M hM g n h j _).2 rfl))).symm

/-- **`κ_j` is primitive** under separating gluing: it pulls back to the sum over the pieces. -/
theorem kappa_primitive_glueSep : ∀ (M : ModuliIntersectionData.{1}), M.IsDeligneMumford →
    ∀ (g n g₁ n₁ g₂ n₂ : ℕ) (h : g₁ + g₂ = g) (h' : n₁ + n₂ = n) (hs : 2 < 2 * g + n)
      (hs₁ : 2 < 2 * g₁ + (n₁ + 1)) (hs₂ : 2 < 2 * g₂ + (n₂ + 1)) (j : ℕ),
      ComplexCohomology.pullback (M.glueSep h h').hom (M.kappa hs j) =
        ComplexCohomology.pullback (ContinuousMap.fst :
            C(M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1), M.space g₁ (n₁ + 1))) (M.kappa hs₁ j) +
          ComplexCohomology.pullback (ContinuousMap.snd :
            C(M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1), M.space g₂ (n₂ + 1))) (M.kappa hs₂ j) :=
  fun M hM _ _ _ _ _ _ h h' hs hs₁ hs₂ j => FurtherTheory.Moduli.kappa_glueSep hM h h' hs hs₁ hs₂ j
    ((isPushforward_iff_eq_kappa M hM _ _ hs j _).2 rfl)
    ((isPushforward_iff_eq_kappa M hM _ _ hs₁ j _).2 rfl)
    ((isPushforward_iff_eq_kappa M hM _ _ hs₂ j _).2 rfl)

/-- **`κ_j` is primitive** under non-separating gluing: it pulls back to itself. -/
theorem kappa_primitive_glueNonsep : ∀ (M : ModuliIntersectionData.{1}), M.IsDeligneMumford →
    ∀ (g g' n : ℕ) (h : g' + 1 = g) (hs : 2 < 2 * g + n) (hs' : 2 < 2 * g' + (n + 2)) (j : ℕ),
      ComplexCohomology.pullback (M.glueNonsep (n := n) h).hom (M.kappa hs j) = M.kappa hs' j :=
  fun M hM _ _ _ h hs hs' j => FurtherTheory.Moduli.kappa_glueNonsep hM h hs hs' j
    ((isPushforward_iff_eq_kappa M hM _ _ hs j _).2 rfl)
    ((isPushforward_iff_eq_kappa M hM _ _ hs' j _).2 rfl)

/-- Value.  `κ₀ = 2g - 2 + n`, the degree of the cotangent line of the universal curve with the
marked points allowed as poles. -/
theorem kappa_zero_value : ∀ (M : ModuliIntersectionData.{1}), M.IsDeligneMumford →
    ∀ (g n : ℕ) (h : 2 < 2 * g + n), M.kappa h 0 = (2 * (g : ℂ) - 2 + n) • 1 :=
  fun M hM g n h => ((isPushforward_iff_eq_kappa M hM g n h 0 _).1
    ((pow_one (M.psiClass (g := g) (Fin.last n))).symm ▸
      FurtherTheory.Moduli.kappa_zero hM h)).symm

/-- On some spaces with gluing maps no data have all classes `κ_j` zero. -/
theorem exists_forall_kappa_ne_zero :
    ∃ M : ModuliIntersectionData.{1}, ∀ M' : ModuliIntersectionData.{1},
      M'.toModularGluingData = M.toModularGluingData →
        ∃ (g n : ℕ) (h : 2 < 2 * g + n) (j : ℕ), M'.kappa h j ≠ 0 := by
  obtain ⟨M, hM⟩ := exists_data_of_stableCurves
  refine ⟨M, fun M' h => ⟨0, 3, by norm_num, 0, fun h0 => zero_ne_one (α := ℂ) ?_⟩⟩
  have hM' : M'.IsDeligneMumford := (isDeligneMumford_iff M').2 (h ▸ (isDeligneMumford_iff M).1 hM)
  have h1 := (kappa_zero_value M' hM' 0 3 (by norm_num)).symm.trans h0
  norm_num at h1
  rw [← hM'.integral_one_zero_three, h1, map_zero]

/-- `κ_j` has degree `2j`. -/
theorem exists_kappa_eq_of : ∀ (M : ModuliIntersectionData.{1}), M.IsDeligneMumford →
    ∀ (g n : ℕ) (h : 2 < 2 * g + n) (j : ℕ),
      ∃ κ : singularCohomologyB ℂ (M.space g n) ℂ (2 * j),
        M.kappa h j = ComplexCohomology.of (2 * j) κ := by
  intro M hM g n h j
  have hp : M.psiClass (Fin.last n) ^ (j + 1) = ComplexCohomology.of ((j + 1) • 2)
      (GradedMonoid.GMonoid.gnpow (j + 1) (M.psi (g := g) (Fin.last n))) :=
    DirectSum.ofPow _ _ (j + 1)
  refine ⟨M.kappa h j (2 * j), DFinsupp.ext fun l => ?_⟩
  by_cases hl : l = 2 * j
  · subst hl
    exact (DirectSum.of_eq_same _ _).symm
  · exact (FurtherTheory.Moduli.pushforward_forget_apply_eq_zero hM h _
      (hp ▸ (isPushforward_iff_eq_kappa M hM g n h j _).2 rfl) (by rw [smul_eq_mul]; omega)).trans
        (DirectSum.of_eq_of_ne _ _ _ hl).symm

/-- **Integration along the fibres of the universal curve lowers degrees by two.** -/
theorem degree_pushforward_forget : ∀ (M : ModuliIntersectionData.{1}), M.IsDeligneMumford →
    ∀ (g n : ℕ) (h : 2 < 2 * g + n) (k : ℕ)
      (a : singularCohomologyB ℂ (M.space g (n + 1)) ℂ k) (β : ComplexCohomology (M.space g n)),
      IsPushforward (M.forget h) (M.integral g (n + 1)) (M.integral g n)
          (ComplexCohomology.of k a) β →
        ∀ l, l + 2 ≠ k → β l = 0 :=
  fun _ hM _ _ h _ a _ hβ _ hl =>
    FurtherTheory.Moduli.pushforward_forget_apply_eq_zero hM h a hβ hl

/-- Value.  `∫ ψ_1^k = 1` on `M(0, k + 3)`. -/
theorem integral_psi_pow_zero : ∀ (M : ModuliIntersectionData.{1}), M.IsDeligneMumford → ∀ k,
    M.integral 0 (k + 3) (M.psiClass (0 : Fin (k + 3)) ^ k) = 1 := by
  intro M hM k
  obtain ⟨e, -⟩ := id hM
  obtain ⟨B, -⟩ := StableMappingClass.Moduli.exists_threePointedSphere
  exact StableMappingClass.Recon.integral_psiClass_zero_pow hM
    (StableMappingClass.Recon.forgetFacts_of_isDeligneMumford hM)
    ((e 0 3).symm (StableNodalCurve.Moduli.mk B)) k

end ModuliIntersectionData.Sanity

end
