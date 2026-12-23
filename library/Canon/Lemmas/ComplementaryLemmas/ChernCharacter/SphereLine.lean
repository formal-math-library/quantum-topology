import Canon.Lemmas.GromovWitten.ChernClass.Transport
import Canon.Lemmas.Supplements.ChernClass.Tautological

/-!
# Bundles that restrict to the tautological line bundle

A complex line bundle has a first Chern class other than zero as soon as it is the tautological line
bundle over a sphere in its base.

## Main results

* `ComplementaryLemmas.ChernCharacter.isChernClasses_pullback`: Chern classes are natural.
* `ComplementaryLemmas.ChernCharacter.chern_one_ne_zero`: the first Chern class is not zero.
* `ComplementaryLemmas.ChernCharacter.sphereVector`: the vectors of the tautological line bundle lie in the
  plane.
* `ComplementaryLemmas.ChernCharacter.sphereProjection`: the projections of the plane to its lines.
-/

universe u

open AlgebraicTopology ComparisonTheorems.FramingNumber GromovWitten ModuliIntersectionData OnePoint
  ProjectiveCompletion Set StableMappingClass Topology
open Bundle hiding sphereLine
open scoped ComplexConjugate

noncomputable section

namespace ComplementaryLemmas.ChernCharacter

/-- **Naturality.** The Chern classes of a bundle that is pulled back are the pull-backs of the
Chern classes. -/
theorem isChernClasses_pullback {V W A B : Type u} [MulAction ℂ V] [MulAction ℂ W]
    [TopologicalSpace V] [TopologicalSpace W] [TopologicalSpace A] [TopologicalSpace B]
    {p : C(V, A)} {q : C(W, B)} {f : C(A, B)} {F : C(V, W)}
    (h : ∀ (a : ℂ) x, F (a • x) = a • F x) (h0 : ∀ x, (0 : ℂ) • F x = F x → (0 : ℂ) • x = x) {r : ℕ}
    (hp : IsComplexOrbibundle p r) (hF : ∀ x, q (F x) = f (p x))
    {c : ℕ → ComplexCohomology B} (hc : IsChernClasses q r c) :
    IsChernClasses p r fun j => ComplexCohomology.pullback f (c j) := by
  obtain ⟨-, hc0, hcr, hcd, m, ζ, hm, hζ, hs⟩ := hc
  let g : C(ProjectiveCompletion V, A) :=
    ⟨Quot.lift (fun q => p q.1.1) fun q r ⟨a, _, h, _⟩ => by rw [← h, hp.proj_smul],
      continuous_quot_lift _ (p.continuous.comp (continuous_fst.comp continuous_subtype_val))⟩
  have hg : m.comp (completionMap F h h0) = f.comp g := ContinuousMap.ext <| by
    rintro ⟨⟨x, t⟩, ht⟩
    exact (hm _ _ _).trans (hF x)
  have hcomp (d : ComplexCohomology B) : ComplexCohomology.pullback (completionMap F h h0)
      (ComplexCohomology.pullback m d) =
        ComplexCohomology.pullback g (ComplexCohomology.pullback f d) := by
    rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, ← singularCohomologyRingMap_comp,
      ← singularCohomologyRingMap_comp, hg]
  refine ⟨hp, (congrArg _ hc0).trans (map_one _), fun j hj => (congrArg _ (hcr j hj)).trans
    (map_zero _), fun j => ?_, g, ComplexCohomology.pullback (completionMap F h h0) ζ,
      fun _ _ _ => rfl, ?_, ?_⟩
  · obtain ⟨a, ha⟩ := hcd j
    exact ⟨_, (congrArg _ ha).trans (singularCohomologyRingMap_of _ _ _ a)⟩
  · rw [ComplexCohomology.pullback, ← cohomologyRingTransport_eq_map]
    exact isInfinityClass_transport F h h0 hζ
  · simpa only [map_sum, map_mul, map_pow, map_zero, hcomp] using
      congrArg (ComplexCohomology.pullback (completionMap F h h0)) hs

/-- The multiplication of the vectors of the tautological line bundle by numbers. -/
@[reducible] def sphereLineAction : MulAction ℂ (TotalSpace ℂ sphereLine.Fiber) where
  smul t x := ⟨x.proj, t • x.2⟩
  one_smul x := congrArg (TotalSpace.mk x.proj) (one_smul ℂ x.2)
  mul_smul s t x := congrArg (TotalSpace.mk x.proj) (mul_smul s t x.2)

attribute [local instance] sphereLineAction

/-- **A sphere with the tautological line bundle**: a line bundle that restricts to it has a first
Chern class other than zero. -/
theorem chern_one_ne_zero {V B : Type} [MulAction ℂ V] [TopologicalSpace V] [TopologicalSpace B]
    {p : C(V, B)} {f : C(OnePoint ℂ, B)} {F : C(TotalSpace ℂ sphereLine.Fiber, V)}
    (h : ∀ (a : ℂ) x, F (a • x) = a • F x) (h0 : ∀ x, (0 : ℂ) • F x = F x → (0 : ℂ) • x = x)
    (hF : ∀ x, p (F x) = f x.proj) {c : ℕ → ComplexCohomology B} (hc : IsChernClasses p 1 c) :
    c 1 ≠ 0 := by
  intro hc1
  have h1 := isChernClasses_pullback
    (p := ⟨π ℂ sphereLine.Fiber, FiberBundle.continuous_proj ℂ sphereLine.Fiber⟩) h h0
    (.of_vectorBundle (fun _ _ => rfl) (.ofFinrankEq (by simp))) hF hc
  obtain ⟨I, hI⟩ := Supplements.ChernClass.exists_countsPoint
  have h2 := Supplements.ChernClass.integral_sphereLine (fun _ _ => rfl) h1 hI
  rw [hc1, map_zero, map_zero] at h2
  exact neg_ne_zero.2 one_ne_zero h2.symm

/-- The vector with a given coordinate on the line through `(1, x)` for a number `x`, and on the
line through `(0, 1)` at infinity. -/
def vectorAt (x : OnePoint ℂ) (v : ℂ) : ℂ × ℂ :=
  OnePoint.elim x (0, v) fun x => (v, x * v)

theorem vectorAt_mul (x : OnePoint ℂ) (a v : ℂ) : vectorAt x (a * v) = a • vectorAt x v := by
  induction x using OnePoint.rec with
  | infty => exact Prod.ext (mul_zero a).symm rfl
  | coe x => exact Prod.ext rfl (mul_left_comm x a v)

theorem eq_zero_of_vectorAt_eq_zero {x : OnePoint ℂ} {v : ℂ} (h : vectorAt x v = 0) : v = 0 := by
  induction x using OnePoint.rec with
  | infty => exact congrArg Prod.snd h
  | coe x => exact congrArg Prod.fst h

/-- The vectors of the tautological line bundle over the Riemann sphere as vectors in the plane. -/
def sphereVector : C(TotalSpace ℂ sphereLine.Fiber, ℂ × ℂ) where
  toFun p := vectorAt p.proj p.2
  continuous_toFun := by
    refine continuous_iff_continuousAt.2 fun p => ?_
    have h := ((trivializationAt ℂ sphereLine.Fiber p.proj).continuousAt
      FiberBundle.mem_trivializationAt_proj_source).snd
    obtain ⟨x, v⟩ := p
    induction x using OnePoint.rec with
    | infty =>
      have h1 := (continuousOn_sphereInvCoord.continuousAt
        ((isOpen_sphereBaseSet 1).mem_nhds (infty_ne_coe 0))).comp (x := ⟨∞, v⟩)
          (FiberBundle.continuous_proj ℂ sphereLine.Fiber).continuousAt
      refine ((h1.mul h).prodMk h).congr (Filter.eventually_of_mem
        (((isOpen_sphereBaseSet 1).preimage (FiberBundle.continuous_proj ℂ _)).mem_nhds
          (infty_ne_coe 0)) ?_)
      rintro ⟨y, v⟩ hy
      induction y using OnePoint.rec with
      | infty => exact Prod.ext (zero_mul _) (one_mul (M := ℂ) v)
      | coe y =>
        have hy0 : y ≠ 0 := fun h => hy (h ▸ rfl)
        exact Prod.ext (inv_mul_cancel_left₀ hy0 v) rfl
    | coe x =>
      have h1 := ((isOpenEmbedding_coe.continuousAt_iff (g := sphereCoord) (x := x)).1
        continuousAt_id).comp (x := ⟨x, v⟩)
          (FiberBundle.continuous_proj ℂ sphereLine.Fiber).continuousAt
      refine (h.prodMk (h1.mul h)).congr (Filter.eventually_of_mem
        ((isOpen_range_coe.preimage (FiberBundle.continuous_proj ℂ _)).mem_nhds ⟨x, rfl⟩) ?_)
      rintro ⟨_, v⟩ ⟨y, rfl⟩
      exact Prod.ext (one_mul (M := ℂ) v) (congrArg (y * ·) (one_mul (M := ℂ) v))

theorem one_add_mul_conj_ne_zero (x : ℂ) : 1 + x * conj x ≠ 0 := by
  rw [Complex.mul_conj, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.ofReal_ne_zero]
  exact (add_pos_of_pos_of_nonneg one_pos (Complex.normSq_nonneg x)).ne'

/-- The entries `(a, b, c)` of the matrix `(a, b; c, 1 - a)` of the orthogonal projection of the
plane to the line through `(1, x)`, and to the line through `(0, 1)` at infinity. -/
def sphereProjection : C(OnePoint ℂ, ℂ × ℂ × ℂ) where
  toFun x := OnePoint.elim x (0, 0, 0) fun x =>
    ((1 + x * conj x)⁻¹, conj x * (1 + x * conj x)⁻¹, x * (1 + x * conj x)⁻¹)
  continuous_toFun := by
    have hinv : Continuous fun x : ℂ => (1 + x * conj x)⁻¹ :=
      (continuous_const.add (continuous_id.mul Complex.continuous_conj)).inv₀
        one_add_mul_conj_ne_zero
    refine continuous_iff_continuousAt.2 fun x => ?_
    induction x using OnePoint.rec with
    | infty =>
      have h : Continuous fun y : ℂ => ((y * conj y) * (1 + y * conj y)⁻¹,
          y * (1 + y * conj y)⁻¹, conj y * (1 + y * conj y)⁻¹) :=
        ((continuous_id.mul Complex.continuous_conj).mul hinv).prodMk
          ((continuous_id.mul hinv).prodMk (Complex.continuous_conj.mul hinv))
      refine ((h.continuousAt.comp (continuousOn_sphereInvCoord.continuousAt
        ((isOpen_sphereBaseSet 1).mem_nhds (infty_ne_coe 0))))).congr (Filter.eventually_of_mem
          ((isOpen_sphereBaseSet 1).mem_nhds (infty_ne_coe 0)) fun y hy => ?_)
      induction y using OnePoint.rec with
      | infty => simp [sphereInvCoord]
      | coe y =>
        have hy0 : y ≠ 0 := fun h => hy (h ▸ rfl)
        have hy1 : conj y ≠ 0 := (map_ne_zero _).2 hy0
        have h1 : (1 + y⁻¹ * (conj y)⁻¹)⁻¹ = y * conj y * (1 + y * conj y)⁻¹ := by
          have h1 := one_add_mul_conj_ne_zero y
          rw [inv_eq_iff_eq_inv, mul_inv, inv_inv]
          field_simp
          ring
        simp only [Function.comp_apply, sphereInvCoord, OnePoint.elim_some, map_inv₀, h1]
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · field_simp
        · field_simp
        · field_simp
    | coe x =>
      refine (isOpenEmbedding_coe.continuousAt_iff).1 (Continuous.continuousAt ?_)
      exact hinv.prodMk ((Complex.continuous_conj.mul hinv).prodMk (continuous_id.mul hinv))

theorem sphereProjection_mul_eq (x : OnePoint ℂ) : (sphereProjection x).1 *
    (1 - (sphereProjection x).1) = (sphereProjection x).2.1 * (sphereProjection x).2.2 := by
  induction x using OnePoint.rec with
  | infty => simp [sphereProjection]
  | coe x =>
    have h := one_add_mul_conj_ne_zero x
    simp only [sphereProjection, ContinuousMap.coe_mk, OnePoint.elim_some]
    field_simp
    ring

/-- The projection keeps the vectors on the line. -/
theorem sphereProjection_vectorAt (x : OnePoint ℂ) (v : ℂ) :
    (sphereProjection x).1 * (vectorAt x v).1 + (sphereProjection x).2.1 * (vectorAt x v).2 =
        (vectorAt x v).1 ∧
      (sphereProjection x).2.2 * (vectorAt x v).1 + (1 - (sphereProjection x).1) *
        (vectorAt x v).2 = (vectorAt x v).2 := by
  induction x using OnePoint.rec with
  | infty => simp [sphereProjection, vectorAt]
  | coe x =>
    have h := one_add_mul_conj_ne_zero x
    simp only [sphereProjection, ContinuousMap.coe_mk, OnePoint.elim_some, vectorAt]
    constructor
    · field_simp
    · field_simp
      ring

end ComplementaryLemmas.ChernCharacter
