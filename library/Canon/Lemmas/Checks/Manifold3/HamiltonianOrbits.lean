/-
Orbit sets of stable Hamiltonian structures.
-/
import Canon.Lemmas.Manifold3.OrbitClassUnique

/-!
# Orbit sets of stable Hamiltonian structures

A stable Hamiltonian structure on a three-manifold is a pair of a one-form `a` and a closed two-form
`w`, which need not be exact, with `a ∧ w > 0` and `da` a multiple of `w`.  The kernel of `w` is
spanned by a vector field `v` with `a(v) = 1`.  A finite set of pairs of a closed integral curve of
`v` and an integer has a class in first homology, the sum of the classes of the curves with these
coefficients.  It is the class that `Manifold3.HasOrbitSetClass` gives for the one-form `a`.

## Main definitions

* `Manifold3.IsStableHamiltonian o a w`: the pair `(a, w)` is a stable Hamiltonian structure.
* `Manifold3.IsKernelField a w v`: the vector field `v` spans the kernel of `w`, and `a(v) = 1`.
* `Manifold3.ClosedIntegralCurve v`: the closed integral curves of `v`.
* `Manifold3.ClosedIntegralCurve.homologyClass`: their classes in first homology.

## Main results

* `Manifold3.IsContactForm.isStableHamiltonian`: the structure of a contact form.
* `Manifold3.hasOrbitSetClass_iff_sum`: the class of a finite set of closed integral curves with
  integer coefficients.
-/

open AlgebraicTopology Function Module Set
open scoped ContDiff Manifold

noncomputable section

namespace Manifold3

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {a : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {w : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ} {v : (x : M) → TangentSpace (𝓡 3) x}

variable (o a w) in
/-- The pair of the one-form `a` and the two-form `w` is a **stable Hamiltonian structure** on the
oriented three-manifold `(M, o)`: `w` is closed, `a ∧ w` is positive, and `da` is at every point in
the span of `w`.

See more: klt-hf-hm-i p.6 -/
structure IsStableHamiltonian : Prop where
  isSmoothForm_left : Manifold.IsSmoothForm (𝓡 3) a
  isSmoothForm_right : Manifold.IsSmoothForm (𝓡 3) w
  extDeriv_right : Manifold.extDeriv (𝓡 3) w = 0
  pos (x : M) (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡 3) x)) :
    b.orientation = o.toFun x → 0 < Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) a w x
      fun i => b (finCongr finrank_euclideanSpace_fin.symm i)
  extDeriv_left (x : M) : Manifold.extDeriv (𝓡 3) a x ∈ Submodule.span ℝ {w x}

/-- A contact form and its derivative are a stable Hamiltonian structure. -/
theorem IsContactForm.isStableHamiltonian (h : IsContactForm o a) :
    IsStableHamiltonian o a (Manifold.extDeriv (𝓡 3) a) :=
  ⟨h.1, h.1.extDeriv, Manifold.extDeriv_extDeriv h.1, h.2,
    fun _ => Submodule.mem_span_singleton_self _⟩

variable (a w v) in
/-- The smooth vector field `v` **generates the kernel** of the two-form `w`, and `a(v) = 1`.

See more: klt-hf-hm-i p.7 -/
structure IsKernelField : Prop where
  contMDiff : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, v x⟩ : TangentBundle (𝓡 3) M)
  mem_span_iff (x : M) (u : TangentSpace (𝓡 3) x) :
    u ∈ Submodule.span ℝ {v x} ↔ ∀ u' : TangentSpace (𝓡 3) x, w x ![u, u'] = 0
  apply_eq_one (x : M) : a x (fun _ => v x) = 1

variable (v) in
/-- The **closed integral curves** of the vector field `v`, run through once in the direction of
`v`.

See more: klt-hf-hm-i p.7 -/
structure ClosedIntegralCurve where
  /-- The point of the curve at a time. -/
  toFun : ℝ → M
  /-- The time in which the curve is run through once. -/
  period : ℝ
  period_pos : 0 < period
  isMIntegralCurve : IsMIntegralCurve toFun v
  periodic : Periodic toFun period
  injOn : InjOn toFun (Ico 0 period)

namespace ClosedIntegralCurve

/-- The closed curve as a singular simplex. -/
def simplex (γ : ClosedIntegralCurve v) : C(stdSimplex ℝ (Fin 2), M) where
  toFun s := γ.toFun (γ.period * (s : Fin 2 → ℝ) 1)
  continuous_toFun := γ.isMIntegralCurve.continuous.comp
    (continuous_const.mul ((continuous_apply 1).comp continuous_subtype_val))

/-- The **class** `[γ]` in first homology of the curve `γ` as a cycle, with the orientation of the
vector field.

See more: klt-hf-hm-i p.7 -/
def homologyClass (γ : ClosedIntegralCurve v) : ((singularHomologyFunctor (ModuleCat ℤ) 1).obj
    (ModuleCat.of ℤ (ULift ℤ))).obj (TopCat.of M) :=
  cycleClass ℤ (singularChainComplexB ℤ M) 1 (singularChainComplexB.ofSimplex ℤ 1 γ.simplex)

/-- The closed integral curves of the kernel are closed orbits of the one-form. -/
theorem isReebOrbit (h : IsStableHamiltonian o a w) (hv : IsKernelField a w v)
    (γ : ClosedIntegralCurve v) : IsReebOrbit a γ.toFun γ.period := by
  refine ⟨γ.period_pos, ⟨fun t => (γ.isMIntegralCurve t).mdifferentiableAt, fun t => ?_⟩,
    γ.periodic, γ.injOn⟩
  rw [(γ.isMIntegralCurve t).mfderiv]
  have h1 : ((1 : ℝ →L[ℝ] ℝ).smulRight (v (γ.toFun t))) (1 : ℝ) = v (γ.toFun t) := one_smul ℝ _
  refine h1.symm ▸ ⟨hv.apply_eq_one _, fun u => ?_⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (h.extDeriv_left (γ.toFun t))
  rw [← hc]
  exact (congrArg (c • ·) ((hv.mem_span_iff _ _).1 (Submodule.mem_span_singleton_self _) u)).trans
    (smul_zero c)

end ClosedIntegralCurve

/-- The values of a linear function on a finite sum of multiples of points, when its values at the
points are determined by a relation. -/
private theorem exists_sum_smul_iff {R A X ι : Type*} [Semiring R] [AddCommMonoid A] [Module R A]
    {P : X → A → Prop} {x : ι → X} {c : ι → A} (hc : ∀ i b, P (x i) b ↔ c i = b)
    (Θ : Finset (ι × R)) {b : A} :
    (∃ f : X → A, (∀ y ∈ (∑ p ∈ Θ, Finsupp.single (x p.1) p.2).support, P y (f y)) ∧
      (∑ p ∈ Θ, Finsupp.single (x p.1) p.2).sum (fun y k => k • f y) = b) ↔
        ∑ p ∈ Θ, p.2 • c p.1 = b := by
  classical
  have h1 (i : ι) : ∃ b, P (x i) b := ⟨_, (hc i _).2 rfl⟩
  let g (y : X) : A := if hy : ∃ b, P y b then hy.choose else 0
  have hg (i : ι) : g (x i) = c i := by
    rw [show g (x i) = _ from dif_pos (h1 i), (hc i _).1 (h1 i).choose_spec]
  have h2 {y} (hy : y ∈ (∑ p ∈ Θ, Finsupp.single (x p.1) p.2).support) : ∃ i, x i = y := by
    obtain ⟨p, -, hp⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hy)
    exact ⟨p.1, (Finset.mem_singleton.1 (Finsupp.support_single_subset hp)).symm⟩
  have h3 : (∑ p ∈ Θ, Finsupp.single (x p.1) p.2).sum (fun y k => k • g y) =
      ∑ p ∈ Θ, p.2 • c p.1 := by
    rw [← Finsupp.sum_finsetSum_index (h := fun y k => k • g y) (fun _ => zero_smul R _)
      fun _ _ _ => add_smul _ _ _]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finsupp.sum_single_index (h := fun y k => k • g y) (zero_smul R _), hg]
  refine ⟨fun ⟨f, hf, hb⟩ => ?_, fun hb => ⟨g, fun y hy => ?_, h3.trans hb⟩⟩
  · rw [← h3, ← hb]
    refine Finsupp.sum_congr fun y hy => ?_
    obtain ⟨i, rfl⟩ := h2 hy
    rw [hg, (hc i _).1 (hf _ hy)]
  · obtain ⟨i, rfl⟩ := h2 hy
    exact (hc i _).2 (hg i).symm

/-- **Orbit sets of a stable Hamiltonian structure** `(a, w)` whose kernel is generated by `v`: the
class of a finite set `Θ` of pairs of a closed integral curve `γ` of `v` and an integer `n` is the
sum of the `n [γ]`. -/
theorem hasOrbitSetClass_iff_sum [T2Space M] (h : IsStableHamiltonian o a w)
    (hv : IsKernelField a w v) (Θ : Finset (ClosedIntegralCurve v × ℤ)) {Γ} :
    HasOrbitSetClass a (∑ p ∈ Θ, Finsupp.single (range p.1.toFun) p.2) Γ ↔
      ∑ p ∈ Θ, p.2 • p.1.homologyClass = Γ := by
  have h1 (γ : ClosedIntegralCurve v) (b) :
      HasOrbitClass a (range γ.toFun) b ↔ γ.homologyClass = b :=
    (γ.isReebOrbit h hv).hasOrbitClass_iff fun _ => rfl
  refine (exists_sum_smul_iff (P := fun S b => HasOrbitClass a S b)
    (x := fun γ : ClosedIntegralCurve v => range γ.toFun)
    (c := fun γ : ClosedIntegralCurve v => γ.homologyClass) h1 Θ).trans
      (Eq.congr_left (Finset.sum_congr rfl fun p _ => ?_))
  exact int_smul_eq_zsmul _ _ _

end Manifold3
