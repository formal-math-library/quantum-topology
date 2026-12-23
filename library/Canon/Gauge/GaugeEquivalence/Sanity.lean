import Canon.Gauge.GaugeEquivalence
import Canon.Gauge.Connection.Sanity
import Canon.Lemmas.Gauge.SpecialUnitary
import Canon.Lemmas.Gauge.SU2
import Canon.Lemmas.Manifold.DifferentialForm.Basic
import Canon.Lemmas.Manifold.DifferentialForm.ChartIndependence
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.ContMDiffMap
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Canon.Lemmas.SharedLemmasB.GaugeTransformation

/-!
# Tests for gauge transformations and gauge equivalence

Gauge transformations: they are Mathlib's bundled smooth maps into the algebra whose values lie
in `G`, are invertible and have their inverse in `G`; when `G` is a group, as `SU(n)`, they are
the smooth maps with values in the group; every invertible element of `G` with inverse in `G`
gives a constant one; a map with a value outside the group, a map that is not smooth, or a map
with a value that is not invertible, such as zero for the whole algebra, is not a gauge
transformation; for the monoid of the powers of `2`, where only `1` has its inverse in the
monoid, the only gauge transformation is the constant `1`; the default value of `Ring.inverse`
is never reached; pointwise products and pointwise inverses of gauge transformations are gauge
transformations, so that they form a group.

The action: a constant gauge transformation acts by conjugation, `A ↦ a⁻¹ A a`, so that the
centre of the group, such as `-1` in `SU(2)`, fixes every connection, while the diagonal matrix
of entries `(3 ± 4i)/5` carries `K dt` to another `SU(2)`-connection; on any manifold,
for a smooth function `f` and `J` with `J * J = -1`, the map `cos f + sin f J` carries the trivial
connection to `J df`, on the line the one-parameter group `t ↦ cos t + sin t J` carries it to
`J dt`; on the plane the map `(x, y) ↦ (1 + x P) (1 + y Q)` carries the trivial connection to the
Heisenberg connection `(P + y P Q) dx + Q dy`, which tests the side of the inverse in `g⁻¹ dg`.

Gauge equivalence: every connection is equivalent to itself and to its conjugates `a⁻¹ A a` by the
elements `a` of the group, gauge transformations not having to be the identity at a base point; for
`SU(2)` the connection `J df` is equivalent to the trivial connection, in particular `J dt` on the
line; the Heisenberg connection on the plane is equivalent to the trivial connection; for the group
of positive real numbers the connection `x dy` on the plane is not equivalent to the trivial
connection.  The
gauge transformations act on the right, the product `g k` acting as `g` followed by `k` and the
inverse of `g` undoing `g`, so that gauge equivalence is an equivalence relation for every `G`.
The covariant derivative `∇ σ = dσ + A σ` is gauge covariant: if `g` carries `A` to `A'` then
`∇_A (g σ) = g ∇_{A'} σ`.

Curvature: if `g` carries `A` to `A'` then `g F_{A'} = F_A g`, the curvature transforms by
conjugation; hence gauge equivalent connections are both flat or both not flat, and the flat
connections are a union of gauge equivalence classes.

The three-sphere: on the unit sphere of `ℝ⁴`, a closed three-manifold, the `SU(2)`-connection
`J dx₁` is not trivial and is gauge equivalent to the trivial connection, and `J dx₁ + K dx₂`,
which is not flat, is not gauge equivalent to it.

The flat torus `ℝᵈ / ℤᵈ`: the constant connection `X dx₀` is gauge equivalent to the trivial
connection exactly when `exp X = 1` (the holonomy around the first circle), through the gauge
transformation `exp (x₀ X)`, which for the unit circle as group and `X = 2π i` winds around the
circle: large gauge transformations count.  Hence on the flat three-torus, a closed three-manifold,
the flat `SU(2)`-connection `J dx₀` is not gauge equivalent to the trivial connection, while
`2π J dx₀` is, through the gauge transformation `cos (2π x₀) + sin (2π x₀) J`.
-/

namespace Gauge.GaugeEquivalenceSanity

open Matrix
open scoped Manifold ContDiff Matrix.Norms.L2Operator

noncomputable section

/-! ### Gauge transformations and their action -/

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}

/-- Every invertible element of `G` whose inverse lies in `G` gives a constant gauge
transformation. -/
theorem exists_gaugeTransformation_const {a : 𝔸} (ha : a ∈ G) (hu : IsUnit a)
    (hinv : Ring.inverse a ∈ G) :
    ∃ g : GaugeTransformation I M G, ∀ x : M, g x = a :=
  ⟨⟨fun _ => a, contMDiff_const, fun _ => ha, fun _ => hu, fun _ => hinv⟩, fun _ => rfl⟩

/-- A gauge transformation is determined by its values. -/
theorem gaugeTransformation_ext (g h : GaugeTransformation I M G) (hgh : ∀ x : M, g x = h x) :
    g = h := by
  cases g
  cases h
  congr
  exact funext hgh

/-- Gauge transformations are Mathlib's bundled smooth maps from `M` to `𝔸` all of whose values
lie in `G`, are invertible and have their inverse in `G`. -/
theorem exists_equiv_contMDiffMap :
    ∃ e : GaugeTransformation I M G ≃
        {f : C^∞⟮I, M; 𝓘(ℝ, 𝔸), 𝔸⟯ //
          ∀ x : M, f x ∈ G ∧ IsUnit (f x) ∧ Ring.inverse (f x) ∈ G},
      ∀ (g : GaugeTransformation I M G) (x : M), (e g : C^∞⟮I, M; 𝓘(ℝ, 𝔸), 𝔸⟯) x = g x :=
  ⟨{ toFun := fun g =>
       ⟨⟨g.toFun, g.smooth'⟩, fun x => ⟨g.mem' x, g.isUnit' x, g.inverse_mem' x⟩⟩
     invFun := fun f => ⟨f.1, f.1.contMDiff, fun x => (f.2 x).1, fun x => (f.2 x).2.1,
       fun x => (f.2 x).2.2⟩
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl }, fun _ _ => rfl⟩

/-- When `G` is a group, that is, when its elements are invertible with inverse in `G`, every
smooth map with values in `G` is a gauge transformation. -/
theorem exists_gaugeTransformation_of_group (hG : ∀ a ∈ G, IsUnit a ∧ Ring.inverse a ∈ G)
    {f : M → 𝔸} (hf : ContMDiff I 𝓘(ℝ, 𝔸) ∞ f) (hmem : ∀ x : M, f x ∈ G) :
    ∃ g : GaugeTransformation I M G, ∀ x : M, g x = f x :=
  ⟨⟨f, hf, hmem, fun x => (hG _ (hmem x)).1, fun x => (hG _ (hmem x)).2⟩, fun _ => rfl⟩

/-- When `G` is a group, that is, when its elements are invertible with inverse in `G`, the gauge
transformations are Mathlib's bundled smooth maps from `M` to `𝔸` all of whose values lie in
`G`: the smooth maps from `M` to `G`. -/
theorem exists_equiv_contMDiffMap_of_group (hG : ∀ a ∈ G, IsUnit a ∧ Ring.inverse a ∈ G) :
    ∃ e : GaugeTransformation I M G ≃ {f : C^∞⟮I, M; 𝓘(ℝ, 𝔸), 𝔸⟯ // ∀ x : M, f x ∈ G},
      ∀ (g : GaugeTransformation I M G) (x : M), (e g : C^∞⟮I, M; 𝓘(ℝ, 𝔸), 𝔸⟯) x = g x :=
  ⟨{ toFun := fun g => ⟨⟨g.toFun, g.smooth'⟩, g.mem'⟩
     invFun := fun f => ⟨f.1, f.1.contMDiff, f.2, fun x => (hG _ (f.2 x)).1,
       fun x => (hG _ (f.2 x)).2⟩
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl }, fun _ _ => rfl⟩

/-- For `SU(n)` the gauge transformations are the smooth maps from `M` to the matrices all of
whose values lie in `SU(n)`: the smooth maps from `M` to `SU(n)`. -/
theorem exists_equiv_contMDiffMap_specialUnitaryGroup {n : ℕ} :
    ∃ e : GaugeTransformation I M (specialUnitaryGroup (Fin n) ℂ) ≃
        {f : C^∞⟮I, M; 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ), Matrix (Fin n) (Fin n) ℂ⟯ //
          ∀ x : M, f x ∈ specialUnitaryGroup (Fin n) ℂ},
      ∀ (g : GaugeTransformation I M (specialUnitaryGroup (Fin n) ℂ)) (x : M),
        (e g : C^∞⟮I, M; 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ), Matrix (Fin n) (Fin n) ℂ⟯) x = g x :=
  exists_equiv_contMDiffMap_of_group fun _ ha => isUnit_and_inverse_mem_specialUnitaryGroup ha

/-- The values of a gauge transformation are invertible, so that the default value of
`Ring.inverse` is never reached: `g⁻¹ g = 1` and `g g⁻¹ = 1` at every point. -/
theorem inverse_mul_cancel_and_mul_inverse_cancel (g : GaugeTransformation I M G) (x : M) :
    Ring.inverse (g x) * g x = 1 ∧ g x * Ring.inverse (g x) = 1 :=
  ⟨Ring.inverse_mul_cancel _ (g.isUnit' x), Ring.mul_inverse_cancel _ (g.isUnit' x)⟩

/-- A constant gauge transformation acts by conjugation: the gauge transformation with constant
value `a` carries `A` to `A'` exactly when `A' = a⁻¹ A a`. -/
theorem carries_const_iff {a : 𝔸} (g : GaugeTransformation I M G) (hg : ∀ x : M, g x = a)
    (A A' : Connection I M G) :
    g.Carries A A' ↔
      ∀ (x : M) (v : TangentSpace I x), A' x ![v] = Ring.inverse a * A x ![v] * a := by
  have hfun : g.toFun = fun _ => a := funext hg
  have hd : ∀ (x : M) (v : TangentSpace I x),
      NormedSpace.fromTangentSpace (g x) (mfderiv I 𝓘(ℝ, 𝔸) g x v) = 0 := by
    intro x v
    have h0 : mfderiv I 𝓘(ℝ, 𝔸) g.toFun x = 0 := by
      rw [hfun]
      exact mfderiv_const
    change NormedSpace.fromTangentSpace (g x) (mfderiv I 𝓘(ℝ, 𝔸) g.toFun x v) = 0
    rw [h0]
    exact map_zero _
  constructor
  · intro h x v
    have := h x v
    rw [hd x v, mul_zero, add_zero, hg x] at this
    exact this
  · intro h x v
    rw [hd x v, mul_zero, add_zero, hg x]
    exact h x v

/-- Every connection is gauge equivalent to itself, through the constant gauge transformation
`1`. -/
theorem gaugeEquivalent_refl (A : Connection I M G) : GaugeEquivalent A A := by
  obtain ⟨g, hg⟩ := exists_gaugeTransformation_const (I := I) (M := M) G.one_mem isUnit_one
    (by rw [Ring.inverse_one]; exact G.one_mem)
  refine ⟨g, (carries_const_iff g hg A A).2 fun x v => ?_⟩
  rw [Ring.inverse_one, one_mul, mul_one]

/-- A connection is gauge equivalent to its conjugates `a⁻¹ A a`, through a constant gauge
transformation: gauge transformations need not be the identity at a base point. -/
theorem gaugeEquivalent_of_eq_conj {a : 𝔸} (ha : a ∈ G) (hu : IsUnit a)
    (hinv : Ring.inverse a ∈ G) (A A' : Connection I M G)
    (h : ∀ (x : M) (v : TangentSpace I x), A' x ![v] = Ring.inverse a * A x ![v] * a) :
    GaugeEquivalent A A' := by
  obtain ⟨g, hg⟩ := exists_gaugeTransformation_const (I := I) (M := M) ha hu hinv
  exact ⟨g, (carries_const_iff g hg A A').2 h⟩

end General

section Centre

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}

/-- A constant gauge transformation whose value is invertible and commutes with the values of a
connection fixes that connection; in particular the centre of the group acts trivially. -/
theorem carries_const_self_of_commute {a : 𝔸} (ha : IsUnit a) (g : GaugeTransformation I M G)
    (hg : ∀ x : M, g x = a) (A : Connection I M G)
    (hA : ∀ (x : M) (v : TangentSpace I x), a * A x ![v] = A x ![v] * a) : g.Carries A A := by
  refine (carries_const_iff g hg A A).2 fun x v => ?_
  rw [mul_assoc, ← hA x v, ← mul_assoc, Ring.inverse_mul_cancel _ ha, one_mul]

/-- The constant gauge transformation `-1` of `SU(2)` fixes every connection. -/
theorem exists_gaugeTransformation_neg_one_carries_self
    (A : Connection I M (specialUnitaryGroup (Fin 2) ℂ)) :
    ∃ g : GaugeTransformation I M (specialUnitaryGroup (Fin 2) ℂ),
      (∀ x : M, g x = -1) ∧ g.Carries A A := by
  have hmem : (-1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ specialUnitaryGroup (Fin 2) ℂ := by
    rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
    refine ⟨by simp, ?_⟩
    rw [Matrix.det_fin_two]
    simp
  obtain ⟨g, hg⟩ := exists_gaugeTransformation_const (I := I) (M := M) hmem
    (isUnit_and_inverse_mem_specialUnitaryGroup hmem).1
    (isUnit_and_inverse_mem_specialUnitaryGroup hmem).2
  exact ⟨g, hg, carries_const_self_of_commute (IsUnit.neg isUnit_one) g hg A fun x v => by simp⟩

end Centre

/-- No gauge transformation for `SU(2)` takes the value `2`, which is not in the group. -/
theorem not_exists_gaugeTransformation_apply_eq_two :
    ¬ ∃ g : GaugeTransformation 𝓘(ℝ, ℝ) ℝ (specialUnitaryGroup (Fin 2) ℂ), g 0 = 2 := by
  rintro ⟨g, hg⟩
  have h := (mem_specialUnitaryGroup_iff.1 (g.mem' 0)).2
  rw [show g.toFun 0 = 2 from hg] at h
  have h2 : (2 : Matrix (Fin 2) (Fin 2) ℂ) = (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [Matrix.smul_one_eq_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.ofNat_apply]
  rw [h2, Matrix.det_smul, Matrix.det_one] at h
  norm_num at h

/-- For the whole algebra `ℝ` as structure monoid, no gauge transformation on the line takes the
value zero, which is not invertible. -/
theorem not_exists_gaugeTransformation_apply_eq_zero :
    ¬ ∃ g : GaugeTransformation 𝓘(ℝ, ℝ) ℝ (⊤ : Submonoid ℝ), g 0 = 0 := by
  rintro ⟨g, hg⟩
  have h := g.isUnit' 0
  rw [show g.toFun 0 = 0 from hg] at h
  exact not_isUnit_zero h

/-- In the monoid of the powers `1, 2, 4, …` of `2` in `ℝ` only `1` has its inverse in the
monoid, so the only gauge transformation for this monoid is the constant `1`: the gauge
transformations are the smooth maps into the group of the invertible elements of `G`. -/
theorem eq_one_of_powers_two (g : GaugeTransformation 𝓘(ℝ, ℝ) ℝ (Submonoid.powers (2 : ℝ)))
    (t : ℝ) : g t = 1 := by
  obtain ⟨k, hk⟩ := Submonoid.mem_powers_iff _ _ |>.1 (g.mem' t)
  obtain ⟨m, hm⟩ := Submonoid.mem_powers_iff _ _ |>.1 (g.inverse_mem' t)
  have h1 : Ring.inverse (g.toFun t) * g.toFun t = 1 := Ring.inverse_mul_cancel _ (g.isUnit' t)
  rw [← hm, ← hk, ← pow_add] at h1
  have h2 : m + k = 0 := by
    by_contra h
    exact absurd h1 (ne_of_gt (one_lt_pow₀ (by norm_num) h))
  have h3 : k = 0 := by omega
  change g.toFun t = 1
  rw [← hk, h3, pow_zero]

/-- No gauge transformation on the line is the map `t ↦ |t| + 1`, which is not smooth. -/
theorem not_exists_gaugeTransformation_abs :
    ¬ ∃ g : GaugeTransformation 𝓘(ℝ, ℝ) ℝ (⊤ : Submonoid ℝ), ∀ t : ℝ, g t = |t| + 1 := by
  rintro ⟨g, hg⟩
  have h1 : ContDiff ℝ ∞ g.toFun := contMDiff_iff_contDiff.1 g.smooth'
  have h2 : g.toFun = fun t : ℝ => |t| + 1 := funext hg
  rw [h2] at h1
  have h3 : DifferentiableAt ℝ (fun t : ℝ => |t| + 1) 0 :=
    (h1.differentiable (by simp)).differentiableAt
  have h4 : DifferentiableAt ℝ (fun t : ℝ => |t| + 1 - 1) 0 := h3.sub_const 1
  simp only [add_sub_cancel_right] at h4
  exact not_differentiableAt_abs_zero h4

/-! ### Examples -/

section Examples

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}

/-- On any manifold, for a smooth real function `f` and `J` with `J * J = -1`, the gauge
transformation `cos f + sin f J` carries the trivial connection to `J df`: the term `g⁻¹ dg`. -/
theorem carries_trivial_cos_add_sin_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {J : 𝔸} (hJ : J * J = -1) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (g : GaugeTransformation I M G)
    (hg : ∀ x : M, g x = Real.cos (f x) • (1 : 𝔸) + Real.sin (f x) • J)
    (A : Connection I M G)
    (hA : ∀ (x : M) (v : TangentSpace I x), A x ![v] = mvfderiv I f x v • J) :
    g.Carries (Connection.trivial I M G) A := by
  intro x v
  have hcs : Real.cos (f x) * Real.cos (f x) + Real.sin (f x) * Real.sin (f x) = 1 := by
    have := Real.cos_sq_add_sin_sq (f x)
    nlinarith [this]
  have hinv : Ring.inverse (g x) = Real.cos (f x) • (1 : 𝔸) - Real.sin (f x) • J := by
    have h1 : (Real.cos (f x) • (1 : 𝔸) + Real.sin (f x) • J) *
        (Real.cos (f x) • (1 : 𝔸) - Real.sin (f x) • J) = 1 := by
      have key : (Real.cos (f x) • (1 : 𝔸) + Real.sin (f x) • J) *
          (Real.cos (f x) • (1 : 𝔸) - Real.sin (f x) • J) =
          (Real.cos (f x) * Real.cos (f x) + Real.sin (f x) * Real.sin (f x)) • (1 : 𝔸) := by
        simp only [add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hJ]
        module
      rw [key, hcs, one_smul]
    have h2 : (Real.cos (f x) • (1 : 𝔸) - Real.sin (f x) • J) *
        (Real.cos (f x) • (1 : 𝔸) + Real.sin (f x) • J) = 1 := by
      have key : (Real.cos (f x) • (1 : 𝔸) - Real.sin (f x) • J) *
          (Real.cos (f x) • (1 : 𝔸) + Real.sin (f x) • J) =
          (Real.cos (f x) * Real.cos (f x) + Real.sin (f x) * Real.sin (f x)) • (1 : 𝔸) := by
        simp only [sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hJ]
        module
      rw [key, hcs, one_smul]
    rw [hg x]
    exact Ring.inverse_unit (⟨_, _, h1, h2⟩ : 𝔸ˣ)
  have hderiv : HasDerivAt (fun s : ℝ => Real.cos s • (1 : 𝔸) + Real.sin s • J)
      (-Real.sin (f x) • (1 : 𝔸) + Real.cos (f x) • J) (f x) :=
    ((Real.hasDerivAt_cos (f x)).smul_const (1 : 𝔸)).add
      ((Real.hasDerivAt_sin (f x)).smul_const J)
  have hmf : NormedSpace.fromTangentSpace (g x) (mfderiv I 𝓘(ℝ, 𝔸) g x v) =
      mvfderiv I f x v • (-Real.sin (f x) • (1 : 𝔸) + Real.cos (f x) • J) := by
    have hcomp := hderiv.hasFDerivAt.hasMFDerivAt.comp x
      ((hf x).mdifferentiableAt (by simp)).hasMFDerivAt
    have hfun : g.toFun = (fun s : ℝ => Real.cos s • (1 : 𝔸) + Real.sin s • J) ∘ f :=
      funext hg
    change NormedSpace.fromTangentSpace (g.toFun x) (mfderiv I 𝓘(ℝ, 𝔸) g.toFun x v) = _
    rw [hfun, hcomp.mfderiv]
    rfl
  have h0 : Connection.trivial I M G x ![v] = 0 := rfl
  rw [hmf, hinv, h0, mul_zero, zero_mul, zero_add]
  refine (hA x v).trans ?_
  generalize mvfderiv I f x v = c
  have key : (Real.cos (f x) • (1 : 𝔸) - Real.sin (f x) • J) *
      (c • (-Real.sin (f x) • (1 : 𝔸) + Real.cos (f x) • J)) =
      (c * (Real.cos (f x) * Real.cos (f x) + Real.sin (f x) * Real.sin (f x))) • J := by
    simp only [sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hJ, smul_add]
    module
  rw [key, hcs, mul_one]

/-- On the line, for `J` with `J * J = -1`, the gauge transformation `t ↦ cos t + sin t J` (the
one-parameter group of `J`) carries the trivial connection to `J dt`: the term `g⁻¹ dg`. -/
theorem carries_trivial_cos_add_sin {J : 𝔸} (hJ : J * J = -1)
    (g : GaugeTransformation 𝓘(ℝ, ℝ) ℝ G)
    (hg : ∀ t : ℝ, g t = Real.cos t • (1 : 𝔸) + Real.sin t • J)
    (A : Connection 𝓘(ℝ, ℝ) ℝ G) (hA : ∀ t v : ℝ, A t ![v] = v • J) :
    g.Carries (Connection.trivial 𝓘(ℝ, ℝ) ℝ G) A :=
  carries_trivial_cos_add_sin_comp hJ contMDiff_id g hg A fun t v => by
    rw [hA t v]
    simp only [mvfderiv, id_eq, mfderiv_id, ContinuousLinearMap.comp_id]
    rfl

/-- On the plane, for `P`, `Q` with `P P = 0`, `Q Q = 0` and `Q P = 0`, the gauge transformation
`(x, y) ↦ (1 + x P) (1 + y Q)` carries the trivial connection to `(P + y P Q) dx + Q dy`: the
term `g⁻¹ dg`, with the inverse on the left. -/
theorem carries_trivial_heisenberg {P Q : 𝔸} (hPP : P * P = 0) (hQQ : Q * Q = 0)
    (hQP : Q * P = 0) (g : GaugeTransformation 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) G)
    (hg : ∀ p : ℝ × ℝ, g p = (1 + p.1 • P) * (1 + p.2 • Q))
    (A : Connection 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) G)
    (hA : ∀ p v : ℝ × ℝ, A p ![v] = v.1 • (P + p.2 • (P * Q)) + v.2 • Q) :
    g.Carries (Connection.trivial 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) G) A := by
  intro p (v : ℝ × ℝ)
  have hfun : g.toFun = fun p : ℝ × ℝ => (1 + p.1 • P) * (1 + p.2 • Q) := funext hg
  have hPP' : ∀ X : 𝔸, P * (P * X) = 0 := fun X => by rw [← mul_assoc, hPP, zero_mul]
  have hQP' : ∀ X : 𝔸, Q * (P * X) = 0 := fun X => by rw [← mul_assoc, hQP, zero_mul]
  have hinv : Ring.inverse (g p) = (1 - p.2 • Q) * (1 - p.1 • P) := by
    have h1 : (1 + p.1 • P) * (1 + p.2 • Q) * ((1 - p.2 • Q) * (1 - p.1 • P)) = 1 := by
      simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul,
        mul_one, mul_assoc, hPP, hQQ, hQP, mul_zero, smul_zero, sub_zero, add_zero]
      module
    have h2 : (1 - p.2 • Q) * (1 - p.1 • P) * ((1 + p.1 • P) * (1 + p.2 • Q)) = 1 := by
      simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul,
        mul_one, hPP, hQQ, hQP, hPP', hQP', smul_zero, sub_zero]
      module
    rw [hg p]
    exact Ring.inverse_unit (⟨_, _, h1, h2⟩ : 𝔸ˣ)
  have hderiv : HasFDerivAt g.toFun
      ((1 + p.1 • P) • (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight Q +
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight P).smulRight (1 + p.2 • Q)) p := by
    rw [hfun]
    have ha : HasFDerivAt (fun q : ℝ × ℝ => (1 : 𝔸) + q.1 • P)
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight P) p :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight P).hasFDerivAt.const_add 1
    have hb : HasFDerivAt (fun q : ℝ × ℝ => (1 : 𝔸) + q.2 • Q)
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight Q) p :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight Q).hasFDerivAt.const_add 1
    exact ha.mul' hb
  have hmf : NormedSpace.fromTangentSpace (g p) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, 𝔸) g p v) =
      (1 + p.1 • P) * (v.2 • Q) + (v.1 • P) * (1 + p.2 • Q) := by
    change mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, 𝔸) g.toFun p v = _
    rw [mfderiv_eq_fderiv, hderiv.fderiv]
    rfl
  have h0 : Connection.trivial 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) G p ![v] = 0 := rfl
  rw [hmf, hinv, h0, mul_zero, zero_mul, zero_add]
  refine (hA p v).trans ?_
  simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul,
    mul_one, hPP, hQQ, hQP, hPP', hQP', smul_zero, sub_zero, smul_add]
  module

end Examples

/-- The diagonal matrix `J` of entries `i`, `-i` has square `-1`. -/
theorem diag_mul_diag : (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) *
    !![Complex.I, 0; 0, -Complex.I] = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The matrices `cos t + sin t J`, with `J` the diagonal matrix of entries `i`, `-i`, lie in
`SU(2)`. -/
theorem cos_add_sin_diag_mem_specialUnitaryGroup (t : ℝ) :
    Real.cos t • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      Real.sin t • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) ∈
      specialUnitaryGroup (Fin 2) ℂ := by
  have hJstar : star (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) =
      -!![Complex.I, 0; 0, -Complex.I] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply]
  have hcs : Real.cos t * Real.cos t + Real.sin t * Real.sin t = 1 := by
    have := Real.cos_sq_add_sin_sq t
    nlinarith [this]
  rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
  constructor
  · rw [star_add, star_smul, star_smul, star_one, hJstar, star_trivial, star_trivial]
    have key : (Real.cos t • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        Real.sin t • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ)) *
        (Real.cos t • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
          Real.sin t • -(!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ)) =
        (Real.cos t * Real.cos t + Real.sin t * Real.sin t) •
          (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, mul_neg,
        diag_mul_diag]
      module
    rw [key, hcs, one_smul]
  · rw [Matrix.det_fin_two]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Complex.real_smul, ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne,
      one_ne_zero, mul_zero, add_zero, mul_one, sub_zero]
    have hc : ((Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I) *
        ((Real.cos t : ℂ) + (Real.sin t : ℂ) * -Complex.I) =
        (Real.cos t : ℂ) * (Real.cos t : ℂ) + (Real.sin t : ℂ) * (Real.sin t : ℂ) := by
      linear_combination (-(Real.sin t : ℂ) * (Real.sin t : ℂ)) * Complex.I_mul_I
    rw [hc, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, hcs,
      Complex.ofReal_one]

/-- On any manifold, for a smooth real function `f`, the `SU(2)`-connection `J df` is gauge
equivalent to the trivial connection, through the gauge transformation `cos f + sin f J`; here
`J` is the diagonal matrix of entries `i`, `-i`. -/
theorem gaugeEquivalent_trivial_of_mvfderiv_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (A : Connection I M (specialUnitaryGroup (Fin 2) ℂ))
    (hA : ∀ (x : M) (v : TangentSpace I x), A x ![v] =
      mvfderiv I f x v • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ)) :
    GaugeEquivalent (Connection.trivial I M (specialUnitaryGroup (Fin 2) ℂ)) A := by
  obtain ⟨g, hg⟩ := exists_gaugeTransformation_of_group (I := I)
    (G := specialUnitaryGroup (Fin 2) ℂ)
    (fun _ ha => isUnit_and_inverse_mem_specialUnitaryGroup ha)
    (((Real.contDiff_cos.smul contDiff_const).add
      (Real.contDiff_sin.smul contDiff_const)).comp_contMDiff hf :
      ContMDiff I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ∞ fun x =>
        Real.cos (f x) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
          Real.sin (f x) • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ))
    fun x => cos_add_sin_diag_mem_specialUnitaryGroup (f x)
  exact ⟨g, carries_trivial_cos_add_sin_comp diag_mul_diag hf g hg A hA⟩

/-- For `SU(2)` on the line: the gauge transformation `t ↦ cos t + sin t J`, with `J` the diagonal
matrix of entries `i`, `-i`, carries the trivial connection to `J dt`, so these two connections
are gauge equivalent. -/
theorem exists_gaugeEquivalent_trivial_specialUnitaryGroup :
    ∃ A : Connection 𝓘(ℝ, ℝ) ℝ (specialUnitaryGroup (Fin 2) ℂ),
      (∀ t v : ℝ, A t ![v] = v • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ)) ∧
        GaugeEquivalent (Connection.trivial 𝓘(ℝ, ℝ) ℝ (specialUnitaryGroup (Fin 2) ℂ)) A := by
  obtain ⟨A, hA⟩ := ConnectionSanity.exists_connection_line (G := specialUnitaryGroup (Fin 2) ℂ)
    ConnectionSanity.diag_mem_lieAlgebra
  obtain ⟨g, hg⟩ := exists_gaugeTransformation_of_group (I := 𝓘(ℝ, ℝ))
    (G := specialUnitaryGroup (Fin 2) ℂ)
    (fun _ ha => isUnit_and_inverse_mem_specialUnitaryGroup ha)
    (((Real.contDiff_cos.smul contDiff_const).add
      (Real.contDiff_sin.smul contDiff_const)).contMDiff :
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ∞ fun t : ℝ =>
        Real.cos t • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
          Real.sin t • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ))
    cos_add_sin_diag_mem_specialUnitaryGroup
  exact ⟨A, hA, g, carries_trivial_cos_add_sin diag_mul_diag g hg A hA⟩

/-- For `SU(2)` on the line: the constant gauge transformation with value the diagonal matrix `a`
of entries `(3 + 4i)/5`, `(3 - 4i)/5` carries `K dt`, with `K` the rotation matrix of entries
`1`, `-1`, to `a⁻¹ K a dt`, whose matrix has the entries `(-7 - 24i)/25` and `(7 - 24i)/25` off
the diagonal: the conjugation term of the action, with the inverse on the left. -/
theorem exists_carries_conj_specialUnitaryGroup :
    ∃ (g : GaugeTransformation 𝓘(ℝ, ℝ) ℝ (specialUnitaryGroup (Fin 2) ℂ))
      (A A' : Connection 𝓘(ℝ, ℝ) ℝ (specialUnitaryGroup (Fin 2) ℂ)),
      (∀ t : ℝ, g t = !![(3 + 4 * Complex.I) / 5, 0; 0, (3 - 4 * Complex.I) / 5]) ∧
      (∀ t v : ℝ, A t ![v] = v • (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ)) ∧
      (∀ t v : ℝ, A' t ![v] =
        v • (!![0, (-7 - 24 * Complex.I) / 25; (7 - 24 * Complex.I) / 25, 0] :
          Matrix (Fin 2) (Fin 2) ℂ)) ∧
      g.Carries A A' := by
  have ha : (!![(3 + 4 * Complex.I) / 5, 0; 0, (3 - 4 * Complex.I) / 5] :
      Matrix (Fin 2) (Fin 2) ℂ) ∈ specialUnitaryGroup (Fin 2) ℂ := by
    rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Complex.ext_iff,
          map_ofNat] <;> norm_num
    · rw [Matrix.det_fin_two]
      simp [Complex.ext_iff]
      norm_num
  have hinv : Ring.inverse (!![(3 + 4 * Complex.I) / 5, 0; 0, (3 - 4 * Complex.I) / 5] :
      Matrix (Fin 2) (Fin 2) ℂ) =
      !![(3 - 4 * Complex.I) / 5, 0; 0, (3 + 4 * Complex.I) / 5] := by
    have h1 : (!![(3 + 4 * Complex.I) / 5, 0; 0, (3 - 4 * Complex.I) / 5] :
        Matrix (Fin 2) (Fin 2) ℂ) *
        !![(3 - 4 * Complex.I) / 5, 0; 0, (3 + 4 * Complex.I) / 5] = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff] <;> norm_num
    have h2 : (!![(3 - 4 * Complex.I) / 5, 0; 0, (3 + 4 * Complex.I) / 5] :
        Matrix (Fin 2) (Fin 2) ℂ) *
        !![(3 + 4 * Complex.I) / 5, 0; 0, (3 - 4 * Complex.I) / 5] = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff] <;> norm_num
    exact Ring.inverse_unit (⟨_, _, h1, h2⟩ : (Matrix (Fin 2) (Fin 2) ℂ)ˣ)
  have hconj : (!![(3 - 4 * Complex.I) / 5, 0; 0, (3 + 4 * Complex.I) / 5] :
      Matrix (Fin 2) (Fin 2) ℂ) * !![0, 1; -1, 0] *
      !![(3 + 4 * Complex.I) / 5, 0; 0, (3 - 4 * Complex.I) / 5] =
      !![0, (-7 - 24 * Complex.I) / 25; (7 - 24 * Complex.I) / 25, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff] <;> norm_num
  have hK : (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ) ∈
      lieAlgebra (specialUnitaryGroup (Fin 2) ℂ) := by
    rw [mem_lieAlgebra_specialUnitaryGroup_iff]
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;> simp
    · simp [Matrix.trace_fin_two]
  have hK' : (!![0, (-7 - 24 * Complex.I) / 25; (7 - 24 * Complex.I) / 25, 0] :
      Matrix (Fin 2) (Fin 2) ℂ) ∈ lieAlgebra (specialUnitaryGroup (Fin 2) ℂ) := by
    rw [mem_lieAlgebra_specialUnitaryGroup_iff]
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Complex.ext_iff] <;> norm_num
    · simp [Matrix.trace_fin_two]
  obtain ⟨g, hg⟩ := exists_gaugeTransformation_const (I := 𝓘(ℝ, ℝ)) (M := ℝ) ha
    (isUnit_and_inverse_mem_specialUnitaryGroup ha).1
    (isUnit_and_inverse_mem_specialUnitaryGroup ha).2
  obtain ⟨A, hA⟩ := ConnectionSanity.exists_connection_line
    (G := specialUnitaryGroup (Fin 2) ℂ) hK
  obtain ⟨A', hA'⟩ := ConnectionSanity.exists_connection_line
    (G := specialUnitaryGroup (Fin 2) ℂ) hK'
  refine ⟨g, A, A', hg, hA, hA', (carries_const_iff g hg A A').2 ?_⟩
  intro t (v : ℝ)
  rw [hA' t v, hA t v, hinv, Matrix.mul_smul, Matrix.smul_mul, hconj]

/-- If `P * P = 0` then `1 + x P` is invertible, with inverse `1 - x P`. -/
theorem isUnit_one_add_smul {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {P : 𝔸}
    (hPP : P * P = 0) (x : ℝ) : IsUnit (1 + x • P) := by
  have h0 : x • P * x • P = 0 := by
    rw [smul_mul_smul_comm, hPP, smul_zero]
  have h1 : (1 + x • P) * (1 - x • P) = 1 := by
    rw [add_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, h0]
    abel
  have h2 : (1 - x • P) * (1 + x • P) = 1 := by
    rw [sub_mul, mul_add, mul_add, one_mul, mul_one, one_mul, h0]
    abel
  exact ⟨⟨1 + x • P, 1 - x • P, h1, h2⟩, rfl⟩

/-- The Heisenberg example: with `P`, `Q` the elementary `3 × 3` matrices at the places `(0, 1)`
and `(1, 2)`, the gauge transformation `(x, y) ↦ (1 + x P) (1 + y Q)` carries the trivial
connection on the plane to `(P + y P Q) dx + Q dy`, so these two connections are gauge
equivalent. -/
theorem exists_gaugeEquivalent_trivial_heisenberg :
    ∃ A : Connection 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) (⊤ : Submonoid (Matrix (Fin 3) (Fin 3) ℝ)),
      (∀ p v : ℝ × ℝ, A p ![v] = v.1 • (Matrix.single 0 1 1 + p.2 • Matrix.single 0 2 1) +
        v.2 • Matrix.single 1 2 1) ∧
        GaugeEquivalent (Connection.trivial 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)
          (⊤ : Submonoid (Matrix (Fin 3) (Fin 3) ℝ))) A := by
  have hPQ : (Matrix.single 0 1 1 : Matrix (Fin 3) (Fin 3) ℝ) * Matrix.single 1 2 1 =
      Matrix.single 0 2 1 := by simp
  have hPP : (Matrix.single 0 1 1 : Matrix (Fin 3) (Fin 3) ℝ) * Matrix.single 0 1 1 = 0 :=
    Matrix.single_mul_single_of_ne _ _ _ _ (by decide) _
  have hQP : (Matrix.single 1 2 1 : Matrix (Fin 3) (Fin 3) ℝ) * Matrix.single 0 1 1 = 0 :=
    Matrix.single_mul_single_of_ne _ _ _ _ (by decide) _
  have hQQ : (Matrix.single 1 2 1 : Matrix (Fin 3) (Fin 3) ℝ) * Matrix.single 1 2 1 = 0 :=
    Matrix.single_mul_single_of_ne _ _ _ _ (by decide) _
  have hA0 : ∀ p v : ℝ × ℝ,
      v.1 • ((Matrix.single 0 1 1 : Matrix (Fin 3) (Fin 3) ℝ) + p.2 • Matrix.single 0 2 1) +
        v.2 • Matrix.single 1 2 1 =
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
          (Matrix.single 0 1 1 : Matrix (Fin 3) (Fin 3) ℝ) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
          (Matrix.single 1 2 1 : Matrix (Fin 3) (Fin 3) ℝ)) v +
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
          (Matrix.single 0 2 1 : Matrix (Fin 3) (Fin 3) ℝ))) p v := fun p v => by
    simp only [_root_.add_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', FunLike.coe_smul,
      Pi.smul_apply, smul_add, smul_smul]
    rw [mul_comm v.1 p.2]
    abel
  let A : Connection 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) (⊤ : Submonoid (Matrix (Fin 3) (Fin 3) ℝ)) :=
    ⟨fun p => ContinuousAlternatingMap.ofSubsingleton ℝ (ℝ × ℝ) (Matrix (Fin 3) (Fin 3) ℝ)
      (0 : Fin 1) ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
          (Matrix.single 0 1 1 : Matrix (Fin 3) (Fin 3) ℝ) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
          (Matrix.single 1 2 1 : Matrix (Fin 3) (Fin 3) ℝ) +
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
            (Matrix.single 0 2 1 : Matrix (Fin 3) (Fin 3) ℝ))) p),
      (Manifold.isSmoothForm_self_iff _).2
        (ContinuousAlternatingMap.contDiff_ofSubsingleton_add_apply _ _),
      fun _ _ _ => Submonoid.mem_top _⟩
  have hA : ∀ p v : ℝ × ℝ, A p ![v] =
      v.1 • ((Matrix.single 0 1 1 : Matrix (Fin 3) (Fin 3) ℝ) + p.2 • Matrix.single 0 2 1) +
        v.2 • Matrix.single 1 2 1 := fun p v => (hA0 p v).symm
  let g : GaugeTransformation 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) (⊤ : Submonoid (Matrix (Fin 3) (Fin 3) ℝ)) :=
    ⟨fun p => (1 + p.1 • (Matrix.single 0 1 1 : Matrix (Fin 3) (Fin 3) ℝ)) *
      (1 + p.2 • (Matrix.single 1 2 1 : Matrix (Fin 3) (Fin 3) ℝ)),
      ((contDiff_const.add (contDiff_fst.smul contDiff_const)).mul
        (contDiff_const.add (contDiff_snd.smul contDiff_const))).contMDiff,
      fun _ => Submonoid.mem_top _,
      fun p => (isUnit_one_add_smul hPP p.1).mul (isUnit_one_add_smul hQQ p.2),
      fun _ => Submonoid.mem_top _⟩
  refine ⟨A, hA, g, carries_trivial_heisenberg hPP hQQ hQP g (fun _ => rfl) A ?_⟩
  rw [hPQ]
  exact hA

/-! ### Connections that are not gauge equivalent -/

/-- For the group of positive real numbers, the connection `x dy` on the plane is not gauge
equivalent to the trivial connection: a gauge transformation `g` carrying the trivial connection
to it would satisfy `dg = x g dy`, so `g` would be constant along every horizontal line and along
the vertical line `x = 0`, but strictly increasing along the vertical line `x = 1`. -/
theorem exists_connection_not_gaugeEquivalent_trivial :
    ∃ A : Connection 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) (Submonoid.pos ℝ),
      (∀ p v : ℝ × ℝ, A p ![v] = p.1 * v.2) ∧
        ¬ GaugeEquivalent (Connection.trivial 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) (Submonoid.pos ℝ)) A := by
  let A : Connection 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) (Submonoid.pos ℝ) :=
    ⟨fun p => ContinuousAlternatingMap.ofSubsingleton ℝ (ℝ × ℝ) ℝ (0 : Fin 1)
      (0 + ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ)) p),
      (Manifold.isSmoothForm_self_iff _).2
        (ContinuousAlternatingMap.contDiff_ofSubsingleton_add_apply _ _),
      fun _ _ s => by
        rw [Submonoid.mem_pos, ← Real.exp_eq_exp_ℝ]
        exact Real.exp_pos _⟩
  have hA : ∀ p v : ℝ × ℝ, A p ![v] = p.1 * v.2 := fun p v => by
    change (0 + ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ)) p) v =
      p.1 * v.2
    simp
  refine ⟨A, hA, ?_⟩
  rintro ⟨g, hg⟩
  have hpos : ∀ p : ℝ × ℝ, 0 < g p := fun p => g.mem' p
  have hdiff : Differentiable ℝ g.toFun :=
    (contMDiff_iff_contDiff.1 g.smooth').differentiable (by simp)
  -- the derivative of `g`
  have hD : ∀ p v : ℝ × ℝ, fderiv ℝ g.toFun p v = g p * (p.1 * v.2) := by
    intro p v
    have h := hg p v
    have h0 : Connection.trivial 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) (Submonoid.pos ℝ) p ![v] = 0 := rfl
    have hmf : NormedSpace.fromTangentSpace (g p) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) g p v) =
        fderiv ℝ g.toFun p v := by
      change mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) g.toFun p v = _
      rw [mfderiv_eq_fderiv]
      rfl
    rw [h0, hmf, mul_zero, zero_mul, zero_add, Ring.inverse_eq_inv'] at h
    have h' : p.1 * v.2 = (g p)⁻¹ * fderiv ℝ g.toFun p v := (hA p v).symm.trans h
    rw [h']
    field_simp [(hpos p).ne']
  -- along horizontal lines `g` is constant
  have hhor : ∀ y : ℝ, g (1, y) = g (0, y) := by
    intro y
    have hd : ∀ x : ℝ, HasDerivAt (fun x : ℝ => g.toFun (x, y)) 0 x := by
      intro x
      have h := (hdiff (x, y)).hasFDerivAt.comp_hasDerivAt x
        (HasDerivAt.prodMk (hasDerivAt_id x) (hasDerivAt_const x y))
      have h2 : fderiv ℝ g.toFun (x, y) ((1 : ℝ), (0 : ℝ)) = 0 := by
        rw [hD]
        simp
      rw [h2] at h
      exact h
    exact is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt) (fun x => (hd x).deriv) 1 0
  -- along the vertical line `x = 0` as well
  have hver0 : g (0, 1) = g (0, 0) := by
    have hd : ∀ y : ℝ, HasDerivAt (fun y : ℝ => g.toFun (0, y)) 0 y := by
      intro y
      have h := (hdiff (0, y)).hasFDerivAt.comp_hasDerivAt y
        (HasDerivAt.prodMk (hasDerivAt_const y (0 : ℝ)) (hasDerivAt_id y))
      have h2 : fderiv ℝ g.toFun (0, y) ((0 : ℝ), (1 : ℝ)) = 0 := by
        rw [hD]
        simp
      rw [h2] at h
      exact h
    exact is_const_of_deriv_eq_zero (fun y => (hd y).differentiableAt) (fun y => (hd y).deriv) 1 0
  -- along the vertical line `x = 1` it is strictly increasing
  have hver1 : g (1, 0) < g (1, 1) := by
    have hd : ∀ y : ℝ, HasDerivAt (fun y : ℝ => g.toFun (1, y)) (g (1, y)) y := by
      intro y
      have h := (hdiff (1, y)).hasFDerivAt.comp_hasDerivAt y
        (HasDerivAt.prodMk (hasDerivAt_const y (1 : ℝ)) (hasDerivAt_id y))
      have h2 : fderiv ℝ g.toFun (1, y) ((0 : ℝ), (1 : ℝ)) = g (1, y) := by
        rw [hD]
        simp
      rw [h2] at h
      exact h
    have hmono : StrictMono fun y : ℝ => g.toFun (1, y) :=
      strictMono_of_deriv_pos fun y => by
        rw [(hd y).deriv]
        exact hpos (1, y)
    exact hmono zero_lt_one
  have h1 : g (1, 1) = g (1, 0) := by
    rw [hhor 1, hver0, ← hhor 0]
  exact absurd hver1 (by rw [h1]; exact lt_irrefl _)

/-! ### Gauge equivalence is an equivalence relation -/

section Equivalence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}

omit [NormedAlgebra ℝ 𝔸] in
/-- The inverse of a product of two invertible elements is the product of the inverses in the
opposite order. -/
theorem inverse_mul_of_isUnit {a b : 𝔸} (ha : IsUnit a) (hb : IsUnit b) :
    Ring.inverse (a * b) = Ring.inverse b * Ring.inverse a := by
  obtain ⟨u, rfl⟩ := ha
  obtain ⟨w, rfl⟩ := hb
  rw [← Units.val_mul, Ring.inverse_unit, Ring.inverse_unit, Ring.inverse_unit,
    _root_.mul_inv_rev, Units.val_mul]

/-- The pointwise product of two gauge transformations is a gauge transformation. -/
theorem exists_gaugeTransformation_mul (g k : GaugeTransformation I M G) :
    ∃ gk : GaugeTransformation I M G, ∀ x : M, gk x = g x * k x :=
  ⟨⟨fun x => g x * k x, contDiff_mul.comp_contMDiff (g.smooth'.prodMk_space k.smooth'),
    fun x => G.mul_mem (g.mem' x) (k.mem' x), fun x => (g.isUnit' x).mul (k.isUnit' x),
    fun x => by
      rw [inverse_mul_of_isUnit (g.isUnit' x) (k.isUnit' x)]
      exact G.mul_mem (k.inverse_mem' x) (g.inverse_mem' x)⟩, fun _ => rfl⟩

/-- The pointwise inverse of a gauge transformation is a gauge transformation. -/
theorem exists_gaugeTransformation_inverse [CompleteSpace 𝔸] (g : GaugeTransformation I M G) :
    ∃ k : GaugeTransformation I M G, ∀ x : M, k x = Ring.inverse (g x) := by
  refine ⟨⟨fun x => Ring.inverse (g x), fun x => ?_, fun x => g.inverse_mem' x,
    fun x => (g.isUnit' x).ringInverse, fun x => ?_⟩, fun _ => rfl⟩
  · obtain ⟨u, hu⟩ := g.isUnit' x
    have h1 : ContDiffAt ℝ ∞ Ring.inverse (g.toFun x) := by
      rw [← hu]
      exact contDiffAt_ringInverse ℝ u
    exact h1.comp_contMDiffAt (g.smooth' x)
  · obtain ⟨u, hu⟩ := g.isUnit' x
    have h1 : Ring.inverse (Ring.inverse (g.toFun x)) = g.toFun x := by
      rw [← hu, Ring.inverse_unit, Ring.inverse_unit, inv_inv]
    change Ring.inverse (Ring.inverse (g.toFun x)) ∈ G
    rw [h1]
    exact g.mem' x

/-- The gauge transformations act on the right: if `g` carries `A` to `A'` and `k` carries `A'`
to `A''`, then the pointwise product `g k` carries `A` to `A''`. -/
theorem carries_mul {A A' A'' : Connection I M G}
    {g k gk : GaugeTransformation I M G} (hgk : ∀ x : M, gk x = g x * k x)
    (hg : g.Carries A A') (hk : k.Carries A' A'') : gk.Carries A A'' := by
  intro x v
  have hfun : gk.toFun = g.toFun * k.toFun := funext hgk
  have hd : NormedSpace.fromTangentSpace (gk x) (mfderiv I 𝓘(ℝ, 𝔸) gk x v) =
      g x * NormedSpace.fromTangentSpace (k x) (mfderiv I 𝓘(ℝ, 𝔸) k x v) +
        NormedSpace.fromTangentSpace (g x) (mfderiv I 𝓘(ℝ, 𝔸) g x v) * k x := by
    have h1 := ((g.smooth' x).mdifferentiableAt (by simp)).hasMFDerivAt.mul'
      ((k.smooth' x).mdifferentiableAt (by simp)).hasMFDerivAt
    change NormedSpace.fromTangentSpace (gk.toFun x) (mfderiv I 𝓘(ℝ, 𝔸) gk.toFun x v) = _
    rw [hfun, h1.mfderiv]
    rfl
  obtain ⟨ua, hua⟩ := g.isUnit' x
  obtain ⟨ub, hub⟩ := k.isUnit' x
  have e1 := hg x v
  have e2 := hk x v
  rw [hd, e2, e1, hgk x]
  generalize NormedSpace.fromTangentSpace (k x) (mfderiv I 𝓘(ℝ, 𝔸) k x v) = dk
  generalize NormedSpace.fromTangentSpace (g x) (mfderiv I 𝓘(ℝ, 𝔸) g x v) = dg
  rw [← hua, ← hub, ← Units.val_mul, Ring.inverse_unit, Ring.inverse_unit, Ring.inverse_unit,
    _root_.mul_inv_rev, Units.val_mul, Units.val_mul]
  have hcancel : ∀ X : 𝔸, ((ub⁻¹ : 𝔸ˣ) : 𝔸) * ((ua⁻¹ : 𝔸ˣ) : 𝔸) * ((ua : 𝔸) * X) =
      ((ub⁻¹ : 𝔸ˣ) : 𝔸) * X := by
    intro X
    rw [mul_assoc, ← mul_assoc ((ua⁻¹ : 𝔸ˣ) : 𝔸), Units.inv_mul, one_mul]
  rw [mul_add (((ub⁻¹ : 𝔸ˣ) : 𝔸) * ((ua⁻¹ : 𝔸ˣ) : 𝔸)), hcancel]
  noncomm_ring

/-- If `g` carries `A` to `A'`, then the pointwise inverse of `g` carries `A'` back to `A`. -/
theorem carries_inverse [CompleteSpace 𝔸] {A A' : Connection I M G}
    {g k : GaugeTransformation I M G} (hk : ∀ x : M, k x = Ring.inverse (g x))
    (hg : g.Carries A A') : k.Carries A' A := by
  intro x v
  obtain ⟨u, hu⟩ := g.isUnit' x
  have hfun : k.toFun = Ring.inverse ∘ g.toFun := funext hk
  have hd : NormedSpace.fromTangentSpace (k x) (mfderiv I 𝓘(ℝ, 𝔸) k x v) =
      -(Ring.inverse (g x) * NormedSpace.fromTangentSpace (g x) (mfderiv I 𝓘(ℝ, 𝔸) g x v) *
        Ring.inverse (g x)) := by
    have h1 : HasMFDerivAt 𝓘(ℝ, 𝔸) 𝓘(ℝ, 𝔸) Ring.inverse (g.toFun x)
        (-ContinuousLinearMap.mulLeftRight ℝ 𝔸 ((u⁻¹ : 𝔸ˣ) : 𝔸) ((u⁻¹ : 𝔸ˣ) : 𝔸)) := by
      rw [← hu]
      exact (hasFDerivAt_ringInverse u).hasMFDerivAt
    have h2 := h1.comp x ((g.smooth' x).mdifferentiableAt (by simp)).hasMFDerivAt
    change NormedSpace.fromTangentSpace (k.toFun x) (mfderiv I 𝓘(ℝ, 𝔸) k.toFun x v) = _
    rw [hfun, h2.mfderiv]
    change -(((u⁻¹ : 𝔸ˣ) : 𝔸) * _ * ((u⁻¹ : 𝔸ˣ) : 𝔸)) = _
    rw [show Ring.inverse (g x) = ((u⁻¹ : 𝔸ˣ) : 𝔸) by
      rw [← Ring.inverse_unit u, hu]]
    rfl
  have e1 := hg x v
  rw [hd, e1, hk x]
  generalize NormedSpace.fromTangentSpace (g x) (mfderiv I 𝓘(ℝ, 𝔸) g x v) = dg
  have hinv : Ring.inverse (g x) = ((u⁻¹ : 𝔸ˣ) : 𝔸) := by
    rw [← Ring.inverse_unit u, hu]
  rw [hinv, Ring.inverse_unit, inv_inv]
  change A x ![v] = (u : 𝔸) * (((u⁻¹ : 𝔸ˣ) : 𝔸) * A x ![v] * g.toFun x +
    ((u⁻¹ : 𝔸ˣ) : 𝔸) * dg) * ((u⁻¹ : 𝔸ˣ) : 𝔸) +
    (u : 𝔸) * -(((u⁻¹ : 𝔸ˣ) : 𝔸) * dg * ((u⁻¹ : 𝔸ˣ) : 𝔸))
  rw [← hu]
  have hc1 : ∀ X : 𝔸, (u : 𝔸) * (((u⁻¹ : 𝔸ˣ) : 𝔸) * X) = X := fun X => by
    rw [← mul_assoc, Units.mul_inv, one_mul]
  have hc2 : ∀ X : 𝔸, X * (u : 𝔸) * ((u⁻¹ : 𝔸ˣ) : 𝔸) = X := fun X => by
    rw [mul_assoc, Units.mul_inv, mul_one]
  rw [mul_add, add_mul, mul_assoc ((u⁻¹ : 𝔸ˣ) : 𝔸) (A x ![v]), hc1, hc2, hc1, mul_neg,
    mul_assoc ((u⁻¹ : 𝔸ˣ) : 𝔸) dg, hc1]
  abel

/-- Gauge covariance of the covariant derivative `∇ σ = dσ + A σ` of a connection `A` on
`𝔸`-valued functions `σ`: if the gauge transformation `g` carries `A` to `A'`, then
`∇_A (g σ) = g ∇_{A'} σ`. -/
theorem mvfderiv_mul_add_mul_of_carries {A A' : Connection I M G}
    {g : GaugeTransformation I M G} (h : g.Carries A A') {σ : M → 𝔸} {x : M}
    (hσ : MDifferentiableAt I 𝓘(ℝ, 𝔸) σ x) (v : TangentSpace I x) :
    mvfderiv I (fun y => g y * σ y) x v + A x ![v] * (g x * σ x) =
      g x * (mvfderiv I σ x v + A' x ![v] * σ x) := by
  have hd : mvfderiv I (fun y => g y * σ y) x v =
      g x * mvfderiv I σ x v + mvfderiv I g x v * σ x := by
    have h1 := ((g.smooth' x).mdifferentiableAt (by simp)).hasMFDerivAt.mul' hσ.hasMFDerivAt
    change NormedSpace.fromTangentSpace _ (mfderiv I 𝓘(ℝ, 𝔸) (g.toFun * σ) x v) = _
    rw [h1.mfderiv]
    rfl
  obtain ⟨u, hu⟩ := g.isUnit' x
  have e1 : A' x ![v] = Ring.inverse (g x) * A x ![v] * g x +
      Ring.inverse (g x) * mvfderiv I g x v := h x v
  rw [hd, e1]
  generalize mvfderiv I g x v = dg
  generalize mvfderiv I σ x v = dσ
  rw [← hu, Ring.inverse_unit]
  have hcancel : ∀ X : 𝔸, (u : 𝔸) * (((u⁻¹ : 𝔸ˣ) : 𝔸) * X) = X := by
    intro X
    rw [← mul_assoc, Units.mul_inv, one_mul]
  have e2 : (u : 𝔸) * ((((u⁻¹ : 𝔸ˣ) : 𝔸) * A x ![v] * u + ((u⁻¹ : 𝔸ˣ) : 𝔸) * dg) * σ x) =
      A x ![v] * (u * σ x) + dg * σ x := by
    rw [add_mul, mul_add, mul_assoc ((u⁻¹ : 𝔸ˣ) : 𝔸), mul_assoc ((u⁻¹ : 𝔸ˣ) : 𝔸),
      mul_assoc ((u⁻¹ : 𝔸ˣ) : 𝔸), hcancel, hcancel, mul_assoc]
  rw [mul_add, e2]
  abel

/-- Gauge equivalence is transitive. -/
theorem gaugeEquivalent_trans {A A' A'' : Connection I M G}
    (h : GaugeEquivalent A A') (h' : GaugeEquivalent A' A'') : GaugeEquivalent A A'' := by
  obtain ⟨g, hg⟩ := h
  obtain ⟨k, hk⟩ := h'
  obtain ⟨gk, hgk⟩ := exists_gaugeTransformation_mul g k
  exact ⟨gk, carries_mul hgk hg hk⟩

/-- Gauge equivalence is symmetric. -/
theorem gaugeEquivalent_symm [CompleteSpace 𝔸] {A A' : Connection I M G}
    (h : GaugeEquivalent A A') : GaugeEquivalent A' A := by
  obtain ⟨g, hg⟩ := h
  obtain ⟨k, hk⟩ := exists_gaugeTransformation_inverse g
  exact ⟨k, carries_inverse hk hg⟩

/-- Gauge equivalence of connections is an equivalence relation, for every `G`: it is the orbit
relation of the group of gauge transformations. -/
theorem equivalence_gaugeEquivalent [CompleteSpace 𝔸] :
    Equivalence (fun A A' : Connection I M G => GaugeEquivalent A A') :=
  ⟨fun A => gaugeEquivalent_refl A, fun h => gaugeEquivalent_symm h,
    fun h h' => gaugeEquivalent_trans h h'⟩

/-- For `SU(n)`, gauge equivalence of connections is an equivalence relation. -/
theorem equivalence_gaugeEquivalent_specialUnitaryGroup {n : ℕ} :
    Equivalence (fun A A' : Connection I M (specialUnitaryGroup (Fin n) ℂ) =>
      GaugeEquivalent A A') :=
  equivalence_gaugeEquivalent

end Equivalence

/-! ### The curvature under gauge transformations -/

section Curvature

open Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}

/-- The transformation law of the curvature on a vector space: if `γ a' = a γ + dγ` near `x`
within `s`, then `γ (da' + a' ∧ a') = (da + a ∧ a) γ` at `x`. -/
theorem mul_curvature_eq_of_eventually {a a' : E → E [⋀^Fin 1]→L[ℝ] 𝔸} {γ : E → 𝔸}
    {s : Set E} {x : E} (hs : UniqueDiffOn ℝ s) (hx : x ∈ s) (hx' : x ∈ closure (interior s))
    (ha : DifferentiableWithinAt ℝ a s x) (ha' : DifferentiableWithinAt ℝ a' s x)
    (hγ : ContDiffWithinAt ℝ 2 γ s x)
    (h : ∀ᶠ z in 𝓝[s] x, ∀ w : E, γ z * a' z ![w] = a z ![w] * γ z + fderivWithin ℝ γ s z w)
    (u v : E) :
    γ x * (extDerivWithin a' s x ![u, v] + (a' x ![u] * a' x ![v] - a' x ![v] * a' x ![u])) =
      (extDerivWithin a s x ![u, v] + (a x ![u] * a x ![v] - a x ![v] * a x ![u])) * γ x := by
  have hsx : UniqueDiffWithinAt ℝ s x := hs x hx
  have hγd : DifferentiableWithinAt ℝ γ s x := hγ.differentiableWithinAt (by norm_num)
  have hγ2 : DifferentiableWithinAt ℝ (fderivWithin ℝ γ s) s x :=
    (hγ.fderivWithin_right hs (by norm_num) hx).differentiableWithinAt one_ne_zero
  have hsymm : fderivWithin ℝ (fderivWithin ℝ γ s) s x u v =
      fderivWithin ℝ (fderivWithin ℝ γ s) s x v u :=
    hγ.isSymmSndFDerivWithinAt (by simp) hs hx' hx u v
  -- the relation at `x`
  have h0 : ∀ w : E, γ x * a' x ![w] = a x ![w] * γ x + fderivWithin ℝ γ s x w :=
    h.self_of_nhdsWithin hx
  -- derivatives of both sides of the relation, for a fixed vector `w`
  have key : ∀ w t : E, γ x * fderivWithin ℝ a' s x t ![w] + fderivWithin ℝ γ s x t * a' x ![w] =
      a x ![w] * fderivWithin ℝ γ s x t + fderivWithin ℝ a s x t ![w] * γ x +
        fderivWithin ℝ (fderivWithin ℝ γ s) s x t w := by
    intro w t
    have e1 := hγd.hasFDerivWithinAt.mul'
      (ha'.hasFDerivWithinAt.continuousAlternatingMap_apply_const ![w])
    have e2 := ((ha.hasFDerivWithinAt.continuousAlternatingMap_apply_const ![w]).mul'
      hγd.hasFDerivWithinAt).add
        (hγ2.hasFDerivWithinAt.clm_apply (hasFDerivWithinAt_const w x s))
    have e3 : (fun z => γ z * a' z ![w]) =ᶠ[𝓝[s] x]
        fun z => a z ![w] * γ z + fderivWithin ℝ γ s z w := h.mono fun z hz => hz w
    have e4 := hsx.eq e1 (e2.congr_of_eventuallyEq e3 (h0 w))
    have e5 := congrArg (fun L : E →L[ℝ] 𝔸 => L t) e4
    simpa using e5
  have hd : ∀ b : E → E [⋀^Fin 1]→L[ℝ] 𝔸, DifferentiableWithinAt ℝ b s x →
      extDerivWithin b s x ![u, v] = fderivWithin ℝ b s x u ![v] - fderivWithin ℝ b s x v ![u] := by
    intro b hb
    have h0 : Fin.removeNth (0 : Fin 2) ![u, v] = ![v] := by
      funext j
      fin_cases j
      rfl
    have h1 : Fin.removeNth (1 : Fin 2) ![u, v] = ![u] := by
      funext j
      fin_cases j
      rfl
    rw [extDerivWithin_apply hb hsx]
    simp [Fin.sum_univ_two, h0, h1, sub_eq_add_neg,
      fderivWithin_continuousAlternatingMap_apply_const_apply hsx hb]
  rw [hd a ha, hd a' ha']
  have hu0 := h0 u
  have hv0 := h0 v
  have K1 := key v u
  have K2 := key u v
  rw [hsymm] at K1
  generalize fderivWithin ℝ (fderivWithin ℝ γ s) s x v u = c at K1 K2
  generalize fderivWithin ℝ a' s x u ![v] = P at K1 ⊢
  generalize fderivWithin ℝ a' s x v ![u] = Q at K2 ⊢
  generalize fderivWithin ℝ a s x u ![v] = R at K1 ⊢
  generalize fderivWithin ℝ a s x v ![u] = S at K2 ⊢
  generalize fderivWithin ℝ γ s x u = m at K1 K2 hu0 hv0
  generalize fderivWithin ℝ γ s x v = n at K1 K2 hu0 hv0
  generalize a' x ![u] = p at K1 K2 hu0 hv0 ⊢
  generalize a' x ![v] = q at K1 K2 hu0 hv0 ⊢
  generalize a x ![u] = r at K1 K2 hu0 hv0 ⊢
  generalize a x ![v] = t at K1 K2 hu0 hv0 ⊢
  generalize γ x = g at K1 K2 hu0 hv0 ⊢
  have K1' : g * P = t * m + R * g + c - m * q := eq_sub_of_add_eq K1
  have K2' : g * Q = r * n + S * g + c - n * p := eq_sub_of_add_eq K2
  calc g * (P - Q + (p * q - q * p)) = g * P - g * Q + (g * p) * q - (g * q) * p := by
        noncomm_ring
    _ = (t * m + R * g + c - m * q) - (r * n + S * g + c - n * p) + (r * g + m) * q -
          (t * g + n) * p := by rw [K1', K2', hu0, hv0]
    _ = t * m + R * g - r * n - S * g + r * (g * q) - t * (g * p) := by noncomm_ring
    _ = t * m + R * g - r * n - S * g + r * (t * g + n) - t * (r * g + m) := by rw [hu0, hv0]
    _ = (R - S + (r * t - t * r)) * g := by noncomm_ring

/-- The gauge action read in a chart, with the inverse cleared: if `g` carries `A` to `A'`, then in
the chart at `x` one has `g A' = A g + dg`. -/
theorem carries_formInChart {A A' : Connection I M G}
    {g : GaugeTransformation I M G} (h : g.Carries A A') (x : M) {z : E}
    (hz : z ∈ (extChartAt I x).target) (w : E) :
    g ((extChartAt I x).symm z) * Manifold.formInChartB I x A'.toFun z ![w] =
      Manifold.formInChartB I x A.toFun z ![w] * g ((extChartAt I x).symm z) +
        fderivWithin ℝ (fun z' => g ((extChartAt I x).symm z')) (range I) z w := by
  have hη₀ : Manifold.IsSmoothForm I
      (fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I y) (Fin 0) (g y)) :=
    (Manifold.isSmoothForm_constOfIsEmpty_iff _).2 g.smooth'
  have hu : UniqueDiffWithinAt ℝ (range I) z :=
    I.uniqueDiffOn _ (extChartAt_target_subset_range x hz)
  generalize hp : (extChartAt I x).symm z = p
  have hmd : MDifferentiableAt I 𝓘(ℝ, 𝔸) g p := (g.smooth' p).mdifferentiableAt (by simp)
  have h2 : (fun i : Fin 1 => tangentCoordChange I x p p (![w] i)) =
      ![tangentCoordChange I x p p w] := by
    funext i
    fin_cases i
    rfl
  -- the derivative of `g` read in the chart
  have hd : NormedSpace.fromTangentSpace (g p)
      (mfderiv I 𝓘(ℝ, 𝔸) g p (tangentCoordChange I x p p w)) =
      fderivWithin ℝ (fun z' => g ((extChartAt I x).symm z')) (range I) z w := by
    have h1 := congrArg (fun ζ : E [⋀^Fin 1]→L[ℝ] 𝔸 => ζ ![w])
      (Manifold.formInChart_extDeriv hη₀ x hz)
    simp only [Manifold.formInChart_constOfIsEmpty] at h1
    rw [extDerivWithin_constOfIsEmpty _ hu, Manifold.formInChart_apply, hp, h2] at h1
    have h3 := Manifold.extDeriv_constOfIsEmpty_apply g.toFun p hmd (tangentCoordChange I x p p w)
    exact h3.symm.trans (h1.trans (by simp))
  have e := h p (tangentCoordChange I x p p w)
  obtain ⟨c, hc⟩ := g.isUnit' p
  rw [Manifold.formInChart_apply, Manifold.formInChart_apply, hp, h2, ← hd]
  refine (congrArg (fun X : 𝔸 => g p * X) e).trans ?_
  generalize NormedSpace.fromTangentSpace (g p)
    (mfderiv I 𝓘(ℝ, 𝔸) g p (tangentCoordChange I x p p w)) = dg
  rw [← hc, Ring.inverse_unit, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc, Units.mul_inv,
    one_mul, one_mul]
  rfl

/-- **The curvature transforms by conjugation.**  If the gauge transformation `g` carries the
connection `A` to `A'`, then `g F_{A'} = F_A g`. -/
theorem mul_curvature_of_carries {A A' : Connection I M G}
    {g : GaugeTransformation I M G} (h : g.Carries A A') (x : M) (u v : TangentSpace I x) :
    g x * A'.curvature x ![u, v] = A.curvature x ![u, v] * g x := by
  have hzT : extChartAt I x x ∈ (extChartAt I x).target := mem_extChartAt_target x
  have hzs : extChartAt I x x ∈ range I := mem_range_self _
  have hT : (extChartAt I x).target ∈ 𝓝[range I] (extChartAt I x x) :=
    extChartAt_target_mem_nhdsWithin x
  have hself : ∀ η : (y : M) → TangentSpace I y [⋀^Fin 1]→L[ℝ] 𝔸,
      Manifold.formInChartB I x η (extChartAt I x x) = η x := by
    intro η
    ext w
    rw [Manifold.formInChart_apply, extChartAt_to_inv]
    congr 1
    funext i
    exact tangentCoordChange_self (mem_extChartAt_source x)
  have hgx : g ((extChartAt I x).symm (extChartAt I x x)) = g x := by rw [extChartAt_to_inv]
  have hγ : ContDiffWithinAt ℝ 2 (fun z => g ((extChartAt I x).symm z)) (range I)
      (extChartAt I x x) := by
    have h1 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, 𝔸) ∞ (g.toFun ∘ (extChartAt I x).symm)
        (extChartAt I x).target := g.smooth'.comp_contMDiffOn (contMDiffOn_extChartAt_symm x)
    exact (((contMDiffOn_iff_contDiffOn.mp h1) _ hzT).mono_of_mem_nhdsWithin hT).of_le
      (by decide)
  have key := mul_curvature_eq_of_eventually (a := Manifold.formInChartB I x A.toFun)
    (a' := Manifold.formInChartB I x A'.toFun) (γ := fun z => g ((extChartAt I x).symm z))
    I.uniqueDiffOn hzs (I.range_subset_closure_interior hzs)
    (((A.smooth' x _ hzT).mono_of_mem_nhdsWithin hT).differentiableWithinAt (by simp))
    (((A'.smooth' x _ hzT).mono_of_mem_nhdsWithin hT).differentiableWithinAt (by simp))
    hγ (by
      filter_upwards [hT] with z hz w
      exact carries_formInChart h x hz w) u v
  rw [hself, hself, hgx] at key
  simp only [Connection.curvature, Pi.add_apply, ContinuousAlternatingMap.add_apply,
    Manifold.wedgeOne_apply_one, ContinuousLinearMap.mul_apply']
  exact key

/-- Gauge equivalent connections are both flat or both not flat. -/
theorem isFlat_iff_of_gaugeEquivalent {A A' : Connection I M G}
    (h : GaugeEquivalent A A') : A.IsFlat ↔ A'.IsFlat := by
  obtain ⟨g, hg⟩ := h
  have hv : ∀ (x : M) (w : Fin 2 → TangentSpace I x), w = ![w 0, w 1] := by
    intro x w
    funext j
    fin_cases j <;> rfl
  constructor
  · intro hA x
    ext w
    obtain ⟨c, hc⟩ := g.isUnit' x
    have e := mul_curvature_of_carries hg x (w 0) (w 1)
    rw [hA x] at e
    rw [hv x w]
    have e' : g x * A'.curvature x ![w 0, w 1] = 0 := by simpa using e
    have : (c : 𝔸) * A'.curvature x ![w 0, w 1] = 0 := by rw [hc]; exact e'
    simpa using (Units.mul_right_eq_zero c).1 this
  · intro hA' x
    ext w
    obtain ⟨c, hc⟩ := g.isUnit' x
    have e := mul_curvature_of_carries hg x (w 0) (w 1)
    rw [hA' x] at e
    rw [hv x w]
    have e' : A.curvature x ![w 0, w 1] * g x = 0 := by simpa using e.symm
    have : A.curvature x ![w 0, w 1] * (c : 𝔸) = 0 := by rw [hc]; exact e'
    simpa using (Units.mul_left_eq_zero c).1 this

/-- For `SU(n)`, gauge equivalent connections are both flat or both not flat. -/
theorem isFlat_iff_of_gaugeEquivalent_specialUnitaryGroup {n : ℕ}
    {A A' : Connection I M (specialUnitaryGroup (Fin n) ℂ)} (h : GaugeEquivalent A A') :
    A.IsFlat ↔ A'.IsFlat :=
  isFlat_iff_of_gaugeEquivalent h

end Curvature

/-! ### The three-sphere -/

section Sphere

open Metric

/-- On the unit sphere of `ℝ⁴`, a closed three-manifold, the `SU(2)`-connection `J dx₁` is not
the trivial connection and is gauge equivalent to it, through the gauge transformation
`cos x₁ + sin x₁ J`; here `J` is the diagonal matrix of entries `i`, `-i`. -/
theorem exists_gaugeEquivalent_trivial_sphere :
    ∃ A : Connection (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (specialUnitaryGroup (Fin 2) ℂ),
      (∀ x v, A x ![v] = mvfderiv (𝓡 3) (Subtype.val :
          sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) x v 1 •
        (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ)) ∧
      A ≠ Connection.trivial (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (specialUnitaryGroup (Fin 2) ℂ) ∧
      GaugeEquivalent (Connection.trivial (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (specialUnitaryGroup (Fin 2) ℂ)) A := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hι : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ (Subtype.val :
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) := contMDiff_coe_sphere
  obtain ⟨A, hA, -, hne⟩ := ConnectionSanity.exists_connection_sphere_isFlat
  refine ⟨A, hA, hne, gaugeEquivalent_trivial_of_mvfderiv_smul
    ((EuclideanSpace.proj (1 : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).contMDiff.comp hι) A
    fun x v => ?_⟩
  rw [hA x v]
  exact (congrArg (fun T : TangentSpace (𝓡 3) x →L[ℝ] ℝ =>
    T v • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ))
    (Manifold.mvfderiv_clm_comp (EuclideanSpace.proj (1 : Fin 4) :
      EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) ((hι x).mdifferentiableAt (by simp)))).symm

/-- On the unit sphere of `ℝ⁴` the `SU(2)`-connection `J dx₁ + K dx₂` is not gauge equivalent to
the trivial connection, because it is not flat; here `J` is the diagonal matrix of entries `i`,
`-i` and `K` is the rotation matrix. -/
theorem exists_connection_sphere_not_gaugeEquivalent_trivial :
    ∃ A : Connection (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (specialUnitaryGroup (Fin 2) ℂ),
      (∀ x v, A x ![v] =
        mvfderiv (𝓡 3) (Subtype.val :
          sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) x v 1 •
            (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) +
        mvfderiv (𝓡 3) (Subtype.val :
          sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) x v 2 •
            (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ)) ∧
      ¬ GaugeEquivalent (Connection.trivial (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (specialUnitaryGroup (Fin 2) ℂ)) A := by
  obtain ⟨A, hA, hnf⟩ := ConnectionSanity.exists_connection_sphere_not_isFlat
  exact ⟨A, hA, fun h => hnf ((isFlat_iff_of_gaugeEquivalent_specialUnitaryGroup h).1
    ConnectionSanity.isFlat_trivial)⟩

end Sphere

/-! ### The flat three-torus: holonomy and large gauge transformations -/

section Torus

open Manifold

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}

/-- A smooth map on the flat torus pulls back to a smooth map on `ℝᵈ`, and its derivative at the
image of `z` is the derivative of the pull-back at `z`. -/
theorem mfderiv_flatTorus {d : ℕ} {g : FlatTorus d → 𝔸} (hg : ContMDiff (𝓡 d) 𝓘(ℝ, 𝔸) ∞ g) :
    ContDiff ℝ ∞ (g ∘ FlatTorus.proj) ∧ ∀ z v : EuclideanSpace ℝ (Fin d),
      mfderiv (𝓡 d) 𝓘(ℝ, 𝔸) g (FlatTorus.proj z) v = fderiv ℝ (g ∘ FlatTorus.proj) z v := by
  have hc : ContMDiff (𝓡 d) 𝓘(ℝ, 𝔸) ∞ (g ∘ FlatTorus.proj) :=
    hg.comp (FlatTorus.contMDiff_proj ∞)
  refine ⟨contMDiff_iff_contDiff.1 hc, fun z v => ?_⟩
  have h1 : mfderiv (𝓡 d) 𝓘(ℝ, 𝔸) (g ∘ FlatTorus.proj) z =
      (mfderiv (𝓡 d) 𝓘(ℝ, 𝔸) g (FlatTorus.proj z)).comp
        (mfderiv (𝓡 d) (𝓡 d) FlatTorus.proj z) :=
    mfderiv_comp z ((hg _).mdifferentiableAt (by simp))
      ((FlatTorus.contMDiff_proj ∞ z).mdifferentiableAt (by simp))
  rw [FlatTorus.mfderiv_proj, mfderiv_eq_fderiv] at h1
  exact (congrArg (fun T : EuclideanSpace ℝ (Fin d) →L[ℝ] 𝔸 => T v) h1).symm

/-- **Holonomy around a circle of the torus.**  On the flat torus: if the constant connection
`X dx₀` is gauge equivalent to the trivial connection, then `exp X = 1`. -/
theorem exp_eq_one_of_gaugeEquivalent_trivial_flatTorus [CompleteSpace 𝔸] {d : ℕ}
    {X : 𝔸} (A : Connection (𝓡 (d + 1)) (FlatTorus (d + 1)) G)
    (hA : ∀ (q : FlatTorus (d + 1)) (v : EuclideanSpace ℝ (Fin (d + 1))), A q ![v] = v 0 • X)
    (h : GaugeEquivalent (Connection.trivial (𝓡 (d + 1)) (FlatTorus (d + 1)) G) A) :
    NormedSpace.exp X = 1 := by
  obtain ⟨g, hg⟩ := h
  obtain ⟨hFsm, hFd⟩ := mfderiv_flatTorus g.smooth'
  set F : EuclideanSpace ℝ (Fin (d + 1)) → 𝔸 := g.toFun ∘ FlatTorus.proj with hF
  have hfd : ∀ z v : EuclideanSpace ℝ (Fin (d + 1)), fderiv ℝ F z v = F z * (v 0 • X) := by
    intro z v
    have h1 : v 0 • X = Ring.inverse (g (FlatTorus.proj z)) *
        NormedSpace.fromTangentSpace (g (FlatTorus.proj z))
          (mfderiv (𝓡 (d + 1)) 𝓘(ℝ, 𝔸) g (FlatTorus.proj z) v) := by
      have h2 := hg (FlatTorus.proj z) v
      rw [hA] at h2
      have h3 : Connection.trivial (𝓡 (d + 1)) (FlatTorus (d + 1)) G (FlatTorus.proj z) ![v] = 0 :=
        rfl
      rw [h3, mul_zero, zero_mul, zero_add] at h2
      exact h2
    have hu : IsUnit (g (FlatTorus.proj z)) := g.isUnit' _
    rw [← hFd, h1, ← mul_assoc]
    change _ = g (FlatTorus.proj z) * Ring.inverse (g (FlatTorus.proj z)) * _
    rw [Ring.mul_inverse_cancel _ hu, one_mul]
    rfl
  set e₀ : EuclideanSpace ℝ (Fin (d + 1)) := EuclideanSpace.single 0 1 with he₀
  have hγ : ∀ t : ℝ, HasDerivAt (fun t : ℝ => F (t • e₀)) (F (t • e₀) * X) t := by
    intro t
    have h1 := ((hFsm.differentiable (by simp)) (t • e₀)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id' t).smul_const e₀)
    rw [one_smul, hfd] at h1
    have h2 : e₀ 0 • X = X := by
      rw [he₀]
      simp
    rw [h2] at h1
    exact h1
  have hφ : ∀ t : ℝ, HasDerivAt (fun t : ℝ => F (t • e₀) * NormedSpace.exp (t • -X)) 0 t := by
    intro t
    have h1 := (hγ t).mul (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (-X) t)
    have h2 : F (t • e₀) * X * NormedSpace.exp (t • -X) +
        F (t • e₀) * (-X * NormedSpace.exp (t • -X)) = 0 := by
      noncomm_ring
    rw [h2] at h1
    exact h1
  have hconst := is_const_of_deriv_eq_zero (fun t => (hφ t).differentiableAt)
    (fun t => (hφ t).deriv) 1 0
  have hper : F ((1 : ℝ) • e₀) = F ((0 : ℝ) • e₀) := by
    have hp : FlatTorus.proj ((1 : ℝ) • e₀) = FlatTorus.proj ((0 : ℝ) • e₀) := by
      rw [FlatTorus.proj_eq_proj_iff]
      intro i
      by_cases hi : i = 0
      · exact ⟨-1, by simp [hi, he₀]⟩
      · exact ⟨0, by simp [hi, he₀]⟩
    change g.toFun (FlatTorus.proj ((1 : ℝ) • e₀)) = g.toFun (FlatTorus.proj ((0 : ℝ) • e₀))
    rw [hp]
  rw [hper] at hconst
  simp only [one_smul, zero_smul, NormedSpace.exp_zero, mul_one] at hconst
  obtain ⟨u, hu⟩ : IsUnit (F 0) := g.isUnit' _
  have h1 : NormedSpace.exp (-X) = 1 := by
    have h2 := congrArg (fun a => (↑u⁻¹ : 𝔸) * a) hconst
    simp only [← hu, ← mul_assoc, Units.inv_mul, one_mul] at h2
    exact h2
  have h2 : NormedSpace.exp X * NormedSpace.exp (-X) = 1 := by
    let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
    rw [← NormedSpace.exp_add_of_commute (Commute.neg_right (Commute.refl X)), add_neg_cancel,
      NormedSpace.exp_zero]
  rw [h1, mul_one] at h2
  exact h2

/-- On the flat torus the constant connection `X dx₀` is gauge equivalent to the trivial
connection exactly when its holonomy `exp X` around the first circle is the identity.  For the unit
circle as group and `X = 2π i` the gauge transformation is `exp (2π i x₀)`, which winds around the
circle: large gauge transformations count. -/
theorem gaugeEquivalent_trivial_flatTorus_iff [CompleteSpace 𝔸] {d : ℕ} {X : 𝔸}
    (A : Connection (𝓡 (d + 1)) (FlatTorus (d + 1)) G)
    (hA : ∀ (q : FlatTorus (d + 1)) (v : EuclideanSpace ℝ (Fin (d + 1))), A q ![v] = v 0 • X) :
    GaugeEquivalent (Connection.trivial (𝓡 (d + 1)) (FlatTorus (d + 1)) G) A ↔
      NormedSpace.exp X = 1 := by
  refine ⟨exp_eq_one_of_gaugeEquivalent_trivial_flatTorus A hA, fun hX => ?_⟩
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  -- the one-parameter group of `X` lies in `G` and has period one
  have hXG : ∀ t : ℝ, NormedSpace.exp (t • X) ∈ G := by
    have h := A.mem_lieAlgebra' (FlatTorus.proj 0) ![EuclideanSpace.single 0 1]
    have h1 : A.toFun (FlatTorus.proj 0) ![EuclideanSpace.single 0 1] = X := by
      refine (hA _ _).trans ?_
      simp
    rw [h1] at h
    exact h
  set γ : ℝ → 𝔸 := fun t => NormedSpace.exp (t • X) with hγ
  have hp : Function.Periodic γ 1 := fun t => by
    simp only [hγ]
    rw [add_smul, one_smul, NormedSpace.exp_add_of_commute ((Commute.refl X).smul_left t), hX,
      mul_one]
  have hγd : ∀ t : ℝ, HasDerivAt γ (γ t * X) t := fun t => hasDerivAt_exp_smul_const (𝕂 := ℝ) X t
  have hγsm : ContDiff ℝ ∞ γ :=
    (contDiff_iff_contDiffAt.2 fun x => (NormedSpace.exp_analytic (𝕂 := ℝ) x).contDiffAt).comp
      (contDiff_id.smul contDiff_const)
  -- the gauge transformation `exp (x₀ X)`
  have hper : ∀ z : EuclideanSpace ℝ (Fin (d + 1)),
      γ (FlatTorus.lift (FlatTorus.proj z) 0) = γ (z 0) := by
    intro z
    obtain ⟨n, hn⟩ := FlatTorus.proj_eq_proj_iff.1 (FlatTorus.proj_lift (FlatTorus.proj z)) 0
    have h1 : z 0 = FlatTorus.lift (FlatTorus.proj z) 0 + n * 1 := by linear_combination hn
    rw [h1]
    exact ((hp.int_mul n) _).symm
  have hfun : (fun q : FlatTorus (d + 1) => γ (FlatTorus.lift q 0)) ∘ FlatTorus.proj =
      fun z => γ (z 0) := funext hper
  have hΓsm : ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin (d + 1)) => γ (z 0) :=
    hγsm.comp
      (EuclideanSpace.proj (0 : Fin (d + 1)) : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ).contDiff
  have hgsm : ContMDiff (𝓡 (d + 1)) 𝓘(ℝ, 𝔸) ∞
      fun q : FlatTorus (d + 1) => γ (FlatTorus.lift q 0) := by
    rw [← Manifold.isSmoothForm_constOfIsEmpty_iff, FlatTorus.isSmoothForm_iff]
    have h1 : FlatTorus.pullback (fun q : FlatTorus (d + 1) =>
        ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 (d + 1)) q) (Fin 0)
          (γ (FlatTorus.lift q 0))) = fun z =>
        ContinuousAlternatingMap.constOfIsEmptyLIE ℝ (EuclideanSpace ℝ (Fin (d + 1)))
          𝔸 (Fin 0) (γ (z 0)) := by
      funext z
      rw [← hper z]
      rfl
    rw [h1]
    exact (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ (EuclideanSpace ℝ (Fin (d + 1)))
      𝔸 (Fin 0)).contDiff.comp hΓsm
  have hinv : ∀ t : ℝ, Ring.inverse (γ t) = γ (-t) := fun t => by
    simp only [hγ]
    rw [Ring.inverse_exp, neg_smul]
  refine ⟨⟨_, hgsm, fun q => hXG _, fun q => NormedSpace.isUnit_exp _, fun q => ?_⟩, fun q => ?_⟩
  · rw [hinv]
    exact hXG _
  · obtain ⟨z, rfl⟩ := FlatTorus.proj_surjective q
    intro (v : EuclideanSpace ℝ (Fin (d + 1)))
    obtain ⟨-, hFd⟩ := mfderiv_flatTorus hgsm
    rw [hfun] at hFd
    have hF : fderiv ℝ (fun z : EuclideanSpace ℝ (Fin (d + 1)) => γ (z 0)) z v =
        v 0 • (γ (z 0) * X) := by
      have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin (d + 1)) => z 0)
          (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ) z :=
        (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ).hasFDerivAt
      exact congrArg (fun L : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] 𝔸 => L v)
        ((hγd (z 0)).hasFDerivAt.comp z h1).fderiv
    have hmf : NormedSpace.fromTangentSpace (γ (FlatTorus.lift (FlatTorus.proj z) 0))
        (mfderiv (𝓡 (d + 1)) 𝓘(ℝ, 𝔸) (fun q : FlatTorus (d + 1) => γ (FlatTorus.lift q 0))
          (FlatTorus.proj z) v) = v 0 • (γ (z 0) * X) := (hFd z v).trans hF
    have h0 : Connection.trivial (𝓡 (d + 1)) (FlatTorus (d + 1)) G (FlatTorus.proj z) ![v] = 0 :=
      rfl
    change A (FlatTorus.proj z) ![v] = Ring.inverse (γ (FlatTorus.lift (FlatTorus.proj z) 0)) *
        Connection.trivial (𝓡 (d + 1)) (FlatTorus (d + 1)) G (FlatTorus.proj z) ![v] *
        γ (FlatTorus.lift (FlatTorus.proj z) 0) +
      Ring.inverse (γ (FlatTorus.lift (FlatTorus.proj z) 0)) *
        NormedSpace.fromTangentSpace (γ (FlatTorus.lift (FlatTorus.proj z) 0))
          (mfderiv (𝓡 (d + 1)) 𝓘(ℝ, 𝔸) (fun q : FlatTorus (d + 1) => γ (FlatTorus.lift q 0))
            (FlatTorus.proj z) v)
    rw [hmf, h0, mul_zero, zero_mul, zero_add, hA, hper, mul_smul_comm, ← mul_assoc,
      Ring.inverse_mul_cancel _ (NormedSpace.isUnit_exp _), one_mul]

end Torus

/-- The exponential of the diagonal matrix `J` of entries `i`, `-i` is not the identity. -/
theorem exp_diag_ne_one :
    NormedSpace.exp (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) ≠ 1 := by
  intro h
  have hJ : (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.diagonal ![Complex.I, -Complex.I] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [hJ, Matrix.exp_diagonal] at h
  have h00 := congrFun (congrFun h 0) 0
  simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq] at h00
  rw [Pi.coe_exp, Matrix.cons_val_zero, ← Complex.exp_eq_exp_ℂ, Complex.exp_eq_one_iff] at h00
  obtain ⟨n, hn⟩ := h00
  have him := congrArg Complex.im hn
  simp at him
  have hpi := Real.pi_gt_three
  rcases le_or_gt n 0 with hn0 | hn0
  · have : (n : ℝ) ≤ 0 := by exact_mod_cast hn0
    nlinarith
  · have : (1 : ℝ) ≤ n := by exact_mod_cast hn0
    nlinarith

/-- On the flat three-torus `ℝ³ / ℤ³`, a closed three-manifold, the flat `SU(2)`-connection
`J dx₀` is not gauge equivalent to the trivial connection, its holonomy `exp J` around the first
circle not being the identity: two flat connections need not be gauge equivalent.  Here `J` is the
diagonal matrix of entries `i`, `-i`. -/
theorem exists_connection_flatTorus_isFlat_not_gaugeEquivalent_trivial :
    ∃ A : Connection (𝓡 3) (Manifold.FlatTorus 3) (specialUnitaryGroup (Fin 2) ℂ),
      (∀ (q : Manifold.FlatTorus 3) (v : EuclideanSpace ℝ (Fin 3)),
        A q ![v] = v 0 • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ)) ∧
      A.IsFlat ∧
      ¬ GaugeEquivalent (Connection.trivial (𝓡 3) (Manifold.FlatTorus 3)
        (specialUnitaryGroup (Fin 2) ℂ)) A := by
  obtain ⟨A, hA, hflat⟩ := ConnectionSanity.exists_connection_flatTorus_isFlat
  exact ⟨A, hA, hflat, fun h => exp_diag_ne_one
    (exp_eq_one_of_gaugeEquivalent_trivial_flatTorus (d := 2) A hA h)⟩

/-- On the flat three-torus the `SU(2)`-connection `2π J dx₀` is gauge equivalent to the trivial
connection, through the gauge transformation `cos (2π x₀) + sin (2π x₀) J`, which is well defined
on the torus although the coordinate `x₀` is not.  Here `J` is the diagonal matrix of entries
`i`, `-i`. -/
theorem exists_gaugeEquivalent_trivial_flatTorus :
    ∃ A : Connection (𝓡 3) (Manifold.FlatTorus 3) (specialUnitaryGroup (Fin 2) ℂ),
      (∀ (q : Manifold.FlatTorus 3) (v : EuclideanSpace ℝ (Fin 3)), A q ![v] =
        (2 * Real.pi * v 0) • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ)) ∧
      GaugeEquivalent (Connection.trivial (𝓡 3) (Manifold.FlatTorus 3)
        (specialUnitaryGroup (Fin 2) ℂ)) A := by
  obtain ⟨A, hA, -⟩ := ConnectionSanity.exists_connection_flatTorus
    (G := specialUnitaryGroup (Fin 2) ℂ)
    ((2 * Real.pi) • (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).smulRight
      (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ))
    (fun v => ConnectionSanity.smul_mem_lieAlgebra
      (ConnectionSanity.smul_mem_lieAlgebra ConnectionSanity.diag_mem_lieAlgebra _) _)
  have hA' : ∀ (q : Manifold.FlatTorus 3) (v : EuclideanSpace ℝ (Fin 3)), A q ![v] =
      (2 * Real.pi * v 0) • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) := by
    intro q v
    rw [hA q v]
    exact smul_smul (2 * Real.pi) (v 0) _
  refine ⟨A, hA', ?_⟩
  -- the gauge transformation, first on `ℝ³`
  set J : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I, 0; 0, -Complex.I] with hJ
  set γ : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun s =>
    Real.cos s • (1 : Matrix (Fin 2) (Fin 2) ℂ) + Real.sin s • J with hγ
  set Γ : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 2) (Fin 2) ℂ := fun z =>
    γ (2 * Real.pi * z 0) with hΓ
  have hγd : ∀ s : ℝ, HasDerivAt γ
      (-Real.sin s • (1 : Matrix (Fin 2) (Fin 2) ℂ) + Real.cos s • J) s := fun s =>
    ((Real.hasDerivAt_cos s).smul_const (1 : Matrix (Fin 2) (Fin 2) ℂ)).add
      ((Real.hasDerivAt_sin s).smul_const J)
  have hΓd : ∀ z v : EuclideanSpace ℝ (Fin 3), fderiv ℝ Γ z v = (2 * Real.pi * v 0) •
      (-Real.sin (2 * Real.pi * z 0) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        Real.cos (2 * Real.pi * z 0) • J) := by
    intro z v
    have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) => 2 * Real.pi * z 0)
        ((2 * Real.pi) • (EuclideanSpace.proj (0 : Fin 3) :
          EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) z :=
      ((EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt).const_mul
        (2 * Real.pi)
    have h2 := ((hγd (2 * Real.pi * z 0)).hasFDerivAt.comp z h1).fderiv
    have h3 : γ ∘ (fun z : EuclideanSpace ℝ (Fin 3) => 2 * Real.pi * z 0) = Γ := rfl
    rw [h3] at h2
    rw [h2]
    rfl
  have hΓsm : ContDiff ℝ ∞ Γ := by
    have h1 : ContDiff ℝ ∞ γ :=
      (Real.contDiff_cos.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const)
    exact h1.comp (contDiff_const.mul
      (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff)
  -- it is periodic, hence defined on the torus
  have hper : ∀ z : EuclideanSpace ℝ (Fin 3),
      Γ (Manifold.FlatTorus.lift (Manifold.FlatTorus.proj z)) = Γ z := by
    intro z
    obtain ⟨n, hn⟩ := Manifold.FlatTorus.proj_eq_proj_iff.1
      (Manifold.FlatTorus.proj_lift (Manifold.FlatTorus.proj z)) 0
    have h1 : 2 * Real.pi * z 0 = 2 * Real.pi *
        (Manifold.FlatTorus.lift (Manifold.FlatTorus.proj z)) 0 + n * (2 * Real.pi) := by
      linear_combination (2 * Real.pi) * hn
    simp only [hΓ, hγ]
    rw [h1, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  have hgsm : ContMDiff (𝓡 3) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ∞
      (fun q : Manifold.FlatTorus 3 => Γ (Manifold.FlatTorus.lift q)) := by
    rw [← Manifold.isSmoothForm_constOfIsEmpty_iff, Manifold.FlatTorus.isSmoothForm_iff]
    have h1 : Manifold.FlatTorus.pullback (fun q : Manifold.FlatTorus 3 =>
        ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 3) q) (Fin 0)
          (Γ (Manifold.FlatTorus.lift q))) = fun z =>
        ContinuousAlternatingMap.constOfIsEmptyLIE ℝ (EuclideanSpace ℝ (Fin 3))
          (Matrix (Fin 2) (Fin 2) ℂ) (Fin 0) (Γ z) := by
      funext z
      rw [← hper z]
      rfl
    rw [h1]
    exact (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ (EuclideanSpace ℝ (Fin 3))
      (Matrix (Fin 2) (Fin 2) ℂ) (Fin 0)).contDiff.comp hΓsm
  refine ⟨⟨fun q => Γ (Manifold.FlatTorus.lift q), hgsm,
    fun q => cos_add_sin_diag_mem_specialUnitaryGroup _,
    fun q => (isUnit_and_inverse_mem_specialUnitaryGroup
      (cos_add_sin_diag_mem_specialUnitaryGroup _)).1,
    fun q => (isUnit_and_inverse_mem_specialUnitaryGroup
      (cos_add_sin_diag_mem_specialUnitaryGroup _)).2⟩, fun q => ?_⟩
  obtain ⟨z, rfl⟩ := Manifold.FlatTorus.proj_surjective q
  intro (v : EuclideanSpace ℝ (Fin 3))
  obtain ⟨-, hFd⟩ := mfderiv_flatTorus hgsm
  have hcomp : (fun q : Manifold.FlatTorus 3 => Γ (Manifold.FlatTorus.lift q)) ∘
      Manifold.FlatTorus.proj = Γ := funext hper
  rw [hcomp] at hFd
  have hmf : NormedSpace.fromTangentSpace (Γ (Manifold.FlatTorus.lift (Manifold.FlatTorus.proj z)))
      (mfderiv (𝓡 3) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ)
        (fun q : Manifold.FlatTorus 3 => Γ (Manifold.FlatTorus.lift q))
        (Manifold.FlatTorus.proj z) v) = (2 * Real.pi * v 0) •
      (-Real.sin (2 * Real.pi * z 0) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        Real.cos (2 * Real.pi * z 0) • J) := (hFd z v).trans (hΓd z v)
  have hcs : Real.cos (2 * Real.pi * z 0) * Real.cos (2 * Real.pi * z 0) +
      Real.sin (2 * Real.pi * z 0) * Real.sin (2 * Real.pi * z 0) = 1 := by
    have := Real.cos_sq_add_sin_sq (2 * Real.pi * z 0)
    nlinarith [this]
  have hJJ : J * J = -1 := diag_mul_diag
  have hinv : Ring.inverse (Γ (Manifold.FlatTorus.lift (Manifold.FlatTorus.proj z))) =
      Real.cos (2 * Real.pi * z 0) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        Real.sin (2 * Real.pi * z 0) • J := by
    have h1 : (Real.cos (2 * Real.pi * z 0) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        Real.sin (2 * Real.pi * z 0) • J) *
        (Real.cos (2 * Real.pi * z 0) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
          Real.sin (2 * Real.pi * z 0) • J) = 1 := by
      have key : (Real.cos (2 * Real.pi * z 0) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
          Real.sin (2 * Real.pi * z 0) • J) *
          (Real.cos (2 * Real.pi * z 0) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
            Real.sin (2 * Real.pi * z 0) • J) =
          (Real.cos (2 * Real.pi * z 0) * Real.cos (2 * Real.pi * z 0) +
            Real.sin (2 * Real.pi * z 0) * Real.sin (2 * Real.pi * z 0)) •
              (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        simp only [add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hJJ]
        module
      rw [key, hcs, one_smul]
    have h2 : (Real.cos (2 * Real.pi * z 0) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        Real.sin (2 * Real.pi * z 0) • J) *
        (Real.cos (2 * Real.pi * z 0) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
          Real.sin (2 * Real.pi * z 0) • J) = 1 := by
      have key : (Real.cos (2 * Real.pi * z 0) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
          Real.sin (2 * Real.pi * z 0) • J) *
          (Real.cos (2 * Real.pi * z 0) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
            Real.sin (2 * Real.pi * z 0) • J) =
          (Real.cos (2 * Real.pi * z 0) * Real.cos (2 * Real.pi * z 0) +
            Real.sin (2 * Real.pi * z 0) * Real.sin (2 * Real.pi * z 0)) •
              (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        simp only [sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hJJ]
        module
      rw [key, hcs, one_smul]
    rw [hper z]
    exact Ring.inverse_unit (⟨_, _, h1, h2⟩ : (Matrix (Fin 2) (Fin 2) ℂ)ˣ)
  have h0 : Connection.trivial (𝓡 3) (Manifold.FlatTorus 3) (specialUnitaryGroup (Fin 2) ℂ)
      (Manifold.FlatTorus.proj z) ![v] = 0 := rfl
  change A (Manifold.FlatTorus.proj z) ![v] =
    Ring.inverse (Γ (Manifold.FlatTorus.lift (Manifold.FlatTorus.proj z))) *
        Connection.trivial (𝓡 3) (Manifold.FlatTorus 3) (specialUnitaryGroup (Fin 2) ℂ)
          (Manifold.FlatTorus.proj z) ![v] *
        Γ (Manifold.FlatTorus.lift (Manifold.FlatTorus.proj z)) +
      Ring.inverse (Γ (Manifold.FlatTorus.lift (Manifold.FlatTorus.proj z))) *
        NormedSpace.fromTangentSpace (Γ (Manifold.FlatTorus.lift (Manifold.FlatTorus.proj z)))
          (mfderiv (𝓡 3) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ)
            (fun q : Manifold.FlatTorus 3 => Γ (Manifold.FlatTorus.lift q))
            (Manifold.FlatTorus.proj z) v)
  rw [hmf, hinv, h0, mul_zero, zero_mul, zero_add, hA']
  generalize 2 * Real.pi * v 0 = c
  have key : (Real.cos (2 * Real.pi * z 0) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      Real.sin (2 * Real.pi * z 0) • J) *
      (c • (-Real.sin (2 * Real.pi * z 0) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        Real.cos (2 * Real.pi * z 0) • J)) =
      (c * (Real.cos (2 * Real.pi * z 0) * Real.cos (2 * Real.pi * z 0) +
        Real.sin (2 * Real.pi * z 0) * Real.sin (2 * Real.pi * z 0))) • J := by
    simp only [sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hJJ, smul_add]
    module
  rw [key, hcs, mul_one]

/-! ### Lie groups -/

section LieGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H' M] [IsManifold J ∞ M] {G : Type*} [TopologicalSpace G] [ChartedSpace H G]
  [Group G] [LieGroup I ∞ G] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- Let `G` be a Lie group of matrices: the differential of its inclusion `ρ` is injective. A smooth
map `g` to `G` carries one connection to another exactly when `LieGroup.gaugeTransform` by `g` does
so for the same connections with values in the Lie algebra. -/
theorem carries_iff_gaugeTransform_eq {ρ : G →* 𝔸} (hρ : ContMDiff I 𝓘(ℝ, 𝔸) ∞ ρ)
    (hi : Function.Injective (mfderiv I 𝓘(ℝ, 𝔸) ρ 1)) {S : Submonoid 𝔸} {B B' : Connection J M S}
    {A A' : ∀ x : M, TangentSpace J x →L[ℝ] GroupLieAlgebra I G}
    (hB : ∀ x v, B x ![v] = NormedSpace.fromTangentSpace _ (mfderiv I 𝓘(ℝ, 𝔸) ρ 1 (A x v)))
    (hB' : ∀ x v, B' x ![v] = NormedSpace.fromTangentSpace _ (mfderiv I 𝓘(ℝ, 𝔸) ρ 1 (A' x v)))
    {g : C^∞⟮J, M; I, G⟯} {g' : GaugeTransformation J M S} (hg : ∀ x, g' x = ρ (g x)) :
    g'.Carries B B' ↔ LieGroup.gaugeTransform I J A g = A' :=
  SharedLemmasB.carries_iff_gaugeTransform_eq hρ hi hB hB' hg

end LieGroup

end

end Gauge.GaugeEquivalenceSanity
