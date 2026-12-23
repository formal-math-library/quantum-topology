/-
Tests for the Donaldson invariants of a closed oriented four-manifold.
-/
import Canon.AlgebraicTopology.TQFT.Donaldson
import Canon.Lemmas.ComplementaryLemmas.AdjointStar
import Canon.Lemmas.ComplementaryLemmas.ReducibleCokernel
import Canon.Lemmas.ComplementaryLemmas.SphereMonopole
import Canon.Lemmas.FloerApplications.Taubes.ConstantTransport
import Canon.Lemmas.FloerApplications.Taubes.Signs.Reordering
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.TransportChange
import Canon.Lemmas.Gauge.MatrixBundle.ChernWeil
import Canon.Lemmas.Gauge.MatrixBundle.CovariantComplex
import Canon.Lemmas.Gauge.MatrixBundle.EnergyIdentity
import Canon.Gauge.MatrixBundle.Sanity
import Canon.Manifold.SelfDual.Sanity

/-!
# Tests for Donaldson invariants

The sections of the Chern–Simons line bundle of a surface are changed by phases under gauge
transformations and vanish at some connections.  The operator whose kernel is the tangent space of
the moduli space is linear and maps one-forms with values in the adjoint bundle to pairs of a
function and a self-dual form, and its index fixes the number of surfaces.

There is at most one Donaldson invariant; it is symmetric, and it changes its sign with the
orientation of the moduli space.  The empty manifold has the invariant `1` or `-1`.  Without
instantons the invariant is zero.  The anti-self-dual connections that are counted are irreducible,
so the product bundle has no invariant of degree zero.
-/

noncomputable section

namespace ComplementaryLemmas.Donaldson

open Gauge Matrix Set SingularInstanton
open scoped Manifold ContDiff Matrix.Norms.L2Operator Topology

section LineSection

variable {S : BordismB.ClosedOrientedManifold 2} (s : LineSection S)
  {a : Connection (𝓡 2) S.carrier (specialUnitaryGroup (Fin 2) ℂ)} {ξ : SurfaceForm S 0}
  (hξ : ξ ∈ lieAlgebraForms (𝓡 2) S.carrier (specialUnitaryGroup (Fin 2) ℂ) 0)

omit hξ in
theorem add_smul_eq {b c : SurfaceForm S 1} {t : ℝ} (h : ∀ x v, t • c x v = 0) : b + t • c = b :=
  funext fun x => ContinuousAlternatingMap.ext fun v =>
    (congrArg (b x v + ·) (h x v)).trans (add_zero _)

include hξ

/-- **Gauge transformations change a section by phases**: the derivative of its absolute value along
`d_a ξ` is zero. -/
theorem hasDerivAt_norm_sq :
    HasDerivAt (fun t : ℝ => ‖s.toFun (a.toFun + t • a.covariantExtDeriv ξ)‖ ^ 2) 0 0 := by
  convert (s.hasDerivAt a ξ hξ).norm_sq using 1
  rw [add_smul_eq fun x v => zero_smul ℝ _, Complex.inner]
  have h : ∀ (r : ℝ) (z : ℂ), (Complex.I / (4 * Real.pi) * r * z *
      (starRingEnd ℂ) z).re = 0 := fun r z => by
    have : Complex.I / (4 * Real.pi) * r * z * (starRingEnd ℂ) z =
        ((r / (4 * Real.pi) * Complex.normSq z : ℝ) : ℂ) * Complex.I := by
      push_cast
      rw [Complex.normSq_eq_conj_mul_self]
      ring
    rw [this, Complex.re_ofReal_mul, Complex.I_re, mul_zero]
  rw [h, mul_zero]

/-- A section vanishes at a connection with an infinitesimal symmetry that acts on the fibre of the
line bundle. -/
theorem lineSection_eq_zero (h : a.covariantExtDeriv ξ = 0) (hne : anomaly a.toFun ξ ≠ 0) :
    s.toFun a.toFun = 0 := by
  have h1 := s.hasDerivAt a ξ hξ
  have h2 (t : ℝ) : a.toFun + t • a.covariantExtDeriv ξ = a.toFun :=
    add_smul_eq fun x v => by rw [h]; exact smul_zero t
  simp only [h2] at h1
  have h3 := h1.unique (hasDerivAt_const _ _)
  have h4 : (Complex.I / (4 * Real.pi) * anomaly a.toFun ξ : ℂ) ≠ 0 :=
    mul_ne_zero (div_ne_zero Complex.I_ne_zero (by simp [Real.pi_ne_zero])) (by exact_mod_cast hne)
  exact (mul_eq_zero.1 h3).resolve_left h4

omit hξ

/-- **This happens on the sphere**, at a connection that splits the bundle into line bundles of
degree one and minus one.  So no section on the sphere is nowhere zero. -/
theorem exists_lineSection_eq_zero :
    ∃ a : Connection (𝓡 2) (BordismB.ClosedOrientedManifold.sphere 2).carrier
        (specialUnitaryGroup (Fin 2) ℂ),
      ∀ s : LineSection (BordismB.ClosedOrientedManifold.sphere 2), s.toFun a.toFun = 0 := by
  obtain ⟨a, ξ, hξ, h, hne⟩ := exists_reducible_sphere
  exact ⟨a, fun s => lineSection_eq_zero s hξ h hne⟩

end LineSection

section Trivialisation

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {P : MatrixBundle (𝓡 4) M (specialUnitaryGroup (Fin 2) ℂ)}
  {S : BordismB.ClosedOrientedManifold 2} {f : S.carrier → M} (τ : Trivialisation P f)

/-- The connection form `τ⁻¹ f^*A τ + τ⁻¹ dτ` may be computed over every member of the cover. -/
theorem restrict_apply (hf : ContMDiff (𝓡 2) (𝓡 4) ∞ f) (A : P.Connection) {p : S.carrier}
    {i : P.ι} (hi : f p ∈ P.baseSet i) (v : TangentSpace (𝓡 2) p) :
    τ.restrict A.form p ![v] =
      star (τ.toFun i p) * A.form i (f p) ![mfderiv (𝓡 2) (𝓡 4) f p v] * τ.toFun i p +
        star (τ.toFun i p) * NormedSpace.fromTangentSpace (τ.toFun i p)
          (mfderiv (𝓡 2) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) (τ.toFun i) p v) := by
  set j := (P.exists_mem (f p)).choose with hj
  have hj' : f p ∈ P.baseSet j := (P.exists_mem (f p)).choose_spec
  have h1 : τ.restrict A.form p ![v] =
      star (τ.toFun j p) * (A.form j (f p) ![mfderiv (𝓡 2) (𝓡 4) f p v] * τ.toFun j p) +
        star (τ.toFun j p) * NormedSpace.fromTangentSpace (τ.toFun j p)
          (mfderiv (𝓡 2) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) (τ.toFun j) p v) := by
    have e : (fun k => mfderiv (𝓡 2) (𝓡 4) f p (![v] k)) = ![mfderiv (𝓡 2) (𝓡 4) f p v] :=
      funext fun k => by fin_cases k; rfl
    refine Eq.trans ?_ (congrArg (fun u => star (τ.toFun j p) * (A.form j (f p) u * τ.toFun j p) +
      star (τ.toFun j p) * NormedSpace.fromTangentSpace (τ.toFun j p)
        (mfderiv (𝓡 2) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) (τ.toFun j) p v)) e)
    rfl
  have hU (k : P.ι) : IsOpen (f ⁻¹' P.baseSet k) := (P.isOpen_baseSet k).preimage hf.continuous
  have hτ : MDifferentiableAt (𝓡 2) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) (τ.toFun i) p :=
    ((τ.contMDiffOn i).contMDiffAt ((hU i).mem_nhds hi)).mdifferentiableAt (by simp)
  have hg : MDifferentiableAt (𝓡 4) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) (P.transition j i) (f p) :=
    ((P.contMDiffOn_transition j i).contMDiffAt (((P.isOpen_baseSet j).inter
      (P.isOpen_baseSet i)).mem_nhds ⟨hj', hi⟩)).mdifferentiableAt (by simp)
  have hf' : MDifferentiableAt (𝓡 2) (𝓡 4) f p := hf.mdifferentiableAt (by simp)
  have h2 : τ.toFun j =ᶠ[𝓝 p] (P.transition j i ∘ f) * τ.toFun i :=
    Filter.eventually_of_mem (((hU j).inter (hU i)).mem_nhds ⟨hj', hi⟩) fun q hq =>
      τ.compatible j i q hq
  have d1 := ((hg.comp p hf').hasMFDerivAt.mul' hτ.hasMFDerivAt).mfderiv
  have d2 : mfderiv (𝓡 2) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) (P.transition j i ∘ f) p v =
      mfderiv (𝓡 4) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) (P.transition j i) (f p)
        (mfderiv (𝓡 2) (𝓡 4) f p v) :=
    congrArg (fun L => L v) (mfderiv_comp p hg hf')
  have h3 : NormedSpace.fromTangentSpace (τ.toFun j p)
      (mfderiv (𝓡 2) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) (τ.toFun j) p v) =
        P.transition j i (f p) * NormedSpace.fromTangentSpace (τ.toFun i p)
          (mfderiv (𝓡 2) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) (τ.toFun i) p v) +
        NormedSpace.fromTangentSpace (P.transition j i (f p))
          (mfderiv (𝓡 4) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) (P.transition j i) (f p)
            (mfderiv (𝓡 2) (𝓡 4) f p v)) * τ.toFun i p := by
    refine (congrArg (fun L : TangentSpace (𝓡 2) p →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ => L v)
      (h2.mfderiv_eq (I := 𝓡 2) (I' := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ)))).trans ?_
    refine (congrArg (fun L : TangentSpace (𝓡 2) p →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ => L v) d1).trans
      ?_
    rw [← d2]
    rfl
  have h4 : τ.toFun j p = P.transition j i (f p) * τ.toFun i p := τ.compatible j i p ⟨hj', hi⟩
  have h5 := A.compatible j i (f p) ⟨hj', hi⟩ (mfderiv (𝓡 2) (𝓡 4) f p v)
  have h7 : P.transition i j (f p) * P.transition j i (f p) = 1 :=
    (P.transition_mul i j i (f p) ⟨⟨hi, hj'⟩, hi⟩).trans (P.transition_self i (f p) hi)
  have h6 : star (P.transition j i (f p)) = P.transition i j (f p) := by
    have h8 := (mem_unitaryGroup_iff.1 (mem_specialUnitaryGroup_iff.1
      (P.transition_mem j i (f p) ⟨hj', hi⟩)).1)
    calc star (P.transition j i (f p)) =
        P.transition i j (f p) * P.transition j i (f p) * star (P.transition j i (f p)) := by
          rw [h7, one_mul]
      _ = P.transition i j (f p) := by rw [mul_assoc, h8, mul_one]
  rw [h1, h3, h4, h5, star_mul, h6]
  simp only [mul_add, add_mul, mul_assoc]
  rw [← mul_assoc (P.transition i j (f p)) (P.transition j i (f p)), h7, one_mul]
  abel

/-- The trivialisation `σ * u` for a function `u` with values in the group. -/
def changeBy {u : S.carrier → Matrix (Fin 2) (Fin 2) ℂ}
    (hu : ContMDiff (𝓡 2) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ∞ u)
    (hm : ∀ p, u p ∈ specialUnitaryGroup (Fin 2) ℂ) : Trivialisation P f where
  toFun i p := τ.toFun i p * u p
  contMDiffOn i := (contDiff_mul (𝕜 := ℝ) (𝔸 := Matrix (Fin 2) (Fin 2) ℂ)
    (n := ∞)).contMDiff.comp_contMDiffOn ((τ.contMDiffOn i).prodMk_space hu.contMDiffOn)
  mem i p hp := mul_mem (τ.mem i p hp) (hm p)
  compatible i j p hp := by rw [τ.compatible i j p hp, mul_assoc]

/-- **Another trivialisation** gives a connection form that differs by a gauge transformation. -/
theorem restrict_changeBy (hf : ContMDiff (𝓡 2) (𝓡 4) ∞ f) (A : P.Connection)
    {u : S.carrier → Matrix (Fin 2) (Fin 2) ℂ}
    (hu : ContMDiff (𝓡 2) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ∞ u)
    (hm : ∀ p, u p ∈ specialUnitaryGroup (Fin 2) ℂ) (p : S.carrier) (v : TangentSpace (𝓡 2) p) :
    (changeBy τ hu hm).restrict A.form p ![v] =
      star (u p) * τ.restrict A.form p ![v] * u p + star (u p) *
        NormedSpace.fromTangentSpace (u p)
          (mfderiv (𝓡 2) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) u p v) := by
  obtain ⟨i, hi⟩ := P.exists_mem (f p)
  rw [restrict_apply _ hf A hi, restrict_apply τ hf A hi]
  have hτ : MDifferentiableAt (𝓡 2) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) (τ.toFun i) p :=
    ((τ.contMDiffOn i).contMDiffAt (((P.isOpen_baseSet i).preimage hf.continuous).mem_nhds
      hi)).mdifferentiableAt (by simp)
  have hu' : MDifferentiableAt (𝓡 2) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) u p :=
    hu.mdifferentiableAt (by simp)
  have d1 := (hτ.hasMFDerivAt.mul' hu'.hasMFDerivAt).mfderiv
  have h3 : NormedSpace.fromTangentSpace ((changeBy τ hu hm).toFun i p)
      (mfderiv (𝓡 2) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ((changeBy τ hu hm).toFun i) p v) =
        τ.toFun i p * NormedSpace.fromTangentSpace (u p)
          (mfderiv (𝓡 2) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) u p v) +
        NormedSpace.fromTangentSpace (τ.toFun i p)
          (mfderiv (𝓡 2) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) (τ.toFun i) p v) * u p :=
    congrArg (fun L : TangentSpace (𝓡 2) p →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ => L v) d1
  have h4 : star (τ.toFun i p) * τ.toFun i p = 1 :=
    mem_unitaryGroup_iff'.1 (mem_specialUnitaryGroup_iff.1 (τ.mem i p hi)).1
  rw [h3, show (changeBy τ hu hm).toFun i p = τ.toFun i p * u p from rfl, star_mul]
  simp only [mul_add, add_mul, mul_assoc]
  rw [← mul_assoc (star (τ.toFun i p)) (τ.toFun i p), h4, one_mul]
  abel

end Trivialisation

section Difference

/-- **Two trivialisations** differ by a smooth function with values in the group. -/
theorem exists_eq_mul {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    [IsManifold (𝓡 4) ∞ M] {P : MatrixBundle.{0} (𝓡 4) M (specialUnitaryGroup (Fin 2) ℂ)}
    {S : BordismB.ClosedOrientedManifold 2} {f : S.carrier → M} (hf : Continuous f)
    (τ τ' : Trivialisation P f) :
    ∃ u : S.carrier → Matrix (Fin 2) (Fin 2) ℂ,
      ContMDiff (𝓡 2) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ∞ u ∧
        (∀ p, u p ∈ specialUnitaryGroup (Fin 2) ℂ) ∧
          ∀ i, ∀ p ∈ f ⁻¹' P.baseSet i, τ'.toFun i p = τ.toFun i p * u p := by
  let u : S.carrier → Matrix (Fin 2) (Fin 2) ℂ := fun p =>
    star (τ.toFun (P.exists_mem (f p)).choose p) * τ'.toFun (P.exists_mem (f p)).choose p
  have hu (i : P.ι) (p : S.carrier) (hp : f p ∈ P.baseSet i) :
      u p = star (τ.toFun i p) * τ'.toFun i p := by
    have hj := (P.exists_mem (f p)).choose_spec
    have h := mem_unitaryGroup_iff'.1 (mem_specialUnitaryGroup_iff.1
      (P.transition_mem (P.exists_mem (f p)).choose i (f p) ⟨hj, hp⟩)).1
    show star (τ.toFun (P.exists_mem (f p)).choose p) * τ'.toFun (P.exists_mem (f p)).choose p = _
    rw [τ.compatible _ i p ⟨hj, hp⟩, τ'.compatible _ i p ⟨hj, hp⟩, star_mul, mul_assoc,
      ← mul_assoc (star (P.transition _ i (f p))), h, one_mul]
  refine ⟨u, fun p => ?_, fun p => ?_, fun i p hp => ?_⟩
  · obtain ⟨i, hi⟩ := P.exists_mem (f p)
    have hU : f ⁻¹' P.baseSet i ∈ 𝓝 p := ((P.isOpen_baseSet i).preimage hf).mem_nhds hi
    have h1 : ContMDiffAt (𝓡 2) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ∞ (fun p => star (τ.toFun i p)) p :=
      (starL' ℝ : Matrix (Fin 2) (Fin 2) ℂ ≃L[ℝ] _).contDiff.contDiffAt.contMDiffAt.comp p
        ((τ.contMDiffOn i).contMDiffAt hU)
    have h2 : ContMDiffAt (𝓡 2) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ∞
        (fun p => star (τ.toFun i p) * τ'.toFun i p) p :=
      (contDiff_mul (𝕜 := ℝ) (𝔸 := Matrix (Fin 2) (Fin 2) ℂ)).contDiffAt.contMDiffAt.comp p
        (h1.prodMk_space ((τ'.contMDiffOn i).contMDiffAt hU))
    exact h2.congr_of_eventuallyEq (Filter.eventually_of_mem hU fun q hq => hu i q hq)
  · obtain ⟨i, hi⟩ := P.exists_mem (f p)
    rw [hu i p hi]
    exact mul_mem (star ⟨_, τ.mem i p hi⟩ : specialUnitaryGroup (Fin 2) ℂ).2 (τ'.mem i p hi)
  · rw [hu i p hp, ← mul_assoc, mem_unitaryGroup_iff.1 (mem_specialUnitaryGroup_iff.1
      (τ.mem i p hp)).1, one_mul]

end Difference

section Operator

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {P : MatrixBundle (𝓡 4) M (specialUnitaryGroup (Fin 2) ℂ)}
  (g : Bundle.ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : M => TangentSpace (𝓡 4) x)) (o : Manifold.Orientation (𝓡 4) M) (A : P.Connection)

/-- The pairs of a function and a self-dual form with values in the adjoint bundle are a linear
subspace. -/
theorem exists_submodule_selfDualPairs :
    ∃ F : Submodule ℝ (LocalForm P 0 × LocalForm P 2),
      (F : Set (LocalForm P 0 × LocalForm P 2)) = selfDualPairs g o := by
  refine ⟨⟨⟨⟨selfDualPairs g o, fun {s t} hs ht => ⟨add_mem hs.1 ht.1, add_mem hs.2.1 ht.2.1,
    fun i => ?_⟩⟩, ⟨zero_mem _, zero_mem _, fun i => map_zero _⟩⟩,
    fun c t ht => ⟨Submodule.smul_mem _ c ht.1, Submodule.smul_mem _ c ht.2.1, fun i => ?_⟩⟩, rfl⟩
  · exact (map_add _ _ _).trans (congrArg₂ (· + ·) (hs.2.2 i) (ht.2.2 i))
  · exact (map_smul _ _ _).trans (congrArg (c • ·) (ht.2.2 i))

/-- The operator `d_A^* + d_A^+` maps the one-forms with values in the adjoint bundle to the pairs
of a function and a self-dual form. -/
theorem deformationOperator_mem {a : LocalForm P 1} (ha : a ∈ P.adjointForms 1) :
    deformationOperator g o A a ∈ selfDualPairs g o := by
  have h2 := A.covariantExtDeriv_mem_adjointForms ha
  refine ⟨neg_mem (hodgeStar_mem_adjointForms g o
    (A.covariantExtDeriv_mem_adjointForms (hodgeStar_mem_adjointForms g o ha 3)) 0),
    Submodule.smul_mem _ _ (add_mem h2 (hodgeStar_mem_adjointForms g o h2 2)), fun i => ?_⟩
  exact (Manifold.existsUnique_selfDual_decomposition (by simp)).1

/-- The operator `d_A^* + d_A^+` is linear. -/
theorem isLinearOn_deformationOperator :
    IsLinearOn (deformationOperator g o A) (P.adjointForms 1) (selfDualPairs g o) := by
  let S : P.adjointForms 1 →ₗ[ℝ] P.adjointForms 3 :=
    { toFun u := ⟨fun i => Manifold.hodgeStar g o 3 (u.1 i), hodgeStar_mem_adjointForms g o u.2 3⟩
      map_add' u v := Subtype.ext (funext fun i => map_add _ _ _)
      map_smul' c u :=
        Subtype.ext (funext fun i => map_smul (Manifold.hodgeStar g o 3) c (u.1 i)) }
  refine ⟨⟨P.adjointForms 1, rfl, fun u v => ?_, fun c u => ?_⟩, exists_submodule_selfDualPairs g o⟩
  · have h3 : A.covariantExtDeriv (fun j => Manifold.hodgeStar g o 3 ((u + v).1 j)) =
        A.covariantExtDeriv (fun j => Manifold.hodgeStar g o 3 (u.1 j)) +
          A.covariantExtDeriv (fun j => Manifold.hodgeStar g o 3 (v.1 j)) :=
      map_add (A.covariantExtDerivLinear 3 ∘ₗ S) u v
    have h1 : A.covariantExtDeriv (u + v).1 = A.covariantExtDeriv u.1 + A.covariantExtDeriv v.1 :=
      map_add (A.covariantExtDerivLinear 1) u v
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · simp only [deformationOperator, h3, Pi.add_apply, map_add, neg_add, Prod.fst_add]
    · simp only [deformationOperator, h1, Pi.add_apply, map_add, Prod.snd_add]
  · have h3 : A.covariantExtDeriv (fun j => Manifold.hodgeStar g o 3 ((c • u).1 j)) =
        c • A.covariantExtDeriv (fun j => Manifold.hodgeStar g o 3 (u.1 j)) :=
      map_smul (A.covariantExtDerivLinear 3 ∘ₗ S) c u
    have h1 : A.covariantExtDeriv (c • u).1 = c • A.covariantExtDeriv u.1 :=
      map_smul (A.covariantExtDerivLinear 1) c u
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · simp only [deformationOperator, h3, Pi.smul_apply, map_smul, smul_neg, Prod.smul_fst]
    · simp only [deformationOperator, h1, Pi.smul_apply, map_smul, Prod.smul_snd]

end Operator

section Invariant

open PrincipalBundle

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {P : MatrixBundle (𝓡 4) M (specialUnitaryGroup (Fin 2) ℂ)}
  {o : Manifold.Orientation (𝓡 4) M}

/-- The degree is half of the index of the operator, so it is determined by the metric and the
bundle. -/
theorem degree_eq {D D' : DonaldsonData P o} (hm : D.metric = D'.metric) (hb : D.base = D'.base) :
    D.degree = D'.degree := by
  obtain ⟨F, hF⟩ := exists_submodule_selfDualPairs (P := P) D.metric o
  have h := (isLinearOn_deformationOperator D.metric o D.base).isLinearMap
  have h1 := D.isFraming
  have h2 := D'.isFraming
  rw [← hm, ← hb] at h2
  rw [IsFraming, ← hF] at h1 h2
  have h3 := h1.index_eq h h2
  have h4 := D.index_eq
  have h5 := D'.index_eq
  omega

variable [T2Space M] [CompactSpace M] {D : DonaldsonData P o}

/-- There is at most one Donaldson invariant. -/
theorem isInvariant_unique {q q' : MultilinearMap ℤ (fun _ : Fin D.degree => SecondHomology M) ℤ}
    (h : D.IsInvariant q) (h' : D.IsInvariant q') : q = q' := by
  ext v
  obtain ⟨C, n, hC, rfl⟩ := h.2 v
  rw [h.1 C n hC, h'.1 C n hC]

omit [T2Space M] [CompactSpace M] in
theorem points_permute (C : D.Cut) (σ : Equiv.Perm (Fin D.degree)) :
    DonaldsonData.Cut.points (D := D) (C ∘ σ) = C.points := by
  ext A
  refine and_congr_right fun _ => ⟨fun h i => ?_, fun h i => h (σ i)⟩
  obtain ⟨i, rfl⟩ := σ.surjective i
  exact h i

omit [T2Space M] [CompactSpace M] in
theorem border_permute (C : D.Cut) (σ : Equiv.Perm (Fin D.degree)) (A : P.Connection) :
    FarFloer.Taubes.IsEvenReordering (DonaldsonData.Cut.border (D := D) (C ∘ σ) A)
      (C.border A) := by
  let π : Equiv.Perm (Fin (D.degree * 2)) :=
    finProdFinEquiv.permCongr (Equiv.prodCongrLeft fun _ : Fin 2 => σ)
  have h (i : Fin (D.degree * 2)) : (π i).divNat = σ i.divNat ∧ (π i).modNat = i.modNat := by
    have h1 := finProdFinEquiv.symm_apply_apply
      (Equiv.prodCongrLeft (fun _ : Fin 2 => σ) (finProdFinEquiv.symm i))
    exact ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩
  refine FarFloer.Taubes.isEvenReordering_of_cast rfl rfl 1 π (fun j => Fin.elim0 j)
    (fun u i => ?_) (fun i j => Fin.elim0 j) ?_
  · show _ = if ((π i).modNat : ℕ) = 0 then
      (deriv (fun t : ℝ => (C (π i).divNat).value (A.form + t • u)) 0).re else
      (deriv (fun t : ℝ => (C (π i).divNat).value (A.form + t • u)) 0).im
    rw [(h i).1, (h i).2]
    rfl
  · have h1 : Equiv.Perm.sign π = 1 := by
      rw [Equiv.Perm.sign_permCongr, Equiv.Perm.sign_prodCongrLeft, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, Int.units_sq]
    rw [Equiv.Perm.sign_one]
    exact congrArg (fun s : ℤˣ => (s : ℤ) * (1 : ℤˣ)) h1

omit [T2Space M] [CompactSpace M] in
theorem connection_eq {A B : P.Connection} (h : A.form = B.form) : A = B := by
  cases A
  cases B
  cases h
  rfl

omit [T2Space M] [CompactSpace M] in
/-- Another framing at the end of the path changes the sign by the relative sign. -/
theorem hasSign_of_relSign {C C' : D.Cut} {A : P.Connection} {s : ℤ} (h : C.HasSign A s)
    (hC : IsFraming D.metric o A (C.border A)) (hC' : IsFraming D.metric o A (C'.border A))
    (hr : relSign (deformationOperator D.metric o A) (P.adjointForms 1) (selfDualPairs D.metric o)
      (continuousForms P) (C.border A) (C'.border A) = 1) : C'.HasSign A s := by
  obtain ⟨c, hc, ht⟩ := h
  have h1 : c 1 = A := connection_eq ((hc 1).trans (funext fun i => funext fun x =>
    ContinuousAlternatingMap.ext fun v => by
      show (1 - 1 : ℝ) • D.base.form i x v + (1 : ℝ) • A.form i x v = A.form i x v
      rw [sub_self, zero_smul, one_smul, zero_add]))
  subst h1
  obtain ⟨F, hF⟩ := exists_submodule_selfDualPairs (P := P) D.metric o
  have hl := (isLinearOn_deformationOperator D.metric o (c 1)).isLinearMap
  refine ⟨c, hc, ?_⟩
  rw [IsFraming] at hC hC'
  rw [← hF] at hC hC' hr ht ⊢
  have h1 := FloerAnalysis.Orientation.transportSign_change_right
    (D := fun t => deformationOperator D.metric o (c t)) hl hC hC' ht
  beta_reduce at h1
  rw [hr, mul_one] at h1
  exact h1

/-- **The invariant is symmetric**: it is the polar form of a polynomial. -/
theorem isInvariant_symmetric {q : MultilinearMap ℤ (fun _ : Fin D.degree => SecondHomology M) ℤ}
    (h : D.IsInvariant q) (v : Fin D.degree → SecondHomology M) (σ : Equiv.Perm (Fin D.degree)) :
    q (fun i => v (σ i)) = q v := by
  obtain ⟨C, n, hC, rfl⟩ := h.2 v
  rw [h.1 C n hC]
  obtain ⟨F, hF⟩ := exists_submodule_selfDualPairs (P := P) D.metric o
  have hf (A : P.Connection) (hA : A ∈ C.points) :
      IsFraming D.metric o A (DonaldsonData.Cut.border (D := D) (C ∘ σ) A) := by
    have h1 := hC.1.1 A hA
    rw [IsFraming, ← hF] at h1 ⊢
    exact (border_permute C σ A).isFraming h1
  refine h.1 (C ∘ σ) n ⟨⟨fun A hA => hf A (points_permute C σ ▸ hA),
    fun k x P' A' hx hP hP' hA' => ?_⟩, ?_⟩
  · obtain ⟨i, hi⟩ := hC.1.2 k x P' A' hx hP hP' hA'
    obtain ⟨i, rfl⟩ := σ.surjective i
    exact ⟨i, hi⟩
  · obtain ⟨m, A, s, hA, hB, hn⟩ := hC.2
    refine ⟨m, A, s, fun j => ⟨(points_permute C σ).symm ▸ (hA j).1,
      hasSign_of_relSign (hA j).2 (hC.1.1 _ (hA j).1) (hf _ (hA j).1) ?_⟩,
      fun B hB' => hB B (points_permute C σ ▸ hB'), hn⟩
    have hl := (isLinearOn_deformationOperator D.metric o (A j)).isLinearMap
    have h1 := hC.1.1 _ (hA j).1
    rw [IsFraming, ← hF] at h1
    rw [← hF, relSign_comm hl]
    exact (border_permute C σ (A j)).relSign_eq_one hl h1

/-- The same metric with another framing `b` of the operator. -/
def reframe (D : DonaldsonData P o) (b : Border (LocalForm P 1) (LocalForm P 0 × LocalForm P 2))
    (hb : IsFraming D.metric o D.base b) (hi : b.n = b.m + 2 * D.degree) : DonaldsonData P o :=
  { D with framing := b, isFraming := hb, index_eq := hi }

/-- The sign that compares a framing with that of `D`. -/
def orientationSign (D : DonaldsonData P o)
    (b : Border (LocalForm P 1) (LocalForm P 0 × LocalForm P 2)) : ℤ :=
  relSign (deformationOperator D.metric o D.base) (P.adjointForms 1) (selfDualPairs D.metric o)
    (continuousForms P) b D.framing

variable {b : Border (LocalForm P 1) (LocalForm P 0 × LocalForm P 2)}
  (hb : IsFraming D.metric o D.base b) (hi : b.n = b.m + 2 * D.degree)

omit [T2Space M] [CompactSpace M] in
include hb hi in
theorem orientationSign_mul_self : orientationSign D b * orientationSign D b = 1 := by
  obtain ⟨F, hF⟩ := exists_submodule_selfDualPairs (P := P) D.metric o
  have hl := (isLinearOn_deformationOperator D.metric o D.base).isLinearMap
  have h1 := D.isFraming
  have h2 := D.index_eq
  rw [IsFraming, ← hF] at hb h1
  rw [orientationSign, ← hF]
  nth_rw 2 [relSign_comm hl]
  rw [relSign_mul hl hb h1 hb (by omega) (by omega)]
  exact relSign_self hb (P.adjointForms 1).zero_mem F.zero_mem hl.map_zero

theorem isCount_reframe {C : D.Cut} {n : ℤ} (h : C.IsCount n) :
    DonaldsonData.Cut.IsCount (D := reframe D b hb hi) C (orientationSign D b * n) := by
  obtain ⟨hC, m, A, s, hA, hB, rfl⟩ := h
  refine ⟨⟨hC.1, hC.2⟩, m, A, fun j => orientationSign D b * s j,
    fun j => ⟨(hA j).1, ?_⟩, hB, Finset.mul_sum _ _ _⟩
  obtain ⟨c, hc, ht⟩ := (hA j).2
  have h0 : c 0 = D.base := connection_eq ((hc 0).trans (funext fun i => funext fun x =>
    ContinuousAlternatingMap.ext fun v => by
      show (1 - 0 : ℝ) • D.base.form i x v + (0 : ℝ) • (A j).form i x v = D.base.form i x v
      rw [sub_zero, zero_smul, one_smul, add_zero]))
  obtain ⟨F, hF⟩ := exists_submodule_selfDualPairs (P := P) D.metric o
  have hl := (isLinearOn_deformationOperator D.metric o D.base).isLinearMap
  have h1 := D.isFraming
  refine ⟨c, hc, ?_⟩
  rw [IsFraming, ← hF] at hb h1
  rw [orientationSign]
  show TransportSign (fun t => deformationOperator D.metric o (c t)) (P.adjointForms 1)
    (selfDualPairs D.metric o) (continuousForms P) b (C.border (A j)) _
  rw [← hF] at ht ⊢
  rw [← h0] at hl hb h1 ⊢
  exact FloerAnalysis.Orientation.transportSign_change_left
    (D := fun t => deformationOperator D.metric o (c t)) hl hb h1 ht

/-- **Two framings** give the same invariant up to the sign that compares them. -/
theorem isInvariant_reframe {q : MultilinearMap ℤ (fun _ : Fin D.degree => SecondHomology M) ℤ}
    (h : D.IsInvariant q) : (reframe D b hb hi).IsInvariant (orientationSign D b • q) := by
  have h1 := orientationSign_mul_self hb hi
  refine ⟨fun C n hC => ?_, fun v => ?_⟩
  · obtain ⟨F, hF⟩ := exists_submodule_selfDualPairs (P := P) D.metric o
    have hl := (isLinearOn_deformationOperator D.metric o D.base).isLinearMap
    have h2 : orientationSign (reframe D b hb hi) D.framing = orientationSign D b := by
      show relSign (deformationOperator D.metric o D.base) (P.adjointForms 1)
        (selfDualPairs D.metric o) (continuousForms P) D.framing b = _
      rw [orientationSign, ← hF]
      exact relSign_comm hl
    have h3 := h.1 _ _ (isCount_reframe (D := reframe D b hb hi) D.isFraming D.index_eq hC)
    rw [h2] at h3
    refine (congrArg (orientationSign D b * ·) h3).trans ?_
    rw [← mul_assoc, h1, one_mul]
  · obtain ⟨C, n, hC, hv⟩ := h.2 v
    exact ⟨_, _, isCount_reframe hb hi hC, hv⟩

omit [T2Space M] [CompactSpace M] in
theorem neg_mem_continuousForms :
    ∀ q ∈ continuousForms P, (fun u => -q u) ∈ continuousForms P :=
  fun _ hq c hc => (hq c hc).neg

/-- **Reversing the orientation** of the moduli space reverses the invariant. -/
theorem isInvariant_neg {q : MultilinearMap ℤ (fun _ : Fin D.degree => SecondHomology M) ℤ}
    (h : D.IsInvariant q) (i : Fin D.framing.n) :
    (reframe D (D.framing.negRow i) (D.isFraming.negRow neg_mem_continuousForms i)
      D.index_eq).IsInvariant (-q) := by
  have h1 := isInvariant_reframe (D.isFraming.negRow neg_mem_continuousForms i) D.index_eq h
  obtain ⟨F, hF⟩ := exists_submodule_selfDualPairs (P := P) D.metric o
  have h2 : orientationSign D (D.framing.negRow i) = -1 :=
    relSign_negRow D.isFraming neg_mem_continuousForms (P.adjointForms 1).zero_mem
      (hF ▸ F.zero_mem) (isLinearOn_deformationOperator D.metric o D.base).isLinearMap.map_zero i
  rwa [h2, neg_one_smul] at h1

/-- **The points of a regular cut are irreducible**: they have no parallel section of the adjoint
bundle but zero. -/
theorem eq_zero_of_isRegular {C : D.Cut} (hC : C.IsRegular) {A : P.Connection} (hA : A ∈ C.points)
    {ξ : LocalForm P 0} (hξ : ξ ∈ P.adjointForms 0) (h : A.covariantExtDeriv ξ = 0) : ξ = 0 := by
  obtain ⟨⟨a, p⟩, ⟨ha, hs⟩, -⟩ := (hC.1 A hA).2.2.2.2 (ξ, 0)
    ⟨hξ, zero_mem _, fun i => map_zero _⟩ 0
  have : IsEmpty (Fin (C.border A).m) := inferInstanceAs (IsEmpty (Fin 0))
  have h1 : deformationOperator D.metric o A a = (ξ, 0) := by
    refine Eq.trans ?_ (congrArg Prod.fst hs)
    exact ((congrArg (_ + ·) (Fintype.sum_empty _)).trans (add_zero _)).symm
  exact eq_zero_of_codiff_eq hξ h ha (congrArg Prod.fst h1)

/-- **The product bundle has no invariant of degree zero**: it has the trivial connection, which is
anti-self-dual and reducible. -/
theorem not_isInvariant_product [Nonempty M]
    (D : DonaldsonData (MatrixBundleSanity.product (𝓡 4) M (specialUnitaryGroup (Fin 2) ℂ)) o)
    (hD : D.degree = 0) (q : MultilinearMap ℤ (fun _ : Fin D.degree => SecondHomology M) ℤ) :
    ¬ D.IsInvariant q := by
  intro h
  obtain ⟨C, n, hC, -⟩ := h.2 0
  let A := MatrixBundleSanity.ofForm
    (Gauge.Connection.trivial (𝓡 4) M (specialUnitaryGroup (Fin 2) ℂ))
  have hA : A ∈ C.points := by
    refine ⟨fun i x hx => ?_, fun i => absurd i.2 (by omega)⟩
    have h1 : A.curvature i x = 0 := MatrixBundleSanity.isFlat_trivial i x hx
    rw [h1, hodgeStar_congr_point D.metric o 2 (ζ := 0) h1, map_zero, Pi.zero_apply, neg_zero]
  let η : lieAlgebraForms (𝓡 4) M (specialUnitaryGroup (Fin 2) ℂ) 0 :=
    ⟨fun x => ContinuousAlternatingMap.constOfIsEmpty ℝ _ _ !![Complex.I, 0; 0, -Complex.I],
      Manifold.isSmoothForm_constOfIsEmpty_const _,
      fun _ _ => Submodule.subset_span ConnectionSanity.diag_mem_lieAlgebra⟩
  let ξ := (MatrixBundleSanity.formsEquiv (I := 𝓡 4) (M := M)
    (G := specialUnitaryGroup (Fin 2) ℂ) 0).symm η
  have hξ : A.covariantExtDeriv ξ.1 = 0 := by
    funext i
    refine (MatrixBundleSanity.covariantExtDeriv_ofForm _ ξ.1).trans ?_
    show Manifold.extDeriv (𝓡 4) η.1 + Manifold.wedgeOne (𝓡 4) (Gauge.commutator _) 0 η.1 = 0
    rw [Manifold.wedgeOne_zero_left, add_zero]
    exact Manifold.extDeriv_constOfIsEmpty_const _
  have h1 := eq_zero_of_isRegular hC.1 hA ξ.2 hξ
  obtain ⟨x⟩ := ‹Nonempty M›
  exact Complex.I_ne_zero (congrArg (fun ζ : LocalForm
    (MatrixBundleSanity.product (𝓡 4) M (specialUnitaryGroup (Fin 2) ℂ)) 0 =>
      ζ PUnit.unit x ![] 0 0) h1)

/-- The second Chern number of a bundle with an anti-self-dual connection is not negative. -/
theorem nonneg_of_isAntiSelfDual {g : Bundle.ContMDiffRiemannianMetric (𝓡 4) ∞
      (EuclideanSpace ℝ (Fin 4)) (fun x : M => TangentSpace (𝓡 4) x)} {k : ℤ}
    (hk : P.HasSecondChernNumber o k) {A : P.Connection} (hA : A.IsAntiSelfDual g o) : 0 ≤ k := by
  let _ : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  have h1 := hk.integral_eq A
  rw [A.integral_traceFormSq_eq_integral_curvatureDensity g hA] at h1
  have h2 : 0 ≤ 8 * Real.pi ^ 2 * (k : ℝ) := h1 ▸ MeasureTheory.integral_nonneg fun x =>
    A.curvatureDensity_nonneg g x
  have h3 : (0 : ℝ) ≤ k := nonneg_of_mul_nonneg_right h2 (by positivity)
  exact_mod_cast h3

/-- **No instantons.**  If the second Chern number of the bundle is negative there are no
anti-self-dual connections, and the invariant is zero. -/
theorem isInvariant_zero {k : ℤ} (hk : P.HasSecondChernNumber o k) (hk0 : k < 0)
    (hS : ∀ v : SecondHomology M, ∃ V : Divisor P, V.homologyClass = v) : D.IsInvariant 0 := by
  have h1 (C : D.Cut) (A : P.Connection) : A ∉ C.points := fun hA =>
    absurd (nonneg_of_isAntiSelfDual hk hA.1) (not_le.2 hk0)
  refine ⟨fun C n hC => ?_, fun v => ?_⟩
  · obtain ⟨m, A, s, hA, -, rfl⟩ := hC.2
    exact (Finset.sum_eq_zero fun j _ => absurd (hA j).1 (h1 C (A j))).symm
  · choose V hV using hS
    refine ⟨fun i => V (v i), 0, ⟨⟨fun A hA => absurd hA (h1 _ A),
      fun l x P' A' _ hl hP' hA' => ?_⟩, 0, Fin.elim0, Fin.elim0, fun j => j.elim0,
        fun B hB => absurd hB (h1 _ B), rfl⟩, funext fun i => hV (v i)⟩
    have h2 := nonneg_of_isAntiSelfDual hP' hA'
    have h3 := hl.unique hk
    omega

end Invariant

section Empty

open PrincipalBundle

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M] [IsEmpty M]
  {P : MatrixBundle (𝓡 4) M (specialUnitaryGroup (Fin 2) ℂ)}
  {o : Manifold.Orientation (𝓡 4) M} (D : DonaldsonData P o)

omit [T2Space M] [CompactSpace M] in
theorem subsingleton_localForm (k : ℕ) : Subsingleton (LocalForm P k) :=
  ⟨fun _ _ => funext fun _ => funext fun x => isEmptyElim x⟩

omit [T2Space M] [CompactSpace M] in
theorem subsingleton_connection : Subsingleton P.Connection :=
  ⟨fun _ _ => connection_eq (funext fun _ => funext fun x => isEmptyElim x)⟩

omit [T2Space M] [CompactSpace M] in
/-- Every border without unknowns and equations is a framing. -/
theorem isFraming_of_isEmpty
    (g : Bundle.ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : M => TangentSpace (𝓡 4) x)) (A : P.Connection)
    {b : Border (LocalForm P 1) (LocalForm P 0 × LocalForm P 2)} (hm : b.m = 0) (hn : b.n = 0) :
    IsFraming g o A b := by
  have h0 := subsingleton_localForm (P := P) 0
  have h1 := subsingleton_localForm (P := P) 1
  have h2 := subsingleton_localForm (P := P) 2
  have h3 : IsEmpty (Fin b.m) := ⟨fun j => absurd j.2 (by omega)⟩
  have h4 : IsEmpty (Fin b.n) := ⟨fun j => absurd j.2 (by omega)⟩
  refine ⟨fun j => isEmptyElim j, fun i => isEmptyElim i, fun _ _ _ _ => Subsingleton.elim _ _,
    fun _ _ _ => Subsingleton.elim _ _, fun f _ y => ⟨(0, 0), ⟨(P.adjointForms 1).zero_mem, ?_⟩,
      fun x _ => Subsingleton.elim _ _⟩⟩
  exact Subsingleton.elim _ _

omit [T2Space M] [CompactSpace M] in
theorem gaugeEquivalent_of_isEmpty (A B : P.Connection) : GaugeEquivalent A B :=
  ⟨⟨fun _ _ _ => 1, fun _ _ x => isEmptyElim x, fun _ _ x => isEmptyElim x,
    fun _ _ x => isEmptyElim x, fun _ _ x => isEmptyElim x, fun _ _ _ _ x => isEmptyElim x⟩,
    fun _ x => isEmptyElim x⟩

/-- **The empty manifold** has the invariant `1` or `-1`, according to the orientation, and its
degree is zero. -/
theorem exists_isInvariant_of_isEmpty :
    D.degree = 0 ∧ ∃ (n : ℤ) (q : MultilinearMap ℤ (fun _ : Fin D.degree => SecondHomology M) ℤ),
      (n = 1 ∨ n = -1) ∧ D.IsInvariant q ∧ ∀ v, q v = n := by
  have hc : Subsingleton P.Connection := subsingleton_connection
  obtain ⟨F, hF⟩ := exists_submodule_selfDualPairs (P := P) D.metric o
  have hl := (isLinearOn_deformationOperator D.metric o D.base).isLinearMap
  have h1 := D.isFraming
  let e : Border (LocalForm P 1) (LocalForm P 0 × LocalForm P 2) :=
    ⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩
  have he : IsFraming D.metric o D.base e := isFraming_of_isEmpty D.metric D.base rfl rfl
  rw [IsFraming, ← hF] at h1 he
  have h2 : D.framing.n + 0 = 0 + D.framing.m := h1.index_eq hl he
  have hd : D.degree = 0 := by
    have := D.index_eq
    omega
  have hi : IsEmpty (Fin D.degree) := ⟨fun j => absurd j.2 (by omega)⟩
  let C₀ : D.Cut := fun i => isEmptyElim i
  have hC (C : D.Cut) : C = C₀ := funext fun i => isEmptyElim i
  have hb : IsFraming D.metric o D.base (C₀.border D.base) :=
    isFraming_of_isEmpty D.metric D.base rfl (by show D.degree * 2 = 0; omega)
  rw [IsFraming, ← hF] at hb
  let n : ℤ := relSign (deformationOperator D.metric o D.base) (P.adjointForms 1)
    (F : Set (LocalForm P 0 × LocalForm P 2)) (continuousForms P) D.framing (C₀.border D.base)
  have hs : C₀.HasSign D.base n := by
    have h0 := subsingleton_localForm (P := P) 1
    refine ⟨fun _ => D.base, fun t => Subsingleton.elim _ _, ?_⟩
    rw [← hF]
    exact FarFloer.Taubes.transportSign_const hl hb
  have hp (A : P.Connection) : A ∈ C₀.points :=
    ⟨fun _ x => isEmptyElim x, fun i => isEmptyElim i⟩
  have hcount : C₀.IsCount n := by
    refine ⟨⟨fun A _ => isFraming_of_isEmpty D.metric A rfl (by show D.degree * 2 = 0; omega),
      fun k x _ _ hx => absurd (Multiset.eq_zero_of_forall_notMem fun a => isEmptyElim a) hx⟩,
      1, fun _ => D.base, fun _ => n, fun _ => ⟨hp _, hs⟩, fun B _ => ⟨0,
        gaugeEquivalent_of_isEmpty _ _, fun j _ => Subsingleton.elim _ _⟩, by simp⟩
  have huniq (n' : ℤ) (h : C₀.IsCount n') : n' = n := by
    obtain ⟨-, m, A, s, hA, hB, rfl⟩ := h
    obtain ⟨j, -, hj⟩ := hB D.base (hp _)
    rw [Fintype.sum_eq_single j fun k hk => absurd (hj k (gaugeEquivalent_of_isEmpty _ _)) hk]
    obtain ⟨c, -, ht⟩ := (hA j).2
    obtain ⟨c', -, ht'⟩ := hs
    obtain rfl : c = c' := Subsingleton.elim _ _
    obtain h3 : A j = D.base := Subsingleton.elim _ _
    rw [h3] at ht
    exact ht.eq_sign ht'
  refine ⟨hd, n, MultilinearMap.constOfIsEmpty ℤ _ n, Int.isUnit_iff.1 (isUnit_relSign hl h1 hb),
    ⟨fun C n' h => (huniq n' (hC C ▸ h)).symm, fun v => ⟨C₀, n, hcount, funext fun i =>
      isEmptyElim i⟩⟩, fun v => rfl⟩

omit [T2Space M] [CompactSpace M] in
/-- The border with one unknown `p` and the equation `p = y` is a framing, too. -/
theorem isFraming_unit_of_isEmpty
    (g : Bundle.ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : M => TangentSpace (𝓡 4) x)) (A : P.Connection) :
    IsFraming g o A ⟨1, 1, 0, 0, 1⟩ := by
  have h0 := subsingleton_localForm (P := P) 0
  have h1 := subsingleton_localForm (P := P) 1
  have h2 := subsingleton_localForm (P := P) 2
  obtain ⟨F, hF⟩ := exists_submodule_selfDualPairs (P := P) g o
  refine ⟨fun j => hF ▸ F.zero_mem, fun i c _ => continuous_const, fun _ _ _ _ => (add_zero _).symm,
    fun c _ _ => (smul_zero c).symm, fun f _ y => ⟨(0, y), ⟨(P.adjointForms 1).zero_mem,
      Prod.ext (Subsingleton.elim _ _) ?_⟩, fun x hx => Prod.ext (Subsingleton.elim _ _) ?_⟩⟩
  · exact (zero_add _).trans (Matrix.one_mulVec y)
  · exact ((zero_add _).trans (Matrix.one_mulVec x.2)).symm.trans (congrArg Prod.snd hx.2)

/-- Both values occur: every bundle over the empty manifold has data with the invariant `1` and data
with the invariant `-1`. -/
theorem exists_donaldsonData_of_isEmpty
    (P : MatrixBundle (𝓡 4) M (specialUnitaryGroup (Fin 2) ℂ)) (o : Manifold.Orientation (𝓡 4) M)
    {n : ℤ} (hn : n = 1 ∨ n = -1) : ∃ (D : DonaldsonData P o)
      (q : MultilinearMap ℤ (fun _ : Fin D.degree => SecondHomology M) ℤ),
      D.IsInvariant q ∧ ∀ v, q v = n := by
  let g : Bundle.ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : M => TangentSpace (𝓡 4) x) :=
    { inner := fun x => isEmptyElim x
      symm := fun x => isEmptyElim x
      pos := fun x => isEmptyElim x
      isVonNBounded := fun x => isEmptyElim x
      contMDiff := fun x => isEmptyElim x }
  let A : P.Connection :=
    { form := fun _ x => isEmptyElim x
      smoothOn := fun _ x => isEmptyElim x
      mem_lieAlgebra := fun _ x => isEmptyElim x
      form_eq_zero := fun _ x => isEmptyElim x
      compatible := fun _ _ x => isEmptyElim x }
  let D : DonaldsonData P o := ⟨g, A, ⟨1, 1, 0, 0, 1⟩, isFraming_unit_of_isEmpty g A, 0, rfl⟩
  obtain ⟨-, m, q, hm, hq, hqm⟩ := exists_isInvariant_of_isEmpty D
  by_cases h : m = n
  · exact ⟨D, q, hq, h ▸ hqm⟩
  · exact ⟨_, _, isInvariant_neg hq (0 : Fin 1),
      fun v => (congrArg Neg.neg (hqm v)).trans (by omega)⟩

end Empty

end ComplementaryLemmas.Donaldson
