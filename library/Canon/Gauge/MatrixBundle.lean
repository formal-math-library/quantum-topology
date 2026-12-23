/-
Principal bundles for a matrix group given by transition functions, their connections, curvature
and the cohomology of a connection with values in the adjoint bundle.
-/
import Canon.Gauge.TwistedCohomology

/-!
# Bundles of a matrix group by transition functions

Let `G` be a group of matrices, that is, a submonoid of a real normed algebra `𝔸`, and `M` a
smooth manifold.  A principal `G`-bundle over `M` is presented by an open cover of `M` with a
local section over each member and by the functions `g i j` that compare two of them,
`s j = s i * g i j`.  In this presentation a connection is a family of local one-forms with values
in the Lie algebra, `A j = g i j⁻¹ A i g i j + g i j⁻¹ d(g i j)`, and a form with values in the
adjoint bundle is a family of local forms with `η j = g i j⁻¹ η i g i j`.

## Main definitions

* `Gauge.MatrixBundle I M G`: a bundle, given by a cover and transition functions.
* `Gauge.MatrixBundle.Connection P`: a connection on the bundle `P`.
* `Gauge.MatrixBundle.Connection.IsFlat A`: the curvature of `A` vanishes.
* `Gauge.MatrixBundle.Connection.twistedCohomology A k`: the cohomology `H^k(M; ad A)`.
-/

open Set
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace Gauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- A principal `G`-bundle over the manifold `M`, for a group `G` of matrices (a submonoid of the
normed algebra `𝔸`), presented by an open cover `baseSet i` of `M` and smooth transition
functions `transition i j` from `baseSet i ∩ baseSet j` to `G` with `g i i = 1` and
`g i j * g j k = g i k`; the local sections are related by `s j = s i * g i j`.

See more: standard textbooks
Convention: a bundle is given by one trivialising cover and its transition functions, which determine it up to isomorphism; `g i j * g j i = 1`, so the values are invertible with inverse in `G`; transition functions are not used outside their overlaps. -/
structure MatrixBundle [IsManifold I ∞ M] (G : Submonoid 𝔸) where
  /-- The index type of the cover. -/
  ι : Type w
  /-- The members of the cover. -/
  baseSet : ι → Set M
  /-- The members of the cover are open. -/
  isOpen_baseSet : ∀ i, IsOpen (baseSet i)
  /-- The members of the cover cover `M`. -/
  exists_mem : ∀ x, ∃ i, x ∈ baseSet i
  /-- The transition functions. -/
  transition : ι → ι → M → 𝔸
  /-- The transition functions are smooth on the overlaps. -/
  contMDiffOn_transition : ∀ i j,
    ContMDiffOn I 𝓘(ℝ, 𝔸) ∞ (transition i j) (baseSet i ∩ baseSet j)
  /-- The transition functions take their values in the group. -/
  transition_mem : ∀ i j, ∀ x ∈ baseSet i ∩ baseSet j, transition i j x ∈ G
  /-- The comparison of a local section with itself is `1`. -/
  transition_self : ∀ i, ∀ x ∈ baseSet i, transition i i x = 1
  /-- The cocycle condition. -/
  transition_mul : ∀ i j k, ∀ x ∈ baseSet i ∩ baseSet j ∩ baseSet k,
    transition i j x * transition j k x = transition i k x

variable {I M} {G : Submonoid 𝔸}

namespace MatrixBundle

variable (P : MatrixBundle I M G)

/-- The part of the image of the chart at `x₀` that lies over the `i`-th member of the cover, as
a set of the model space. -/
def chartDomain (i : P.ι) (x₀ : M) : Set E :=
  (extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' P.baseSet i

/-- A connection on the bundle `P`: for each member of the cover a smooth one-form on it with
values in the Lie algebra of `G`, the pull-back of the connection by the local section, with
`A j = g i j⁻¹ * A i * g i j + g i j⁻¹ * d(g i j)` on overlaps.

See more: standard textbooks
Convention: the inverse of `g i j` is `g j i`; a local form is defined on all of `M` and is zero off its member of the cover, so that two connections with the same local forms are equal; `g⁻¹ A g + g⁻¹ dg` as in `Gauge.GaugeTransformation.Carries`. -/
structure Connection where
  /-- The local connection forms. -/
  form : P.ι → (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] 𝔸
  /-- The local forms are smooth on their members of the cover. -/
  smoothOn : ∀ i x₀, ContDiffOn ℝ ∞ (Manifold.formInChartB I x₀ (form i)) (P.chartDomain i x₀)
  /-- The local forms take their values in the Lie algebra. -/
  mem_lieAlgebra : ∀ i, ∀ x ∈ P.baseSet i, ∀ v, form i x v ∈ lieAlgebra G
  /-- A local form is zero off its member of the cover. -/
  form_eq_zero : ∀ i x, x ∉ P.baseSet i → form i x = 0
  /-- The rule of change on overlaps. -/
  compatible : ∀ i j, ∀ x ∈ P.baseSet i ∩ P.baseSet j, ∀ v : TangentSpace I x,
    form j x ![v] = P.transition j i x * form i x ![v] * P.transition i j x +
      P.transition j i x * NormedSpace.fromTangentSpace (P.transition i j x)
        (mfderiv I 𝓘(ℝ, 𝔸) (P.transition i j) x v)

variable {P}

/-- The local curvature `F i = dA i + A i ∧ A i` of a connection, meant at the points of the
`i`-th member of the cover. -/
def Connection.curvature (A : P.Connection) (i : P.ι) :
    (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] 𝔸 :=
  Manifold.extDeriv I (A.form i) +
    Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ 𝔸) (A.form i) (A.form i)

/-- The connection `A` is flat: its curvature vanishes at every point, in every local
trivialisation around it.

See more: standard textbooks -/
def Connection.IsFlat (A : P.Connection) : Prop :=
  ∀ i, ∀ x ∈ P.baseSet i, A.curvature i x = 0

variable (P) in
/-- The real vector space `Ω^k(M; ad P)` of smooth forms with values in the adjoint bundle: for
each member of the cover a smooth form on it with values in the span of the Lie algebra, zero
elsewhere, with `η j = g j i * η i * g i j` on overlaps. -/
def adjointForms (k : ℕ) :
    Submodule ℝ (P.ι → (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] 𝔸) where
  carrier := {η |
    (∀ i x₀, ContDiffOn ℝ ∞ (Manifold.formInChartB I x₀ (η i)) (P.chartDomain i x₀)) ∧
    (∀ i x v, η i x v ∈ Submodule.span ℝ (lieAlgebra G)) ∧
    (∀ i x, x ∉ P.baseSet i → η i x = 0) ∧
    ∀ i j, ∀ x ∈ P.baseSet i ∩ P.baseSet j, ∀ v,
      η j x v = P.transition j i x * η i x v * P.transition i j x}
  add_mem' {η η'} h h' := ⟨fun i x₀ => by
      rw [Pi.add_apply, Manifold.formInChart_add]; exact (h.1 i x₀).add (h'.1 i x₀),
    fun i x v => Submodule.add_mem _ (h.2.1 i x v) (h'.2.1 i x v),
    fun i x hx => by
      rw [Pi.add_apply, Pi.add_apply, h.2.2.1 i x hx, h'.2.2.1 i x hx, add_zero],
    fun i j x hx v => by
      show η j x v + η' j x v = _ * (η i x v + η' i x v) * _
      rw [h.2.2.2 i j x hx v, h'.2.2.2 i j x hx v, mul_add, add_mul]⟩
  zero_mem' := ⟨fun i x₀ => by
      rw [Pi.zero_apply, Manifold.formInChart_zero]; exact contDiffOn_const,
    fun _ _ _ => Submodule.zero_mem _, fun _ _ _ => rfl, fun _ _ _ _ _ => by simp⟩
  smul_mem' c η h := ⟨fun i x₀ => by
      rw [Pi.smul_apply, Manifold.formInChart_smul]; exact (h.1 i x₀).const_smul c,
    fun i x v => Submodule.smul_mem _ c (h.2.1 i x v),
    fun i x hx => by rw [Pi.smul_apply, Pi.smul_apply, h.2.2.1 i x hx, smul_zero],
    fun i j x hx v => by
      show c • η j x v = _ * (c • η i x v) * _
      rw [h.2.2.2 i j x hx v, mul_smul_comm, smul_mul_assoc]⟩

open scoped Classical in
/-- The covariant exterior derivative `d_A η = dη + [A ∧ η]` of a form with values in the adjoint
bundle, computed on each member of the cover and zero off it. -/
def Connection.covariantExtDeriv (A : P.Connection) {k : ℕ}
    (η : P.ι → (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] 𝔸) :
    P.ι → (x : M) → TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] 𝔸 := fun i x =>
  if x ∈ P.baseSet i then
    Manifold.extDeriv I (η i) x + Manifold.wedgeOne I (commutator 𝔸) (A.form i) (η i) x
  else 0

/-- A form with values in the adjoint bundle, read in the chart at a point, is differentiable
there within the range of the model with corners. -/
theorem differentiableWithinAt_adjointForm {k : ℕ} (η : P.adjointForms k) (i : P.ι) {x : M}
    (hx : x ∈ P.baseSet i) :
    DifferentiableWithinAt ℝ (Manifold.formInChartB I x (η.1 i)) (range I) (extChartAt I x x) := by
  have hmem : extChartAt I x x ∈ P.chartDomain i x :=
    ⟨mem_extChartAt_target x, by simpa using hx⟩
  refine ((η.2.1 i x _ hmem).differentiableWithinAt (by simp)).mono_of_mem_nhdsWithin ?_
  refine Filter.inter_mem (extChartAt_target_mem_nhdsWithin x) ?_
  exact nhdsWithin_le_nhds ((continuousAt_extChartAt_symm x).preimage_mem_nhds
    ((P.isOpen_baseSet i).mem_nhds (by simpa using hx)))

/-- The covariant exterior derivative as a linear map on `Ω^k(M; ad P)`. -/
def Connection.covariantExtDerivLinear (A : P.Connection) (k : ℕ) :
    P.adjointForms k →ₗ[ℝ] (P.ι → (x : M) → TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] 𝔸) where
  toFun η := A.covariantExtDeriv η.1
  map_add' η η' := by
    funext i x
    simp only [Connection.covariantExtDeriv, Pi.add_apply, Submodule.coe_add]
    split_ifs with hx
    · have hu : UniqueDiffWithinAt ℝ (range I) (extChartAt I x x) :=
        I.uniqueDiffOn _ (mem_range_self _)
      have hd : Manifold.extDeriv I (η.1 i + η'.1 i) x =
          Manifold.extDeriv I (η.1 i) x + Manifold.extDeriv I (η'.1 i) x := by
        show extDerivWithin (Manifold.formInChartB I x (η.1 i + η'.1 i)) _ _ = _
        rw [Manifold.formInChart_add]
        exact extDerivWithin_add hu (differentiableWithinAt_adjointForm η i hx)
          (differentiableWithinAt_adjointForm η' i hx)
      rw [hd, Manifold.wedgeOne_add_right, Pi.add_apply]
      abel
    · simp
  map_smul' c η := by
    funext i x
    simp only [Connection.covariantExtDeriv, Pi.smul_apply, Submodule.coe_smul,
      Manifold.extDeriv_smul, Manifold.wedgeOne_smul_right, RingHom.id_apply]
    split_ifs <;> simp

/-- The coboundaries of degree `k`: the forms `d_A η`, and only zero in degree zero. -/
def Connection.coboundaries (A : P.Connection) :
    (k : ℕ) → Submodule ℝ (P.ι → (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] 𝔸)
  | 0 => ⊥
  | k + 1 => LinearMap.range (A.covariantExtDerivLinear k)

set_option backward.inferInstanceAs.wrap false in
/-- The cohomology `H^k(M; ad A)` of the complex `d_A` on the forms with values in the adjoint
bundle: the smooth forms `η` of degree `k` with values in `ad P` and `d_A η = 0`, modulo the
forms `d_A ζ`.

See more: standard textbooks
Convention: defined for every connection, with the meaning of cohomology for flat ones (otherwise only the coboundaries that are cocycles are divided out); the values are in the real span of `Gauge.lieAlgebra G`, which is that set itself for `SU(2)` and `SO(3)`. -/
def Connection.twistedCohomology (A : P.Connection) (k : ℕ) : Type _ :=
  LinearMap.ker (A.covariantExtDerivLinear k) ⧸
    (A.coboundaries k).comap ((P.adjointForms k).subtype ∘ₗ
      (LinearMap.ker (A.covariantExtDerivLinear k)).subtype)
deriving AddCommGroup, Module ℝ

end MatrixBundle

end Gauge
