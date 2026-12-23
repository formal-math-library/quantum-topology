import Canon.Geometry.Manifold.ChernSimons.FlatValues
import Mathlib.LinearAlgebra.UnitaryGroup

open scoped Manifold ContDiff Matrix

namespace ChernSimons

variable {𝔤 ι : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [Fintype ι]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The Lie algebra `𝔤` is `𝔰𝔲(2)` through `ρ`: `ρ` is real-linear, carries the bracket of `𝔤` to
the commutator of matrices, is injective, and its range is exactly the `2 × 2` complex matrices
that are skew-Hermitian with trace zero. Freed takes `G = SU(n)` with Lie algebra `𝔰𝔲(n)`
(here `n = 2`, as chosen in §6).
See more: Freed, Remarks on Chern–Simons theory, arXiv:0808.2507v2, §2, pdf p. 5.

Catalogue: qt-con-gauge-classes-of-flat-su-2-connections. -/
def IsSU2Frame (ρ : 𝔤 →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  (∀ X Y : 𝔤, ρ ⁅X, Y⁆ = ρ X * ρ Y - ρ Y * ρ X) ∧ Function.Injective ρ ∧
    Set.range ρ = {X | Xᴴ = -X ∧ X.trace = 0}

/-- The matrix `A_x(u) ∈ Mat₂(ℂ)` of a field `A` given by its coordinates in the basis `e` of `𝔤`:
`ρ(Σ_a (A_x u)_a e_a)`. Freed treats a connection as a `𝔤`-valued 1-form, here read as a matrix
through `ρ`. Under `IsSU2Frame ρ` the value is such a matrix; without it, it is the image under
whatever `ρ` is given.
See more: Freed, Remarks on Chern–Simons theory, arXiv:0808.2507v2, §2, pdf p. 5.

Catalogue: qt-con-gauge-classes-of-flat-su-2-connections. -/
noncomputable def fieldMatrix (e : Module.Basis ι ℝ 𝔤) (ρ : 𝔤 →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ)
    (A : ∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] (ι → ℝ)) (x : M) (u : TangentSpace (𝓡 3) x) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  ρ (e.equivFun.symm (A x u))

/-- `g` is a gauge transformation carrying the field `A` to the field `A'`: `g : M → SU(2)`,
written as `2 × 2` arrays, is smooth, each `g x` lies in `SU(2)`, and at every point and on every
tangent vector `A' = g⁻¹Ag + g⁻¹dg`, read through the matrices of the fields, with `dg` the
differential of `g` as a map into the arrays. Freed describes the gauge group as maps `X → G`
acting on connections by this formula; the text does not say which maps `X → G` form the group;
smooth ones are taken.
See more: Freed, Remarks on Chern–Simons theory, arXiv:0808.2507v2, §2, pdf p. 6.

Catalogue: qt-con-gauge-classes-of-flat-su-2-connections. -/
def IsGaugeTransform (e : Module.Basis ι ℝ 𝔤) (ρ : 𝔤 →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ)
    (g : M → Fin 2 → Fin 2 → ℂ) (A A' : ∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] (ι → ℝ)) :
    Prop :=
  ContMDiff (𝓡 3) 𝓘(ℝ, Fin 2 → Fin 2 → ℂ) ∞ g ∧
    (∀ x : M, Matrix.of (g x) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
    ∀ (x : M) (u : TangentSpace (𝓡 3) x), fieldMatrix e ρ A' x u =
      (Matrix.of (g x))⁻¹ * fieldMatrix e ρ A x u * Matrix.of (g x) +
        (Matrix.of (g x))⁻¹ *
          Matrix.of (mfderiv (𝓡 3) 𝓘(ℝ, Fin 2 → Fin 2 → ℂ) g x u : Fin 2 → Fin 2 → ℂ)

/-- The field `A'` is the image of `A` under some gauge transformation `g : M → SU(2)`
(`IsGaugeTransform`). Freed: connections related in this way are gauge equivalent.
See more: Freed, Remarks on Chern–Simons theory, arXiv:0808.2507v2, §2, pdf p. 6.

Catalogue: qt-con-gauge-classes-of-flat-su-2-connections. -/
def GaugeEquivalent (e : Module.Basis ι ℝ 𝔤) (ρ : 𝔤 →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ)
    (A A' : ∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] (ι → ℝ)) : Prop :=
  ∃ g : M → Fin 2 → Fin 2 → ℂ, IsGaugeTransform e ρ g A A'

variable (M) in
/-- `M_X`: the equivalence classes of flat `SU(2)` fields on `M`. The flat fields are those of
`IsFlatField e` (smooth, with curvature `dA(u, v) + ⁅A u, A v⁆ = 0` on every pair of tangent
vectors, in the coordinates of `e`), and two are identified when one is the
image of the other under a gauge transformation (`GaugeEquivalent`): the type is the quotient of
the flat fields by the equivalence relation that this relation generates (for a group action, the
orbits themselves). Freed denotes by `M_X` the set of gauge classes of flat `SU(2)` connections
on `X`. The frame `_hρ` fixes `G = SU(2)`; the body does not use it. Not carried: finiteness of
the set and closedness of `M`, which the text supposes for its conjecture and which are not part
of the notion; orientation plays no part in the set.
See more: Freed, Remarks on Chern–Simons theory, arXiv:0808.2507v2, §6, pdf p. 24.
Catalogue: qt-con-gauge-classes-of-flat-su-2-connections. -/
def FlatGaugeClasses (e : Module.Basis ι ℝ 𝔤) (ρ : 𝔤 →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ)
    (_hρ : IsSU2Frame ρ) : Type _ :=
  Quot fun A A' : {A : ∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] (ι → ℝ) // IsFlatField e A} ↦
    GaugeEquivalent e ρ A.1 A'.1

/-- The class in `M_X` of a flat field `A`, as in Freed's description of `M_X` as gauge classes
of flat connections.
See more: Freed, Remarks on Chern–Simons theory, arXiv:0808.2507v2, §6, pdf p. 24.
Catalogue: qt-con-gauge-classes-of-flat-su-2-connections. -/
def FlatGaugeClasses.mk {e : Module.Basis ι ℝ 𝔤} {ρ : 𝔤 →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ}
    {hρ : IsSU2Frame ρ} (A : ∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] (ι → ℝ))
    (hA : IsFlatField e A) : FlatGaugeClasses M e ρ hρ :=
  Quot.mk _ ⟨A, hA⟩

/-- The field `A` is irreducible: every gauge transformation that fixes `A` takes its values in
the centre `{1, −1}` of `SU(2)`. Freed refers to irreducible connections and does not
define the word; the reading here is the usual one for `SU(2)` (the stabiliser of `A` in the gauge
group is the centre-valued maps); no printed definition is quoted for it.
See more: Freed, Remarks on Chern–Simons theory, arXiv:0808.2507v2, §6, pdf p. 24.

Catalogue: qt-con-irreducible-gauge-classes-of-flat-su-2-connections. -/
def IsIrreducibleField (e : Module.Basis ι ℝ 𝔤) (ρ : 𝔤 →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ)
    (A : ∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] (ι → ℝ)) : Prop :=
  ∀ g : M → Fin 2 → Fin 2 → ℂ, IsGaugeTransform e ρ g A A →
    ∀ x : M, Matrix.of (g x) = 1 ∨ Matrix.of (g x) = -1

variable (M) in
/-- `M⁰_X ⊆ M_X`: the classes of the irreducible flat `SU(2)` fields, that is the classes that
have an irreducible representative (`IsIrreducibleField`). In Freed this is the subset of `M_X`
cut out by irreducibility. Non-emptiness is an assumption of Freed's conjecture and is not
carried here. That irreducibility of one representative gives it for all is not proved here.
See more: Freed, Remarks on Chern–Simons theory, arXiv:0808.2507v2, §6, pdf p. 24.
Catalogue: qt-con-irreducible-gauge-classes-of-flat-su-2-connections. -/
def irreducibleFlatGaugeClasses (e : Module.Basis ι ℝ 𝔤)
    (ρ : 𝔤 →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ) (hρ : IsSU2Frame ρ) :
    Set (FlatGaugeClasses M e ρ hρ) :=
  {c | ∃ (A : ∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] (ι → ℝ)) (hA : IsFlatField e A),
    IsIrreducibleField e ρ A ∧ FlatGaugeClasses.mk A hA = c}

end ChernSimons
