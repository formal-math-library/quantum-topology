import Canon.Algebra.Vertex.OperatorFormalism
import Canon.Geometry.Manifold.RiemannSurface.Divisor
import Canon.Geometry.Manifold.RiemannSurface.PeriodMatrix
import Mathlib.Algebra.Star.Module
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.Binomial

open Filter Topology VertexOperator

noncomputable section

namespace FreeFermion

variable {Y A : Type*}

/-- The Majorana reality condition (7.125) for a field `ψ` on the double cover `Σ̃` with covering
involution `σ`, valued in a `*`-algebra of operators: `ψ(z)* = ψ(σ z)`. The conjugation is part of
the condition: without it the combinations (7.128) are not Majorana.
See more: Dijkgraaf thesis, Eq. (7.125), p. 147.
Catalogue: qt-def-majorana-fermion. -/
def IsMajorana [Star A] (σ : Y → Y) (ψ : Y → A) : Prop :=
  ∀ y, star (ψ y) = ψ (σ y)

variable [AddCommGroup A] [Module ℂ A] [StarAddMonoid A] [StarModule ℂ A]

/-- The first Majorana fermion of a Dirac fermion `ψ_D` on `Σ̃`:
`ψ_M^(1)(z) = (ψ_D(z) + ψ_D(σ z)*)/√2`.
See more: Dijkgraaf thesis, Eq. (7.128), p. 147.
Catalogue: qt-con-two-majorana-fermions-built-from-one-dirac-fermion-via-the-i. -/
def majoranaFst (σ : Y → Y) (ψ : Y → A) : Y → A :=
  fun y => ((Real.sqrt 2 : ℂ)⁻¹) • (ψ y + star (ψ (σ y)))

/-- The second Majorana fermion of a Dirac fermion `ψ_D` on `Σ̃`:
`ψ_M^(2)(z) = i (ψ_D(z) - ψ_D(σ z)*)/√2`.
See more: Dijkgraaf thesis, Eq. (7.128), p. 147.
Catalogue: qt-con-two-majorana-fermions-built-from-one-dirac-fermion-via-the-i. -/
def majoranaSnd (σ : Y → Y) (ψ : Y → A) : Y → A :=
  fun y => (Complex.I / Real.sqrt 2) • (ψ y - star (ψ (σ y)))

end FreeFermion

namespace Module.End

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The parity of a chiral superalgebra from its `L₀ = ω_(1)`: the even part is the sum of the
eigenspaces of integer weight `k ∈ ℕ`, the odd part of half-integer weight `k + 1/2`.
See more: Dijkgraaf thesis, §8.4, prose and eq. (8.52), pp. 166-167.
See more: Dijkgraaf–Witten, Topological gauge theories and group cohomology, §5, eq. (5.1).
Catalogue: qt-def-chiral-superalgebra. -/
def halfIntegerParity (L : Module.End ℂ V) (i : ZMod 2) : Submodule ℂ V :=
  ⨆ k : ℕ, L.eigenspace ((k : ℂ) + (i.val : ℂ) / 2)

end Module.End

namespace VertexOperator

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The super Borcherds identity for fields `Y(a, z) = ∑ a_(n) z^{-n-1}` on a super vector space
with parts `P 0, P 1`: for homogeneous `a ∈ P i`, `b ∈ P j`,
`∑ₖ C(m,k) (a_(r+k) b)_(m+n-k) =`
`∑ₖ (-1)ᵏ C(r,k) (a_(m+r-k) b_(n+k) - (-1)^{r+ij} b_(n+r-k) a_(m+k))`.
See more: Dijkgraaf thesis, §8.4, prose and eq. (8.52), pp. 166-167.
See more: Dijkgraaf–Witten, Topological gauge theories and group cohomology, §5, eq. (5.1).
Catalogue: qt-def-chiral-superalgebra. -/
def SuperBorcherdsIdentity (P : ZMod 2 → Submodule ℂ V) (Y : V →ₗ[ℂ] VertexOperator ℂ V) :
    Prop :=
  ∀ (i j : ZMod 2) (a b : V), a ∈ P i → b ∈ P j → ∀ (v : V) (m n r : ℤ),
    ∑ᶠ k : ℕ, Ring.choose (m : ℂ) k • ncoeff (Y (ncoeff (Y a) (r + k) b)) (m + n - k) v =
      ∑ᶠ k : ℕ, ((-1) ^ k * Ring.choose (r : ℂ) k) •
        (ncoeff (Y a) (m + r - k) (ncoeff (Y b) (n + k) v) -
          ((-1 : ℂ) ^ r * (-1) ^ (i.val * j.val)) •
            ncoeff (Y b) (n + r - k) (ncoeff (Y a) (m + k) v))

end VertexOperator

/-- A chiral superalgebra (`ℤ₂`-graded chiral algebra): holomorphic fields `Y(a, z)` of integer or
half-integer dimension closed under the OPE, i.e. a vertex superalgebra `(V, |0⟩, Y)` with a
conformal vector `ω` of central charge `c` as for a bosonic chiral algebra, whose `L₀ = ω_(1)` is
diagonalizable with spectrum in `ℕ/2`; fields of half-integer dimension are odd, and the Borcherds
identity carries the sign `(-1)^{|a||b|}`. With no odd part it is a bosonic chiral algebra.
See more: Dijkgraaf thesis, §8.4, prose and eq. (8.52), pp. 166-167.
See more: Dijkgraaf–Witten, Topological gauge theories and group cohomology, §5, eq. (5.1).
Catalogue: qt-def-chiral-superalgebra. -/
structure ChiralSuperalgebra (V : Type*) [AddCommGroup V] [Module ℂ V] where
  /-- The vacuum `|0⟩`. -/
  vacuum : V
  /-- The state-field map `a ↦ Y(a, z)`. -/
  field : V →ₗ[ℂ] VertexOperator ℂ V
  /-- The conformal vector `ω`, the state of `T(z)`. -/
  conformalVector : V
  /-- The central charge `c`. -/
  centralCharge : ℂ
  vacuum_ne_zero : vacuum ≠ 0
  ncoeff_field_vacuum : ∀ n : ℤ, ncoeff (field vacuum) n = if n = -1 then 1 else 0
  ncoeff_neg_one_vacuum : ∀ a : V, ncoeff (field a) (-1) vacuum = a
  ncoeff_vacuum_of_nonneg : ∀ (a : V) (n : ℤ), 0 ≤ n → ncoeff (field a) n vacuum = 0
  parity_sup : (ncoeff (field conformalVector) 1).halfIntegerParity 0 ⊔
    (ncoeff (field conformalVector) 1).halfIntegerParity 1 = ⊤
  borcherds :
    SuperBorcherdsIdentity (ncoeff (field conformalVector) 1).halfIntegerParity field
  ncoeff_one_conformalVector :
    ncoeff (field conformalVector) 1 conformalVector = (2 : ℂ) • conformalVector
  ncoeff_two_conformalVector : ncoeff (field conformalVector) 2 conformalVector = 0
  ncoeff_three_conformalVector :
    ncoeff (field conformalVector) 3 conformalVector = (centralCharge / 2) • vacuum
  ncoeff_conformalVector_of_four_le :
    ∀ j : ℤ, 4 ≤ j → ncoeff (field conformalVector) j conformalVector = 0
  translation : ∀ (a : V) (n : ℤ), ncoeff (field (ncoeff (field conformalVector) 0 a)) n =
    -(n : ℂ) • ncoeff (field a) (n - 1)

namespace VertexOperator

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The smeared current `a[f] = ∮ (dz/2πi) f(z) ∂φ(z)` of a Laurent series `f(t) = ∑ f_k t^k`
at `Q`, `J(t)` being the current `∂φ` in the coordinate `t` acting on the bras `V`. The contour is
counterclockwise in `z = 1/t`, so `a[f] = -Res_{t=0} f(t) J(t)`; on the plane `a[z^n] = a_n`.
See more: Dijkgraaf thesis, Eq. (7.99), p. 141.
Catalogue: qt-def-chiral-creation-annihilation-operators-a-f-smeared-against-a. -/
def smear (J : VertexOperator ℂ V) (f : LaurentSeries ℂ) : Module.End ℂ V :=
  -HVertexOperator.coeff (f • J) (-1)

/-- The states annihilated by `a[f]` for every `f` in `W`: the functionals `s` on the bras with
`s ∘ a[f] = 0`, i.e. `a[f]|s⟩ = 0`.
See more: Dijkgraaf thesis, p. 141-142, prose.
Catalogue: qt-def-algebraic-annihilation-characterization-of-the-chiral-state. -/
def annihilatedStates (J : VertexOperator ℂ V) (W : Submodule ℂ (LaurentSeries ℂ)) :
    Submodule ℂ (Module.Dual ℂ V) :=
  ⨅ f ∈ W, LinearMap.ker (smear J f).dualMap

end VertexOperator

/-- `F = ∑ F_n (w - x)^n` is the Laurent expansion of `g` at `x`: `F` has finitely many negative
terms and the series converges to `g` on a punctured neighbourhood of `x`.
See more: Dijkgraaf thesis, p. 141-142, prose.
Catalogue: qt-def-algebraic-annihilation-characterization-of-the-chiral-state. -/
def HasLaurentSeriesAt (g : ℂ → ℂ) (F : LaurentSeries ℂ) (x : ℂ) : Prop :=
  ∃ N : ℕ, (∀ n : ℤ, n < -N → F.coeff n = 0) ∧
    ∀ᶠ w in 𝓝[≠] x, HasSum (fun k : ℕ => F.coeff (k - N) * (w - x) ^ ((k : ℤ) - N)) (g w)

namespace RiemannSurface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]

/-- `H⁰(Σ - Q)`: the meromorphic functions on `Σ` with no poles off `Q` (poles of any finite order
at `Q`), the union of the Riemann–Roch spaces `L(n Q)`, as germs off a discrete set.
See more: Dijkgraaf thesis, Eq. (7.101), p. 142.
Catalogue: qt-def-basis-for-the-functions-holomorphic-outside-the-puncture-f-n. -/
def functionsRegularAway (Q : X) : Submodule ℂ (Germ (codiscrete X) ℂ) :=
  ⨆ n : ℕ, riemannRochSpace (Finsupp.single Q (n : ℤ))

/-- A basis `{f^(n)}` of `H⁰(Σ - Q)` adapted to the point `Q = c.point 0`, indexed by the
admissible pole orders `n`: in `z = 1/t`, `t = c.coord 0`, `f^(n)` is `z^n` up to a function regular
at `Q` and up to terms `a_m z^m` of the lower orders `m < n` that are not admissible. The source
writes no such terms, and where every order is admissible there are none. On a surface with handles
they cannot be left out: in a general coordinate the residue theorem ties them to `z^n`.
See more: Dijkgraaf thesis, Eq. (7.101), p. 142.
Catalogue: qt-def-basis-for-the-functions-holomorphic-outside-the-puncture-f-n. -/
structure PoleBasis (c : BoundaryCoordinates X 1) where
  /-- The admissible pole orders. -/
  index : Set ℕ
  /-- The basis `{f^(n)}`. -/
  basis : Module.Basis index ℂ (functionsRegularAway (c.point 0))
  /-- `f^(n)(t) - p(1/t)` is regular at `t = 0`, `p` monic of degree `n` without terms of the lower
  admissible orders. -/
  regular : ∀ n : index, ∃ (f : X → ℂ) (p : Polynomial ℂ),
    (f : Germ (codiscrete X) ℂ) = basis n ∧ p.Monic ∧ p.natDegree = n ∧
    (∀ m ∈ index, m < n → p.coeff m = 0) ∧
    _root_.MeromorphicAt (fun w => f ((c.coord 0).symm w) - p.eval w⁻¹) 0 ∧
    0 ≤ meromorphicOrderAt (fun w => f ((c.coord 0).symm w) - p.eval w⁻¹) 0

/-- The Laurent expansions in `t = c.coord 0` at `Q = c.point 0` of the functions of
`H⁰(Σ - Q)`: the smearing functions `f_-` of the annihilation condition `a[f_-]|Σ⟩ = 0`.
See more: Dijkgraaf thesis, p. 141-142, prose.
Catalogue: qt-def-algebraic-annihilation-characterization-of-the-chiral-state. -/
def laurentSubspace (c : BoundaryCoordinates X 1) : Submodule ℂ (LaurentSeries ℂ) :=
  Submodule.span ℂ {F | ∃ f : X → ℂ,
    (f : Germ (codiscrete X) ℂ) ∈ functionsRegularAway (c.point 0) ∧
    HasLaurentSeriesAt (f ∘ (c.coord 0).symm) F 0}

end RiemannSurface

namespace VertexOperator

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {X : Type*} [TopologicalSpace X]
  [ChartedSpace ℂ X] [RiemannSurface X]

/-- The space `H_vac` of states annihilated by every `a[f_-]`, `f_-` the expansion at `Q` of a
function of `H⁰(Σ - Q)`; `|Σ⟩` lies in it and does not determine it.
See more: Dijkgraaf thesis, p. 142, prose.
Catalogue: qt-def-space-of-vacuum-states-h-vac-annihilated-by-all-a-f. -/
def vacuumSpace (J : VertexOperator ℂ V) (c : BoundaryCoordinates X 1) :
    Submodule ℂ (Module.Dual ℂ V) :=
  annihilatedStates J (RiemannSurface.laurentSubspace c)

end VertexOperator

namespace LaurentSeries

variable (k : Type*) [Field k]

/-- The subspace `t k[[t]]` of `k((t))`: the series with no terms of degree `≤ 0`.
See more: Dijkgraaf thesis, p. 141, prose.
Catalogue: qt-def-sato-grassmannian. -/
def positivePart : Submodule k (LaurentSeries k) :=
  ⨅ (n : ℤ) (_ : n ≤ 0), LinearMap.ker (HahnSeries.coeff.linearMap (R := k) n)

/-- The Sato (universal) Grassmannian: the subspaces `W ⊆ k((t))` for which the projection
`W → k((t)) / t k[[t]]` is Fredholm, `W ∩ t k[[t]]` and `k((t)) / (W + t k[[t]])` both finite
dimensional. The standard vacuum is `k[t⁻¹]`.
See more: Dijkgraaf thesis, p. 141, prose.
Catalogue: qt-def-sato-grassmannian. -/
def satoGrassmannian : Set (Submodule k (LaurentSeries k)) :=
  {W | FiniteDimensional k ↥(W ⊓ positivePart k) ∧
    FiniteDimensional k (LaurentSeries k ⧸ (W ⊔ positivePart k))}

/-- The substitution `t ↦ -t` on `k((t))`, `f(-t) = ∑ (-1)ⁿ fₙ tⁿ`: near the twist point the
covering involution of the double cover acts as `t ↦ -t` (locally `z ~ z²`). As in
Date–Jimbo–Kashiwara–Miwa (reference [41] of the thesis).
See more: Dijkgraaf thesis, p. 147, prose (the form of its reference [41]).
Catalogue: qt-def-orthogonal-grassmannian. -/
def negVar : LaurentSeries k →ₗ[k] LaurentSeries k where
  toFun f :=
    { coeff := fun n => (-1 : k) ^ n * f.coeff n
      isPWO_support' := f.isPWO_support.mono fun _ hn => right_ne_zero_of_mul hn }
  map_add' f g := by
    ext n
    simp only [HahnSeries.coeff_add, mul_add]
  map_smul' c f := by
    ext n
    simp only [HahnSeries.coeff_smul, smul_eq_mul, RingHom.id_apply, mul_left_comm]

/-- The neutral-fermion (BKP) pairing `⟨f, g⟩ = Res_{t=0} f(t) g(-t) dt/t`, the coefficient of
`t⁰` in `f(t) g(-t)`, so `⟨t^m, t^n⟩ = (-1)ⁿ δ_{m+n,0}`: the anticommutator of the smeared
Majorana fermion with the ⸢modified commutation relations⸣ of the reality condition (7.125), the
neutral fermions `{φ_m, φ_n} = (-1)^m δ_{m+n,0}` of Date–Jimbo–Kashiwara–Miwa, with the
self-paired zero mode `⟨1, 1⟩ = 1`.
See more: Dijkgraaf thesis, p. 147, prose (the form of its reference [41]).
Catalogue: qt-def-orthogonal-grassmannian. -/
def neutralFermionPairing : LinearMap.BilinForm k (LaurentSeries k) :=
  LinearMap.mk₂ k (fun f g => (f * negVar k g).coeff 0)
    (fun _ _ _ => by simp only [add_mul, HahnSeries.coeff_add])
    (fun c f g => by
      rw [← HahnSeries.C_mul_eq_smul, mul_assoc, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul,
        smul_eq_mul])
    (fun _ _ _ => by simp only [map_add, mul_add, HahnSeries.coeff_add])
    (fun c f g => by
      rw [map_smul, ← HahnSeries.C_mul_eq_smul, mul_left_comm, HahnSeries.C_mul_eq_smul,
        HahnSeries.coeff_smul, smul_eq_mul])

/-- The orthogonal Grassmannian: the points of the Sato Grassmannian that are maximal isotropic
for the neutral-fermion pairing, the Majorana vacua, over a field of characteristic `≠ 2` (in
characteristic `2` a symmetric bilinear form does not determine a quadratic form, and isotropy
for it is not the orthogonal notion). The standard vacuum is `t⁻¹ k[t⁻¹]`; it is not Lagrangian
(`W^⊥ / W` is spanned by the zero mode).
See more: Dijkgraaf thesis, p. 147, prose (the form of its reference [41]).
Catalogue: qt-def-orthogonal-grassmannian. -/
def orthogonalGrassmannian [Invertible (2 : k)] : Set (Submodule k (LaurentSeries k)) :=
  {W | W ∈ satoGrassmannian k ∧
    Maximal (fun U : Submodule k (LaurentSeries k) => U ≤ (neutralFermionPairing k).orthogonal U)
      W}

end LaurentSeries
