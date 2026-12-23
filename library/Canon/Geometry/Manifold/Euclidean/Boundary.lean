import Canon.Geometry.Manifold.Euclidean.Defs
import Canon.Geometry.Manifold.Orientation
import Canon.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.LinearAlgebra.Alternating.Curry
import Mathlib.LinearAlgebra.Orientation
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Topology.ContinuousOn

open scoped Manifold ContDiff

namespace CoordinateSpace

/-- The closed half-space `H^n = {x ∈ ℝ^n | x₁ ≥ 0}`, where the first coordinate is `x 0`. For
`n = 0` there is no first coordinate, so `H^0` is the whole one-point space `ℝ^0`. The index `0`
is the print's `x₁`.
Original citation: Milnor, Stasheff, Characteristic Classes, §17.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, Definition 2.21 (§2.10);
Gathmann, Algebraic Topology of Smooth Manifolds.
Catalogue: ht-def-manifold-with-boundary-3. -/
def halfSpace (n : ℕ) : Set (Fin n → ℝ) :=
  {x | ∀ i : Fin n, (i : ℕ) = 0 → 0 ≤ x i}

/-- The partial derivative `∂f/∂u_i` at `u`, taken within `s`, of a map `f : ℝ^n → ℝ^A`: the vector
whose `a`-th coordinate is `∂f_a/∂u_i (u)`. At points of `∂H^n` it is one-sided.
The value is junk where `f` is not differentiable within `s` at `u`, or where `s` is not
uniquely differentiable at `u`.
Original citation: Milnor, Stasheff, Characteristic Classes, §17.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, Definition 2.21 (§2.10);
Gathmann, Algebraic Topology of Smooth Manifolds.
Catalogue: ht-def-manifold-with-boundary-3. -/
noncomputable def partialDerivWithin {A : Type*} {n : ℕ} (f : (Fin n → ℝ) → A → ℝ)
    (s : Set (Fin n → ℝ)) (i : Fin n) (u : Fin n → ℝ) : A → ℝ :=
  fun a => fderivWithin ℝ (fun w => f w a) s u (Pi.single i 1)

/-- A local parametrization of `M ⊆ ℝ^A` by the half-space: a smooth map `h`, defined on a
relatively open subset `U = W ∩ H^n` of `H^n`, that maps `U` homeomorphically onto an open subset
of `M`, and whose matrix of first derivatives, taken within `U`, has rank `n` at every point of
`U`.
The parent `PartialEquiv` is the bijection between `U` (its `source`) and `h(U)` (its `target`):
`h` and its inverse are stored as total maps, whose values off `U` and off `h(U)` are ignored. It
carries no topology, so `U` is only relatively open in `H^n` and may meet `∂H^n`; the two
continuity fields make the bijection a homeomorphism of `U` onto `h(U)`. Smooth is read within
`U`: every coordinate of `h` is `ContDiffOn ℝ ∞` on `U`, with one-sided derivatives at the points
of `∂H^n`. The image is asked to be open in `M`, where the print asks a neighbourhood of a point;
shrinking `U` passes from one to the other.
Original citation: Milnor, Stasheff, Characteristic Classes, §17.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, Definition 2.21 (§2.10);
Lebl, Tasty Bits of Several Complex Variables.
Catalogue: ht-def-manifold-with-boundary-3. -/
structure HalfSpaceParametrization {A : Type*} (M : Set (A → ℝ)) (n : ℕ) extends
    PartialEquiv (Fin n → ℝ) M where
  /-- `U` is relatively open in `H^n`. -/
  isRelOpen_source : ∃ W : Set (Fin n → ℝ), IsOpen W ∧ source = W ∩ halfSpace n
  /-- `h(U)` is open in `M`. -/ isOpen_target : IsOpen target
  /-- `h` is continuous on `U`. -/
  continuousOn_toFun : ContinuousOn toFun source
  /-- The inverse of `h` is continuous on `h(U)`. -/
  continuousOn_invFun : ContinuousOn invFun target
  /-- The coordinates of `h` are smooth on `U`. -/
  smoothOn : SmoothOn (fun u => ((toFun u : M) : A → ℝ)) source
  /-- The rank condition: the partial derivatives of `h` within `U` are linearly independent. -/
  linearIndependent : ∀ u ∈ source, LinearIndependent ℝ
    (fun i : Fin n => partialDerivWithin (fun w => ((toFun w : M) : A → ℝ)) source i u)

/-- A subset `M ⊆ ℝ^A` is a smooth `n`-dimensional manifold-with-boundary if every point of `M`
lies in the image of some half-space parametrization of `M`. The print takes `n ≥ 1`; for
`n = 0` the same words are kept, and they single out the discrete subsets.
Original citation: Milnor, Stasheff, Characteristic Classes, §17.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, Definition 2.21 (§2.10);
Lebl, Tasty Bits of Several Complex Variables.
Catalogue: ht-def-manifold-with-boundary-3. -/
def IsSmoothManifoldWithBoundary {A : Type*} (M : Set (A → ℝ)) (n : ℕ) : Prop :=
  ∀ x (hx : x ∈ M), ∃ φ : HalfSpaceParametrization M n, (⟨x, hx⟩ : M) ∈ φ.target

/-- The interior points of `M ⊆ ℝ^A` of dimension `n`: those `x ∈ M` in the image of some
half-space parametrization whose domain `U` is open in `ℝ^n`.
Wider than the print: `M` is any subset of `ℝ^A`, not asked to be a manifold-with-boundary.
Original citation: Milnor, Stasheff, Characteristic Classes, §17.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, Definition 2.21 (§2.10);
Gathmann, Algebraic Topology of Smooth Manifolds.
Catalogue: ht-def-boundary-of-a-manifold-with-boundary. -/
def manifoldInterior {A : Type*} (M : Set (A → ℝ)) (n : ℕ) : Set (A → ℝ) :=
  {x | ∃ (hx : x ∈ M) (φ : HalfSpaceParametrization M n), IsOpen φ.source ∧
    (⟨x, hx⟩ : M) ∈ φ.target}

/-- The boundary `∂M` of `M ⊆ ℝ^A` of dimension `n`: the points of `M` that are not interior.
Wider than the print: `M` is any subset of `ℝ^A`, not asked to be a manifold-with-boundary.
Original citation: Milnor, Stasheff, Characteristic Classes, §17.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, Definition 2.21 (§2.10);
Lebl, Tasty Bits of Several Complex Variables.
Catalogue: ht-def-boundary-of-a-manifold-with-boundary. -/
def manifoldBoundary {A : Type*} (M : Set (A → ℝ)) (n : ℕ) : Set (A → ℝ) :=
  M \ manifoldInterior M n

/-- A smooth half-path `p : [0, ε) → M` starting at `x`, smooth coordinatewise on `[0, ε)`. It is
stored as a total map `ℝ → ℝ^A`, and its values off `[0, ε)` are ignored.
Smoothness at `t = 0` is one-sided: each coordinate `t ↦ p t a` is `ContDiffOn ℝ ∞` within
`Set.Ico 0 ε`, so its derivatives at `0` are right derivatives. The print's second kind of path,
on `(-s, 0]`, is the reflection `t ↦ p (-t)` of a half-path, and its velocity is the negative of
that of `p`; `IsOutwardVector` is stated through this reflection. `M` is an arbitrary subset of
`ℝ^A` and `x` any point of it (the path puts `x` in `M`): the structure assumes neither that `M`
is a manifold with boundary nor that `x` lies on `∂M`. In this it is wider than the print, which
speaks of such paths only at boundary points of a manifold with boundary.
Original citation: Milnor, Stasheff, Characteristic Classes, §17.
See more: Friedl, Algebraic topology I-VI, §6.9, Definition on pp. 292-293, (1)-(2); Martelli, An
Introduction to Geometric Topology, arXiv:1610.02592, 1.1.11.
Catalogue: ht-def-inward-outward-pointing-vector. -/
structure HalfPath {A : Type*} (M : Set (A → ℝ)) (x : A → ℝ) where
  /-- The length of the interval of definition. -/ ε : ℝ
  /-- The interval of definition `[0, ε)` is nondegenerate. -/
  ε_pos : 0 < ε
  /-- The underlying map, total on `ℝ`; only its values on `[0, ε)` matter. -/
  toFun : ℝ → A → ℝ
  /-- The coordinates of `p` are smooth on `[0, ε)` (one-sided at `0`). -/
  smoothOn : SmoothOn toFun (Set.Ico 0 ε)
  /-- `p` maps `[0, ε)` into `M`. -/
  mapsTo : Set.MapsTo toFun (Set.Ico 0 ε) M
  /-- `p` starts at `x`. -/
  map_zero : toFun 0 = x

/-- The velocity `(dp/dt)|_{t=0}` of a half-path, taken as a right derivative.
The value depends only on `p` on `[0, ε)`. The velocity at `0` of the reflected path
`t ↦ p (-t)` on `(-ε, 0]`, a left derivative, is the negative of this one.
Original citation: Milnor, Stasheff, Characteristic Classes, §17.
See more: Friedl, Algebraic topology I-VI, §6.9, Definition on pp. 292-293, (1)-(2); Martelli, An
Introduction to Geometric Topology, arXiv:1610.02592, 1.1.11.
Catalogue: ht-def-inward-outward-pointing-vector. -/
noncomputable def HalfPath.velocity {A : Type*} {M : Set (A → ℝ)} {x : A → ℝ}
    (p : HalfPath M x) : A → ℝ :=
  fun a => derivWithin (fun t => p.toFun t a) (Set.Ici 0) 0

/-- At a boundary point `x` of `M`, a vector `v` points into `M` if it is not tangent to `∂M` and
is the velocity of a smooth path `[0, s) → M` starting at `x`. The outward half is
`IsOutwardVector`. `M` is an arbitrary subset of `ℝ^A` and `n` is not tied to `M`.
The notion is meant under `IsSmoothManifoldWithBoundary M n`, the regime in which `∂M` and its
tangent spaces are those of the print. The predicate carries `x ∈ ∂M` and `v ∉ T_x(∂M)` as its
first two clauses, and is wider than the print in that `M` need not be such a manifold.
Original citation: Milnor, Stasheff, Characteristic Classes, §17.
See more: Friedl, Algebraic topology I-VI, §6.9, Definition on pp. 292-293, (1)-(2); Martelli, An
Introduction to Geometric Topology, arXiv:1610.02592, 1.1.11.
Catalogue: ht-def-inward-outward-pointing-vector. -/
def IsInwardVector {A : Type*} (M : Set (A → ℝ)) (n : ℕ) (x v : A → ℝ) : Prop :=
  x ∈ manifoldBoundary M n ∧ v ∉ tangentSpace (manifoldBoundary M n) x ∧
    ∃ p : HalfPath M x, p.velocity = v

/-- At a boundary point `x` of `M`, a vector `v` points out of `M` if it is not tangent to `∂M` and
is the velocity of a smooth path `q : (-s, 0] → M` ending at `x`. Such a path is the reflection
`q t = p (-t)` of a half-path `p : [0, s) → M` starting at `x`, and the left derivative of `q` at
`0` is minus the right derivative of `p`: the third clause asks a half-path `p` with
`p.velocity = -v`. `M` is an arbitrary subset of `ℝ^A` and `n` is not tied to `M`.
There is no separate clause that `v` is a tangent vector of `M` at `x`: this is implicit in the
third clause, since `-v` is the velocity of a half-path in `M` starting at `x`.
The notion is meant under `IsSmoothManifoldWithBoundary M n`, the regime in which `∂M` and its
tangent spaces are those of the print. The predicate carries `x ∈ ∂M` and `v ∉ T_x(∂M)` as its
first two clauses, and is wider than the print in that `M` need not be such a manifold.
Original citation: Milnor, Stasheff, Characteristic Classes, §17.
See more: Friedl, Algebraic topology I-VI, §6.9, Definition on pp. 292-293, (1)-(2); Martelli, An
Introduction to Geometric Topology, arXiv:1610.02592, 1.1.11.
Catalogue: ht-def-inward-outward-pointing-vector. -/
def IsOutwardVector {A : Type*} (M : Set (A → ℝ)) (n : ℕ) (x v : A → ℝ) : Prop :=
  x ∈ manifoldBoundary M n ∧ v ∉ tangentSpace (manifoldBoundary M n) x ∧
    ∃ p : HalfPath M x, p.velocity = -v

end CoordinateSpace

namespace Manifold

/-- The tangent hyperplane of the boundary, `{v | v₁ = 0} ⊆ ℝ^{m+1}`. It is `T_x∂M` in the
preferred chart at a boundary point `x`, where `TangentSpace (𝓡∂ (m + 1)) x = ℝ^{m+1}`.
Original citation: Milnor, Stasheff, Characteristic Classes, §17.
See more: Freed, Bordism: old and new, Remark 1.10; Salamon, Spin Geometry and Seiberg-Witten
Invariants.
Catalogue: ht-def-induced-boundary-orientation-outward-normal-first. -/
noncomputable def boundaryHyperplane (m : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin (m + 1))) :=
  LinearMap.ker (EuclideanSpace.projₗ (𝕜 := ℝ) (0 : Fin (m + 1)))

/-- Interior product with the outward normal `-e₁`, restricted to the boundary hyperplane. It sends
`ω` to `w ↦ ω(-e₁, w₁, …, w_m)`, which is `ι(n)o(M)` on `T_x∂M`.
Original citation: Milnor, Stasheff, Characteristic Classes, §17.
See more: Freed, Bordism: old and new, Remark 1.10; Salamon, Spin Geometry and Seiberg-Witten
Invariants.
See more: Watanabe, Some exotic nontrivial elements of the rational homotopy groups of Diff(S⁴),
Appendix A, display (A.2).
See more: Watanabe, Some exotic nontrivial elements of the rational homotopy groups of Diff(S⁴),
Appendix A, formula (A.2).
Catalogue: ht-def-induced-boundary-orientation-outward-normal-first. -/
noncomputable def boundaryRestriction (m : ℕ) :
    (EuclideanSpace ℝ (Fin (m + 1)) [⋀^Fin (m + 1)]→ₗ[ℝ] ℝ) →ₗ[ℝ]
      (boundaryHyperplane m [⋀^Fin m]→ₗ[ℝ] ℝ) where
  toFun α := (AlternatingMap.curryLeft (n := m) α (-EuclideanSpace.single 0 1)).compLinearMap
    (boundaryHyperplane m).subtype
  map_add' _ _ := by
    ext
    simp only [AlternatingMap.curryLeft_add, LinearMap.add_apply, map_neg,
      AlternatingMap.add_apply, AlternatingMap.compLinearMap_apply, Submodule.subtype_apply,
      AlternatingMap.neg_apply, AlternatingMap.curryLeft_apply_apply, Nat.succ_eq_add_one,
      neg_add]
  map_smul' _ _ := by
    ext
    simp only [AlternatingMap.curryLeft_smul, LinearMap.smul_apply, map_neg,
      AlternatingMap.compLinearMap_apply, Submodule.subtype_apply, AlternatingMap.neg_apply,
      AlternatingMap.smul_apply, AlternatingMap.curryLeft_apply_apply, Nat.succ_eq_add_one,
      smul_eq_mul, RingHom.id_apply, mul_neg]

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]

/-- The orientation of `∂M` induced by `o = [ω]`, outward normal first: at a boundary point `x`,
`(w₁, …, w_{n-1})` is an oriented basis of `T_x∂M` iff `ω_x(-e₁, w₁, …, w_{n-1}) > 0`. For `n = 1`
it is the sign of `ω_x(-e₁)`, `+1` iff the positive direction of `τ^1_x` points out. The dimension
`n ≥ 1` is bound as `n` with `[NeZero n]`, not as `m + 1`, so that instance search succeeds on
manifolds of numeral dimension such as `Icc (0 : ℝ) 1`; `ω_x` is read on `ℝ^{(n - 1) + 1}` by the
cast along `n = n - 1 + 1`, which reduces to the identity when `n` is a numeral or a successor.
Original citation: Milnor, Stasheff, Characteristic Classes, §17.
See more: Freed, Bordism: old and new, Remark 1.10; Salamon, Spin Geometry and Seiberg-Witten
Invariants.
See more: Watanabe, Some exotic nontrivial elements of the rational homotopy groups of Diff(S⁴),
Appendix A, display (A.2).
See more: Watanabe, Some exotic nontrivial elements of the rational homotopy groups of Diff(S⁴),
Appendix A, formula (A.2).
Catalogue: ht-def-induced-boundary-orientation-outward-normal-first. -/
noncomputable def FormOrientation.boundary (o : FormOrientation (𝓡∂ n) M n)
    (x : (𝓡∂ n).boundary M) : Orientation ℝ (boundaryHyperplane (n - 1)) (Fin (n - 1)) :=
  Quotient.lift (fun α : VolumeForm (𝓡∂ n) M n =>
      rayOfNeZero ℝ (boundaryRestriction (n - 1)
        (cast (congrArg (fun k => EuclideanSpace ℝ (Fin k) [⋀^Fin k]→ₗ[ℝ] ℝ)
          (Nat.sub_add_cancel NeZero.one_le).symm) (α.toFun x))) (by
        have hc {k : ℕ} (e : n = k) (f : EuclideanSpace ℝ (Fin n) [⋀^Fin n]→ₗ[ℝ] ℝ)
            (h : cast (congrArg (fun k => EuclideanSpace ℝ (Fin k) [⋀^Fin k]→ₗ[ℝ] ℝ) e) f = 0) :
            f = 0 := by
          subst e; exact h
        have key (m : ℕ) (f : EuclideanSpace ℝ (Fin (m + 1)) [⋀^Fin (m + 1)]→ₗ[ℝ] ℝ)
            (h : boundaryRestriction m f = 0) : f = 0 := by
          obtain ⟨b, hb⟩ : ∃ b : Module.Basis (Fin (m + 1)) ℝ (EuclideanSpace ℝ (Fin (m + 1))),
              ∀ i, b i = EuclideanSpace.single i 1 := ⟨PiLp.basisFun 2 ℝ _, fun i => by
                simp only [PiLp.basisFun_apply]⟩
          have hmem (i : Fin m) : b i.succ ∈ boundaryHyperplane m := by
            simp only [boundaryHyperplane, hb, LinearMap.mem_ker, PiLp.projₗ_apply, ne_eq,
              (Fin.succ_ne_zero i).symm, not_false_eq_true, PiLp.single_eq_of_ne]
          have h1 : f (Matrix.vecCons (-b 0) fun i => b i.succ) = 0 := by
            have := DFunLike.congr_fun h fun i => (⟨b i.succ, hmem i⟩ : boundaryHyperplane m)
            rw [hb 0]; exact this
          have h2 : (Matrix.vecCons (-b 0) fun i => b i.succ) =
              Function.update (⇑b) 0 ((-1 : ℝ) • b 0) := by
            funext j
            exact Fin.cases (by simp only [Matrix.cons_val_zero, neg_smul, one_smul,
              Function.update_self]) (fun j => by simp only [Matrix.cons_val_succ, neg_smul,
                one_smul, ne_eq, Fin.succ_ne_zero, not_false_eq_true, Function.update_of_ne]) j
          rw [h2, f.map_update_smul, Function.update_eq_self, neg_one_smul, neg_eq_zero] at h1
          rw [f.eq_smul_basis_det b, h1, zero_smul]
        exact fun h => α.ne_zero x
          (hc (Nat.sub_add_cancel NeZero.one_le).symm _ (key (n - 1) _ h))))
    (fun α α' (h : ∀ x, SameRay ℝ (α.toFun x) (α'.toFun x)) => (ray_eq_iff _ _).2 (by
      have hs {k : ℕ} (e : n = k) (f g : EuclideanSpace ℝ (Fin n) [⋀^Fin n]→ₗ[ℝ] ℝ)
          (h : SameRay ℝ f g) :
          SameRay ℝ (cast (congrArg (fun k => EuclideanSpace ℝ (Fin k) [⋀^Fin k]→ₗ[ℝ] ℝ) e) f)
            (cast (congrArg (fun k => EuclideanSpace ℝ (Fin k) [⋀^Fin k]→ₗ[ℝ] ℝ) e) g) := by
        subst e; exact h
      exact (hs (Nat.sub_add_cancel NeZero.one_le).symm _ _ (h x)).map
        (boundaryRestriction (n - 1)))) o

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold I ∞ N] {n : ℕ}

/-- The negative of a volume form; induces the opposite orientation on classes. Here
`(-ω)_x = -ω_x`, and `-ω` represents the opposite orientation; it is not itself `-M`. This is
auxiliary, at the level of
representatives; the reversed orientation of `-M` is `FormOrientation.instNeg`.
Original citation: Milnor, Stasheff, Characteristic Classes, §17.
See more: Friedl, Algebraic topology I-VI, §6.11, Examples (3).
Catalogue: ht-not-notation-m-for-a-manifold-with-reversed-orientation. -/
noncomputable instance VolumeForm.instNeg : Neg (VolumeForm I N n) where
  neg α :=
    { toFun := fun x => -α.toFun x
      finrank_eq := α.finrank_eq
      ne_zero := fun x => neg_ne_zero.2 (α.ne_zero x)
      contMDiffOn_coord := fun x₀ v => (α.contMDiffOn_coord x₀ v).neg }

/-- `-M`: the same manifold with the opposite orientation; `-o` is the class of `-ω` if `o = [ω]`.
An orientation here is a class of nowhere-zero smooth `n`-forms up to pointwise positive multiple,
and `-[α] = [-α]`; `-M` is the pair `(N, -o)`.
The type asks for a global nowhere-zero form, so it matches an orientation of the tangent bundle
only where such a form exists, as on paracompact manifolds; compact manifolds are unaffected.
Original citation: Milnor, Stasheff, Characteristic Classes, §17.
See more: Friedl, Algebraic topology I-VI, §6.11, Examples (3).
Catalogue: ht-not-notation-m-for-a-manifold-with-reversed-orientation. -/
noncomputable instance FormOrientation.instNeg : Neg (FormOrientation I N n) where
  neg := Quotient.map (fun α => -α)
    fun α α' (h : ∀ x, SameRay ℝ (α.toFun x) (α'.toFun x)) x => (h x).neg

end Manifold
