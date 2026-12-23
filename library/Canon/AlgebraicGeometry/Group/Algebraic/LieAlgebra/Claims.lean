import Canon.AlgebraicGeometry.Group.Algebraic.Basic

universe u

noncomputable section

namespace AlgebraicGeometry.AffineGroupScheme.LieBracket

open CategoryTheory AlgebraicGeometry.AffineGroupScheme AlgebraicGeometry.FunctorOfPoints
open scoped TensorProduct

variable {K : Type u} [Field K]

/-- The ring `K[ε₁, ε₂] = K[ε₁][ε₂]`, with `ε₁² = ε₂² = 0` and `ε₁ ε₂ ≠ 0`. -/
abbrev DualNumber₂ (K : Type u) [Field K] : Type u := DualNumber (DualNumber K)

/-- The first tangent direction `ε₁` of `K[ε₁, ε₂]`. -/
def eps₁ : DualNumber₂ K := TrivSqZeroExt.inl DualNumber.eps

/-- The second tangent direction `ε₂` of `K[ε₁, ε₂]`. -/
def eps₂ : DualNumber₂ K := DualNumber.eps

/-- The mixed direction `ε₁ ε₂` of `K[ε₁, ε₂]`. -/
def eps₁₂ : DualNumber₂ K := eps₁ * eps₂

/-- `ε₁² = 0`. -/
theorem eps₁_mul_self : (eps₁ : DualNumber₂ K) * eps₁ = 0 := by
  rw [eps₁, ← TrivSqZeroExt.inl_mul, DualNumber.eps_mul_eps, TrivSqZeroExt.inl_zero]

/-- `ε₂² = 0`. -/
theorem eps₂_mul_self : (eps₂ : DualNumber₂ K) * eps₂ = 0 := DualNumber.eps_mul_eps

/-- `(ε₁ ε₂)² = 0`. -/
theorem eps₁₂_mul_self : (eps₁₂ : DualNumber₂ K) * eps₁₂ = 0 := by
  rw [eps₁₂, show (eps₁ * eps₂ * (eps₁ * eps₂) : DualNumber₂ K) = eps₁ * eps₁ * (eps₂ * eps₂) by
    ring, eps₁_mul_self, zero_mul]

/-- The `K`-algebra map `K[ε] → R`, `ε ↦ e`, for `e² = 0`, as a morphism of `CommAlgCat`. -/
def epsTo {R : Type u} [CommRing R] [Algebra K R] (e : R) (he : e * e = 0) :
    CommAlgCat.of K (DualNumber K) ⟶ CommAlgCat.of K R :=
  CommAlgCat.ofHom (DualNumber.lift ⟨(Algebra.ofId K R, e), he, fun _ => Commute.all _ _⟩)

/-- The point `x(e) ∈ G(R)` of a tangent vector `x ∈ Lie(G)` pushed along `ε ↦ e`. -/
def push (G : CommAlgCat.{u} K ⥤ GrpCat.{u}) {R : Type u} [CommRing R] [Algebra K R] (e : R)
    (he : e * e = 0) (x : lieAlgebra G) : G.obj (CommAlgCat.of K R) :=
  (G.map (epsTo e he)).hom x.1

/-- `b` is the Lie bracket of `Lie(G)`: in `G(K[ε₁, ε₂])`, the group commutator of `x(ε₁)` and
`y(ε₂)` is `[x, y](ε₁ ε₂)`, for all `x y ∈ Lie(G)`. -/
def IsCommutatorBracket (G : CommAlgCat.{u} K ⥤ GrpCat.{u})
    (b : lieAlgebra G → lieAlgebra G → lieAlgebra G) : Prop :=
  ∀ x y : lieAlgebra G,
    push G (eps₁ (K := K)) eps₁_mul_self x * push G (eps₂ (K := K)) eps₂_mul_self y *
        (push G (eps₁ (K := K)) eps₁_mul_self x)⁻¹ *
          (push G (eps₂ (K := K)) eps₂_mul_self y)⁻¹ =
      push G (eps₁₂ (K := K)) eps₁₂_mul_self (b x y)

/-- The vector space laws of `Lie(G)` with its group law as addition and the tree's scalar
action, and finite dimension for an algebraic group. -/
structure VectorSpaceAxioms (G : CommAlgCat.{u} K ⥤ GrpCat.{u})
    [(G ⋙ forget GrpCat).IsCorepresentable] : Prop where
  mul_comm : ∀ x y : lieAlgebra G, x * y = y * x
  smul_mul : ∀ (c : K) (x y : lieAlgebra G), c • (x * y) = c • x * c • y
  add_smul : ∀ (c d : K) (x : lieAlgebra G), (c + d) • x = c • x * d • x
  mul_smul : ∀ (c d : K) (x : lieAlgebra G), (c * d) • x = c • d • x
  one_smul : ∀ x : lieAlgebra G, (1 : K) • x = x
  zero_smul : ∀ x : lieAlgebra G, (0 : K) • x = 1
  finite : IsAlgebraicGroup G → ∃ l : List (lieAlgebra G),
    ∀ x, ∃ c : Fin l.length → K, x = (List.ofFn fun i => c i • l.get i).prod

/-- Piece P1: for every affine `G`, `Lie(G)` is a `K`-vector space, finite-dimensional when `G`
is algebraic. -/
def VectorSpaceStatement : Prop :=
  ∀ (G : CommAlgCat.{u} K ⥤ GrpCat.{u}) [(G ⋙ forget GrpCat).IsCorepresentable],
    VectorSpaceAxioms G

/-- Piece P2: for affine `G` the commutator bracket exists and is unique. -/
def BracketExistsUniqueStatement : Prop :=
  ∀ (G : CommAlgCat.{u} K ⥤ GrpCat.{u}) [(G ⋙ forget GrpCat).IsCorepresentable],
    ∃! b : lieAlgebra G → lieAlgebra G → lieAlgebra G, IsCommutatorBracket G b

/-- The laws of a `K`-Lie algebra for `b` on `Lie(G)`, sums written as products: bilinear,
alternating, and the Leibniz form `[x, [y, z]] = [[x, y], z] + [y, [x, z]]` of Jacobi. -/
structure LieAxioms (G : CommAlgCat.{u} K ⥤ GrpCat.{u})
    (b : lieAlgebra G → lieAlgebra G → lieAlgebra G) : Prop where
  mul_left : ∀ x x' y, b (x * x') y = b x y * b x' y
  mul_right : ∀ x y y', b x (y * y') = b x y * b x y'
  smul_left : ∀ (c : K) x y, b (c • x) y = c • b x y
  smul_right : ∀ (c : K) x y, b x (c • y) = c • b x y
  self : ∀ x, b x x = 1
  leibniz : ∀ x y z, b x (b y z) = b (b x y) z * b y (b x z)

/-- The commutator bracket of an affine `G` satisfies the Lie algebra laws. -/
def LieStatement : Prop :=
  ∀ (G : CommAlgCat.{u} K ⥤ GrpCat.{u}) [(G ⋙ forget GrpCat).IsCorepresentable]
    (b : lieAlgebra G → lieAlgebra G → lieAlgebra G), IsCommutatorBracket G b → LieAxioms G b

/-- Piece P3L: the commutator bracket of a linear `G` (one with a faithful representation on a
finite free module) satisfies the Lie algebra laws. -/
def LieLinearStatement : Prop :=
  ∀ (G : CommAlgCat.{u} K ⥤ GrpCat.{u}) [(G ⋙ forget GrpCat).IsCorepresentable],
    IsLinear G → ∀ b : lieAlgebra G → lieAlgebra G → lieAlgebra G,
      IsCommutatorBracket G b → LieAxioms G b

/-- Piece P5i: the tangent map `Lie(G) → gl(V)` of a faithful representation is injective. -/
def TangentInjectiveStatement : Prop :=
  ∀ (G : CommAlgCat.{u} K ⥤ GrpCat.{u}) [(G ⋙ forget GrpCat).IsCorepresentable]
    (V : Type u) [AddCommGroup V] [Module K V] [Module.Free K V] [Module.Finite K V]
    [(Module.generalLinearGroupFunctor K V ⋙ forget GrpCat).IsCorepresentable]
    (ρ : Representation G V), ρ.IsFaithful → Function.Injective ρ.lieAlgebraToEnd

/-- Piece P4a: each `Ad g` preserves the commutator bracket (with P1, P3L and
`AdjointSMulStatement`: `Ad g` is an isomorphism of Lie algebras). -/
def AdjointBracketStatement : Prop :=
  ∀ (G : CommAlgCat.{u} K ⥤ GrpCat.{u}) [(G ⋙ forget GrpCat).IsCorepresentable]
    (b : lieAlgebra G → lieAlgebra G → lieAlgebra G),
    IsCommutatorBracket G b → ∀ (g : G.obj (.of K K)) (x y : lieAlgebra G),
      adjoint G g (b x y) = b (adjoint G g x) (adjoint G g y)

/-- Piece P4b: the differential of `φ : G → H` preserves the commutator brackets (with P1, P3L,
`DifferentialSMulStatement` and the identities `d(id) = id`, `d(φψ) = dψ ∘ dφ`: `Lie` is a
functor to Lie algebras). -/
def DifferentialBracketStatement : Prop :=
  ∀ (G H : CommAlgCat.{u} K ⥤ GrpCat.{u}) [(G ⋙ forget GrpCat).IsCorepresentable]
    [(H ⋙ forget GrpCat).IsCorepresentable] (φ : G ⟶ H)
    (bG : lieAlgebra G → lieAlgebra G → lieAlgebra G)
    (bH : lieAlgebra H → lieAlgebra H → lieAlgebra H),
    IsCommutatorBracket G bG → IsCommutatorBracket H bH → ∀ x y : lieAlgebra G,
      differential φ (bG x y) = bH (differential φ x) (differential φ y)

/-- Piece P4a, linear part: each `Ad g` is `K`-linear for the tree's scalar action
`instSMulLieAlgebra` (Reductive.lean), which reads
`smul c x :=`
`  ⟨(G.map (CommAlgCat.ofHom (TrivSqZeroExt.map (c • LinearMap.id (M := k))))).hom x.1, _⟩`,
that is `c • x = G(a + bε ↦ a + cbε)(x)`. -/
def AdjointSMulStatement : Prop :=
  ∀ (G : CommAlgCat.{u} K ⥤ GrpCat.{u}) (g : G.obj (.of K K)) (c : K) (x : lieAlgebra G),
    adjoint G g (c • x) = c • adjoint G g x

/-- Piece P4b, linear part: the differential `dφ` of `φ : G → H` is `K`-linear for the tree's
scalar action `instSMulLieAlgebra` (`c • x = G(a + bε ↦ a + cbε)(x)`). -/
def DifferentialSMulStatement : Prop :=
  ∀ (G H : CommAlgCat.{u} K ⥤ GrpCat.{u}) (φ : G ⟶ H) (c : K) (x : lieAlgebra G),
    differential φ (c • x) = c • differential φ x

/-- Piece P5: the commutator bracket is the tree's ad hoc bracket through every faithful
representation on a finite free module. -/
def AdHocAgreesStatement : Prop :=
  ∀ (G : CommAlgCat.{u} K ⥤ GrpCat.{u}) [(G ⋙ forget GrpCat).IsCorepresentable]
    (V : Type u) [AddCommGroup V] [Module K V] [Module.Free K V] [Module.Finite K V]
    [(Module.generalLinearGroupFunctor K V ⋙ forget GrpCat).IsCorepresentable]
    (ρ : Representation G V) (b : lieAlgebra G → lieAlgebra G → lieAlgebra G),
    ρ.IsFaithful → IsCommutatorBracket G b → ρ.IsAdHocLieBracket b

/-- `V` with `e` is a `K`-vector space model of `Lie(G)`: `e` turns products into sums and the
tree's scalar action into that of `V`. -/
def IsLieModel (G : CommAlgCat.{u} K ⥤ GrpCat.{u}) {V : Type u} [AddCommGroup V] [Module K V]
    (e : Additive (lieAlgebra G) ≃+ V) : Prop :=
  ∀ (c : K) (x : lieAlgebra G), e (Additive.ofMul (c • x)) = c • e (Additive.ofMul x)

/-- Piece P6: for an algebraic group, `Ad` is a morphism of group functors `G → GL(𝔤)` whose
component at `K` is the tree's `adjoint`. -/
def AdjointMorphismStatement : Prop :=
  ∀ (G : CommAlgCat.{u} K ⥤ GrpCat.{u}) [(G ⋙ forget GrpCat).IsCorepresentable],
    IsAlgebraicGroup G → ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module K V)
      (e : Additive (lieAlgebra G) ≃+ V), IsLieModel G e ∧
      ∃ Ad : G ⟶ Module.generalLinearGroupFunctor K V, ∀ (g : G.obj (.of K K)) (x : lieAlgebra G),
        ((Ad.app (.of K K)).hom g).val ((1 : K) ⊗ₜ[K] e (Additive.ofMul x)) =
          (1 : K) ⊗ₜ[K] e (Additive.ofMul (adjoint G g x))

/-- The `k`-algebra map `k[ε] → K[ε]` (the target restricted to `k`), `a + bε ↦ a + bε`. -/
def dualNumberToBase (k : Type u) [Field k] [Algebra k K] :
    CommAlgCat.of k (DualNumber k) ⟶
      (CommAlgCat.restrictScalarsToBase k).obj (CommAlgCat.of K (DualNumber K)) :=
  let T := (CommAlgCat.restrictScalarsToBase k).obj (CommAlgCat.of K (DualNumber K))
  let e : T := (DualNumber.eps : DualNumber K)
  ConcreteCategory.ofHom (C := CommAlgCat.{u} k)
    (DualNumber.lift ⟨(Algebra.ofId k T, e), DualNumber.eps_mul_eps, fun _ => Commute.all _ _⟩)

/-- Piece P7: for a `k`-group structure `S` on an algebraic `G`, `𝔤 ≃ K ⊗_k 𝔤(k)` with
`𝔤(k) = Lie(G₀)` mapped in through `G₀(k[ε]) → G₀(K[ε]) ≅ G(K[ε])`, and `Ad` of a `k`-rational
point keeps `𝔤(k)`. -/
def RationalFormStatement (k : Type u) [Field k] [Algebra k K] : Prop :=
  ∀ (G : CommAlgCat.{u} K ⥤ GrpCat.{u}) [(G ⋙ forget GrpCat).IsCorepresentable]
    (S : RationalGroupStructure k G), IsAlgebraicGroup G →
    ∃ (V₀ : Type u) (_ : AddCommGroup V₀) (_ : Module k V₀)
      (e₀ : Additive (lieAlgebra S.form) ≃+ V₀) (V : Type u) (_ : AddCommGroup V) (_ : Module K V)
      (e : Additive (lieAlgebra G) ≃+ V) (f : K ⊗[k] V₀ ≃ₗ[K] V),
      IsLieModel S.form e₀ ∧ IsLieModel G e ∧
      (∀ x₀ : lieAlgebra S.form,
        (Additive.toMul (e.symm (f ((1 : K) ⊗ₜ[k] e₀ (Additive.ofMul x₀))))).1 =
          (S.hom.app (.of K (DualNumber K))).hom ((S.form.map (dualNumberToBase k)).hom x₀.1)) ∧
      ∀ g ∈ S.rationalPoints, ∀ v₀ : V₀, ∃ w₀ : V₀,
        e (Additive.ofMul (adjoint G g (Additive.toMul (e.symm (f ((1 : K) ⊗ₜ[k] v₀)))))) =
          f ((1 : K) ⊗ₜ[k] w₀)

end AlgebraicGeometry.AffineGroupScheme.LieBracket
