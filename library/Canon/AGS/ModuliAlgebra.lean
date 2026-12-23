import Canon.AGS.Monodromy
import Canon.TensorCat.Modular
import Canon.TensorCat.Unitary

/-!
# Quantum characters and the moduli algebra

The invariant elements of the graph algebra `L` are the morphisms `𝟙 ⟶ L`.  The quantum
characters of a monodromy `M` are `c^I = κ_I tr_q(M^I)`; in a modular category they combine to
the projections `χ^K`, and the moduli algebra is the algebra of invariant elements cut out by
`χ⁰` of the loop around the cilium and by a projection of each loop around a marked point.

## Main definitions

* `AGS.quantumTrace θ M V`: the q-trace of the matrix `M V`.
* `AGS.quantumCharacter κ M V`: the quantum character `κ tr_q` of the monodromy `M` at `V`.
* `AGS.invariantMul`: the product of invariant elements.
* `DefectTQFT.characterProjection k θ M a`: the projection `χ^a` of a monodromy.
* `AGS.flatnessProjection k κ M`: the projection `χ⁰`, on trivial holonomy.
* `AGS.IsModuliAlgebra k κ F g K 𝔸`: `𝔸` is the moduli algebra of the surface of genus `g` with
  the marked points labelled by `K`.
-/

universe w v u

open CategoryTheory MonoidalCategory MonObj TensorCat

namespace AGS

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C]

/-- The q-trace `tr_q` of the matrix `M V`: the invariant element obtained by closing it with the
cup `𝟙 ⟶ Vᘁ ⊗ V` of the twist `θ`.  For the representations `τ` of a ribbon Hopf algebra and the
matrix `X = M V` it is `tr(X τ(g))`, `g = u⁻¹ v` (`AGS.quantumTrace_eq_sum_matrix`).

See more: alekseev-schomerus-representation-theory-chern p.8
Convention: the source's `tr(X τ(g))`, `g = u⁻¹ v`, is read as the cup made of the coevaluation, `θ` on `V`, acting as `v⁻¹`, and the braiding, so that followed by the evaluation it is the dimension of `V`; any automorphism of the identity functor is allowed for `θ`. -/
def quantumTrace (θ : 𝟭 C ≅ 𝟭 C) {A : C} (M : Monodromy A) (V : C) : 𝟙_ C ⟶ A :=
  (η_ V (Vᘁ : C) ≫ θ.hom.app V ▷ (Vᘁ : C) ≫ (β_ V (Vᘁ : C)).hom) ≫ M V

/-- The quantum character `c^V = κ_V tr_q^V(M^V)` of the monodromy `M` at `V`: the q-trace, for
the twist `θ = κ⁻²`, of the matrix `κ_V M^V`.  At a representation `τ` of a ribbon Hopf algebra it
is `κ_τ tr(M τ(g))`, `g = u⁻¹ v`: `AGS.quantumCharacter_eq_sum_matrix`.

See more: alekseev-schomerus-representation-theory-chern p.12
Convention: `κ` is an automorphism of the identity functor; the source's is a square root of the ribbon element `v`, the inverse of the twist, so the twist of the trace is `κ⁻²`; elsewhere the same expression is taken. -/
def quantumCharacter (κ : 𝟭 C ≅ 𝟭 C) {A : C} (M : Monodromy A) (V : C) : 𝟙_ C ⟶ A :=
  quantumTrace (κ ≪≫ κ).symm (Monodromy.scale κ 1 M) V

omit [BraidedCategory C] [RightRigidCategory C] in
/-- The product of two invariant elements of an algebra.  For an algebra `A` on which a bialgebra
`G` acts, these are the `a` in `A` with `ξ a = ε(ξ) a` for all `ξ` in `G`, and the product is that
of `A`: `AGS.bijOn_invariantElements`.

See more: alekseev-schomerus-representation-theory-chern p.12
Convention: an invariant element is a morphism out of the unit object; the product is that of the algebra. -/
def invariantMul {A : C} [MonObj A] (x y : 𝟙_ C ⟶ A) : 𝟙_ C ⟶ A :=
  (λ_ (𝟙_ C)).inv ≫ (x ⊗ₘ y) ≫ μ[A]

end AGS

namespace DefectTQFT

open _root_.AGS

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C]

/-- The projection `χ^a = N d(a) ∑_b S_{a b} c(b̄)` of a monodromy `M` at a class `a` of simple
objects, with `N = (∑ d²)^(-1/2)`, `S_{a b} = N s_{a b}` and `c` the quantum characters of `M`:
`DefectTQFT.characterProjection_eq_sum_quantumCharacter`.  The sum is indexed by `b̄`, so its
coefficients are the traces of the double braidings of `a` with the duals.  For the unit class it is
the projection on trivial holonomy `AGS.flatnessProjection`.  The number `D² = ∑ d²` is
`TensorCat.premodularDim`, which is `0` by default in a category that is not pre-modular, and so is
the projection there.  For matrices natural in the object, as those of the loops are, the value does
not depend on the representatives of the classes
(`FurtherTheory.AGS.IsNatural.characterProjection_eq`).  In a modular category the `χ^a` of the
loops around the boundary and around the marked points are central orthogonal idempotents with sum
`1` (`DefectTQFT.characterProjection_surface`), and `χ^a` fixes exactly the invariant elements on
which the quantum characters of the loop have the values `s_{a b} / d(a)`
(`DefectTQFT.invariantMul_characterProjection_eq_iff`).

See more: alekseev-schomerus-representation-theory-chern p.14
Convention: the source's `c^I = κ_I tr_q(M^I)` is `AGS.quantumTrace` of `κ_I M^I`, the factor being part of `M`, with no relation assumed; `N d(a) S_{a b} = d(a) s_{a b} / D²`; outside the source's modular categories the same expression, `0` for vanishing `D²` or infinitely many nonzero terms. -/
noncomputable def characterProjection (θ : 𝟭 C ≅ 𝟭 C) {A : C} (M : Monodromy A)
    (a : TensorCat.SimpleClass C) : 𝟙_ C ⟶ A :=
  (premodularDim k θ)⁻¹ • ribbonScalarDim k θ a.out •
    ∑ᶠ b : TensorCat.SimpleClass C,
      endScalar k (sPairing θ a.out ((b.out)ᘁ : C)) • quantumTrace θ M b.out

end DefectTQFT

namespace AGS

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C]

/-- The sum `D⁻² ∑ d(a) tr_q(N^a)` of q-traces of a family of matrices `N`, over the classes of
simple objects. -/
noncomputable def traceProjection (θ : 𝟭 C ≅ 𝟭 C) {A : C} (N : Monodromy A) : 𝟙_ C ⟶ A :=
  (premodularDim k θ)⁻¹ •
    ∑ᶠ a : TensorCat.SimpleClass C, ribbonScalarDim k θ a.out • quantumTrace θ N a.out

/-- The projection on trivial holonomy `χ⁰ = D⁻² ∑ d(a) c(a)` of a monodromy `M`, where
`c(a) = κ_a tr_q(M^a)` are the quantum characters, the dimensions `d(a)` of the simple objects `a`
are those of the twist `κ⁻²` and `D²` is the sum of their squares, one for each class.  By
`AGS.flatnessProjection_eq_characterProjection` this is the member `χ⁰` of the family of projections
`χ^K = N d(K) ∑ S_{K a} c(ā)`.  The sum `D²` is `TensorCat.premodularDim`, which is `0` by default
in a category that is not pre-modular, and so is the projection there.  For matrices natural in the
object, as those of the loops are, the value does not depend on the representatives of the classes
(`FurtherTheory.AGS.IsNatural.flatnessProjection_eq`).  In a modular category the one of the loop
around the cilium fixes exactly the invariant elements on which that loop is trivial,
`M^V = κ_V⁻¹ e^V`: `FurtherTheory.AGS.invariantMul_flatnessProjection_eq_iff`.

See more: alekseev-schomerus-representation-theory-chern p.14
Convention: `S_{00} S_{0a} = d(a)/D²` is used, and `d(a) = d(ā)`; the member `K = 0` of the family `χ^K` of `DefectTQFT.characterProjection`; the source's category is modular and its `κ` a root of `v`, elsewhere the same expression is taken, with `0` for a vanishing `D²` or infinitely many nonzero terms. -/
noncomputable def flatnessProjection (κ : 𝟭 C ≅ 𝟭 C) {A : C} (M : Monodromy A) : 𝟙_ C ⟶ A :=
  traceProjection k (κ ≪≫ κ).symm (Monodromy.scale κ 1 M)

/-- The linear map `e` projects the invariant elements of the algebra `A` onto the part `𝔸` cut out
by `p`: it is surjective and multiplicative, carries `p` to `1` and vanishes on exactly the
elements that `p` kills. -/
def IsCornerMap {A : C} [MonObj A] (p : 𝟙_ C ⟶ A) {𝔸 : Type*} [Semiring 𝔸] [Algebra k 𝔸]
    (e : (𝟙_ C ⟶ A) →ₗ[k] 𝔸) : Prop :=
  Function.Surjective e ∧ (∀ x y, e (invariantMul x y) = e x * e y) ∧ e p = 1 ∧
    ∀ x, e x = 0 ↔ invariantMul p x = 0

/-- `𝔸` is the part `p A^inv` of the invariant elements of the algebra `A` cut out by `p`: `p` is
a central idempotent, and a linear multiplicative surjection from the invariant elements to `𝔸`
carries `p` to `1` and vanishes on exactly the elements that `p` kills. -/
def IsCornerAlgebra {A : C} [MonObj A] (p : 𝟙_ C ⟶ A) (𝔸 : Type*) [Semiring 𝔸] [Algebra k 𝔸] :
    Prop :=
  invariantMul p p = p ∧ (∀ x, invariantMul p x = invariantMul x p) ∧
    ∃ e : (𝟙_ C ⟶ A) →ₗ[k] 𝔸, IsCornerMap k p e

/-- The element `χ⁰ ∏_ν χ^(K ν)`: the projection on trivial holonomy of the monodromy `M` around
the cilium, times the projections at the labels of the loops around the marked points. -/
noncomputable def markedProjection (κ : 𝟭 C ≅ 𝟭 C) (F : BraidedCategory.CoendAlgebra C)
    [∀ X : C, (tensorLeft X).IsLeftAdjoint] (g : ℕ) {m : ℕ} (K : Fin m → TensorCat.SimpleClass C)
    (M : Monodromy (graphAlgebra F g m).X) : 𝟙_ C ⟶ (graphAlgebra F g m).X :=
  ((List.finRange m).map fun j => DefectTQFT.characterProjection k (κ ≪≫ κ).symm
    (Monodromy.scale κ 1 (loopMonodromy κ (graphPattern g m) F (Fin.natAdd (2 * g) j))) (K j)).foldl
      invariantMul (flatnessProjection k κ M)

/-- The product of two matrices with entries in the algebra `A`, morphisms `X ⟶ Y ⊗ A` and
`Y ⟶ Z ⊗ A`. -/
def matrixMul {A : C} [MonObj A] {X Y Z : C} (x : X ⟶ Y ⊗ A) (y : Y ⟶ Z ⊗ A) : X ⟶ Z ⊗ A :=
  x ≫ y ▷ A ≫ (α_ Z A A).hom ≫ Z ◁ μ[A]

/-- A morphism as a matrix with constant entries in the algebra `A`. -/
def constMatrix (A : C) [MonObj A] {X Y : C} (f : X ⟶ Y) : X ⟶ Y ⊗ A :=
  f ≫ (ρ_ Y).inv ≫ Y ◁ η[A]

omit [Linear k C] in
/-- The maps `s` are the `*` of the matrices with entries in the graph algebra `L_{g,m}`: a
conjugate-linear involution that reverses products and respects the tensor product with an object on
the left.  Constant matrices go to their adjoints, and the matrix `M^V` of every loop is unitary:
`(M^V)^*` is inverse to `M^V`. -/
def IsGraphStar [Linear ℂ C] [DaggerCategory C] (κ : 𝟭 C ≅ 𝟭 C)
    (F : BraidedCategory.CoendAlgebra C) [∀ X : C, (tensorLeft X).IsLeftAdjoint] (g m : ℕ)
    (s : ∀ X Y : C, (X ⟶ Y ⊗ (graphAlgebra F g m).X) → (Y ⟶ X ⊗ (graphAlgebra F g m).X)) :
    Prop :=
  let c {X Y : C} (f : X ⟶ Y) := constMatrix (graphAlgebra F g m).X f
  (∀ X Y (a : ℂ) x y, s X Y (a • x + y) = star a • s X Y x + s X Y y) ∧
    (∀ X Y x, s Y X (s X Y x) = x) ∧
    (∀ X Y Z x y, s X Z (matrixMul x y) = matrixMul (s Y Z y) (s X Y x)) ∧
    (∀ W X Y x, s (W ⊗ X) (W ⊗ Y) (W ◁ x ≫ (α_ W Y _).inv) = W ◁ s X Y x ≫ (α_ W X _).inv) ∧
    (∀ X Y (f : X ⟶ Y), s X Y (c f) = c (DaggerCategory.dagger f)) ∧
    ∀ i V, let M := tensorLeftHomEquiv V V (Vᘁ : C) _ (loopMonodromy κ (graphPattern g m) F i V)
      matrixMul M (s V V M) = c (𝟙 V) ∧ matrixMul (s V V M) M = c (𝟙 V)

/-- The `*` of an invariant element `x` of the algebra `A`, which is a matrix with one entry, when
`s` is the `*` of the matrices. -/
def invariantStar {A : C} (s : ∀ X Y : C, (X ⟶ Y ⊗ A) → (Y ⟶ X ⊗ A)) (x : 𝟙_ C ⟶ A) : 𝟙_ C ⟶ A :=
  s _ _ (x ≫ (λ_ A).inv) ≫ (λ_ A).hom

/-- The algebra `𝔸` inherits the `*` of the graph algebra `L_{g,m}` along the map `e` from its
invariant elements.  Whenever adjoints of the morphisms make the category, with the field `k`
identified with the complex numbers by `c`, a unitary braided fusion category, the graph algebra has
a `*`, and `𝔸` has exactly one `*` that is conjugate-linear and that `e` respects. -/
def InheritsStar (κ : 𝟭 C ≅ 𝟭 C) (F : BraidedCategory.CoendAlgebra C)
    [∀ X : C, (tensorLeft X).IsLeftAdjoint] (g m : ℕ) {𝔸 : Type*} [Semiring 𝔸] [Algebra k 𝔸]
    (e : (𝟙_ C ⟶ (graphAlgebra F g m).X) →ₗ[k] 𝔸) : Prop :=
  ∀ (_ : Linear ℂ C) (_ : DaggerCategory C) (c : k ≃+* ℂ),
    (∀ (a : k) (X Y : C) (f : X ⟶ Y), c a • f = a • f) →
    (∃ _ : IsFusion ℂ C, IsUnitaryBraidedFusion C) →
      (∃ s, IsGraphStar κ F g m s) ∧
        ∃! _ : StarRing 𝔸, (∀ (a : k) (x : 𝔸), star (a • x) = c.symm (star (c a)) • star x) ∧
          ∀ s, IsGraphStar κ F g m s → ∀ x, e (invariantStar s x) = star (e x)

/-- The `k`-algebra `𝔸` is the moduli algebra of the surface of genus `g` with `m` marked points
labelled by the classes `K` of simple objects: the category is modular for the twist `κ⁻²`, and
in the invariant elements of the graph algebra `L_{g,m}` the element `χ⁰ ∏_ν χ^(K ν)` is a central
idempotent which cuts out `𝔸`.  Over an algebraically closed field this means that `𝔸` is the
quotient of the invariant elements by the relations `c^b = d(b)` for the loop around the cilium and
`c^b = s_{K_ν b} / d(K_ν)` for the loop around the `ν`-th marked point
(`FurtherTheory.AGS.isModuliAlgebra_iff_relations`).  Here `χ⁰` belongs to the loop around the
cilium and `χ^(K ν)` to the one around the `ν`-th marked point, in the order of these loops at the
vertex; the order of the labels does not matter (`FurtherTheory.AGS.isModuliAlgebra_comp_perm`).
It is a `*`-algebra: over a unitary category the graph algebra has a `*`, and `𝔸` exactly one that
the projection from the invariant elements respects, which follows from the rest
(`FurtherTheory.AGS.isModuliAlgebra_iff_isCornerAlgebra`,
`FurtherTheory.AGS.exists_star_of_isModuliAlgebra`).

Convention: the quotient by the flatness relations is read as `χ⁰ ∏ χ L^inv` (finite-dimensional case), up to isomorphism; adjoints are no datum: each choice that makes the category unitary gives `𝔸` its `*`; the product is required central idempotent; marked points count as the loops of `graphAlgebra`. 

See more: alekseev-schomerus-representation-theory-chern p.12; alekseev-schomerus-representation-theory-chern p.14; alekseev-schomerus-representation-theory-chern p.36 -/
structure IsModuliAlgebra (κ : 𝟭 C ≅ 𝟭 C) (F : BraidedCategory.CoendAlgebra C)
    [∀ X : C, (tensorLeft X).IsLeftAdjoint] (g : ℕ) {m : ℕ} (K : Fin m → TensorCat.SimpleClass C)
    (𝔸 : Type*) [Semiring 𝔸] [Algebra k 𝔸] : Prop where
  isModular : TensorCat.IsModular k (κ ≪≫ κ).symm
  exists_monodromy : ∃ M : Monodromy (graphAlgebra F g m).X, IsBoundaryMonodromy κ F g m M ∧
    IsCornerAlgebra k (markedProjection k κ F g K M) 𝔸 ∧
      ∀ e : (𝟙_ C ⟶ (graphAlgebra F g m).X) →ₗ[k] 𝔸,
        IsCornerMap k (markedProjection k κ F g K M) e → InheritsStar k κ F g m e

end AGS
