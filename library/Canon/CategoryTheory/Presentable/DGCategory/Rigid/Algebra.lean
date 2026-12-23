import Canon.CategoryTheory.Presentable.DGCategory.Rigid
import Canon.InfinityCat.AdjointableFamily
import Canon.InfinityCat.EnvelopingAlgebra.Commutative
import Canon.Lemmas.InfinityCat.CatElements.HornLifts

/-!
# Rigid algebras

An algebra `A` in a monoidal infinity-category has tensor powers `1`, `A`, `A ⊗ A` and so on.  They
form one family: a morphism `[m] → [n]` of `Δᵒᵖ` cuts `m` copies of `A` into `n` groups, and the
value of the family at this morphism is the list of the tensor products of the groups.  Its maps are
made of the unit and the multiplication of `A`.

If the objects are infinity-categories, `A` is rigid when the unit `1 ⟶ A` and the multiplication
`A ⊗ A ⟶ A` have right adjoints that preserve colimits and are linear.

## Main definitions

* `ComplementaryLemmas.IsPushforwardFamily`: the family of tensor products of a section.
* `ComplementaryLemmas.IsRigidFamily`: the unit and the multiplication of a family of infinity-categories
  have right adjoints that preserve colimits and are linear.
* `ComplementaryLemmas.IsRigidAlgebra`: rigidity of an algebra in a monoidal infinity-category of
  infinity-categories.
* `SSet.MonoidalDGCatCont`: the monoidal DG categories over `R`.
* `SSet.MonoidalDGCatCont.IsRigid`: the rigid ones.
-/

universe w u

open CategoryTheory SSet Simplicial Opposite Limits InfinityCat SimplexCategory

noncomputable section

namespace ComplementaryLemmas

/-- The functor that sends an object to its identity, as an arrow. -/
@[simps]
def identityArrow (P : Type*) [Category* P] : P ⥤ Arrow P where
  obj a := Arrow.mk (𝟙 a)
  map f := Arrow.homMk f f

/-- Let `p` be a coCartesian fibration over the nerve of `P`, with a section `s`.  A map `B` from
the arrows of `P` is the *family of pushforwards* of `s` if `B f` is the pushforward of `s a` along
`f` for each arrow `f : a ⟶ b`, naturally in `f`: it lies over `b`, it is `s` on the identities, and
a morphism of arrows that is invertible on the sources goes to a coCartesian edge. -/
structure IsPushforwardFamily {P : Type u} [Category.{0} P] {X : SSet.{u}} (p : X ⟶ nerve P)
    (s : nerve P ⟶ X) (B : nerve (Arrow P) ⟶ X) : Prop where
  /-- The value at an arrow lies over its target. -/
  comp_proj : B ≫ p = nerveMap Arrow.rightFunc
  /-- The value at an identity is that of the section. -/
  onIdentities : nerveMap (identityArrow P) ≫ B = s
  /-- Morphisms of arrows with invertible part on the sources go to coCartesian edges. -/
  isCoCartesianEdge {f g : Arrow P} (e : f ⟶ g) : IsIso e.left →
    IsCoCartesianEdge p (B.app _ (nerve.edgeMk e).edge)

namespace TensorPower

variable {a b a' b' : SimplexCategory}

/-- The arrow of `Δᵒᵖ` given by a map `f : [b] → [a]`.  It stands for `a` copies of an algebra that
are cut into the groups `f (i - 1) < j ≤ f i`, for `i = 1, …, b`, and multiplied in each group. -/
abbrev of (f : b ⟶ a) : Arrow (DeltaN.{u} 1)ᵒᵖ :=
  Arrow.mk (Quiver.Hom.op (show DeltaN.of.{u} (fun _ : Fin 1 => b) ⟶ DeltaN.of fun _ => a from
    fun _ => f))

/-- The morphism from `f` to `f'` that multiplies the factors by `g` and the groups by `h`. -/
def map {f : b ⟶ a} {f' : b' ⟶ a'} (g : a' ⟶ a) (h : b' ⟶ b) (w : h ≫ f = f' ≫ g) :
    of.{u} f ⟶ of f' :=
  Arrow.homMk (Quiver.Hom.op (show DeltaN.of.{u} (fun _ : Fin 1 => a') ⟶ DeltaN.of fun _ => a from
    fun _ => g)) (Quiver.Hom.op (show DeltaN.of.{u} (fun _ : Fin 1 => b') ⟶ DeltaN.of fun _ => b from
    fun _ => h)) (Quiver.Hom.unop_inj (funext fun _ => w.symm))

/-- The unit `1 ⟶ A`. -/
def unit : of.{u} (σ 0 : ⦋1⦌ ⟶ ⦋0⦌) ⟶ of (𝟙 ⦋1⦌) :=
  map (σ 0) (𝟙 _) (by simp)

/-- The multiplication `A ⊗ A ⟶ A`. -/
def mul : of.{u} (δ 1 : ⦋1⦌ ⟶ ⦋2⦌) ⟶ of (𝟙 ⦋1⦌) :=
  map (δ 1) (𝟙 _) (by simp)

end TensorPower

open TensorPower

/-- Let the coCartesian fibration `π` be the family of tensor powers of an algebra `A`, where each
power is an infinity-category and a list of powers is the product of its entries.  The family is
*rigid* if

* the unit `u : 1 ⟶ A` has a right adjoint `u'` that preserves colimits and is linear over `1`: the
  map `r · u' a ⟶ u' (r · a)` is an equivalence;
* the multiplication `m : A ⊗ A ⟶ A` has a right adjoint `m'` that preserves colimits and is linear
  over `A` from the left and from the right: the maps `a · m' x ⟶ m' (a x)` and
  `m' x · a ⟶ m' (x a)` are equivalences.

These are the canonical maps, the mates of the linearity of `u` and of `m`. -/
structure IsRigidFamily {X : SSet.{u}} (π : X ⟶ nerve (Arrow (DeltaN.{u} 1)ᵒᵖ))
    [InnerFibration π] : Prop where
  /-- The unit has a right adjoint that preserves colimits. -/
  unit_continuous : ∃ t : Transport π unit, HasContinuousRightAdjoint.{w} t.functor.hom
  /-- The multiplication has a right adjoint that preserves colimits. -/
  mul_continuous : ∃ t : Transport π mul, HasContinuousRightAdjoint.{w} t.functor.hom
  /-- In the square from `(1, 1)` to `1` and `(1, A)` to `A`, the right adjoint of the unit is
  linear. -/
  unit_linear : IsRightAdjointableAlong π
    (TensorPower.map (σ 0) (𝟙 _) (Subsingleton.elim _ _) :
      of (σ 0 ≫ σ 0 : ⦋2⦌ ⟶ ⦋0⦌) ⟶ of (σ 0 : ⦋2⦌ ⟶ ⦋1⦌))
    (TensorPower.map (𝟙 _) (δ 1) (Subsingleton.elim _ _) : _ ⟶ of (σ 0 : ⦋1⦌ ⟶ ⦋0⦌))
    (TensorPower.map (𝟙 _) (δ 1) (by decide) : _ ⟶ of (𝟙 ⦋1⦌)) unit
  /-- In the square from `(A, A ⊗ A)` to `A ⊗ A` and `(A, A)` to `A`, the right adjoint of the
  multiplication is linear from the left. -/
  mul_left : IsRightAdjointableAlong π
    (TensorPower.map (δ 2) (𝟙 _) (by simp) : of (δ 2 : ⦋2⦌ ⟶ ⦋3⦌) ⟶ of (𝟙 ⦋2⦌))
    (TensorPower.map (δ 1) (δ 1) (by decide) : _ ⟶ of (δ 1 : ⦋1⦌ ⟶ ⦋2⦌))
    (TensorPower.map (δ 1) (δ 1) (by simp) : _ ⟶ of (𝟙 ⦋1⦌)) mul
  /-- In the square from `(A ⊗ A, A)` to `A ⊗ A` and `(A, A)` to `A`, the right adjoint of the
  multiplication is linear from the right. -/
  mul_right : IsRightAdjointableAlong π
    (TensorPower.map (δ 1) (𝟙 _) (by simp) : of (δ 1 : ⦋2⦌ ⟶ ⦋3⦌) ⟶ of (𝟙 ⦋2⦌))
    (TensorPower.map (δ 2) (δ 1) (by decide) : _ ⟶ of (δ 1 : ⦋1⦌ ⟶ ⦋2⦌))
    (TensorPower.map (δ 1) (δ 1) (by simp) : _ ⟶ of (𝟙 ⦋1⦌)) mul

variable {V : SSet.{u + 1}} (q : V ⟶ NFin.{u + 1}) (U : V ⟶ PrLTensor.{w, u})

/-- The infinity-categories of a family of tensor products in `q`, read through `U`. -/
def familyDiagram (B : nerve (Arrow (DeltaN.{u + 1} 1)ᵒᵖ) ⟶ associativeMonoidalTotal q) :
    SSet.uliftFunctor.{u + 1, u}.obj (nerve (Arrow (DeltaN.{u} 1)ᵒᵖ)) ⟶ CatInfty.{u} :=
  liftedNerveMap (DeltaN.changeUniverse 1).mapArrow ≫ B ≫ pullback.fst q _ ≫ U ≫
    PrLTensor.inclusion ≫ CatInftyTimes.product

/-- Let `q` be a symmetric monoidal infinity-category with a lax symmetric monoidal functor `U` to
the presentable infinity-categories, such as those that are linear over a base.  An algebra `A` in
`q` is *rigid* if the unit `1 ⟶ A` and the multiplication `A ⊗ A ⟶ A` have right adjoints that
preserve colimits and are linear, the first over `1` and the second over `A` from both sides. -/
def IsRigidAlgebra (A : NDelta.{u + 1} 1 ⟶ associativeMonoidalTotal q) : Prop :=
  ∃ B, IsPushforwardFamily (associativeMonoidal q) A B ∧
    have := innerFibration_catElementsProj (familyDiagram q U B)
    IsRigidFamily.{w} (catElements.proj (familyDiagram q U B))

/-- The monoidal infinity-category `R-mod`, for a presentable infinity-category `R` with a symmetric
monoidal structure that preserves colimits in each variable: its objects are the presentable
infinity-categories on which `R` acts, and its tensor product is the one over `R`. -/
abbrev linearCategories (R : (commutativeAlgebras PrLTensor.proj.{w, u}) _⦋0⦌) :
    associativeMonoidalTotal (commutativeModulesOver.proj PrLTensor.proj.{w, u} R) ⟶
      NDelta.{u + 1} 1 :=
  associativeMonoidal (commutativeModulesOver.proj PrLTensor.proj R)

end ComplementaryLemmas

namespace SSet

open ComplementaryLemmas

/-- A *monoidal DG category* over `R`: an associative algebra in `R-mod` with its tensor product over
`R`. So its tensor product is `R`-linear and preserves colimits in each variable, `R` acts through
objects that commute with all others, and all laws hold up to all higher homotopies. For the complexes
of vector spaces over a field `k` as `R` these are the monoidal DG categories over `k`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, Definition B.9.6.
Catalogue: rt-def-rigid-monoidal-category-2. -/
def MonoidalDGCatCont (R : (commutativeAlgebras PrLTensor.proj.{w, u}) _⦋0⦌) : Type (u + 1) :=
  {A : NDelta.{u + 1} 1 ⟶ associativeMonoidalTotal (commutativeModulesOver.proj PrLTensor.proj R) //
    IsDeltaAlg (𝟙 _) (linearCategories.{w} R) A}

/-- A monoidal DG category `C` over `R` is *rigid* if the unit `R ⟶ C` has an `R`-linear right adjoint
that preserves colimits, and the multiplication `C ⊗ C ⟶ C`, from the tensor product over `R`, has a
right adjoint that preserves colimits and is `C`-linear from the left and from the right.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, Definition B.9.6.
Catalogue: rt-def-rigid-monoidal-category-2. -/
def MonoidalDGCatCont.IsRigid {R : (commutativeAlgebras PrLTensor.proj.{w, u}) _⦋0⦌}
    (C : MonoidalDGCatCont R) : Prop :=
  IsRigidAlgebra _ (FurtherTheory.forgetLinear R) C.1

end SSet
