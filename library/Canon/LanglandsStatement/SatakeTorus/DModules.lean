import Canon.ClassicalLanglands.TwistedProduct
import Canon.LanglandsSatake.Torus.Convolution
import Canon.LanglandsStatement.Satake.Torus
import Canon.Lemmas.StatementNotions.SatakeTorus.CrystalDescent
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pushforward

/-!
# Equivariant D-modules on the affine Grassmannian of a torus and their convolution

The affine Grassmannian `Gr_T = LT/L⁺T` is used here through its functor of points, with no
reference to the set of its rational points: a D-module is a crystal on this functor, and an
equivariant one carries isomorphisms along the action of `L⁺T` that compose.  The convolution of
two such D-modules is the direct image of their twisted external product along the convolution map
`m : Gr_T ×̃ Gr_T → Gr_T`.

## Main definitions

* `StatementNotions.SatakeTorus.Equivariance`: equivariant structures on crystals.
* `StatementNotions.SatakeTorus.TorusDModule`: the Satake category on the ind-scheme `Gr_T`.
* `StatementNotions.SatakeTorus.TwistedProduct`: twisted external products.
* `StatementNotions.SatakeTorus.ConvolutionProduct`: convolution products.
* `StatementNotions.SatakeTorus.ConvolutionStructure`: convolution as a monoidal structure.
* `StatementNotions.SatakeTorus.IsFibrewise`: a comparison with stalks respects the fibres.
* `StatementNotions.SatakeTorus.IsConvolution`: a comparison respects convolution.
-/

noncomputable section

universe u w

open CategoryTheory Opposite AlgebraicGeometry MonoidalCategory LanglandsStatement
open scoped TensorProduct

namespace StatementNotions.SatakeTorus

variable {k H : Type u} [CommRing k] [CommRing H] [HopfAlgebra k H]

/-- The point of the affine Grassmannian given by a coset. -/
def cosetPoint {R : CommAlgCat.{u} k} (c : AffineGrassmannian k H R) :
    (loopQuotient k H).obj R :=
  (toSheafify (affineFppfTopology (CommRingCat.of k))
    (unopUnop _ ⋙ loopCosetFunctor k H ⋙ uliftFunctor.{u + 1})).app (op (op R)) (ULift.up c)

/-- The value of a crystal on the affine Grassmannian at the point of a coset. -/
abbrev cosetValue (A : Crystal (loopQuotient k H)) (R : CommAlgCat.{u} k)
    (c : AffineGrassmannian k H ((CommAlgCat.nilradicalReduction k).obj R)) : ModuleCat.{u} R :=
  A.value R (cosetPoint c)

/-- The point `z` of `Gr = LG/L⁺G` is the translate `g y` of the point `y` by the loop `g`:
wherever `y` becomes the class of a loop `l`, `z` becomes that of `g l`. -/
def IsTranslate {R : CommAlgCat.{u} k} (g : LoopGroup k H R) (y z : (loopQuotient k H).obj R) :
    Prop :=
  ∀ ⦃S : CommAlgCat.{u} k⦄ (f : R ⟶ S) (g' l : LoopGroup k H S),
    (loopGroupPresheaf k H).map f g = g' →
      (loopQuotient k H).map f y = loopQuotientPoint k H S l →
        (loopQuotient k H).map f z = loopQuotientPoint k H S (g' * l)

/-- An **equivariant structure** for the arc group `L⁺G` on a D-module `A` on `Gr = LG/L⁺G`: an
isomorphism between the inverse images of `A` along the projection and the action
`L⁺G × Gr → Gr`, that is isomorphisms of the value at `y` with that at `g y`, natural in the arc `g`
and the point `y`.  As for perverse sheaves (Zhu, A.1.1) it is the identity at the unit and
satisfies the cocycle condition.  Here `k` is any commutative ring, `G = Spec H` any affine group
scheme over it and `A` any crystal; in the sources `k` is an algebraically closed field.

See more: beilinson-drinfeld-hitchin p.305, zhu-intro-affine-grassmannians p.88
Convention: a D-module on Gr is a crystal, an O-module on the functor R ↦ Gr(R_red), and the group that acts on it is R ↦ L⁺G(R_red); so the isomorphism of the two inverse images is given at the points of L⁺G × LG/L⁺G over reduced quotients. -/
structure Equivariance (A : Crystal (loopQuotient k H)) where
  /-- The isomorphism along an arc. -/
  act : ∀ {R : CommAlgCat.{u} k} {g : ArcGroup k H (Red R)} {y z : (loopQuotient k H).obj (Red R)},
    IsTranslate (ArcGroup.toLoopGroup k H _ g) y z → (A.value R y ≃ₗ[R] A.value R z)
  /-- It commutes with the maps of points. -/
  natural : ∀ {R S : CommAlgCat.{u} k} (f : R ⟶ S) {g : ArcGroup k H (Red R)}
    {g' : ArcGroup k H (Red S)} {y z : (loopQuotient k H).obj (Red R)}
    {y' z' : (loopQuotient k H).obj (Red S)}
    (h : IsTranslate (ArcGroup.toLoopGroup k H _ g) y z)
    (h' : IsTranslate (ArcGroup.toLoopGroup k H _ g') y' z'),
    (arcGroupFunctor k H).map (redMap f) g = g' →
    ∀ (hy : (loopQuotient k H).map (redMap f) y = y')
      (hz : (loopQuotient k H).map (redMap f) z = z') (v : A.value R y),
      act h' (A.transition f hy v) = A.transition f hz (act h v)
  /-- The unit acts by the identity. -/
  act_one : ∀ {R : CommAlgCat.{u} k} {y : (loopQuotient k H).obj (Red R)}
    (h : IsTranslate (ArcGroup.toLoopGroup k H _ 1) y y) (v : A.value R y), act h v = v
  /-- A product of arcs acts by the composite. -/
  act_mul : ∀ {R : CommAlgCat.{u} k} {g g' : ArcGroup k H (Red R)}
    {y z w : (loopQuotient k H).obj (Red R)}
    (h' : IsTranslate (ArcGroup.toLoopGroup k H _ g') y z)
    (h : IsTranslate (ArcGroup.toLoopGroup k H _ g) z w)
    (hh' : IsTranslate (ArcGroup.toLoopGroup k H _ (g * g')) y w) (v : A.value R y),
    act hh' v = act h (act h' v)

variable (k H) in
/-- A crystal on `LG/L⁺G` has finite-dimensional values at the rational points and lives on a
finite set of them: it is zero at each point over an algebra of finite type none of whose
restrictions to finite field extensions of `k` comes from that set. -/
def IsFiniteHolonomic (A : Crystal (loopQuotient k H)) : Prop :=
  (∀ y, Module.Finite k (A.value (CommAlgCat.of k k) y)) ∧
    ∃ S : Set ((loopQuotient k H).obj
        ((CommAlgCat.nilradicalReduction k).obj (CommAlgCat.of k k))), S.Finite ∧
      ∀ R : CommAlgCat.{u} k, Algebra.FiniteType k R →
        ∀ y, (∀ L : CommAlgCat.{u} k, IsField L → Module.Finite k L → ∀ (f : R ⟶ L), ∀ s ∈ S,
            (loopQuotient k H).map ((CommAlgCat.nilradicalReduction k).map f) y ≠
              (loopQuotient k H).map ((CommAlgCat.nilradicalReduction k).map
                (CommAlgCat.ofHom (Algebra.ofId k L))) s) →
          Subsingleton (A.value R y)

section Torus

/-- The category of `L⁺T`-equivariant coherent, or equivalently holonomic, D-modules on the affine
Grassmannian `Gr_T = LT/L⁺T` (Beilinson and Drinfeld, 5.3.4).  Here `T = Spec k[M]` is a torus, `M`
being free of finite rank, over an algebraically closed field `k` of characteristic zero.  With the
convolution product this is the **Satake category** of `T`.

See more: zhu-intro-affine-grassmannians p.64, zhu-intro-affine-grassmannians p.88
Convention: in characteristic 0, D-modules in degree zero stand for the source's equivariant perverse ℓ-adic sheaves; they are left crystals, quasi-coherent modules on R ↦ Gr_T(R_red). Holonomic with finite support: finite-dimensional at rational points, zero off finitely many, as (Gr_T)_red is discrete. -/
structure TorusDModule (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (M : Type u) [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M] where
  /-- The crystal. -/
  crystal : Crystal (loopQuotient k (AddMonoidAlgebra k M))
  /-- It is holonomic with finite support. -/
  isFiniteHolonomic : IsFiniteHolonomic k (AddMonoidAlgebra k M) crystal
  /-- The equivariant structure for the arc group. -/
  equivariance : Equivariance crystal

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {M : Type u} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]

/-- The value of an object of the Satake category at a coset. -/
abbrev TorusDModule.value (A : TorusDModule k M) (R : CommAlgCat.{u} k)
    (c : AffineGrassmannian k (AddMonoidAlgebra k M) ((CommAlgCat.nilradicalReduction k).obj R)) :
    ModuleCat.{u} R :=
  cosetValue A.crystal R c

/-- A map in the Satake category: a map of crystals commuting with the equivariant structures. -/
def TorusDModule.Hom (A B : TorusDModule k M) :=
  {map : A.crystal ⟶ B.crystal // ∀ {R : CommAlgCat.{u} k}
    {g : ArcGroup k (AddMonoidAlgebra k M) (Red R)}
    {y z : (loopQuotient k (AddMonoidAlgebra k M)).obj (Red R)}
    (h : IsTranslate (ArcGroup.toLoopGroup k (AddMonoidAlgebra k M) _ g) y z)
    (v : A.crystal.value R y),
    Crystal.valueMap map R z (A.equivariance.act h v) =
      B.equivariance.act h (Crystal.valueMap map R y v)}

instance : Category (TorusDModule k M) where
  Hom := TorusDModule.Hom
  id _ := ⟨𝟙 _, fun _ _ => rfl⟩
  comp φ ψ := ⟨φ.1 ≫ ψ.1, fun {R} _ _ _ h v =>
    (congrArg (Crystal.valueMap ψ.1 R _) (φ.2 h v)).trans (ψ.2 h _)⟩
  id_comp φ := Subtype.ext (Category.id_comp φ.1)
  comp_id φ := Subtype.ext (Category.comp_id φ.1)
  assoc φ ψ χ := Subtype.ext (Category.assoc φ.1 ψ.1 χ.1)

/-- The map on values at a coset. -/
abbrev TorusDModule.valueMap {A B : TorusDModule k M} (φ : A ⟶ B) (R : CommAlgCat.{u} k)
    (c : AffineGrassmannian k (AddMonoidAlgebra k M) ((CommAlgCat.nilradicalReduction k).obj R)) :
    A.value R c ⟶ B.value R c :=
  Crystal.valueMap φ.1 R _

/-- The value at a rational point, as a functor. -/
def TorusDModule.fibre (y : TorusGrassmannianPoints k M) :
    TorusDModule k M ⥤ ModuleCat.{u} k where
  obj A := A.value (CommAlgCat.of k k) ((loopCosetFunctor k (AddMonoidAlgebra k M)).map
    ((CommAlgCat.toReduction k).app (CommAlgCat.of k k)) (Additive.toMul y))
  map φ := TorusDModule.valueMap φ (CommAlgCat.of k k) _

/-- A functor from the Satake category on `Gr_T` to the category of stalks at the rational points
respects the fibres: at each rational point the stalk of the image is the value there, naturally.
D-modules over an algebraically closed field of characteristic zero stand here for the source's
perverse `ℓ`-adic sheaves.

See more: zhu-intro-affine-grassmannians p.64 -/
def IsFibrewise (Φ : TorusDModule k M ⥤ TorusSatakeCat k M) : Prop :=
  ∀ y : TorusGrassmannianPoints k M,
    Nonempty (Φ ⋙ TorusSatakeCat.stalks (k := k) (M := M) ⋙ GradedObject.eval y ≅
      TorusDModule.fibre y)

end Torus

/-! ### Convolution -/

section InverseImage

variable {F G : CommAlgCat.{u} k ⥤ Type w} (φ : F ⟶ G)

/-- The inverse image of a family of modules over the de Rham points along a map of functors. -/
def inverseImageModules : PointModules G ⥤ PointModules F :=
  PresheafOfModules.pushforward₀OfCommRingCat (CategoryOfElements.map
    (Functor.whiskerLeft (CommAlgCat.nilradicalReduction k) φ)).op (pointAlgebra G)

theorem isCartesian_inverseImageModules {A : PointModules G} (hA : IsCartesian G A) :
    IsCartesian F ((inverseImageModules φ).obj A) := fun {_ _} f =>
  hA ((CategoryOfElements.map
    (Functor.whiskerLeft (CommAlgCat.nilradicalReduction k) φ)).op.op.map f)

/-- The **inverse image** of crystals along a map of functors of points `φ`: the value at a point
`y` is that at `φ y`. -/
def Crystal.inverseImage : Crystal G ⥤ Crystal F :=
  (IsCartesian F).lift ((IsCartesian G).ι ⋙ inverseImageModules φ) fun A =>
    isCartesian_inverseImageModules φ A.property

end InverseImage

/-- The point `p` of the convolution Grassmannian `Gr ×̃ Gr = LG ×^{L⁺G} Gr` is the class `[g, y]`
of a loop `g` and a point `y`, where `x` is the class of `g` and `z = g y` the image of `p` under
the convolution map: it lies over `x` and is carried to `z`. -/
def IsTwistedClass {R : CommAlgCat.{u} k} (g : LoopGroup k H R) (x y z : (loopQuotient k H).obj R)
    (p : (twistedSquare k H).obj R) : Prop :=
  loopQuotientPoint k H R g = x ∧ IsTranslate g y z ∧
    (twistedFst k H).app R p = x ∧ (convolutionMul k H).app R p = z

/-- The **twisted external product** `A ⊠̃ B` of a crystal `A` and an equivariant crystal `B` on `Gr`:
the crystal on the convolution Grassmannian `Gr ×̃ Gr = LG ×^{L⁺G} Gr` whose inverse image on
`LG × Gr` is the external product of the inverse image of `A` with `B`, as equivariant crystals.  It
is the descent of this external product along the torsor `LG × Gr → Gr ×̃ Gr`, so for smooth `G` it
is unique up to a unique isomorphism.  Here `k` is any commutative ring, `G = Spec H` any affine
group scheme over it and `A` and `B` are any crystals; in the source `k` is an algebraically closed
field and `A` and `B` are perverse sheaves, to which holonomic D-modules correspond.

See more: zhu-intro-affine-grassmannians p.86, zhu-intro-affine-grassmannians p.88
Convention: crystals stand for perverse sheaves, so the inverse image along LG → Gr needs no shift. The descent is given as the crystal on Gr ×̃ Gr with the isomorphism of its inverse image on LG × Gr and the external product; the points [g, y] cover Gr ×̃ Gr, so this fixes it up to a unique isomorphism. -/
structure TwistedProduct (A : Crystal (loopQuotient k H)) {B : Crystal (loopQuotient k H)}
    (θ : Equivariance B) where
  /-- The crystal on `Gr ×̃ Gr`. -/
  crystal : Crystal (twistedSquare k H)
  /-- Its value at the class of a loop `g` and a point `y` is the tensor product of the value of `A`
  at the class of `g` and that of `B` at `y`. -/
  iso : ∀ {R : CommAlgCat.{u} k} {g : LoopGroup k H (Red R)}
    {x y z : (loopQuotient k H).obj (Red R)} {p : (twistedSquare k H).obj (Red R)},
    IsTwistedClass g x y z p → (A.value R x ⊗[R] B.value R y ≃ₗ[R] crystal.value R p)
  /-- The isomorphisms commute with the maps of points. -/
  natural : ∀ {R S : CommAlgCat.{u} k} (f : R ⟶ S) {g : LoopGroup k H (Red R)}
    {x y z : (loopQuotient k H).obj (Red R)} {p : (twistedSquare k H).obj (Red R)}
    {g' : LoopGroup k H (Red S)} {x' y' z' : (loopQuotient k H).obj (Red S)}
    {p' : (twistedSquare k H).obj (Red S)} (h : IsTwistedClass g x y z p)
    (h' : IsTwistedClass g' x' y' z' p'), (loopGroupPresheaf k H).map (redMap f) g = g' →
    ∀ (hx : (loopQuotient k H).map (redMap f) x = x')
      (hy : (loopQuotient k H).map (redMap f) y = y')
      (hp : (twistedSquare k H).map (redMap f) p = p') (a : A.value R x) (b : B.value R y),
      iso h' (A.transition f hx a ⊗ₜ B.transition f hy b) = crystal.transition f hp (iso h (a ⊗ₜ b))
  /-- They respect the identification of `(g u, y)` with `(g, u y)` for an arc `u`. -/
  balanced : ∀ {R : CommAlgCat.{u} k} {g : LoopGroup k H (Red R)} {u : ArcGroup k H (Red R)}
    {x y y' z : (loopQuotient k H).obj (Red R)} {p : (twistedSquare k H).obj (Red R)}
    (hu : IsTranslate (ArcGroup.toLoopGroup k H _ u) y y') (h : IsTwistedClass g x y' z p)
    (h' : IsTwistedClass (g * ArcGroup.toLoopGroup k H _ u) x y z p) (a : A.value R x)
    (b : B.value R y), iso h (a ⊗ₜ θ.act hu b) = iso h' (a ⊗ₜ b)

section Torus

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {M : Type u} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]

/-- The object `C` is a **convolution product** `A ⋆ B = m_!(A ⊠̃ B)`: the direct image of the
twisted external product along the convolution map `m : Gr_T ×̃ Gr_T → Gr_T`.

See more: zhu-intro-affine-grassmannians p.58, beilinson-drinfeld-hitchin p.202
Convention: m_! is the left adjoint of the inverse image of crystals, as is right for (Gr_T)_red discrete, where m^! and m^* agree; its equivariant structure is the only one. -/
structure ConvolutionProduct (A B C : TorusDModule k M) where
  /-- The twisted external product. -/
  twisted : TwistedProduct A.crystal B.equivariance
  /-- Maps from `C` are maps from the twisted external product to inverse images. -/
  directImage : (Crystal.inverseImage (convolutionMul k (AddMonoidAlgebra k M)) ⋙
    coyoneda.obj (op twisted.crystal)).CorepresentableBy C.crystal

/-- The convolution `a ⋆ b` of an element at the class of a loop `g` and one at a point `y`, an
element at `g y`. -/
def ConvolutionProduct.mul {A B C : TorusDModule k M} (c : ConvolutionProduct A B C)
    {R : CommAlgCat.{u} k} {g : LoopGroup k (AddMonoidAlgebra k M) (Red R)}
    {x y z : (loopQuotient k (AddMonoidAlgebra k M)).obj (Red R)}
    {p : (twistedSquare k (AddMonoidAlgebra k M)).obj (Red R)} (h : IsTwistedClass g x y z p)
    (a : A.crystal.value R x) (b : B.crystal.value R y) : C.crystal.value R z :=
  (eqToHom (congrArg (C.crystal.value R) h.2.2.2)).hom
    ((Crystal.valueMap (c.directImage.homEquiv (𝟙 _)) R p).hom (c.twisted.iso h (a ⊗ₜ b)))

variable (k M) in
/-- **Convolution** as a monoidal structure on the Satake category: the tensor product of `A` and
`B` is their convolution product `A ⋆ B`, functorially, and the associativity constraint identifies
`(a ⋆ b) ⋆ c` with `a ⋆ (b ⋆ c)`, both being the direct image of the threefold twisted product.

See more: zhu-intro-affine-grassmannians p.58, zhu-intro-affine-grassmannians p.60 -/
structure ConvolutionStructure extends MonoidalCategory (TorusDModule k M) where
  /-- The tensor product is the convolution product. -/
  product : ∀ A B : TorusDModule k M, ConvolutionProduct A B (A ⊗ B)
  /-- The tensor product of maps is the convolution of maps. -/
  natural : ∀ {A A' B B' : TorusDModule k M} (φ : A ⟶ A') (ψ : B ⟶ B') {R : CommAlgCat.{u} k}
    {g : LoopGroup k (AddMonoidAlgebra k M) (Red R)}
    {x y z : (loopQuotient k (AddMonoidAlgebra k M)).obj (Red R)}
    {p : (twistedSquare k (AddMonoidAlgebra k M)).obj (Red R)} (h : IsTwistedClass g x y z p)
    (a : A.crystal.value R x) (b : B.crystal.value R y),
    Crystal.valueMap (φ ⊗ₘ ψ).1 R z ((product A B).mul h a b) =
      (product A' B').mul h (Crystal.valueMap φ.1 R x a) (Crystal.valueMap ψ.1 R y b)
  /-- The associativity constraint identifies the two convolutions of three elements. -/
  mul_assoc : ∀ (A B C : TorusDModule k M) {R : CommAlgCat.{u} k}
    {g g' : LoopGroup k (AddMonoidAlgebra k M) (Red R)}
    {x y w xy yw xyw : (loopQuotient k (AddMonoidAlgebra k M)).obj (Red R)}
    {p p' q q' : (twistedSquare k (AddMonoidAlgebra k M)).obj (Red R)}
    (h : IsTwistedClass g x y xy p) (h' : IsTwistedClass (g * g') xy w xyw p')
    (j : IsTwistedClass g' y w yw q) (j' : IsTwistedClass g x yw xyw q')
    (a : A.crystal.value R x) (b : B.crystal.value R y) (c : C.crystal.value R w),
    Crystal.valueMap (α_ A B C).hom.1 R xyw
        ((product (A ⊗ B) C).mul h' ((product A B).mul h a b) c) =
      (product A (B ⊗ C)).mul j' a ((product B C).mul j b c)

/-- An equivalence of the Satake category on `Gr_T` with that of stalks **respects convolution**: it
is an equivalence of monoidal categories (Etingof, Gelaki, Nikshych and Ostrik, Definition 2.4.1),
the product on the left being `A ⋆ B = m_!(A ⊠̃ B)` and that on the right the convolution of stalks.
It then is one for every choice of the convolution products.

See more: zhu-intro-affine-grassmannians p.58, zhu-intro-affine-grassmannians p.60
Convention: a test of an equivalence e with stalks: that e is an equivalence of monoidal categories, for A ⋆ B = m_!(A ⊠̃ B) and for the convolution of stalks. -/
def IsConvolution (e : TorusDModule k M ≌ TorusSatakeCat k M) : Prop :=
  ∃ c : ConvolutionStructure k M,
    letI := c.toMonoidalCategory
    letI := LanglandsSatake.Torus.convolutionMonoidal k M
    Nonempty e.functor.Monoidal

end Torus

end StatementNotions.SatakeTorus

end
