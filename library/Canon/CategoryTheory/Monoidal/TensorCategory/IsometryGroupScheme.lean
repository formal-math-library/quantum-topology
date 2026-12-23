import Canon.CategoryTheory.Monoidal.TensorCategory.GeneralLinear

/-!
# The orthogonal and symplectic group schemes of an object of a symmetric tensor category

Let `V` be an object of a symmetric tensor category `C` with an isomorphism `B : V ≅ V*` that is
symmetric or skew-symmetric, and let `b = ev ∘ (B ⊗ id) : V ⊗ V ⟶ 𝟙` be its pairing. The
automorphisms of `V` that preserve `b` form a closed subgroup scheme of the general linear group
scheme `GL(V)`: the orthogonal group scheme `O(V)` when `B` is symmetric, and the symplectic
group scheme `Sp(V)` when `B` is skew-symmetric. It is an affine group scheme, given by its Hopf
algebra of functions, a commutative Hopf algebra of the ind-completion of `C`.

* `CategoryTheory.IsometryGroupScheme.Subscheme G B functions proj`: the algebra `functions`
  with the map `proj` from the functions on a general linear group scheme `G` of `V` is the
  closed subscheme of the automorphisms that preserve `b`.
* `CategoryTheory.IsometryGroupScheme G B hB`: this closed subscheme with its group structure.
-/

universe u

open CategoryTheory MonoidalCategory Limits
open scoped MonObj

namespace CategoryTheory

variable {C : Type (u + 1)} [Category.{u} C] [MonoidalCategory C] [SymmetricCategory C]
  {D : Type (u + 1)} [Category.{u} D] [MonoidalCategory D] [SymmetricCategory D]
  (I : C ⥤ D) [I.Braided] (V : C) [HasRightDual V]

/-- The pairing `b = ev_V ∘ (B ⊗ id_V) : V ⊗ V ⟶ 𝟙` determined by a morphism `B : V ⟶ V*`. -/
def IsometryGroupScheme.pairing {V : C} [HasRightDual V] (B : V ⟶ Vᘁ) : V ⊗ V ⟶ 𝟙_ C :=
  B ▷ V ≫ ε_ V Vᘁ

/-- The action on `V` of a matrix of coordinates `x : V* ⊗ V ⟶ R` with values in a commutative
algebra `R`: the morphism `V ⟶ V ⊗ R` that puts the coevaluation `𝟙 ⟶ V ⊗ V*` in front of `V`
and applies `x` to the last two factors of `V ⊗ V* ⊗ V`. It is the restriction to `V` of the
`R`-linear endomorphism `g` of the free `R`-module on `V` with matrix `x`. -/
def IsometryGroupScheme.action (R : CommMon D) (x : I.obj (Vᘁ ⊗ V) ⟶ R.X) :
    I.obj V ⟶ I.obj V ⊗ R.X :=
  I.map ((λ_ V).inv ≫ η_ V Vᘁ ▷ V ≫ (α_ V Vᘁ V).hom) ≫ Functor.OplaxMonoidal.δ I V (Vᘁ ⊗ V) ≫
    I.obj V ◁ x

/-- The equation `b_R ∘ (g ⊗ g) = b_R` for the endomorphism `g` with matrix of coordinates
`x : V* ⊗ V ⟶ R`, on `V ⊗ V`: the action of `x` on both factors, followed by the pairing `b` of
the two copies of `V` and by the product of the two copies of `R`, is the pairing `b` followed
by the unit of `R`. -/
def IsometryGroupScheme.Rel (b : V ⊗ V ⟶ 𝟙_ C) (R : CommMon D) (x : I.obj (Vᘁ ⊗ V) ⟶ R.X) :
    Prop :=
  (IsometryGroupScheme.action I V R x ⊗ₘ IsometryGroupScheme.action I V R x) ≫
      tensorμ (I.obj V) R.X (I.obj V) R.X ≫
      ((Functor.LaxMonoidal.μ I V V ≫ I.map b ≫ Functor.OplaxMonoidal.η I) ⊗ₘ μ[R.X]) ≫
      (λ_ R.X).hom =
    Functor.LaxMonoidal.μ I V V ≫ I.map b ≫ Functor.OplaxMonoidal.η I ≫ η[R.X]

/-- The law that makes a Hopf algebra structure `h` on a commutative algebra `R` the group
structure of a group of matrices with matrix of coordinates `x : V* ⊗ V ⟶ R`: the algebra of
`h` is `R`; the comultiplication of `h` sends `x` to the product of two copies of the matrix,
the coevaluation of `V` inserted between `V*` and `V` followed by `x` on both factors; and the
counit of `h` sends `x` to the identity matrix, the evaluation of `V`. -/
def IsometryGroupScheme.GroupRel (R : CommMon D) (x : I.obj (Vᘁ ⊗ V) ⟶ R.X) (h : HopfObj R.X) :
    Prop :=
  h.toMonObj = R.mon ∧
    x ≫ h.comul = I.map (glComul V) ≫ Functor.OplaxMonoidal.δ I _ _ ≫ (x ⊗ₘ x) ∧
    x ≫ h.counit = I.map (ε_ V Vᘁ) ≫ Functor.OplaxMonoidal.η I

variable {I V}

/-- The commutative algebra `functions` with the morphism `proj` from `O(GL(V))` is the closed
subscheme of a general linear group scheme `G = GL(V)` of the automorphisms of `V` that preserve
the pairing `b = ev_V ∘ (B ⊗ id_V)` of an isomorphism `B : V ≅ V*`: it is the quotient of
`O(GL(V))` by the ideal of the equation `b_R ∘ (g ⊗ g) = b_R` (`IsometryGroupScheme.Rel`), with
its quotient map. The equation holds for the matrix of coordinates of `proj`, and every
morphism of commutative algebras `φ : O(GL(V)) ⟶ R`, an `R`-point `g` of `GL(V)`, for whose
matrix of coordinates it holds factors uniquely through `proj`. -/
def IsometryGroupScheme.Subscheme
    [∀ X : D, PreservesFilteredColimitsOfSize.{u, u} (tensorLeft X)]
    {hI : PrTensor.IsIndCompletion I} (G : GeneralLinearGroupScheme I V hI) (B : V ≅ Vᘁ)
    (functions : CommMon D) (proj : G.functions ⟶ functions) : Prop :=
  IsometryGroupScheme.Rel I V (IsometryGroupScheme.pairing B.hom) functions
      (G.coordinates proj) ∧
    ∀ (R : CommMon D) (φ : G.functions ⟶ R),
      IsometryGroupScheme.Rel I V (IsometryGroupScheme.pairing B.hom) R (G.coordinates φ) →
        ∃! ψ : functions ⟶ R, proj ≫ ψ = φ

/-- The group scheme of the automorphisms of `V` that preserve the pairing
`b = ev_V ∘ (B ⊗ id_V)` of an isomorphism `B : V ≅ V*`, a closed subgroup scheme of a general
linear group scheme `G = GL(V)`. Here `B` is symmetric, `b ∘ c = b` for the symmetry `c` of
`V ⊗ V`, or skew-symmetric, `b ∘ c = -b`: the group scheme is the orthogonal group scheme
`O(V)` when `B` is symmetric, and the symplectic group scheme `Sp(V)` when `B` is
skew-symmetric. It is an affine group scheme, given by its Hopf algebra of functions, a
commutative Hopf algebra of the ind-completion `D` of `C`:

* the algebra `functions` with the quotient map `proj` is the closed subscheme of `GL(V)` of
  the `g` with `b_R ∘ (g ⊗ g) = b_R` (`IsometryGroupScheme.Subscheme`): the quotient of
  `O(GL(V))` by the ideal of this equation;
* `hopf` is the group structure, a Hopf algebra structure on `functions` for which the matrix
  of coordinates of `proj` is multiplicative (`IsometryGroupScheme.GroupRel`): the group law is
  the composition of automorphisms of `V`, as in `GL(V)`.

Convention: an `R`-point of `GL(V)` is a morphism of commutative algebras `O(GL(V)) ⟶ R`, acting on `V ⊗ R` by its matrix of coordinates; the quotient by the ideal is given by its universal property; the group structure is a Hopf algebra structure whose comultiplication is the product of matrices.

See more: egno-tensor-categories p.310
See more: egno-tensor-categories p.309 -/
structure IsometryGroupScheme [Preadditive C]
    [∀ X : D, PreservesFilteredColimitsOfSize.{u, u} (tensorLeft X)]
    {hI : PrTensor.IsIndCompletion I} (G : GeneralLinearGroupScheme I V hI) (B : V ≅ Vᘁ)
    (hB : (β_ V V).hom ≫ IsometryGroupScheme.pairing B.hom = IsometryGroupScheme.pairing B.hom ∨
      (β_ V V).hom ≫ IsometryGroupScheme.pairing B.hom =
        -IsometryGroupScheme.pairing B.hom) where
  /-- The algebra of functions, the quotient of `O(GL(V))` by the ideal of the equation. -/
  functions : CommMon D
  /-- The quotient map from `O(GL(V))`. -/
  proj : G.functions ⟶ functions
  subscheme : IsometryGroupScheme.Subscheme G B functions proj
  /-- The group structure: a Hopf algebra structure on the algebra of functions. -/
  hopf : HopfObj functions.X
  groupRel : IsometryGroupScheme.GroupRel I V functions (G.coordinates proj) hopf

end CategoryTheory
