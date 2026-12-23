import Canon.ClassicalLanglands.AbelianVariety.Dual
import Canon.ClassicalLanglands.ConnectionLineBundle

/-!
# The group law on the moduli of line bundles with connection

For a family `P` over `S` of line bundles with integrable connection on `A` and a group law on
`S`, this file says when the law is the tensor product, when a map `S ⟶ B` to the dual forgets
the connection, and when its kernel is the vector group of the one-forms on `A`.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Opposite
  DerivedGeometry TensorProduct

namespace ClassicalLanglands

variable {k : Type u} [Field k]

attribute [local instance] sectionsAlgebra

namespace ConnectionLineBundle

variable {A S B : Over (Spec (CommRingCat.of k))} [GrpObj A]

/-- The group law of `S` is the tensor product: for two points of `S` with values in `T`, the
families that `P` gives at the points and at their sum exist, and the last is the tensor product of
the first two. Here `P` is any family and `A` any group scheme over any field, where the source has
the universal family of an abelian variety in characteristic zero.

See more: Laumon, Transformation de Fourier généralisée, 2.1 -/
def IsTensorLaw [GrpObj S] (P : ConnectionLineBundle A S) : Prop :=
  ∀ (T : Over (Spec (CommRingCat.of k))) (a b : T ⟶ S),
    ∃ L₁ L₂ L : ConnectionLineBundle A T, Nonempty (Hom a P L₁) ∧ Nonempty (Hom b P L₂) ∧
      Nonempty (Hom (a * b) P L) ∧ IsTensor L₁ L₂ L

/-- A map `π : S ⟶ B` forgets the connection: a family that `P` gives at a point `f` has the line
bundle that `Q` gives at the point `f ≫ π`. Here `P` and `Q` are any families and `A` is any group
scheme over any field, where the source has the universal families of an abelian variety in
characteristic zero.

See more: Laumon, Transformation de Fourier généralisée, 2.1
Convention: the line bundles are compared up to isomorphism, two rigidifications differing by a unit on the base. -/
def IsForgetfulMap (P : ConnectionLineBundle A S) (Q : RigidifiedLineBundle η[A] B)
    (π : S ⟶ B) : Prop :=
  ∀ (T : Over (Spec (CommRingCat.of k))) (f : T ⟶ S) (L : ConnectionLineBundle A T),
    Nonempty (Hom f P L) → Nonempty (L.obj ≅ (Q.pullback (f ≫ π)).bundle.1)

variable (A) in
/-- The pullback along `f : T' ⟶ T` of the one-forms on `A` with functions on `T` as coefficients:
the functions are pulled back. -/
def pullForms {T T' : Over (Spec (CommRingCat.of k))} (f : T' ⟶ T) :
    Γ(T.left, ⊤) ⊗[k] globalOneForms A →ₗ[k] Γ(T'.left, ⊤) ⊗[k] globalOneForms A :=
  LinearMap.rTensor _ (AlgHom.toLinearMap
    { pullSection f (U := ⊤) (V := ⊤) fun _ _ => trivial with
      commutes' := pullSection_algebraMap f _ })

/-- The map `π` makes `S` an extension of `B` by the vector group of the one-forms on `A`: it is a
flat and surjective homomorphism, and injective homomorphisms from `Γ(T, O) ⊗ H⁰(A, Ω¹)` to the
points of `S` with values in `T`, natural in `T`, have as image the points killed by `π`. The family
at the image of `θ` is the trivial bundle with the connection `d + θ`.

See more: Laumon, Transformation de Fourier généralisée, 2.1
Convention: `A` is any group scheme over any field `k`, where the source has abelian varieties in characteristic zero. The one-forms may then form a space of infinite dimension, and the vector group is the functor `T ↦ Γ(T, O) ⊗ H⁰(A, Ω¹)`. -/
def HasOneFormKernel [GrpObj S] [GrpObj B] (P : ConnectionLineBundle A S) (π : S ⟶ B) : Prop :=
  IsMonHom π ∧ Flat π.left ∧ Surjective π.left ∧
    ∃ κ : ∀ T : Over (Spec (CommRingCat.of k)),
        Multiplicative (Γ(T.left, ⊤) ⊗[k] globalOneForms A) →* (T ⟶ S),
      (∀ (T T' : Over (Spec (CommRingCat.of k))) (f : T' ⟶ T) θ,
        f ≫ κ T (Multiplicative.ofAdd θ) = κ T' (Multiplicative.ofAdd (pullForms A f θ))) ∧
      ∀ T, Function.Injective (κ T) ∧ (∀ f : T ⟶ S, f ≫ π = 1 ↔ f ∈ Set.range (κ T)) ∧
        ∀ θ (L : ConnectionLineBundle A T),
          Nonempty (Hom (κ T (Multiplicative.ofAdd θ)) P L) → L.IsTwistOfTrivial θ

end ConnectionLineBundle

end ClassicalLanglands
