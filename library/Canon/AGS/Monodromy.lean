import Canon.Lemmas.FurtherTheory.AGS.InverseMatrix
import Canon.TensorCat.Ribbon
import Mathlib.CategoryTheory.Monoidal.Conv

/-!
# Quantum monodromies in the graph algebra of a fat graph with one vertex

In the combinatorial quantisation of Chern–Simons theory of Alekseev, Grosse and Schomerus, the
quantum monodromy of a loop is, for every representation `V` of the symmetry, a matrix
`M^V ∈ End(V) ⊗ L` with entries in the graph algebra `L`.  In a braided category such a matrix
is a morphism `Vᘁ ⊗ V ⟶ L`, where `Vᘁ ⊗ V` is the object of matrix units of `V`.  It is a
comonoid by the coevaluation and the evaluation of `V`, and the product of matrices with entries
in an algebra is the convolution product of the morphisms.

The source supposes square roots `κ_J` of the values `v_J` of the ribbon element at the irreducible
representations and combines them to a central element `κ`.  For the representations of a symmetry
an invertible central element is an automorphism of the identity functor, and `v` acts by the
inverse of the twist.  So `κ` is such a root if `κ⁻²` is a ribbon structure.

## Main definitions

* `AGS.Monodromy A`: the families of matrices with entries in `A`, one for every object, a
  monoid under the product of matrices.
* `AGS.graphAlgebra F g m`: the graph algebra of the standard graph of genus `g` with `m` loops
  around marked points; by default `m = 0`.
* `AGS.generator P F i`: the matrices of the `i`-th loop of the one-vertex graph of the
  gluing pattern `P`, in the algebra `a_P`.
* `AGS.loopMonodromy κ P F i`: the same matrices divided by `κ`, the generators of the source.
* `AGS.IsBoundaryMonodromy κ F g m M`: `M` is the monodromy of the loop around the cilium of the
  standard graph of genus `g` with `m` marked points.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace AGS

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The comonoid of matrix units `Vᘁ ⊗ V` of an object with a right dual: the counit is the
evaluation and the comultiplication inserts the coevaluation between the two factors. -/
@[instance_reducible]
def matrixComonoid (V : C) [HasRightDual V] : ComonObj ((Vᘁ : C) ⊗ V) where
  counit := ε_ V (Vᘁ : C)
  comul := (Vᘁ : C) ◁ ((λ_ V).inv ≫ η_ V (Vᘁ : C) ▷ V) ⊗≫ 𝟙 _
  counit_comul := by
    calc
      _ = 𝟙 _ ⊗≫ ((Vᘁ : C) ◁ η_ V (Vᘁ : C) ⊗≫ ε_ V (Vᘁ : C) ▷ (Vᘁ : C)) ▷ V ⊗≫ 𝟙 _ := by
        monoidal
      _ = _ := by
        rw [ExactPairing.coevaluation_evaluation'']; monoidal
  comul_counit := by
    calc
      _ = 𝟙 _ ⊗≫ (Vᘁ : C) ◁ (η_ V (Vᘁ : C) ▷ V ⊗≫ V ◁ ε_ V (Vᘁ : C)) ⊗≫ 𝟙 _ := by
        monoidal
      _ = _ := by
        rw [ExactPairing.evaluation_coevaluation'']; monoidal
  comul_assoc := by
    calc
      _ = 𝟙 _ ⊗≫ (Vᘁ : C) ◁ (η_ V (Vᘁ : C) ▷ V) ⊗≫
          ((Vᘁ : C) ⊗ V) ◁ (Vᘁ : C) ◁ (η_ V (Vᘁ : C) ▷ V) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (Vᘁ : C) ◁ ((η_ V (Vᘁ : C) ▷ (𝟙_ C) ≫
          (V ⊗ (Vᘁ : C)) ◁ η_ V (Vᘁ : C)) ▷ V) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (Vᘁ : C) ◁ ((𝟙_ C ◁ η_ V (Vᘁ : C) ≫
          η_ V (Vᘁ : C) ▷ (V ⊗ (Vᘁ : C))) ▷ V) ⊗≫ 𝟙 _ := by rw [whisker_exchange]
      _ = _ := by monoidal

/-- The matrices with entries in an object `A`, one for every object `V`: the morphisms
`Vᘁ ⊗ V ⟶ A`, in the carrier `CategoryTheory.Conv` of Mathlib.  For the representations `τ` of a
Hopf algebra they are the families of matrices `X` with `ξ(X) = ∑ τ(S(ξ₁)) X τ(ξ₂)`:
`AGS.existsUnique_monodromy_iff`.  In the graph algebra of a semisimple ribbon Hopf algebra the
entries of the monodromies `M^V ∈ End(V) ⊗ A` are the generators of the source, with its relations
alone: `AGS.graphAlgebra_presentation`.

See more: alekseev-schomerus-representation-theory-chern p.8
Convention: a matrix is read as a morphism out of the matrix units `Vᘁ ⊗ V`, so it is covariant under the symmetry; no relation between the matrices at different objects is part of the notion; the relations of the source are those of the loop algebra. -/
def Monodromy [RightRigidCategory C] (A : C) : Type max u v :=
  ∀ V : C, Conv ((Vᘁ : C) ⊗ V) A

/-- The families of matrices with entries in an algebra form a monoid under the product of
matrices: the unit matrix at `V` is the evaluation followed by the unit of the algebra, and
`(M N) V` contracts the second index of `M V` with the first index of `N V`. -/
@[implicit_reducible]
noncomputable instance Monodromy.instMonoid [RightRigidCategory C] (A : C) [MonObj A] :
    Monoid (Monodromy A) :=
  @Pi.monoid C (fun V => Conv ((Vᘁ : C) ⊗ V) A) fun V =>
    letI := matrixComonoid V; inferInstance

variable [BraidedCategory C]

/-- The embedding of one factor into a tensor power: the unit in every other factor. -/
def factorIncl {F : C} (η : 𝟙_ C ⟶ F) : (n : ℕ) → Fin n → (F ⟶ GluingPattern.tensorPow F n)
  | 0 => Fin.elim0
  | n + 1 => Fin.lastCases ((λ_ F).inv ≫ GluingPattern.tensorPowUnit η n ▷ F)
      fun i => (ρ_ F).inv ≫ (factorIncl η n i ⊗ₘ η)

variable [RightRigidCategory C]

/-- The gluing pattern of the standard graph of genus `g` with `m` marked points: at the vertex the
`g` pairs of linked loops come first, one pair after the other, then the `m` loops around the
marked points, each meeting the vertex in two neighbouring half-edges. -/
@[reducible]
def graphPattern (g : ℕ) : (m : ℕ) → GluingPattern (2 * g + m)
  | 0 => GluingPattern.puncturedTorus.rep g
  | m + 1 => (graphPattern g m).sum GluingPattern.annulus

/-- The graph algebra `L_{g,m}` of the standard ciliated graph of genus `g` with `m` marked
points, for the coend algebra `F` of a braided category.  For the representations of a semisimple
ribbon Hopf algebra it is the algebra of the source: the matrix elements of the quantum
monodromies `M_ν`, `A_i`, `B_i` generate it, subject to the relations of the source and to the
unit matrix at the trivial representation (`AGS.graphAlgebra_presentation`).

In general it is the algebra of `2g + m` loops at one vertex, in which the two loops of a handle are
linked and all other pairs of loops are unlinked.  For `g = 0`, `m = 1` it is the loop algebra.

See more: alekseev-schomerus-representation-theory-chern p.8
Convention: generators and relations read in the category of representations as the algebra of the gluing pattern on `F^{⊗(2g+m)}`, so quasi-coassociative symmetries are allowed; crossings those of the coend algebra; blocks count in reverse: source handle `i` is pair `g - i`, `B_i` first, `M_ν` annulus `m - ν`. -/
noncomputable abbrev graphAlgebra (F : BraidedCategory.CoendAlgebra C)
    [∀ X : C, (tensorLeft X).IsLeftAdjoint] (g : ℕ) (m : ℕ := 0) : Mon C :=
  GluingPattern.algebra (graphPattern g m) F

/-- The quantum monodromies of the `i`-th loop of the ciliated graph with one vertex of a
gluing pattern: at `V` the map of `Vᘁ ⊗ V` into the `i`-th factor of the loop algebra.  For the
irreducible representations `τ^I` of a semisimple ribbon Hopf algebra the entries of these matrices
are `κ_I` times the generators of the source, with its relations alone:
`AGS.exists_algEquiv_generator`.

See more: alekseev-schomerus-representation-theory-chern p.8
Convention: the matrix `M^V ∈ End(V) ⊗ L` is read as a morphism `Vᘁ ⊗ V ⟶ L`, invariant under the symmetry; `L` is the algebra of the gluing pattern on `F^{⊗n}`, `F` the coend of the category; a loop leaves the vertex at the first foot of its handle; Clebsch–Gordan maps in dual bases: the source's add `κ_V⁻¹`. -/
noncomputable def generator {n : ℕ} (P : GluingPattern n) (F : BraidedCategory.CoendAlgebra C)
    [∀ X : C, (tensorLeft X).IsLeftAdjoint] (i : Fin n) :
    Monodromy (GluingPattern.algebra P F).X :=
  fun V => F.ι V ≫ factorIncl F.one n i

/-- The family `c_V^n M^V`: the matrices of `M` multiplied by the `n`-th power of an automorphism
`c` of the identity functor, which is a scalar on a simple object. -/
def Monodromy.scale (c : 𝟭 C ≅ 𝟭 C) (n : ℤ) {A : C} (M : Monodromy A) : Monodromy A :=
  fun V => (Vᘁ : C) ◁ ((show Aut V from c.app V) ^ n).hom ≫ M V

open Classical in
/-- The quantum monodromy `M^V ∈ End(V) ⊗ L` of the `i`-th loop, in the normalisation of the source,
for a square root `κ` of the ribbon element `v`: the matrix `Vᘁ ⊗ V ⟶ F` of the coend, in the `i`-th
factor, divided by `κ_V`.  The matrices of the coend at two objects multiply to the one at their
tensor product.  So two of these multiply to the matrix at the tensor product times
`κ_V⁻¹ κ_W⁻¹`, which over the simple summands `U` gives the source's factors `κ_U / (κ_V κ_W)`.
With these matrices the graph algebra has the relations of the source
(`AGS.graphAlgebra_presentation`).  The algebra of one loop acts on every object `W`, the matrix
`M^V` by `κ_V⁻¹` times the double braiding of `V` and `W`, as on p.21
(`AGS.MonodromySanity.exists_loop_representation`).

See more: alekseev-schomerus-representation-theory-chern p.8; alekseev-schomerus-representation-theory-chern p.7; alekseev-schomerus-representation-theory-chern p.21
Convention: `v` acts as the inverse of the twist, so `κ` is a root of it when `κ⁻²` is a ribbon structure; for every other automorphism `κ` of the identity functor the value is by default the matrix of the coend, whose functoriality lacks the factor `κ_V κ_W / κ_U` of the Clebsch–Gordan maps. -/
noncomputable def loopMonodromy {n : ℕ} (κ : 𝟭 C ≅ 𝟭 C) (P : GluingPattern n)
    (F : BraidedCategory.CoendAlgebra C) [∀ X : C, (tensorLeft X).IsLeftAdjoint] (i : Fin n) :
    Monodromy (GluingPattern.algebra P F).X :=
  if TensorCat.IsRibbon (κ ≪≫ κ).symm then fun V => (Vᘁ : C) ◁ κ.inv.app V ≫ generator P F i V
  else generator P F i

/-- For a root `κ` of the ribbon element the quantum monodromies are the matrices of the coend
divided by `κ`. -/
theorem loopMonodromy_apply {n : ℕ} {κ : 𝟭 C ≅ 𝟭 C} (hκ : TensorCat.IsRibbon (κ ≪≫ κ).symm)
    (P : GluingPattern n) (F : BraidedCategory.CoendAlgebra C)
    [∀ X : C, (tensorLeft X).IsLeftAdjoint] (i : Fin n) (V : C) :
    loopMonodromy κ P F i V = (Vᘁ : C) ◁ κ.inv.app V ≫ generator P F i V :=
  congrFun (if_pos hκ) V

/-- For a root `κ` of the ribbon element the quantum monodromies are the matrices
`AGS.generator P F i` multiplied by `κ⁻¹`. -/
theorem loopMonodromy_eq_scale {n : ℕ} {κ : 𝟭 C ≅ 𝟭 C} (hκ : TensorCat.IsRibbon (κ ≪≫ κ).symm)
    (P : GluingPattern n) (F : BraidedCategory.CoendAlgebra C)
    [∀ X : C, (tensorLeft X).IsLeftAdjoint] (i : Fin n) :
    loopMonodromy κ P F i = Monodromy.scale κ (-1) (generator P F i) :=
  funext fun V => (loopMonodromy_apply hκ P F i V).trans <|
    congrArg (fun c : Aut V => (Vᘁ : C) ◁ c.hom ≫ generator P F i V)
      (zpow_neg_one (show Aut V from κ.app V)).symm

/-- The quantum monodromies are the matrices of the coend divided by some automorphism of the
identity functor. -/
theorem exists_loopMonodromy_eq (κ : 𝟭 C ≅ 𝟭 C) :
    ∃ c : 𝟭 C ≅ 𝟭 C, ∀ {n : ℕ} (P : GluingPattern n) (F : BraidedCategory.CoendAlgebra C)
      [∀ X : C, (tensorLeft X).IsLeftAdjoint] (i : Fin n) (V : C),
        loopMonodromy κ P F i V = (Vᘁ : C) ◁ c.inv.app V ≫ generator P F i V := by
  by_cases hκ : TensorCat.IsRibbon (κ ≪≫ κ).symm
  · exact ⟨κ, loopMonodromy_apply hκ⟩
  · exact ⟨Iso.refl _, fun P F _ i V => (congrFun (if_neg hκ) V).trans ((congrArg
      (· ≫ generator P F i V) (whiskerLeft_id (Vᘁ : C) V)).trans (Category.id_comp _)).symm⟩

/-- The matrices of a loop are invertible for the product of matrices. -/
theorem isUnit_loopMonodromy {n : ℕ} (κ : 𝟭 C ≅ 𝟭 C) (P : GluingPattern n)
    (F : BraidedCategory.CoendAlgebra C) [∀ X : C, (tensorLeft X).IsLeftAdjoint] (i : Fin n) :
    IsUnit (loopMonodromy κ P F i) :=
  have ⟨_, hc⟩ := exists_loopMonodromy_eq κ
  have ⟨N, h⟩ := FurtherTheory.AGS.exists_inverseMatrix P F (f := factorIncl F.one) (fun _ => rfl)
    (M := loopMonodromy κ P F i) fun V => hc P F i V
  ⟨⟨_, N, funext fun V => (h V).1, funext fun V => (h V).2⟩, rfl⟩

/-- The matrices of a loop as an invertible element of the monoid of matrices. -/
noncomputable def loopUnit {n : ℕ} (κ : 𝟭 C ≅ 𝟭 C) (P : GluingPattern n)
    (F : BraidedCategory.CoendAlgebra C) [∀ X : C, (tensorLeft X).IsLeftAdjoint] (i : Fin n) :
    (Monodromy (GluingPattern.algebra P F).X)ˣ :=
  (isUnit_loopMonodromy κ P F i : IsUnit (loopMonodromy κ P F i)).unit

/-- `M` is the quantum monodromy `M(r_g)` of the loop around the cilium of the standard graph of
genus `g` with `m` marked points, for a square root `κ` of the ribbon element.  For the monodromies
`B`, `A` of the first and the second loop of each pair and `M_j` of the loops around the marked
points, `M` is `κ^(4g+m-1)` times the product of the commutators `[B, A⁻¹] = B A⁻¹ B⁻¹ A` of the
pairs and then of the `M_j`, each in their order at the vertex.  The matrices `B`, `A` are
invertible by `AGS.isUnit_loopMonodromy`; the quantifiers only name them together with their
inverses, so there is exactly one `M`.  It is also this power of `κ` times the value, at the loop
around the cilium, of the homomorphism of the free group given by the matrices of the loops:
`FurtherTheory.AGS.isBoundaryMonodromy_iff_lift`.  For a semisimple ribbon Hopf algebra its matrix
at `τ^I` is the one of the source, `κ_I^(4g+m-1) [B_g, A_g⁻¹] ⋯ [B_1, A_1⁻¹] M_m ⋯ M_1`
(`AGS.exists_isBoundaryMonodromy_eq_matrix`).

See more: alekseev-schomerus-representation-theory-chern p.13; alekseev-schomerus-representation-theory-chern p.36; alekseev-schomerus-representation-theory-chern p.7
Convention: the ribbon element `v` acts as the inverse of the twist, so `κ⁻²` is required to be a ribbon structure; the order at the vertex reverses the numbering: `B_g A_g⁻¹ B_g⁻¹ A_g ⋯ M_m ⋯ M_1`, with the power of `κ` of p.36. -/
def IsBoundaryMonodromy (κ : 𝟭 C ≅ 𝟭 C) (F : BraidedCategory.CoendAlgebra C)
    [∀ X : C, (tensorLeft X).IsLeftAdjoint] (g m : ℕ)
    (M : Monodromy (graphAlgebra F g m).X) : Prop :=
  TensorCat.IsRibbon (κ ≪≫ κ).symm ∧ ∃ B A : Fin g → (Monodromy (graphAlgebra F g m).X)ˣ,
    (∀ i, (B i).1 = loopUnit κ (graphPattern g m) F (Fin.castAdd m ⟨2 * i, by omega⟩)) ∧
    (∀ i, (A i).1 = loopUnit κ (graphPattern g m) F (Fin.castAdd m ⟨2 * i + 1, by omega⟩)) ∧
    M = Monodromy.scale κ ((4 * g + m : ℤ) - 1)
      (((List.finRange g).map fun i => B i * (A i)⁻¹ * (B i)⁻¹ * A i).prod.1 *
        ((List.finRange m).map fun j =>
          loopMonodromy κ (graphPattern g m) F (Fin.natAdd (2 * g) j)).prod)

end AGS
