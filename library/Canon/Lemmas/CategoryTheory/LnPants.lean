import Canon.CategoryTheory.Monoidal.Fusion.Bimodule.Dimension
import Canon.Lemmas.CategoryTheory.LnCategory
import Canon.Lemmas.Semisimple.TreeBasis
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Pair-of-pants spaces of graded lines

The category `Ln k G` of lines graded by a group `G` is the skeleton of simple objects of the
pointed fusion category of `G`-graded vector spaces with the trivial associator. This file
collects what is needed to compute with bases of its spaces `Hom(x ⊗ y, z)`.

* `simpleClassEquiv`: the classes of simple objects are the degrees.
* `homOrthogonal_out`, `exists_eq_smul_id`, `decomposition`: the representatives of the classes
  are Hom-orthogonal with scalar endomorphisms, and every object is a direct sum (with one
  summand) of representatives; with `CategoryTheory.Semisimple.Decomposition.linearIndependent_tree`
  and `span_tree` this makes trees through the representatives into bases.
* `pantsBasis`, `scaledPantsBasis`: the basis of `Hom(x ⊗ y, z)` whose one vector is the scalar
  `1`, or a unit prescribed on the degrees.
* `subsingleton_basis_index`, `repr_mul_v`: a basis of a space of morphisms of lines has at most
  one vector, and the coordinate of `f` is `v f / v (b i)`.
-/

noncomputable section

namespace CategoryTheory.SphericalStructureSanity

open MonoidalCategory Semisimple

variable {k : Type} [Field k] {G : Type} [Group G]

/-- The tensor product of morphisms of graded lines is additive in each variable. -/
instance Ln.monoidalPreadditive : MonoidalPreadditive (Ln k G) where
  whiskerLeft_zero := hom_ext rfl
  zero_whiskerRight := hom_ext rfl
  whiskerLeft_add _ _ := hom_ext rfl
  add_whiskerRight _ _ := hom_ext rfl

/-- The tensor product of morphisms of graded lines is linear in each variable. -/
instance Ln.monoidalLinear : MonoidalLinear k (Ln k G) where
  whiskerLeft_smul _ _ _ _ _ := hom_ext rfl
  smul_whiskerRight _ _ _ _ _ := hom_ext rfl

/-- Isomorphic graded lines have equal degree (an isomorphism has a non-zero scalar). -/
theorem as_eq_of_iso {X Y : Ln k G} (e : X ≅ Y) : X.as = Y.as := by
  by_contra h
  have h1 : v (e.hom ≫ e.inv) = 1 := by rw [e.hom_inv_id, v_id]
  rw [v_comp, v_eq_zero e.hom h, zero_mul] at h1
  exact zero_ne_one h1

/-- A non-zero morphism of graded lines joins lines of equal degree. -/
theorem as_eq_of_ne_zero {X Y : Ln k G} (f : X ⟶ Y) (hf : f ≠ 0) : X.as = Y.as := by
  by_contra h
  exact hf (hom_ext ((v_eq_zero f h).trans v_zero.symm))

/-- The representative of the isomorphism class of `X` is isomorphic to `X`. -/
def outMkIso (X : Ln k G) : (_root_.Quotient.mk (isIsomorphicSetoid (Ln k G)) X).out ≅ X :=
  Nonempty.some (α := _ ≅ X) (_root_.Quotient.mk_out (s := isIsomorphicSetoid (Ln k G)) X)

/-- The simple classes of `Ln k G` are the degrees: every line is simple, isomorphic lines have
equal degree, and `⟨g⟩` represents the class `g`. -/
def simpleClassEquiv (k : Type) [Field k] (G : Type) [Group G] : SimpleClass (Ln k G) ≃ G where
  toFun S := S.1.out.as
  invFun g := ⟨_root_.Quotient.mk (isIsomorphicSetoid (Ln k G)) ⟨g⟩, simple_ln _⟩
  left_inv S := Subtype.ext (_root_.Quotient.out_eq S.1)
  right_inv g := as_eq_of_iso (outMkIso ⟨g⟩)

/-- The representative of the class `g` is the line `⟨g⟩` (the category is skeletal). -/
theorem simpleClassEquiv_symm_out (g : G) : ((simpleClassEquiv k G).symm g).1.out = ⟨g⟩ :=
  congrArg Ln.mk (as_eq_of_iso (outMkIso ⟨g⟩))

/-- The representative of the class `g` has degree `g`. -/
theorem simpleClassEquiv_symm_out_as (g : G) : ((simpleClassEquiv k G).symm g).1.out.as = g :=
  congrArg Ln.as (simpleClassEquiv_symm_out g)

/-- The representatives of the classes of simple objects of `Ln k G` are Hom-orthogonal. -/
theorem homOrthogonal_out : HomOrthogonal (fun n : SimpleClass (Ln k G) => n.1.out) := by
  intro n n' hne
  have key : ∀ f : n.1.out ⟶ n'.1.out, f = 0 := fun f => by
    by_contra hf
    exact hne ((simpleClassEquiv k G).injective (as_eq_of_ne_zero f hf))
  exact ⟨fun f f' => by rw [key f, key f']⟩

/-- The endomorphisms of a graded line are scalars. -/
theorem exists_eq_smul_id (X : Ln k G) (f : X ⟶ X) : ∃ c : k, f = c • 𝟙 X :=
  ⟨v f, hom_ext (by rw [v_smul, v_id, mul_one])⟩

/-- Every graded line is the direct sum, with one summand, of the representative of its class. -/
def decomposition (Z : Ln k G) : Decomposition (fun n : SimpleClass (Ln k G) => n.1.out) Z where
  n := 1
  idx _ := (simpleClassEquiv k G).symm Z.as
  ι _ := ofEq (simpleClassEquiv_symm_out_as Z.as) 1
  π _ := ofEq (simpleClassEquiv_symm_out_as Z.as).symm 1
  ι_π _ := hom_ext (by rw [v_comp, v_ofEq, v_ofEq, v_id, mul_one])
  ι_π_ne j j' h := absurd (Subsingleton.elim j j') h
  total := by
    rw [Fin.sum_univ_one]
    exact hom_ext (by rw [v_comp, v_ofEq, v_ofEq, v_id, mul_one])

open scoped Classical in
/-- `Hom(x ⊗ y, z) ≃ (PLift (x.as * y.as = z.as) → k)`, `f ↦ (_ ↦ v f)`. -/
def pantsEquiv (x y z : Ln k G) : (x ⊗ y ⟶ z) ≃ₗ[k] (PLift (x.as * y.as = z.as) → k) where
  toFun f _ := v f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun g := if h : x.as * y.as = z.as then ofEq h (g ⟨h⟩) else 0
  left_inv f := by
    dsimp only
    by_cases h : x.as * y.as = z.as
    · rw [dif_pos h]; exact hom_ext (v_ofEq h _)
    · rw [dif_neg h]; exact (hom_ext ((v_eq_zero f h).trans v_zero.symm)).symm
  right_inv g := by
    funext i
    obtain ⟨h⟩ := i
    dsimp only
    rw [dif_pos h]; exact v_ofEq h _

/-- The canonical basis of the pair-of-pants space `Hom(x ⊗ y, z)` of graded lines: indexed by the
proofs of `x.as * y.as = z.as` (one point on the fusion rule, empty off it), with basis vector the
scalar-`1` map. -/
def pantsBasis (x y z : Ln k G) : Module.Basis (PLift (x.as * y.as = z.as)) k (x ⊗ y ⟶ z) :=
  Module.Basis.ofEquivFun (pantsEquiv x y z)

/-- The vector of the canonical basis is the scalar-`1` map. -/
theorem pantsBasis_apply (x y z : Ln k G) (i : PLift (x.as * y.as = z.as)) :
    pantsBasis x y z i = ofEq (PLift.down i) 1 := by
  obtain ⟨h⟩ := i
  apply (pantsEquiv x y z).injective
  funext j
  obtain ⟨_⟩ := j
  change (Module.Basis.ofEquivFun (pantsEquiv x y z)).repr
    (Module.Basis.ofEquivFun (pantsEquiv x y z) ⟨h⟩) ⟨h⟩ = v (ofEq h 1)
  rw [Module.Basis.repr_self, Finsupp.single_eq_same, v_ofEq]

/-- The basis of `Hom(x ⊗ y, z)` whose vector is the scalar `β x.as y.as`: the canonical basis
rescaled by a unit that depends on the degrees (a change of gauge). -/
def scaledPantsBasis (β : G → G → kˣ) (x y z : Ln k G) :
    Module.Basis (PLift (x.as * y.as = z.as)) k (x ⊗ y ⟶ z) :=
  (pantsBasis x y z).unitsSMul fun _ => β x.as y.as

/-- The vector of the rescaled basis has the scalar `β x.as y.as`. -/
theorem v_scaledPantsBasis (β : G → G → kˣ) (x y z : Ln k G) (i : PLift (x.as * y.as = z.as)) :
    v (scaledPantsBasis β x y z i) = β x.as y.as := by
  rw [scaledPantsBasis, Module.Basis.unitsSMul_apply, pantsBasis_apply, Units.smul_def, v_smul,
    v_ofEq, mul_one]

/-- A basis of a space of morphisms of graded lines has at most one vector: the space is a line
or zero. -/
theorem subsingleton_basis_index {X Y : Ln k G} {ι : Type*} (b : Module.Basis ι k (X ⟶ Y)) :
    Subsingleton ι := by
  refine ⟨fun i j => ?_⟩
  by_contra hij
  have h : v (b j) • b i = v (b i) • b j := hom_ext (by rw [v_smul, v_smul, mul_comm])
  have h2 := congrArg (fun f => b.repr f i) h
  simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
    smul_eq_mul, mul_one, Finsupp.single_eq_of_ne hij, mul_zero] at h2
  exact b.ne_zero j (hom_ext (h2.trans v_zero.symm))

/-- The coordinate of a morphism of graded lines in a basis is the quotient of the scalars. -/
theorem repr_mul_v {X Y : Ln k G} {ι : Type*} (b : Module.Basis ι k (X ⟶ Y)) (f : X ⟶ Y)
    (i : ι) : b.repr f i * v (b i) = v f := by
  have := subsingleton_basis_index b
  have h : f = b.repr f i • b i := by
    apply b.repr.injective
    ext j
    rw [Subsingleton.elim j i, map_smul, Module.Basis.repr_self, Finsupp.smul_apply,
      Finsupp.single_eq_same, smul_eq_mul, mul_one]
  conv_rhs => rw [h, v_smul]

end CategoryTheory.SphericalStructureSanity
