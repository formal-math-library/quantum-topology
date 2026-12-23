import Canon.LanglandsSatake.Torus.FamilyConvolution
import Canon.Lemmas.LanglandsSatake.Torus.FamilyCoherence
import Canon.Lemmas.LanglandsStatement.Torus.GradedVecEquivalence

/-!
# Tests for the associativity isomorphism of convolution of families of stalks

The associativity isomorphism is natural, satisfies the pentagon and the triangle, and is that of
the tensor product of graded spaces, which moves the brackets.  For a lattice, where the group is a torus, the points are the
cocharacters, and the finite-dimensional spaces graded by them convolve as they are tensored.
-/

noncomputable section

set_option maxSynthPendingDepth 4
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 2000

universe u

open CategoryTheory MonoidalCategory Limits LanglandsStatement

namespace LanglandsSatake.FamilyConvolutionTests

open scoped Classical
open LanglandsSatake.Torus

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M]

/-! ### Tests -/

/-- Under the identification of a convolution with a graded tensor product the associativity
comparisons are those of vector spaces. -/
theorem tripleToRight_tensor (A B C : Stalks k M) :
    tripleToRight A B C ≫ (convolutionIso A (convolution B C)).hom ≫
        A ◁ (convolutionIso B C).hom =
      tripleToLeft A B C ≫ (convolutionIso (convolution A B) C).hom ≫
        (convolutionIso A B).hom ▷ C ≫ (α_ A B C).hom := by
  refine (tripleToRight_comp A B C).trans ?_
  rw [← tripleToLeft_comp A B C]
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))

/-- Read on tensor products of graded spaces, reassociating a triple convolution is reassociating
the tensor product of graded spaces. -/
theorem convolutionAssociator_tensor (A B C : Stalks k M) :
    (convolutionAssociator A B C).hom ≫ (convolutionIso A (convolution B C)).hom ≫
        A ◁ (convolutionIso B C).hom =
      (convolutionIso (convolution A B) C).hom ≫ (convolutionIso A B).hom ▷ C ≫
        (α_ A B C).hom :=
  convolutionAssociator_comp A B C

/-- The associativity isomorphism of convolution is natural in the three families. -/
theorem convolutionAssociator_natural {A A' B B' C C' : Stalks k M} (f : A ⟶ A') (g : B ⟶ B')
    (h : C ⟶ C') :
    convolutionHom (convolutionHom f g) h ≫ (convolutionAssociator A' B' C').hom =
      (convolutionAssociator A B C).hom ≫ convolutionHom f (convolutionHom g h) := by
  rw [← cancel_mono ((convolutionIso A' (convolution B' C')).hom ≫
    A' ◁ (convolutionIso B' C').hom)]
  simp only [Category.assoc, convolutionAssociator_comp]
  rw [convolutionIso_hom_natural_assoc (convolutionHom f g) h]
  conv_rhs =>
    arg 2
    rw [convolutionIso_hom_natural_assoc f (convolutionHom g h)]
    arg 2
    rw [tensorHom_comp_whiskerLeft, convolutionIso_hom_natural g h, ← whiskerLeft_comp_tensorHom]
  refine Eq.trans ?_ ((reassoc_of% (convolutionAssociator_comp A B C)) _).symm
  refine congrArg ((convolutionIso (convolution A B) C).hom ≫ ·) ?_
  refine (tensorHom_comp_whiskerRight_assoc _ _ _ _).trans ?_
  refine (congrArg (fun x => (x ⊗ₘ h) ≫ (α_ A' B' C').hom)
    (convolutionIso_hom_natural f g)).trans ?_
  exact ((whiskerRight_comp_tensorHom_assoc (convolutionIso A B).hom (f ⊗ₘ g) h _).symm.trans
    (congrArg ((convolutionIso A B).hom ▷ C ≫ ·) (associator_naturality f g h)))

/-- **The pentagon**: the two ways from `((A ⋆ B) ⋆ C) ⋆ D` to `A ⋆ (B ⋆ (C ⋆ D))` agree. -/
theorem pentagon (A B C D : Stalks k M) :
    convolutionHom (convolutionAssociator A B C).hom (𝟙 D) ≫
        (convolutionAssociator A (convolution B C) D).hom ≫
          convolutionHom (𝟙 A) (convolutionAssociator B C D).hom =
      (convolutionAssociator (convolution A B) C D).hom ≫
        (convolutionAssociator A B (convolution C D)).hom :=
  convolutionAssociator_pentagon A B C D

/-- **The triangle**: associativity is compatible with the unit, the line at the base point. -/
theorem triangle (A B : Stalks k M) :
    (convolutionAssociator A (𝟙_ (Stalks k M)) B).hom ≫
        convolutionHom (𝟙 A) (convolutionLeftUnitor B).hom =
      convolutionHom (convolutionRightUnitor A).hom (𝟙 B) :=
  convolutionAssociator_triangle A B

/-- On the stalks of three families at `a`, `b` and `c` the associativity isomorphism takes
`(v ⊗ w) ⊗ x` to `v ⊗ (w ⊗ x)`. -/
theorem convolutionAssociator_stalks (A B C : Stalks k M)
    {a b c p q y : TorusGrassmannianPoints k M} (hp : a + b = p) (hq : b + c = q)
    (h : p + c = y) (h' : a + q = y) :
    summand A B a b hp ▷ C c ≫ summand (convolution A B) C p c h ≫
        (convolutionAssociator A B C).hom y =
      (α_ (A a) (B b) (C c)).hom ≫ A a ◁ summand B C b c hq ≫
        summand A (convolution B C) a q h' :=
  summand_convolutionAssociator A B C hp hq h h'

section Lattice

variable [Module.Free ℤ M] [Module.Finite ℤ M]

variable (k M) in
/-- A space `V` graded by the cocharacters, as the family with the stalk `V_λ` at `t^λ`. -/
abbrev ofGraded : FinGradedVec k (M →+ ℤ) ⥤ Stalks k M :=
  (IsFiniteFamily (k := k) (Λ := M →+ ℤ)).ι ⋙
    GradedObject.comap (ModuleCat.{u} k) (cocharacterEquiv k M).symm

/-- **The case of a torus.**  For a lattice the rational points of `Gr_T` are the cocharacters, and
on the finite-dimensional spaces graded by them convolution is the tensor product, with its
associativity isomorphism. -/
theorem exists_convolution_iso_tensor_graded :
    ∃ μ : ∀ V W, convolution ((ofGraded k M).obj V) ((ofGraded k M).obj W) ≅
        (ofGraded k M).obj (V ⊗ W),
      ∀ U V W, convolutionHom (μ U V).hom (𝟙 _) ≫ (μ (U ⊗ V) W).hom ≫
          (ofGraded k M).map (α_ U V W).hom =
        (convolutionAssociator ((ofGraded k M).obj U) ((ofGraded k M).obj V)
            ((ofGraded k M).obj W)).hom ≫
          convolutionHom (𝟙 _) (μ V W).hom ≫ (μ U (V ⊗ W)).hom := by
  let _ : (GradedObject.comap (ModuleCat.{u} k) (cocharacterEquiv k M).symm :
      GradedObject (M →+ ℤ) (ModuleCat.{u} k) ⥤ Stalks k M).Monoidal :=
    GradedObject.reindexMonoidal (k := k) (I := TorusGrassmannianPoints k M) (J := M →+ ℤ)
      (cocharacterEquiv k M).symm
  exact ⟨fun V W => convolutionIso _ _ ≪≫ Functor.Monoidal.μIso (ofGraded k M) V W,
    fun U V W => convolutionAssociator_map (ofGraded k M) U V W⟩

end Lattice

end LanglandsSatake.FamilyConvolutionTests

end
