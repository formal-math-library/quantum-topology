import Canon.CategoryTheory.Monoidal.Fusion.Gauging
import Canon.Lemmas.CategoryTheory.ConstMonoidal
import Canon.Lemmas.TensorCat.CategoryGroupAction
import Canon.Lemmas.TensorCat.PointedSkelDiscrete
import Canon.Lemmas.TensorCat.PointedSkelGalois
import Canon.Lemmas.TensorCat.SignGrading
import Canon.Lemmas.TensorCat.VecG.ConjugationDiscrete
import Canon.Lemmas.TensorCat.VecG.ConjugationUnit
import Canon.Lemmas.TensorCat.VecG.DegreeGrading
import Canon.TensorCat.EquivariantObject

/-!
# Tests for group actions on tensor categories, topological symmetries and equivariant objects

The tests use the skeletal pointed category `TensorCat.PointedSkel k A` of a monoid `A`: one
object for each element of `A`, the scalars of `k` as endomorphisms, and no morphisms between
different objects. A homomorphism `Φ : G →* MulAut A` makes `G` act on it by relabelling
(`relabelAction`); for `A` commutative and a bimultiplicative map `c` the category is braided,
and the action is a topological symmetry when `Φ` preserves `c`.

The last section ties the notions to those of the namespace `TensorCat`: an action gives a
`TensorCat.GroupAction` with the same functors, tensor structures and composition isomorphisms
(`toGroupAction`), and the objects and morphisms of its equivariantization are the equivariant
objects of `TensorCat.EquivariantObject` and their morphisms (`toEquivariantObject`).

The sections on crossed braidings use categories with direct sums. A braided category graded
by a commutative group is crossed braided for the trivial action, with its braiding
(`crossedOfBraided`), and it is a crossed extension of its component of degree `1`
(`extensionOfBraided`). The cases are the toric code `TensorCat.ToricRep`, the representations
of `ℤˣ × ℤˣ` with a braiding that is not symmetric, graded by the charge or by the group with
one element, and the rational representations of the group of two signs, graded by the two
lines. A crossed braiding with an action that is not trivial is that of the vector spaces
graded by a finite group `G`, which need not be commutative: the grading by the degree, the
action by conjugation of the degrees and the exchange of the factors (`vecGCrossed`), with the
group of permutations of three letters as the case in hand. It is a crossed extension of the
vector spaces, which sit in degree `1` (`vecGExtension`): there the isomorphisms between the
restricted action and the symmetry are identity matrices, and they are the only monoidal ones.
In every crossed extension the symmetry of `g` fixes all objects up to isomorphism as soon as
the component of degree `g` contains an invertible object
(`gCrossedExtension_symmetry_obj_iso`), so that the inversion of the cyclic group of order three
is not the symmetry of such an extension. The last sections compute the
braiding of the equivariantization on homogeneous objects (`equivariantBraiding_of_mem`) and
in the toric code, and show that it does not depend on the decomposition chosen in its
definition: it is natural in the first object (`equivariantBraiding_naturality_left`), it is
given by every decomposition into homogeneous objects (`equivariantBraiding_eq_sum`), and it
is the only natural family with the given values on homogeneous objects
(`equivariantBraiding_unique`). For the conjugation action the regular object, with one basis
vector in every degree, is equivariant with the permutation matrices of conjugation
(`regularObject`); there the law of an equivariant structure is read in matrices, the order of
its two factors matters for the permutations of three letters, and the braiding of the
equivariantization with a line is a permutation matrix.
-/

namespace CategoryTheory.GaugingSanity

open MonoidalCategory TensorCat TensorCat.PointedSkel Functor.LaxMonoidal Functor.OplaxMonoidal

universe w w' v u

section Relabel

variable {k : Type w} [Field k] {A : Type u} [Monoid A] {G : Type w'} [Group G]

/-- The action of `G` on the skeletal pointed category of `A` through a homomorphism
`Φ : G →* MulAut A`: the element `g` relabels the objects by `Φ g`. -/
def relabelAction (Φ : G →* MulAut A) : TensorAction k G (PointedSkel k A) where
  action := actionDiscrete Φ
  isStrong g := isStrong_actionLax Φ g
  isLinear g := isLinear_actionLax Φ g

/-- The element `g` sends the object of label `a` to the object of label `Φ g a`. -/
theorem relabelAction_obj_as (Φ : G →* MulAut A) (g : G) (X : PointedSkel k A) :
    (((relabelAction Φ).action.obj ⟨g⟩).obj X).as = Φ g X.as :=
  rfl

/-- The functors of a relabelling action keep the scalar of every morphism. -/
theorem relabelAction_map_val (Φ : G →* MulAut A) (g : G) {X Y : PointedSkel k A} (f : X ⟶ Y) :
    (((relabelAction Φ).action.obj ⟨g⟩).map f).1 = f.1 :=
  rfl

/-- The group of automorphisms of the cyclic group of order three acts on the skeletal pointed
category of that group, and inversion sends the object of the generator to the object of its
square: the action is not trivial. -/
theorem relabelAction_inv_obj_as :
    (((relabelAction (k := ℚ) (MonoidHom.id (MulAut (Multiplicative (ZMod 3))))).action.obj
      ⟨MulEquiv.inv _⟩).obj ⟨Multiplicative.ofAdd 1⟩).as = Multiplicative.ofAdd 2 := by
  decide

end Relabel

section Action

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [Preadditive C] [Linear k C]

/-- The isomorphism of functors under an isomorphism of lax monoidal endofunctors. -/
def laxIsoToFunctorIso {F F' : LaxMonoidalFunctor C C} (i : F ≅ F') :
    F.toFunctor ≅ F'.toFunctor where
  hom := i.hom.hom
  inv := i.inv.hom
  hom_inv_id := by rw [← LaxMonoidalFunctor.comp_hom, i.hom_inv_id]; rfl
  inv_hom_id := by rw [← LaxMonoidalFunctor.comp_hom, i.inv_hom_id]; rfl

/-- In an action, acting by `h` and then by `g` is isomorphic to acting by `g * h`: the action
is a left action. -/
theorem tensorAction_comp_iso (T : TensorAction k G C) (g h : G) :
    Nonempty ((T.action.obj ⟨h⟩).toFunctor ⋙ (T.action.obj ⟨g⟩).toFunctor ≅
      (T.action.obj ⟨g * h⟩).toFunctor) :=
  ⟨laxIsoToFunctorIso (Functor.Monoidal.μIso T.action ⟨g⟩ ⟨h⟩)⟩

/-- In an action, the unit of the group acts by a functor isomorphic to the identity. -/
theorem tensorAction_one_iso (T : TensorAction k G C) :
    Nonempty ((T.action.obj ⟨1⟩).toFunctor ≅ 𝟭 C) :=
  ⟨laxIsoToFunctorIso (Functor.Monoidal.εIso T.action).symm⟩

/-- Each functor of an action is `k`-linear on morphisms. -/
theorem tensorAction_map_smul (T : TensorAction k G C) (g : G) (c : k) {X Y : C} (f : X ⟶ Y) :
    (T.action.obj ⟨g⟩).map (c • f) = c • (T.action.obj ⟨g⟩).map f := by
  obtain ⟨_, _⟩ := T.isLinear g
  exact Functor.map_smul _ _ _

/-- Each functor of an action is additive on morphisms. -/
theorem tensorAction_map_add (T : TensorAction k G C) (g : G) {X Y : C} (f f' : X ⟶ Y) :
    (T.action.obj ⟨g⟩).map (f + f') =
      (T.action.obj ⟨g⟩).map f + (T.action.obj ⟨g⟩).map f' := by
  obtain ⟨_, _⟩ := T.isLinear g
  exact Functor.map_add _

/-- The equivalence by which `g` acts has the functor of `g⁻¹` as its inverse. -/
theorem tensorAction_equivalence (T : TensorAction k G C) (g : G) :
    (T.equivalence g).functor = (T.action.obj ⟨g⟩).toFunctor ∧
      (T.equivalence g).inverse = (T.action.obj ⟨g⁻¹⟩).toFunctor :=
  ⟨rfl, rfl⟩

/-- The tensor structure of each functor of an action is invertible: it maps `X ⊗ Y` to an
object isomorphic to the tensor product of the images. -/
theorem tensorAction_tensor_iso (T : TensorAction k G C) (g : G) (X Y : C) :
    Nonempty ((T.action.obj ⟨g⟩).obj X ⊗ (T.action.obj ⟨g⟩).obj Y ≅
      (T.action.obj ⟨g⟩).obj (X ⊗ Y)) :=
  ⟨asIso (μ (T.action.obj ⟨g⟩).toFunctor X Y)⟩

end Action

section NonExample

variable {k : Type w} [Field k] {A : Type u} [Monoid A] {G : Type w'} [Group G]

/-- An element of `G` whose square is `1` cannot act by a relabelling whose square moves a
label: the functors of an action compose as the elements of the group multiply. -/
theorem not_exists_tensorAction_iso_actionLax {H : Type w'} [Group H] (Ψ : H →* MulAut A)
    (x : H) (a : A) (hx : Ψ x (Ψ x a) ≠ a) (g : G) (hg : g * g = 1) :
    ¬ ∃ T : TensorAction k G (PointedSkel k A),
      Nonempty (T.action.obj ⟨g⟩ ≅ actionLax Ψ x) := by
  rintro ⟨T, ⟨e⟩⟩
  have i1 : T.action.obj ⟨g⟩ ⊗ T.action.obj ⟨g⟩ ≅ 𝟙_ _ :=
    Functor.Monoidal.μIso T.action ⟨g⟩ ⟨g⟩ ≪≫ T.action.mapIso (Discrete.eqToIso hg) ≪≫
      (Functor.Monoidal.εIso T.action).symm
  have i2 : actionLax (k := k) Ψ x ⊗ actionLax Ψ x ≅ 𝟙_ _ := (e.symm ⊗ᵢ e.symm) ≪≫ i1
  exact hx (as_eq_of_iso ((laxIsoToFunctorIso i2).app ⟨a⟩))

/-- The group with two elements acts trivially on the category with one simple object: an action
need not be faithful. -/
theorem exists_tensorAction_iso_unit :
    ∃ T : TensorAction ℚ ℤˣ (PointedSkel ℚ Unit), Nonempty (T.action.obj ⟨-1⟩ ≅ 𝟙_ _) :=
  ⟨relabelAction 1, ⟨actionLaxIsoUnit 1 (-1) rfl⟩⟩

end NonExample

section Linear

/-- A group that moves a complex number through field automorphisms of `ℂ` does not act through
them on the complex category with one simple object. Twisting the scalars of the morphisms by
an automorphism of the field is a monoidal autoequivalence, and these compose as the
automorphisms do, but the functors of an action are `ℂ`-linear. -/
theorem not_exists_tensorAction_galois {G : Type} [Group G] (σ : G →* RingAut ℂ) (g : G) (z : ℂ)
    (hz : σ g z ≠ z) :
    ¬ ∃ T : TensorAction ℂ G (PointedSkel ℂ Unit),
      ∀ (h : G) (f : 𝟙_ (PointedSkel ℂ Unit) ⟶ 𝟙_ (PointedSkel ℂ Unit)),
        ((T.action.obj ⟨h⟩).map f).1 = σ h f.1 := by
  rintro ⟨T, hT⟩
  obtain ⟨_, _⟩ := T.isLinear g
  have h := map_val_of_eq (T.action.obj ⟨g⟩).toFunctor rfl
    (ofScalar rfl z : 𝟙_ (PointedSkel ℂ Unit) ⟶ 𝟙_ (PointedSkel ℂ Unit))
  exact hz ((hT g _).symm.trans h)

/-- Complex conjugation is not a symmetry of the complex category with one simple object in the
sense of an action: in no action of the field automorphisms of `ℂ` does complex conjugation act
by conjugating the scalars of the endomorphisms of the unit object. An antilinear symmetry, such
as time reversal, is not a tensor action over `ℂ`. -/
theorem not_exists_tensorAction_conj :
    ¬ ∃ T : TensorAction ℂ (RingAut ℂ) (PointedSkel ℂ Unit),
      ∀ f : 𝟙_ (PointedSkel ℂ Unit) ⟶ 𝟙_ (PointedSkel ℂ Unit),
        ((T.action.obj ⟨starRingAut⟩).map f).1 = starRingEnd ℂ f.1 := by
  rintro ⟨T, hT⟩
  obtain ⟨_, _⟩ := T.isLinear starRingAut
  have h := map_val_of_eq (T.action.obj ⟨starRingAut⟩).toFunctor rfl
    (ofScalar rfl Complex.I : 𝟙_ (PointedSkel ℂ Unit) ⟶ 𝟙_ (PointedSkel ℂ Unit))
  have h' : -Complex.I = Complex.I := by
    have h2 := (hT _).symm.trans h
    simpa using h2
  exact Complex.I_ne_zero (by linear_combination (-1 / 2 : ℂ) * h')

end Linear

section BraidedClass

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [Preadditive C] [Linear k C] [BraidedCategory C]

/-- The classes of the functors of an action by braided functors: the homomorphism of `G` to
`π₀ Aut^br_⊗(C)` that the action induces. -/
noncomputable def braidedClass (T : TensorAction k G C)
    (hb : ∀ g, LaxMonoidalFunctor.isBraidedEndo C (T.action.obj ⟨g⟩)) :
    G →* LinearBraidedTensorAut k C :=
  MonoidHom.toHomUnits
    { toFun := fun g => toSkeleton (⟨T.action.obj ⟨g⟩, ⟨T.isStrong g, T.isLinear g⟩, hb g⟩ :
        (LaxMonoidalFunctor.isStrong C ⊓ LaxMonoidalFunctor.isLinear k C ⊓
          LaxMonoidalFunctor.isBraidedEndo C).FullSubcategory)
      map_one' := by
        rw [Skeleton.one_eq]
        exact congr_toSkeleton_of_iso
          (ObjectProperty.isoMk _ (Functor.Monoidal.εIso T.action).symm)
      map_mul' := fun g h => by
        rw [← Skeleton.toSkeleton_tensorObj]
        exact congr_toSkeleton_of_iso
          (ObjectProperty.isoMk _ (Functor.Monoidal.μIso T.action ⟨g⟩ ⟨h⟩).symm) }

/-- An action by braided functors is a topological symmetry for the action that it induces on
classes. -/
noncomputable def ofBraidedAction (T : TensorAction k G C)
    (hb : ∀ g, LaxMonoidalFunctor.isBraidedEndo C (T.action.obj ⟨g⟩)) :
    TopologicalSymmetry k G C (braidedClass T hb) :=
  { T with
    braided := hb
    toSkeleton_action := fun _ => rfl }

/-- A monoidal functor lifts one action on classes only: two actions on classes with a common
lift are equal. -/
theorem topologicalSymmetry_cls_unique {cls cls' : G →* LinearBraidedTensorAut k C}
    (ρ : TopologicalSymmetry k G C cls) (ρ' : TopologicalSymmetry k G C cls')
    (h : ρ.toTensorAction = ρ'.toTensorAction) : cls = cls' := by
  cases ρ
  rename_i T hb hc
  cases ρ'
  rename_i T' hb' hc'
  change T = T' at h
  subst h
  exact MonoidHom.ext fun g => Units.ext ((hc g).symm.trans (hc' g))

/-- The action on classes of a topological symmetry is recovered from its functors: the class of
`ρ_{gh}` is the product of the classes of `ρ_g` and `ρ_h`. -/
theorem topologicalSymmetry_cls_eq {cls : G →* LinearBraidedTensorAut k C}
    (ρ : TopologicalSymmetry k G C cls) :
    cls = braidedClass ρ.toTensorAction ρ.braided :=
  MonoidHom.ext fun g => Units.ext (ρ.toSkeleton_action g).symm

end BraidedClass

section Symmetry

variable {k : Type w} [Field k] {A : Type u} [CommMonoid A] {G : Type w'} [Group G]
  (Φ : G →* MulAut A) (c : A → A → kˣ) (hc₁ : ∀ a b b', c a (b * b') = c a b * c a b')
  (hc₂ : ∀ a a' b, c (a * a') b = c a b * c a' b)

theorem relabelAction_braided (hΦ : ∀ g a b, c (Φ g a) (Φ g b) = c a b) (g : G) :
    @LaxMonoidalFunctor.isBraidedEndo (PointedSkel k A) _ _ (braidedOfBichar c hc₁ hc₂)
      ((relabelAction (k := k) Φ).action.obj ⟨g⟩) :=
  letI := braidedOfBichar c hc₁ hc₂
  fun X Y => hom_ext (by
    have h1 : (μ ((relabelAction (k := k) Φ).action.obj ⟨g⟩).toFunctor X Y).1 = 1 := rfl
    have h2 : (μ ((relabelAction (k := k) Φ).action.obj ⟨g⟩).toFunctor Y X).1 = 1 := rfl
    rw [comp_val, comp_val, h1, h2, relabelAction_map_val, braidedOfBichar_hom_val,
      braidedOfBichar_hom_val, one_mul, mul_one, relabelAction_obj_as, relabelAction_obj_as,
      hΦ])

/-- The relabelling action through `Φ` as a topological symmetry of the braiding of a
bimultiplicative map `c` that every `Φ g` preserves, for the action that it induces on
classes. -/
noncomputable def relabelSymmetry (hΦ : ∀ g a b, c (Φ g a) (Φ g b) = c a b) :=
  letI := braidedOfBichar c hc₁ hc₂
  ofBraidedAction (relabelAction (k := k) Φ) (relabelAction_braided Φ c hc₁ hc₂ hΦ)

/-- The relabelling action through `Φ` is a topological symmetry of the braiding of `c`
exactly when every `Φ g` preserves `c`: the condition on the braiding is the equation
`c (Φ g a) (Φ g b) = c a b` of scalars, with the braiding on the same side of both members. -/
theorem relabelAction_topologicalSymmetry_iff :
    letI := braidedOfBichar c hc₁ hc₂
    (∃ cls, ∃ ρ : TopologicalSymmetry k G (PointedSkel k A) cls,
        ρ.toTensorAction = relabelAction Φ) ↔
      ∀ g a b, c (Φ g a) (Φ g b) = c a b := by
  let _ := braidedOfBichar c hc₁ hc₂
  constructor
  · rintro ⟨_, ⟨T, hT, _⟩, hρ⟩ g a b
    change T = _ at hρ
    subst hρ
    have h := congrArg Subtype.val (hT g ⟨a⟩ ⟨b⟩)
    have h1 : (μ ((relabelAction (k := k) Φ).action.obj ⟨g⟩).toFunctor ⟨a⟩ ⟨b⟩).1 = 1 := rfl
    have h2 : (μ ((relabelAction (k := k) Φ).action.obj ⟨g⟩).toFunctor ⟨b⟩ ⟨a⟩).1 = 1 := rfl
    rw [comp_val, comp_val, h1, h2, relabelAction_map_val, braidedOfBichar_hom_val,
      braidedOfBichar_hom_val, one_mul, mul_one, relabelAction_obj_as, relabelAction_obj_as] at h
    exact (Units.ext h).symm
  · exact fun h => ⟨_, relabelSymmetry Φ c hc₁ hc₂ h, rfl⟩

end Symmetry

section SymmetryExamples

/-- The group of automorphisms of the cyclic group of order three acts on the skeletal pointed
category of that group, with its symmetric braiding of scalar `1`, as a topological symmetry,
and inversion moves an object: a topological symmetry need not be trivial. -/
theorem exists_topologicalSymmetry_inversion :
    letI := braidedOfBichar (k := ℚ) (A := Multiplicative (ZMod 3)) (fun _ _ => 1)
      (fun _ _ _ => (one_mul 1).symm) (fun _ _ _ => (one_mul 1).symm)
    ∃ cls, ∃ ρ : TopologicalSymmetry ℚ (MulAut (Multiplicative (ZMod 3)))
        (PointedSkel ℚ (Multiplicative (ZMod 3))) cls,
      ρ.toTensorAction = relabelAction (MonoidHom.id _) ∧
        ∃ g X, ((ρ.action.obj ⟨g⟩).obj X).as ≠ X.as :=
  ⟨_, relabelSymmetry (MonoidHom.id _) _ _ _ fun _ _ _ => rfl, rfl,
    MulEquiv.inv _, ⟨Multiplicative.ofAdd 1⟩, by decide⟩

attribute [local instance] toricBraided

/-- The trivial action of the group with two elements is a topological symmetry of the toric
code: identity functors preserve the braiding. -/
theorem exists_topologicalSymmetry_trivial_toric :
    ∃ cls, ∃ ρ : TopologicalSymmetry ℚ ℤˣ (PointedSkel ℚ (ℤˣ × ℤˣ)) cls,
      ρ.toTensorAction = relabelAction 1 :=
  ⟨_, relabelSymmetry 1 _ _ _ fun _ _ _ => rfl, rfl⟩

/-- The relabelling of the toric code by all automorphisms of its group of labels, with the
trivial tensor structures, is an action that is not a topological symmetry: the exchange of
the two factors does not preserve the scalar `-1` of the braiding of the pair of generators. -/
theorem not_exists_topologicalSymmetry_relabel_toric :
    ¬ ∃ cls, ∃ ρ : TopologicalSymmetry ℚ (MulAut (ℤˣ × ℤˣ)) (PointedSkel ℚ (ℤˣ × ℤˣ)) cls,
      ρ.toTensorAction = relabelAction (MonoidHom.id _) := by
  intro h
  have h1 := congrArg (fun x : ℚˣ => (x : ℚ))
    ((relabelAction_topologicalSymmetry_iff (MonoidHom.id _) (toricBichar ℚ)
      (toricBichar_mul_right ℚ) (toricBichar_mul_left ℚ)).1 h MulEquiv.prodComm (-1, 1) (1, -1))
  have h2 : ((toricBichar ℚ (1, -1) (-1, 1) : ℚˣ) : ℚ) =
      ((toricBichar ℚ (-1, 1) (1, -1) : ℚˣ) : ℚ) := h1
  rw [toricBichar_m_e, toricBichar_e_m] at h2
  norm_num at h2

end SymmetryExamples

section GivenAction

/-- The dilations of the cyclic group of order seven, as a homomorphism to its automorphism
group. -/
def dilation : (ZMod 7)ˣ →* MulAut (Multiplicative (ZMod 7)) where
  toFun u := AddEquiv.toMultiplicative (AddAut.mulLeft u)
  map_one' := MulEquiv.ext fun x => congrArg Multiplicative.ofAdd (one_mul x.toAdd)
  map_mul' u v := MulEquiv.ext fun x =>
    congrArg Multiplicative.ofAdd (mul_assoc (u : ZMod 7) v x.toAdd)

/-- Monoidally isomorphic braided endofunctors, read from an equality of their classes, agree
on objects up to isomorphism. -/
noncomputable def objIsoOfClassEq {k : Type w} [Field k] {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [Preadditive C] [Linear k C] [BraidedCategory C]
    {F F' : (LaxMonoidalFunctor.isStrong C ⊓ LaxMonoidalFunctor.isLinear k C ⊓
      LaxMonoidalFunctor.isBraidedEndo C).FullSubcategory}
    (h : toSkeleton F = toSkeleton F') (X : C) : F.obj.obj X ≅ F'.obj.obj X :=
  (laxIsoToFunctorIso ((ObjectProperty.ι _).mapIso (Skeleton.isoOfEq h))).app X

/-- The given action matters: the relabelling of the cyclic group of order three by its
automorphisms is a topological symmetry, but not one for the trivial action on classes, as
inversion moves an object. -/
theorem not_exists_topologicalSymmetry_inversion_one :
    letI := braidedOfBichar (k := ℚ) (A := Multiplicative (ZMod 3)) (fun _ _ => 1)
      (fun _ _ _ => (one_mul 1).symm) (fun _ _ _ => (one_mul 1).symm)
    ¬ ∃ ρ : TopologicalSymmetry ℚ (MulAut (Multiplicative (ZMod 3)))
        (PointedSkel ℚ (Multiplicative (ZMod 3))) 1,
      ρ.toTensorAction = relabelAction (MonoidHom.id _) := by
  let _ := braidedOfBichar (k := ℚ) (A := Multiplicative (ZMod 3)) (fun _ _ => 1)
    (fun _ _ _ => (one_mul 1).symm) (fun _ _ _ => (one_mul 1).symm)
  rintro ⟨⟨T, hb, hc⟩, rfl⟩
  have e := objIsoOfClassEq ((hc (MulEquiv.inv _)).trans (Skeleton.one_eq))
    ⟨Multiplicative.ofAdd 1⟩
  have h : (Multiplicative.ofAdd (1 : ZMod 3))⁻¹ = Multiplicative.ofAdd 1 := as_eq_of_iso e
  exact absurd h (by decide)

/-- For the dilations of the cyclic group of order seven, a symmetry of the trivial braiding,
the class given for an element is that of its own relabelling: it sends the label `a` to the
dilate of `a` by that element, and not by its inverse. -/
theorem topologicalSymmetry_dilation_class_obj :
    letI := braidedOfBichar (k := ℚ) (A := Multiplicative (ZMod 7)) (fun _ _ => 1)
      (fun _ _ _ => (one_mul 1).symm) (fun _ _ _ => (one_mul 1).symm)
    ∀ (cls : (ZMod 7)ˣ →* LinearBraidedTensorAut ℚ (PointedSkel ℚ (Multiplicative (ZMod 7))))
      (ρ : TopologicalSymmetry ℚ (ZMod 7)ˣ (PointedSkel ℚ (Multiplicative (ZMod 7))) cls),
      ρ.toTensorAction = relabelAction dilation → ∀ g a,
        (((fromSkeleton _).obj (cls g).val).obj.obj ⟨a⟩).as = dilation g a := by
  let _ := braidedOfBichar (k := ℚ) (A := Multiplicative (ZMod 7)) (fun _ _ => 1)
    (fun _ _ _ => (one_mul 1).symm) (fun _ _ _ => (one_mul 1).symm)
  intro cls
  rintro ⟨T, hb, hc⟩ rfl g a
  have e := objIsoOfClassEq
    ((hc g).trans (Quotient.out_eq (cls g).val).symm) ⟨a⟩
  exact (as_eq_of_iso e).symm

/-- A topological symmetry for the action on classes induced by the dilations: it exists. -/
theorem exists_topologicalSymmetry_dilation :
    letI := braidedOfBichar (k := ℚ) (A := Multiplicative (ZMod 7)) (fun _ _ => 1)
      (fun _ _ _ => (one_mul 1).symm) (fun _ _ _ => (one_mul 1).symm)
    ∃ cls, ∃ ρ : TopologicalSymmetry ℚ (ZMod 7)ˣ (PointedSkel ℚ (Multiplicative (ZMod 7))) cls,
      ρ.toTensorAction = relabelAction dilation :=
  ⟨_, relabelSymmetry dilation _ _ _ fun _ _ _ => rfl, rfl⟩

end GivenAction

section SymmetryProperties

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [Preadditive C] [Linear k C] [BraidedCategory C]

/-- An action is a topological symmetry exactly when each of its functors, with its given
tensor structure, is a braided functor in the sense of Mathlib. -/
theorem topologicalSymmetry_iff_laxBraided (T : TensorAction k G C) :
    (∃ cls, ∃ ρ : TopologicalSymmetry k G C cls, ρ.toTensorAction = T) ↔
      ∀ g, ∃ B : (T.action.obj ⟨g⟩).toFunctor.LaxBraided,
        B.toLaxMonoidal = (T.action.obj ⟨g⟩).laxMonoidal := by
  constructor
  · rintro ⟨cls, ρ, rfl⟩ g
    exact ⟨{ braided := ρ.braided g }, rfl⟩
  · intro h
    refine ⟨_, ofBraidedAction T (fun g X Y => ?_), rfl⟩
    obtain ⟨B, hB⟩ := h g
    have := B.braided X Y
    rw [hB] at this
    exact this

/-- The functors of a topological symmetry preserve the double braiding. -/
theorem topologicalSymmetry_map_monodromy {cls : G →* LinearBraidedTensorAut k C}
    (ρ : TopologicalSymmetry k G C cls) (g : G) (X Y : C) :
    μ (ρ.action.obj ⟨g⟩).toFunctor X Y ≫
        (ρ.action.obj ⟨g⟩).map ((β_ X Y).hom ≫ (β_ Y X).hom) =
      ((β_ ((ρ.action.obj ⟨g⟩).obj X) ((ρ.action.obj ⟨g⟩).obj Y)).hom ≫
        (β_ ((ρ.action.obj ⟨g⟩).obj Y) ((ρ.action.obj ⟨g⟩).obj X)).hom) ≫
          μ (ρ.action.obj ⟨g⟩).toFunctor X Y := by
  rw [Functor.map_comp, ← Category.assoc, ρ.braided, Category.assoc, ρ.braided, Category.assoc]

end SymmetryProperties

section Equivariant

variable {k : Type w} [Field k] {A : Type u} [Monoid A] {G : Type w'} [Group G]
  (Φ : G →* MulAut A)

/-- The equivariant object on a label fixed by the action whose equivariant structure has the
values of a character `χ` of the group as scalars. -/
def characterObject (a : A) (ha : ∀ g, Φ g a = a) (χ : G →* kˣ) :
    (relabelAction (k := k) Φ).Equivariantization where
  obj := ⟨a⟩
  iso g := scalarIso (ha g) (χ g)
  iso_mul g h := hom_ext (by
    change (1 : k) * ((χ (g * h) : kˣ) : k) = ((χ h : kˣ) : k) * ((χ g : kˣ) : k)
    rw [one_mul, map_mul, Units.val_mul, mul_comm])

/-- The label of an equivariant object is fixed by the action. -/
theorem equivariantization_obj_fixed (Y : (relabelAction (k := k) Φ).Equivariantization)
    (g : G) : Φ g Y.obj.as = Y.obj.as :=
  as_eq_of_iso (Y.iso g)

/-- An object whose label is moved by some element of the group carries no equivariant
structure. -/
theorem not_exists_equivariantization_obj (a : A) (g : G) (hg : Φ g a ≠ a) :
    ¬ ∃ Y : (relabelAction (k := k) Φ).Equivariantization, Y.obj = ⟨a⟩ := by
  rintro ⟨Y, hY⟩
  have h := equivariantization_obj_fixed Φ Y g
  rw [hY] at h
  exact hg h

/-- The scalars of an equivariant structure are multiplicative in the element of the group:
the structure isomorphism of a product is the composite of those of the factors. -/
theorem equivariantization_iso_mul_val (Y : (relabelAction (k := k) Φ).Equivariantization)
    (g h : G) : (Y.iso (g * h)).hom.1 = (Y.iso g).hom.1 * (Y.iso h).hom.1 := by
  have h0 := congrArg Subtype.val (Y.iso_mul g h)
  have h1 : ((μ (relabelAction (k := k) Φ).action ⟨g⟩ ⟨h⟩).hom.app Y.obj).1 = 1 := rfl
  rw [comp_val, comp_val, h1, relabelAction_map_val, one_mul, mul_comm] at h0
  exact h0

/-- The structure isomorphism of the unit of the group has scalar `1`. -/
theorem equivariantization_iso_one_val (Y : (relabelAction (k := k) Φ).Equivariantization) :
    (Y.iso 1).hom.1 = 1 := by
  have h := equivariantization_iso_mul_val Φ Y 1 1
  rw [mul_one] at h
  exact (mul_right_cancel₀ (iso_hom_val_ne_zero (Y.iso 1)) ((one_mul _).trans h)).symm

/-- A morphism between the equivariant objects of two characters intertwines their values:
the equivariant structure is part of the object, and morphisms must respect it. -/
theorem characterObject_hom_val (a : A) (ha : ∀ g, Φ g a = a) (χ ψ : G →* kˣ)
    (f : characterObject Φ a ha χ ⟶ characterObject Φ a ha ψ) (g : G) :
    f.1.1 * (ψ g : k) = (χ g : k) * f.1.1 := by
  have h := congrArg Subtype.val (f.2 g)
  rw [comp_val, comp_val, relabelAction_map_val] at h
  exact h

/-- The equivariant objects of two different characters on the same label are not
isomorphic. -/
theorem characterObject_not_iso (a : A) (ha : ∀ g, Φ g a = a) (χ ψ : G →* kˣ) (h : χ ≠ ψ) :
    IsEmpty (characterObject Φ a ha χ ≅ characterObject Φ a ha ψ) := by
  refine ⟨fun e => h (MonoidHom.ext fun g => Units.ext ?_)⟩
  have h1 := characterObject_hom_val Φ a ha χ ψ e.hom g
  have h2 : e.hom.1.1 ≠ 0 := iso_hom_val_ne_zero ((TensorAction.Equivariantization.forget _).mapIso e)
  rw [mul_comm] at h1
  exact (mul_right_cancel₀ h2 h1).symm

/-- The unit object of the equivariantization is the unit object with the equivariant
structure of scalar `1`. -/
theorem equivariantization_unit_iso_val (g : G) :
    (𝟙_ (relabelAction (k := k) Φ).Equivariantization).obj = 𝟙_ (PointedSkel k A) ∧
      ((𝟙_ (relabelAction (k := k) Φ).Equivariantization).iso g).hom.1 = 1 :=
  ⟨rfl, inv_val_of_val_eq_one _ rfl⟩

/-- The tensor product of equivariant objects is the tensor product of the underlying objects
with the product of the scalars of the two equivariant structures. -/
theorem equivariantization_tensor_iso_val
    (X Y : (relabelAction (k := k) Φ).Equivariantization) (g : G) :
    (X ⊗ Y).obj = X.obj ⊗ Y.obj ∧
      ((X ⊗ Y).iso g).hom.1 = (X.iso g).hom.1 * (Y.iso g).hom.1 := by
  refine ⟨rfl, ?_⟩
  change (inv (μ ((relabelAction (k := k) Φ).action.obj ⟨g⟩).toFunctor X.obj Y.obj) ≫
    ((X.iso g).hom ⊗ₘ (Y.iso g).hom)).1 = _
  rw [comp_val, inv_val_of_val_eq_one _ rfl, one_mul, tensorHom_val]

end Equivariant

section EquivariantExt

/-- An equivariant object is determined by its underlying object and its structure
isomorphisms: it carries no further data. -/
theorem equivariantization_ext {k : Type} [Field k] {G : Type} [Group G] {C : Type}
    [Category.{0} C] [MonoidalCategory C] [Preadditive C] [Linear k C] (T : TensorAction k G C)
    (X Y : T.Equivariantization) (h : X.obj = Y.obj) (hu : ∀ g, HEq (X.iso g) (Y.iso g)) :
    X = Y := by
  obtain ⟨X, u, hu'⟩ := X
  obtain ⟨Y, v, hv'⟩ := Y
  obtain rfl : X = Y := h
  obtain rfl : u = v := funext fun g => eq_of_heq (hu g)
  rfl

end EquivariantExt

section Link

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [Preadditive C] [Linear k C]

/-- An action sends every morphism of the discrete category of the group to a transformation
whose components are identities, up to the equality of their source and target. -/
theorem tensorAction_map_app (T : TensorAction k G C) {a b : Discrete G} (f : a ⟶ b) (X : C) :
    (T.action.map f).hom.app X = eqToHom (congrArg (fun m : Discrete G => (T.action.obj m).obj X)
      (Discrete.ext (Discrete.eq_of_hom f))) := by
  obtain rfl : a = b := Discrete.ext (Discrete.eq_of_hom f)
  obtain rfl : f = 𝟙 a := Subsingleton.elim _ _
  rw [CategoryTheory.Functor.map_id]
  rfl

/-- The action in the form of `TensorCat.GroupAction` that an action by tensor autoequivalences
gives: the same functors with their tensor structures and the same composition isomorphisms. -/
noncomputable def toGroupAction (T : TensorAction k G C) : GroupAction G C where
  F g := (T.action.obj ⟨g⟩).toFunctor
  monoidal g := Functor.Monoidal.ofLaxMonoidal _
  isEquivalence g := T.isEquivalence_action g
  γ g h := laxIsoToFunctorIso (Functor.Monoidal.μIso T.action ⟨g⟩ ⟨h⟩)
  γ_monoidal g h := (μ T.action ⟨g⟩ ⟨h⟩).isMonoidal
  assoc g h l X := by
    have h1 := congrArg (fun f => f.hom.app X)
      (Functor.LaxMonoidal.associativity T.action ⟨g⟩ ⟨h⟩ ⟨l⟩)
    simp only [LaxMonoidalFunctor.comp_hom, NatTrans.comp_app,
      LaxMonoidalFunctor.endWhiskerRight_hom_app, LaxMonoidalFunctor.endWhiskerLeft_hom_app,
      LaxMonoidalFunctor.endAssociator_hom_hom_app, Category.id_comp,
      tensorAction_map_app] at h1
    rw [← Category.assoc] at h1 ⊢
    exact (comp_eqToHom_iff _ _ _).1 h1

/-- The functors of `toGroupAction T` are the functors of the action `T`, with the same tensor
structures and the same unit morphisms. -/
theorem toGroupAction_F (T : TensorAction k G C) (g : G) :
    (toGroupAction T).F g = (T.action.obj ⟨g⟩).toFunctor ∧
      (∀ X Y, μ ((toGroupAction T).F g) X Y = μ (T.action.obj ⟨g⟩).toFunctor X Y) ∧
        ε ((toGroupAction T).F g) = ε (T.action.obj ⟨g⟩).toFunctor :=
  ⟨rfl, fun _ _ => rfl, rfl⟩

/-- The composition isomorphisms of `toGroupAction T` are those of the action `T`. -/
theorem toGroupAction_γ_hom_app (T : TensorAction k G C) (g h : G) (X : C) :
    ((toGroupAction T).γ g h).hom.app X = (μ T.action ⟨g⟩ ⟨h⟩).hom.app X :=
  rfl

/-- For a relabelling action, `toGroupAction` has the functors of the relabelling action of
`TensorCat.PointedSkel.action`. -/
theorem toGroupAction_relabelAction_F {A : Type u} [Monoid A] (Φ : G →* MulAut A) (g : G) :
    (toGroupAction (relabelAction (k := k) Φ)).F g = (PointedSkel.action k Φ).F g :=
  rfl

/-- The equivariant object, in the form of `TensorCat.EquivariantObject`, with the object and
the structure isomorphisms of an object of the equivariantization. -/
noncomputable def toEquivariantObject (T : TensorAction k G C) (X : T.Equivariantization) :
    EquivariantObject (toGroupAction T).toCategoryGroupAction where
  obj := X.obj
  u := X.iso
  comm := X.iso_mul

/-- The objects of the equivariantization are the equivariant objects of `TensorCat` for the
underlying action: the two structures have the same data and the same law. -/
theorem bijective_toEquivariantObject (T : TensorAction k G C) :
    Function.Bijective (toEquivariantObject T) := by
  refine ⟨fun X Y h => ?_, fun Y => ⟨⟨Y.obj, Y.u, Y.comm⟩, rfl⟩⟩
  obtain ⟨X, u, hu⟩ := X
  obtain ⟨Y, v, hv⟩ := Y
  cases h
  rfl

/-- The morphisms of the equivariantization are the morphisms of equivariant objects of
`TensorCat`: the same morphisms of the underlying objects satisfy the two conditions. -/
theorem toEquivariantObject_hom (T : TensorAction k G C) (X Y : T.Equivariantization) :
    ∃ e : (X ⟶ Y) ≃ (toEquivariantObject T X ⟶ toEquivariantObject T Y),
      ∀ f : X ⟶ Y, (e f).hom = f.1 :=
  ⟨{ toFun := fun f => ⟨f.1, fun g => (f.2 g).symm⟩
     invFun := fun f => ⟨f.hom, fun g => (f.comm g).symm⟩
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl }, fun _ => rfl⟩

end Link

section Trivial

open Limits

variable (k : Type w) [Field k] (G : Type w') [Group G] (C : Type u) [Category.{v} C]
  [MonoidalCategory C] [Preadditive C] [Linear k C]

/-- The trivial action of `G` on `C`: every element acts by the identity functor, with the
identity isomorphisms between the composites. -/
def trivialAction : TensorAction k G C where
  action := (Functor.const (Discrete G)).obj (𝟙_ (LaxMonoidalFunctor C C))
  actionMonoidal := Functor.constUnitMonoidalB (Discrete G)
  isStrong _ := (LaxMonoidalFunctor.isStrong C).prop_unit
  isLinear _ := (LaxMonoidalFunctor.isLinear k C).prop_unit

variable [BraidedCategory C]

/-- The trivial action as a topological symmetry of a braided category. -/
def trivialSymmetry : TopologicalSymmetry k G C 1 where
  toTensorAction := trivialAction k G C
  braided g X Y := by
    change 𝟙 _ ≫ (β_ X Y).hom = (β_ X Y).hom ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
  toSkeleton_action _ := rfl

variable {k G C} [HasFiniteBiproducts C] [Finite G]

/-- A crossed braiding is *that of a braided category* when every element of the group acts by
the identity functor, as in `trivialAction`, and the crossed braiding of every homogeneous
object with every object is the braiding. -/
def IsOfBraided (E : GCrossedBraiding k G C) : Prop :=
  E.toTensorAction = trivialAction k G C ∧
    ∀ {g : G} {X : C} (hX : E.component g X) (Y : C), HEq (E.braiding hX Y) (β_ X Y)

/-- A braided category graded by a commutative group is crossed braided for the trivial
action, with its braiding as crossed braiding. -/
def crossedOfBraided (γ : Grading C G) (hG : ∀ g h : G, g * h = h * g) :
    GCrossedBraiding k G C where
  toGrading := γ
  toTensorAction := trivialAction k G C
  component_act {g h X} hX := by
    change γ.component (g * h * g⁻¹) X
    rwa [hG g h, mul_inv_cancel_right]
  braiding {_ X} _ Y := β_ X Y
  braiding_naturality_left _ _ f Y := BraidedCategory.braiding_naturality_left f Y
  braiding_naturality_right {_ X} _ _ _ f := BraidedCategory.braiding_naturality_right X f
  hexagon_right {_ X} _ Y Z := by
    change (β_ X (Y ⊗ Z)).hom = (α_ X Y Z).inv ≫ (β_ X Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫
      Y ◁ (β_ X Z).hom ≫ (α_ Y Z X).inv ≫ 𝟙 (Y ⊗ Z) ▷ X
    rw [id_whiskerRight, Category.comp_id, BraidedCategory.braiding_tensor_right_hom]
  hexagon_left {_ _ X Y} _ _ Z := by
    change (β_ (X ⊗ Y) Z).hom = (α_ X Y Z).hom ≫ X ◁ (β_ Y Z).hom ≫ (α_ X Z Y).inv ≫
      (β_ X Z).hom ▷ Y ≫ (α_ Z X Y).hom ≫ 𝟙 Z ▷ (X ⊗ Y)
    rw [id_whiskerRight, Category.comp_id, BraidedCategory.braiding_tensor_left_hom]
  braiding_act _ {_ X} _ Y := by
    change 𝟙 _ ≫ (β_ X Y).hom = (β_ X Y).hom ≫ (𝟙 Y ≫ 𝟙 Y ≫ 𝟙 Y) ▷ X ≫ 𝟙 _
    rw [Category.id_comp, Category.id_comp, Category.id_comp, id_whiskerRight,
      Category.comp_id, Category.comp_id]

/-- The crossed braiding of a braided category is that of a braided category. -/
theorem isOfBraided_crossedOfBraided (γ : Grading C G) (hG : ∀ g h : G, g * h = h * g) :
    IsOfBraided (crossedOfBraided (k := k) γ hG) :=
  ⟨rfl, fun _ _ => HEq.rfl⟩

/-- A braided category graded by a commutative group, with the unit object in degree `1`, is a
crossed extension of its component of degree `1` with the trivial symmetry. -/
def extensionOfBraided (γ : Grading C G) (hG : ∀ g h : G, g * h = h * g)
    [(γ.component 1).IsMonoidal] :
    GCrossedExtension k G C (γ.component 1).FullSubcategory
      (trivialSymmetry k G (γ.component 1).FullSubcategory) where
  toGCrossedBraiding := crossedOfBraided γ hG
  functor := (γ.component 1).ι
  fullyFaithful := (γ.component 1).fullyFaithfulι
  essImage_eq :=
    haveI := γ.isClosedUnderIsomorphisms 1
    ObjectProperty.essImage_ι_eq _
  braiding_functor X Y := by
    change 𝟙 _ ≫ (β_ X.obj Y.obj).hom = (β_ X.obj Y.obj).hom ≫ 𝟙 _ ▷ _ ≫ 𝟙 _
    rw [Category.id_comp, id_whiskerRight, Category.id_comp, Category.comp_id]
  actionIso g := Iso.refl _
  actionIso_isMonoidal g :=
    { unit := by
        change (_ ≫ _) ≫ 𝟙 _ = _ ≫ _
        rw [Category.comp_id]
        rfl
      tensor := fun X Y => by
        change (_ ≫ _) ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ _ ≫ _
        rw [Category.comp_id, id_tensorHom_id, Category.id_comp]
        rfl }
  actionIso_mul g h X := by
    change 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _
    rw [Category.id_comp, Category.id_comp]

variable (k) in
/-- A braided category that is not zero is a crossed extension of itself for the group with
one element: the grading and the action are trivial, the crossed braiding is the braiding and
the functor is the identity. -/
def selfExtension (X₀ : C) (h₀ : ¬ IsZero X₀) :
    GCrossedExtension k PUnit.{1} C C (trivialSymmetry k PUnit.{1} C) where
  toGCrossedBraiding := crossedOfBraided (Grading.punit X₀ h₀) fun _ _ => rfl
  functor := 𝟭 C
  fullyFaithful := Functor.FullyFaithful.id C
  essImage_eq := by
    ext X
    exact ⟨fun _ => trivial, fun _ => ⟨X, ⟨Iso.refl _⟩⟩⟩
  braiding_functor X Y := by
    change 𝟙 _ ≫ (β_ X Y).hom = (β_ X Y).hom ≫ 𝟙 _ ▷ _ ≫ 𝟙 _
    rw [Category.id_comp, id_whiskerRight, Category.id_comp, Category.comp_id]
  actionIso g := Iso.refl _
  actionIso_isMonoidal g :=
    { unit := by
        change (_ ≫ _) ≫ 𝟙 _ = _ ≫ _
        rw [Category.comp_id]
        rfl
      tensor := fun X Y => by
        change (_ ≫ _) ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ _ ≫ _
        rw [Category.comp_id, id_tensorHom_id, Category.id_comp]
        rfl }
  actionIso_mul g h X := by
    change 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _
    rw [Category.id_comp, Category.id_comp]

end Trivial


section CrossedProperties

open Limits

variable {k : Type w} [Field k] {G : Type w'} [Group G] [Finite G] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [Preadditive C] [Linear k C] [HasFiniteBiproducts C]

/-- In a crossed braiding the action conjugates the degrees exactly: `X` has degree `h` if
and only if its image under the functor of `g` has degree `g * h * g⁻¹`. -/
theorem gCrossedBraiding_component_act_iff (E : GCrossedBraiding k G C) (g h : G) (X : C) :
    E.component (g * h * g⁻¹) ((E.action.obj ⟨g⟩).obj X) ↔ E.component h X := by
  refine ⟨fun hX => ?_, E.component_act⟩
  have h1 := E.component_act (g := g⁻¹) hX
  rw [show g⁻¹ * (g * h * g⁻¹) * g⁻¹⁻¹ = h by group] at h1
  have := E.isClosedUnderIsomorphisms h
  exact (E.component h).prop_of_iso ((E.toTensorAction.equivalence g).unitIso.app X).symm h1

/-- In a crossed braiding the product of a homogeneous object of degree `g` with any object
is isomorphic to the product, in the other order, with the image of that object under the
functor of `g`. -/
theorem gCrossedBraiding_tensor_iso (E : GCrossedBraiding k G C) {g : G} {X : C}
    (hX : E.component g X) (Y : C) : Nonempty (X ⊗ Y ≅ (E.action.obj ⟨g⟩).obj Y ⊗ X) :=
  ⟨E.braiding hX Y⟩

universe v₂ u₂

variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [Preadditive D] [Linear k D]
  [BraidedCategory D] {cls : G →* LinearBraidedTensorAut k D} {ρ : TopologicalSymmetry k G D cls}

attribute [local instance] GCrossedExtension.monoidal

/-- The functor of a crossed extension takes its values in the component of degree `1`. -/
theorem gCrossedExtension_functor_obj_mem (E : GCrossedExtension k G C D ρ) (X : D) :
    E.component 1 (E.functor.obj X) :=
  E.essImage_eq ▸ E.functor.obj_mem_essImage X

/-- Every object of degree `1` of a crossed extension is isomorphic to a value of its
functor. -/
theorem gCrossedExtension_exists_iso (E : GCrossedExtension k G C D ρ) {X : C}
    (hX : E.component 1 X) : ∃ Y : D, Nonempty (E.functor.obj Y ≅ X) := by
  rw [← E.essImage_eq] at hX
  exact hX

/-- On the values of the functor of a crossed extension, the action is the symmetry. -/
theorem gCrossedExtension_action_obj_iso (E : GCrossedExtension k G C D ρ) (g : G) (X : D) :
    Nonempty ((E.action.obj ⟨g⟩).obj (E.functor.obj X) ≅
      E.functor.obj ((ρ.action.obj ⟨g⟩).obj X)) :=
  ⟨(E.actionIso g).app X⟩

/-- The functor of a crossed extension carries the double braiding of two objects to the
double crossed braiding of their images. -/
theorem gCrossedExtension_map_monodromy (E : GCrossedExtension k G C D ρ) (X Y : D) :
    μ E.functor X Y ≫ E.functor.map ((β_ X Y).hom ≫ (β_ Y X).hom) =
      (E.braiding (gCrossedExtension_functor_obj_mem E X) (E.functor.obj Y)).hom ≫
        (η E.action).hom.app (E.functor.obj Y) ▷ E.functor.obj X ≫
          (E.braiding (gCrossedExtension_functor_obj_mem E Y) (E.functor.obj X)).hom ≫
            (η E.action).hom.app (E.functor.obj X) ▷ E.functor.obj Y ≫ μ E.functor X Y := by
  rw [Functor.map_comp, ← Category.assoc, E.braiding_functor X Y, Category.assoc,
    Category.assoc, E.braiding_functor Y X]

end CrossedProperties


section CrossedExamples

open Limits

open ToricRep

/-- The toric code graded by the charge, with the trivial action of the group of two signs
and its braiding as crossed braiding. -/
noncomputable def toricCrossed : GCrossedBraiding ℂ ℤˣ ToricRep :=
  crossedOfBraided chargeGrading mul_comm

/-- The toric code graded by the charge is crossed braided for the trivial action of the
group of two signs, with its braiding. -/
theorem exists_gCrossedBraiding_toric_charge :
    ∃ E : GCrossedBraiding ℂ ℤˣ ToricRep, E.toGrading = chargeGrading ∧ IsOfBraided E :=
  ⟨toricCrossed, rfl, isOfBraided_crossedOfBraided _ _⟩

/-- The crossed braiding of the electric line, of degree `-1`, with the magnetic line is the
negative of the exchange of the two factors. -/
theorem toricCrossed_braiding_e_m :
    (toricCrossed.braiding chargeComponent_e m).hom = -(swap e m).hom :=
  braiding_e_m

/-- The crossed braiding of the magnetic line, of degree `1`, with the electric line is the
exchange of the two factors. -/
theorem toricCrossed_braiding_m_e :
    (toricCrossed.braiding chargeComponent_m e).hom = (swap m e).hom :=
  braiding_m_e

/-- The toric code is crossed braided for the group with one element, with its braiding:
a braided category is a crossed braided category with one degree. -/
theorem exists_gCrossedBraiding_toric_punit :
    ∃ E : GCrossedBraiding ℂ PUnit.{1} ToricRep,
      E.toGrading = Grading.punit (𝟙_ ToricRep) not_isZero_unit ∧ IsOfBraided E :=
  ⟨crossedOfBraided _ fun _ _ => rfl, rfl, isOfBraided_crossedOfBraided _ _⟩

attribute [local instance] Rep.hasFiniteBiproducts_rep in
/-- The rational representations of the group of two signs, graded by the two lines, are
crossed braided for the trivial action, with their braiding. -/
theorem exists_gCrossedBraiding_line :
    ∃ E : GCrossedBraiding ℚ ℤˣ (Rep.{0} ℚ ℤˣ), E.toGrading = Rep.lineGrading ∧ IsOfBraided E :=
  ⟨crossedOfBraided _ mul_comm, rfl, isOfBraided_crossedOfBraided _ _⟩

/-- The negative of the braiding of the toric code is not a crossed braiding for the trivial
action of the group with one element: the first hexagon law fails. -/
theorem not_exists_gCrossedBraiding_neg :
    ¬ ∃ E : GCrossedBraiding ℂ PUnit.{1} ToricRep,
      E.toTensorAction = trivialAction ℂ PUnit.{1} ToricRep ∧
        ∀ {g : PUnit.{1}} {X : ToricRep} (hX : E.component g X) (Y : ToricRep),
          HEq (E.braiding hX Y).hom (-(β_ X Y).hom) := by
  rintro ⟨⟨γ, T, ca, br, nl, nr, hr, hl, ba⟩, hT, hbr⟩
  dsimp only at hT hbr
  subst hT
  obtain ⟨X, hX, hX0⟩ := γ.exists_not_isZero PUnit.unit
  have hb : ∀ Y : ToricRep, (br hX Y).hom = -(β_ X Y).hom := fun Y => eq_of_heq (hbr hX Y)
  have h := hr hX (𝟙_ ToricRep) (𝟙_ ToricRep)
  rw [hb, hb] at h
  have h1 : -(β_ X (𝟙_ ToricRep ⊗ 𝟙_ ToricRep)).hom =
      (α_ X (𝟙_ ToricRep) (𝟙_ ToricRep)).inv ≫ (-(β_ X (𝟙_ ToricRep)).hom) ▷ 𝟙_ ToricRep ≫
        (α_ (𝟙_ ToricRep) X (𝟙_ ToricRep)).hom ≫ 𝟙_ ToricRep ◁ (-(β_ X (𝟙_ ToricRep)).hom) ≫
          (α_ (𝟙_ ToricRep) (𝟙_ ToricRep) X).inv ≫ 𝟙 (𝟙_ ToricRep ⊗ 𝟙_ ToricRep) ▷ X := h
  have hl : 𝟙_ ToricRep ◁ (-(β_ X (𝟙_ ToricRep)).hom) =
      -(𝟙_ ToricRep ◁ (β_ X (𝟙_ ToricRep)).hom) :=
    (tensorLeft (𝟙_ ToricRep)).map_neg
  have hw : (-(β_ X (𝟙_ ToricRep)).hom) ▷ 𝟙_ ToricRep =
      -((β_ X (𝟙_ ToricRep)).hom ▷ 𝟙_ ToricRep) :=
    (tensorRight (𝟙_ ToricRep)).map_neg
  rw [hl, hw, id_whiskerRight, Category.comp_id] at h1
  simp only [Preadditive.neg_comp, Preadditive.comp_neg, neg_neg] at h1
  rw [← BraidedCategory.braiding_tensor_right_hom] at h1
  have h2 : (β_ X (𝟙_ ToricRep ⊗ 𝟙_ ToricRep)).hom = 0 := by
    have h3 : (2 : ℂ) • (β_ X (𝟙_ ToricRep ⊗ 𝟙_ ToricRep)).hom = 0 := by
      rw [two_smul]
      nth_rewrite 1 [← h1]
      exact neg_add_cancel _
    exact (smul_eq_zero.1 h3).resolve_left two_ne_zero
  have h4 : 𝟙 (X ⊗ (𝟙_ ToricRep ⊗ 𝟙_ ToricRep)) = 0 := by
    rw [← (β_ X (𝟙_ ToricRep ⊗ 𝟙_ ToricRep)).hom_inv_id, h2, zero_comp]
  exact hX0 (((IsZero.iff_id_eq_zero _).2 h4).of_iso
    ((ρ_ X).symm ≪≫ whiskerLeftIso X (λ_ (𝟙_ ToricRep)).symm))

attribute [local instance] GCrossedExtension.monoidal

/-- The toric code is a crossed extension of itself for the group with one element: the
crossed braiding is its braiding and the functor is, as a monoidal functor, the identity. -/
theorem exists_gCrossedExtension_toric_punit :
    ∃ E : GCrossedExtension ℂ PUnit.{1} ToricRep ToricRep (trivialSymmetry ℂ PUnit.{1} ToricRep),
      IsOfBraided E.toGCrossedBraiding ∧
        ∃ i : E.functor ≅ 𝟭 ToricRep, NatTrans.IsMonoidal i.hom :=
  ⟨selfExtension ℂ (𝟙_ ToricRep) not_isZero_unit,
    isOfBraided_crossedOfBraided _ fun _ _ => rfl, Iso.refl _,
    inferInstanceAs (NatTrans.IsMonoidal (𝟙 (𝟭 ToricRep)))⟩

/-- The toric code graded by the charge is a crossed extension of its full subcategory of
objects of charge `1`, with the trivial symmetry, along the inclusion. -/
theorem exists_gCrossedExtension_toric_charge :
    ∃ E : GCrossedExtension ℂ ℤˣ ToricRep (chargeGrading.component 1).FullSubcategory
        (trivialSymmetry ℂ ℤˣ (chargeGrading.component 1).FullSubcategory),
      E.toGrading = chargeGrading ∧ IsOfBraided E.toGCrossedBraiding ∧
        E.functor = (chargeGrading.component 1).ι :=
  ⟨extensionOfBraided chargeGrading mul_comm, rfl, isOfBraided_crossedOfBraided _ mul_comm, rfl⟩

attribute [local instance] Rep.hasFiniteBiproducts_rep in
/-- The rational representations of the group of two signs, graded by the two lines, are a
crossed extension of the full subcategory of trivial representations, with the trivial
symmetry, along the inclusion. -/
theorem exists_gCrossedExtension_line :
    ∃ E : GCrossedExtension ℚ ℤˣ (Rep.{0} ℚ ℤˣ) (Rep.lineGrading.component 1).FullSubcategory
        (trivialSymmetry ℚ ℤˣ (Rep.lineGrading.component 1).FullSubcategory),
      E.toGrading = Rep.lineGrading ∧ IsOfBraided E.toGCrossedBraiding ∧
        E.functor = (Rep.lineGrading.component 1).ι :=
  ⟨extensionOfBraided Rep.lineGrading mul_comm, rfl, isOfBraided_crossedOfBraided _ mul_comm,
    rfl⟩

attribute [local instance] Rep.hasFiniteBiproducts_rep in
/-- In a crossed extension whose grading is that of the rational representations of the group
of two signs by the two lines, the values of the functor are trivial representations. -/
theorem gCrossedExtension_line_functor_obj {D : Type u} [Category.{v} D] [MonoidalCategory D]
    [Preadditive D] [Linear ℚ D] [BraidedCategory D] {cls : ℤˣ →* LinearBraidedTensorAut ℚ D}
    {ρ : TopologicalSymmetry ℚ ℤˣ D cls}
    (E : GCrossedExtension ℚ ℤˣ (Rep.{0} ℚ ℤˣ) D ρ) (hγ : E.toGrading = Rep.lineGrading)
    (Y : D) (s : ℤˣ) (x : (E.functor.obj Y).V) : (E.functor.obj Y).ρ s x = x := by
  have h : E.toGrading.component 1 (E.functor.obj Y) := gCrossedExtension_functor_obj_mem E Y
  rw [hγ] at h
  exact (Rep.lineGrading_component_one_iff _).1 h s x

/-- With its grading by the charge, the toric code is not a crossed extension of itself along
a functor isomorphic to the identity: the electric line does not have degree `1`. -/
theorem not_exists_gCrossedExtension_toric_charge_self :
    ¬ ∃ E : GCrossedExtension ℂ ℤˣ ToricRep ToricRep (trivialSymmetry ℂ ℤˣ ToricRep),
      E.toGrading = chargeGrading ∧ Nonempty (E.functor ≅ 𝟭 ToricRep) := by
  rintro ⟨E, hγ, ⟨i⟩⟩
  have h1 : E.toGrading.component 1 (E.functor.obj e) :=
    gCrossedExtension_functor_obj_mem E e
  rw [hγ] at h1
  exact not_chargeComponent_one_e ((chargeGrading.component 1).prop_of_iso (i.app e) h1)

end CrossedExamples

section Conjugation

open Limits groupCohomology

/-- The action of a group `G` on the vector spaces graded by `G` by conjugation of the degrees:
the functor of `g` sends a basis vector of degree `h` to one of degree `g * h * g⁻¹`. -/
def conjugationAction (k : Type w) [Field k] (G : Type w') [Group G] :
    TensorAction k G (VecG k (1 : mulCocycles₃ G kˣ)) where
  action := VecG.conjDiscrete k G
  isStrong g := VecG.isStrong_conjLax g
  isLinear g := VecG.isLinear_conjLax g

/-- The functor of `g` in the conjugation action sends the line of degree `h` to the line of
degree `g * h * g⁻¹`. -/
theorem conjugationAction_obj_single (k : Type w) [Field k] (G : Type w') [Group G] (g h : G) :
    ((conjugationAction k G).action.obj ⟨g⟩).obj (VecG.single k (1 : mulCocycles₃ G kˣ) h) =
      VecG.single k (1 : mulCocycles₃ G kˣ) (g * h * g⁻¹) :=
  rfl

/-- The conjugation action of the group of permutations of three letters is not trivial: the
functor of the transposition of `0` and `1` sends the line of the transposition of `1` and `2`
to an object that is not isomorphic to it. -/
theorem conjugationAction_perm_not_iso :
    ¬ Nonempty (((conjugationAction ℚ (Equiv.Perm (Fin 3))).action.obj ⟨Equiv.swap 0 1⟩).obj
        (VecG.single ℚ (1 : mulCocycles₃ (Equiv.Perm (Fin 3)) ℚˣ) (Equiv.swap 1 2)) ≅
      VecG.single ℚ (1 : mulCocycles₃ (Equiv.Perm (Fin 3)) ℚˣ) (Equiv.swap 1 2)) := by
  rintro ⟨e⟩
  obtain ⟨i, hi⟩ := VecG.exists_deg_eq_of_iso e PUnit.unit
  have h : (Equiv.swap 0 1 * Equiv.swap 1 2 * (Equiv.swap 0 1)⁻¹ : Equiv.Perm (Fin 3)) =
      Equiv.swap 1 2 := hi
  revert h
  decide

/-- The vector spaces graded by a finite group `G` as a crossed braided category: the grading
by the degree, the action by conjugation of the degrees, and the exchange of the two factors
as crossed braiding. -/
noncomputable def vecGCrossed (k : Type w) [Field k] (G : Type w') [Group G] [Finite G] :
    GCrossedBraiding k G (VecG k (1 : mulCocycles₃ G kˣ)) where
  toGrading := VecG.degreeGrading k 1
  toTensorAction := conjugationAction k G
  component_act := fun {g _ _} hX => VecG.deg_conjObj_eq g hX
  braiding := fun {g X} hX Y => VecG.crossedIso g X hX Y
  braiding_naturality_left := fun {g _ _} hX hX' f Y =>
    VecG.crossedIso_naturality_left g hX hX' f Y
  braiding_naturality_right := fun {g X} hX {_ _} f => VecG.crossedIso_naturality_right g X hX f
  hexagon_right := fun {g X} hX Y Z => VecG.crossedIso_hexagon_right g X hX Y Z
  hexagon_left := fun {g h X Y} hX hY Z => VecG.crossedIso_hexagon_left g h X Y hX hY Z
  braiding_act := fun a {g X} hX Y => VecG.crossedIso_act a g X hX Y

variable (k : Type w) [Field k] (G : Type w') [Group G] [Finite G]

/-- An object of the crossed braided category of graded vector spaces has degree `g` when all
its basis vectors have degree `g`. -/
theorem vecGCrossed_component_iff (g : G) (X : VecG k (1 : mulCocycles₃ G kˣ)) :
    (vecGCrossed k G).component g X ↔ ∀ i, X.deg i = g :=
  Iff.rfl

/-- In the crossed braided category of graded vector spaces the functor of `g` sends the line
of degree `h` to the line of degree `g * h * g⁻¹`. -/
theorem vecGCrossed_action_obj_single (g h : G) :
    ((vecGCrossed k G).action.obj ⟨g⟩).obj (VecG.single k (1 : mulCocycles₃ G kˣ) h) =
      VecG.single k (1 : mulCocycles₃ G kˣ) (g * h * g⁻¹) :=
  rfl

/-- The crossed braiding of the lines of degrees `g` and `h` is the scalar `1`, from the line
of degree `g * h` to the product of the lines of degrees `g * h * g⁻¹` and `g`. -/
theorem vecGCrossed_mat_braiding_single (g h : G) :
    VecG.mat ((vecGCrossed k G).braiding (g := g)
      (X := VecG.single k (1 : mulCocycles₃ G kˣ) g) (fun _ => rfl)
        (VecG.single k (1 : mulCocycles₃ G kˣ) h)).hom (PUnit.unit, PUnit.unit)
          (PUnit.unit, PUnit.unit) = 1 := by
  change VecG.mat (VecG.crossedIso g (VecG.single k (1 : mulCocycles₃ G kˣ) g) (fun _ => rfl)
    (VecG.single k (1 : mulCocycles₃ G kˣ) h)).hom (PUnit.unit, PUnit.unit)
      (PUnit.unit, PUnit.unit) = 1
  rw [VecG.crossedIso_hom, VecG.mat_mono_apply]
  exact if_pos rfl

/-- In every crossed braiding on the graded vector spaces whose components are given by the
degree, the functor of `g` sends the line of degree `h` to an object all of whose basis vectors
have degree `g * h * g⁻¹`: the action conjugates the degrees. -/
theorem gCrossedBraiding_vecG_action_deg (E : GCrossedBraiding k G (VecG k (1 : mulCocycles₃ G kˣ)))
    (hE : ∀ g X, E.component g X ↔ ∀ i, X.deg i = g) (g h : G)
    (i : ((E.action.obj ⟨g⟩).obj (VecG.single k (1 : mulCocycles₃ G kˣ) h)).ι) :
    ((E.action.obj ⟨g⟩).obj (VecG.single k (1 : mulCocycles₃ G kˣ) h)).deg i = g * h * g⁻¹ :=
  (hE _ _).1 (E.component_act (g := g) ((hE h _).2 fun _ => rfl)) i

/-- With the trivial action there is no crossed braiding on the vector spaces graded by a
group that is not commutative, for the grading by the degree: the lines of two elements that do
not commute have products of different degrees in the two orders. -/
theorem not_exists_gCrossedBraiding_vecG_trivialAction (a b : G) (hab : a * b ≠ b * a) :
    ¬ ∃ E : GCrossedBraiding k G (VecG k (1 : mulCocycles₃ G kˣ)),
      (∀ g X, E.component g X ↔ ∀ i, X.deg i = g) ∧
        E.toTensorAction = trivialAction k G (VecG k (1 : mulCocycles₃ G kˣ)) := by
  rintro ⟨⟨γ, T, ca, br, nl, nr, hr, hl, ba⟩, hγ, hT⟩
  dsimp only at hγ hT
  subst hT
  have hX : γ.component a (VecG.single k (1 : mulCocycles₃ G kˣ) a) := (hγ a _).2 fun _ => rfl
  have e : VecG.single k (1 : mulCocycles₃ G kˣ) a ⊗ VecG.single k (1 : mulCocycles₃ G kˣ) b ≅
      VecG.single k (1 : mulCocycles₃ G kˣ) b ⊗ VecG.single k (1 : mulCocycles₃ G kˣ) a :=
    br hX (VecG.single k (1 : mulCocycles₃ G kˣ) b)
  obtain ⟨i, hi⟩ := VecG.exists_deg_eq_of_iso e (PUnit.unit, PUnit.unit)
  exact hab hi

/-- For the group of permutations of three letters, the vector spaces graded by the group are
crossed braided, with the grading by the degree and an action that sends the line of degree
`h` to the line of degree `g * h * g⁻¹`: the group is not commutative and the action is not
trivial. -/
theorem exists_gCrossedBraiding_vecG_perm :
    ∃ E : GCrossedBraiding ℚ (Equiv.Perm (Fin 3))
        (VecG ℚ (1 : mulCocycles₃ (Equiv.Perm (Fin 3)) ℚˣ)),
      (∀ g X, E.component g X ↔ ∀ i, X.deg i = g) ∧
        ∀ g h, Nonempty ((E.action.obj ⟨g⟩).obj (VecG.single ℚ 1 h) ≅
          VecG.single ℚ 1 (g * h * g⁻¹)) :=
  ⟨vecGCrossed ℚ (Equiv.Perm (Fin 3)), fun _ _ => Iff.rfl, fun _ _ => ⟨Iso.refl _⟩⟩

/-- In the crossed braided category of the vector spaces graded by the permutations of three
letters, the functor of the transposition of `0` and `1` moves the line of the transposition of
`1` and `2` out of its degree. -/
theorem vecGCrossed_perm_not_component :
    ¬ (vecGCrossed ℚ (Equiv.Perm (Fin 3))).component (Equiv.swap 1 2)
      (((vecGCrossed ℚ (Equiv.Perm (Fin 3))).action.obj ⟨Equiv.swap 0 1⟩).obj
        (VecG.single ℚ 1 (Equiv.swap 1 2))) := by
  intro h
  have h1 : (Equiv.swap 0 1 * Equiv.swap 1 2 * (Equiv.swap 0 1)⁻¹ : Equiv.Perm (Fin 3)) =
      Equiv.swap 1 2 := h PUnit.unit
  revert h1
  decide

end Conjugation

section ConjugationExtension

open Limits groupCohomology

attribute [local instance] GCrossedExtension.monoidal

/-- The vector spaces graded by a finite group `G`, with the conjugation action and the
exchange of the factors, as a crossed extension of the vector spaces: these sit in degree `1`,
where every element of the group acts by a functor isomorphic to the identity, through the
identity matrices. -/
noncomputable def vecGExtension (k : Type w) [Field k] (G : Type w') [Group G] [Finite G] :
    GCrossedExtension k G (VecG k (1 : mulCocycles₃ G kˣ))
      (VecG k (mulAbelianCocycles₃.toCocycle (1 : mulAbelianCocycles₃ PUnit.{1} kˣ)))
      (trivialSymmetry k G
        (VecG k (mulAbelianCocycles₃.toCocycle (1 : mulAbelianCocycles₃ PUnit.{1} kˣ)))) where
  toGCrossedBraiding := vecGCrossed k G
  functor := VecG.pushforward (VecG.unitCocycleHom k G)
  fullyFaithful :=
    haveI := VecG.pushforward_full (VecG.unitCocycleHom k G) (VecG.unitCocycleHom_injective k G)
    Functor.FullyFaithful.ofFullyFaithful _
  essImage_eq := by
    ext X
    rw [VecG.essImage_pushforward_iff]
    refine ⟨fun h => (vecGCrossed_component_iff k G 1 X).2 fun i => ?_,
      fun h i => ⟨PUnit.unit, ((vecGCrossed_component_iff k G 1 X).1 h i).symm⟩⟩
    obtain ⟨a, ha⟩ := h i
    exact ha.symm
  braiding_functor X Y := VecG.crossedIso_unit X Y
  actionIso g := NatIso.ofComponents (fun X => VecG.conjUnitApp g X)
    (fun f => VecG.conjUnitApp_naturality g f)
  actionIso_isMonoidal g :=
    { unit := by
        change ((VecG.pushε (VecG.conjCocycleHom k G g)).hom ≫
            VecG.conjMap g (VecG.pushε (VecG.unitCocycleHom k G)).hom) ≫
              (VecG.conjUnitApp g _).hom =
          (VecG.pushε (VecG.unitCocycleHom k G)).hom ≫ 𝟙 _
        rw [Category.assoc, VecG.conjUnitApp_unit, Category.comp_id]
      tensor := fun X Y => by
        change ((VecG.pushμ (VecG.conjCocycleHom k G g) _ _).hom ≫
            VecG.conjMap g (VecG.pushμ (VecG.unitCocycleHom k G) X Y).hom) ≫
              (VecG.conjUnitApp g (X ⊗ Y)).hom =
          ((VecG.conjUnitApp g X).hom ⊗ₘ (VecG.conjUnitApp g Y).hom) ≫
            (VecG.pushμ (VecG.unitCocycleHom k G) X Y).hom ≫ 𝟙 _
        rw [Category.assoc, VecG.conjUnitApp_tensor, Category.comp_id] }
  actionIso_mul g h X := by
    change VecG.conjMap g (VecG.conjUnitApp h X).hom ≫ (VecG.conjUnitApp g X).hom ≫ 𝟙 _ =
      (VecG.conjCompApp g h (VecG.unitObj X)).hom ≫ (VecG.conjUnitApp (g * h) X).hom
    rw [Category.comp_id, VecG.conjUnitApp_mul]

variable (k : Type w) [Field k] (G : Type w') [Group G] [Finite G]

/-- The crossed braiding of the crossed extension of the vector spaces is that of the
conjugation action, which is not trivial when the group is not commutative. -/
theorem vecGExtension_toGCrossedBraiding :
    (vecGExtension k G).toGCrossedBraiding = vecGCrossed k G :=
  rfl

/-- The functor of the crossed extension of the vector spaces puts every basis vector in
degree `1`. -/
theorem vecGExtension_functor_obj_deg
    (X : VecG k (mulAbelianCocycles₃.toCocycle (1 : mulAbelianCocycles₃ PUnit.{1} kˣ)))
    (i : ((vecGExtension k G).functor.obj X).ι) :
    ((vecGExtension k G).functor.obj X).deg i = 1 :=
  rfl

/-- The functor of the crossed extension of the vector spaces keeps the matrix of a linear
map. -/
theorem vecGExtension_mat_functor_map
    {X Y : VecG k (mulAbelianCocycles₃.toCocycle (1 : mulAbelianCocycles₃ PUnit.{1} kˣ))}
    (f : X ⟶ Y) (i : X.ι) (j : Y.ι) :
    VecG.mat ((vecGExtension k G).functor.map f) i j = VecG.mat f i j :=
  rfl

/-- The isomorphism between the restricted conjugation by `g` and the identity, in the crossed
extension of the vector spaces, has the identity matrix at every vector space. -/
theorem vecGExtension_mat_actionIso (g : G)
    (X : VecG k (mulAbelianCocycles₃.toCocycle (1 : mulAbelianCocycles₃ PUnit.{1} kˣ)))
    (i j : X.ι) :
    VecG.mat (((vecGExtension k G).actionIso g).hom.app X) i j = if i = j then 1 else 0 :=
  VecG.mat_conjUnitApp_hom g X i j

/-- In the crossed extension of the vector spaces the isomorphism between the restricted
conjugation by `g` and the identity is the only monoidal one: a monoidal natural isomorphism
between the two functors is the identity on the unit object, hence has identity matrices. -/
theorem vecGExtension_actionIso_unique (g : G)
    (τ : (vecGExtension k G).functor ⋙ ((vecGExtension k G).action.obj ⟨g⟩).toFunctor ≅
      ((trivialSymmetry k G
        (VecG k (mulAbelianCocycles₃.toCocycle
          (1 : mulAbelianCocycles₃ PUnit.{1} kˣ)))).action.obj ⟨g⟩).toFunctor ⋙
        (vecGExtension k G).functor)
    (hτ : NatTrans.IsMonoidal τ.hom) : τ = (vecGExtension k G).actionIso g := by
  have h1 : ((VecG.pushε (VecG.conjCocycleHom k G g)).hom ≫
      VecG.conjMap g (VecG.pushε (VecG.unitCocycleHom k G)).hom) ≫ τ.hom.app (𝟙_ _) =
        (VecG.pushε (VecG.unitCocycleHom k G)).hom ≫ 𝟙 _ :=
    hτ.unit
  ext X
  exact VecG.eq_conjUnitApp_of_naturality g (fun X => τ.hom.app X)
    (fun f => τ.hom.naturality f)
    ((Category.assoc _ _ _).symm.trans (h1.trans (Category.comp_id _))) X

/-- In every crossed extension whose category is that of the vector spaces graded by `G`, with
the grading by the degree, the values of the functor have all their basis vectors in degree
`1`. -/
theorem gCrossedExtension_vecG_functor_obj_deg {D : Type u} [Category.{v} D] [MonoidalCategory D]
    [Preadditive D] [Linear k D] [BraidedCategory D] {cls : G →* LinearBraidedTensorAut k D} {ρ : TopologicalSymmetry k G D cls}
    (E : GCrossedExtension k G (VecG k (1 : mulCocycles₃ G kˣ)) D ρ)
    (hE : ∀ g X, E.component g X ↔ ∀ i, X.deg i = g) (Y : D) (i : (E.functor.obj Y).ι) :
    (E.functor.obj Y).deg i = 1 :=
  (hE 1 _).1 (gCrossedExtension_functor_obj_mem E Y) i

/-- For the group of permutations of three letters, the vector spaces graded by the group are a
crossed extension of the vector spaces, with the grading by the degree and an action that
sends the line of degree `h` to the line of degree `g * h * g⁻¹`: the action of a crossed
extension need not be trivial. -/
theorem exists_gCrossedExtension_vecG_perm :
    ∃ E : GCrossedExtension ℚ (Equiv.Perm (Fin 3))
        (VecG ℚ (1 : mulCocycles₃ (Equiv.Perm (Fin 3)) ℚˣ))
        (VecG ℚ (mulAbelianCocycles₃.toCocycle (1 : mulAbelianCocycles₃ PUnit.{1} ℚˣ)))
        (trivialSymmetry ℚ (Equiv.Perm (Fin 3))
          (VecG ℚ (mulAbelianCocycles₃.toCocycle (1 : mulAbelianCocycles₃ PUnit.{1} ℚˣ)))),
      (∀ g X, E.component g X ↔ ∀ i, X.deg i = g) ∧
        (∀ g h, Nonempty ((E.action.obj ⟨g⟩).obj (VecG.single ℚ 1 h) ≅
          VecG.single ℚ 1 (g * h * g⁻¹))) ∧
          ∀ (X : VecG ℚ (mulAbelianCocycles₃.toCocycle (1 : mulAbelianCocycles₃ PUnit.{1} ℚˣ)))
            (i : (E.functor.obj X).ι), (E.functor.obj X).deg i = 1 :=
  ⟨vecGExtension ℚ (Equiv.Perm (Fin 3)), fun _ _ => Iff.rfl, fun _ _ => ⟨Iso.refl _⟩,
    fun _ _ => rfl⟩

end ConjugationExtension

section ExtensionSymmetry

open Limits

variable {k : Type w} [Field k] {G : Type w'} [Group G] [Finite G] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [Preadditive C] [Linear k C] [HasFiniteBiproducts C]

universe v₂ u₂

variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [Preadditive D] [Linear k D]
  [BraidedCategory D] {cls : G →* LinearBraidedTensorAut k D} {ρ : TopologicalSymmetry k G D cls}

attribute [local instance] GCrossedExtension.monoidal

/-- In a crossed extension, if the component of degree `g` contains an object `X` with an
inverse on the right, then the symmetry of `g` fixes every object up to isomorphism: the image
of `Y` commutes with `X` through the crossed braiding of the component of degree `1`, and
moving `X` across it applies the action of `g`. -/
theorem gCrossedExtension_symmetry_obj_iso (E : GCrossedExtension k G C D ρ) {g : G} {X X' : C}
    (hX : E.component g X) (hXX' : Nonempty (X ⊗ X' ≅ 𝟙_ C)) (Y : D) :
    Nonempty ((ρ.action.obj ⟨g⟩).obj Y ≅ Y) := by
  obtain ⟨i⟩ := hXX'
  obtain ⟨u⟩ := tensorAction_one_iso E.toTensorAction
  have e2 : X ⊗ E.functor.obj Y ≅ (E.action.obj ⟨g⟩).obj (E.functor.obj Y) ⊗ X :=
    E.braiding hX (E.functor.obj Y)
  have e3 : E.functor.obj Y ⊗ X ≅ X ⊗ E.functor.obj Y :=
    E.braiding (gCrossedExtension_functor_obj_mem E Y) X ≪≫
      whiskerRightIso (u.app X) (E.functor.obj Y)
  have e : (E.action.obj ⟨g⟩).obj (E.functor.obj Y) ≅ E.functor.obj Y :=
    (ρ_ _).symm ≪≫ whiskerLeftIso _ i.symm ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso e2.symm X' ≪≫ whiskerRightIso e3.symm X' ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ i ≪≫ ρ_ _
  exact ⟨E.fullyFaithful.preimageIso (((E.actionIso g).app Y).symm ≪≫ e)⟩

/-- The inversion of the cyclic group of order three, as a topological symmetry of its
skeletal pointed category, is not the symmetry of a crossed extension in which the component
of the inversion contains an object with an inverse: the inversion moves a simple object. -/
theorem not_exists_gCrossedExtension_inversion {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [Preadditive C] [Linear ℚ C] [HasFiniteBiproducts C] :
    letI := braidedOfBichar (k := ℚ) (A := Multiplicative (ZMod 3)) (fun _ _ => 1)
      (fun _ _ _ => (one_mul 1).symm) (fun _ _ _ => (one_mul 1).symm)
    ¬ ∃ (E : GCrossedExtension ℚ (MulAut (Multiplicative (ZMod 3))) C
        (PointedSkel ℚ (Multiplicative (ZMod 3)))
        (relabelSymmetry (MonoidHom.id _) _ _ _ fun _ _ _ => rfl)) (X X' : C),
      E.component (MulEquiv.inv _) X ∧ Nonempty (X ⊗ X' ≅ 𝟙_ C) := by
  let _ := braidedOfBichar (k := ℚ) (A := Multiplicative (ZMod 3)) (fun _ _ => 1)
    (fun _ _ _ => (one_mul 1).symm) (fun _ _ _ => (one_mul 1).symm)
  rintro ⟨E, X, X', hX, hXX'⟩
  obtain ⟨e⟩ := gCrossedExtension_symmetry_obj_iso E hX hXX' ⟨Multiplicative.ofAdd 1⟩
  have h := as_eq_of_iso e
  revert h
  decide

end ExtensionSymmetry

section EquivariantBraiding

open Limits

attribute [local instance] Fintype.ofFinite

variable {k : Type w} [Field k] {G : Type w'} [Group G] [Finite G] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [Preadditive C] [Linear k C] [HasFiniteBiproducts C]
  [MonoidalPreadditive C]

/-- On a homogeneous object `X` of degree `g`, the braiding of the equivariantization with an
equivariant object `(Y, v)` is the crossed braiding followed by `v_g`: no choice of a
decomposition of `X` enters. -/
theorem equivariantBraiding_of_mem (E : GCrossedBraiding k G C) {g : G} {X : C}
    (hX : E.component g X) (Y : E.toTensorAction.Equivariantization) :
    E.equivariantBraiding X Y = (E.braiding hX Y.obj).hom ≫ (Y.iso g).hom ▷ X := by
  have hmem : ∀ h, E.component h (E.part X h) := fun h =>
    (E.exists_iso_biproduct X).choose_spec.1 h
  have hsum : ∑ h, E.proj X h ≫ E.incl X h = 𝟙 X := by
    have ht := IsBilimit.total (biproduct.isBilimit (E.part X))
    calc ∑ h, E.proj X h ≫ E.incl X h = (E.isoBiproduct X).hom ≫
          (∑ h, biproduct.π (E.part X) h ≫ biproduct.ι _ h) ≫ (E.isoBiproduct X).inv := by
          simp only [Grading.proj, Grading.incl, Preadditive.comp_sum, Preadditive.sum_comp,
            Category.assoc]
      _ = 𝟙 X := by rw [ht, Category.id_comp, Iso.hom_inv_id]
  have hzero : ∀ h, h ≠ g → E.proj X h = 0 := fun h hne =>
    E.hom_eq_zero (Ne.symm hne) hX (hmem h) _
  have hone : E.proj X g ≫ E.incl X g = 𝟙 X := by
    rw [← hsum]
    exact (Finset.sum_eq_single (f := fun h => E.proj X h ≫ E.incl X h) g
      (fun h _ hne => by rw [hzero h hne, zero_comp])
      fun hg => absurd (Finset.mem_univ g) hg).symm
  unfold GCrossedBraiding.equivariantBraiding
  rw [Finset.sum_eq_single g (fun h _ hne => by
    rw [hzero h hne, MonoidalPreadditive.zero_whiskerRight, zero_comp])
    fun hg => absurd (Finset.mem_univ g) hg]
  unfold GCrossedBraiding.equivariantBraidingOfMem
  rw [Category.assoc, reassoc_of% (E.braiding_naturality_left hX (hmem g) (E.proj X g) Y.obj),
    whisker_exchange_assoc, ← whiskerLeft_comp, hone, whiskerLeft_id, Category.comp_id]

/-- The braiding of the equivariantization of a crossed braided category is, on the
underlying objects, `equivariantBraiding`. -/
theorem equivariantization_braiding_hom_val (E : GCrossedBraiding k G C)
    (X Y : E.toTensorAction.Equivariantization) :
    (β_ X Y).hom.1 = E.equivariantBraiding X.obj Y :=
  rfl

end EquivariantBraiding

section EquivariantBraidingExamples

open Limits

open ToricRep

variable (k : Type w) [Field k] (G : Type w') [Group G] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [Preadditive C] [Linear k C]

/-- An object with the identities as equivariant structure for the trivial action. -/
def plainObject (Y : C) : (trivialAction k G C).Equivariantization where
  obj := Y
  iso _ := Iso.refl Y
  iso_mul _ _ := by
    change 𝟙 Y ≫ 𝟙 Y = 𝟙 Y ≫ 𝟙 Y
    rfl

/-- The automorphism of an object by the scalar of a sign. -/
def signIso (Y : C) (s : ℤˣ) : Y ≅ Y where
  hom := Rep.unitScalar k s • 𝟙 Y
  inv := Rep.unitScalar k s • 𝟙 Y
  hom_inv_id := by
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul,
      Rep.unitScalar_mul_self, one_smul]
  inv_hom_id := by
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul,
      Rep.unitScalar_mul_self, one_smul]

/-- An object with the sign character as equivariant structure for the trivial action of the
group of two signs: the sign `s` acts by the scalar of `s`. -/
def signedObject (Y : C) : (trivialAction k ℤˣ C).Equivariantization where
  obj := Y
  iso s := signIso k Y s
  iso_mul s t := by
    change 𝟙 Y ≫ (Rep.unitScalar k (s * t) • 𝟙 Y) =
      (Rep.unitScalar k t • 𝟙 Y) ≫ (Rep.unitScalar k s • 𝟙 Y)
    rw [Category.id_comp, Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul,
      Rep.unitScalar_mul, mul_comm]

/-- In the toric code graded by the charge, the braiding of the electric line with the
magnetic line carrying the identities is the braiding of the toric code. -/
theorem toricCrossed_equivariantBraiding_e_plain :
    toricCrossed.equivariantBraiding e (plainObject ℂ ℤˣ m) = (β_ e m).hom :=
  (equivariantBraiding_of_mem toricCrossed chargeComponent_e (plainObject ℂ ℤˣ m)).trans (by
    change (β_ e m).hom ≫ 𝟙 m ▷ e = _
    rw [id_whiskerRight, Category.comp_id])

/-- In the toric code graded by the charge, the braiding of the electric line, of degree `-1`,
with the magnetic line carrying the sign character is the negative of the braiding of the
toric code: the structure isomorphism of the degree of the first object enters. -/
theorem toricCrossed_equivariantBraiding_e_signed :
    toricCrossed.equivariantBraiding e (signedObject ℂ m) = -(β_ e m).hom :=
  (equivariantBraiding_of_mem toricCrossed chargeComponent_e (signedObject ℂ m)).trans (by
    change (β_ e m).hom ≫ (Rep.unitScalar ℂ (-1) • 𝟙 m) ▷ e = _
    rw [Rep.unitScalar_neg_one, neg_smul, one_smul]
    have h : (-𝟙 m) ▷ e = -(𝟙 m ▷ e) := (tensorRight e).map_neg
    rw [h, id_whiskerRight, Preadditive.comp_neg, Category.comp_id])

/-- In the toric code graded by the charge, the braiding of the magnetic line, of degree `1`,
with the electric line carrying the sign character is the braiding of the toric code. -/
theorem toricCrossed_equivariantBraiding_m_signed :
    toricCrossed.equivariantBraiding m (signedObject ℂ e) = (β_ m e).hom :=
  (equivariantBraiding_of_mem toricCrossed chargeComponent_m (signedObject ℂ e)).trans (by
    change (β_ m e).hom ≫ (Rep.unitScalar ℂ 1 • 𝟙 e) ▷ m = _
    rw [Rep.unitScalar_one, one_smul, id_whiskerRight, Category.comp_id])

end EquivariantBraidingExamples

section EquivariantBraidingNatural

open Limits

attribute [local instance] Fintype.ofFinite hasBinaryBiproducts_of_finite_biproducts

variable {k : Type w} [Field k] {G : Type w'} [Group G] [Finite G] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [Preadditive C] [Linear k C] [HasFiniteBiproducts C]
  [MonoidalPreadditive C]

omit [Linear k C] [MonoidalPreadditive C] in
/-- The chosen homogeneous parts of an object, with their projections and inclusions, add up
to the identity. -/
theorem grading_sum_proj_incl (γ : Grading C G) (X : C) :
    ∑ h, γ.proj X h ≫ γ.incl X h = 𝟙 X := by
  have ht := IsBilimit.total (biproduct.isBilimit (γ.part X))
  calc ∑ h, γ.proj X h ≫ γ.incl X h = (γ.isoBiproduct X).hom ≫
        (∑ h, biproduct.π (γ.part X) h ≫ biproduct.ι _ h) ≫ (γ.isoBiproduct X).inv := by
        simp only [Grading.proj, Grading.incl, Preadditive.comp_sum, Preadditive.sum_comp,
          Category.assoc]
    _ = 𝟙 X := by rw [ht, Category.id_comp, Iso.hom_inv_id]

/-- The braiding of the equivariantization is natural for the morphisms from a homogeneous
object `Z` to any object `X`, although `X` enters through a chosen decomposition. -/
theorem equivariantBraiding_naturality_of_mem (E : GCrossedBraiding k G C) {g : G} {Z X : C}
    (hZ : E.component g Z) (ψ : Z ⟶ X) (Y : E.toTensorAction.Equivariantization) :
    ψ ▷ Y.obj ≫ E.equivariantBraiding X Y = E.equivariantBraiding Z Y ≫ Y.obj ◁ ψ := by
  have hmem : ∀ h, E.component h (E.part X h) := fun h =>
    (E.exists_iso_biproduct X).choose_spec.1 h
  have hzero : ∀ h, h ≠ g → ψ ≫ E.proj X h = 0 := fun h hne =>
    E.hom_eq_zero (Ne.symm hne) hZ (hmem h) _
  have hψ : ψ ≫ E.proj X g ≫ E.incl X g = ψ := by
    have h1 : ψ ≫ ∑ h, E.proj X h ≫ E.incl X h = ψ := by
      rw [grading_sum_proj_incl, Category.comp_id]
    rw [Preadditive.comp_sum, Finset.sum_eq_single g (fun h _ hne => by
      rw [reassoc_of% (hzero h hne), zero_comp]) fun hg => absurd (Finset.mem_univ g) hg] at h1
    exact h1
  rw [equivariantBraiding_of_mem E hZ Y]
  unfold GCrossedBraiding.equivariantBraiding
  rw [Preadditive.comp_sum, Finset.sum_eq_single g (fun h _ hne => by
    rw [← comp_whiskerRight_assoc, hzero h hne, MonoidalPreadditive.zero_whiskerRight, zero_comp])
    fun hg => absurd (Finset.mem_univ g) hg]
  unfold GCrossedBraiding.equivariantBraidingOfMem
  rw [← comp_whiskerRight_assoc, Category.assoc,
    reassoc_of% (E.braiding_naturality_left hZ (hmem g) (ψ ≫ E.proj X g) Y.obj),
    whisker_exchange_assoc, ← whiskerLeft_comp, Category.assoc, hψ]
  simp only [Category.assoc]

/-- The braiding of the equivariantization is natural in its first argument for all morphisms
of the underlying category: it does not depend on the decompositions chosen for the two
objects. -/
theorem equivariantBraiding_naturality_left (E : GCrossedBraiding k G C) {X X' : C} (f : X ⟶ X')
    (Y : E.toTensorAction.Equivariantization) :
    f ▷ Y.obj ≫ E.equivariantBraiding X' Y = E.equivariantBraiding X Y ≫ Y.obj ◁ f := by
  have hmem : ∀ h, E.component h (E.part X h) := fun h =>
    (E.exists_iso_biproduct X).choose_spec.1 h
  have h1 : ∀ h, E.incl X h ▷ Y.obj ≫ f ▷ Y.obj ≫ E.equivariantBraiding X' Y =
      E.incl X h ▷ Y.obj ≫ E.equivariantBraiding X Y ≫ Y.obj ◁ f := fun h => by
    rw [← comp_whiskerRight_assoc, equivariantBraiding_naturality_of_mem E (hmem h),
      reassoc_of% (equivariantBraiding_naturality_of_mem E (hmem h) (E.incl X h) Y),
      whiskerLeft_comp]
  rw [← Category.id_comp (f ▷ Y.obj ≫ E.equivariantBraiding X' Y),
    ← Category.id_comp (E.equivariantBraiding X Y ≫ Y.obj ◁ f), ← id_whiskerRight,
    ← grading_sum_proj_incl E.toGrading X, sum_whiskerRight, Preadditive.sum_comp,
    Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun h _ => by
    rw [comp_whiskerRight, Category.assoc, Category.assoc, h1 h]

/-- The braiding of the equivariantization does not depend on the decomposition into
homogeneous objects: for every finite family of homogeneous objects `Z i` of degrees `d i` with
morphisms `a i : X ⟶ Z i` and `b i : Z i ⟶ X` whose composites add up to the identity of `X`,
it is the sum of the crossed braidings of the `Z i` followed by the structure isomorphisms of
their degrees. -/
theorem equivariantBraiding_eq_sum (E : GCrossedBraiding k G C) {X : C}
    (Y : E.toTensorAction.Equivariantization) {I : Type w'} [Fintype I] (d : I → G) (Z : I → C)
    (hZ : ∀ i, E.component (d i) (Z i)) (a : ∀ i, X ⟶ Z i) (b : ∀ i, Z i ⟶ X)
    (hab : ∑ i, a i ≫ b i = 𝟙 X) :
    E.equivariantBraiding X Y =
      ∑ i, a i ▷ Y.obj ≫ (E.braiding (hZ i) Y.obj).hom ≫ (Y.iso (d i)).hom ▷ Z i ≫
        Y.obj ◁ b i := by
  rw [← Category.id_comp (E.equivariantBraiding X Y), ← id_whiskerRight, ← hab,
    sum_whiskerRight, Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun i _ => by
    rw [comp_whiskerRight, Category.assoc, equivariantBraiding_naturality_left,
      equivariantBraiding_of_mem E (hZ i) Y, Category.assoc]

/-- The braiding of the equivariantization is the only family of morphisms
`X ⊗ Y ⟶ Y ⊗ X`, for a fixed equivariant object `(Y, v)`, that is natural in `X` and is the
crossed braiding followed by `v_g` on the homogeneous objects of degree `g`. -/
theorem equivariantBraiding_unique (E : GCrossedBraiding k G C)
    (Y : E.toTensorAction.Equivariantization) (c : ∀ X : C, X ⊗ Y.obj ⟶ Y.obj ⊗ X)
    (hnat : ∀ {X X' : C} (f : X ⟶ X'), f ▷ Y.obj ≫ c X' = c X ≫ Y.obj ◁ f)
    (hmem : ∀ {g : G} {X : C} (hX : E.component g X),
      c X = (E.braiding hX Y.obj).hom ≫ (Y.iso g).hom ▷ X) (X : C) :
    c X = E.equivariantBraiding X Y := by
  have hp : ∀ h, E.component h (E.part X h) := fun h =>
    (E.exists_iso_biproduct X).choose_spec.1 h
  rw [equivariantBraiding_eq_sum E Y (fun h : G => h) (E.part X) hp (E.proj X) (E.incl X)
    (grading_sum_proj_incl E.toGrading X), ← Category.id_comp (c X), ← id_whiskerRight,
    ← grading_sum_proj_incl E.toGrading X, sum_whiskerRight, Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun h _ => by
    rw [comp_whiskerRight, Category.assoc, hnat, hmem (hp h), Category.assoc]

/-- The braiding of the equivariantization on a direct sum of two objects is the sum of the
braidings on the two summands. -/
theorem equivariantBraiding_biprod (E : GCrossedBraiding k G C) (A B : C)
    (Y : E.toTensorAction.Equivariantization) :
    E.equivariantBraiding (A ⊞ B) Y =
      biprod.fst ▷ Y.obj ≫ E.equivariantBraiding A Y ≫ Y.obj ◁ biprod.inl +
        biprod.snd ▷ Y.obj ≫ E.equivariantBraiding B Y ≫ Y.obj ◁ biprod.inr := by
  rw [← equivariantBraiding_naturality_left E biprod.inl Y,
    ← equivariantBraiding_naturality_left E biprod.inr Y, ← comp_whiskerRight_assoc,
    ← comp_whiskerRight_assoc, ← Preadditive.add_comp, ← MonoidalPreadditive.add_whiskerRight,
    biprod.total, id_whiskerRight, Category.id_comp]

end EquivariantBraidingNatural


section EquivariantBraidingSum

open Limits

open ToricRep

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

/-- In the toric code graded by the charge, the braiding of the magnetic line, of degree `1`,
with the magnetic line carrying the sign character is the braiding of the toric code. -/
theorem toricCrossed_equivariantBraiding_m_m_signed :
    toricCrossed.equivariantBraiding m (signedObject ℂ m) = (β_ m m).hom :=
  (equivariantBraiding_of_mem toricCrossed chargeComponent_m (signedObject ℂ m)).trans (by
    change (β_ m m).hom ≫ (Rep.unitScalar ℂ 1 • 𝟙 m) ▷ m = _
    rw [Rep.unitScalar_one, one_smul, id_whiskerRight, Category.comp_id])

/-- In the toric code graded by the charge, on the direct sum of the electric line, of degree
`-1`, and the magnetic line, of degree `1`, the braiding with the magnetic line carrying the
sign character is the braiding of the toric code on the magnetic summand and its negative on
the electric summand: an object of mixed degree, where each summand enters with the structure
isomorphism of its own degree. -/
theorem toricCrossed_equivariantBraiding_biprod_signed :
    toricCrossed.equivariantBraiding (e ⊞ m) (signedObject ℂ m) =
      biprod.snd ▷ m ≫ (β_ m m).hom ≫ m ◁ biprod.inr -
        biprod.fst ▷ m ≫ (β_ e m).hom ≫ m ◁ biprod.inl :=
  (equivariantBraiding_biprod toricCrossed e m (signedObject ℂ m)).trans (by
    rw [toricCrossed_equivariantBraiding_e_signed, toricCrossed_equivariantBraiding_m_m_signed]
    change biprod.fst ▷ m ≫ (-(β_ e m).hom) ≫ m ◁ biprod.inl +
      biprod.snd ▷ m ≫ (β_ m m).hom ≫ m ◁ biprod.inr = _
    rw [Preadditive.neg_comp, Preadditive.comp_neg]
    exact neg_add_eq_sub _ _)

end EquivariantBraidingSum

section ConjugationEquivariant

open Limits groupCohomology

/-- For every equivariant object `(Y, u)` of the conjugation action on graded vector spaces,
the matrix of `u_{gh}` is the product of the matrices of `u_h` and of `u_g`, in this order for
the composition of morphisms: the law that makes `g ↦ u_g` multiplicative, in matrices. -/
theorem equivariantization_conjugation_mat_iso_mul (k : Type w) [Field k] (G : Type w')
    [Group G] (Y : (conjugationAction k G).Equivariantization) (g h : G) (i j : Y.obj.ι) :
    VecG.mat (Y.iso (g * h)).hom i j =
      ∑ l : Y.obj.ι, VecG.mat (Y.iso h).hom i l * VecG.mat (Y.iso g).hom l j := by
  have key : ∀ (a : VecG.conjObj (g * h) Y.obj ⟶ Y.obj) (b : VecG.conjObj h Y.obj ⟶ Y.obj)
      (c : VecG.conjObj g Y.obj ⟶ Y.obj),
      (VecG.conjCompApp g h Y.obj).hom ≫ a = VecG.conjMap g b ≫ c →
        VecG.mat a i j = ∑ l : Y.obj.ι, VecG.mat b i l * VecG.mat c l j := by
    intro a b c habc
    have h1 : VecG.mat ((VecG.conjCompApp g h Y.obj).hom ≫ a) i j =
        VecG.mat (VecG.conjMap g b ≫ c) i j := by rw [habc]
    rw [VecG.conjCompApp_hom, VecG.mat_mono_comp, one_mul, VecG.mat_comp_apply] at h1
    exact h1
  exact key _ _ _ (Y.iso_mul g h)

variable (k : Type w) [Field k] (G : Type) [Group G] [Fintype G] [DecidableEq G]

/-- The regular object of the vector spaces graded by a finite group: one basis vector in
every degree. -/
abbrev regularObj : VecG k (1 : mulCocycles₃ G kˣ) :=
  VecG.Obj.of k 1 G id

/-- Conjugation by `g` is a bijection of the basis of the regular object that preserves
degrees from its conjugate by `g`. -/
theorem degPreserving_regularObj (g : G) :
    VecG.Obj.DegPreserving (VecG.conjObj g (regularObj k G)) (regularObj k G)
      (MulAut.conj g).toEquiv :=
  fun _ => rfl

/-- The regular object with the permutation matrices of conjugation as equivariant structure
for the conjugation action: `u_g` sends the basis vector of degree `h` of the conjugate by `g`,
where it has degree `g * h * g⁻¹`, to the basis vector of that degree. -/
def regularObject : (conjugationAction k G).Equivariantization where
  obj := regularObj k G
  iso g := VecG.monoIso (X := VecG.conjObj g (regularObj k G)) (Y := regularObj k G)
    (MulAut.conj g).toEquiv (degPreserving_regularObj k G g) (fun _ => 1)
  iso_mul g h := by
    change (VecG.conjCompApp g h (regularObj k G)).hom ≫
        (VecG.monoIso (X := VecG.conjObj (g * h) (regularObj k G)) (Y := regularObj k G)
          (MulAut.conj (g * h)).toEquiv (degPreserving_regularObj k G (g * h)) (fun _ => 1)).hom =
      VecG.conjMap g (VecG.monoIso (X := VecG.conjObj h (regularObj k G)) (Y := regularObj k G)
          (MulAut.conj h).toEquiv (degPreserving_regularObj k G h) (fun _ => 1)).hom ≫
        (VecG.monoIso (X := VecG.conjObj g (regularObj k G)) (Y := regularObj k G)
          (MulAut.conj g).toEquiv (degPreserving_regularObj k G g) (fun _ => 1)).hom
    rw [VecG.conjCompApp_hom, VecG.monoIso_hom, VecG.monoIso_hom, VecG.monoIso_hom,
      VecG.conjMap_mono, VecG.mono_comp_mono, VecG.mono_comp_mono]
    exact VecG.mono_congr (fun i => by
      change g * h * i * (g * h)⁻¹ = g * (h * i * h⁻¹) * g⁻¹
      group) (fun _ => by simp)

/-- The structure isomorphism of `g` on the regular object is the permutation matrix of
conjugation by `g`. -/
theorem regularObject_mat_iso (g i j : G) :
    VecG.mat ((regularObject k G).iso g).hom i j = if g * i * g⁻¹ = j then 1 else 0 := by
  change VecG.mat (VecG.monoIso (X := VecG.conjObj g (regularObj k G)) (Y := regularObj k G)
    (MulAut.conj g).toEquiv (degPreserving_regularObj k G g) (fun _ => 1)).hom i j = _
  rw [VecG.monoIso_hom, VecG.mat_mono_apply]
  by_cases hc : g * i * g⁻¹ = j
  · exact (if_pos hc).trans (Units.val_one.trans (if_pos hc).symm)
  · exact (if_neg hc).trans (if_neg hc).symm

/-- On the regular object of the group of permutations of three letters the structure
isomorphisms of `g * h` and of `h * g` have different matrices, for the transpositions `g` of
`0` and `1` and `h` of `1` and `2`: the order of the two factors in the law of an equivariant
structure cannot be exchanged. -/
theorem regularObject_perm_mat_iso_mul_ne :
    VecG.mat ((regularObject ℚ (Equiv.Perm (Fin 3))).iso
        (Equiv.swap 1 2 * Equiv.swap 0 1)).hom (Equiv.swap 0 1) (Equiv.swap 0 2) ≠
      VecG.mat ((regularObject ℚ (Equiv.Perm (Fin 3))).iso
        (Equiv.swap 0 1 * Equiv.swap 1 2)).hom (Equiv.swap 0 1) (Equiv.swap 0 2) := by
  rw [regularObject_mat_iso, regularObject_mat_iso, if_pos (by decide), if_neg (by decide)]
  exact one_ne_zero

/-- In the crossed braided category of graded vector spaces, the braiding of the
equivariantization of the line of degree `g` with the regular object is the permutation matrix
of conjugation by `g`: the basis vector of degree `h` goes to the one of degree `g * h * g⁻¹`. -/
theorem vecGCrossed_mat_equivariantBraiding_single_regular (g h h' : G) :
    VecG.mat ((vecGCrossed k G).equivariantBraiding (VecG.single k (1 : mulCocycles₃ G kˣ) g)
      (regularObject k G)) (PUnit.unit, h) (h', PUnit.unit) =
        if g * h * g⁻¹ = h' then 1 else 0 := by
  have h1 := equivariantBraiding_of_mem (vecGCrossed k G) (g := g)
    (X := VecG.single k (1 : mulCocycles₃ G kˣ) g) (fun _ => rfl) (regularObject k G)
  have h2 : (vecGCrossed k G).equivariantBraiding (VecG.single k (1 : mulCocycles₃ G kˣ) g)
      (regularObject k G) =
      (VecG.crossedIso g (VecG.single k (1 : mulCocycles₃ G kˣ) g) (fun _ => rfl)
        (regularObj k G)).hom ≫
      (VecG.monoIso (X := VecG.conjObj g (regularObj k G)) (Y := regularObj k G)
        (MulAut.conj g).toEquiv (degPreserving_regularObj k G g) (fun _ => 1)).hom ▷
          VecG.single k (1 : mulCocycles₃ G kˣ) g := h1
  refine (congrArg (fun f : VecG.single k (1 : mulCocycles₃ G kˣ) g ⊗ regularObj k G ⟶
    regularObj k G ⊗ VecG.single k (1 : mulCocycles₃ G kˣ) g =>
      VecG.mat f (PUnit.unit, h) (h', PUnit.unit)) h2).trans ?_
  rw [VecG.crossedIso_hom, VecG.monoIso_hom, VecG.mono_whiskerRight, VecG.mono_comp_mono,
    VecG.mat_mono_apply]
  by_cases hc : g * h * g⁻¹ = h'
  · have he : ((Equiv.prodComm PUnit G).trans
        ((MulAut.conj g).toEquiv.prodCongr (Equiv.refl PUnit))) (PUnit.unit, h) =
        (h', PUnit.unit) := Prod.ext hc rfl
    rw [if_pos hc]
    exact (if_pos he).trans (by simp)
  · rw [if_neg hc]
    refine if_neg fun hp => hc ?_
    have h3 := congrArg _root_.Prod.fst hp
    exact h3

end ConjugationEquivariant

end CategoryTheory.GaugingSanity
