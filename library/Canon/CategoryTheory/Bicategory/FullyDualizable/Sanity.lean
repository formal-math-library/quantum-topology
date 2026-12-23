import Canon.CategoryTheory.Bicategory.FullyDualizable
import Canon.Lemmas.ComplementaryLemmas.Serre.StepCategory
import Canon.Lemmas.ComplementaryLemmas.TracePairing
import Canon.Lemmas.CategoryTheory.Linear.SingleObjColimit
import Canon.TensorCat.DeligneTensor.Sanity
import Canon.TensorCat.LinearFunctor.Sanity
import Mathlib.CategoryTheory.Bicategory.Adjunction.Cat
import Mathlib.LinearAlgebra.Dimension.ErdosKaplansky
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Tests for Serre functors, Deligne tensor products and enveloping categories

* `Functor.IsRightExactLinear`: agreement with `TensorCat.IsRightExactLinear` in equal
  universes; linear left adjoints, identities and composites are right exact linear; such a
  functor is additive, commutes with scalars, preserves epimorphisms, zero objects and
  cokernels; between abelian categories it is a linear functor sending short exact
  sequences to right exact ones. Tensoring with a vector space is an example; constant
  functors, `Hom (k[X] / (X), -)` and complex conjugation are not.
* `DeligneTensorProduct`: agreement with `TensorCat.IsDeligneTensorProduct` in equal
  universes and, for vector spaces, with `TensorCat.IsDeligneProduct`; the tensor functor
  is additive and linear in each variable, its values detect natural transformations and
  generate (a right exact linear functor that vanishes at them vanishes, so that
  `0 ⊠ D = 0 = C ⊠ 0`), it vanishes at no pair at which some right exact bilinear functor
  does not; two Deligne tensor products of the same categories are equivalent. Examples:
  the line `{k}`, the one-object category `SingleObj k`, has `{k} ⊠ D = D` with
  `(⋆, M) ↦ M` for every linear abelian category `D`, in particular for the category of
  vector spaces; `Vect ⊠ Vect` is `Vect`; modules over `A ⊗ B` are the product of modules
  over `A` and over `B`, so that modules over the enveloping algebra `A ⊗ Aᵐᵒᵖ` are the
  product of modules over `A` and over `Aᵐᵒᵖ`. A category of zero objects is not
  `Vect ⊠ Vect`.
* `EnvelopingCategory`: the objects `X ⊠ Y` multiply by
  `(X ⊠ Y) ⊗ (X' ⊠ Y') ≅ (X ⊗ X') ⊠ (Y' ⊗ Y)`, where a morphism of `X'` lands on the right
  of `X` and a morphism of `Y'` on the left of `Y`, the unit object is `𝟙 ⊠ 𝟙`, and the tensor
  product preserves epimorphisms and cokernels in each variable. The enveloping category of
  `Vect` is `Vect`, with multiplication `(x ⊗ y) ⊗ (x' ⊗ y') ↦ (x ⊗ x') ⊗ (y' ⊗ y)` on
  vectors; a category of zero objects is not.
* `SerreFunctor`: a Serre functor is additive and linear on morphisms and unique up to
  isomorphism, and it exists only if the spaces of morphisms are finite-dimensional. If a functor
  `E` has a right adjoint `F`, then `S₁⁻¹ F S₂`, for the Serre functors `S₁` and `S₂` of the source
  and the target of `E`, is left adjoint to `E`. Examples: the identity, for the representations of
  a finite group whose order is invertible, with the trace pairing; the shift `n ↦ n + 1`, for a
  category with the integers as objects. The same category with the natural numbers as objects has
  no Serre functor, since the shift has no inverse, and neither has the category of all vector
  spaces.
* `CalabiYauStructure`: the same as symmetric non-degenerate traces. The representations of a
  finite group whose order is invertible have one; the category with the integers as objects has
  none, though it has a Serre functor.
-/

namespace CategoryTheory.EnvelopingSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory Polynomial TensorProduct

universe w v u v₁ u₁ v₂ u₂ v₃ u₃

section RightExactLinear

variable (k : Type w) [Field k]
variable {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear k A]
variable {B : Type u₂} [Category.{v₂} B] [Preadditive B] [Linear k B]
variable {E : Type u₃} [Category.{v₃} E] [Preadditive E] [Linear k E]

/-- Between categories in the same universes, the right exact linear functors are those of
`TensorCat.IsRightExactLinear`. -/
theorem isRightExactLinear_iff_tensorCat {A' B' : Type u} [Category.{v} A'] [Preadditive A']
    [Linear k A'] [Category.{v} B'] [Preadditive B'] [Linear k B'] (F : A' ⥤ B') :
    F.IsRightExactLinear k ↔ TensorCat.IsRightExactLinear k F :=
  ⟨fun ⟨h₁, h₂, h₃⟩ => ⟨h₁, h₂, h₃⟩, fun ⟨h₁, h₂, h₃⟩ => ⟨h₁, h₂, h₃⟩⟩

/-- An additive `k`-linear functor that is a left adjoint is right exact linear. -/
theorem isRightExactLinear_of_isLeftAdjoint (F : A ⥤ B) [F.Additive] [F.Linear k]
    [F.IsLeftAdjoint] : F.IsRightExactLinear k :=
  ⟨inferInstance, inferInstance, inferInstance⟩

/-- The identity functor is right exact linear. -/
theorem isRightExactLinear_id : (𝟭 A).IsRightExactLinear k :=
  ⟨inferInstance, inferInstance, inferInstance⟩

/-- The composite of two right exact linear functors is right exact linear, whatever the
universes of the three categories. -/
theorem isRightExactLinear_comp {F : A ⥤ B} {G : B ⥤ E} (hF : F.IsRightExactLinear k)
    (hG : G.IsRightExactLinear k) : (F ⋙ G).IsRightExactLinear k := by
  obtain ⟨hF₁, hF₂, hF₃⟩ := hF
  obtain ⟨hG₁, hG₂, hG₃⟩ := hG
  exact ⟨inferInstance, inferInstance, comp_preservesFiniteColimits F G⟩

/-- A right exact linear functor is additive on morphisms. -/
theorem map_add_of_isRightExactLinear {F : A ⥤ B} (hF : F.IsRightExactLinear k) {X Y : A}
    (f g : X ⟶ Y) : F.map (f + g) = F.map f + F.map g := by
  obtain ⟨hF₁, -, -⟩ := hF
  exact F.map_add

/-- A right exact linear functor commutes with scalars: `F (c • f) = c • F f`. -/
theorem map_smul_of_isRightExactLinear {F : A ⥤ B} (hF : F.IsRightExactLinear k) {X Y : A}
    (c : k) (f : X ⟶ Y) : F.map (c • f) = c • F.map f := by
  obtain ⟨hF₁, hF₂, -⟩ := hF
  exact hF₂.map_smul f c

/-- A right exact linear functor preserves epimorphisms. -/
theorem epi_map_of_isRightExactLinear {F : A ⥤ B} (hF : F.IsRightExactLinear k) {X Y : A}
    (f : X ⟶ Y) [Epi f] : Epi (F.map f) := by
  obtain ⟨_, _, hF₃⟩ := hF
  have := preservesEpimorphisms_of_preservesColimitsOfShape F
  infer_instance

/-- A right exact linear functor sends zero objects to zero objects. -/
theorem isZero_obj_of_isRightExactLinear {F : A ⥤ B} (hF : F.IsRightExactLinear k) {X : A}
    (hX : IsZero X) : IsZero (F.obj X) := by
  obtain ⟨hF₁, -, -⟩ := hF
  exact F.map_isZero hX

/-- A right exact linear functor preserves cokernels: if `p` is a cokernel of `f`, then
`F p` is a cokernel of `F f`. -/
theorem exists_isColimit_map_cokernelCofork {F : A ⥤ B} (hF : F.IsRightExactLinear k)
    {X Y : A} {f : X ⟶ Y} (c : CokernelCofork f) (hc : IsColimit c) :
    ∃ w : F.map f ≫ F.map c.π = 0, Nonempty (IsColimit (CokernelCofork.ofπ (F.map c.π) w)) := by
  obtain ⟨hF₁, _, hF₃⟩ := hF
  exact ⟨by rw [← F.map_comp, c.condition, F.map_zero], ⟨CokernelCofork.mapIsColimit c hc F⟩⟩

/-- Between abelian categories, in any universes, an additive functor is right exact linear
exactly when it is `k`-linear and sends each short exact sequence `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0`
to an exact sequence `F X₁ ⟶ F X₂ ⟶ F X₃ ⟶ 0`. -/
theorem isRightExactLinear_iff_shortExact {A' : Type u₁} {B' : Type u₂} [Category.{v₁} A']
    [Abelian A'] [Linear k A'] [Category.{v₂} B'] [Abelian B'] [Linear k B'] (F : A' ⥤ B')
    [F.Additive] :
    F.IsRightExactLinear k ↔
      F.Linear k ∧
        ∀ S : ShortComplex A', S.ShortExact → (S.map F).Exact ∧ Epi (F.map S.g) := by
  have h := (Functor.preservesFiniteColimits_tfae F).out 3 0
  constructor
  · rintro ⟨_, h₂, h₃⟩
    exact ⟨h₂, h.1 h₃⟩
  · rintro ⟨h₂, h₃⟩
    exact ⟨inferInstance, h₂, h.2 h₃⟩

/-- The comparison isomorphism `F (coker f) ≅ coker (F f)` of a right exact linear functor
between abelian categories. -/
noncomputable def cokernelIso {A' : Type u₁} {B' : Type u₂} [Category.{v₁} A'] [Abelian A']
    [Linear k A'] [Category.{v₂} B'] [Abelian B'] [Linear k B'] {F : A' ⥤ B'}
    (hF : F.IsRightExactLinear k) {X Y : A'} (f : X ⟶ Y) :
    F.obj (cokernel f) ≅ cokernel (F.map f) :=
  haveI := hF.choose
  haveI := hF.choose_spec.2
  PreservesCokernel.iso F f

/-- A right exact linear functor between abelian categories commutes with cokernels: the
comparison isomorphism `F (coker f) ≅ coker (F f)` carries the image of the projection to the
projection. -/
theorem map_π_cokernelIso_hom {A' : Type u₁} {B' : Type u₂} [Category.{v₁} A'] [Abelian A']
    [Linear k A'] [Category.{v₂} B'] [Abelian B'] [Linear k B'] {F : A' ⥤ B'}
    (hF : F.IsRightExactLinear k) {X Y : A'} (f : X ⟶ Y) :
    F.map (cokernel.π f) ≫ (cokernelIso k hF f).hom = cokernel.π (F.map f) := by
  have := hF.choose
  have := hF.choose_spec.2
  exact PreservesCokernel.π_iso_hom F f

/-- A constant functor at an object that is not zero is not right exact linear: it is not
additive. -/
theorem not_isRightExactLinear_const (Y : A) {X : B} (hX : ¬ IsZero X) :
    ¬ ((Functor.const A).obj X).IsRightExactLinear k := by
  rintro ⟨h₁, _, _⟩
  refine hX ((IsZero.iff_id_eq_zero X).2 ?_)
  have h := ((Functor.const A).obj X).map_zero Y Y
  simpa using h

end RightExactLinear

section RightExactLinearExamples

variable (k : Type u) [Field k]

/-- Tensoring on the left with a vector space is a right exact linear functor. -/
theorem isRightExactLinear_tensorLeft_moduleCat (V : ModuleCat.{u} k) :
    (tensorLeft V).IsRightExactLinear k :=
  isRightExactLinear_of_isLeftAdjoint k (tensorLeft V)

/-- The functor `Hom (k[X] / (X), -)` from modules over `k[X]` to vector spaces is additive
and `k`-linear, but not right exact linear: it does not send the quotient map
`k[X] ⟶ k[X] / (X)` to an epimorphism. -/
theorem not_isRightExactLinear_homPolyQuot :
    ¬ ((linearCoyoneda k (ModuleCat.{u} k[X])).obj
      (Opposite.op (ModuleCat.of k[X] (k[X] ⧸ Ideal.span {(X : k[X])})))).IsRightExactLinear k :=
  fun h => TensorCat.not_isRightExactLinear_homPolyQuot k
    ((isRightExactLinear_iff_tensorCat k _).1 h)

/-- Complex conjugation of complex vector spaces, which is additive and preserves finite
colimits, is not right exact linear: it is conjugate linear on morphisms. -/
theorem not_isRightExactLinear_conj :
    ¬ (ModuleCat.restrictScalars (starRingEnd ℂ) :
      ModuleCat.{0} ℂ ⥤ ModuleCat.{0} ℂ).IsRightExactLinear ℂ :=
  fun h => TensorCat.not_isRightExactLinear_conjTwist ((isRightExactLinear_iff_tensorCat ℂ _).1 h)

end RightExactLinearExamples

section Deligne

variable {k : Type w} [Field k]
variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
variable {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D]
variable {P : Type u₃} [Category.{v₃} P] [Abelian P] [Linear k P]

/-- The tensor functor of a Deligne tensor product is additive in each variable: `X ⊠ Y` is
a zero object as soon as `X` or `Y` is. -/
theorem isZero_tensor_obj_obj (d : DeligneTensorProduct k C D P) {X : C} {Y : D}
    (h : IsZero X ∨ IsZero Y) : IsZero ((d.tensor.obj X).obj Y) := by
  rcases h with h | h
  · obtain ⟨h₁, -, -⟩ := d.tensor_right Y
    exact (d.tensor.flip.obj Y).map_isZero h
  · obtain ⟨h₁, -, -⟩ := d.tensor_left X
    exact (d.tensor.obj X).map_isZero h

/-- The tensor functor of a Deligne tensor product is `k`-linear in each variable:
`(a • f) ⊠ g = a • (f ⊠ g) = f ⊠ (a • g)`. -/
theorem tensor_map_smul (d : DeligneTensorProduct k C D P) {X X' : C} {Y Y' : D} (a : k)
    (f : X ⟶ X') (g : Y ⟶ Y') :
    (d.tensor.map (a • f)).app Y ≫ (d.tensor.obj X').map g =
        a • ((d.tensor.map f).app Y ≫ (d.tensor.obj X').map g) ∧
      (d.tensor.map f).app Y ≫ (d.tensor.obj X').map (a • g) =
        a • ((d.tensor.map f).app Y ≫ (d.tensor.obj X').map g) := by
  obtain ⟨h₁, h₂, -⟩ := d.tensor_right Y
  obtain ⟨h₃, h₄, -⟩ := d.tensor_left X'
  constructor
  · have h := h₂.map_smul f a
    change (d.tensor.map (a • f)).app Y = a • (d.tensor.map f).app Y at h
    rw [h, Linear.smul_comp]
  · rw [h₄.map_smul g a, Linear.comp_smul]

/-- The objects `X ⊠ Y` detect natural transformations: two transformations between right
exact linear functors out of a Deligne tensor product that agree on these objects are
equal. -/
theorem natTrans_ext (d : DeligneTensorProduct k C D P) {A : Type u₃} [Category.{v₃} A]
    [Abelian A] [Linear k A] {G G' : P ⥤ A} (hG : G.IsRightExactLinear k)
    (hG' : G'.IsRightExactLinear k) (θ θ' : G ⟶ G')
    (h : ∀ (X : C) (Y : D), θ.app ((d.tensor.obj X).obj Y) = θ'.app ((d.tensor.obj X).obj Y)) :
    θ = θ' := by
  refine (d.fullyFaithful A G G' hG hG').1 ?_
  ext X Y
  exact h X Y

/-- Every natural transformation between two composites of the tensor functor of a Deligne
tensor product with right exact linear functors is induced by exactly one natural
transformation of these functors. -/
theorem existsUnique_natTrans (d : DeligneTensorProduct k C D P) {A : Type u₃}
    [Category.{v₃} A] [Abelian A] [Linear k A] {G G' : P ⥤ A} (hG : G.IsRightExactLinear k)
    (hG' : G'.IsRightExactLinear k)
    (β : d.tensor ⋙ (Functor.whiskeringRight D P A).obj G ⟶
      d.tensor ⋙ (Functor.whiskeringRight D P A).obj G') :
    ∃! θ : G ⟶ G', ∀ (X : C) (Y : D), θ.app ((d.tensor.obj X).obj Y) = (β.app X).app Y := by
  obtain ⟨θ, hθ⟩ := (d.fullyFaithful A G G' hG hG').2 β
  refine ⟨θ, fun X Y => ?_, fun θ' hθ' => natTrans_ext d hG hG' _ _ fun X Y => ?_⟩
  · rw [← hθ]
    rfl
  · rw [hθ' X Y, ← hθ]
    rfl

/-- The objects `X ⊠ Y` generate a Deligne tensor product: a right exact linear functor to
an abelian category that sends each of them to a zero object sends every object to a zero
object. -/
theorem isZero_obj_of_isZero_obj_tensor (d : DeligneTensorProduct k C D P) {A : Type u₃}
    [Category.{v₃} A] [Abelian A] [Linear k A] {G : P ⥤ A} (hG : G.IsRightExactLinear k)
    (h : ∀ (X : C) (Y : D), IsZero (G.obj ((d.tensor.obj X).obj Y))) (Z : P) :
    IsZero (G.obj Z) := by
  have e : 𝟙 G = 0 := natTrans_ext d hG hG _ _ fun X Y => (h X Y).eq_of_src _ _
  refine (IsZero.iff_id_eq_zero _).2 ?_
  rw [← NatTrans.id_app, e, zero_app]

/-- `0 ⊠ D = 0` and `C ⊠ 0 = 0`: a Deligne tensor product of two categories, in one of which
every object is a zero object, has only zero objects. -/
theorem isZero_of_forall_isZero (d : DeligneTensorProduct k C D P)
    (h : (∀ X : C, IsZero X) ∨ ∀ Y : D, IsZero Y) (Z : P) : IsZero Z :=
  isZero_obj_of_isZero_obj_tensor d (isRightExactLinear_id k)
    (fun X Y => isZero_tensor_obj_obj d (h.imp (fun h => h X) fun h => h Y)) Z

/-- A Deligne tensor product vanishes at no pair of objects at which some functor to an
abelian category, right exact and linear in each variable, does not vanish. -/
theorem not_isZero_tensor_obj_obj (d : DeligneTensorProduct k C D P) {A : Type u₃}
    [Category.{v₃} A] [Abelian A] [Linear k A] (F : C ⥤ D ⥤ A)
    (hF : ∀ X, (F.obj X).IsRightExactLinear k) (hF' : ∀ Y, (F.flip.obj Y).IsRightExactLinear k)
    {X : C} {Y : D} (hXY : ¬ IsZero ((F.obj X).obj Y)) :
    ¬ IsZero ((d.tensor.obj X).obj Y) := by
  intro h0
  obtain ⟨G, ⟨hG, -, -⟩, ⟨e⟩⟩ := d.essSurj A F hF hF'
  exact hXY ((G.map_isZero h0).of_iso ((e.app X).app Y).symm)

end Deligne

section DeligneLink

variable {k : Type w} [Field k]
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
variable {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D]
variable {P : Type u} [Category.{v} P] [Abelian P] [Linear k P]

/-- The tensor functor of a Deligne tensor product is a universal right exact bilinear
functor in the sense of `TensorCat.IsDeligneTensorProduct`. -/
theorem isDeligneTensorProduct_tensor (d : DeligneTensorProduct k C D P) :
    TensorCat.IsDeligneTensorProduct k d.tensor where
  isRightExactBilinear :=
    ⟨fun X => (isRightExactLinear_iff_tensorCat k _).1 (d.tensor_left X),
      fun Y => (isRightExactLinear_iff_tensorCat k _).1 (d.tensor_right Y)⟩
  abelian := ⟨inferInstance, rfl⟩
  isEquivalence L _ _ _ :=
    { faithful := ⟨fun {G G'} a a' e => by
        apply ObjectProperty.hom_ext
        exact (d.fullyFaithful L G.obj G'.obj
          ((isRightExactLinear_iff_tensorCat k _).2 G.property)
          ((isRightExactLinear_iff_tensorCat k _).2 G'.property)).1
            (congrArg (fun t => t.hom) e)⟩
      full := ⟨fun {G G'} β => by
        obtain ⟨θ, hθ⟩ := (d.fullyFaithful L G.obj G'.obj
          ((isRightExactLinear_iff_tensorCat k _).2 G.property)
          ((isRightExactLinear_iff_tensorCat k _).2 G'.property)).2 β.hom
        exact ⟨ObjectProperty.homMk θ, ObjectProperty.hom_ext _ hθ⟩⟩
      essSurj := ⟨fun F => by
        obtain ⟨G, hG, ⟨e⟩⟩ := d.essSurj L F.obj
          (fun X => (isRightExactLinear_iff_tensorCat k _).2 (F.property.1 X))
          (fun Y => (isRightExactLinear_iff_tensorCat k _).2 (F.property.2 Y))
        exact ⟨⟨G, (isRightExactLinear_iff_tensorCat k _).1 hG⟩,
          ⟨ObjectProperty.isoMk _ e⟩⟩⟩ }

/-- A universal right exact bilinear functor in the sense of
`TensorCat.IsDeligneTensorProduct` is the tensor functor of a Deligne tensor product. -/
noncomputable def ofIsDeligneTensorProduct {T : C ⥤ D ⥤ P}
    (h : TensorCat.IsDeligneTensorProduct k T) : DeligneTensorProduct k C D P where
  tensor := T
  tensor_left X := (isRightExactLinear_iff_tensorCat k _).2 (h.isRightExactBilinear.1 X)
  tensor_right Y := (isRightExactLinear_iff_tensorCat k _).2 (h.isRightExactBilinear.2 Y)
  essSurj A _ _ _ F hF hF' := by
    obtain ⟨G, hG, e⟩ := TensorCat.DeligneTensorSanity.exists_factorization h F
      ⟨fun X => (isRightExactLinear_iff_tensorCat k _).1 (hF X),
        fun Y => (isRightExactLinear_iff_tensorCat k _).1 (hF' Y)⟩
    exact ⟨G, (isRightExactLinear_iff_tensorCat k _).2 hG, e⟩
  fullyFaithful A _ _ _ G G' hG hG' := by
    have hG₁ := (isRightExactLinear_iff_tensorCat k _).1 hG
    have hG₂ := (isRightExactLinear_iff_tensorCat k _).1 hG'
    refine ⟨fun θ θ' e => ?_, fun β => ?_⟩
    · refine TensorCat.DeligneTensorSanity.natTrans_ext h hG₁ hG₂ θ θ' fun X Y => ?_
      exact congrArg (fun t => (t.app X).app Y) e
    · obtain ⟨θ, hθ, -⟩ := TensorCat.DeligneTensorSanity.existsUnique_natTrans h hG₁ hG₂ β
      refine ⟨θ, ?_⟩
      ext X Y
      exact hθ X Y

/-- In equal universes, the Deligne tensor products of `C` and `D` are the universal right
exact bilinear functors of `TensorCat.IsDeligneTensorProduct`: a functor of two variables
has that universal property exactly when it is the tensor functor of a Deligne tensor
product. -/
theorem isDeligneTensorProduct_iff (T : C ⥤ D ⥤ P) :
    TensorCat.IsDeligneTensorProduct k T ↔ ∃ d : DeligneTensorProduct k C D P, d.tensor = T :=
  ⟨fun h => ⟨ofIsDeligneTensorProduct h, rfl⟩,
    fun ⟨d, hd⟩ => hd ▸ isDeligneTensorProduct_tensor d⟩

/-- The Deligne tensor product is unique up to equivalence: the tensor functors of two
Deligne tensor products of the same categories differ by a right exact linear equivalence
of their targets. -/
theorem exists_equivalence {P' : Type u} [Category.{v} P'] [Abelian P'] [Linear k P']
    (d : DeligneTensorProduct k C D P) (d' : DeligneTensorProduct k C D P') :
    ∃ e : P ≌ P', e.functor.IsRightExactLinear k ∧
      Nonempty (d.tensor ⋙ (Functor.whiskeringRight D P P').obj e.functor ≅ d'.tensor) := by
  obtain ⟨e, he, i⟩ := TensorCat.DeligneTensorSanity.exists_equivalence
    (isDeligneTensorProduct_tensor d) (isDeligneTensorProduct_tensor d')
  exact ⟨e, (isRightExactLinear_iff_tensorCat k _).2 he, i⟩

end DeligneLink

section Line

attribute [local instance] SingleObj.linearOfAlgebra

variable (k : Type w) [Field k] (D : Type u₃) [Category.{v₃} D] [Abelian D] [Linear k D]

/-- Every additive `k`-linear functor out of the line, the category with one object whose
endomorphisms are the scalars, is right exact linear, whatever the universes of its
target. -/
theorem isRightExactLinear_of_linear_singleObj {B : Type u₂} [Category.{v₂} B] [Preadditive B]
    [Linear k B] (F : SingleObj k ⥤ B) [F.Additive] [F.Linear k] : F.IsRightExactLinear k :=
  ⟨inferInstance, inferInstance, SingleObj.preservesFiniteColimits_of_linear F⟩

/-- The Deligne tensor product of the line with a `k`-linear abelian category `D` is `D`
itself. The line is the category with one object `⋆` whose endomorphisms are the scalars,
and the tensor functor is `(⋆, M) ↦ M`, a scalar `c` acting on `M` as `c • 𝟙`; a functor
of two variables `F` out of the line and `D` factors through it by the functor
`F (⋆, -)`. -/
noncomputable def lineTensor : DeligneTensorProduct k (SingleObj k) D D where
  tensor := SingleObj.scalarFunctor k D
  tensor_left _ := ⟨inferInstanceAs (𝟭 D).Additive, inferInstanceAs ((𝟭 D).Linear k),
    inferInstanceAs (PreservesFiniteColimits (𝟭 D))⟩
  tensor_right M :=
    have := SingleObj.scalarFunctor_flip_obj_additive (k := k) M
    have := SingleObj.scalarFunctor_flip_obj_linear (k := k) M
    ⟨inferInstance, inferInstance, SingleObj.preservesFiniteColimits_of_linear _⟩
  essSurj A _ _ _ F hF hF' := by
    obtain ⟨h₁, h₂, -⟩ := hF (SingleObj.star k)
    refine ⟨F.obj (SingleObj.star k), hF _, ⟨NatIso.ofComponents
      (fun _ => Functor.leftUnitor (F.obj (SingleObj.star k))) fun {X Y} f => ?_⟩⟩
    ext M
    obtain ⟨h₃, h₄, -⟩ := hF' M
    have e := SingleObj.map_eq_smul_id (F.flip.obj M) f
    change (F.obj (SingleObj.star k)).map (SingleObj.scalar f • 𝟙 M) ≫ 𝟙 _ =
      𝟙 _ ≫ (F.map f).app M
    rw [Functor.map_smul, Functor.map_id, Category.comp_id, Category.id_comp]
    exact e.symm
  fullyFaithful A _ _ _ G G' hG hG' := by
    refine ⟨fun θ θ' e => ?_, fun β => ⟨⟨fun M => (β.app (SingleObj.star k)).app M,
      fun {M N} f => (β.app (SingleObj.star k)).naturality f⟩, ?_⟩⟩
    · ext M
      exact congrArg (fun t => (t.app (SingleObj.star k)).app M) e
    · ext X M
      rfl

/-- The line tensored with `D` is `D`: there is a Deligne tensor product of the one-object
category `{k}` with a `k`-linear abelian category `D` whose underlying category is `D` and
whose tensor functor sends `(⋆, M)` to `M` and a scalar `c` to `c • 𝟙`. -/
theorem exists_tensor_singleObj :
    ∃ d : DeligneTensorProduct k (SingleObj k) D D,
      d.tensor.obj (SingleObj.star k) = 𝟭 D ∧
        ∀ (c : SingleObj.star k ⟶ SingleObj.star k) (M : D),
          (d.tensor.map c).app M =
            SingleObj.scalar c • 𝟙 ((d.tensor.obj (SingleObj.star k)).obj M) :=
  ⟨lineTensor k D, rfl, fun _ _ => rfl⟩

/-- The line tensored with the category of all vector spaces is the category of all vector
spaces, with `(⋆, M) ↦ M`. -/
theorem exists_tensor_singleObj_moduleCat :
    ∃ d : DeligneTensorProduct k (SingleObj k) (ModuleCat.{w} k) (ModuleCat.{w} k),
      ∀ M : ModuleCat.{w} k, (d.tensor.obj (SingleObj.star k)).obj M = M :=
  ⟨lineTensor k (ModuleCat.{w} k), fun _ => rfl⟩

end Line

section DeligneExamples

variable (k : Type w) [Field k]

/-- `Vect ⊠ Vect = Vect`: the tensor product of finite-dimensional vector spaces is the
tensor functor of a Deligne tensor product of the category of finite-dimensional vector
spaces with itself. -/
theorem exists_tensor_fgModuleCat :
    ∃ d : DeligneTensorProduct k (FGModuleCat.{w} k) (FGModuleCat.{w} k) (FGModuleCat.{w} k),
      d.tensor = Functor.curry.obj (tensor (FGModuleCat.{w} k)) :=
  (isDeligneTensorProduct_iff _).1
    (TensorCat.DeligneTensorSanity.isDeligneTensorProduct_tensor_fgModuleCat k)

/-- The tensor product of two finite-dimensional algebras is a Noetherian ring, so that its
finitely generated modules form an abelian category. -/
theorem isNoetherianRing_tensorProduct (A B : Type v) [Ring A] [Ring B] [Algebra k A]
    [Algebra k B] [Module.Finite k A] [Module.Finite k B] : IsNoetherianRing (A ⊗[k] B) :=
  IsNoetherianRing.of_finite k _

attribute [local instance] isNoetherianRing_tensorProduct

/-- Module categories: for finite-dimensional algebras `A` and `B` over `k`, the finitely
generated modules over `A ⊗ B` are a Deligne tensor product of those over `A` and those
over `B`, by a tensor functor that sends the pair of regular modules to the regular
module. -/
theorem exists_tensor_fgModuleCat_algebra (A B : Type v) [Ring A] [Ring B] [Algebra k A]
    [Algebra k B] [Module.Finite k A] [Module.Finite k B] :
    ∃ d : DeligneTensorProduct k (FGModuleCat.{v} A) (FGModuleCat.{v} B)
        (FGModuleCat.{v} (A ⊗[k] B)),
      Nonempty ((d.tensor.obj (FGModuleCat.of A A)).obj (FGModuleCat.of B B) ≅
        FGModuleCat.of (A ⊗[k] B) (A ⊗[k] B)) := by
  obtain ⟨T, i, hT⟩ := TensorCat.DeligneTensorSanity.exists_isDeligneTensorProduct_fgModuleCat
    k A B
  exact ⟨ofIsDeligneTensorProduct hT, i⟩

/-- The enveloping algebra mirrors the enveloping category: for a finite-dimensional algebra
`A`, the finitely generated modules over its enveloping algebra `A ⊗ Aᵐᵒᵖ` are a Deligne
tensor product of the modules over `A` and the modules over the opposite algebra. -/
theorem exists_tensor_fgModuleCat_envelopingAlgebra (A : Type v) [Ring A] [Algebra k A]
    [Module.Finite k A] :
    ∃ d : DeligneTensorProduct k (FGModuleCat.{v} A) (FGModuleCat.{v} Aᵐᵒᵖ)
        (FGModuleCat.{v} (Algebra.EnvelopingAlgebra k A)),
      Nonempty ((d.tensor.obj (FGModuleCat.of A A)).obj (FGModuleCat.of Aᵐᵒᵖ Aᵐᵒᵖ) ≅
        FGModuleCat.of (Algebra.EnvelopingAlgebra k A) (Algebra.EnvelopingAlgebra k A)) :=
  exists_tensor_fgModuleCat_algebra k A Aᵐᵒᵖ

/-- No category all of whose objects are zero objects is `Vect ⊠ Vect`: the tensor product
of the ground field with itself is not zero. -/
theorem isEmpty_deligneTensorProduct_fgModuleCat_of_isZero {P : Type (w + 1)}
    [Category.{w} P] [Abelian P] [Linear k P] (hP : ∀ X : P, IsZero X) :
    IsEmpty (DeligneTensorProduct k (FGModuleCat.{w} k) (FGModuleCat.{w} k) P) := by
  refine ⟨fun d => ?_⟩
  have hT := TensorCat.fgModuleCat_isRightExactBilinear_curry_tensor k
  have : Simple (FGModuleCat.of k k) := TensorCat.fgModuleCat_simple_field
  refine not_isZero_tensor_obj_obj d (Functor.curry.obj (tensor (FGModuleCat.{w} k)))
    (fun X => (isRightExactLinear_iff_tensorCat k _).2 (hT.1 X))
    (fun Y => (isRightExactLinear_iff_tensorCat k _).2 (hT.2 Y))
    (X := 𝟙_ (FGModuleCat.{w} k)) (Y := 𝟙_ (FGModuleCat.{w} k)) (fun h0 => ?_) (hP _)
  exact Simple.not_isZero (FGModuleCat.of k k)
    (h0.of_iso (λ_ (𝟙_ (FGModuleCat.{w} k))).symm)

/-- For vector spaces the Deligne tensor product agrees with the Deligne product in the
form of a completion under direct sums (`TensorCat.IsDeligneProduct`): a functor
`Vect × Vect → E` has that property exactly when its curried form is the tensor functor of
a Deligne tensor product. -/
theorem isDeligneProduct_iff_vect {E : Type (w + 1)} [Category.{w} E] [Abelian E]
    [Linear k E] (T : FGModuleCat.{w} k × FGModuleCat.{w} k ⥤ E) :
    TensorCat.IsDeligneProduct k T ↔
      ∃ d : DeligneTensorProduct k (FGModuleCat.{w} k) (FGModuleCat.{w} k) E,
        d.tensor = Functor.curry.obj T :=
  (TensorCat.DeligneTensorSanity.isDeligneProduct_iff_isDeligneTensorProduct_vect k T).trans
    (isDeligneTensorProduct_iff _)

end DeligneExamples

section Enveloping

variable {k : Type w} [Field k]
variable {T : Type u₁} [Category.{v₁} T] [Preadditive T] [Linear k T] [MonoidalCategory T]
  [MonoidalPreadditive T] [MonoidalLinear k T]
variable {P : Type u₃} [Category.{v₃} P] [Abelian P] [Linear k P] [MonoidalCategory P]
  [MonoidalPreadditive P] [MonoidalLinear k P]

/-- The multiplication of the enveloping category on the objects `X ⊠ Y`: the first factors
are multiplied in the order of `T` and the second factors in the opposite order,
`(X ⊠ Y) ⊗ (X' ⊠ Y') ≅ (X ⊗ X') ⊠ (Y' ⊗ Y)`. -/
theorem nonempty_tensor_obj_obj_iso (E : EnvelopingCategory k T P) (X Y X' Y' : T) :
    Nonempty ((E.tensor.obj X).obj Y ⊗ (E.tensor.obj X').obj Y' ≅
      (E.tensor.obj (X ⊗ X')).obj (Y' ⊗ Y)) :=
  letI := E.tensorMonoidal
  ⟨Functor.Monoidal.μIso (Functor.prod (𝟭 T) (unmopFunctor T) ⋙ Functor.uncurry.obj E.tensor)
    (X, MonoidalOpposite.mop Y) (X', MonoidalOpposite.mop Y')⟩

/-- The comparison map `(X ⊠ Y) ⊗ (X' ⊠ Y') ⟶ (X ⊗ X') ⊠ (Y' ⊗ Y)` of an enveloping category is
natural in the first factor of the second object, and there the order of `T` is kept: a
morphism `f` out of `X'` is carried to `X ◁ f`, on the right of `X`. -/
theorem μ_natural_fst (E : EnvelopingCategory k T P) (X Y Y' : T) {X' W' : T} (f : X' ⟶ W') :
    (E.tensor.obj X).obj Y ◁ (E.tensor.map f).app Y' ≫
        Functor.LaxMonoidal.μ (self := E.tensorMonoidal.toLaxMonoidal)
          (Functor.prod (𝟭 T) (unmopFunctor T) ⋙ Functor.uncurry.obj E.tensor)
          (X, MonoidalOpposite.mop Y) (W', MonoidalOpposite.mop Y') =
      Functor.LaxMonoidal.μ (self := E.tensorMonoidal.toLaxMonoidal)
          (Functor.prod (𝟭 T) (unmopFunctor T) ⋙ Functor.uncurry.obj E.tensor)
          (X, MonoidalOpposite.mop Y) (X', MonoidalOpposite.mop Y') ≫
        (E.tensor.map (X ◁ f)).app (Y' ⊗ Y) := by
  let _ := E.tensorMonoidal
  have h := Functor.LaxMonoidal.μ_natural_right
    (Functor.prod (𝟭 T) (unmopFunctor T) ⋙ Functor.uncurry.obj E.tensor)
    (X, MonoidalOpposite.mop Y)
    (show (X', MonoidalOpposite.mop Y') ⟶ (W', MonoidalOpposite.mop Y') from (f, (𝟙 Y').mop))
  simp only [Functor.comp_obj, Functor.prod_obj, Functor.id_obj, Functor.uncurry_obj_obj,
    prodMonoidal_tensorObj, Functor.comp_map, Functor.prod_map, Functor.id_map, unmopFunctor_map,
    Quiver.Hom.unmop_mop, Functor.uncurry_obj_map, prodMonoidal_whiskerLeft, unmop_whiskerLeft,
    id_whiskerRight] at h
  have e₁ : (E.tensor.obj W').map (𝟙 Y') = 𝟙 _ := Functor.map_id _ _
  have e₂ : (E.tensor.obj (X ⊗ W')).map (𝟙 (Y' ⊗ Y)) = 𝟙 _ := Functor.map_id _ _
  erw [e₁, e₂] at h
  erw [Category.comp_id, Category.comp_id] at h
  exact h

/-- The comparison map of an enveloping category is natural in the second factor of the second
object, and there the order of `T` is reversed: a morphism `g` out of `Y'` is carried to
`g ▷ Y`, on the left of `Y`. -/
theorem μ_natural_snd (E : EnvelopingCategory k T P) (X Y X' : T) {Y' Z' : T} (g : Y' ⟶ Z') :
    (E.tensor.obj X).obj Y ◁ (E.tensor.obj X').map g ≫
        Functor.LaxMonoidal.μ (self := E.tensorMonoidal.toLaxMonoidal)
          (Functor.prod (𝟭 T) (unmopFunctor T) ⋙ Functor.uncurry.obj E.tensor)
          (X, MonoidalOpposite.mop Y) (X', MonoidalOpposite.mop Z') =
      Functor.LaxMonoidal.μ (self := E.tensorMonoidal.toLaxMonoidal)
          (Functor.prod (𝟭 T) (unmopFunctor T) ⋙ Functor.uncurry.obj E.tensor)
          (X, MonoidalOpposite.mop Y) (X', MonoidalOpposite.mop Y') ≫
        (E.tensor.obj (X ⊗ X')).map (g ▷ Y) := by
  let _ := E.tensorMonoidal
  have h := Functor.LaxMonoidal.μ_natural_right
    (Functor.prod (𝟭 T) (unmopFunctor T) ⋙ Functor.uncurry.obj E.tensor)
    (X, MonoidalOpposite.mop Y)
    (show (X', MonoidalOpposite.mop Y') ⟶ (X', MonoidalOpposite.mop Z') from (𝟙 X', g.mop))
  simp only [Functor.comp_obj, Functor.prod_obj, Functor.id_obj, Functor.uncurry_obj_obj,
    prodMonoidal_tensorObj, Functor.comp_map, Functor.prod_map, Functor.id_map, unmopFunctor_map,
    Quiver.Hom.unmop_mop, Functor.uncurry_obj_map, Functor.map_id, NatTrans.id_app,
    Category.id_comp, prodMonoidal_whiskerLeft, whiskerLeft_id, unmop_whiskerLeft] at h
  exact h

/-- The unit object of the enveloping category is `𝟙 ⊠ 𝟙`. -/
theorem nonempty_tensor_unit_iso (E : EnvelopingCategory k T P) :
    Nonempty ((E.tensor.obj (𝟙_ T)).obj (𝟙_ T) ≅ 𝟙_ P) :=
  letI := E.tensorMonoidal
  ⟨(Functor.Monoidal.εIso
    (Functor.prod (𝟭 T) (unmopFunctor T) ⋙ Functor.uncurry.obj E.tensor)).symm⟩

/-- If the unit object of `T` is a zero object, so is the unit object of its enveloping
category. -/
theorem isZero_unit_of_isZero_unit (E : EnvelopingCategory k T P) (h : IsZero (𝟙_ T)) :
    IsZero (𝟙_ P) := by
  obtain ⟨i⟩ := nonempty_tensor_unit_iso E
  exact (isZero_tensor_obj_obj E.toDeligneTensorProduct (Or.inl h)).of_iso i.symm

/-- The tensor product of an enveloping category is right exact in each variable: tensoring
with an object on either side preserves epimorphisms. -/
theorem epi_whisker (E : EnvelopingCategory k T P) (X : P) {Y Z : P} (f : Y ⟶ Z) [Epi f] :
    Epi (X ◁ f) ∧ Epi (f ▷ X) := by
  obtain ⟨-, -, h⟩ := E.tensorLeft_rightExact X
  obtain ⟨-, -, h'⟩ := E.tensorRight_rightExact X
  have := preservesEpimorphisms_of_preservesColimitsOfShape (tensorLeft X)
  have := preservesEpimorphisms_of_preservesColimitsOfShape (tensorRight X)
  exact ⟨inferInstanceAs (Epi ((tensorLeft X).map f)),
    inferInstanceAs (Epi ((tensorRight X).map f))⟩

/-- In an enveloping category the product commutes with cokernels in the second variable:
`X ⊗ coker f ≅ coker (X ◁ f)`, compatibly with the projections. -/
theorem whiskerLeft_cokernel_π (E : EnvelopingCategory k T P) (X : P) {Y Z : P} (f : Y ⟶ Z) :
    X ◁ cokernel.π f ≫ (cokernelIso k (E.tensorLeft_rightExact X) f).hom =
      cokernel.π (X ◁ f) :=
  map_π_cokernelIso_hom k (E.tensorLeft_rightExact X) f

/-- In an enveloping category the product commutes with cokernels in the first variable:
`coker f ⊗ X ≅ coker (f ▷ X)`, compatibly with the projections. -/
theorem whiskerRight_cokernel_π (E : EnvelopingCategory k T P) (X : P) {Y Z : P} (f : Y ⟶ Z) :
    cokernel.π f ▷ X ≫ (cokernelIso k (E.tensorRight_rightExact X) f).hom =
      cokernel.π (f ▷ X) :=
  map_π_cokernelIso_hom k (E.tensorRight_rightExact X) f

end Enveloping

section Vect

variable (k : Type w) [Field k]

/-- The enveloping category of the category of finite-dimensional vector spaces is that
category itself, `Vect ⊠ Vectᵐᵒ = Vect`: the tensor functor is the tensor product
`(X, Y) ↦ X ⊗ Y`, which is monoidal as a functor on `Vect × Vectᴹᵒᵖ` through the
symmetry. -/
noncomputable def vectEnveloping :
    EnvelopingCategory k (FGModuleCat.{w} k) (FGModuleCat.{w} k) where
  toDeligneTensorProduct := ofIsDeligneTensorProduct
    (TensorCat.DeligneTensorSanity.isDeligneTensorProduct_tensor_fgModuleCat k)
  tensorMonoidal := Functor.Monoidal.transport
    (show Functor.prod (𝟭 (FGModuleCat.{w} k)) (unmopFunctor _) ⋙ tensor (FGModuleCat.{w} k) ≅ _
      from Functor.isoWhiskerLeft _
        (Functor.currying.counitIso.app (tensor (FGModuleCat.{w} k))).symm)
  tensorLeft_rightExact _ := ⟨inferInstance, inferInstance, inferInstance⟩
  tensorRight_rightExact X := ⟨inferInstance, inferInstance,
    preservesFiniteColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight X)⟩

/-- The tensor functor of `vectEnveloping` is the tensor product of vector spaces. -/
theorem vectEnveloping_tensor_obj_obj (X Y : FGModuleCat.{w} k) :
    ((vectEnveloping k).tensor.obj X).obj Y = X ⊗ Y :=
  rfl

/-- The monoidal structure of the tensor functor of `vectEnveloping`, as a functor on
`Vect × Vectᴹᵒᵖ`: the comparison map from `(X ⊗ Y) ⊗ (X' ⊗ Y')` to `(X ⊗ X') ⊗ (Y' ⊗ Y)`
exchanges the two middle factors and then the last two, so that the second factors are
multiplied in the opposite order. -/
theorem vectEnveloping_μ (X Y X' Y' : FGModuleCat.{w} k) :
    Functor.LaxMonoidal.μ (self := (vectEnveloping k).tensorMonoidal.toLaxMonoidal)
        (Functor.prod (𝟭 (FGModuleCat.{w} k)) (unmopFunctor _) ⋙
          Functor.uncurry.obj (vectEnveloping k).tensor) (X, MonoidalOpposite.mop Y)
          (X', MonoidalOpposite.mop Y') =
      tensorμ X Y X' Y' ≫ (X ⊗ X') ◁ (β_ Y Y').hom := by
  refine (Functor.Monoidal.transport_μ _ _ _).trans ?_
  simp only [Functor.LaxMonoidal.comp_μ, tensor_μ]
  change (𝟙 (X ⊗ Y) ⊗ₘ 𝟙 (X' ⊗ Y')) ≫
    (tensorμ X Y X' Y' ≫ (𝟙 (X ⊗ X') ⊗ₘ (β_ Y Y').hom)) ≫ 𝟙 _ = _
  rw [id_tensorHom_id, Category.id_comp, Category.comp_id, id_tensorHom]

/-- On vectors, the multiplication of `vectEnveloping` sends `(x ⊗ y) ⊗ (x' ⊗ y')` to
`(x ⊗ x') ⊗ (y' ⊗ y)`. -/
theorem vectEnveloping_μ_apply {X Y X' Y' : FGModuleCat.{w} k} (x : X) (y : Y) (x' : X')
    (y' : Y') :
    (Functor.LaxMonoidal.μ (self := (vectEnveloping k).tensorMonoidal.toLaxMonoidal)
        (Functor.prod (𝟭 (FGModuleCat.{w} k)) (unmopFunctor _) ⋙
          Functor.uncurry.obj (vectEnveloping k).tensor) (X, MonoidalOpposite.mop Y)
          (X', MonoidalOpposite.mop Y')).hom.hom ((x ⊗ₜ[k] y) ⊗ₜ[k] (x' ⊗ₜ[k] y')) =
      (x ⊗ₜ[k] x') ⊗ₜ[k] (y' ⊗ₜ[k] y) := by
  rw [vectEnveloping_μ]
  rfl

/-- `Vect ⊠ Vectᵐᵒ = Vect`: the category of finite-dimensional vector spaces is an
enveloping category of itself, with tensor functor the tensor product. -/
theorem exists_envelopingCategory_fgModuleCat :
    ∃ E : EnvelopingCategory k (FGModuleCat.{w} k) (FGModuleCat.{w} k),
      ∀ X Y : FGModuleCat.{w} k, (E.tensor.obj X).obj Y = X ⊗ Y :=
  ⟨vectEnveloping k, fun _ _ => rfl⟩

/-- No monoidal category all of whose objects are zero objects is the enveloping category
of the category of finite-dimensional vector spaces. -/
theorem isEmpty_envelopingCategory_fgModuleCat_of_isZero {P : Type (w + 1)}
    [Category.{w} P] [Abelian P] [Linear k P] [MonoidalCategory P] [MonoidalPreadditive P]
    [MonoidalLinear k P] (hP : ∀ X : P, IsZero X) :
    IsEmpty (EnvelopingCategory k (FGModuleCat.{w} k) P) :=
  ⟨fun E => (isEmpty_deligneTensorProduct_fgModuleCat_of_isZero k hP).false
    E.toDeligneTensorProduct⟩

end Vect

end CategoryTheory.EnvelopingSanity

namespace CategoryTheory.SerreSanity

open CategoryTheory CategoryTheory.Limits ComplementaryLemmas

universe v u v₁ u₁ v₂ u₂

section

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]

/-- A Serre functor is additive on morphisms. -/
theorem map_add (S : SerreFunctor k C) {X Y : C} (f g : X ⟶ Y) :
    S.functor.map (f + g) = S.functor.map f + S.functor.map g := by
  refine (S.serreIso (S.functor.obj X) Y).injective (LinearMap.ext fun u => ?_)
  have h (a : X ⟶ Y) := S.naturality (𝟙 (S.functor.obj X)) a (𝟙 _) u
  simp only [Category.id_comp, Category.comp_id] at h
  rw [_root_.map_add, LinearMap.add_apply, h, h, h, Preadditive.add_comp, _root_.map_add]

/-- A Serre functor commutes with scalars. -/
theorem map_smul (S : SerreFunctor k C) {X Y : C} (c : k) (f : X ⟶ Y) :
    S.functor.map (c • f) = c • S.functor.map f := by
  refine (S.serreIso (S.functor.obj X) Y).injective (LinearMap.ext fun u => ?_)
  have h (a : X ⟶ Y) := S.naturality (𝟙 (S.functor.obj X)) a (𝟙 _) u
  simp only [Category.id_comp, Category.comp_id] at h
  rw [_root_.map_smul, LinearMap.smul_apply, h, h, Linear.smul_comp, _root_.map_smul]

/-- The spaces of morphisms of a linear category with a Serre functor are finite-dimensional:
they are isomorphic to their double duals. -/
theorem finite_hom (S : SerreFunctor k C) (X Y : C) : Module.Finite k (X ⟶ Y) := by
  have e₁ : (X ⟶ Y) ≃ₗ[k] (S.functor.obj X ⟶ S.functor.obj Y) :=
    have := S.isEquivalence
    { (Functor.FullyFaithful.ofFullyFaithful S.functor).homEquiv with
      map_add' := map_add S
      map_smul' := map_smul S }
  have e : (X ⟶ Y) ≃ₗ[k] Module.Dual k (Module.Dual k (X ⟶ Y)) :=
    e₁ ≪≫ₗ S.serreIso _ _ ≪≫ₗ (S.serreIso Y X).symm.dualMap
  by_contra h
  have h₁ : Cardinal.aleph0 ≤ Module.rank k (X ⟶ Y) :=
    not_lt.1 fun h' => h (Module.rank_lt_aleph0_iff.1 h')
  have h₂ := lift_rank_lt_rank_dual h₁
  have h₃ := lift_rank_lt_rank_dual ((Cardinal.aleph0_le_lift.2 h₁).trans h₂.le)
  have h₄ := e.lift_rank_eq
  rw [Cardinal.lift_id'.{u, v₁}] at h₃
  rw [Cardinal.lift_umax.{v₁, u}, Cardinal.lift_id'.{v₁, u}] at h₄
  exact (h₂.trans h₃).ne h₄

/-- A linear category has at most one Serre functor, up to isomorphism. -/
theorem nonempty_iso (S S' : SerreFunctor k C) : Nonempty (S.functor ≅ S'.functor) := by
  have key {X X' Y Y' : C} (f : X' ⟶ X) (g : Y ⟶ Y') (h : X ⟶ S.functor.obj Y) :
      (S'.serreIso X' Y').symm (S.serreIso X' Y' (f ≫ h ≫ S.functor.map g)) =
        f ≫ (S'.serreIso X Y).symm (S.serreIso X Y h) ≫ S'.functor.map g := by
    refine (S'.serreIso X' Y').injective (LinearMap.ext fun u => ?_)
    rw [LinearEquiv.apply_symm_apply, S.naturality, S'.naturality, LinearEquiv.apply_symm_apply]
  refine ⟨Functor.fullyFaithfulCancelRight yoneda (NatIso.ofComponents (fun Y =>
    NatIso.ofComponents (fun X => (S.serreIso X.unop Y ≪≫ₗ
      (S'.serreIso X.unop Y).symm).toEquiv.toIso) fun f => ?_) fun g => ?_)⟩
  · ext h
    simpa using key f.unop (𝟙 Y) h
  · ext X h
    simpa using key (𝟙 X.unop) g h

/-- The isomorphism of a Serre functor is natural in the first object. -/
theorem serreIso_comp (S : SerreFunctor k C) {X X' Y : C} (f : X' ⟶ X) (h : X ⟶ S.functor.obj Y)
    (u : Y ⟶ X') : S.serreIso X' Y (f ≫ h) u = S.serreIso X Y h (u ≫ f) := by
  simpa using S.naturality f (𝟙 Y) h u

/-- The isomorphism of a Serre functor is natural in the second object. -/
theorem serreIso_comp_map (S : SerreFunctor k C) {X Y Y' : C} (g : Y ⟶ Y')
    (h : X ⟶ S.functor.obj Y) (u : Y' ⟶ X) :
    S.serreIso X Y' (h ≫ S.functor.map g) u = S.serreIso X Y h (g ≫ u) := by
  simpa using S.naturality (𝟙 X) g h u

/-- If `E` has a right adjoint `F`, then `T ⋙ F ⋙ S⁻¹` is left adjoint to `E`, where `S` and `T`
are Serre functors of the source and the target of `E`. -/
theorem nonempty_leftAdjoint {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D]
    (S : SerreFunctor k C) (T : SerreFunctor k D) {E : C ⥤ D} [E.Additive] [E.Linear k]
    {F : D ⥤ C} (adj : E ⊣ F) :
    have := S.isEquivalence
    Nonempty (T.functor ⋙ F ⋙ S.functor.inv ⊣ E) := by
  have := S.isEquivalence
  have hD := finite_hom T
  let e₁ (Z M : C) : (S.functor.inv.obj Z ⟶ M) ≃ (Z ⟶ S.functor.obj M) :=
    S.functor.asEquivalence.symm.toAdjunction.homEquiv Z M
  let e₂ (M : C) (N : D) : (M ⟶ F.obj N) ≃ₗ[k] (E.obj M ⟶ N) :=
    { (adj.homEquiv M N).symm with
      map_add' := fun f g => by simp [Adjunction.homEquiv_counit, E.map_add]
      map_smul' := fun c f => by simp [Adjunction.homEquiv_counit, E.map_smul] }
  let e (N : D) (M : C) : (S.functor.inv.obj (F.obj (T.functor.obj N)) ⟶ M) ≃ (N ⟶ E.obj M) :=
    (e₁ _ M).trans ((S.serreIso _ M) ≪≫ₗ (e₂ M (T.functor.obj N)).symm.dualMap ≪≫ₗ
      (T.serreIso (E.obj M) N).symm.dualMap ≪≫ₗ (Module.evalEquiv k (N ⟶ E.obj M)).symm).toEquiv
  have spec {N : D} {M : C} (φ : S.functor.inv.obj (F.obj (T.functor.obj N)) ⟶ M)
      (w : E.obj M ⟶ T.functor.obj N) : T.serreIso (E.obj M) N w (e N M φ) =
        S.serreIso _ M (e₁ _ M φ) (adj.homEquiv _ _ w) := by
    refine (Module.apply_evalEquiv_symm_apply k _ (T.serreIso (E.obj M) N w) _).trans ?_
    exact congrArg (fun w => S.serreIso _ M (e₁ _ M φ) (adj.homEquiv _ _ w))
      ((T.serreIso (E.obj M) N).symm_apply_apply w)
  have ext {N : D} {M : C} {v v' : N ⟶ E.obj M}
      (h : ∀ w, T.serreIso (E.obj M) N w v = T.serreIso (E.obj M) N w v') : v = v' :=
    (Module.evalEquiv k _).injective (LinearMap.ext fun χ => by
      obtain ⟨w, rfl⟩ := (T.serreIso (E.obj M) N).surjective χ
      exact h w)
  refine ⟨Adjunction.mkOfHomEquiv
    { homEquiv := e
      homEquiv_naturality_left_symm := fun {N' N M} f g => ?_
      homEquiv_naturality_right := fun {N M M'} φ g => ext fun w => ?_ }⟩
  · rw [Equiv.symm_apply_eq]
    refine ext fun w => ?_
    obtain ⟨φ, rfl⟩ := (e N M).surjective g
    rw [spec, Equiv.symm_apply_apply]
    have h₁ : e₁ _ M ((T.functor ⋙ F ⋙ S.functor.inv).map f ≫ φ) =
        F.map (T.functor.map f) ≫ e₁ _ M φ := Adjunction.homEquiv_naturality_left _ _ _
    rw [h₁, serreIso_comp, ← Adjunction.homEquiv_naturality_right, ← spec, serreIso_comp_map]
  · have h₁ : e₁ _ M' (φ ≫ g) = e₁ _ M φ ≫ S.functor.map g :=
      Adjunction.homEquiv_naturality_right _ _ _
    rw [spec, h₁, serreIso_comp_map, ← Adjunction.homEquiv_naturality_left, ← spec, serreIso_comp]

/-- A Calabi–Yau structure amounts to a trace on the endomorphisms of each object, symmetric and
non-degenerate on the morphisms between any two objects. -/
theorem nonempty_calabiYauStructure_iff : Nonempty (CalabiYauStructure k C) ↔
    ∃ t : ∀ X : C, (X ⟶ X) →ₗ[k] k,
      (∀ {X Y : C} (h : X ⟶ Y) (u : Y ⟶ X), t X (h ≫ u) = t Y (u ≫ h)) ∧
        ∀ X Y : C, Function.Bijective fun h : X ⟶ Y => t X ∘ₗ Linear.leftComp k X h := by
  constructor
  · rintro ⟨S, φ⟩
    have h₁ {X Y : C} (h : X ⟶ Y) (u : Y ⟶ X) :
        S.serreIso X X ((h ≫ u) ≫ φ.inv.app X) (𝟙 X) = S.serreIso X Y (h ≫ φ.inv.app Y) u := by
      rw [Category.assoc, ← Functor.id_map u, φ.inv.naturality, ← Category.assoc,
        serreIso_comp_map, Functor.id_map, Category.comp_id]
    refine ⟨fun X => (LinearMap.applyₗ (𝟙 X)) ∘ₗ (S.serreIso X X).toLinearMap ∘ₗ
      Linear.rightComp k X (φ.inv.app X), fun {X Y} h u => (h₁ h u).trans ?_, fun X Y => ?_⟩
    · rw [← Category.id_comp u, ← serreIso_comp, Category.id_comp, ← Category.assoc]
      rfl
    · have h₂ : (fun h : X ⟶ Y => LinearMap.applyₗ (𝟙 X) ∘ₗ (S.serreIso X X).toLinearMap ∘ₗ
          Linear.rightComp k X (φ.inv.app X) ∘ₗ Linear.leftComp k X h) =
          fun h => S.serreIso X Y (h ≫ (φ.symm.app Y).hom) :=
        funext fun h => LinearMap.ext fun u => h₁ h u
      exact h₂ ▸ (S.serreIso X Y).bijective.comp (Iso.homToEquiv (φ.symm.app Y)).bijective
  · rintro ⟨t, ht, hb⟩
    exact ⟨
      { serre :=
          { functor := 𝟭 C
            serreIso := fun X Y => LinearEquiv.ofBijective
              { toFun := fun h : X ⟶ Y => t X ∘ₗ Linear.leftComp k X h
                map_add' := fun h h' => LinearMap.ext fun u => by simp
                map_smul' := fun c h => LinearMap.ext fun u => by simp } (hb X Y)
            naturality := fun f g h u => by
              simp only [LinearEquiv.ofBijective_apply]
              show t _ ((f ≫ h ≫ g) ≫ u) = t _ (h ≫ g ≫ u ≫ f)
              rw [Category.assoc, ht, Category.assoc, Category.assoc] }
        trivialization := Iso.refl _ }⟩

/-- The category of all vector spaces over a field has no Serre functor, since it has spaces of
morphisms of infinite dimension. -/
theorem isEmpty_serreFunctor_moduleCat : IsEmpty (SerreFunctor k (ModuleCat.{u} k)) where
  false S := by
    have := finite_hom S (ModuleCat.of k k) (ModuleCat.of k (ℕ →₀ k))
    have e : (ModuleCat.of k k ⟶ ModuleCat.of k (ℕ →₀ k)) ≃ₗ[k] (ℕ →₀ k) :=
      ModuleCat.homLinearEquiv ≪≫ₗ LinearMap.ringLmapEquivSelf k k _
    have := Module.Finite.equiv e
    exact not_finite_iff_infinite.2 (inferInstance : Infinite ℕ)
      (Module.Finite.finite_basis (Finsupp.basisSingleOne (R := k)))

end

section Representations

variable {k : Type u} [Field k] {G : Type v} [Group G] [Finite G] (hG : (Nat.card G : k) ≠ 0)

/-- For a finite group `G` whose order is invertible in the field `k`, the identity is a Serre
functor of the category of finite-dimensional representations of `G` over `k`. -/
noncomputable def repSerre : SerreFunctor k (FDRep k G) where
  functor := 𝟭 _
  serreIso := TracePairing.duality hG
  naturality := TracePairing.duality_naturality hG

/-- The duality of `repSerre` takes a pair of maps of representations to the trace of their
composite. -/
theorem repSerre_serreIso_apply {X Y : FDRep k G} (h : X ⟶ Y) (u : Y ⟶ X) :
    (repSerre hG).serreIso X Y h u =
      LinearMap.trace k Y (TracePairing.linearMap Y Y (u ≫ h)) :=
  TracePairing.duality_apply hG h u

/-- The category of finite-dimensional representations of a finite group whose order is invertible
has a Calabi–Yau structure, with the identity as Serre functor. -/
noncomputable def repCalabiYau : CalabiYauStructure k (FDRep k G) where
  serre := repSerre hG
  trivialization := Iso.refl _

end Representations

section Steps

variable (k : Type u) [Field k]

/-- The category of steps of a bijection `σ`, with morphisms `ε` from `n` to `σ n` of which two in
a row compose to zero, has a Serre functor that acts by `σ` on objects. -/
theorem exists_serreFunctor_steps {ι : Type v} {σ : ι → ι} (hσ : Function.Bijective σ) :
    ∃ S : SerreFunctor k (Steps k σ), S.functor = stepShift k σ :=
  have := (isEquivalence_stepShift_iff (k := k) hσ.1).2 hσ.2
  ⟨{ functor := stepShift k σ
     serreIso := stepDuality hσ.1
     naturality := stepDuality_naturality hσ.1 }, rfl⟩

/-- The category of steps of the successor of natural numbers has no Serre functor: the functor
`n ↦ n + 1` has the duality of one, but it is not an equivalence. -/
theorem isEmpty_serreFunctor_steps_succ : IsEmpty (SerreFunctor k (Steps k Nat.succ)) where
  false S := by
    have := S.isEquivalence
    obtain ⟨n, hn⟩ : ∃ n, S.functor.obj n = ⟨0⟩ :=
      ⟨_, steps_eq_of_iso (S.functor.objObjPreimageIso ⟨0⟩)⟩
    have h (f : (⟨n.as + 1⟩ : Steps k Nat.succ) ⟶ S.functor.obj n) : f = 0 := by
      have h₀ : (S.functor.obj n).as = 0 := congrArg Steps.as hn
      exact Subtype.ext (TrivSqZeroExt.ext
        (f.2.1 fun e => n.as.succ_ne_zero (e.symm.trans h₀))
        (f.2.2 fun e => (n.as + 1).succ_ne_zero (e.symm.trans h₀)))
    let φ := stepDuality Nat.succ_injective ⟨n.as + 1⟩ n (𝟙 (⟨n.as + 1⟩ : Steps k Nat.succ))
    have hφ : φ = 0 := (S.serreIso ⟨n.as + 1⟩ n).symm.injective ((h _).trans (h _).symm)
    have h₁ := LinearMap.congr_fun hφ ⟨DualNumber.eps, fun _ => rfl, fun e => absurd rfl e⟩
    have h₂ : (DualNumber.eps * 1 : DualNumber k).snd = 0 := h₁
    simp at h₂

/-- The category of steps of the successor of integers has a Serre functor and no Calabi–Yau
structure. -/
theorem isEmpty_calabiYauStructure_steps_succ :
    Nonempty (SerreFunctor k (Steps k Int.succ)) ∧
      IsEmpty (CalabiYauStructure k (Steps k Int.succ)) := by
  have hσ : Function.Bijective Int.succ :=
    ⟨fun m n h => by simpa [Int.succ] using h, fun n => ⟨n - 1, by simp [Int.succ]⟩⟩
  obtain ⟨S, hS⟩ := exists_serreFunctor_steps k hσ
  refine ⟨⟨S⟩, ⟨fun c => ?_⟩⟩
  obtain ⟨e⟩ := nonempty_iso S c.serre
  have h := congrArg Steps.as (steps_eq_of_iso ((e ≪≫ c.trivialization).app ⟨0⟩))
  rw [hS] at h
  exact absurd (show Int.succ 0 = 0 from h) (by decide)

end Steps

end CategoryTheory.SerreSanity
