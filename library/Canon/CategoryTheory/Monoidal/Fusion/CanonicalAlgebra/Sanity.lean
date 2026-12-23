import Canon.CategoryTheory.Monoidal.Fusion.CanonicalAlgebra
import Canon.CategoryTheory.Monoidal.Fusion.ExactPair
import Canon.Lemmas.CategoryTheory.Monoidal.InternalEndConstructions
import Canon.Lemmas.TensorCat.Dual.EnvelopingCanonical
import Canon.Lemmas.TensorCat.VecG.CenterSemisimple
import Canon.Models.EnvelopingVecQDual

/-!
# Tests for the canonical algebra of a tensor category and its Hopf bimodules

The tests are in four groups.

* For any enveloping category `P` of `T` acting on `T`: an action for which there is a canonical
  algebra is additive, linear and right exact in the acting variable; a canonical algebra acts
  on the unit object of `T`, universally among the objects of `P` with a morphism `p ⊙ₗ 𝟙 ⟶ 𝟙`;
  it is unique
  up to an isomorphism of algebras; the morphisms `X ⊠ Y ⟶ A` are the morphisms `X ⊗ Y ⟶ 𝟙`,
  naturally; the internal Hom from the unit object to itself of the old
  definition is one.
* For the finite-dimensional rational vector spaces, whose enveloping category is the category
  itself: the action by the tensor product has a canonical algebra and the trivial action has
  none; the canonical algebras are the algebras isomorphic to the unit object, so that the zero
  algebra is not one.
* For the rational vector spaces graded by the group of order two, as for every finite tensor
  category over a perfect field: there are an enveloping category, the action by tensoring on
  the two sides and a canonical algebra; here the algebra is not isomorphic to the unit object,
  since `δ_g ⊠ δ_g` maps to it for the non-trivial `g`, its regular Hopf bimodule is not
  isomorphic to the unit object either, and the unit object carries no Hopf bimodule at all.
* For the Hopf bimodules of the vector spaces: every one is free, and every morphism of the
  underlying objects is a morphism of Hopf bimodules.
* For Hopf bimodules in general: the laws of the action, the regular and the free ones, the
  free Hopf bimodule on `p` as the value at `p` of a left adjoint of the forgetful functor, and
  the independence of the canonical algebra chosen.
-/

namespace CategoryTheory.CanonicalAlgebraSanity

universe w v₁ u₁ v₃ u₃

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction MonoidalOpposite
  _root_.CategoryTheory.MonObj
open scoped RightMod

section General

variable {k : Type w} [Field k] {T : Type u₁} [Category.{v₁} T] [Preadditive T] [Linear k T]
  [MonoidalCategory T] [MonoidalPreadditive T] [MonoidalLinear k T]
  {P : Type u₃} [Category.{v₃} P] [Abelian P] [Linear k P] [MonoidalCategory P]
  [MonoidalPreadditive P] [MonoidalLinear k P]
  (E : EnvelopingCategory k T P) [MonoidalLeftAction P T]

variable {E} {A : Mon P}

/-- When there is a canonical algebra, `X ⊠ Y` acts on `V` as `(X ⊗ V) ⊗ Y`. -/
theorem nonempty_tensor_action_iso (hA : E.IsCanonicalAlgebra A) (X Y V : T) :
    Nonempty ((E.tensor.obj X).obj Y ⊙ₗ V ≅ (X ⊗ V) ⊗ Y) := by
  obtain ⟨⟨-, φ, -, -⟩, -⟩ := hA
  exact ⟨((φ.app X).app Y).app V⟩

/-- When there is a canonical algebra, `X ⊠ Y` acts on the unit object of `T` as the tensor
product `X ⊗ Y`: acting on the unit object is the tensor product functor. -/
theorem nonempty_tensor_action_unit_iso (hA : E.IsCanonicalAlgebra A) (X Y : T) :
    Nonempty ((E.tensor.obj X).obj Y ⊙ₗ 𝟙_ T ≅ X ⊗ Y) := by
  obtain ⟨i⟩ := nonempty_tensor_action_iso hA X Y (𝟙_ T)
  exact ⟨i ≪≫ whiskerRightIso (ρ_ X) Y⟩

/-- When there is a canonical algebra, the action is additive in the acting variable. -/
theorem actionHomLeft_add (hA : E.IsCanonicalAlgebra A) {p q : P} (f g : p ⟶ q) (V : T) :
    (f + g) ⊵ₗ V = f ⊵ₗ V + g ⊵ₗ V := by
  obtain ⟨⟨hV, -⟩, -⟩ := hA
  obtain ⟨_, -, -⟩ := hV V
  exact (actionRight P V).map_add

/-- When there is a canonical algebra, the action is linear in the acting variable. -/
theorem actionHomLeft_smul (hA : E.IsCanonicalAlgebra A) (a : k) {p q : P} (f : p ⟶ q)
    (V : T) : (a • f) ⊵ₗ V = a • f ⊵ₗ V := by
  obtain ⟨⟨hV, -⟩, -⟩ := hA
  obtain ⟨_, _, -⟩ := hV V
  exact (actionRight P V).map_smul a f

/-- When there is a canonical algebra, the action carries epimorphisms of the acting variable
to epimorphisms. -/
theorem epi_actionHomLeft (hA : E.IsCanonicalAlgebra A) {p q : P} (f : p ⟶ q) [Epi f]
    (V : T) : Epi (f ⊵ₗ V) := by
  obtain ⟨⟨hV, -⟩, -⟩ := hA
  obtain ⟨_, _, _⟩ := hV V
  exact inferInstanceAs (Epi ((actionRight P V).map f))

/-- When the functors `p ↦ p ⊙ₗ V` have right adjoints, the value at the unit object of the right
adjoint of `p ↦ p ⊙ₗ 𝟙`, with the composition as multiplication, is a canonical algebra as soon
as the action is the action by tensoring on the two sides. -/
theorem isCanonicalAlgebra_internalHom_unit [HasInternalHom P T] (h : E.IsNaturalAction) :
    E.IsCanonicalAlgebra (Mon.mk ((internalHomFunctor P (𝟙_ T)).obj (𝟙_ T))) :=
  ⟨h, TensorCat.InternalEnd.ofHasInternalHom P (𝟙_ T), rfl⟩

/-- **The canonical algebra is unique up to isomorphism**: two canonical algebras, for the same
action, are isomorphic as algebras. -/
theorem nonempty_iso_of_isCanonicalAlgebra {A B : Mon P} (hA : E.IsCanonicalAlgebra A)
    (hB : E.IsCanonicalAlgebra B) : Nonempty (A ≅ B) := by
  obtain ⟨-, H, rfl⟩ := hA
  obtain ⟨-, H', rfl⟩ := hB
  obtain ⟨i, -⟩ := H.exists_mon_iso H'
  exact ⟨i⟩

/-- **The canonical algebra acts on the unit object, universally.** A canonical algebra `A` has
an evaluation `A ⊙ₗ 𝟙 ⟶ 𝟙` that is unital and associative for the unit and the multiplication of
`A`, and through which every morphism `p ⊙ₗ 𝟙 ⟶ 𝟙` factors by exactly one morphism `p ⟶ A`. -/
theorem exists_ev_of_isCanonicalAlgebra {A : Mon P} (hA : E.IsCanonicalAlgebra A) :
    ∃ ev : A.X ⊙ₗ 𝟙_ T ⟶ 𝟙_ T, η[A.X] ⊵ₗ 𝟙_ T ≫ ev = (λₗ (𝟙_ T)).hom ∧
      μ[A.X] ⊵ₗ 𝟙_ T ≫ ev = (αₗ A.X A.X (𝟙_ T)).hom ≫ A.X ⊴ₗ ev ≫ ev ∧
      ∀ (p : P) (g : p ⊙ₗ 𝟙_ T ⟶ 𝟙_ T), ∃! f : p ⟶ A.X, f ⊵ₗ 𝟙_ T ≫ ev = g := by
  obtain ⟨-, H, rfl⟩ := hA
  refine ⟨H.ev, H.one_ev, H.mul_ev, fun p g => ⟨H.homEquiv p g, ?_, fun f hf => ?_⟩⟩
  · exact H.toInternalHom.homEquiv_actionHomLeft_comp_ev g
  · apply H.toInternalHom.hom_ext_ev
    rw [hf]
    exact (H.toInternalHom.homEquiv_actionHomLeft_comp_ev g).symm

/-- **The universal property of the canonical algebra.** A canonical algebra `A` has a morphism
`A ⊙ₗ 𝟙 ⟶ 𝟙` through which every morphism `p ⊙ₗ 𝟙 ⟶ 𝟙`, for an object `p` of the enveloping
category, factors by exactly one morphism `p ⟶ A`. -/
theorem existsUnique_hom_of_isCanonicalAlgebra {A : Mon P} (hA : E.IsCanonicalAlgebra A) :
    ∃ ev : A.X ⊙ₗ 𝟙_ T ⟶ 𝟙_ T,
      ∀ (p : P) (g : p ⊙ₗ 𝟙_ T ⟶ 𝟙_ T), ∃! f : p ⟶ A.X, f ⊵ₗ 𝟙_ T ≫ ev = g := by
  obtain ⟨ev, -, -, h⟩ := exists_ev_of_isCanonicalAlgebra hA
  exact ⟨ev, h⟩

/-- **The morphisms from `X ⊠ Y` to the canonical algebra are the morphisms `X ⊗ Y ⟶ 𝟙`.** For a
canonical algebra `A` there are bijections between the morphisms `X ⊠ Y ⟶ A` of the enveloping
category and the morphisms `X ⊗ Y ⟶ 𝟙` of `T`, natural in `X` and `Y`. -/
theorem exists_homEquiv_of_isCanonicalAlgebra {A : Mon P} (hA : E.IsCanonicalAlgebra A) :
    ∃ e : ∀ X Y : T, ((E.tensor.obj X).obj Y ⟶ A.X) ≃ (X ⊗ Y ⟶ 𝟙_ T),
      ∀ {X X' Y Y' : T} (f : X' ⟶ X) (g : Y' ⟶ Y) (a : (E.tensor.obj X).obj Y ⟶ A.X),
        e X' Y' ((E.tensor.map f).app Y' ≫ (E.tensor.obj X).map g ≫ a) =
          (f ⊗ₘ g) ≫ e X Y a := by
  obtain ⟨⟨-, φ, -, -⟩, H, rfl⟩ := hA
  obtain ⟨χ, h1, h2⟩ : ∃ χ : ∀ X Y : T, (X ⊗ 𝟙_ T) ⊗ Y ≅ (E.tensor.obj X).obj Y ⊙ₗ 𝟙_ T,
      (∀ {X X' : T} (f : X' ⟶ X) (Y : T),
        f ▷ 𝟙_ T ▷ Y ≫ (χ X Y).hom = (χ X' Y).hom ≫ (E.tensor.map f).app Y ⊵ₗ 𝟙_ T) ∧
      ∀ (X : T) {Y Y' : T} (g : Y' ⟶ Y),
        (X ⊗ 𝟙_ T) ◁ g ≫ (χ X Y).hom = (χ X Y').hom ≫ (E.tensor.obj X).map g ⊵ₗ 𝟙_ T :=
    ⟨fun X Y => (((φ.app X).app Y).app (𝟙_ T)).symm,
      fun f Y => congrArg (fun t => (t.app Y).app (𝟙_ T)) (φ.inv.naturality f),
      fun X _ _ g => congrArg (fun t => t.app (𝟙_ T)) ((φ.inv.app X).naturality g)⟩
  have h3 : ∀ {X X' Y Y' : T} (f : X' ⟶ X) (g : Y' ⟶ Y),
      (ρ_ X').inv ▷ Y' ≫ f ▷ 𝟙_ T ▷ Y' ≫ (X ⊗ 𝟙_ T) ◁ g = (f ⊗ₘ g) ≫ (ρ_ X).inv ▷ Y := by
    intro X X' Y Y' f g
    rw [← comp_whiskerRight_assoc, ← rightUnitor_inv_naturality, comp_whiskerRight_assoc,
      ← whisker_exchange, MonoidalCategory.tensorHom_def, Category.assoc]
  refine ⟨fun X Y => (H.homEquiv _).symm.trans
    (Iso.homFromEquiv (whiskerRightIso (ρ_ X).symm Y ≪≫ χ X Y)).symm, ?_⟩
  intro X X' Y Y' f g a
  show ((ρ_ X').inv ▷ Y' ≫ (χ X' Y').hom) ≫
      (H.homEquiv _).symm ((E.tensor.map f).app Y' ≫ (E.tensor.obj X).map g ≫ a) =
    (f ⊗ₘ g) ≫ ((ρ_ X).inv ▷ Y ≫ (χ X Y).hom) ≫ (H.homEquiv _).symm a
  rw [TensorCat.InternalHom.homEquiv_symm_apply, TensorCat.InternalHom.homEquiv_symm_apply,
    comp_actionHomLeft, comp_actionHomLeft, Category.assoc, Category.assoc, Category.assoc,
    ← reassoc_of% (h1 f Y'), ← reassoc_of% (h2 X g), reassoc_of% (h3 f g), Category.assoc]

end General

section Vect

open EnvelopingVecQ
open scoped EnvelopingVecQ

attribute [local instance] EnvelopingVecQDual.actionRight_unit_full EnvelopingVecQDual.actionRight_unit_faithful
  EnvelopingVecQDual.isIso_one

/-- For the finite-dimensional rational vector spaces, with the category itself as enveloping
category, the action by the tensor product is the action by tensoring on the two sides. -/
theorem isNaturalAction_envelopingV : envelopingV.IsNaturalAction :=
  ⟨fun W => isRightExactLinear_tensorRight W, bimIso,
    fun X Y X' Y' W => by rw [envelopingV_μ]; exact bim_assoc X Y X' Y' W,
    fun W => by rw [envelopingV_ε]; exact bim_unit W⟩

/-- A canonical algebra of the finite-dimensional rational vector spaces: the internal Hom from
the unit object to itself for the action by the tensor product. -/
theorem isCanonicalAlgebra_envelopingV :
    envelopingV.IsCanonicalAlgebra
      (Mon.mk ((internalHomFunctor V (𝟙_ V)).obj (𝟙_ V))) :=
  isCanonicalAlgebra_internalHom_unit isNaturalAction_envelopingV

/-- A canonical algebra of the finite-dimensional rational vector spaces has dimension one. -/
theorem finrank_of_isCanonicalAlgebra {A : Mon V} (hA : envelopingV.IsCanonicalAlgebra A) :
    Module.finrank ℚ A.X = 1 := by
  obtain ⟨i⟩ := nonempty_iso_of_isCanonicalAlgebra hA isCanonicalAlgebra_envelopingV
  exact (FGModuleCat.isoToLinearEquiv ((Mon.forget V).mapIso i)).finrank_eq.trans
    EnvelopingVecQDual.finrank_A

/-- The unit of a canonical algebra of the finite-dimensional rational vector spaces is an
isomorphism. -/
theorem isIso_one_of_isCanonicalAlgebra {A : Mon V} (hA : envelopingV.IsCanonicalAlgebra A) :
    IsIso η[A.X] := by
  obtain ⟨i⟩ := nonempty_iso_of_isCanonicalAlgebra isCanonicalAlgebra_envelopingV hA
  have h : η[((internalHomFunctor V (𝟙_ V)).obj (𝟙_ V))] ≫ i.hom.hom = η[A.X] := IsMonHom.one_hom i.hom.hom
  rw [← h]
  have : IsIso i.hom.hom := inferInstanceAs (IsIso ((Mon.forget V).map i.hom))
  infer_instance

/-- **The canonical algebra of the vector spaces is the unit object**: a canonical algebra of the
finite-dimensional rational vector spaces is isomorphic, as an algebra, to the unit object with
its algebra structure. -/
theorem nonempty_trivial_iso_of_isCanonicalAlgebra {A : Mon V}
    (hA : envelopingV.IsCanonicalAlgebra A) : Nonempty (Mon.trivial V ≅ A) := by
  have h := isIso_one_of_isCanonicalAlgebra hA
  exact ⟨Mon.mkIso (@asIso _ _ _ _ η[A.X] h) (Category.id_comp _) (by
    show (λ_ (𝟙_ V)).hom ≫ η[A.X] = (η[A.X] ⊗ₘ η[A.X]) ≫ μ[A.X]
    rw [MonoidalCategory.tensorHom_def, ← whisker_exchange, Category.assoc, MonObj.one_mul,
      leftUnitor_naturality])⟩

/-- An algebra on a zero object is not a canonical algebra of the finite-dimensional rational
vector spaces. -/
theorem not_isCanonicalAlgebra_of_isZero {A : Mon V} (h0 : IsZero A.X) :
    ¬ envelopingV.IsCanonicalAlgebra A := by
  intro hA
  have h1 : 𝟙 A.X = 0 := h0.eq_of_src _ _
  have h2 : ∀ x : A.X, x = 0 := fun x =>
    congrArg (fun f : A.X ⟶ A.X => f.hom.hom x) h1
  have : Subsingleton A.X := ⟨fun x y => (h2 x).trans (h2 y).symm⟩
  have h3 := finrank_of_isCanonicalAlgebra hA
  rw [Module.finrank_zero_of_subsingleton] at h3
  exact absurd h3 (by decide)

/-- The trivial action of a monoidal category `C` on a category `D`: every object of `C` acts
as the identity. -/
@[instance_reducible]
def trivialAction (C : Type*) (D : Type*) [Category C] [MonoidalCategory C] [Category D] :
    MonoidalLeftAction C D where
  actionObj _ d := d
  actionHomLeft _ d := 𝟙 d
  actionHomRight _ _ _ f := f
  actionAssocIso _ _ d := Iso.refl d
  actionUnitIso d := Iso.refl d

/-- An action of the finite-dimensional rational vector spaces on themselves that is the trivial
action has no canonical algebra: it is not the action by tensoring on the two sides, since it is
not additive in the acting variable. -/
theorem not_isCanonicalAlgebra_of_eq_trivialAction [i : MonoidalLeftAction V V]
    (hi : i = trivialAction V V) (A : Mon V) : ¬ envelopingV.IsCanonicalAlgebra A := by
  rintro ⟨⟨hV, -⟩, -⟩
  obtain ⟨_, -, -⟩ := hV (𝟙_ V)
  have h : (0 : 𝟙_ V ⟶ 𝟙_ V) ⊵ₗ 𝟙_ V = 0 := (actionRight V (𝟙_ V)).map_zero (𝟙_ V) (𝟙_ V)
  subst hi
  have h' : scal (𝟙 (𝟙_ V)) = scal 0 := congrArg scal h
  simp [scal] at h'

end Vect

section Graded

/-- Over a perfect field every finite tensor category has a canonical algebra, for an enveloping
category with the action by tensoring on the two sides. -/
theorem exists_isCanonicalAlgebra_of_finTensorCat {k : Type} [Field k] [PerfectField k]
    (C : TensorCat.FinTensorCat.{0, 0, 1} k) :
    ∃ (P : Type 1) (_ : Category.{0} P) (_ : Abelian P) (_ : Linear k P)
      (_ : MonoidalCategory P) (_ : MonoidalPreadditive P) (_ : MonoidalLinear k P)
      (_ : MonoidalLeftAction P C.carrier) (V : EnvelopingCategory k C.carrier P) (A : Mon P),
      V.IsCanonicalAlgebra A := by
  obtain ⟨P, i₁, i₂, i₃, i₄, i₅, i₆, i₇, V, A, hA, -, -⟩ :=
    TensorCat.FinTensorCat.exists_isCanonicalAlgebra C
  exact ⟨P, i₁, i₂, i₃, i₄, i₅, i₆, i₇, V, A, hA⟩

open TensorCat in
/-- **The canonical algebra of the rational vector spaces graded by the group of order two is
not the unit object.** It receives a nonzero morphism from `δ_g ⊠ δ_g` for the non-trivial `g`,
and the unit object receives none; it receives none from `δ_g ⊠ δ_1`. -/
theorem exists_isCanonicalAlgebra_vecG_not_iso_unit :
    ∃ (P : Type 1) (_ : Category.{0} P) (_ : Abelian P) (_ : Linear ℚ P)
      (_ : MonoidalCategory P) (_ : MonoidalPreadditive P) (_ : MonoidalLinear ℚ P)
      (_ : MonoidalLeftAction P (VecG ℚ (1 : groupCohomology.mulCocycles₃ ℤˣ ℚˣ)))
      (V : EnvelopingCategory ℚ (VecG ℚ (1 : groupCohomology.mulCocycles₃ ℤˣ ℚˣ)) P) (A : Mon P),
      V.IsCanonicalAlgebra A ∧ IsEmpty (A.X ≅ 𝟙_ P) ∧
        Subsingleton ((V.tensor.obj (VecG.single ℚ 1 (-1))).obj (VecG.single ℚ 1 1) ⟶ A.X) := by
  obtain ⟨P, i₁, i₂, i₃, i₄, i₅, i₆, i₇, V, A, hA, -, hzero⟩ :=
    TensorCat.FinTensorCat.exists_isCanonicalAlgebra
      (FinTensorCat.vecG ℚ (1 : groupCohomology.mulCocycles₃ ℤˣ ℚˣ))
  refine ⟨P, i₁, i₂, i₃, i₄, i₅, i₆, i₇, V, A, hA, ⟨fun i => ?_⟩, ?_⟩
  swap
  · obtain ⟨e, -⟩ := exists_homEquiv_of_isCanonicalAlgebra hA
    exact ⟨fun a b => (e _ _).injective (VecG.hom_ext fun c d =>
      (VecG.mat_eq_zero _ (show (-1 : ℤˣ) * 1 ≠ 1 by decide)).trans
        (VecG.mat_eq_zero _ (show (-1 : ℤˣ) * 1 ≠ 1 by decide)).symm)⟩
  let X : VecG ℚ (1 : groupCohomology.mulCocycles₃ ℤˣ ℚˣ) := VecG.single ℚ 1 (-1)
  have hX : ∀ f : X ⟶ 𝟙_ _, f = 0 := fun f =>
    VecG.hom_ext fun a b => VecG.mat_eq_zero f (show (-1 : ℤˣ) ≠ 1 by decide)
  obtain ⟨e, -⟩ := exists_homEquiv_of_isCanonicalAlgebra hA
  let g : X ⊗ X ⟶ 𝟙_ _ := VecG.mono (Equiv.prodPUnit PUnit) (fun _ => show (1 : ℤˣ) = -1 * -1 by decide) fun _ => 1
  have h : ∀ a : (V.tensor.obj X).obj X ⟶ A.X, a = 0 := fun a => by
    rw [← cancel_mono i.hom, hzero X X hX (a ≫ i.hom), zero_comp]
  have hg : g = 0 :=
    (e X X).symm.injective ((h ((e X X).symm g)).trans (h ((e X X).symm 0)).symm)
  have h1 : VecG.mat g (PUnit.unit, PUnit.unit) PUnit.unit = 1 := by
    exact (VecG.mat_mono_apply _ _ _ _ _).trans (if_pos rfl)
  rw [hg] at h1
  exact zero_ne_one h1

end Graded

section Hopf

variable {k : Type w} [Field k] {T : Type u₁} [Category.{v₁} T] [Preadditive T] [Linear k T]
  [MonoidalCategory T] [MonoidalPreadditive T] [MonoidalLinear k T]
  {P : Type u₃} [Category.{v₃} P] [Abelian P] [Linear k P] [MonoidalCategory P]
  [MonoidalPreadditive P] [MonoidalLinear k P]
  {E : EnvelopingCategory k T P} [MonoidalLeftAction P T] {A : Mon P}
  (hA : E.IsCanonicalAlgebra A)

/-- The regular Hopf bimodule: the canonical algebra, acting on itself from the right by its
multiplication. -/
def regular : E.HopfBimod A hA :=
  { X := A.X
    mod :=
      { smul := μ[A.X]
        one_smul := MonObj.mul_one A.X
        mul_smul := (Iso.eq_inv_comp _).mpr (MonObj.mul_assoc A.X).symm } }

/-- The free Hopf bimodule on an object `p` of the enveloping category: the object `p ⊗ A`, on
which the canonical algebra `A` acts from the right by its multiplication. -/
def free (p : P) : E.HopfBimod A hA :=
  { X := p ⊗ A.X
    mod :=
      { smul := (α_ p A.X A.X).hom ≫ p ◁ μ[A.X]
        one_smul := show (p ⊗ A.X) ◁ η[A.X] ≫ (α_ p A.X A.X).hom ≫ p ◁ μ[A.X] =
            (ρ_ (p ⊗ A.X)).hom by
          rw [associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp,
            MonObj.mul_one]
          monoidal
        mul_smul := show (p ⊗ A.X) ◁ μ[A.X] ≫ (α_ p A.X A.X).hom ≫ p ◁ μ[A.X] =
            (α_ (p ⊗ A.X) A.X A.X).inv ≫ ((α_ p A.X A.X).hom ≫ p ◁ μ[A.X]) ▷ A.X ≫
              (α_ p A.X A.X).hom ≫ p ◁ μ[A.X] by
          simp only [comp_whiskerRight, Category.assoc, associator_naturality_middle_assoc,
            ← MonoidalCategory.whiskerLeft_comp, MonObj.mul_assoc]
          monoidal } }

variable {hA}

/-- The action of a Hopf bimodule `M` is a morphism of Hopf bimodules from the free Hopf
bimodule on the object of `M`. -/
def actHom (M : E.HopfBimod A hA) : free hA M.X ⟶ M :=
  RightMod.homMk M.act (by
    show ((α_ M.X A.X A.X).hom ≫ M.X ◁ μ[A.X]) ≫ M.act = M.act ▷ A.X ≫ M.act
    rw [Category.assoc, RightMod.mul_act M, Iso.hom_inv_id_assoc])

end Hopf

section HopfGraded

open TensorCat in
/-- For the rational vector spaces graded by the group of order two there is a Hopf bimodule, the
regular one, whose object is not the unit object of the enveloping category. -/
theorem exists_hopfBimod_vecG_not_iso_unit :
    ∃ (P : Type 1) (_ : Category.{0} P) (_ : Abelian P) (_ : Linear ℚ P)
      (_ : MonoidalCategory P) (_ : MonoidalPreadditive P) (_ : MonoidalLinear ℚ P)
      (_ : MonoidalLeftAction P (VecG ℚ (1 : groupCohomology.mulCocycles₃ ℤˣ ℚˣ)))
      (V : EnvelopingCategory ℚ (VecG ℚ (1 : groupCohomology.mulCocycles₃ ℤˣ ℚˣ)) P) (A : Mon P)
      (hA : V.IsCanonicalAlgebra A) (M : V.HopfBimod A hA), IsEmpty (M.X ≅ 𝟙_ P) := by
  obtain ⟨P, i₁, i₂, i₃, i₄, i₅, i₆, i₇, V, A, hA, h, -⟩ :=
    exists_isCanonicalAlgebra_vecG_not_iso_unit
  exact ⟨P, i₁, i₂, i₃, i₄, i₅, i₆, i₇, V, A, hA, regular hA, h⟩

end HopfGraded

section HopfUnit

variable {k : Type w} [Field k] {T : Type u₁} [Category.{v₁} T] [Preadditive T] [Linear k T]
  [MonoidalCategory T] [MonoidalPreadditive T] [MonoidalLinear k T]
  {P : Type u₃} [Category.{v₃} P] [Abelian P] [Linear k P] [MonoidalCategory P]
  [MonoidalPreadditive P] [MonoidalLinear k P]
  {E : EnvelopingCategory k T P} [MonoidalLeftAction P T] {A : Mon P}
  {hA : E.IsCanonicalAlgebra A}

/-- **The unit object of the enveloping category is no Hopf bimodule** when `T` has an object
`X` with `X ⊗ X ≅ 𝟙`, the scalars are the endomorphisms of the nonzero unit object of `T`, and
there is no nonzero morphism from `X ⊠ X` to the unit object: the algebra `A` would have an
augmentation, which would kill the square of the morphism `X ⊠ X ⟶ A` made of `X ⊗ X ≅ 𝟙`,
whereas this square is a nonzero multiple of the unit of `A`. -/
theorem isEmpty_iso_unit_of_invertible {X : T} (g : X ⊗ X ≅ 𝟙_ T) (h1 : 𝟙 (𝟙_ T) ≠ 0)
    (hend : ∀ f : 𝟙_ T ⟶ 𝟙_ T, ∃ c : k, f = c • 𝟙 (𝟙_ T))
    (hz : ∀ f : (E.tensor.obj X).obj X ⟶ 𝟙_ P, f = 0) (M : E.HopfBimod A hA) :
    IsEmpty (M.X ≅ 𝟙_ P) := by
  refine ⟨fun i => h1 ?_⟩
  let := E.tensorMonoidal
  obtain ⟨ev, hη, hμ, huniv⟩ := exists_ev_of_isCanonicalAlgebra hA
  obtain ⟨ψ₀⟩ := nonempty_tensor_action_unit_iso hA X X
  let ψ := ψ₀ ≪≫ g
  obtain ⟨x, hx, -⟩ := huniv _ ψ.hom
  let F := Functor.prod (𝟭 T) (unmopFunctor T) ⋙ Functor.uncurry.obj E.tensor
  let q : (E.tensor.obj X).obj X ⊗ (E.tensor.obj X).obj X ≅ 𝟙_ P :=
    Functor.Monoidal.μIso F (X, mop X) (X, mop X) ≪≫
      F.mapIso (Iso.prod g ((mopFunctor T).mapIso g) :
        (X, mop X) ⊗ (X, mop X) ≅ 𝟙_ (T × Tᴹᵒᵖ)) ≪≫
      (Functor.Monoidal.εIso F).symm
  let y : (E.tensor.obj X).obj X ⊗ (E.tensor.obj X).obj X ⟶ A.X := (x ⊗ₘ x) ≫ μ[A.X]
  have hy : y ⊵ₗ 𝟙_ T ≫ ev = (αₗ _ _ _).hom ≫ _ ⊴ₗ ψ.hom ≫ ψ.hom := by
    rw [comp_actionHomLeft, Category.assoc, hμ, ← actionHom_id (x ⊗ₘ x),
      actionAssocIso_hom_naturality_assoc, actionHom_id x, actionHom_def', Category.assoc,
      ← action_exchange_assoc, hx, ← actionHomRight_comp_assoc, hx]
  let a : A.X ⟶ 𝟙_ P := (λ_ A.X).inv ≫ i.inv ▷ A.X ≫ M.act ≫ i.hom
  have ha : ∀ {p : P} (z : p ⟶ A.X),
      z ≫ a = (λ_ p).inv ≫ i.inv ▷ p ≫ M.X ◁ z ≫ M.act ≫ i.hom := fun z => by
    rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc]
  have hηa : η[A.X] ≫ a = 𝟙 _ := by
    rw [ha, ← Category.assoc (M.X ◁ η[A.X]), RightMod.one_act M, rightUnitor_naturality_assoc,
      Iso.inv_hom_id, Category.comp_id, unitors_inv_equal, Iso.inv_hom_id]
  have hxM : M.X ◁ x ≫ M.act = 0 := by
    have h := hz (x ≫ a)
    rw [ha, ← cancel_epi ((λ_ _).inv ≫ i.inv ▷ (E.tensor.obj X).obj X), comp_zero,
      ← cancel_mono i.hom, zero_comp, Category.assoc, Category.assoc, Category.assoc] at *
    exact h
  have hya : y ≫ a = 0 := by
    rw [ha, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      reassoc_of% (RightMod.mul_act M), MonoidalCategory.tensorHom_def,
      MonoidalCategory.whiskerLeft_comp, Category.assoc, associator_inv_naturality_right_assoc,
      whisker_exchange_assoc, reassoc_of% hxM, zero_comp, comp_zero, comp_zero, comp_zero,
      comp_zero, comp_zero]
  obtain ⟨c, hc⟩ := hend ((λₗ (𝟙_ T)).inv ≫ (q.inv ≫ y) ⊵ₗ 𝟙_ T ≫ ev)
  have hyc : q.inv ≫ y = c • η[A.X] := (huniv _ _).unique rfl (by
    rw [actionHomLeft_smul hA, Linear.smul_comp, hη, ← cancel_epi (λₗ (𝟙_ T)).inv, hc,
      Linear.comp_smul, Iso.inv_hom_id])
  have hy0 : y = 0 := by
    have h := congrArg (fun f => f ≫ a) hyc
    rw [Category.assoc, hya, comp_zero, Linear.smul_comp, hηa] at h
    have hc0 : c • η[A.X] = 0 := by
      rw [← Category.id_comp η[A.X], ← Linear.smul_comp, ← h, zero_comp]
    rw [← q.hom_inv_id_assoc y, hyc, hc0, comp_zero]
  obtain ⟨_, -, -⟩ := hA.1.1 (𝟙_ T)
  rw [hy0, show (0 : (E.tensor.obj X).obj X ⊗ (E.tensor.obj X).obj X ⟶ A.X) ⊵ₗ 𝟙_ T = 0 from
    (actionRight P (𝟙_ T)).map_zero _ _, zero_comp] at hy
  rw [← cancel_epi ((αₗ _ _ _).hom ≫ (E.tensor.obj X).obj X ⊴ₗ ψ.hom ≫ ψ.hom), Category.comp_id,
    comp_zero]
  exact hy.symm

open TensorCat in
/-- For the rational vector spaces graded by the group of order two the unit object of the
enveloping category carries no Hopf bimodule: the Hopf bimodules are not the modules over the
unit object. -/
theorem exists_isEmpty_iso_unit_hopfBimod_vecG :
    ∃ (P : Type 1) (_ : Category.{0} P) (_ : Abelian P) (_ : Linear ℚ P)
      (_ : MonoidalCategory P) (_ : MonoidalPreadditive P) (_ : MonoidalLinear ℚ P)
      (_ : MonoidalLeftAction P (VecG ℚ (1 : groupCohomology.mulCocycles₃ ℤˣ ℚˣ)))
      (V : EnvelopingCategory ℚ (VecG ℚ (1 : groupCohomology.mulCocycles₃ ℤˣ ℚˣ)) P) (A : Mon P)
      (hA : V.IsCanonicalAlgebra A),
      ∀ M : V.HopfBimod A hA, IsEmpty (EnvelopingCategory.HopfBimod.underlying M ≅ 𝟙_ P) := by
  obtain ⟨P, i₁, i₂, i₃, i₄, i₅, i₆, i₇, V, A, hA, -, hzero⟩ :=
    TensorCat.FinTensorCat.exists_isCanonicalAlgebra
      (FinTensorCat.vecG ℚ (1 : groupCohomology.mulCocycles₃ ℤˣ ℚˣ))
  refine ⟨P, i₁, i₂, i₃, i₄, i₅, i₆, i₇, V, A, hA, fun M => ?_⟩
  refine isEmpty_iso_unit_of_invertible (hA := hA)
    (X := VecG.single ℚ (1 : groupCohomology.mulCocycles₃ ℤˣ ℚˣ) (-1))
    (VecG.monoIso (Equiv.prodPUnit PUnit) (fun _ => show (1 : ℤˣ) = -1 * -1 by decide) fun _ => 1)
    (fun h => ?_) (fun f => ⟨VecG.mat f PUnit.unit PUnit.unit, ?_⟩) (fun f => hzero _ _ ?_ f) M
  · have := congrArg (fun f => VecG.mat f PUnit.unit PUnit.unit) h
    exact one_ne_zero (((VecG.mat_id_apply_self _ _).symm.trans this).trans
      (VecG.mat_zero_apply _ _))
  · refine VecG.hom_ext fun u v => Eq.trans ?_ (VecG.mat_smul_apply _ _ _ _).symm
    obtain rfl : v = u := Subsingleton.elim (α := PUnit) _ _
    exact (_root_.mul_one _).symm.trans (congrArg _ (VecG.mat_id_apply_self _ _).symm)
  · exact fun f => VecG.hom_ext fun u v =>
      VecG.mat_eq_zero f (show (-1 : ℤˣ) ≠ 1 by decide)

end HopfUnit

section HopfVect

open EnvelopingVecQ
open scoped EnvelopingVecQ

attribute [local instance] EnvelopingVecQDual.actionRight_unit_full EnvelopingVecQDual.actionRight_unit_faithful
  EnvelopingVecQDual.isIso_one

variable {A : Mon V} {hA : envelopingV.IsCanonicalAlgebra A}

/-- The action of a Hopf bimodule of the finite-dimensional rational vector spaces is a
retraction of the unit of the canonical algebra, followed by the unit constraint. -/
theorem act_eq_of_vect (M : envelopingV.HopfBimod A hA) {g : A.X ⟶ 𝟙_ V}
    (hg : η[A.X] ≫ g = 𝟙 (𝟙_ V)) : M.act = M.X ◁ g ≫ (ρ_ M.X).hom := by
  have := isIso_one_of_isCanonicalAlgebra hA
  have hg' : g ≫ η[A.X] = 𝟙 A.X := by
    rw [← cancel_epi η[A.X], reassoc_of% hg, Category.comp_id]
  rw [← RightMod.one_act M, ← MonoidalCategory.whiskerLeft_comp_assoc, hg',
    MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- **Every Hopf bimodule of the vector spaces is free**: a Hopf bimodule of the
finite-dimensional rational vector spaces is isomorphic to the free Hopf bimodule on its
object. -/
theorem nonempty_free_iso_of_vect (M : envelopingV.HopfBimod A hA) :
    Nonempty (free hA M.X ≅ M) := by
  have := isIso_one_of_isCanonicalAlgebra hA
  have : IsIso M.act := by
    rw [act_eq_of_vect M (IsIso.hom_inv_id η[A.X])]
    infer_instance
  obtain ⟨g, hg1, hg2⟩ : ∃ g : M.X ⟶ M.X ⊗ A.X, M.act ≫ g = 𝟙 _ ∧ g ≫ M.act = 𝟙 _ :=
    ⟨inv M.act, IsIso.hom_inv_id _, IsIso.inv_hom_id _⟩
  refine ⟨⟨actHom M, RightMod.homMk g ?_, Mod.hom_ext _ _ hg1, Mod.hom_ext _ _ hg2⟩⟩
  show M.act ≫ g = g ▷ A.X ≫ (α_ M.X A.X A.X).hom ≫ M.X ◁ μ[A.X]
  rw [hg1, ← cancel_mono M.act, Category.id_comp, Category.assoc, Category.assoc,
    RightMod.mul_act M, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, hg2, id_whiskerRight,
    Category.id_comp]

/-- Every morphism between the objects of two Hopf bimodules of the finite-dimensional rational
vector spaces is a morphism of Hopf bimodules. -/
theorem hom_surjective_of_vect {M N : envelopingV.HopfBimod A hA} :
    Function.Surjective fun f : M ⟶ N => f.hom := by
  intro g
  have := isIso_one_of_isCanonicalAlgebra hA
  refine ⟨RightMod.homMk g ?_, rfl⟩
  rw [act_eq_of_vect M (IsIso.hom_inv_id η[A.X]), act_eq_of_vect N (IsIso.hom_inv_id η[A.X]),
    Category.assoc, ← rightUnitor_naturality, whisker_exchange_assoc]

open scoped ZeroObject in
/-- There are at least two Hopf bimodules of the finite-dimensional rational vector spaces, on a
zero object and on the canonical algebra. -/
theorem not_subsingleton_hopfBimod_of_vect {A : Mon V} (hA : envelopingV.IsCanonicalAlgebra A) :
    ¬ Subsingleton (envelopingV.HopfBimod A hA) := by
  intro h
  let Z : envelopingV.HopfBimod A hA :=
    { X := (0 : V)
      mod :=
        { smul := 0
          one_smul := (isZero_zero V).eq_of_tgt _ _
          mul_smul := (isZero_zero V).eq_of_tgt _ _ } }
  have e : (regular hA).X = Z.X := congrArg (fun M => M.X) (Subsingleton.elim (regular hA) Z)
  exact not_isCanonicalAlgebra_of_isZero ((isZero_zero V).of_iso (eqToIso e)) hA

end HopfVect

section HopfLaws

variable {k : Type w} [Field k] {T : Type u₁} [Category.{v₁} T] [Preadditive T] [Linear k T]
  [MonoidalCategory T] [MonoidalPreadditive T] [MonoidalLinear k T]
  {P : Type u₃} [Category.{v₃} P] [Abelian P] [Linear k P] [MonoidalCategory P]
  [MonoidalPreadditive P] [MonoidalLinear k P]
  {E : EnvelopingCategory k T P} [MonoidalLeftAction P T] {A : Mon P}
  {hA : E.IsCanonicalAlgebra A}

/-- The unit of the canonical algebra acts on a Hopf bimodule as the identity. -/
theorem one_act (M : E.HopfBimod A hA) : M.X ◁ η[A.X] ≫ M.act = (ρ_ M.X).hom :=
  RightMod.one_act M

/-- The action of the canonical algebra on a Hopf bimodule is associative. -/
theorem mul_act (M : E.HopfBimod A hA) :
    M.X ◁ μ[A.X] ≫ M.act = (α_ M.X A.X A.X).inv ≫ M.act ▷ A.X ≫ M.act :=
  RightMod.mul_act M

/-- A morphism of Hopf bimodules commutes with the actions of the canonical algebra. -/
theorem act_hom {M N : E.HopfBimod A hA} (f : M ⟶ N) :
    M.act ≫ f.hom = f.hom ▷ A.X ≫ N.act :=
  RightMod.act_hom f

/-- The zero morphism is an action of the canonical algebra on zero objects only: a Hopf
bimodule whose action is zero is a zero object. -/
theorem isZero_of_act_eq_zero (M : E.HopfBimod A hA) (h : M.act = 0) : IsZero M.X := by
  rw [IsZero.iff_id_eq_zero, ← cancel_epi (ρ_ M.X).hom, Category.comp_id, comp_zero, ← one_act M,
    h, comp_zero]

/-- A morphism of Hopf bimodules is determined by the underlying morphism of the enveloping
category. -/
theorem hom_injective {M N : E.HopfBimod A hA} :
    Function.Injective fun f : M ⟶ N => f.hom :=
  fun _ _ h => Mod.hom_ext _ _ h

variable (hA) in
/-- The action of the regular Hopf bimodule is the multiplication of the canonical algebra. -/
theorem regular_act : (regular hA).act = μ[A.X] :=
  rfl

variable (hA) in
/-- The action of the free Hopf bimodule on `p` is the multiplication of the canonical algebra
on the second factor. -/
theorem free_act (p : P) : (free hA p).act = (α_ p A.X A.X).hom ≫ p ◁ μ[A.X] :=
  rfl

/-- **Free Hopf bimodules are free.** The morphisms of Hopf bimodules from the free Hopf
bimodule on `p` to `M` are the morphisms from `p` to the object of `M`, by restriction along the
unit of the canonical algebra. -/
theorem exists_free_homEquiv (p : P) (M : E.HopfBimod A hA) :
    ∃ e : (free hA p ⟶ M) ≃ (p ⟶ M.X),
      ∀ f : free hA p ⟶ M, e f = (ρ_ p).inv ≫ p ◁ η[A.X] ≫ f.hom := by
  refine ⟨{ toFun := fun f => (ρ_ p).inv ≫ p ◁ η[A.X] ≫ f.hom
            invFun := fun g => RightMod.homMk (g ▷ A.X ≫ M.act) ?_
            left_inv := fun f => ?_
            right_inv := fun g => ?_ }, fun _ => rfl⟩
  · show ((α_ p A.X A.X).hom ≫ p ◁ μ[A.X]) ≫ g ▷ A.X ≫ M.act =
      (g ▷ A.X ≫ M.act) ▷ A.X ≫ M.act
    rw [Category.assoc, whisker_exchange_assoc, mul_act M, comp_whiskerRight, Category.assoc,
      associator_inv_naturality_left_assoc, Iso.hom_inv_id_assoc]
  · apply hom_injective
    obtain ⟨f₀, hf₀⟩ : ∃ f₀ : p ⊗ A.X ⟶ M.X, f₀ = f.hom := ⟨f.hom, rfl⟩
    have hf : ((α_ p A.X A.X).hom ≫ p ◁ μ[A.X]) ≫ f₀ = f₀ ▷ A.X ≫ M.act := by
      rw [hf₀]
      exact act_hom f
    have h : (ρ_ p).inv ▷ A.X ≫ (p ◁ η[A.X]) ▷ A.X ≫ (α_ p A.X A.X).hom ≫ p ◁ μ[A.X] =
        𝟙 (p ⊗ A.X) := by
      rw [associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp,
        MonObj.one_mul]
      monoidal
    show ((ρ_ p).inv ≫ p ◁ η[A.X] ≫ f.hom) ▷ A.X ≫ M.act = f.hom
    rw [← hf₀, comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc, ← hf,
      Category.assoc, reassoc_of% h]
  · show (ρ_ p).inv ≫ p ◁ η[A.X] ≫ g ▷ A.X ≫ M.act = g
    rw [whisker_exchange_assoc, one_act M, ← rightUnitor_inv_naturality_assoc, Iso.inv_hom_id,
      Category.comp_id]

/-- **The Hopf bimodules do not depend on the canonical algebra chosen**: for two canonical
algebras of `T`, for the same action, the categories of Hopf bimodules are equivalent, by an
equivalence that keeps the underlying objects of the enveloping category. -/
theorem exists_equivalence_of_isCanonicalAlgebra {B : Mon P} (hA : E.IsCanonicalAlgebra A)
    (hB : E.IsCanonicalAlgebra B) :
    ∃ e : E.HopfBimod A hA ≌ E.HopfBimod B hB,
      ∀ M : E.HopfBimod A hA, (e.functor.obj M).X = M.X := by
  obtain ⟨i⟩ := nonempty_iso_of_isCanonicalAlgebra hA hB
  have hf : i.hom.hom ≫ i.inv.hom = 𝟙 A.X := congrArg Mon.Hom.hom i.hom_inv_id
  have hg : i.inv.hom ≫ i.hom.hom = 𝟙 B.X := congrArg Mon.Hom.hom i.inv_hom_id
  have key : ∀ {A B : Mon P} (f : A ⟶ B) (g : B ⟶ A), f.hom ≫ g.hom = 𝟙 A.X →
      ∀ M : RightMod P A.X, f.hom.mop ⊵ₗ M.X ≫ g.hom.mop ⊵ₗ M.X ≫ γ[mop A.X, M.X] =
        γ[mop A.X, M.X] := by
    intro A B f g h M
    rw [← comp_actionHomLeft_assoc, ← mop_comp, h, mop_id, id_actionHomLeft, Category.id_comp]
  have key' : ∀ {A : Mon P} (M : P) (a b : mop A.X ⊙ₗ M ⟶ M), a = b →
      a ≫ 𝟙 M = mop A.X ⊴ₗ 𝟙 M ≫ b := by
    intro A M a b h
    rw [actionHomRight_id, Category.id_comp, Category.comp_id, h]
  refine ⟨CategoryTheory.Equivalence.mk (Mod.comap (D := P) i.inv.hom.mop)
    (Mod.comap (D := P) i.hom.hom.mop)
    (NatIso.ofComponents (fun M => ⟨Mod.Hom.mk' (𝟙 M.X) ?_, Mod.Hom.mk' (𝟙 M.X) ?_, ?_, ?_⟩) ?_)
    (NatIso.ofComponents (fun M => ⟨Mod.Hom.mk' (𝟙 M.X) ?_, Mod.Hom.mk' (𝟙 M.X) ?_, ?_, ?_⟩) ?_),
    fun _ => rfl⟩
  · exact key' _ _ _ (key i.hom i.inv hf M).symm
  · exact key' _ _ _ (key i.hom i.inv hf M)
  · exact Mod.hom_ext _ _ (Category.id_comp _)
  · exact Mod.hom_ext _ _ (Category.id_comp _)
  · intro X Y f
    exact Mod.hom_ext _ _ ((Category.comp_id _).trans (Category.id_comp _).symm)
  · exact key' _ _ _ (key i.inv i.hom hg M)
  · exact key' _ _ _ (key i.inv i.hom hg M).symm
  · exact Mod.hom_ext _ _ (Category.id_comp _)
  · exact Mod.hom_ext _ _ (Category.id_comp _)
  · intro X Y f
    exact Mod.hom_ext _ _ ((Category.comp_id _).trans (Category.id_comp _).symm)

end HopfLaws

end CategoryTheory.CanonicalAlgebraSanity
