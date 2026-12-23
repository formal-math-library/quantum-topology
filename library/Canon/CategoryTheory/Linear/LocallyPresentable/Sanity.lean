import Canon.CategoryTheory.Linear.CompactProjective
import Canon.CategoryTheory.Linear.LocallyPresentable
import Canon.Lemmas.SharedLemmasB.PresentableBifunctors
import Canon.Lemmas.Homology.SubmoduleComplex
import Canon.Lemmas.PrOperad.DyadicLocal
import Canon.Lemmas.PrOperad.ModuleCat
import Canon.Lemmas.PrTensor.Basic
import Canon.Lemmas.PrTensor.CommAlgebra
import Canon.Lemmas.PrTensor.CompactProjective
import Canon.Lemmas.PrTensor.IndCompletion
import Canon.Lemmas.PrTensor.LinearFunctorExamples
import Canon.Lemmas.PrTensor.RightExact
import Canon.Lemmas.PrTensor.Tensor
import Canon.Lemmas.PrTensor.TorsionModule
import Canon.Lemmas.PrTensor.VectProduct
import Canon.Lemmas.PrTensor.CpRigidComparison
import Canon.PrTensor.CompactProjective
import Canon.PrTensor.DeligneKelly
import Canon.PrTensor.DeligneKelly.Sanity
import Canon.PrTensor.IndCompletion
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Data.Complex.Basic

/-!
# Tests for the 2-category of locally presentable linear categories

Objects of `CategoryTheory.Pr`: the modules over an algebra are one, so vector spaces are;
finite-dimensional vector spaces are not; an object of `Pr` need not be locally finitely
presentable. 1-morphisms (`Pr.Hom`): tensoring with a vector
space is one, and so is regarding a module over an algebra as a vector space; they are the
cocontinuous linear functors of `PrTensor.IsCocontinuousLinear`, and functors failing
additivity, linearity or cocontinuity are excluded. 2-morphisms are natural transformations,
not always invertible; `Pr.Hom.mkIso` identifies the invertible ones with the natural
isomorphisms.

Functors of two variables (`Pr.IsBilinearCocontinuous`, `Pr.precomp`): the tensor product of
vector spaces is linear and cocontinuous in each variable, the two projections are not, and
the notions agree with `PrTensor.IsCocontinuousBilinear` and `PrTensor.postcompBilinear`.
`Pr.DeligneKellyTensor`: every `PrTensor.IsDeligneKellyProduct` gives one, so vector spaces
are a Deligne–Kelly tensor product of themselves with themselves; factorisations through the
universal functor are unique up to unique isomorphism, and any two Deligne–Kelly tensor
products are equivalent.

`PrPith`: the same objects and 1-morphisms as `Pr`, with the natural isomorphisms as
2-morphisms; the zero transformation is a 2-morphism of `Pr` but not of `PrPith`.

`Pr°`: the full sub-2-category of `Pr` on the objects with enough compact projectives, in the
last section.
-/

namespace CategoryTheory.Pr.Sanity

open Limits Opposite MonoidalCategory

universe u

/-! ### Objects -/

/-- The category of vector spaces over a field, an object of `Pr`. -/
noncomputable def vect (k : Type u) [Field k] : Pr.{u, u, u + 1} k :=
  @Pr.mk _ _ (ModuleCat.{u} k) _ _ _ (PrTensorLemmas.isLocallyPresentable_moduleCat k)

/-- The category of left modules over a `k`-algebra `A`, commutative or not, an object of
`Pr`. -/
noncomputable def modules (k : Type u) [Field k] (A : Type u) [Ring A] [Algebra k A] :
    Pr.{u, u, u + 1} k :=
  @Pr.mk _ _ (ModuleCat.{u} A) _ _ _ (PrTensor.isLocallyPresentable_moduleCat A)

/-- The modules over the ground field, as an algebra over itself, are the vector spaces. -/
theorem modules_self (k : Type u) [Field k] : modules k k = vect k :=
  rfl

/-- Every object of `Pr` has all small colimits. -/
theorem hasColimits {k : Type u} [Field k] (C : Pr.{u, u, u + 1} k) :
    HasColimitsOfSize.{u, u} C := by
  obtain ⟨κ, hκ, h'⟩ := IsLocallyPresentable.exists_cardinal.{u} C
  infer_instance

/-- Every object of an object of `Pr` is presentable: for some regular cardinal `κ`, the
morphisms out of it commute with `κ`-filtered colimits. This rests on accessibility, not on the
existence of colimits. -/
theorem isPresentable_obj {k : Type u} [Field k] (C : Pr.{u, u, u + 1} k) (X : C) :
    IsPresentable.{u} X :=
  inferInstance

/-- Every object of `Pr` is accessible: for some regular cardinal `κ` the `κ`-presentable
objects are a set up to isomorphism, and there is a small family of `κ`-presentable objects of
which every object is a `κ`-filtered colimit. -/
theorem exists_hasCardinalFilteredGenerator {k : Type u} [Field k] (C : Pr.{u, u, u + 1} k) :
    ∃ (κ : Cardinal.{u}) (_ : Fact κ.IsRegular),
      ObjectProperty.EssentiallySmall.{u} (isCardinalPresentable C κ) ∧
        HasCardinalFilteredGenerator C κ := by
  obtain ⟨κ, hκ, h⟩ := IsLocallyPresentable.exists_cardinal.{u} C
  exact ⟨κ, hκ, inferInstance, inferInstance⟩

/-- The category of finite-dimensional vector spaces is not an object of `Pr`, even up to
equivalence: it has no infinite coproducts. -/
theorem isEmpty_equivalence_fgModuleCat (k : Type u) [Field k] (C : Pr.{u, u, u + 1} k) :
    IsEmpty (C ≌ FGModuleCat.{u} k) := by
  refine ⟨fun e => PrTensorLemmas.not_hasCoproducts_fgModuleCat k ?_⟩
  have := hasColimits C
  have : HasColimitsOfSize.{u, u} (FGModuleCat.{u} k) :=
    Adjunction.has_colimits_of_equivalence e.inverse
  infer_instance

open PrTensor.DyadicLocal in
/-- An object of `Pr` that is not locally finitely presentable: the category of the abelian groups
`M` such that every homomorphism from `ℤ[1/2]` to `M` is zero. It is generated by its
`ℵ₁`-presentable objects, but not by its finitely presentable ones, which have no nonzero morphism
to the group of integers. -/
theorem exists_not_isLocallyFinitelyPresentable :
    ∃ C : Pr.{0, 0, 1} ℤ, ¬IsLocallyFinitelyPresentable.{0} C :=
  ⟨@Pr.mk ℤ _ zeroDyadic.isLocal.FullSubcategory _ _ _ isLocallyPresentable_isLocal,
    not_isLocallyFinitelyPresentable_isLocal⟩

/-! ### 1-morphisms -/

/-- Tensoring with a vector space `V`, a 1-morphism of `Pr` from vector spaces to
themselves. -/
noncomputable def tensorHom (k : Type u) [Field k] (V : ModuleCat.{u} k) : vect k ⟶ vect k :=
  @Pr.Hom.mk k _ (vect k) (vect k) (show ModuleCat.{u} k ⥤ ModuleCat.{u} k from tensorLeft V)
    (inferInstance : (tensorLeft V).Additive) (inferInstance : (tensorLeft V).Linear k)
    (PrTensorLemmas.preservesColimits_tensorLeft_moduleCat k V)

/-- The composite of two 1-morphisms is the composite of the functors, in diagrammatic order:
first `V ⊗ -`, then `W ⊗ -`. -/
theorem tensorHom_comp_functor (k : Type u) [Field k] (V W : ModuleCat.{u} k) :
    (tensorHom k V ≫ tensorHom k W).functor =
      (tensorLeft V ⋙ tensorLeft W : ModuleCat.{u} k ⥤ ModuleCat.{u} k) :=
  rfl

/-- Regarding a module over a `k`-algebra `A` as a vector space over `k`, a 1-morphism of
`Pr` from the `A`-modules to the vector spaces. -/
noncomputable def forgetHom (k : Type u) [Field k] (A : Type u) [Ring A] [Algebra k A] :
    modules k A ⟶ vect k :=
  have h := PrTensor.additive_linear_preservesColimits_restrictScalars_algebraMap k A
  @Pr.Hom.mk k _ (modules k A) (vect k) (ModuleCat.restrictScalars.{u} (algebraMap k A))
    h.1 h.2.1 h.2.2

/-- The functor of `forgetHom k A` is the restriction of scalars from `A` to `k`. -/
theorem forgetHom_functor (k : Type u) [Field k] (A : Type u) [Ring A] [Algebra k A] :
    (forgetHom k A).functor = ModuleCat.restrictScalars.{u} (algebraMap k A) :=
  rfl

/-- The 1-morphisms of `Pr` are the cocontinuous linear functors: a functor underlies a
1-morphism exactly when it is additive, linear and preserves small colimits. -/
theorem exists_functor_eq_iff {k : Type u} [Field k] {C D : Pr.{u, u, u + 1} k} (G : C ⥤ D) :
    (∃ F : C ⟶ D, F.functor = G) ↔ PrTensor.IsCocontinuousLinear k G := by
  constructor
  · rintro ⟨F, rfl⟩
    exact ⟨F.additive, F.linear, F.preservesColimits⟩
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨{ functor := G }, rfl⟩

/-- A constant functor at a nonzero vector space underlies no 1-morphism: it is not
additive. -/
theorem not_exists_functor_eq_const (k : Type u) [Field k] :
    ¬ ∃ F : vect k ⟶ vect k,
      F.functor = (Functor.const (ModuleCat.{u} k)).obj (ModuleCat.of k k) := by
  rintro ⟨F, hF⟩
  have h : ((Functor.const (ModuleCat.{u} k)).obj (ModuleCat.of k k)).Additive := hF ▸ F.additive
  exact PrTensorLemmas.id_moduleCat_unit_ne_zero k
    (((Functor.const (ModuleCat.{u} k)).obj (ModuleCat.of k k)).map_zero
      (ModuleCat.of k k) (ModuleCat.of k k))

/-- For the space `V` of finitely supported sequences the functor `Hom(V, -)`, although
additive and linear, underlies no 1-morphism: it does not preserve infinite coproducts. -/
theorem not_exists_functor_eq_linearCoyoneda (k : Type u) [Field k] :
    ¬ ∃ F : vect k ⟶ vect k, F.functor =
      (linearCoyoneda k (ModuleCat.{u} k)).obj (op (ModuleCat.of k (ℕ →₀ k))) := by
  rintro ⟨F, hF⟩
  exact PrTensorLemmas.not_finite_finsupp_nat k
    (PrTensorLemmas.finite_of_preservesColimits_linearCoyoneda k _ (hF ▸ F.preservesColimits))

/-- Complex conjugation of the scalars, `V ↦ V̄`, underlies no 1-morphism of `Pr` over `ℂ`: it
is additive and cocontinuous but not linear. -/
theorem not_exists_functor_eq_restrictScalars_conj :
    ¬ ∃ F : vect ℂ ⟶ vect ℂ, F.functor = ModuleCat.restrictScalars.{0} (starRingEnd ℂ) := by
  rintro ⟨F, hF⟩
  have h : (ModuleCat.restrictScalars.{0} (starRingEnd ℂ)).Linear ℂ := hF ▸ F.linear
  have h1 := h.map_smul (𝟙 (ModuleCat.of ℂ ℂ)) Complex.I
  have h2 : Complex.I * (1 : ℂ) = (starRingEnd ℂ) Complex.I * (1 : ℂ) :=
    congrArg (fun f => f.hom (1 : ℂ)) h1
  have h3 := congrArg Complex.im h2
  norm_num at h3

/-! ### 2-morphisms -/

/-- The 2-morphisms between two 1-morphisms are the natural transformations between the
underlying functors. -/
theorem hom_eq {k : Type u} [CommRing k] {C D : Pr.{u, u, u + 1} k} (F G : C ⟶ D) :
    (F ⟶ G) = (F.functor ⟶ G.functor) :=
  rfl

/-- The zero natural transformation of the identity functor of vector spaces, a 2-morphism of
`Pr`. -/
noncomputable def zeroCell (k : Type u) [Field k] : 𝟙 (vect k) ⟶ 𝟙 (vect k) :=
  show 𝟭 (ModuleCat.{u} k) ⟶ 𝟭 (ModuleCat.{u} k) from { app := fun _ => 0 }

/-- Not every 2-morphism of `Pr` is invertible: the zero transformation of the identity of
vector spaces is not. -/
theorem not_isIso_zeroCell (k : Type u) [Field k] : ¬ IsIso (zeroCell k) := by
  intro h
  have h1 : zeroCell k ≫ inv (zeroCell k) = 𝟙 _ := IsIso.hom_inv_id (zeroCell k)
  have h2 : NatTrans.app (zeroCell k) (ModuleCat.of k k) ≫
      NatTrans.app (inv (zeroCell k)) (ModuleCat.of k k) = 𝟙 (ModuleCat.of k k) :=
    congrArg (fun α : 𝟙 (vect k) ⟶ 𝟙 (vect k) => NatTrans.app α (ModuleCat.of k k)) h1
  exact PrTensorLemmas.id_moduleCat_unit_ne_zero k (h2.symm.trans Limits.zero_comp)

/-! ### Isomorphisms of 1-morphisms -/

/-- The components of `Hom.mkIso e` are those of the natural isomorphism `e`. -/
theorem isoMk_hom_app {k : Type u} [CommRing k] {C D : Pr.{u, u, u + 1} k} {F G : C ⟶ D}
    (e : F.functor ≅ G.functor) (X : C) :
    NatTrans.app (Hom.mkIso e).hom X = e.hom.app X ∧
      NatTrans.app (Hom.mkIso e).inv X = e.inv.app X :=
  ⟨rfl, rfl⟩

/-- The components of the 2-morphism of `Hom.mkIso e` are those of `e`, for two terms of the
structure `Pr.Hom` with its category of natural transformations. -/
theorem isoMk_hom_app_hom {k : Type u} [CommRing k] {C D : Pr.{u, u, u + 1} k} {F G : Hom C D}
    (e : F.functor ≅ G.functor) (X : C) :
    NatTrans.app (Hom.mkIso e).hom X = e.hom.app X :=
  rfl

/-- Every isomorphism of 1-morphisms of `Pr` comes from exactly one natural isomorphism of the
underlying functors. -/
theorem isoMk_bijective {k : Type u} [CommRing k] {C D : Pr.{u, u, u + 1} k} {F G : C ⟶ D} :
    Function.Bijective (Hom.mkIso : (F.functor ≅ G.functor) → (F ≅ G)) := by
  constructor
  · intro e e' h
    exact Iso.ext (congrArg (fun j : F ≅ G => (j.hom : F.functor ⟶ G.functor)) h)
  · intro i
    exact ⟨⟨i.hom, i.inv, i.hom_inv_id, i.inv_hom_id⟩, Iso.ext rfl⟩

/-- The functor that forgets that a 1-morphism of `Pr` is linear and cocontinuous: from the
category of 1-morphisms from `C` to `D` to the category of functors. -/
def forget {k : Type u} [CommRing k] (C D : Pr.{u, u, u + 1} k) : (C ⟶ D) ⥤ (C ⥤ D) where
  obj F := F.functor
  map η := η

/-- The forgetful functor is fully faithful: the 2-morphisms of `Pr` are all the natural
transformations. -/
def fullyFaithfulForget {k : Type u} [CommRing k] (C D : Pr.{u, u, u + 1} k) :
    (forget C D).FullyFaithful where
  preimage η := η

/-- `Hom.mkIso` is Mathlib's `Functor.FullyFaithful.preimageIso` for the forgetful functor:
the isomorphism of 1-morphisms over a given natural isomorphism. -/
theorem isoMk_eq_preimageIso {k : Type u} [CommRing k] {C D : Pr.{u, u, u + 1} k} {F G : C ⟶ D}
    (e : F.functor ≅ G.functor) :
    Hom.mkIso e = (fullyFaithfulForget C D).preimageIso e :=
  rfl

/-- `Hom.mkIso` sends the identity to the identity and composites to composites. -/
theorem isoMk_refl_trans {k : Type u} [CommRing k] {C D : Pr.{u, u, u + 1} k}
    {F G H : Hom C D} (e : F.functor ≅ G.functor) (e' : G.functor ≅ H.functor) :
    Hom.mkIso (Iso.refl F.functor) = Iso.refl F ∧
      Hom.mkIso (e ≪≫ e') = Hom.mkIso e ≪≫ Hom.mkIso e' :=
  ⟨Iso.ext rfl, Iso.ext rfl⟩

/-- Tensoring with the ground field is isomorphic, as a 1-morphism, to the identity of vector
spaces, through the left unit constraint `k ⊗ X ≅ X`. -/
noncomputable def tensorHomUnitIso (k : Type u) [Field k] :
    tensorHom k (𝟙_ (ModuleCat.{u} k)) ≅ 𝟙 (vect k) :=
  Hom.mkIso (leftUnitorNatIso (ModuleCat.{u} k))

/-- The components of `tensorHomUnitIso` are the left unit constraints. -/
theorem tensorHomUnitIso_hom_app (k : Type u) [Field k] (X : ModuleCat.{u} k) :
    NatTrans.app (tensorHomUnitIso k).hom X = (λ_ X).hom :=
  rfl

/-- The left unit constraints `k ⊗ X ≅ X` make `k ⊗ -` isomorphic to the identity functor of
vector spaces as a 1-morphism, and the components of the isomorphism are the constraints. -/
theorem isoMk_leftUnitorNatIso_hom_app (k : Type u) [Field k] (X : ModuleCat.{u} k) :
    NatTrans.app (Hom.mkIso (F := (tensorHom k (𝟙_ (ModuleCat.{u} k)) : Hom (vect k) (vect k)))
      (G := { functor := 𝟭 _ }) (leftUnitorNatIso (ModuleCat.{u} k))).hom X =
      (λ_ X).hom :=
  rfl

/-- Multiplication by a unit `a` of the ground field: a natural automorphism of the identity
functor of vector spaces, with inverse the multiplication by `a⁻¹`. -/
noncomputable def scalarIso (k : Type u) [Field k] (a : kˣ) :
    𝟭 (ModuleCat.{u} k) ≅ 𝟭 (ModuleCat.{u} k) where
  hom := { app := fun X => (a : k) • 𝟙 X }
  inv := { app := fun X => ((a⁻¹ : kˣ) : k) • 𝟙 X }

/-- `Hom.mkIso` keeps the direction of the natural isomorphism. Multiplication by a unit `a` is
an automorphism of the identity 1-morphism of vector spaces, and the 2-morphism of its
`Hom.mkIso` is multiplication by `a`, not by `a⁻¹`. -/
theorem isoMk_scalarIso_hom_app (k : Type u) [Field k] (a : kˣ) (X : ModuleCat.{u} k) :
    NatTrans.app (Hom.mkIso (F := 𝟙 (vect k)) (G := 𝟙 (vect k)) (scalarIso k a)).hom X =
      (a : k) • 𝟙 X :=
  rfl

/-- Tensoring with the zero space is not isomorphic to the identity 1-morphism. -/
theorem isEmpty_iso_tensorHom_zero (k : Type u) [Field k] :
    IsEmpty (tensorHom k (ModuleCat.of k PUnit.{u + 1}) ≅ 𝟙 (vect k)) := by
  refine ⟨fun i => PrTensorLemmas.id_moduleCat_unit_ne_zero k ?_⟩
  have h1 : i.inv ≫ i.hom = 𝟙 _ := i.inv_hom_id
  have h2 : NatTrans.app i.inv (ModuleCat.of k k) ≫ NatTrans.app i.hom (ModuleCat.of k k) =
      𝟙 (ModuleCat.of k k) :=
    congrArg (fun α : 𝟙 (vect k) ⟶ 𝟙 (vect k) => NatTrans.app α (ModuleCat.of k k)) h1
  have hz : IsZero (ModuleCat.of k PUnit.{u + 1} ⊗ ModuleCat.of k k) :=
    have : Subsingleton (TensorProduct k PUnit.{u + 1} k) := inferInstance
    ModuleCat.isZero_of_subsingleton _
  have h4 : (NatTrans.app i.inv (ModuleCat.of k k) :
      ModuleCat.of k k ⟶ ModuleCat.of k PUnit.{u + 1} ⊗ ModuleCat.of k k) = 0 :=
    hz.eq_of_tgt _ _
  have h5 : 𝟙 (ModuleCat.of k k) =
      (0 : ModuleCat.of k k ⟶ ModuleCat.of k PUnit.{u + 1} ⊗ ModuleCat.of k k) ≫
        (NatTrans.app i.hom (ModuleCat.of k k) :
          ModuleCat.of k PUnit.{u + 1} ⊗ ModuleCat.of k k ⟶ ModuleCat.of k k) :=
    h4 ▸ h2.symm
  exact h5.trans Limits.zero_comp

/-! ### Functors of two variables -/

/-- Being linear and cocontinuous in each variable, for a functor of two variables between
objects of `Pr`, is the notion `PrTensor.IsCocontinuousBilinear`. -/
theorem isBilinearCocontinuous_iff {k : Type u} [Field k] {C D E : Pr.{u, u, u + 1} k}
    (F : C ⥤ D ⥤ E) : IsBilinearCocontinuous k F ↔ PrTensor.IsCocontinuousBilinear k F :=
  ⟨fun h => ⟨fun X => ⟨(h.1 X).1, (h.1 X).2.1, (h.1 X).2.2⟩,
      fun Y => ⟨(h.2 Y).1, (h.2 Y).2.1, (h.2 Y).2.2⟩⟩,
    fun h => ⟨fun X => ⟨(h.1 X).1, (h.1 X).2.1, (h.1 X).2.2⟩,
      fun Y => ⟨(h.2 Y).1, (h.2 Y).2.1, (h.2 Y).2.2⟩⟩⟩

/-- The tensor product of vector spaces, `(V, W) ↦ V ⊗ W`, as a functor of two variables on
the object `vect k` of `Pr`. -/
noncomputable def tensorBifunctor (k : Type u) [Field k] : vect k ⥤ vect k ⥤ vect k :=
  show ModuleCat.{u} k ⥤ ModuleCat.{u} k ⥤ ModuleCat.{u} k from curriedTensor (ModuleCat.{u} k)

/-- The tensor product of vector spaces is linear and cocontinuous in each variable. -/
theorem isBilinearCocontinuous_tensorBifunctor (k : Type u) [Field k] :
    IsBilinearCocontinuous k (tensorBifunctor k) :=
  (isBilinearCocontinuous_iff _).2
    (PrTensor.isPrTensor_moduleCat k).isCocontinuousBilinear_curriedTensor

/-- The projection `(V, W) ↦ W` is linear and cocontinuous in the second variable but not
additive in the first. -/
theorem not_isBilinearCocontinuous_const_id (k : Type u) [Field k] :
    ¬ IsBilinearCocontinuous k (C := vect k) (D := vect k) (E := vect k)
      ((Functor.const (ModuleCat.{u} k)).obj (𝟭 (ModuleCat.{u} k))) := by
  rintro ⟨-, h⟩
  obtain ⟨h₁, -⟩ := h (ModuleCat.of k k)
  have h₂ : (((Functor.const (ModuleCat.{u} k)).obj (𝟭 (ModuleCat.{u} k))).flip.obj
      (ModuleCat.of k k)).Additive := h₁
  exact PrTensorLemmas.id_moduleCat_unit_ne_zero k
    ((((Functor.const (ModuleCat.{u} k)).obj (𝟭 (ModuleCat.{u} k))).flip.obj
      (ModuleCat.of k k)).map_zero (ModuleCat.of k k) (ModuleCat.of k k))

/-- The projection `(V, W) ↦ V` is linear and cocontinuous in the first variable but not
additive in the second. -/
theorem not_isBilinearCocontinuous_const (k : Type u) [Field k] :
    ¬ IsBilinearCocontinuous k (C := vect k) (D := vect k) (E := vect k)
      (Functor.const (ModuleCat.{u} k)) := by
  rintro ⟨h, -⟩
  obtain ⟨h₁, -⟩ := h (ModuleCat.of k k)
  have h₂ : ((Functor.const (ModuleCat.{u} k)).obj (ModuleCat.of k k)).Additive := h₁
  exact PrTensorLemmas.id_moduleCat_unit_ne_zero k
    (((Functor.const (ModuleCat.{u} k)).obj (ModuleCat.of k k)).map_zero
      (ModuleCat.of k k) (ModuleCat.of k k))

/-- For a functor out of the product of two objects of `Pr`, being linear and cocontinuous in each
variable in the sense of `PrTensor.IsCocontinuousMultilinear`, which allows any family of
categories, is the same condition on its curried form. -/
theorem isCocontinuousMultilinear_iff {k : Type u} [CommRing k] {C : Fin 2 → Pr.{u, u, u + 1} k}
    {E : Pr.{u, u, u + 1} k} (F : (∀ i, C i) ⥤ E) :
    PrTensor.IsCocontinuousMultilinear k F ↔
      IsBilinearCocontinuous k (Functor.curry.obj (SharedLemmasB.pairFamily C ⋙ F)) :=
  SharedLemmasB.isCocontinuousMultilinear_iff F

/-! ### Composition with a functor of two variables -/

/-- `precomp ι E` sends a 1-morphism `F` to the functor of two variables
`(X, Y) ↦ F (ι (X, Y))` and a 2-morphism to its components at the objects `ι (X, Y)`. -/
theorem precomp_obj_obj_obj {k : Type u} [CommRing k] {C D T E : Pr.{u, u, u + 1} k}
    (ι : C ⥤ D ⥤ T) {F G : T ⟶ E} (η : F ⟶ G) (X : C) (Y : D) :
    (((precomp ι E).obj F).obj X).obj Y = F.functor.obj ((ι.obj X).obj Y) ∧
      (((precomp ι E).map η).app X).app Y = NatTrans.app η ((ι.obj X).obj Y) :=
  ⟨rfl, rfl⟩

/-- The value of `(precomp ι E).obj F` at a pair of objects is the value of `F` at the value
of `ι` there. -/
theorem precomp_obj_obj_obj_eq {k : Type u} [CommRing k] {C D T E : Pr.{u, u, u + 1} k}
    (ι : C ⥤ D ⥤ T) (F : T ⟶ E) (X : C) (Y : D) :
    (((precomp ι E).obj F).obj X).obj Y = F.functor.obj ((ι.obj X).obj Y) :=
  rfl

/-- On morphisms of either variable, `(precomp ι E).obj F` applies `F` to the values
of `ι`. -/
theorem precomp_obj_map {k : Type u} [CommRing k] {C D T E : Pr.{u, u, u + 1} k}
    (ι : C ⥤ D ⥤ T) (F : T ⟶ E) {X X' : C} {Y Y' : D} (f : X ⟶ X') (g : Y ⟶ Y') :
    (((precomp ι E).obj F).map f).app Y = F.functor.map ((ι.map f).app Y) ∧
      (((precomp ι E).obj F).obj X).map g = F.functor.map ((ι.obj X).map g) :=
  ⟨rfl, rfl⟩

/-- `precomp ι E` is Mathlib's whiskering: forget that the 1-morphisms are linear and
cocontinuous, compose the functors of the second variable with them, then compose with `ι`. -/
theorem precomp_eq_whiskering {k : Type u} [CommRing k] {C D T : Pr.{u, u, u + 1} k}
    (ι : C ⥤ D ⥤ T) (E : Pr.{u, u, u + 1} k) :
    precomp ι E = forget T E ⋙ Functor.whiskeringRight D T E ⋙
      (Functor.whiskeringLeft C (D ⥤ T) (D ⥤ E)).obj ι :=
  rfl

/-- For vector spaces: composing the tensor product `(X, Y) ↦ X ⊗ Y` with the 1-morphism
`V ⊗ -` gives the functor of two variables `(X, Y) ↦ V ⊗ (X ⊗ Y)`. -/
theorem precomp_curry_tensor_obj (k : Type u) [Field k] (V X Y : ModuleCat.{u} k) :
    (((precomp (C := vect k) (D := vect k) (T := vect k)
      (Functor.curry.obj (tensor (ModuleCat.{u} k))) (vect k)).obj (tensorHom k V)).obj X).obj Y =
      V ⊗ (X ⊗ Y) :=
  rfl

/-- `precomp ι E` keeps the order of the two variables of `ι`. For the tensor product of vector
spaces and the identity 1-morphism, the functor in the first variable sends an endomorphism
`f` of `X` to `f ⊗ X` at `X`, not to `X ⊗ f`. -/
theorem precomp_tensorBifunctor_map_app (k : Type u) [Field k] (X : ModuleCat.{u} k)
    (f : X ⟶ X) :
    (((precomp (tensorBifunctor k) (vect k)).obj (𝟙 (vect k))).map f).app X = f ▷ X :=
  rfl

/-- Composing a functor that is linear and cocontinuous in each variable with a 1-morphism of
`Pr` gives a functor that is linear and cocontinuous in each variable. -/
theorem isBilinearCocontinuous_precomp_obj {k : Type u} [CommRing k]
    {C D T E : Pr.{u, u, u + 1} k} (ι : C ⥤ D ⥤ T) (hι : IsBilinearCocontinuous k ι)
    (F : T ⟶ E) : IsBilinearCocontinuous k ((precomp ι E).obj F) := by
  refine ⟨fun X => ?_, fun Y => ?_⟩
  · obtain ⟨h₁, h₂, h₃⟩ := hι.1 X
    exact ⟨(inferInstance : (ι.obj X ⋙ F.functor).Additive),
      (inferInstance : (ι.obj X ⋙ F.functor).Linear k),
      (inferInstance : PreservesColimitsOfSize.{u, u} (ι.obj X ⋙ F.functor))⟩
  · obtain ⟨h₁, h₂, h₃⟩ := hι.2 Y
    exact ⟨(inferInstance : (ι.flip.obj Y ⋙ F.functor).Additive),
      (inferInstance : (ι.flip.obj Y ⋙ F.functor).Linear k),
      (inferInstance : PreservesColimitsOfSize.{u, u} (ι.flip.obj Y ⋙ F.functor))⟩

/-- A 1-morphism of `Pr` as an object of the category of cocontinuous linear functors. -/
def toCocontinuousLinear {k : Type u} [Field k] {P E : Pr.{u, u, u + 1} k} (F : P ⟶ E) :
    (PrTensor.cocontinuousLinear k P E).FullSubcategory :=
  ⟨F.functor, F.additive, F.linear, F.preservesColimits⟩

/-- On objects and on morphisms, `precomp` is the functor `PrTensor.postcompBilinear`. -/
theorem postcompBilinear_obj_obj {k : Type u} [Field k] {C D T E : Pr.{u, u, u + 1} k}
    (ι : C ⥤ D ⥤ T) (hι : PrTensor.IsCocontinuousBilinear k ι) {F G : T ⟶ E} (η : F ⟶ G) :
    ((PrTensor.postcompBilinear k E ι hι).obj (toCocontinuousLinear F)).obj =
        (precomp ι E).obj F ∧
      ((PrTensor.postcompBilinear k E ι hι).map
        (ObjectProperty.homMk η : toCocontinuousLinear F ⟶ toCocontinuousLinear G)).hom =
        (precomp ι E).map η :=
  ⟨rfl, rfl⟩

/-! ### The Deligne–Kelly tensor product -/

/-- A functor of two variables exhibiting a Deligne–Kelly product in the sense of
`PrTensor.IsDeligneKellyProduct`, where composition with it is an equivalence of the
categories of functors with all natural transformations, gives a `DeligneKellyTensor`. -/
noncomputable def ofIsDeligneKellyProduct {k : Type u} [Field k] {C D P : Pr.{u, u, u + 1} k}
    (T : C ⥤ D ⥤ P) (h : PrTensor.IsDeligneKellyProduct k T) : DeligneKellyTensor C D where
  pt := P
  ι := T
  isBilinearCocontinuous := (isBilinearCocontinuous_iff T).2 h.isCocontinuousBilinear
  core_full E := ⟨fun {F G} φ => by
    have := h.isEquivalence E
    let i : (PrTensor.postcompBilinear k E T h.isCocontinuousBilinear).obj
          (toCocontinuousLinear F.of) ≅
        (PrTensor.postcompBilinear k E T h.isCocontinuousBilinear).obj
          (toCocontinuousLinear G.of) :=
      ObjectProperty.isoMk _ φ.iso
    let j : toCocontinuousLinear F.of ≅ toCocontinuousLinear G.of :=
      (PrTensor.postcompBilinear k E T h.isCocontinuousBilinear).preimageIso i
    refine ⟨⟨Hom.mkIso ((PrTensor.cocontinuousLinear k P E).ι.mapIso j)⟩, Core.hom_ext ?_⟩
    exact congrArg InducedCategory.Hom.hom
      ((PrTensor.postcompBilinear k E T h.isCocontinuousBilinear).map_preimage i.hom)⟩
  core_faithful E := ⟨fun {F G} φ ψ hφψ => by
    have := h.isEquivalence E
    have h₁ : (ObjectProperty.homMk φ.iso.hom :
        toCocontinuousLinear F.of ⟶ toCocontinuousLinear G.of) =
        ObjectProperty.homMk ψ.iso.hom :=
      (PrTensor.postcompBilinear k E T h.isCocontinuousBilinear).map_injective
        (InducedCategory.hom_ext (congrArg (fun m => m.iso.hom) hφψ))
    exact Core.hom_ext (congrArg InducedCategory.Hom.hom h₁)⟩
  exists_iso E G hG := by
    have := h.isEquivalence E
    obtain ⟨F, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage
      (F := PrTensor.postcompBilinear k E T h.isCocontinuousBilinear)
      ⟨G, (isBilinearCocontinuous_iff G).1 hG⟩
    obtain ⟨h₁, h₂, h₃⟩ := F.property
    exact ⟨{ functor := F.obj }, ⟨(PrTensor.cocontinuousBilinear k C D E).ι.mapIso e⟩⟩

/-- The category of vector spaces is a Deligne–Kelly tensor product of itself with itself,
through the tensor product of vector spaces. -/
noncomputable def vectTensor (k : Type u) [Field k] : DeligneKellyTensor (vect k) (vect k) :=
  ofIsDeligneKellyProduct (P := vect k) (Functor.curry.obj (tensor (ModuleCat.{u} k)))
    (PrTensorLemmas.isDeligneKellyProduct_curry_tensor_moduleCat k)

/-- The universal functor of `vectTensor` is the tensor product: `(V, W) ↦ V ⊗ W` on objects
and `(f, g) ↦ f ⊗ g` on morphisms. -/
theorem vectTensor_ι (k : Type u) [Field k] {V V' W W' : ModuleCat.{u} k} (f : V ⟶ V')
    (g : W ⟶ W') :
    (vectTensor k).pt = vect k ∧ (((vectTensor k).ι.obj V).obj W : ModuleCat.{u} k) = V ⊗ W ∧
      (((vectTensor k).ι.map f).app W : V ⊗ W ⟶ V' ⊗ W) = f ▷ W ∧
      (((vectTensor k).ι.obj V).map g : V ⊗ W ⟶ V ⊗ W') = V ◁ g := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · exact tensorHom_id f W
  · exact id_tensorHom V g

/-- Composition with the universal functor of a Deligne–Kelly tensor product sends every
1-morphism to a functor that is linear and cocontinuous in each variable. -/
theorem isBilinearCocontinuous_precomp_ι {k : Type u} [Field k] {C D : Pr.{u, u, u + 1} k}
    (T : DeligneKellyTensor C D) (E : Pr.{u, u, u + 1} k) (F : T.pt ⟶ E) :
    IsBilinearCocontinuous k ((precomp T.ι E).obj F) :=
  isBilinearCocontinuous_precomp_obj T.ι T.isBilinearCocontinuous F

/-- The category of vector spaces has a Deligne–Kelly tensor product with itself. -/
theorem nonempty_deligneKellyTensor_vect (k : Type u) [Field k] :
    Nonempty (DeligneKellyTensor (vect k) (vect k)) :=
  ⟨vectTensor k⟩

/-- The families of vector spaces indexed by a small type, the ind-completion of a finite
semisimple category when the type is finite, as an object of `Pr`. -/
noncomputable def families (k : Type u) [Field k] (I : Type u) : Pr.{u, u, u + 1} k :=
  @Pr.mk _ _ (Discrete I ⥤ ModuleCat.{u} k) _ _ _
    (haveI := PrTensorLemmas.isLocallyPresentable_moduleCat k
     PrTensorLemmas.isLocallyPresentable_discrete_functor I (ModuleCat.{u} k))

/-- A Deligne–Kelly tensor product neither factor of which is the unit, the Deligne product of
semisimple categories: the families indexed by `I` and those indexed by `J` have as product the
families indexed by both, a pair `(V, W)` going to the family of the `V i ⊗ W j`. -/
theorem exists_deligneKellyTensor_families (k : Type u) [Field k] {I J : Type u} {i i' : I}
    {j j' : J} (hi : i ≠ i') (hj : j ≠ j') :
    (∃ T : DeligneKellyTensor (families k I) (families k J),
        Nonempty (T.pt ≌ (Discrete I ⥤ Discrete J ⥤ ModuleCat.{u} k))) ∧
      IsEmpty (families k I ≌ vect k) ∧ IsEmpty (families k J ≌ vect k) := by
  obtain ⟨T, hT, -, hI, hJ⟩ :=
    PrTensor.exists_isDeligneKellyProduct_family_moduleCat k hi hj
  let P : Pr.{u, u, u + 1} k :=
    @Pr.mk _ _ (Discrete I ⥤ Discrete J ⥤ ModuleCat.{u} k) _ _ _ hT.isLocallyPresentable
  exact ⟨⟨ofIsDeligneKellyProduct (C := families k I) (D := families k J) (P := P) T hT,
    ⟨Equivalence.refl⟩⟩, hI, hJ⟩

/-- The factorisation through a Deligne–Kelly tensor product is unique up to isomorphism: two
1-morphisms with isomorphic composites with the universal functor are isomorphic. -/
theorem exists_iso_precomp_map_eq {k : Type u} [Field k] {C D : Pr.{u, u, u + 1} k}
    (T : DeligneKellyTensor C D) {E : Pr.{u, u, u + 1} k} {F G : T.pt ⟶ E}
    (e : (precomp T.ι E).obj F ≅ (precomp T.ι E).obj G) :
    ∃ i : F ≅ G, (precomp T.ι E).map i.hom = e.hom := by
  have := T.core_full E
  obtain ⟨φ, hφ⟩ := (precomp T.ι E).core.map_surjective
    (X := (⟨F⟩ : Core (T.pt ⟶ E))) (Y := (⟨G⟩ : Core (T.pt ⟶ E))) (CoreHom.mk e)
  exact ⟨φ.iso, congrArg (fun m => m.iso.hom) hφ⟩

/-- An isomorphism of 1-morphisms out of a Deligne–Kelly tensor product is determined by its
composite with the universal functor. -/
theorem iso_ext_of_precomp_map_eq {k : Type u} [Field k] {C D : Pr.{u, u, u + 1} k}
    (T : DeligneKellyTensor C D) {E : Pr.{u, u, u + 1} k} {F G : T.pt ⟶ E} (i j : F ≅ G)
    (h : (precomp T.ι E).map i.hom = (precomp T.ι E).map j.hom) : i = j := by
  have := T.core_faithful E
  have h₁ : (⟨i⟩ : (⟨F⟩ : Core (T.pt ⟶ E)) ⟶ ⟨G⟩) = ⟨j⟩ :=
    (precomp T.ι E).core.map_injective (Core.hom_ext h)
  exact congrArg (fun m => m.iso) h₁

/-- A Deligne–Kelly tensor product is unique up to equivalence: between any two of them there
are mutually inverse 1-morphisms, the first carrying one universal functor to the other. -/
theorem exists_equivalence {k : Type u} [Field k] {C D : Pr.{u, u, u + 1} k}
    (T T' : DeligneKellyTensor C D) :
    ∃ (F : T.pt ⟶ T'.pt) (G : T'.pt ⟶ T.pt), Nonempty ((precomp T.ι T'.pt).obj F ≅ T'.ι) ∧
      Nonempty (F ≫ G ≅ 𝟙 T.pt) ∧ Nonempty (G ≫ F ≅ 𝟙 T'.pt) := by
  obtain ⟨F, ⟨e⟩⟩ := T.exists_iso T'.pt T'.ι T'.isBilinearCocontinuous
  obtain ⟨G, ⟨e'⟩⟩ := T'.exists_iso T.pt T.ι T.isBilinearCocontinuous
  have i : (precomp T.ι T.pt).obj (F ≫ G) ≅ (precomp T.ι T.pt).obj (𝟙 T.pt) :=
    show (T.ι ⋙ (Functor.whiskeringRight _ _ _).obj F.functor) ⋙
        (Functor.whiskeringRight _ _ _).obj G.functor ≅ T.ι from
      Functor.isoWhiskerRight e ((Functor.whiskeringRight _ _ _).obj G.functor) ≪≫ e'
  have i' : (precomp T'.ι T'.pt).obj (G ≫ F) ≅ (precomp T'.ι T'.pt).obj (𝟙 T'.pt) :=
    show (T'.ι ⋙ (Functor.whiskeringRight _ _ _).obj G.functor) ⋙
        (Functor.whiskeringRight _ _ _).obj F.functor ≅ T'.ι from
      Functor.isoWhiskerRight e' ((Functor.whiskeringRight _ _ _).obj F.functor) ≪≫ e
  exact ⟨F, G, ⟨e⟩, ⟨(exists_iso_precomp_map_eq T i).choose⟩,
    ⟨(exists_iso_precomp_map_eq T' i').choose⟩⟩

/-- The product with a zero object is zero: the universal functor sends a pair with a zero
second entry to a zero object, as `V ⊗ 0 = 0`. -/
theorem isZero_ι_of_isZero {k : Type u} [Field k] {C D : Pr.{u, u, u + 1} k}
    (T : DeligneKellyTensor C D) (X : C) {d : D} (hd : IsZero d) :
    IsZero ((T.ι.obj X).obj d) := by
  obtain ⟨h, -, -⟩ := T.isBilinearCocontinuous.1 X
  exact (T.ι.obj X).map_isZero hd

/-- Whatever Deligne–Kelly tensor product of the category of vector spaces with itself is
taken, its universal functor does not send the pair `(k, k)` to a zero object: the tensor
product of vector spaces, which sends it to `k ⊗ k`, factors through it. -/
theorem not_isZero_ι_unit (k : Type u) [Field k] (T : DeligneKellyTensor (vect k) (vect k)) :
    ¬ IsZero ((T.ι.obj (ModuleCat.of k k)).obj (ModuleCat.of k k)) := by
  intro hz
  obtain ⟨F, ⟨e⟩⟩ := T.exists_iso (vect k) (tensorBifunctor k)
    (isBilinearCocontinuous_tensorBifunctor k)
  have h₁ : IsZero (F.functor.obj ((T.ι.obj (ModuleCat.of k k)).obj (ModuleCat.of k k))) :=
    F.functor.map_isZero hz
  have h₂ : IsZero (ModuleCat.of k k ⊗ ModuleCat.of k k : ModuleCat.{u} k) :=
    h₁.of_iso ((e.app (ModuleCat.of k k)).app (ModuleCat.of k k)).symm
  have h₃ : IsZero (ModuleCat.of k k) := h₂.of_iso (λ_ (ModuleCat.of k k)).symm
  exact PrTensorLemmas.id_moduleCat_unit_ne_zero k ((IsZero.iff_id_eq_zero _).1 h₃)

/-! ### The 2-category with invertible 2-morphisms -/

/-- The objects of `PrPith` are those of `Pr`. -/
def pithObjEquiv (k : Type u) [CommRing k] : (PrPith.{u, u, u + 1} k).1 ≃ Pr.{u, u, u + 1} k where
  toFun C := C.as
  invFun C := ⟨C⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The 1-morphisms of `PrPith` are those of `Pr`: the cocontinuous linear functors. -/
def pithHomEquiv {k : Type u} [CommRing k] (C D : (PrPith.{u, u, u + 1} k).1) :
    (C ⟶ D) ≃ (C.as ⟶ D.as) where
  toFun F := F.of
  invFun F := ⟨F⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The 2-morphisms of `PrPith` are the natural isomorphisms of the underlying functors. -/
def pithHom₂Equiv {k : Type u} [CommRing k] {C D : (PrPith.{u, u, u + 1} k).1} (F G : C ⟶ D) :
    (F ⟶ G) ≃ (F.of.functor ≅ G.of.functor) where
  toFun η := ⟨η.iso.hom, η.iso.inv, η.iso.hom_inv_id, η.iso.inv_hom_id⟩
  invFun e := ⟨Hom.mkIso e⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Composition of 1-morphisms and of 2-morphisms of `PrPith` is composition of functors and of
natural isomorphisms, and the identity 1-morphism is the identity functor. -/
theorem pith_comp {k : Type u} [CommRing k] {C D E : (PrPith.{u, u, u + 1} k).1} (F : C ⟶ D)
    (G : D ⟶ E) {F' F'' : C ⟶ D} (η : F ⟶ F') (θ : F' ⟶ F'') :
    (F ≫ G).of.functor = F.of.functor ⋙ G.of.functor ∧ (𝟙 C : C ⟶ C).of.functor = 𝟭 C.as ∧
      pithHom₂Equiv F F'' (η ≫ θ) = pithHom₂Equiv F F' η ≪≫ pithHom₂Equiv F' F'' θ :=
  ⟨rfl, rfl, rfl⟩

open Bicategory in
/-- Whiskering a 2-morphism of `PrPith` by a 1-morphism, on either side, is whiskering of the
natural isomorphism of the underlying functors by the underlying functor. -/
theorem pith_whisker {k : Type u} [CommRing k] {C D E : (PrPith.{u, u, u + 1} k).1} (F : C ⟶ D)
    {G G' : D ⟶ E} (η : G ⟶ G') {F' : C ⟶ D} (θ : F ⟶ F') (H : D ⟶ E) :
    pithHom₂Equiv (F ≫ G) (F ≫ G') (F ◁ η) =
        Functor.isoWhiskerLeft F.of.functor (pithHom₂Equiv G G' η) ∧
      pithHom₂Equiv (F ≫ H) (F' ≫ H) (θ ▷ H) =
        Functor.isoWhiskerRight (pithHom₂Equiv F F' θ) H.of.functor :=
  ⟨rfl, rfl⟩

/-- Every 2-morphism of `PrPith` is invertible. -/
theorem isIso_pithHom₂ {k : Type u} [CommRing k] {C D : (PrPith.{u, u, u + 1} k).1} {F G : C ⟶ D}
    (η : F ⟶ G) : IsIso η :=
  @IsIso.of_groupoid _ (Bicategory.Pith.homGroupoid (B := Pr.{u, u, u + 1} k) C D) F G η

/-- Vector spaces, as an object of `PrPith`. -/
noncomputable def vectPith (k : Type u) [Field k] : (PrPith.{u, u, u + 1} k).1 :=
  ⟨vect k⟩

/-- Tensoring with a vector space, as a 1-morphism of `PrPith`. -/
noncomputable def tensorPithHom (k : Type u) [Field k] (V : ModuleCat.{u} k) :
    vectPith k ⟶ vectPith k :=
  ⟨tensorHom k V⟩

/-- The left unit constraint is a 2-morphism of `PrPith` from tensoring with the ground field
to the identity. -/
noncomputable def tensorPithHomUnit (k : Type u) [Field k] :
    tensorPithHom k (𝟙_ (ModuleCat.{u} k)) ⟶ 𝟙 (vectPith k) :=
  ⟨tensorHomUnitIso k⟩

/-- Modules over a `k`-algebra `A`, commutative or not, are an object of `PrPith`, and
regarding them as vector spaces is a 1-morphism of `PrPith` to the vector spaces. -/
noncomputable def forgetPithHom (k : Type u) [Field k] (A : Type u) [Ring A] [Algebra k A] :
    (pithObjEquiv k).symm (modules k A) ⟶ vectPith k :=
  ⟨forgetHom k A⟩

/-- The zero natural transformation, a 2-morphism of `Pr` from tensoring with the zero space to
the identity, is not a 2-morphism of `PrPith`: there is none between these 1-morphisms. -/
theorem isEmpty_pithHom₂_tensorPithHom_zero (k : Type u) [Field k] :
    Nonempty (tensorHom k (ModuleCat.of k PUnit.{u + 1}) ⟶ 𝟙 (vect k)) ∧
      IsEmpty (tensorPithHom k (ModuleCat.of k PUnit.{u + 1}) ⟶ 𝟙 (vectPith k)) :=
  ⟨⟨show tensorLeft (ModuleCat.of k PUnit.{u + 1}) ⟶ 𝟭 (ModuleCat.{u} k) from
      { app := fun _ => 0 }⟩,
    ⟨fun η => (isEmpty_iso_tensorHom_zero k).false η.iso⟩⟩

end CategoryTheory.Pr.Sanity

/-! ### Compact projective objects

`CategoryTheory.Linear.IsCompactProjective k X` asks that the functor of morphisms out of `X`, with
values in `k`-modules, preserves all small colimits.  The ground ring is compact projective
among its modules; over a field the compact projective vector spaces are the finite-dimensional
ones, so the space of finitely supported sequences is not one; the abelian group `ℤ / 2` is not
one either, because a compact projective object is projective.  A compact projective object is
also finitely presentable, that is, morphisms out of it commute with filtered colimits.  Neither
property is enough alone: the finitely supported sequences are projective, and over the
polynomial ring the module `k[X] ⧸ (X)` is finitely presentable.  The regular module of a
commutative algebra is compact projective.  Over a field the notion is the one of
`PrTensor.IsCompactProjective`. -/

namespace CategoryTheory.Pr.Sanity

open Limits Opposite

universe w v u

/-- The ground ring is a compact projective object of the category of its modules: morphisms
out of it are the elements of the target. -/
theorem isCompactProjective_moduleCat_self (k : Type u) [CommRing k] :
    Linear.IsCompactProjective k (ModuleCat.of k k : ModuleCat.{u} k) := by
  have e : (linearCoyoneda k (ModuleCat.{u} k)).obj (op (ModuleCat.of k k)) ≅ 𝟭 (ModuleCat.{u} k) :=
    NatIso.ofComponents
      (fun M => (ModuleCat.homLinearEquiv.trans (LinearMap.ringLmapEquivSelf k k M)).toModuleIso)
      (fun {M N} f => by
        ext g
        rfl)
  exact preservesColimits_of_natIso e.symm

/-- An object isomorphic to a compact projective object is compact projective. -/
theorem isCompactProjective_of_iso {k : Type u} [CommRing k] {C : Type (u + 1)} [Category.{u} C]
    [Preadditive C] [Linear k C] {X Y : C} (e : X ≅ Y) (h : Linear.IsCompactProjective k X) :
    Linear.IsCompactProjective k Y :=
  PrTensorLemmas.preservesColimits_linearCoyoneda_of_iso k e h

/-- A compact projective object is projective. -/
theorem projective_of_isCompactProjective {k : Type u} [CommRing k] {C : Type (u + 1)}
    [Category.{u} C] [Preadditive C] [Linear k C] {X : C} (h : Linear.IsCompactProjective k X) :
    Projective X :=
  PrTensorLemmas.projective_of_preservesColimits_linearCoyoneda k X h

/-- A compact projective object is finitely presentable: morphisms out of it commute with
filtered colimits. -/
theorem isFinitelyPresentable_of_isCompactProjective {k : Type u} [CommRing k]
    {C : Type (u + 1)} [Category.{u} C] [Preadditive C] [Linear k C] {X : C}
    (h : Linear.IsCompactProjective k X) : IsFinitelyPresentable.{u} X :=
  PrTensorLemmas.isFinitelyPresentable_of_preservesColimits_linearCoyoneda k X h

/-- The abelian group `ℤ / 2` is not compact projective: it is not projective. -/
theorem not_isCompactProjective_zmod_two :
    ¬ Linear.IsCompactProjective ℤ (ModuleCat.of ℤ (ZMod 2) : ModuleCat.{0} ℤ) := fun h =>
  ZMod.not_projective_int_two
    ((IsProjective.iff_projective (ZMod 2)).2 (projective_of_isCompactProjective h))

/-- A vector space over a field is compact projective exactly when it is
finite-dimensional. -/
theorem isCompactProjective_moduleCat_iff_finite (k : Type u) [Field k] (V : ModuleCat.{u} k) :
    Linear.IsCompactProjective k V ↔ Module.Finite k V :=
  ⟨PrTensorLemmas.finite_of_preservesColimits_linearCoyoneda k V,
    fun _ => PrTensorLemmas.preservesColimits_linearCoyoneda_of_finite k V⟩

/-- The space of finitely supported sequences in a field is not compact projective. -/
theorem not_isCompactProjective_finsupp_nat (k : Type u) [Field k] :
    ¬ Linear.IsCompactProjective k (ModuleCat.of k (ℕ →₀ k)) := fun h =>
  PrTensorLemmas.not_finite_finsupp_nat k ((isCompactProjective_moduleCat_iff_finite k _).1 h)

/-- Projective and not compact projective: the space of finitely supported sequences is
projective. -/
theorem projective_finsupp_nat (k : Type u) [Field k] :
    Projective (ModuleCat.of k (ℕ →₀ k)) ∧ ¬ Linear.IsCompactProjective k (ModuleCat.of k (ℕ →₀ k)) :=
  ⟨ModuleCat.projective_of_free (Finsupp.basisSingleOne (R := k) (ι := ℕ)),
    not_isCompactProjective_finsupp_nat k⟩

section Polynomial

open Polynomial

/-- Compact and not compact projective: over the polynomial ring `k[X]`, the module
`k[X] ⧸ (X)` is finitely presentable and not compact projective. -/
theorem not_isCompactProjective_polynomial_quotient (k : Type u) [Field k] :
    IsFinitelyPresentable.{u} (ModuleCat.of k[X] (k[X] ⧸ Ideal.span {(X : k[X])})) ∧
      ¬ Linear.IsCompactProjective k (ModuleCat.of k[X] (k[X] ⧸ Ideal.span {(X : k[X])})) :=
  ⟨PrTensorLemmas.isFinitelyPresentable_quotient_span_singleton _,
    PrTensorLemmas.not_preservesColimits_linearCoyoneda_quotient_span_singleton k _
      (mem_nonZeroDivisors_of_ne_zero X_ne_zero) not_isUnit_X⟩

end Polynomial

/-- The regular module of a commutative algebra `R` is a compact projective object of the
`k`-linear category of `R`-modules. -/
theorem isCompactProjective_regular (k : Type u) [Field k] (R : Type u) [CommRing R]
    [Algebra k R] : Linear.IsCompactProjective k (ModuleCat.of R R) :=
  PrTensorLemmas.preservesColimits_linearCoyoneda_regular k R

/-- Over a field, the compact projective objects are those of
`PrTensor.IsCompactProjective`. -/
theorem isCompactProjective_iff_prTensor (k : Type u) [Field k] {C : Type (u + 1)}
    [Category.{u} C] [Preadditive C] [Linear k C] (X : C) :
    Linear.IsCompactProjective k X ↔ PrTensor.IsCompactProjective k X :=
  Iff.rfl

/-- The name `CategoryTheory.IsCompactProjective` is a synonym of
`CategoryTheory.Linear.IsCompactProjective`: over a field it singles out, among the vector
spaces, the finite-dimensional ones, so the ground field has the property and the space of
finitely supported sequences does not. -/
theorem isCompactProjective_synonym_iff_finite (k : Type u) [Field k] :
    (∀ V : ModuleCat.{u} k, CategoryTheory.IsCompactProjective k V ↔ Module.Finite k V) ∧
      CategoryTheory.IsCompactProjective k (ModuleCat.of k k) ∧
        ¬ CategoryTheory.IsCompactProjective k (ModuleCat.of k (ℕ →₀ k)) :=
  ⟨fun V => isCompactProjective_moduleCat_iff_finite k V, isCompactProjective_moduleCat_self k,
    not_isCompactProjective_finsupp_nat k⟩

/-- The synonym keeps apart compact and compact projective objects: over `k[X]` the module
`k[X] ⧸ (X)` is finitely presentable, and it is not compact projective. -/
theorem not_isCompactProjective_synonym_polynomial_quotient (k : Type u) [Field k] :
    IsFinitelyPresentable.{u} (ModuleCat.of (Polynomial k)
        (Polynomial k ⧸ Ideal.span {(Polynomial.X : Polynomial k)})) ∧
      ¬ CategoryTheory.IsCompactProjective k (ModuleCat.of (Polynomial k)
        (Polynomial k ⧸ Ideal.span {(Polynomial.X : Polynomial k)})) :=
  not_isCompactProjective_polynomial_quotient k

/-- Compact projective means compact and projective: morphisms out of the object preserve filtered
colimits, which makes it compact, and they preserve finite colimits. -/
theorem isCompactProjective_synonym_iff_isFinitelyPresentable_and_preservesFiniteColimits
    {k : Type u} [CommRing k] {C : Type (u + 1)} [Category.{u} C] [Preadditive C] [Linear k C]
    [HasColimitsOfSize.{u, u} C] (X : C) :
    CategoryTheory.IsCompactProjective k X ↔ IsFinitelyPresentable.{u} X ∧
      PreservesFiniteColimits ((linearCoyoneda k C).obj (Opposite.op X)) :=
  ⟨fun h => ⟨isFinitelyPresentable_of_isCompactProjective h,
      have : PreservesColimitsOfSize.{u, u} ((linearCoyoneda k C).obj (Opposite.op X)) := h
      PreservesColimitsOfSize.preservesFiniteColimits _⟩,
    fun h => PrTensorLemmas.preservesColimits_linearCoyoneda_of_preservesFiniteColimits k X h.1 h.2⟩

/-- In an abelian category the compact projective objects are the compact objects that are
projective. -/
theorem isCompactProjective_synonym_iff_isFinitelyPresentable_and_projective
    {k : Type u} [CommRing k] {C : Type (u + 1)} [Category.{u} C] [Abelian C] [Linear k C]
    [HasColimitsOfSize.{u, u} C] (X : C) :
    CategoryTheory.IsCompactProjective k X ↔ IsFinitelyPresentable.{u} X ∧ Projective X :=
  ⟨fun h => ⟨isFinitelyPresentable_of_isCompactProjective h,
      projective_of_isCompactProjective h⟩,
    fun ⟨h, _⟩ => PrTensorLemmas.preservesColimits_linearCoyoneda_of_preservesFiniteColimits k X h
      (PrTensorLemmas.preservesFiniteColimits_linearCoyoneda_of_projective k X)⟩

end CategoryTheory.Pr.Sanity

/-! ### The full sub-2-category `Pr°`

The objects of `Pr°` are the objects of `CategoryTheory.Pr` with enough compact projectives:
a small class of compact projective objects generates them under small colimits, or, equally,
they satisfy `PrTensor.HasEnoughCompactProjectives`.  Vector spaces are one, as the ind-completion of the
finite-dimensional spaces; so are the modules over a commutative algebra; the modules over
`k[X]` on which `X` acts locally nilpotently are an object of `Pr` and not of `Pr°`.  In an
object of `Pr°` the compact projective objects detect the equality of morphisms.  As a full
sub-2-category, `Pr°` has between two of its objects all the 1-morphisms of `Pr` and all
the 2-morphisms of `Pr`, invertible or not. -/

namespace CategoryTheory.Pr.Sanity

open Limits Opposite Polynomial Bicategory

universe u

/-- The objects of `Pr°`, as a set of objects of `Pr`. -/
abbrev circ (k : Type u) [Field k] : Set (Pr.{u, u, u + 1} k) :=
  {C | HasEnoughCompactProjectives k C}

/-- An object of `Pr` is an object of `Pr°` exactly when it has enough compact projectives in the
sense of `PrTensor.HasEnoughCompactProjectives`. -/
theorem mem_circ_iff_prTensor {k : Type u} [Field k] (C : Pr.{u, u, u + 1} k) :
    C ∈ circ k ↔ PrTensor.HasEnoughCompactProjectives k C :=
  @PrTensorLemmas.exists_small_generating_iff_hasEnoughCompactProjectives k _ C _ _ _
    (hasColimits C)

/-- An object of `Pr` is an object of `Pr°` exactly when a small family of compact projective
objects generates it under small colimits. -/
theorem mem_circ_iff {k : Type u} [Field k] (C : Pr.{u, u, u + 1} k) :
    C ∈ circ k ↔ ∃ (ι : Type u) (G : ι → C), (∀ i, Linear.IsCompactProjective k (G i)) ∧
      (ObjectProperty.ofObj G).colimitsClosure (fun J : Cat.{u, u} => (J : Type u)) = ⊤ :=
  (mem_circ_iff_prTensor C).trans ⟨fun h => h.2, fun h => ⟨hasColimits C, h⟩⟩

/-- Vector spaces are an object of `Pr°`: the ground field generates them. -/
theorem vect_mem_circ (k : Type u) [Field k] : vect k ∈ circ k :=
  (mem_circ_iff _).2 ⟨PUnit.{u + 1}, fun _ => ModuleCat.of k k,
    fun _ => PrTensorLemmas.preservesColimits_linearCoyoneda_of_finite k (ModuleCat.of k k),
    PrTensorLemmas.colimitsClosure_ofObj_unit_eq_top k⟩

/-- The object `vect k` of `Pr°` is the ind-completion of a locally finite linear category,
the finite-dimensional vector spaces. -/
theorem isIndCompletion_forget₂_vect (k : Type u) [Field k] :
    PrTensor.IsIndCompletion
      (show FGModuleCat.{u} k ⥤ vect k from forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)) where
  full := inferInstanceAs (forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)).Full
  faithful := inferInstanceAs (forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)).Faithful
  isFinitelyPresentable_obj X := PrTensorLemmas.isFinitelyPresentable_of_finite k X.obj
  hasFilteredColimits := inferInstanceAs (HasFilteredColimitsOfSize.{u, u} (ModuleCat.{u} k))
  exists_isColimit Y := by
    obtain ⟨J, hJ, hJ', F, c, hc, h⟩ := PrTensorLemmas.exists_filtered_isColimit_fgModuleCat k Y
    exact ⟨J, hJ, hJ', F, c, hc, ⟨eqToIso h⟩⟩

/-- The modules over a commutative `k`-algebra `R` are an object of `Pr°`: the regular module
generates them. -/
theorem modules_mem_circ (k : Type u) [Field k] (R : Type u) [CommRing R] [Algebra k R] :
    modules k R ∈ circ k :=
  (mem_circ_iff _).2 ⟨PUnit.{u + 1}, fun _ => ModuleCat.of R R,
    fun _ => PrTensorLemmas.preservesColimits_linearCoyoneda_regular k R,
    PrTensorLemmas.colimitsClosure_ofObj_regular_eq_top R⟩

/-- The modules over the polynomial ring `k[X]` on which `X` acts locally nilpotently: an
object of `Pr`, generated under colimits by the finitely presentable modules
`k[X] ⧸ (X ^ n)`. -/
noncomputable def locallyNilpotent (k : Type u) [Field k] : Pr.{u, u, u + 1} k :=
  @Pr.mk _ _ (PrTensorLemmas.powerTorsion (X : k[X])).FullSubcategory _ _ _ <| by
    obtain ⟨ι, G, hG, hclosure⟩ :=
      PrTensorLemmas.exists_isFinitelyPresentable_colimitsClosure_eq_top_powerTorsion (X : k[X])
    exact ⟨Cardinal.aleph0, Cardinal.fact_isRegular_aleph0,
      PrTensorLemmas.isLocallyFinitelyPresentable_of_isFinitelyPresentable_of_colimitsClosure_eq_top
        G hG hclosure⟩

/-- The objects of `locallyNilpotent k` are the modules over `k[X]` each of whose elements is
killed by a power of `X`, and its morphisms are the linear maps. -/
theorem locallyNilpotent_carrier (k : Type u) [Field k] :
    (locallyNilpotent k : Type (u + 1)) = ObjectProperty.FullSubcategory
      fun M : ModuleCat.{u} k[X] => ∀ m : M, ∃ n : ℕ, (X : k[X]) ^ n • m = 0 :=
  rfl

/-- Not every object of `Pr` is an object of `Pr°`: the locally nilpotent modules over `k[X]`
do not have enough compact projectives, their only compact projective objects being zero. -/
theorem locallyNilpotent_notMem_circ (k : Type u) [Field k] : locallyNilpotent k ∉ circ k := by
  intro h
  obtain ⟨ι, G, hG, hclosure⟩ := (mem_circ_iff _).1 h
  exact PrTensorLemmas.colimitsClosure_ne_top_powerTorsion k
    (mem_nonZeroDivisors_of_ne_zero X_ne_zero) not_isUnit_X G hG hclosure

/-- In an object of `Pr°` the compact projective objects detect the equality of morphisms. -/
theorem eq_of_mem_circ {k : Type u} [Field k] {C : Pr.{u, u, u + 1} k} (hC : C ∈ circ k)
    {X Y : C} (f g : X ⟶ Y)
    (hfg : ∀ P : C, Linear.IsCompactProjective k P → ∀ a : P ⟶ X, a ≫ f = a ≫ g) : f = g := by
  obtain ⟨ι, G, hG, hclosure⟩ := (mem_circ_iff C).1 hC
  refine (PrTensorLemmas.isStrongGenerator_of_colimitsClosure_eq_top _ hclosure).1 f g ?_
  rintro _ ⟨i⟩ a
  exact hfg _ (hG i) a

/-- Vector spaces, as an object of `Pr°`. -/
noncomputable def vectCirc (k : Type u) [Field k] : (PrCirc.{u, u, u + 1} k).1 :=
  ⟨vect k, vect_mem_circ k⟩

/-- `Pr°` keeps every 1-morphism: between two objects of `Pr°` the 1-morphisms are all the
cocontinuous linear functors between them, the 1-morphisms of `Pr`. -/
def circHomEquiv {k : Type u} [Field k] (C D : (PrCirc.{u, u, u + 1} k).1) :
    (C ⟶ D) ≃ ((C.1 : Pr.{u, u, u + 1} k) ⟶ D.1) where
  toFun F := F.hom
  invFun F := InducedBicategory.mkHom F
  left_inv _ := rfl
  right_inv _ := rfl

/-- The modules over a commutative `k`-algebra `R`, as an object of `Pr°`. -/
noncomputable def modulesCirc (k : Type u) [Field k] (R : Type u) [CommRing R] [Algebra k R] :
    (PrCirc.{u, u, u + 1} k).1 :=
  ⟨modules k R, modules_mem_circ k R⟩

/-- Regarding a module over a commutative `k`-algebra `R` as a vector space is a 1-morphism of
`Pr°`, with the restriction of scalars from `R` to `k` as its functor. -/
theorem circHomEquiv_symm_forgetHom_functor (k : Type u) [Field k] (R : Type u) [CommRing R]
    [Algebra k R] :
    ((circHomEquiv (modulesCirc k R) (vectCirc k)).symm (forgetHom k R)).hom.functor =
      ModuleCat.restrictScalars.{u} (algebraMap k R) :=
  rfl

/-- `Pr°` keeps every 2-morphism: between two 1-morphisms of `Pr°` the 2-morphisms are all the
natural transformations between the underlying functors. -/
def circHom₂Equiv {k : Type u} [Field k] {C D : (PrCirc.{u, u, u + 1} k).1} (F G : C ⟶ D) :
    (F ⟶ G) ≃ (F.hom.functor ⟶ G.hom.functor) where
  toFun η := η.hom
  invFun η := ⟨η⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Identities and composites in `Pr°` are those of `Pr`: the identity functors and the
composites of functors. -/
theorem circ_comp_hom_functor {k : Type u} [Field k] {C D E : (PrCirc.{u, u, u + 1} k).1} (F : C ⟶ D)
    (G : D ⟶ E) :
    (F ≫ G).hom.functor = F.hom.functor ⋙ G.hom.functor ∧ (𝟙 C : C ⟶ C).hom.functor = 𝟭 C.1 :=
  ⟨rfl, rfl⟩

/-- The 2-morphisms of `Pr°` are not only the natural isomorphisms: the zero transformation
of the identity of vector spaces is one and is not invertible. -/
theorem not_isIso_circHom₂Equiv_symm_zeroCell (k : Type u) [Field k] :
    ¬ IsIso ((circHom₂Equiv (𝟙 (vectCirc k)) (𝟙 (vectCirc k))).symm (zeroCell k)) := by
  intro h
  refine not_isIso_zeroCell k ⟨(inv ((circHom₂Equiv (𝟙 (vectCirc k)) (𝟙 (vectCirc k))).symm
    (zeroCell k))).hom, ?_, ?_⟩
  · exact congrArg InducedBicategory.Hom₂.hom
      (IsIso.hom_inv_id ((circHom₂Equiv (𝟙 (vectCirc k)) (𝟙 (vectCirc k))).symm (zeroCell k)))
  · exact congrArg InducedBicategory.Hom₂.hom
      (IsIso.inv_hom_id ((circHom₂Equiv (𝟙 (vectCirc k)) (𝟙 (vectCirc k))).symm (zeroCell k)))

/-- The inclusion of `Pr°` in `Pr` misses an object: no object of `Pr°` is the category of
locally nilpotent modules over `k[X]`. -/
theorem forall_circ_ne_locallyNilpotent (k : Type u) [Field k] (C : (PrCirc.{u, u, u + 1} k).1) :
    (C.1 : Pr.{u, u, u + 1} k) ≠ locallyNilpotent k := fun h =>
  locallyNilpotent_notMem_circ k (h ▸ C.2)

end CategoryTheory.Pr.Sanity
