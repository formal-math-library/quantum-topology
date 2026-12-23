import Canon.CategoryTheory.Bicategory.Biequivalence
import Canon.Lemmas.Bicategory.LocallyDiscreteTensor
import Canon.CategoryTheory.Bicategory.Monoidal.Homomorphism
import Canon.CategoryTheory.Bicategory.Monoidal.MonoidalTransformation
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete

/-!
# The locally discrete bicategory of a symmetric monoidal category

For a symmetric monoidal category `C`, the locally discrete bicategory `LocallyDiscrete C` (the
objects and morphisms of `C`, and only identity 2-cells) carries a symmetric monoidal structure:
the tensor product, unit, associator, unitors and braiding are those of `C`, and every structure
2-cell is one of the coherence identities of `C`.

* `CategoryTheory.LocallyDiscrete.symmetricMonoidalBicategory C`: the symmetric structure over the
  monoidal bicategory `monoidalBicategory C`.
* `syllepticMonoidalHomomorphismData F` with `hta1 F`, `hta2 F`, `bha1 F`, `bha2 F`: a braided
  monoidal functor `F` is a symmetric monoidal homomorphism.
* `toPseudofunctor_isBiequivalence_iff`: the homomorphism of a functor `F` is a biequivalence
  exactly when `F` is an equivalence of categories.
* `braidedMonoidalTransformationData τ` with `mbta1 τ`, `mbta2 τ`, `mbta3 τ`: a monoidal natural
  transformation `τ` is a symmetric monoidal transformation; its underlying transformation is
  a pseudonatural equivalence exactly when `τ` is a natural isomorphism.
* `monoidalFunctor_isEquivalence_iff`: for a homomorphism `f` of commutative monoids, the
  functor of `f` between discrete categories is an equivalence exactly when `f` is bijective.

The bundled forms are in `Canon.Models.LocallyDiscreteSymMon`.
-/

universe v u v₁ u₁ v₂ u₂

open CategoryTheory Bicategory MonoidalCategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.LocallyDiscrete

section Symmetric

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

/-- The braiding of `LocallyDiscrete C`: the braiding of `C`. -/
def braiding : Braiding (tensorAssociator C) :=
  equivOfNatIso (fun X => β_ X.1.as X.2.as) (fun f => by
    exact BraidedCategory.braiding_naturality f.1.as f.2.as)

/-- The hexagonators of `LocallyDiscrete C`: the two hexagon identities of `C`. -/
def hexagonators : Hexagonators (braiding C) where
  hexR A B D := isoOfEq (by
    show (α_ A.as B.as D.as).hom ≫ (β_ A.as (B.as ⊗ D.as)).hom ≫ (α_ B.as D.as A.as).hom =
      ((β_ A.as B.as).hom ⊗ₘ 𝟙 D.as) ≫ (α_ B.as A.as D.as).hom ≫ (𝟙 B.as ⊗ₘ (β_ A.as D.as).hom)
    rw [tensorHom_id, id_tensorHom, BraidedCategory.hexagon_forward])
  hexR_naturality := by intros; exact Subsingleton.elim _ _
  hexS A B D := isoOfEq (by
    show (α_ A.as B.as D.as).inv ≫ (β_ (A.as ⊗ B.as) D.as).hom ≫ (α_ D.as A.as B.as).inv =
      (𝟙 A.as ⊗ₘ (β_ B.as D.as).hom) ≫ (α_ A.as D.as B.as).inv ≫ ((β_ A.as D.as).hom ⊗ₘ 𝟙 B.as)
    rw [tensorHom_id, id_tensorHom, BraidedCategory.hexagon_reverse])
  hexS_naturality := by intros; exact Subsingleton.elim _ _

/-- The syllepsis of `LocallyDiscrete C`: the symmetry identity `β_{A,B} = β_{B,A}⁻¹` of `C`. -/
def syllepsis : Syllepsis (braiding C) where
  app A B := isoOfEq (by
    show (β_ A.as B.as).hom = (β_ B.as A.as).inv
    rw [SymmetricCategory.braiding_swap_eq_inv_braiding])
  naturality := by intros; exact Subsingleton.elim _ _

/-- The symmetric monoidal structure of `LocallyDiscrete C` over `monoidalBicategory C`, for a
symmetric monoidal category `C`: the braiding is that of `C`, the hexagonators are its two
hexagon identities and the syllepsis is its symmetry identity. -/
def symmetricMonoidalBicategory : SymmetricMonoidalBicategory (tensorAssociator C)
    (pentagonator C) (pentagonator_associahedron C) (tensorUnit C) (twoUnitors C) where
  braiding := braiding C
  hexagonators := hexagonators C
  shuffleOneThree _ _ _ _ := Subsingleton.elim _ _
  shuffleThreeOne _ _ _ _ := Subsingleton.elim _ _
  shuffleTwoTwo _ _ _ _ := Subsingleton.elim _ _
  breenPolytope _ _ _ := Subsingleton.elim _ _
  syllepsis := syllepsis C
  compatR _ _ _ := Subsingleton.elim _ _
  compatS _ _ _ := Subsingleton.elim _ _
  symmetric _ _ := Subsingleton.elim _ _

end Symmetric

section Functor

open Functor.LaxMonoidal Functor.Monoidal

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] (F : C ⥤ D)

/-- Monoidal homomorphism data `LocallyDiscrete C → LocallyDiscrete D` on a monoidal functor
`F : C ⥤ D`: the homomorphism is `F`, the comparison `χ` is the tensorator `μ` of `F`, the unit
comparison `ι` is its unit `ε`, and the modifications `ω`, `γ`, `δ` are the associativity and
the two unitalities of `F`. -/
def monoidalHomomorphismData [F.Monoidal] :
    MonoidalHomomorphismData (tensorUnit C) (tensorUnit D) where
  toPseudofunctor := F.toPseudofunctor
  χ := equivOfNatIso (fun X => μIso F X.1.as X.2.as) (fun f => by
    exact μ_natural F f.1.as f.2.as)
  ι := equivOfIso (εIso F)
  ω A B E := isoOfEq (by
    show (μ F A.as B.as ⊗ₘ 𝟙 (F.obj E.as)) ≫ μ F (A.as ⊗ B.as) E.as ≫
        F.map (α_ A.as B.as E.as).hom =
      (α_ (F.obj A.as) (F.obj B.as) (F.obj E.as)).hom ≫ (𝟙 (F.obj A.as) ⊗ₘ μ F B.as E.as) ≫
        μ F A.as (B.as ⊗ E.as)
    rw [tensorHom_id, id_tensorHom, Functor.LaxMonoidal.associativity])
  ω_naturality _ _ _ := Subsingleton.elim _ _
  γ A := isoOfEq (by
    show (λ_ (F.obj A.as)).hom = (ε F ⊗ₘ 𝟙 (F.obj A.as)) ≫ μ F (𝟙_ C) A.as ≫
      F.map (λ_ A.as).hom
    rw [tensorHom_id, Functor.LaxMonoidal.left_unitality])
  γ_naturality _ := Subsingleton.elim _ _
  δ A := isoOfEq (by
    show (𝟙 (F.obj A.as) ⊗ₘ ε F) ≫ μ F A.as (𝟙_ C) ≫ F.map (ρ_ A.as).hom =
      (ρ_ (F.obj A.as)).hom
    rw [id_tensorHom, Functor.LaxMonoidal.right_unitality])
  δ_naturality _ := Subsingleton.elim _ _

/-- The axiom (HTA1) holds for the data on a monoidal functor. -/
theorem hta1 [F.Monoidal] :
    (monoidalHomomorphismData F).HTA1 (monoidalBicategory C) (monoidalBicategory D) :=
  fun _ _ _ _ => Subsingleton.elim _ _

/-- The axiom (HTA2) holds for the data on a monoidal functor. -/
theorem hta2 [F.Monoidal] :
    (monoidalHomomorphismData F).HTA2 (monoidalBicategory C) (monoidalBicategory D) :=
  fun _ _ => Subsingleton.elim _ _

variable [SymmetricCategory C] [SymmetricCategory D] [F.Braided]

/-- Sylleptic monoidal homomorphism data on a braided monoidal functor `F : C ⥤ D` between
symmetric monoidal categories: the data of the monoidal functor, and the modification `u` is
the compatibility of `F` with the braidings. -/
def syllepticMonoidalHomomorphismData :
    SyllepticMonoidalHomomorphismData
      (symmetricMonoidalBicategory C).toSyllepticMonoidalBicategory
      (symmetricMonoidalBicategory D).toSyllepticMonoidalBicategory where
  toMonoidalHomomorphismData := monoidalHomomorphismData F
  u A B := isoOfEq (by
    show (β_ (F.obj A.as) (F.obj B.as)).hom ≫ μ F B.as A.as =
      μ F A.as B.as ≫ F.map (β_ A.as B.as).hom
    rw [Functor.LaxBraided.braided])
  u_naturality _ _ := Subsingleton.elim _ _
  sha1 _ _ := (subsingleton2Hom _ _).elim _ _

/-- The axiom (BHA1) holds for the data on a braided monoidal functor. -/
theorem bha1 : (syllepticMonoidalHomomorphismData F).toBraidedMonoidalHomomorphismData.BHA1 :=
  fun _ _ _ => Subsingleton.elim _ _

/-- The axiom (BHA2) holds for the data on a braided monoidal functor. -/
theorem bha2 : (syllepticMonoidalHomomorphismData F).toBraidedMonoidalHomomorphismData.BHA2 :=
  fun _ _ _ => Subsingleton.elim _ _

end Functor

section Equivalence

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D)

/-- The homomorphism `LocallyDiscrete C → LocallyDiscrete D` of a functor `F : C ⥤ D` is a
biequivalence exactly when `F` is an equivalence of categories. -/
theorem toPseudofunctor_isBiequivalence_iff :
    F.toPseudofunctor.IsBiequivalence ↔ F.IsEquivalence := by
  constructor
  · rintro ⟨hs, hl⟩
    have hfaithful : F.Faithful := by
      refine ⟨fun {X Y} f g hfg => ?_⟩
      let f' : (⟨X⟩ : LocallyDiscrete C) ⟶ ⟨Y⟩ := ⟨f⟩
      let g' : (⟨X⟩ : LocallyDiscrete C) ⟶ ⟨Y⟩ := ⟨g⟩
      have := (hl ⟨X⟩ ⟨Y⟩).full
      have η : F.toPseudofunctor.map f' ⟶ F.toPseudofunctor.map g' := eqToHom (Discrete.ext hfg)
      exact congrArg Discrete.as (eq_of_hom ((F.toPseudofunctor.mapFunctor ⟨X⟩ ⟨Y⟩).preimage η))
    have hfull : F.Full := by
      refine ⟨fun {X Y} g => ?_⟩
      let g' : F.toPseudofunctor.obj ⟨X⟩ ⟶ F.toPseudofunctor.obj ⟨Y⟩ := ⟨g⟩
      have := (hl ⟨X⟩ ⟨Y⟩).essSurj
      obtain ⟨f, ⟨e⟩⟩ := this.mem_essImage g'
      exact ⟨f.as, congrArg Discrete.as (eq_of_hom e.hom)⟩
    have hess : F.EssSurj := by
      refine ⟨fun d => ?_⟩
      obtain ⟨b, ⟨e⟩⟩ := hs ⟨d⟩
      exact ⟨b.as, ⟨⟨e.hom.as, e.inv.as, (congrArg Discrete.as (eq_of_hom e.unit.hom)).symm,
        congrArg Discrete.as (eq_of_hom e.counit.hom)⟩⟩⟩
    exact Functor.IsEquivalence.mk
  · intro h
    refine ⟨fun c => ⟨⟨F.objPreimage c.as⟩, ⟨equivOfIso (F.objObjPreimageIso c.as)⟩⟩,
      fun a b => ?_⟩
    have hfaithful : (F.toPseudofunctor.mapFunctor a b).Faithful :=
      ⟨fun _ => Subsingleton.elim _ _⟩
    have hfull : (F.toPseudofunctor.mapFunctor a b).Full := by
      refine ⟨fun {f g} η => ?_⟩
      have h : F.map f.as = F.map g.as := congrArg Discrete.as (eq_of_hom η)
      exact ⟨eqToHom (Discrete.ext (F.map_injective h)), Subsingleton.elim _ _⟩
    have hess : (F.toPseudofunctor.mapFunctor a b).EssSurj :=
      ⟨fun g => ⟨⟨F.preimage g.as⟩, ⟨isoOfEq (F.map_preimage g.as)⟩⟩⟩
    exact Functor.IsEquivalence.mk

end Equivalence

section Transformation

open Functor.LaxMonoidal

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [SymmetricCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [SymmetricCategory D]
  {F G : C ⥤ D} [F.Braided] [G.Braided] (τ : F ⟶ G) [NatTrans.IsMonoidal τ]

/-- Braided monoidal transformation data on a monoidal natural transformation `τ : F ⟶ G`
between braided monoidal functors: the components are those of `τ`, and the modifications `Π`
and `M` are the compatibilities of `τ` with the tensorators and with the units. -/
def braidedMonoidalTransformationData :
    BraidedMonoidalTransformationData
      (syllepticMonoidalHomomorphismData F).toBraidedMonoidalHomomorphismData
      (syllepticMonoidalHomomorphismData G).toBraidedMonoidalHomomorphismData where
  toStrongTrans := transOfNat (F := F.toPseudofunctor) (G := G.toPseudofunctor)
    (fun a => τ.app a.as) (fun f => τ.naturality f.as)
  tensorMod A B := isoOfEq (by
    show (τ.app A.as ⊗ₘ τ.app B.as) ≫ μ G A.as B.as = μ F A.as B.as ≫ τ.app (A.as ⊗ B.as)
    rw [NatTrans.IsMonoidal.tensor])
  tensorMod_naturality _ _ := Subsingleton.elim _ _
  unitMod := isoOfEq (by
    show ε F ≫ τ.app (𝟙_ C) = ε G
    rw [NatTrans.IsMonoidal.unit])
  bta1 _ _ := Subsingleton.elim _ _

/-- The axiom (MBTA1) holds for the data on a monoidal natural transformation. -/
theorem mbta1 : (braidedMonoidalTransformationData τ).toMonoidalTransformationData.MBTA1 :=
  fun _ _ _ => Subsingleton.elim _ _

/-- The axiom (MBTA2) holds for the data on a monoidal natural transformation. -/
theorem mbta2 : (braidedMonoidalTransformationData τ).toMonoidalTransformationData.MBTA2 :=
  fun _ => Subsingleton.elim _ _

/-- The axiom (MBTA3) holds for the data on a monoidal natural transformation. -/
theorem mbta3 : (braidedMonoidalTransformationData τ).toMonoidalTransformationData.MBTA3 :=
  fun _ => Subsingleton.elim _ _

/-- The transformation under the data on a monoidal natural transformation `τ` is a
pseudonatural equivalence exactly when `τ` is a natural isomorphism. -/
theorem isPseudonaturalEquivalence_iff :
    (braidedMonoidalTransformationData τ).toStrongTrans.IsPseudonaturalEquivalence ↔
      IsIso τ := by
  constructor
  · intro h
    have : ∀ X : C, IsIso (τ.app X) := fun X => by
      obtain ⟨e, he⟩ := h ⟨X⟩
      have he' : e.hom.as = τ.app X := congrArg Discrete.as he
      exact ⟨e.inv.as, by rw [← he']; exact (congrArg Discrete.as (eq_of_hom e.unit.hom)).symm,
        by rw [← he']; exact congrArg Discrete.as (eq_of_hom e.counit.hom)⟩
    exact NatIso.isIso_of_isIso_app τ
  · intro h a
    let e : F.obj a.as ≅ G.obj a.as := asIso (τ.app a.as)
    exact ⟨equivOfIso (a := ⟨F.obj a.as⟩) (b := ⟨G.obj a.as⟩) e, rfl⟩

end Transformation

section CommMonoid

variable {M N : Type u} [CommMonoid M] [CommMonoid N]

/-- The discrete monoidal category of a commutative monoid is symmetric. -/
@[instance_reducible]
def discreteSymmetricCategory (M : Type u) [CommMonoid M] : SymmetricCategory (Discrete M) where
  symmetry _ _ := Subsingleton.elim _ _

/-- The monoidal functor of a homomorphism `f` of commutative monoids is an equivalence of
categories exactly when `f` is bijective. -/
theorem monoidalFunctor_isEquivalence_iff (f : M →* N) :
    (Discrete.monoidalFunctor f).IsEquivalence ↔ Function.Bijective f := by
  constructor
  · intro h
    refine ⟨fun a b hab => ?_, fun n => ?_⟩
    · have g : (Discrete.monoidalFunctor f).obj ⟨a⟩ ⟶ (Discrete.monoidalFunctor f).obj ⟨b⟩ :=
        eqToHom (congrArg Discrete.mk hab)
      exact Discrete.eq_of_hom ((Discrete.monoidalFunctor f).preimage g)
    · obtain ⟨a, ⟨e⟩⟩ := h.essSurj.mem_essImage (⟨n⟩ : Discrete N)
      exact ⟨a.as, Discrete.eq_of_hom e.hom⟩
  · intro h
    have hfaithful : (Discrete.monoidalFunctor f).Faithful := ⟨fun _ => Subsingleton.elim _ _⟩
    have hfull : (Discrete.monoidalFunctor f).Full :=
      ⟨fun g => ⟨eqToHom (Discrete.ext (h.1 (Discrete.eq_of_hom g))), Subsingleton.elim _ _⟩⟩
    have hess : (Discrete.monoidalFunctor f).EssSurj := ⟨fun n => by
      obtain ⟨a, ha⟩ := h.2 n.as
      exact ⟨⟨a⟩, ⟨eqToIso (Discrete.ext ha)⟩⟩⟩
    exact Functor.IsEquivalence.mk

end CommMonoid

end CategoryTheory.LocallyDiscrete
