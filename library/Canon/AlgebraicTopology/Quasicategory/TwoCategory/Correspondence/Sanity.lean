import Canon.AlgebraicTopology.Quasicategory.TwoCategory.Correspondence
import Canon.AlgebraicTopology.Quasicategory.Presentable.Foundations.Sanity
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.ComposableArrows.Basic
import Mathlib.CategoryTheory.Functor.Currying
import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
import Mathlib.CategoryTheory.PUnit

universe w u

open CategoryTheory Bicategory Limits Pseudofunctor.StrongTrans

namespace TwoCategoryCorrespondenceSanity

/-- Every 1-morphism of `1-Cat̲^Prs` is a continuous (colimit-preserving) map. -/
theorem prLBicat_hom_preservesSmallColimits {C D : SSet.PrLBicat.{w, u}}
    (f : SSet.PrLBicat.Hom C D) :
    SSet.PreservesSmallColimits.{w} (show C.toQCat ⟶ D.toQCat from f.1).hom :=
  f.2

/-- The mapping categories of `1-Cat̲^Prs` are full subcategories of those of `1-Cat̲`: the
inclusion is full and faithful (all 2-morphisms between continuous maps are kept). -/
theorem prLBicat_homIncl_fullyFaithful (C D : SSet.PrLBicat.{w, u}) :
    (SSet.PrLBicat.homIncl C D).Full ∧ (SSet.PrLBicat.homIncl C D).Faithful :=
  ⟨⟨fun η => ⟨η, rfl⟩⟩, ⟨fun h => h⟩⟩

/-- The identity of a presentable quasi-category is a 1-morphism of `1-Cat̲^Prs` (it preserves
colimits: `SSet.PrL.instIsMultiplicative`), and it is the identity of the bicategory. -/
theorem prLBicat_id_mem (C : SSet.PrLBicat.{w, u}) :
    (∃ f : SSet.PrLBicat.Hom C C, (SSet.PrLBicat.homIncl C C).obj f = 𝟙 C.toQCat) ∧
      (SSet.PrLBicat.homIncl C C).obj (𝟙 C) = 𝟙 C.toQCat :=
  ⟨⟨⟨𝟙 C.toQCat, SSet.PrL.morphisms.id_mem ⟨C.carrier, C.isPresentable⟩⟩, rfl⟩, rfl⟩

/-- The composite in `QCat` of two continuous maps is a 1-morphism of `1-Cat̲^Prs`, and it is the
composite of the bicategory. -/
theorem prLBicat_comp_mem {C D E : SSet.PrLBicat.{w, u}} (f : C ⟶ D) (g : D ⟶ E) :
    (∃ h : SSet.PrLBicat.Hom C E, (SSet.PrLBicat.homIncl C E).obj h =
      (SSet.PrLBicat.homIncl C D).obj f ≫ (SSet.PrLBicat.homIncl D E).obj g) ∧
      (SSet.PrLBicat.homIncl C E).obj (f ≫ g) =
        (SSet.PrLBicat.homIncl C D).obj f ≫ (SSet.PrLBicat.homIncl D E).obj g := by
  refine ⟨⟨⟨f.1 ≫ g.1, ?_⟩, rfl⟩, rfl⟩
  exact SSet.PrL.morphisms.comp_mem
    (ObjectProperty.homMk (X := ⟨C.carrier, C.isPresentable⟩) (Y := ⟨D.carrier, D.isPresentable⟩)
      ((ObjectProperty.ι _).map (X := C.toQCat) (Y := D.toQCat) f.1))
    (ObjectProperty.homMk (X := ⟨D.carrier, D.isPresentable⟩) (Y := ⟨E.carrier, E.isPresentable⟩)
      ((ObjectProperty.ι _).map (X := D.toQCat) (Y := E.toQCat) g.1)) f.2 g.2

/-- `homIncl` carries the associator of `1-Cat̲^Prs` to that of `QCat`. -/
theorem prLBicat_homIncl_associator {C D E F : SSet.PrLBicat.{w, u}} (f : C ⟶ D) (g : D ⟶ E)
    (h : E ⟶ F) : (SSet.PrLBicat.homIncl C F).map (α_ f g h).hom = (α_ f.1 g.1 h.1).hom ∧
      (SSet.PrLBicat.homIncl C F).map (α_ f g h).inv = (α_ f.1 g.1 h.1).inv :=
  ⟨rfl, rfl⟩

/-- `homIncl` carries the left and right unitors of `1-Cat̲^Prs` to those of `QCat`. -/
theorem prLBicat_homIncl_unitors {C D : SSet.PrLBicat.{w, u}} (f : C ⟶ D) :
    (SSet.PrLBicat.homIncl C D).map (λ_ f).hom = (λ_ f.1).hom ∧
      (SSet.PrLBicat.homIncl C D).map (ρ_ f).hom = (ρ_ f.1).hom :=
  ⟨rfl, rfl⟩

/-- The objects of `1-Cat̲^Prs` are the objects of Canon's `SSet.PrL`. -/
def prLBicatEquivPrL : SSet.PrLBicat.{w, u} ≃ SSet.PrL.{w, u} where
  toFun C := ⟨⟨C.carrier, C.isPresentable⟩⟩
  invFun X := ⟨X.obj.obj, X.obj.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The 1-morphisms of `1-Cat̲^Prs` are the morphisms of `SSet.PrL` (`PrL.morphisms`). -/
def prLBicatHomEquiv (C D : SSet.PrLBicat.{w, u}) :
    (C ⟶ D) ≃ (prLBicatEquivPrL C ⟶ prLBicatEquivPrL D) where
  toFun f := ⟨ObjectProperty.homMk (show C.toQCat ⟶ D.toQCat from f.1).hom, f.2⟩
  invFun g := ⟨(show C.toQCat ⟶ D.toQCat from ObjectProperty.homMk g.hom.hom), g.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The bijection of 1-morphisms preserves identities and composites: the underlying 1-category
of `1-Cat̲^Prs` is `SSet.PrL`. -/
theorem prLBicatHomEquiv_id_comp (C D E : SSet.PrLBicat.{w, u}) (f : C ⟶ D) (g : D ⟶ E) :
    prLBicatHomEquiv C C (𝟙 C) = 𝟙 (prLBicatEquivPrL C) ∧
      prLBicatHomEquiv C E (f ≫ g) = prLBicatHomEquiv C D f ≫ prLBicatHomEquiv D E g :=
  ⟨rfl, rfl⟩

open Simplicial in
/-- Degenerate object of `1-Cat̲^Prs`: the point `Δ[0]`, presentable with no generators. -/
def prLBicatPoint : SSet.PrLBicat.{0, 0} :=
  ⟨Δ[0], SSet.FoundationsSanity.isPresentable_stdSimplex_zero⟩

/-- The identity functor of any (∞,2)-category is 1-fully faithful. -/
theorem isOneFullyFaithful_id (B : Type*) [Bicategory B] :
    (Pseudofunctor.id B).IsOneFullyFaithful :=
  fun _ _ => ⟨⟨fun η => ⟨η, rfl⟩⟩, ⟨fun h => h⟩⟩

/-- Non-instance: collapsing the two parallel arrows of `• ⇉ •` to a point is faithful but not
full on 1-morphisms, hence not 1-fully faithful. -/
theorem not_isOneFullyFaithful_star :
    ¬ (Functor.star WalkingParallelPair).toPseudofunctor.IsOneFullyFaithful := by
  intro h
  obtain ⟨hfull, -⟩ := h ⟨WalkingParallelPair.zero⟩ ⟨WalkingParallelPair.one⟩
  obtain ⟨φ, -⟩ := hfull.map_surjective (X := ⟨WalkingParallelPairHom.left⟩)
    (Y := ⟨WalkingParallelPairHom.right⟩) (Discrete.eqToHom (Subsingleton.elim _ _))
  have h2 := congrArg Discrete.as (LocallyDiscrete.eq_of_hom φ)
  cases h2

/-- The inclusion of the discrete category on `{0, 1}` into `• ⇉ •` is 1-fully faithful but not
an equivalence on 1-morphisms `0 → 1`: 1-full faithfulness is not local equivalence. -/
theorem isOneFullyFaithful_discrete_not_essSurj :
    (Discrete.functor id : Discrete WalkingParallelPair ⥤ _).toPseudofunctor.IsOneFullyFaithful ∧
      ¬ ((Discrete.functor id : Discrete WalkingParallelPair ⥤ _).toPseudofunctor.mapFunctor
        ⟨⟨WalkingParallelPair.zero⟩⟩ ⟨⟨WalkingParallelPair.one⟩⟩).EssSurj := by
  refine ⟨fun a b => ⟨⟨fun {f g} ψ => ⟨⟨⟨Subsingleton.elim f.as g.as⟩⟩, Subsingleton.elim _ _⟩⟩,
    ⟨fun _ => Subsingleton.elim _ _⟩⟩, fun h => ?_⟩
  obtain ⟨X, -⟩ := h.mem_essImage ⟨WalkingParallelPairHom.left⟩
  have h2 := Discrete.eq_of_hom X.as
  cases h2

/-- The bicategory `Fin 2` (`0 → 1`) with only identity 2-morphisms. -/
abbrev twoPt : Type := LocallyDiscrete (Fin 2)

/-- The 1-morphisms of `twoPt` between two objects form a subsingleton. -/
instance (s s' : twoPt) : Subsingleton (s ⟶ s') :=
  inferInstanceAs (Subsingleton (Discrete (s.as ⟶ s'.as)))

/-- `s ↦ Arrow.mk (u ▷ f)` is an equivalence of cores when all hom-categories have at most one
object and subsingleton morphisms, for `u` an identity. -/
theorem intervalPrecomp_id_core_isEquivalence (s s' : twoPt) :
    (intervalPrecomp (𝟙 (𝟙 s)) s').core.IsEquivalence where
  faithful := ⟨fun {_ _} _ _ _ => by ext; exact Subsingleton.elim _ _⟩
  full := ⟨fun {X Y} _ => ⟨(Core.isoMk (eqToIso (Subsingleton.elim X.of Y.of))).hom,
    by ext <;> exact Subsingleton.elim _ _⟩⟩
  essSurj := ⟨fun Y => ⟨⟨Y.of.left⟩, ⟨Core.isoMk (Arrow.isoMk (eqToIso (Subsingleton.elim _ _))
    (eqToIso (Subsingleton.elim _ _)) (Subsingleton.elim _ _))⟩⟩⟩

/-- Degenerate case: when 2-morphisms are trivial, `s` itself with `u = id` is `[1] ⊗ s`. -/
def intervalTensorTwoPt (s : twoPt) : IntervalTensor s where
  obj := s
  ι₀ := 𝟙 s
  ι₁ := 𝟙 s
  unit := 𝟙 _
  isEquivalence s' := intervalPrecomp_id_core_isEquivalence s s'

/-- Non-instance: in `0 → 1`, the arrow `0 → 1` with the identity 2-morphism does not exhibit
`1` as `[1] ⊗ 0`: `Maps(1, 0)` is empty but `Maps([1], Maps(0, 0))` is not. -/
theorem not_intervalTensor_one :
    ¬ ∃ T : IntervalTensor (⟨0⟩ : twoPt), T.obj = ⟨1⟩ := by
  rintro ⟨T, hT⟩
  have := (T.isEquivalence ⟨0⟩).essSurj
  obtain ⟨X, -⟩ := Functor.EssSurj.mem_essImage (intervalPrecomp T.unit ⟨0⟩).core
    ⟨Arrow.mk (𝟙 (𝟙 (⟨0⟩ : twoPt)))⟩
  have h : (T.obj.as : Fin 2) ≤ 0 := X.of.as.le
  rw [hT] at h
  exact absurd h (by decide)

/-- `IntervalTensor` is the tensor clause of `IsBivariantExtensionTarget` (GR vol. I, Ch. 8,
§1.1.5): the clause `exists_tensor` at `s` holds exactly when `[1] ⊗ s` exists. -/
theorem exists_tensor_iff_nonempty_intervalTensor {S : Type*} [Bicategory S] (s : S) :
    (∃ (t : S) (i₀ i₁ : s ⟶ t) (u : i₀ ⟶ i₁), ∀ s' : S,
      (precompArrow u s').core.IsEquivalence) ↔ Nonempty (IntervalTensor s) :=
  ⟨fun ⟨t, i₀, i₁, u, h⟩ => ⟨⟨t, i₀, i₁, u, h⟩⟩,
    fun ⟨T⟩ => ⟨T.obj, T.ι₀, T.ι₁, T.unit, T.isEquivalence⟩⟩

/-- On a target of the bivariant extension every object has a tensor `[1] ⊗ s`. -/
theorem IsBivariantExtensionTarget.nonempty_intervalTensor {S : Type*} [Bicategory S]
    (h : IsBivariantExtensionTarget S) (s : S) : Nonempty (IntervalTensor s) :=
  (exists_tensor_iff_nonempty_intervalTensor s).1 (h.exists_tensor s)

section Cylinder

variable (C : Type) [SmallCategory C]

/-- The cylinder `[1] × C` as an object of `Cat`. -/
abbrev cylCat : Cat.{0, 0} := Cat.of (Fin 2 × C)

/-- The inclusion `C → [1] × C` at the vertex `i`. -/
def cylIncl (i : Fin 2) : Cat.of C ⟶ cylCat C := (Prod.sectR i C).toCatHom

/-- The natural transformation `ι₀ → ι₁` induced by `0 → 1`. -/
def cylUnit : cylIncl C 0 ⟶ cylIncl C 1 :=
  ⟨{  app x := ((homOfLE (by decide) : (0 : Fin 2) ⟶ 1), 𝟙 x)
      naturality _ _ g := Prod.ext (Subsingleton.elim _ _)
        ((Category.comp_id g).trans (Category.id_comp g).symm) }⟩

variable {C}

/-- The curried form of a functor out of the cylinder, an arrow of `Fun(C, D)`. -/
abbrev cylCurried {D : Cat.{0, 0}} (f : cylCat C ⟶ D) : ComposableArrows (C ⥤ D) 1 :=
  Functor.curry.obj (f.toFunctor : Fin 2 × C ⥤ D)

/-- `f ↦ u ▷ f` is faithful. -/
instance cylPrecomp_faithful (D : Cat.{0, 0}) : (intervalPrecomp (cylUnit C) D).Faithful where
  map_injective {f g} η η' h := by
    have h₀ := congrArg (fun φ => φ.left.toNatTrans) h
    have h₁ := congrArg (fun φ => φ.right.toNatTrans) h
    ext ⟨i, x⟩
    fin_cases i
    · exact congrArg (fun θ => NatTrans.app θ x) h₀
    · exact congrArg (fun θ => NatTrans.app θ x) h₁

/-- `f ↦ u ▷ f` is full: a morphism of arrows is a morphism of the curried functors. -/
instance cylPrecomp_full (D : Cat.{0, 0}) : (intervalPrecomp (cylUnit C) D).Full where
  map_surjective {f g} φ := by
    let θ : cylCurried f ⟶ cylCurried g :=
      ComposableArrows.homMk₁ φ.left.toNatTrans φ.right.toNatTrans (by
        ext x
        exact (congrArg (fun θ => NatTrans.app θ x) (congrArg Cat.Hom₂.toNatTrans φ.w)).symm)
    refine ⟨⟨Functor.fullyFaithfulCurry.preimage θ⟩, ?_⟩
    have hθ := Functor.fullyFaithfulCurry.map_preimage θ
    ext x
    · exact NatTrans.congr_app (NatTrans.congr_app hθ 0) x
    · exact NatTrans.congr_app (NatTrans.congr_app hθ 1) x

/-- The functor `[1] × C → D` of an arrow `α : F₀ → F₁` of `Fun(C, D)`. -/
abbrev cylUncurried {D : Cat.{0, 0}} (α : Arrow (Cat.of C ⟶ D)) : cylCat C ⟶ D :=
  (Functor.uncurry.obj (ComposableArrows.mk₁ α.hom.toNatTrans)).toCatHom

/-- `f ↦ u ▷ f` is essentially surjective: an arrow `α` is `u ▷ cylUncurried α`. -/
instance cylPrecomp_essSurj (D : Cat.{0, 0}) : (intervalPrecomp (cylUnit C) D).EssSurj where
  mem_essImage α := ⟨cylUncurried α, ⟨Arrow.isoMk
    (Cat.Hom.isoMk (NatIso.ofComponents (fun x => Iso.refl _) (fun {X _} g => by
      change (((ComposableArrows.mk₁ α.hom.toNatTrans).map (𝟙 (0 : Fin 2))).app X ≫
        ((ComposableArrows.mk₁ α.hom.toNatTrans).obj 0).map g) ≫ 𝟙 _ =
          𝟙 _ ≫ α.left.toFunctor.map g
      erw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp,
        Category.comp_id])))
    (Cat.Hom.isoMk (NatIso.ofComponents (fun x => Iso.refl _) (fun {X _} g => by
      change (((ComposableArrows.mk₁ α.hom.toNatTrans).map (𝟙 (1 : Fin 2))).app X ≫
        ((ComposableArrows.mk₁ α.hom.toNatTrans).obj 1).map g) ≫ 𝟙 _ =
          𝟙 _ ≫ α.right.toFunctor.map g
      erw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp,
        Category.comp_id])))
    (by
      ext x
      change 𝟙 _ ≫ α.hom.toNatTrans.app x =
        (α.hom.toNatTrans.app x ≫ α.right.toFunctor.map (𝟙 x)) ≫ 𝟙 _
      erw [CategoryTheory.Functor.map_id, Category.comp_id, Category.comp_id,
        Category.id_comp])⟩⟩

/-- `f ↦ u ▷ f : Fun([1] × C, D) → Arrow(Fun(C, D))` is an equivalence. -/
instance cylPrecomp_isEquivalence (D : Cat.{0, 0}) :
    (intervalPrecomp (cylUnit C) D).IsEquivalence where

variable (C)

/-- `[1] ⊗ C = [1] × C` in `Cat`: the cylinder with the natural transformation `ι₀ → ι₁`
induced by `0 → 1` (Gaitsgory–Rozenblyum, §6.1.3: in `Cat`, `[1] ⊗ C` is `[1] × C`). -/
def intervalTensorCat : IntervalTensor (Cat.of C) where
  obj := cylCat C
  ι₀ := cylIncl C 0
  ι₁ := cylIncl C 1
  unit := cylUnit C
  isEquivalence D := (intervalPrecomp (cylUnit C) D).asEquivalence.core.isEquivalence_functor

/-- `[1] ⊗ [1]` in `Cat`: the square `[1] × [1]`, with `u` the natural transformation from the
bottom edge `{0} × [1]` to the top edge `{1} × [1]` (Gaitsgory–Rozenblyum, §6.1.3). -/
def intervalTensorCatFinTwo : IntervalTensor (Cat.of (Fin 2)) :=
  intervalTensorCat (Fin 2)

end Cylinder

/-- The empty bicategory. -/
abbrev emptyB : Type := LocallyDiscrete (Discrete PEmpty.{1})

/-- The point bicategory. -/
abbrev ptB : Type := LocallyDiscrete (Discrete PUnit.{1})

/-- The bicategory on `Bool` with only identities. -/
abbrev boolB : Type := LocallyDiscrete (Discrete Bool)

/-- The functor `∅ → pt`. -/
abbrev emptyF : emptyB ⥤ᵖ ptB := (Functor.empty _).toPseudofunctor

/-- The constant functor `pt → Bool` at `b`. -/
abbrev constB (b : Bool) : ptB ⥤ᵖ boolB := (Functor.fromPUnit ⟨b⟩).toPseudofunctor

/-- The unique natural transformation between functors out of the empty bicategory. -/
def emptyTrans (G H : emptyB ⥤ᵖ boolB) : G ⟶ H where
  app a := a.as.as.elim
  naturality {a} := a.as.as.elim
  naturality_naturality {a} := a.as.as.elim
  naturality_id a := a.as.as.elim
  naturality_comp {a} := a.as.as.elim

/-- Non-instance: along `∅ → pt`, a right Kan extension must be terminal; the constant functor at
`false` is not a right Kan extension (there is no natural transformation from `true` to it). -/
theorem not_isRightKanExtension_empty :
    ¬ Pseudofunctor.IsRightKanExtension
      (emptyTrans (emptyF.comp (constB false)) (Functor.empty _).toPseudofunctor) := by
  intro h
  have := (h (constB true)).essSurj
  obtain ⟨X, -⟩ := Functor.EssSurj.mem_essImage (Pseudofunctor.precompFunctor
    (emptyTrans (emptyF.comp (constB false)) (Functor.empty _).toPseudofunctor) (constB true)).core
    ⟨emptyTrans _ _⟩
  have h2 := Discrete.eq_of_hom (X.of.app ⟨⟨PUnit.unit⟩⟩).as
  cases h2

/-- The 1-morphisms of the point bicategory between two objects form a subsingleton. -/
instance (a b : ptB) : Subsingleton (a ⟶ b) :=
  inferInstanceAs (Subsingleton (Discrete (a.as ⟶ b.as)))

/-- The unique natural transformation between two functors into the point. -/
def ptTrans {B : Type*} [Bicategory B] (G H : B ⥤ᵖ ptB) : G ⟶ H where
  app _ := ⟨⟨⟨Subsingleton.elim _ _⟩⟩⟩
  naturality _ := eqToIso (Subsingleton.elim _ _)
  naturality_naturality _ := Subsingleton.elim _ _
  naturality_id _ := Subsingleton.elim _ _
  naturality_comp _ _ := Subsingleton.elim _ _

/-- The unique modification between two natural transformations of functors into the point. -/
def ptMod {B : Type*} [Bicategory B] {G H : B ⥤ᵖ ptB} (α β : G ⟶ H) : Modification α β where
  app _ := eqToHom (Subsingleton.elim _ _)
  naturality _ := Subsingleton.elim _ _

/-- Any two natural transformations of functors into the point are isomorphic. -/
def ptIso {B : Type*} [Bicategory B] {G H : B ⥤ᵖ ptB} (α β : G ⟶ H) : α ≅ β where
  hom := ⟨ptMod α β⟩
  inv := ⟨ptMod β α⟩
  hom_inv_id := by ext; exact Subsingleton.elim _ _
  inv_hom_id := by ext; exact Subsingleton.elim _ _

/-- Test (positive instance): along `∅ → pt`, the identity of the point with the empty
natural transformation is a right Kan extension of `∅ → pt`: for every `Ψ'`, both
`Nat(Ψ', id)` and `Nat(Ψ' ∘ ∅, ∅ → pt)` are contractible groupoids. -/
theorem isRightKanExtension_emptyF_pt :
    Pseudofunctor.IsRightKanExtension (ptTrans (emptyF.comp (Pseudofunctor.id ptB)) emptyF) :=
  fun _ =>
  { faithful := ⟨fun {_ _} _ _ _ => by ext; exact Subsingleton.elim _ _⟩
    full := ⟨fun {X Y} _ => ⟨⟨ptIso X.of Y.of⟩, by ext; exact Subsingleton.elim _ _⟩⟩
    essSurj := ⟨fun _ => ⟨⟨ptTrans _ _⟩, ⟨Core.isoMk (ptIso _ _)⟩⟩⟩ }

/-- Characterisation (easiest instance): a right Kan extension receives, from every functor
`Ψ'` with `ε' : Ψ' ∘ F → Φ`, a natural transformation `α` with `ε ∘ α|_F ≅ ε'`. -/
theorem IsRightKanExtension.exists_lift {B B' S : Type*} [Bicategory B] [Bicategory B']
    [Bicategory S] {F : B ⥤ᵖ B'} {Φ : B ⥤ᵖ S} {Ψ : B' ⥤ᵖ S} {ε : F.comp Ψ ⟶ Φ}
    (h : Pseudofunctor.IsRightKanExtension ε) (Ψ' : B' ⥤ᵖ S) (ε' : F.comp Ψ' ⟶ Φ) :
    ∃ α : Ψ' ⟶ Ψ, Nonempty ((⟨α.precomp F ≫ ε⟩ : Core (F.comp Ψ' ⟶ Φ)) ≅ ⟨ε'⟩) := by
  have := (h Ψ').essSurj
  obtain ⟨X, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (Pseudofunctor.precompFunctor ε Ψ').core ⟨ε'⟩
  exact ⟨X.of, ⟨e⟩⟩

end TwoCategoryCorrespondenceSanity

