import Canon.HigherFusion.FusionTwo.Equivalence
import Canon.CategoryTheory.Bicategory.Monoidal.Fusion.TwoCategory.Sanity
import Canon.Lemmas.Bicategory.LocallyDiscreteMonoidal
import Canon.Lemmas.CategoryTheory.Bicategory.LocallyDiscreteLinear
import Canon.Lemmas.Bicategory.IdentityHomomorphism
import Canon.Lemmas.Bicategory.IdentityHomomorphismHTA2
import Mathlib.CategoryTheory.Monoidal.Discrete
import Canon.Lemmas.Bicategory.IdentityHomomorphismBHA
import Canon.Lemmas.Bicategory.IdentityHomomorphismBHA2
import Canon.Lemmas.Bicategory.QuasiInverse
import Canon.Lemmas.Bicategory.Whitehead
import Canon.CategoryTheory.Bicategory.Linear.Basic
import Canon.Lemmas.Bicategory.CompositeHomomorphismBHA2
import Canon.Lemmas.Bicategory.CompositeHomomorphismHTA2
import Canon.Lemmas.HigherFusion.FusionTwo.DoubledPoint
import Canon.Lemmas.HigherFusion.FusionTwo.GradedTwoVect.BraidedTwist
import Canon.Lemmas.HigherFusion.FusionTwo.LinearisationFunctor
import Canon.Lemmas.HigherFusion.FusionTwo.MonoidalEquivalenceSymm
import Canon.Lemmas.HigherFusion.FusionTwo.SignedPoints
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.CategoryTheory.CodiscreteCategory
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.HahnSeries.Summable

/-!
# Tests for equivalences of linear monoidal 2-categories

* **Properties.** An equivalence reaches every object up to equivalence and every 1-morphism
  between its values up to isomorphism, is a linear isomorphism on 2-morphisms, and keeps an
  identity with scalar endomorphisms so; with linear whiskerings in the target, equivalence is
  symmetric; equivalences compose, monoidal and braided equivalence are transitive, and monoidal
  equivalence is symmetric.
* **Non-strict equivalences.** Cohomologous 4-cocycles give monoidally equivalent twisted
  2-categories of graded 2-vector spaces, by an associativity cell that is not trivial, and
  cohomologous hexagonators braided equivalent ones; a single point is monoidally and braided
  equivalent to two points with a product that no strict homomorphism can match; one object with
  one 1-morphism is equivalent to one object with two, though no strict 2-functor joins them.
* **Examples.** Every linear 2-category is equivalent to itself, and every linear monoidal
  2-category monoidally, every linear braided monoidal one as a braided one; two isomorphic
  points linearise to a 2-category equivalent, both ways, to the linearised single point; an
  isomorphism of commutative groups gives braided equivalences of their linearisations in both
  directions, such as the inversion of three elements, which fixes only the unit.
* **Non-examples.** The zero 2-category is not equivalent to the finite semisimple complex
  categories, though every object of it is hit by a linear pseudofunctor from them; the identity
  of these categories is not linear from the complex scalars to their conjugates; the two monoid
  structures of two elements, as monoidal structures on one 2-category, are not monoidally
  equivalent, though the underlying 2-categories are equivalent; the trivial and the sign
  braiding of two points with a sign, linearised over two elements, are not braided equivalent,
  though their monoidal 2-categories are one; Laurent series acting on the scalars of a point as
  themselves and with exponents doubled give linear 2-categories that are not equivalent, and on
  graded 2-vector spaces monoidal and braided ones that are not; nor are, in any of the three
  senses, graded real 2-vector spaces on which a quadratic field acts by its two embeddings,
  though the identity is linear up to conjugation.
-/

namespace HigherFusion.EquivalenceSanity

open CategoryTheory Bicategory Limits
open FinSemisimpleLinCat FinSemisimpleLinCat.Deligne
open scoped Pseudofunctor.StrongTrans

universe w w₁ v₁ u₁

section General

variable {k : Type w} [Field k] {B : Type u₁} [Bicategory.{w₁, v₁} B]
  [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)]

/-- The identity of a linear 2-category is an equivalence. -/
theorem isLinearBiequivalence_id : IsLinearBiequivalence k (Pseudofunctor.id B) := by
  refine ⟨⟨fun a b => { map_add := rfl }, fun a b => { map_smul := fun _ _ => rfl }⟩,
    Pseudofunctor.id B, ?_⟩
  have h : (Pseudofunctor.id B).comp (Pseudofunctor.id B) = Pseudofunctor.id B := by
    apply Bicat.pseudofunctor_ext <;> first
      | rfl
      | (apply heq_of_eq; ext; exact Category.comp_id _)
  rw [h]
  exact ⟨⟨𝟙 _, 𝟙 _, ⟨(λ_ _).symm⟩, ⟨λ_ _⟩⟩, ⟨𝟙 _, 𝟙 _, ⟨(λ_ _).symm⟩, ⟨λ_ _⟩⟩⟩

/-- A linear 2-category is equivalent to itself. -/
theorem areLinearlyBiequivalent_self : AreLinearlyBiequivalent k B B :=
  ⟨Pseudofunctor.id B, isLinearBiequivalence_id⟩

/-- A linear monoidal 2-category is monoidally equivalent to itself. -/
theorem areMonoidallyEquivalent_self (MB : MonoidalBicategory B) :
    AreMonoidallyEquivalent k MB MB :=
  ⟨MonoidalHomomorphism.ofData (SymBicatId.monoidalId MB.tensorUnit)
    (SymBicatId.monoidalId_hta1 MB) (SymBicatId.monoidalId_hta2 MB), isLinearBiequivalence_id⟩

/-- A 2-category equivalent to one in which any two objects are equal has all objects
equivalent. -/
theorem exists_equivalence_of_subsingleton {B' : Type*} [Bicategory B'] [Subsingleton B']
    [∀ a b : B', Preadditive (a ⟶ b)] [∀ a b : B', Linear k (a ⟶ b)]
    (h : AreLinearlyBiequivalent k B B') (x y : B) :
    ∃ f : x ⟶ y, IsEquivalence f := by
  obtain ⟨F, -, G, -, ⟨σ, τ, ⟨η⟩, ⟨ε⟩⟩⟩ := h
  suffices ∀ a b : B', a = F.obj x → b = F.obj y → a = b →
      ∃ f : x ⟶ y, IsEquivalence f from this _ _ rfl rfl (Subsingleton.elim _ _)
  rintro a b rfl rfl he
  have ex : IsEquivalence (σ.app x) :=
    ⟨τ.app x, ⟨⟨η.hom.as.app x, η.inv.as.app x,
      congrArg (fun m => m.as.app x) η.hom_inv_id, congrArg (fun m => m.as.app x) η.inv_hom_id⟩⟩,
      ⟨⟨ε.hom.as.app x, ε.inv.as.app x,
      congrArg (fun m => m.as.app x) ε.hom_inv_id, congrArg (fun m => m.as.app x) ε.inv_hom_id⟩⟩⟩
  have ey : IsEquivalence (σ.app y) :=
    ⟨τ.app y, ⟨⟨η.hom.as.app y, η.inv.as.app y,
      congrArg (fun m => m.as.app y) η.hom_inv_id, congrArg (fun m => m.as.app y) η.inv_hom_id⟩⟩,
      ⟨⟨ε.hom.as.app y, ε.inv.as.app y,
      congrArg (fun m => m.as.app y) ε.hom_inv_id, congrArg (fun m => m.as.app y) ε.inv_hom_id⟩⟩⟩
  obtain ⟨s, ⟨u₁⟩, ⟨u₂⟩⟩ := ex
  obtain ⟨t, ⟨v₁⟩, ⟨v₂⟩⟩ := ey
  change F.obj x = F.obj y at he
  have key : ∀ (z z' : B) (f : x ⟶ z) (g : z ⟶ x) (f' : y ⟶ z') (g' : z' ⟶ y), z = z' →
      (𝟙 x ≅ f ≫ g) → (g ≫ f ≅ 𝟙 z) → (𝟙 y ≅ f' ≫ g') → (g' ≫ f' ≅ 𝟙 z') →
      ∃ e : x ⟶ y, IsEquivalence e := by
    rintro z _ f g f' g' rfl a₁ a₂ b₁ b₂
    exact ⟨f ≫ g', f' ≫ g,
      ⟨a₁ ≪≫ whiskerLeftIso f ((λ_ g).symm ≪≫ whiskerRightIso b₂.symm g ≪≫ α_ _ _ _) ≪≫
        (α_ _ _ _).symm⟩,
      ⟨α_ _ _ _ ≪≫ whiskerLeftIso f' ((α_ _ _ _).symm ≪≫ whiskerRightIso a₂ g' ≪≫ λ_ g') ≪≫
        b₁.symm⟩⟩
  exact key _ _ _ s _ t (congrArg G.obj he) u₁ u₂ v₁ v₂

variable {B' : Type*} [Bicategory B'] [∀ a b : B', Preadditive (a ⟶ b)]
  [∀ a b : B', Linear k (a ⟶ b)] {F : B ⥤ᵖ B'}

/-- An equivalence is a biequivalence: it is essentially surjective, and an equivalence on each
category of 1-morphisms. -/
theorem isBiequivalence_of_isLinearBiequivalence (hF : IsLinearBiequivalence k F) :
    F.IsBiequivalence := by
  obtain ⟨-, G, ⟨σ, σ', ⟨η⟩, ⟨ε⟩⟩, ⟨τ, τ', ⟨η'⟩, ⟨ε'⟩⟩⟩ := hF
  exact Pseudofunctor.isBiequivalence_of_quasiInverse F G τ'
    (fun x => ⟨Bicategory.Equivalence.mkOfAdjointifyCounit
      ⟨ε'.inv.as.app x, ε'.hom.as.app x, congrArg (fun m => m.as.app x) ε'.inv_hom_id,
        congrArg (fun m => m.as.app x) ε'.hom_inv_id⟩
      ⟨η'.inv.as.app x, η'.hom.as.app x, congrArg (fun m => m.as.app x) η'.inv_hom_id,
        congrArg (fun m => m.as.app x) η'.hom_inv_id⟩, rfl⟩)
    σ' fun x => ⟨Bicategory.Equivalence.mkOfAdjointifyCounit
      ⟨ε.inv.as.app x, ε.hom.as.app x, congrArg (fun m => m.as.app x) ε.inv_hom_id,
        congrArg (fun m => m.as.app x) ε.hom_inv_id⟩
      ⟨η.inv.as.app x, η.hom.as.app x, congrArg (fun m => m.as.app x) η.inv_hom_id,
        congrArg (fun m => m.as.app x) η.hom_inv_id⟩, rfl⟩

/-- An equivalence hits every object up to equivalence and every 1-morphism between its values up
to isomorphism, and is bijective on 2-morphisms. -/
theorem essSurj_and_bijective_of_isLinearBiequivalence (hF : IsLinearBiequivalence k F) :
    (∀ y : B', ∃ x, Nonempty (Bicategory.Equivalence (F.obj x) y)) ∧
      (∀ (a b : B) (g : F.obj a ⟶ F.obj b), ∃ f, Nonempty (F.map f ≅ g)) ∧
      ∀ (a b : B) (f g : a ⟶ b),
        Function.Bijective (F.map₂ : (f ⟶ g) → (F.map f ⟶ F.map g)) := by
  obtain ⟨ho, hm⟩ := isBiequivalence_of_isLinearBiequivalence hF
  exact ⟨ho,
    fun a b g => @Functor.EssSurj.mem_essImage _ _ _ _ (F.mapFunctor a b) (hm a b).essSurj g,
    fun a b f g => ⟨(hm a b).faithful.map_injective, (hm a b).full.map_surjective⟩⟩

/-- On 2-morphisms an equivalence is an isomorphism of vector spaces. -/
theorem exists_linearEquiv_of_isLinearBiequivalence (hF : IsLinearBiequivalence k F) {a b : B}
    (f g : a ⟶ b) : ∃ e : (f ⟶ g) ≃ₗ[k] (F.map f ⟶ F.map g), ∀ η, e η = F.map₂ η := by
  have := hF.isLinear.additive a b
  have := hF.isLinear.linear a b
  exact ⟨.ofBijective ((F.mapFunctor a b).mapLinearMap k)
    ((essSurj_and_bijective_of_isLinearBiequivalence hF).2.2 a b f g), fun _ => rfl⟩

/-- An equivalence keeps an identity with scalar endomorphisms, such as that of a simple object,
so. -/
theorem exists_smul_of_isLinearBiequivalence (hF : IsLinearBiequivalence k F) {x : B}
    (hx : ∀ η : 𝟙 x ⟶ 𝟙 x, ∃ c : k, η = c • 𝟙 (𝟙 x))
    (η : 𝟙 (F.obj x) ⟶ 𝟙 (F.obj x)) : ∃ c : k, η = c • 𝟙 (𝟙 (F.obj x)) := by
  have := hF.isLinear.additive x x
  have := hF.isLinear.linear x x
  have := (isBiequivalence_of_isLinearBiequivalence hF).2 x x
  obtain ⟨ξ, hξ⟩ := (F.mapFunctor x x).map_surjective ((F.mapId x).hom ≫ η ≫ (F.mapId x).inv)
  obtain ⟨c, rfl⟩ := hx ξ
  rw [(F.mapFunctor x x).map_smul, (F.mapFunctor x x).map_id] at hξ
  refine ⟨c, (cancel_epi (F.mapId x).hom).1 ((cancel_mono (F.mapId x).inv).1 ?_)⟩
  rw [Category.assoc]
  refine hξ.symm.trans ?_
  simp
  rfl

/-- When the target is locally linear, with linear whiskerings, equivalence of linear 2-categories
is symmetric: an inverse pseudofunctor is linear by itself. -/
theorem areLinearlyBiequivalent_symm [LocallyLinear k B'] (h : AreLinearlyBiequivalent k B B') :
    AreLinearlyBiequivalent k B' B := by
  obtain ⟨F, hF⟩ := h
  have hm := (isBiequivalence_of_isLinearBiequivalence hF).2
  obtain ⟨hl, G, hσ, hτ⟩ := hF
  refine ⟨G, ?_, F, hτ, hσ⟩
  obtain ⟨σ, σ', ⟨i⟩, ⟨j⟩⟩ := id hσ
  have inj : ∀ {x y : B'} {f g : x ⟶ y} {η ξ : F.map (G.map f) ⟶ F.map (G.map g)},
      η ▷ σ'.app y = ξ ▷ σ'.app y → η = ξ := fun {x y f g η ξ} he =>
    haveI := (Bicategory.Equivalence.mkOfAdjointifyCounit
      ⟨j.inv.as.app y, j.hom.as.app y, congrArg (fun m => m.as.app y) j.inv_hom_id,
        congrArg (fun m => m.as.app y) j.hom_inv_id⟩
      ⟨i.inv.as.app y, i.hom.as.app y, congrArg (fun m => m.as.app y) i.inv_hom_id,
        congrArg (fun m => m.as.app y) i.hom_inv_id⟩).postcompEquivalence
          (F.obj (G.obj x)) |>.fullyFaithfulFunctor.faithful
    this.map_injective he
  have nat : ∀ {x y : B'} {f g : x ⟶ y} (η : f ⟶ g),
      F.map₂ (G.map₂ η) ▷ σ'.app y ≫ (σ'.naturality g).hom =
        (σ'.naturality f).hom ≫ σ'.app x ◁ η := fun η => σ'.naturality_naturality η
  refine ⟨fun x y => ⟨fun {f g η ξ} => ?_⟩, fun x y => ⟨fun {f g} η r => ?_⟩⟩
  · have := hl.additive (G.obj x) (G.obj y)
    have := hm (G.obj x) (G.obj y)
    refine (F.mapFunctor (G.obj x) (G.obj y)).map_injective ?_
    rw [(F.mapFunctor (G.obj x) (G.obj y)).map_add]
    refine inj ((cancel_mono (σ'.naturality g).hom).1 ?_)
    show F.map₂ (G.map₂ (η + ξ)) ▷ _ ≫ _ = (F.map₂ (G.map₂ η) + F.map₂ (G.map₂ ξ)) ▷ _ ≫ _
    erw [LocallyLinear.add_whiskerRight (k := k), Preadditive.add_comp, nat, nat, nat,
      LocallyLinear.whiskerLeft_add (k := k), Preadditive.comp_add]
    rfl
  · have := hl.additive (G.obj x) (G.obj y)
    have := hl.linear (G.obj x) (G.obj y)
    have := hm (G.obj x) (G.obj y)
    refine (F.mapFunctor (G.obj x) (G.obj y)).map_injective ?_
    rw [(F.mapFunctor (G.obj x) (G.obj y)).map_smul]
    refine inj ((cancel_mono (σ'.naturality g).hom).1 ?_)
    show F.map₂ (G.map₂ (r • η)) ▷ _ ≫ _ = (r • F.map₂ (G.map₂ η)) ▷ _ ≫ _
    erw [LocallyLinear.smul_whiskerRight, Linear.smul_comp, nat, nat,
      LocallyLinear.whiskerLeft_smul, Linear.comp_smul]
    rfl

/-- Equivalences of linear 2-categories compose. -/
theorem isLinearBiequivalence_comp {B' : Type*} [Bicategory B']
    [∀ a b : B', Preadditive (a ⟶ b)] [∀ a b : B', Linear k (a ⟶ b)]
    {B'' : Type*} [Bicategory B''] [∀ a b : B'', Preadditive (a ⟶ b)]
    [∀ a b : B'', Linear k (a ⟶ b)] {F : B ⥤ᵖ B'} {G : B' ⥤ᵖ B''}
    (hF : IsLinearBiequivalence k F) (hG : IsLinearBiequivalence k G) :
    IsLinearBiequivalence k (F.comp G) := by
  obtain ⟨hFo, hFm⟩ := isBiequivalence_of_isLinearBiequivalence hF
  obtain ⟨hGo, hGm⟩ := isBiequivalence_of_isLinearBiequivalence hG
  refine ⟨⟨fun a b => ?_, fun a b => ?_⟩,
    Pseudofunctor.IsBiequivalence.isEquivalence _ ⟨fun c => ?_, fun a b => ?_⟩⟩
  · have := hF.isLinear.additive a b
    have := hG.isLinear.additive (F.obj a) (F.obj b)
    exact inferInstanceAs (F.mapFunctor a b ⋙ G.mapFunctor (F.obj a) (F.obj b)).Additive
  · have := hF.isLinear.linear a b
    have := hG.isLinear.linear (F.obj a) (F.obj b)
    exact inferInstanceAs (Functor.Linear k (F.mapFunctor a b ⋙ G.mapFunctor (F.obj a) (F.obj b)))
  · obtain ⟨b, ⟨e⟩⟩ := hGo c
    obtain ⟨a, ⟨e'⟩⟩ := hFo b
    obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := Bicategory.IsEquivalence.comp
      (⟨G.map e'.inv,
        ⟨(G.mapId (F.obj a)).symm ≪≫ G.map₂Iso e'.unit ≪≫ G.mapComp e'.hom e'.inv⟩,
        ⟨(G.mapComp e'.inv e'.hom).symm ≪≫ G.map₂Iso e'.counit ≪≫ G.mapId b⟩⟩ :
        Bicategory.IsEquivalence (G.map e'.hom))
      (⟨e.inv, ⟨e.unit⟩, ⟨e.counit⟩⟩ : Bicategory.IsEquivalence e.hom)
    exact ⟨a, ⟨Bicategory.Equivalence.mkOfAdjointifyCounit η ε⟩⟩
  · have := hFm a b
    have := hGm (F.obj a) (F.obj b)
    exact inferInstanceAs (F.mapFunctor a b ⋙ G.mapFunctor (F.obj a) (F.obj b)).IsEquivalence

/-- Equivalence of linear 2-categories is transitive. -/
theorem areLinearlyBiequivalent_trans {B' : Type*} [Bicategory B']
    [∀ a b : B', Preadditive (a ⟶ b)] [∀ a b : B', Linear k (a ⟶ b)]
    {B'' : Type*} [Bicategory B''] [∀ a b : B'', Preadditive (a ⟶ b)]
    [∀ a b : B'', Linear k (a ⟶ b)] (h : AreLinearlyBiequivalent k B B')
    (h' : AreLinearlyBiequivalent k B' B'') : AreLinearlyBiequivalent k B B'' := by
  obtain ⟨F, hF⟩ := h
  obtain ⟨G, hG⟩ := h'
  exact ⟨_, isLinearBiequivalence_comp hF hG⟩

end General

section Zero

attribute [local instance] LocallyDiscrete.preadditiveHomPUnit LocallyDiscrete.linearHomPUnit

/-- Non-example: the finite semisimple complex categories are not equivalent to the zero
2-category. -/
theorem not_areLinearlyBiequivalent_punit :
    ¬ AreLinearlyBiequivalent ℂ (FinSemisimpleLinCat.{0, 0, 0} ℂ)
      (LocallyDiscrete (Discrete PUnit.{1})) := by
  intro h
  have hF := FusionTwoCategorySanity.isFusionTwoCategory_complex
  have := hF.isLinear.toLocallyLinear
  obtain ⟨Z, hZ⟩ := hF.isFiniteSemisimpleTwoCategory.hasFiniteDirectSums.exists_isZero
  have : Subsingleton (LocallyDiscrete (Discrete PUnit.{1})) :=
    ⟨fun ⟨⟨_⟩⟩ ⟨⟨_⟩⟩ => rfl⟩
  obtain ⟨f, g, ⟨η⟩, -⟩ := exists_equivalence_of_subsingleton h (unitCat.{0, 0} ℂ) Z
  have hl := hF.isLinear.toLocallyLinear
  have hz : IsZero (f ≫ 𝟙 Z ≫ g) := ?_
  · exact FusionTwoCategorySanity.not_isZero_unit hF
      (IsZero.of_iso hz (η ≪≫ whiskerLeftIso f (λ_ g).symm))
  rw [IsZero.iff_id_eq_zero, ← whiskerLeft_id, ← id_whiskerRight,
    (IsZero.iff_id_eq_zero _).1 hZ]
  have h₁ := LocallyLinear.smul_whiskerRight (k := ℂ) (0 : ℂ) (0 : 𝟙 Z ⟶ 𝟙 Z) g
  rw [zero_smul, zero_smul] at h₁
  rw [h₁]
  have h₂ := LocallyLinear.whiskerLeft_smul (k := ℂ) f (0 : ℂ) (0 : 𝟙 Z ≫ g ⟶ 𝟙 Z ≫ g)
  rw [zero_smul, zero_smul] at h₂
  exact h₂

/-- The zero 2-category is monoidally equivalent to itself and not to the Deligne product on the
finite semisimple complex categories. -/
theorem not_areMonoidallyEquivalent_punit :
    ¬ AreMonoidallyEquivalent ℂ (monoidalBicategory.{0, 0} ℂ)
      (LocallyDiscrete.monoidalBicategory (Discrete PUnit.{1})) :=
  fun ⟨H, hH⟩ => not_areLinearlyBiequivalent_punit ⟨H.toPseudofunctor, hH⟩

end Zero

section Conjugate

/-- Non-example: the identity is linear for no change of the scalars by complex conjugation, so
it is an equivalence of bicategories that is not one of linear 2-categories. -/
theorem not_isLinearBiequivalence_id_conjugate :
    (Pseudofunctor.id (FinSemisimpleLinCat.{0, 0, 0} ℂ)).IsEquivalence ∧
    ¬ @IsLinearBiequivalence ℂ _ (FinSemisimpleLinCat.{0, 0, 0} ℂ) _ _ inferInstance
      (FinSemisimpleLinCat.{0, 0, 0} ℂ) _ _
      (fun a b => linearComp (starRingEnd ℂ) (a ⟶ b)) (Pseudofunctor.id _) := by
  refine ⟨(isLinearBiequivalence_id (k := ℂ)).isEquivalence, fun h => ?_⟩
  let U := unitCat.{0, 0} ℂ
  have h₁ : Complex.I • 𝟙 (𝟙 U) = starRingEnd ℂ Complex.I • 𝟙 (𝟙 U) :=
    @Functor.Linear.map_smul ℂ _ (U ⟶ U) (U ⟶ U) _ _ _ _ _ (linearComp (starRingEnd ℂ) (U ⟶ U)) _
      (@Pseudofunctor.IsLinear.linear ℂ _ _ _ _ _ _ _ _
        (fun a b => linearComp (starRingEnd ℂ) (a ⟶ b))
        _ (@IsLinearBiequivalence.isLinear ℂ _ _ _ _ _ _ _ _
          (fun a b => linearComp (starRingEnd ℂ) (a ⟶ b)) _ h) U U) (𝟙 U) (𝟙 U) (𝟙 _) Complex.I
  have hsimple : Simple (𝟙 U) := FusionTwoCategorySanity.simple_id_unitCat
  have := TensorCat.smul_id_injective (C := U ⟶ U) ℂ
    (fun e => Simple.not_isZero (𝟙 U) ((IsZero.iff_id_eq_zero _).2 e)) h₁
  simp [Complex.ext_iff] at this
  linarith

end Conjugate

section TwoElements

/-- Non-example: two monoidal structures on the linearisation over two elements of the category
of two points, from the group law and from the multiplication of the field, that are not
monoidally equivalent. -/
theorem not_areMonoidallyEquivalent_two :
    ¬ AreMonoidallyEquivalent (ZMod 2)
      (HigherFusion.Linearisation.monoidalBicategory (ZMod 2) (Discrete (Multiplicative (ZMod 2))))
      (HigherFusion.Linearisation.monoidalBicategory (ZMod 2)
        (Discrete (Multiplicative (Additive (ZMod 2))))) := by
  rintro ⟨H, -, G, -, ⟨σ, -, -⟩⟩
  let h : Multiplicative (ZMod 2) → Multiplicative (Additive (ZMod 2)) :=
    fun m => (H.obj ⟨⟨m⟩⟩).as.as
  have hone : (1 : Multiplicative (Additive (ZMod 2))) = h 1 :=
    Discrete.eq_of_hom (show (⟨1⟩ : Discrete (Multiplicative (Additive (ZMod 2)))) ⟶ ⟨h 1⟩
      from H.ι.hom.as)
  have hmul : ∀ a b, h a * h b = h (a * b) := fun a b =>
    Discrete.eq_of_hom (H.χ.hom.app (⟨⟨a⟩⟩, ⟨⟨b⟩⟩)).as
  let g : Multiplicative (Additive (ZMod 2)) → Multiplicative (ZMod 2) := fun m =>
    (G.obj ⟨⟨m⟩⟩).as.as
  have hgh : ∀ m, g (h m) = m := fun m => (Discrete.eq_of_hom (σ.app ⟨⟨m⟩⟩).as).symm
  have hx : ∀ x : Multiplicative (Additive (ZMod 2)), x * x = 1 → x = 1 := fun x hx =>
    (by decide : ∀ x : ZMod 2, x * x = 1 → x = 1) x hx
  let t : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  have ht : h t = h 1 := by
    have h₁ := hmul t t
    rw [show t * t = 1 from by decide, ← hone] at h₁
    rw [hx _ h₁, hone]
  exact absurd ((hgh t).symm.trans ((congrArg g ht).trans (hgh 1))) (by decide)

/-- The underlying 2-categories of the two structures are one. -/
theorem areLinearlyBiequivalent_two :
    AreLinearlyBiequivalent (ZMod 2) (Linearisation (ZMod 2) (Discrete (Multiplicative (ZMod 2))))
      (Linearisation (ZMod 2) (Discrete (Multiplicative (Additive (ZMod 2))))) :=
  areLinearlyBiequivalent_self (B := Linearisation (ZMod 2) (Discrete (Multiplicative (ZMod 2))))

end TwoElements


section Linearised

open HigherFusion.Linearisation LocallyDiscrete

/-- Two isomorphic points are equivalent, as a category, to one. -/
def twoPoints : Codiscrete Bool ≌ Discrete PUnit.{1} where
  functor := (Functor.const _).obj ⟨⟨⟩⟩
  inverse := (Functor.const _).obj ⟨true⟩
  unitIso := NatIso.ofComponents (fun _ => ⟨(), (), rfl, rfl⟩)
  counitIso := NatIso.ofComponents (fun _ => Discrete.eqToIso rfl)
  functor_unitIso_comp _ := rfl

/-- Example: the linearisations of two isomorphic points and of one point are equivalent, in both
directions, though one 2-category has two objects and the other one. -/
theorem areLinearlyBiequivalent_twoPoints :
    AreLinearlyBiequivalent (ZMod 2) (Linearisation (ZMod 2) (Codiscrete Bool))
        (Linearisation (ZMod 2) (Discrete PUnit.{1})) ∧
      AreLinearlyBiequivalent (ZMod 2) (Linearisation (ZMod 2) (Discrete PUnit.{1}))
        (Linearisation (ZMod 2) (Codiscrete Bool)) ∧
      (⟨⟨true⟩⟩ : Linearisation (ZMod 2) (Codiscrete Bool)) ≠ ⟨⟨false⟩⟩ :=
  ⟨⟨_, isLinear_mapPseudofunctor _, isEquivalence_mapPseudofunctor twoPoints⟩,
    ⟨_, isLinear_mapPseudofunctor _, isEquivalence_mapPseudofunctor twoPoints.symm⟩,
    fun h => absurd (congrArg (fun a => a.as.as) h) Bool.true_eq_false.mp⟩

/-- Doubling of exponents. -/
noncomputable def doubleExp : HahnSeries ℤ ℚ →+* HahnSeries ℤ ℚ :=
  HahnSeries.embDomainRingHom (AddMonoidHom.mulLeft (2 : ℤ))
    (fun a b h => by change 2 * a = 2 * b at h; omega)
    fun a b => by change 2 * a ≤ 2 * b ↔ a ≤ b; omega

/-- Non-example: one bicategory with two linear structures, Laurent series acting as themselves
and with exponents doubled, is biequivalent and not linearly biequivalent to itself. -/
theorem not_areLinearlyBiequivalent_twisted :
    (Pseudofunctor.id (Linearisation (HahnSeries ℤ ℚ) (Discrete PUnit.{1}))).IsEquivalence ∧
    ¬ @AreLinearlyBiequivalent (HahnSeries ℤ ℚ) _
      (Linearisation (HahnSeries ℤ ℚ) (Discrete PUnit.{1})) _ _ inferInstance
      (Linearisation (HahnSeries ℤ ℚ) (Discrete PUnit.{1})) _ _
      (fun a b => linearComp doubleExp (a ⟶ b)) := by
  refine ⟨(isLinearBiequivalence_id (k := HahnSeries ℤ ℚ)).isEquivalence, fun ⟨F, hF⟩ => ?_⟩
  let P := Linearisation (HahnSeries ℤ ℚ) (Discrete PUnit.{1})
  let x : P := ⟨⟨⟨⟩⟩⟩
  obtain ⟨c, hc⟩ := @exists_smul_of_isLinearBiequivalence (HahnSeries ℤ ℚ) _ P _ _ _ P _ _
    (fun a b => linearComp doubleExp (a ⟶ b)) F hF x
    (fun η => ⟨η.1, Subtype.ext (mul_one η.1).symm⟩) ⟨HahnSeries.single 1 1, Or.inr rfl⟩
  have h : HahnSeries.single (1 : ℤ) (1 : ℚ) = doubleExp c * 1 := congrArg Subtype.val hc
  rw [mul_one] at h
  have h' := congrArg (fun s : HahnSeries ℤ ℚ => s.coeff 1) h
  simp only [HahnSeries.coeff_single_same] at h'
  refine one_ne_zero (h'.trans (HahnSeries.embDomain_of_notMem_range ?_))
  rintro ⟨n, hn⟩
  change 2 * n = 1 at hn
  omega

attribute [local instance] discreteSymmetricCategory

variable {M N : Type} [CommGroup M] [CommGroup N]

/-- The monoidal functor of a homomorphism of commutative groups is braided. -/
local instance (f : M →* N) : (Discrete.monoidalFunctor f).Braided where
  braided _ _ := Subsingleton.elim _ _

/-- An isomorphism of commutative groups is an equivalence of their discrete categories. -/
theorem isEquivalence_monoidalFunctor (e : M ≃* N) :
    (Discrete.monoidalFunctor e.toMonoidHom).IsEquivalence :=
  (monoidalFunctor_isEquivalence_iff _).2 e.bijective

/-- Example: an isomorphism of commutative groups makes the linearisations braided equivalent in
both directions, by homomorphisms that act on objects as the isomorphism does. -/
theorem exists_braidedEquivalence_of_mulEquiv (e : M ≃* N) :
    AreBraidedEquivalent (ZMod 2)
        (MB := HigherFusion.Linearisation.monoidalBicategory (ZMod 2) (Discrete N))
        (MB' := HigherFusion.Linearisation.monoidalBicategory (ZMod 2) (Discrete M))
        (symmetricMonoidalBicategory (ZMod 2) (Discrete N)).toBraidedMonoidalBicategory
        (symmetricMonoidalBicategory (ZMod 2) (Discrete M)).toBraidedMonoidalBicategory ∧
      ∃ H : BraidedMonoidalHomomorphism
          (MB := HigherFusion.Linearisation.monoidalBicategory (ZMod 2) (Discrete M))
          (MB' := HigherFusion.Linearisation.monoidalBicategory (ZMod 2) (Discrete N))
          (symmetricMonoidalBicategory (ZMod 2) (Discrete M)).toBraidedMonoidalBicategory
          (symmetricMonoidalBicategory (ZMod 2) (Discrete N)).toBraidedMonoidalBicategory,
        IsLinearBiequivalence (ZMod 2) H.toMonoidalHomomorphism.toPseudofunctor ∧
          ∀ m : M, (H.obj ⟨⟨m⟩⟩).as.as = e m := by
  have h : ∀ {A B : Type} [CommGroup A] [CommGroup B] (f : A ≃* B),
      IsLinearBiequivalence (ZMod 2)
        (mapBraided (R := ZMod 2) (Discrete.monoidalFunctor f.toMonoidHom)).toPseudofunctor := by
    intro A B _ _ f
    have := isEquivalence_monoidalFunctor f
    exact ⟨isLinear_mapPseudofunctor _,
      isEquivalence_mapPseudofunctor (Discrete.monoidalFunctor f.toMonoidHom).asEquivalence⟩
  exact ⟨⟨_, h e.symm⟩, _, h e, fun _ => rfl⟩

/-- Example: inversion of three elements gives a braided equivalence that moves an object. -/
theorem exists_braidedEquivalence_moving :
    ∃ H : BraidedMonoidalHomomorphism
        (MB := HigherFusion.Linearisation.monoidalBicategory (ZMod 2)
          (Discrete (Multiplicative (ZMod 3))))
        (MB' := HigherFusion.Linearisation.monoidalBicategory (ZMod 2)
          (Discrete (Multiplicative (ZMod 3))))
        (symmetricMonoidalBicategory (ZMod 2)
          (Discrete (Multiplicative (ZMod 3)))).toBraidedMonoidalBicategory
        (symmetricMonoidalBicategory (ZMod 2)
          (Discrete (Multiplicative (ZMod 3)))).toBraidedMonoidalBicategory,
      IsLinearBiequivalence (ZMod 2) H.toMonoidalHomomorphism.toPseudofunctor ∧
        ∃ a, H.obj a ≠ a := by
  obtain ⟨-, H, hH, ho⟩ :=
    exists_braidedEquivalence_of_mulEquiv (MulEquiv.inv (Multiplicative (ZMod 3)))
  refine ⟨H, hH, ⟨⟨Multiplicative.ofAdd 1⟩⟩, fun hne => ?_⟩
  have h1 := (ho (Multiplicative.ofAdd 1)).symm.trans (congrArg (fun a => a.as.as) hne)
  exact absurd h1 (by decide)

/-- Example: isomorphic commutative groups give monoidally equivalent structures, so these may
live on different 2-categories and differ on the same one. -/
theorem areMonoidallyEquivalent_of_mulEquiv (e : M ≃* N) :
    AreMonoidallyEquivalent (ZMod 2)
      (HigherFusion.Linearisation.monoidalBicategory (ZMod 2) (Discrete M))
      (HigherFusion.Linearisation.monoidalBicategory (ZMod 2) (Discrete N)) := by
  obtain ⟨-, H, hH, -⟩ := exists_braidedEquivalence_of_mulEquiv e
  exact ⟨H.toMonoidalHomomorphism, hH⟩

/-- Example: inversion of three elements is a monoidal equivalence that moves an object. -/
theorem exists_monoidalEquivalence_moving :
    ∃ H : MonoidalHomomorphism
        (HigherFusion.Linearisation.monoidalBicategory (ZMod 2)
          (Discrete (Multiplicative (ZMod 3))))
        (HigherFusion.Linearisation.monoidalBicategory (ZMod 2)
          (Discrete (Multiplicative (ZMod 3)))),
      IsLinearBiequivalence (ZMod 2) H.toPseudofunctor ∧ ∃ a, H.obj a ≠ a := by
  obtain ⟨H, hH, ha⟩ := exists_braidedEquivalence_moving
  exact ⟨H.toMonoidalHomomorphism, hH, ha⟩

end Linearised

section Braided

open HigherFusion.SignedPoints

/-- A linear braided monoidal 2-category, symmetric or not, is equivalent to itself: its own
braiding is compared, and not the reverse one. -/
theorem areBraidedEquivalent_self {k : Type w} [Field k] {B : Type u₁} [Bicategory.{w₁, v₁} B]
    [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)] (MB : MonoidalBicategory B)
    (Br : BraidedMonoidalBicategory MB.toTensorAssociator MB.pentagonator MB.associahedron
      MB.tensorUnit MB.twoUnitors) :
    AreBraidedEquivalent k Br Br := by
  let S := MB.toTensorAssociator
  refine ⟨⟨MonoidalHomomorphism.ofData (SymBicatId.monoidalId MB.tensorUnit)
      (SymBicatId.monoidalId_hta1 MB) (SymBicatId.monoidalId_hta2 MB),
      fun X Y => idNat (Br.braiding.bApp X Y),
      fun {_ _ _ _} f g => SymBicatId.core_u (Br.braiding.bNat f g),
      fun X Y Z => ?_, fun X Y Z => ?_⟩, isLinearBiequivalence_id⟩
  · refine SymBicatId.core_id_bha1
      (t₁ := S.tensorHom (𝟙 (S.tensorObj X Y)) (𝟙 Z))
      (t₂ := S.tensorHom (𝟙 Y) (𝟙 (S.tensorObj Z X)))
      (t₃ := S.tensorHom (𝟙 X) (𝟙 (S.tensorObj Y Z)))
      (t₄ := S.tensorHom (𝟙 (S.tensorObj Y Z)) (𝟙 X))
      (t₅ := S.tensorHom (𝟙 (S.tensorObj Y X)) (𝟙 Z))
      (t₆ := S.tensorHom (𝟙 Y) (𝟙 (S.tensorObj X Z)))
      (Br.hexagonators.hexR X Y Z) _ ?_ (SymBicatId.omega X Y Z) (SymBicatId.omega_reduces X Y Z)
      (idNat _) (idNat_reduces _) (Br.braiding.bNat (𝟙 X) (𝟙 (S.tensorObj Y Z)))
      (bNat_id_reduces Br.braiding X (S.tensorObj Y Z)) (SymBicatId.omega Y Z X)
      (SymBicatId.omega_reduces Y Z X) _ ?_ _ ?_ (SymBicatId.omega Y X Z)
      (SymBicatId.omega_reduces Y X Z) _ ?_ _ ?_
    · change (_ ◁ 𝟙 _ ≫ 𝟙 _) ≫ (Br.hexagonators.hexR X Y Z).inv ≫ 𝟙 _ ≫ _ ◁ 𝟙 _ = _
      simp only [whiskerLeft_id, Category.id_comp, Category.comp_id]
    · exact whiskerRight_trans_idNat_reduces _ (S.tensor.map₂_id _)
    · exact tensorNat_reduces S (idNat (Br.braiding.bApp X Y)).symm (Iso.refl (𝟙 Z ≫ 𝟙 Z))
        (idNat_symm_reduces _) (refl_id_reduces Z)
    · exact whiskerRight_trans_idNat_reduces _ (S.tensor.map₂_id _)
    · exact tensorNat_reduces S (Iso.refl (𝟙 Y ≫ 𝟙 Y)) (idNat (Br.braiding.bApp X Z)).symm
        (refl_id_reduces Y) (idNat_symm_reduces _)
  · refine SymBicatId.core_id_bha2
      (t₀ := S.tensorHom (𝟙 X) (𝟙 (S.tensorObj Y Z)))
      (t₁ := S.tensorHom (𝟙 X) (𝟙 (S.tensorObj Z Y)))
      (t₂ := S.tensorHom (𝟙 (S.tensorObj X Z)) (𝟙 Y))
      (t₃ := S.tensorHom (𝟙 (S.tensorObj Z X)) (𝟙 Y))
      (t₄ := S.tensorHom (𝟙 (S.tensorObj X Y)) (𝟙 Z))
      (t₅ := S.tensorHom (𝟙 Z) (𝟙 (S.tensorObj X Y)))
      (Br.hexagonators.hexS X Y Z) _ ?_
      _ (SymBicatId.omegaStar_reduces (U := MB.tensorUnit) X Y Z) _ (idNat_reduces _)
      _ (bNat_id_reduces Br.braiding (S.tensorObj X Y) Z)
      _ (SymBicatId.omegaStar_reduces (U := MB.tensorUnit) Z X Y)
      _ (whiskerRight_trans_idNat_reduces _ (S.tensor.map₂_id _))
      _ (tensorNat_reduces S (q₁ := 𝟙 X) (q₂ := 𝟙 (S.tensorObj Y Z)) _ _ (refl_id_reduces X)
        (idNat_symm_reduces _))
      _ (SymBicatId.omegaStar_reduces (U := MB.tensorUnit) X Z Y)
      _ (whiskerRight_trans_idNat_reduces _ (S.tensor.map₂_id _))
      _ (tensorNat_reduces S (q₁ := 𝟙 (S.tensorObj X Z)) (q₂ := 𝟙 Y) _ _ (idNat_symm_reduces _)
        (refl_id_reduces Y))
    show (_ ◁ 𝟙 _ ≫ 𝟙 _) ≫ (Br.hexagonators.hexS X Y Z).inv ≫ (𝟙 _ ≫ _ ◁ 𝟙 _) = _
    simp

/-- The two symmetries have the same underlying monoidal 2-category. -/
theorem areMonoidallyEquivalent_signed :
    AreMonoidallyEquivalent (ZMod 2) (HigherFusion.Linearisation.monoidalBicategory (ZMod 2) Signed)
      (HigherFusion.Linearisation.monoidalBicategory (ZMod 2) Signed) :=
  areMonoidallyEquivalent_self _

/-- Non-example: the trivial and the sign symmetry are not braided equivalent. -/
theorem not_areBraidedEquivalent_signed :
    ¬ AreBraidedEquivalent (ZMod 2)
      (MB := HigherFusion.Linearisation.monoidalBicategory (ZMod 2) Signed)
      (MB' := HigherFusion.Linearisation.monoidalBicategory (ZMod 2) Signed)
      (braidedSigned 0) (braidedSigned 1) := by
  rintro ⟨H, -, G, ⟨τ, -⟩, -⟩
  let o : Linearisation (ZMod 2) Signed := ⟨⟨1⟩⟩
  let a := G.obj o
  have hd : (H.obj a).as.deg = 1 := congrArg Signed.deg (τ.app o).as.2.symm
  have h : ((braidedSigned 1).braiding.bApp (H.obj a) (H.obj a) ≫ H.χ.hom.app (a, a)).as.1 =
      (H.χ.hom.app (a, a) ≫ H.map ((braidedSigned 0).braiding.bApp a a)).as.1 :=
    congrArg (fun f => f.as.1) (Linearisation.eq_of_iso (H.u a a))
  have hid : (braidedSigned 0).braiding.bApp a a = 𝟙 _ := by
    show Linearisation.Hom.mk _ = Linearisation.Hom.mk _
    refine congrArg Linearisation.Hom.mk (Signed.hom_ext ?_)
    show 0 * a.as.deg * a.as.deg = (0 : ZMod 2)
    ring
  have e : (H.map ((braidedSigned 0).braiding.bApp a a)).as.1 = 0 := by
    rw [hid]
    rw [Linearisation.eq_of_iso (H.mapId _)]
    rfl
  change _ + _ = _ + (H.map ((braidedSigned 0).braiding.bApp a a)).as.1 at h
  rw [e] at h
  change 1 * (H.obj a).as.deg * (H.obj a).as.deg + _ = _ + (0 : ZMod 2) at h
  rw [hd, add_zero, mul_one, mul_one] at h
  simp at h

end Braided

section NonStrict

open GradedTwoVect

universe u v

variable {k : Type u} [Field k] {G : Type v}

/-- The identity is a linear biequivalence of graded 2-vector spaces. -/
theorem isLinearBiequivalence_gradedId :
    IsLinearBiequivalence k (Pseudofunctor.id (GradedTwoVect k G)) :=
  isLinearBiequivalence_id

/-- Example: twisting by cohomologous cocycles gives monoidally equivalent 2-categories
`2Vect_G^ω`. -/
theorem areMonoidallyEquivalent_of_coboundary [Group G] {ω ω' : (Fin 4 → G) → kˣ}
    (hω : IsNormalizedCocycle ω) (hω' : IsNormalizedCocycle ω') (ψ : G → G → G → kˣ)
    (hψ : ∀ a b, ψ a 1 b = 1)
    (h : ∀ a b c d, ψ a b c * ψ a (b * c) d * ψ b c d * ω' ![a, b, c, d] =
      ψ (a * b) c d * ψ a b (c * d) * ω ![a, b, c, d]) :
    AreMonoidallyEquivalent k (monoidal ω hω) (monoidal ω' hω') :=
  ⟨twistHomomorphism ψ hω hω' hψ h, isLinearBiequivalence_gradedId⟩

/-- Example: hexagonators that differ by the coboundary of a function of two degrees give
braided equivalent 2-categories. -/
theorem areBraidedEquivalent_of_coboundary [CommGroup G] (φ : G → G → kˣ) :
    AreBraidedEquivalent k (MB := untwisted k G) (MB' := untwisted k G)
      (oneScalars (k := k) (G := G)).braided (coboundaryScalars φ).braided :=
  ⟨coboundaryHomomorphism φ, isLinearBiequivalence_gradedId⟩

/-- The group of order three. -/
abbrev C₃ := Multiplicative (ZMod 3)

/-- A cochain of three degrees, `-1` at one triple alone. -/
def spike (a b c : C₃) : ℤˣ :=
  if a = .ofAdd 1 ∧ b = .ofAdd 1 ∧ c = .ofAdd 1 then -1 else 1

/-- Its coboundary. -/
def dSpike (g : Fin 4 → C₃) : ℤˣ :=
  spike (g 0 * g 1) (g 2) (g 3) * spike (g 0) (g 1) (g 2 * g 3) *
    (spike (g 0) (g 1) (g 2) * spike (g 0) (g 1 * g 2) (g 3) * spike (g 1) (g 2) (g 3))

/-- A non-trivial cocycle on the group of order three gives a 2-category monoidally equivalent to
the untwisted one: the equivalence cannot keep the pentagonator, which changes its sign on some
lines. -/
theorem exists_areMonoidallyEquivalent_nonstrict :
    ∃ (ω : (Fin 4 → C₃) → ℂˣ) (hω : IsNormalizedCocycle ω)
      (h₁ : IsNormalizedCocycle fun _ : Fin 4 → C₃ => (1 : ℂˣ)),
      ω ![.ofAdd 1, .ofAdd 1, .ofAdd 1, .ofAdd 2] = -1 ∧
        AreMonoidallyEquivalent ℂ (monoidal (fun _ => 1) h₁) (monoidal ω hω) := by
  let f : ℤˣ →* ℂˣ := Units.map ((Int.castRingHom ℂ) : ℤ →* ℂ)
  have h₁ : IsNormalizedCocycle fun _ : Fin 4 → C₃ => (1 : ℂˣ) :=
    ⟨fun g => by simp [groupCohomology.mulCoboundaryOf], fun _ _ => rfl⟩
  have hε : ∀ g, groupCohomology.mulCoboundaryOf (1 : C₃ →* MulAut ℤˣ) dSpike g = 1 := by
    unfold groupCohomology.mulCoboundaryOf
    decide +kernel
  have hn : ∀ g : Fin 4 → C₃, (∃ i, g i = 1) → dSpike g = 1 := by decide +kernel
  have hω : IsNormalizedCocycle fun g => f (dSpike g) := by
    refine ⟨fun g => ?_, fun g hg => by rw [hn g hg, map_one]⟩
    have h := congrArg f (hε g)
    simp only [groupCohomology.mulCoboundaryOf, MonoidHom.one_apply, MulAut.one_apply, map_mul,
      map_prod, map_zpow, map_one] at h ⊢
    exact h
  refine ⟨_, hω, h₁, ?_, areMonoidallyEquivalent_of_coboundary h₁ hω
    (fun a b c => f (spike a b c)) ?_ fun a b c d => ?_⟩
  · rw [show dSpike ![.ofAdd 1, .ofAdd 1, .ofAdd 1, .ofAdd 2] = -1 from by decide +kernel]
    exact Units.ext (by simp [f])
  · intro a b
    rw [show spike a 1 b = 1 from (by decide +kernel : ∀ a b, spike a 1 b = 1) a b, map_one]
  · simp only [← map_mul, mul_one]
    exact congrArg f ((by decide +kernel : ∀ a b c d : C₃,
      spike a b c * spike a (b * c) d * spike b c d * dSpike ![a, b, c, d] =
        spike (a * b) c d * spike a b (c * d)) a b c d)

/-- A function of two degrees whose coboundary is not trivial. -/
def pairSpike (a b : C₃) : ℂˣ := if a = .ofAdd 1 ∧ b = .ofAdd 1 then -1 else 1

/-- The braided equivalence is between two different braidings: the hexagonator changes its sign
on some lines. -/
theorem areBraidedEquivalent_nonstrict :
    (coboundaryScalars pairSpike).r (.ofAdd 1) (.ofAdd 1) (.ofAdd 2) = -1 ∧
      AreBraidedEquivalent ℂ (MB := untwisted ℂ C₃) (MB' := untwisted ℂ C₃)
        (oneScalars (k := ℂ) (G := C₃)).braided (coboundaryScalars pairSpike).braided := by
  refine ⟨?_, areBraidedEquivalent_of_coboundary pairSpike⟩
  show pairSpike _ _ / (pairSpike _ _ * pairSpike _ _) = -1
  simp [pairSpike, show (Multiplicative.ofAdd 1 : C₃) * .ofAdd 2 ≠ .ofAdd 1 from by decide,
    show (Multiplicative.ofAdd 2 : C₃) ≠ .ofAdd 1 from by decide]

open HigherFusion.Linearisation LocallyDiscrete DoubledPoint in
attribute [local instance] discreteSymmetricCategory in
/-- A point is braided, hence monoidally, equivalent to two points in which every product is the
second point and the unit is the first, though no homomorphism between them sends the product and
the unit of the point to a product and a unit on the nose. -/
theorem equivalent_doubledPoint :
    AreMonoidallyEquivalent (ZMod 2)
        (HigherFusion.Linearisation.monoidalBicategory (ZMod 2) (Discrete PUnit.{1}))
        (HigherFusion.Linearisation.monoidalBicategory (ZMod 2) Pts) ∧
      AreBraidedEquivalent (ZMod 2)
        (MB := HigherFusion.Linearisation.monoidalBicategory (ZMod 2) (Discrete PUnit.{1}))
        (MB' := HigherFusion.Linearisation.monoidalBicategory (ZMod 2) Pts)
        (symmetricMonoidalBicategory (ZMod 2) (Discrete PUnit.{1})).toBraidedMonoidalBicategory
        (symmetricMonoidalBicategory (ZMod 2) Pts).toBraidedMonoidalBicategory :=
  ⟨⟨mapMonoidal fromPoint, isLinear_mapPseudofunctor _,
      isEquivalence_mapPseudofunctor DoubledPoint.equivalence⟩,
    mapBraided fromPoint, isLinear_mapPseudofunctor _,
      isEquivalence_mapPseudofunctor DoubledPoint.equivalence⟩

open HigherFusion.Linearisation LocallyDiscrete DoubledPoint in
attribute [local instance] discreteSymmetricCategory in
/-- No homomorphism from the point sends its product and unit to a product and unit on the nose. -/
theorem not_strict_doubledPoint
    (H : MonoidalHomomorphism
      (HigherFusion.Linearisation.monoidalBicategory (ZMod 2) (Discrete PUnit.{1}))
      (HigherFusion.Linearisation.monoidalBicategory (ZMod 2) Pts))
    (o : Linearisation (ZMod 2) (Discrete PUnit.{1}))
    (hu : H.obj o = (HigherFusion.Linearisation.monoidalBicategory (ZMod 2) Pts).tensorUnit.unit) :
    (HigherFusion.Linearisation.monoidalBicategory (ZMod 2) Pts).tensorObj (H.obj o) (H.obj o) ≠
      H.obj o := fun ht =>
  Bool.noConfusion ((congrArg (fun a => a.as.val) ht).trans (congrArg (fun a => a.as.val) hu) :
    true = false)

end NonStrict

section Doubled

open GradedTwoVect

universe v
variable {G : Type v}

/-- A monoidal equivalence is an equivalence of the linear 2-categories beneath. -/
theorem areLinearlyBiequivalent_of_areMonoidallyEquivalent {k : Type w} [Field k] {B : Type u₁}
    [Bicategory.{w₁, v₁} B] [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)]
    {B' : Type*} [Bicategory B'] [∀ a b : B', Preadditive (a ⟶ b)]
    [∀ a b : B', Linear k (a ⟶ b)] {MB : MonoidalBicategory B} {MB' : MonoidalBicategory B'}
    (h : AreMonoidallyEquivalent k MB MB') : AreLinearlyBiequivalent k B B' := by
  obtain ⟨H, hH⟩ := h
  exact ⟨_, hH⟩

/-- A braided equivalence is a monoidal equivalence. -/
theorem areMonoidallyEquivalent_of_areBraidedEquivalent {k : Type w} [Field k] {B : Type u₁}
    [Bicategory.{w₁, v₁} B] [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)]
    {B' : Type*} [Bicategory B'] [∀ a b : B', Preadditive (a ⟶ b)]
    [∀ a b : B', Linear k (a ⟶ b)] {MB : MonoidalBicategory B} {MB' : MonoidalBicategory B'}
    {Br : BraidedMonoidalBicategory MB.toTensorAssociator MB.pentagonator MB.associahedron
      MB.tensorUnit MB.twoUnitors}
    {Br' : BraidedMonoidalBicategory MB'.toTensorAssociator MB'.pentagonator MB'.associahedron
      MB'.tensorUnit MB'.twoUnitors} (h : AreBraidedEquivalent k Br Br') :
    AreMonoidallyEquivalent k MB MB' := by
  obtain ⟨H, hH⟩ := h
  exact ⟨H.toMonoidalHomomorphism, hH⟩

/-- Laurent series acting on graded 2-vector spaces over them with exponents doubled. -/
noncomputable abbrev doubledLinear (X Y : GradedTwoVect (HahnSeries ℤ ℚ) G) :
    Linear (HahnSeries ℤ ℚ) (X ⟶ Y) :=
  linearComp doubleExp (X ⟶ Y)

/-- Non-example: graded 2-vector spaces over Laurent series, these acting as themselves and with
exponents doubled, are not equivalent as linear 2-categories. -/
theorem not_areLinearlyBiequivalent_doubled [Nonempty G] :
    ¬ @AreLinearlyBiequivalent (HahnSeries ℤ ℚ) _ (GradedTwoVect (HahnSeries ℤ ℚ) G) _ _
      inferInstance (GradedTwoVect (HahnSeries ℤ ℚ) G) _ _ doubledLinear := by
  rintro ⟨F, hF⟩
  let x : GradedTwoVect (HahnSeries ℤ ℚ) G := ⟨PUnit, fun _ => Classical.arbitrary G⟩
  have hb := (@essSurj_and_bijective_of_isLinearBiequivalence (HahnSeries ℤ ℚ) _ _ _ _ _ _ _ _
    doubledLinear F hF).2.2 x x (𝟙 x) (𝟙 x)
  obtain ⟨j⟩ : Nonempty (F.obj x).ι := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    have h := hb.1 (a₁ := 𝟙 (𝟙 x)) (a₂ := 0) (hom₂_ext fun b => hn.elim ((F.map (𝟙 x)).src b))
    exact one_ne_zero ((if_pos rfl).symm.trans
      (congrArg (fun η : 𝟙 x ⟶ 𝟙 x => η.mat PUnit.unit PUnit.unit) h))
  obtain ⟨c, hc⟩ := @exists_smul_of_isLinearBiequivalence (HahnSeries ℤ ℚ) _ _ _ _ _ _ _ _
    doubledLinear F hF x
    (fun η => ⟨η.mat PUnit.unit PUnit.unit, hom₂_ext fun b c => by
      rw [smul_mat, id_mat, if_pos (show b = c from rfl), mul_one]
      rfl⟩)
    ((HahnSeries.single 1 1 : HahnSeries ℤ ℚ) • 𝟙 (𝟙 (F.obj x)))
  have h : HahnSeries.single 1 1 * (𝟙 (𝟙 (F.obj x)) : 𝟙 (F.obj x) ⟶ 𝟙 (F.obj x)).mat j j =
      doubleExp c * (𝟙 (𝟙 (F.obj x)) : 𝟙 (F.obj x) ⟶ 𝟙 (F.obj x)).mat j j :=
    congrArg (fun η : 𝟙 (F.obj x) ⟶ 𝟙 (F.obj x) => η.mat j j) hc
  rw [id_mat, if_pos rfl, mul_one, mul_one] at h
  have h' := congrArg (fun s : HahnSeries ℤ ℚ => s.coeff 1) h
  simp only [HahnSeries.coeff_single_same] at h'
  refine one_ne_zero (h'.trans (HahnSeries.embDomain_of_notMem_range ?_))
  rintro ⟨n, hn⟩
  change 2 * n = 1 at hn
  omega

/-- Non-example: nor are they monoidally equivalent, whatever the cocycles of their products, though
the identity is an equivalence when scalars are forgotten. -/
theorem not_areMonoidallyEquivalent_doubled [Group G] :
    (Pseudofunctor.id (GradedTwoVect (HahnSeries ℤ ℚ) G)).IsEquivalence ∧
    ∀ (ω ω' : (Fin 4 → G) → (HahnSeries ℤ ℚ)ˣ) (hω : IsNormalizedCocycle ω)
      (hω' : IsNormalizedCocycle ω'),
      ¬ @AreMonoidallyEquivalent (HahnSeries ℤ ℚ) _ (GradedTwoVect (HahnSeries ℤ ℚ) G) _ _
        doubledLinear (GradedTwoVect (HahnSeries ℤ ℚ) G) _ _ inferInstance
        (monoidal ω hω) (monoidal ω' hω') :=
  ⟨(isLinearBiequivalence_gradedId (k := HahnSeries ℤ ℚ)).isEquivalence, fun _ _ _ _ ⟨_, hH⟩ =>
    not_areLinearlyBiequivalent_doubled (G := G)
      (@areLinearlyBiequivalent_symm (HahnSeries ℤ ℚ) _ _ _ _ doubledLinear _ _ _ _ _ ⟨_, hH⟩)⟩

/-- Non-example: nor are they braided equivalent, whatever the hexagonators of their braidings. -/
theorem not_areBraidedEquivalent_doubled [CommGroup G]
    (r r' : HexagonScalars (HahnSeries ℤ ℚ) G) :
    ¬ @AreBraidedEquivalent (HahnSeries ℤ ℚ) _ (GradedTwoVect (HahnSeries ℤ ℚ) G) _ _
      doubledLinear (GradedTwoVect (HahnSeries ℤ ℚ) G) _ _ inferInstance
      (untwisted _ G) (untwisted _ G) r.braided r'.braided :=
  fun ⟨H, hH⟩ => not_areMonoidallyEquivalent_doubled.2 _ _ _ _ ⟨H.toMonoidalHomomorphism, hH⟩

end Doubled

section Embeddings

open GradedTwoVect

universe v

variable {G : Type v}

/-- No rational number has square two. -/
local instance : Fact (∀ r : ℚ, r ^ 2 ≠ 2 + 0 * r) where
  out r h := irrational_sqrt_two.ne_rat |r| <| by
    rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by positivity)]
    push_cast
    rw [sq_abs]
    exact_mod_cast (by rw [h]; ring : (2 : ℚ) = r ^ 2)

/-- The quadratic field with a root of two. -/
abbrev RootTwo := QuadraticAlgebra ℚ 2 0

/-- Its embedding into the real numbers that makes the root positive. -/
noncomputable def realRoot : RootTwo →+* ℝ :=
  (QuadraticAlgebra.lift ⟨√2, by norm_num [Algebra.smul_def]⟩ : RootTwo →ₐ[ℚ] ℝ)

/-- The quadratic field acting on graded real 2-vector spaces by the embedding with positive
root. -/
noncomputable abbrev positiveLinear (X Y : GradedTwoVect ℝ G) : Linear RootTwo (X ⟶ Y) :=
  linearComp realRoot (X ⟶ Y)

/-- The quadratic field acting by the embedding with negative root. -/
noncomputable abbrev negativeLinear (X Y : GradedTwoVect ℝ G) : Linear RootTwo (X ⟶ Y) :=
  linearComp (realRoot.comp (starRingEnd RootTwo)) (X ⟶ Y)

/-- Non-example: graded real 2-vector spaces, a quadratic field acting by its two embeddings into
the real numbers, are not equivalent as linear 2-categories, though the identity is an equivalence
when scalars are forgotten, and linear up to conjugation. -/
theorem not_areLinearlyBiequivalent_embeddings [Nonempty G] :
    (Pseudofunctor.id (GradedTwoVect ℝ G)).IsEquivalence ∧
    ¬ @AreLinearlyBiequivalent RootTwo _ (GradedTwoVect ℝ G) _ _ positiveLinear
      (GradedTwoVect ℝ G) _ _ negativeLinear := by
  refine ⟨(isLinearBiequivalence_gradedId (k := ℝ)).isEquivalence, fun ⟨F, hF⟩ => ?_⟩
  let x : GradedTwoVect ℝ G := ⟨PUnit, fun _ => Classical.arbitrary G⟩
  obtain ⟨e, he⟩ := @exists_linearEquiv_of_isLinearBiequivalence RootTwo _ _ _ _ positiveLinear
    _ _ _ negativeLinear F hF x x (𝟙 x) (𝟙 x)
  obtain ⟨η, hη⟩ := e.surjective (√(√2) • 𝟙 (F.map (𝟙 x)))
  obtain ⟨r, rfl⟩ : ∃ r : ℝ, η = r • 𝟙 (𝟙 x) :=
    ⟨η.mat PUnit.unit PUnit.unit, hom₂_ext fun b c => by
      rw [smul_mat, id_mat, if_pos (show b = c from rfl), mul_one]
      rfl⟩
  have h₁ : e (√2 • 𝟙 (𝟙 x)) = -√2 • 𝟙 (F.map (𝟙 x)) := by
    have h := e.map_smul QuadraticAlgebra.omega (𝟙 (𝟙 x))
    change e (realRoot _ • _) = realRoot (star _) • _ at h
    simpa [he, realRoot] using h
  have h₂ : e (r ^ 2 • 𝟙 (𝟙 x)) = √2 • 𝟙 (F.map (𝟙 x)) := by
    rw [show (r ^ 2 • 𝟙 (𝟙 x) : 𝟙 x ⟶ 𝟙 x) = (r • 𝟙 (𝟙 x)) ≫ (r • 𝟙 (𝟙 x)) by
      rw [Linear.smul_comp, Linear.comp_smul, smul_smul, Category.comp_id, pow_two], he,
      F.map₂_comp, ← he, hη, Linear.smul_comp, Linear.comp_smul, smul_smul, Category.comp_id,
      Real.mul_self_sqrt (Real.sqrt_nonneg 2)]
  have h₃ := e.map_eq_zero_iff.1 ((e.map_add (√2 • 𝟙 _) (r ^ 2 • 𝟙 _)).trans
    (by rw [h₁, h₂, neg_smul, neg_add_cancel]))
  rw [← add_smul] at h₃
  have h₄ : (√2 + r ^ 2) * (𝟙 (𝟙 x) : 𝟙 x ⟶ 𝟙 x).mat PUnit.unit PUnit.unit = 0 :=
    congrArg (fun η : 𝟙 x ⟶ 𝟙 x => η.mat PUnit.unit PUnit.unit) h₃
  rw [id_mat, if_pos rfl, mul_one] at h₄
  exact absurd h₄ (by positivity)

/-- Non-example: nor are they monoidally equivalent, whatever the cocycles of their products. -/
theorem not_areMonoidallyEquivalent_embeddings [Group G] (ω ω' : (Fin 4 → G) → ℝˣ)
    (hω : IsNormalizedCocycle ω) (hω' : IsNormalizedCocycle ω') :
    ¬ @AreMonoidallyEquivalent RootTwo _ (GradedTwoVect ℝ G) _ _ positiveLinear
      (GradedTwoVect ℝ G) _ _ negativeLinear (monoidal ω hω) (monoidal ω' hω') :=
  fun ⟨_, hH⟩ => not_areLinearlyBiequivalent_embeddings.2 ⟨_, hH⟩

/-- Non-example: nor braided equivalent, whatever the hexagonators of their braidings. -/
theorem not_areBraidedEquivalent_embeddings [CommGroup G] (r r' : HexagonScalars ℝ G) :
    ¬ @AreBraidedEquivalent RootTwo _ (GradedTwoVect ℝ G) _ _ positiveLinear
      (GradedTwoVect ℝ G) _ _ negativeLinear (untwisted _ G) (untwisted _ G) r.braided r'.braided :=
  fun ⟨_, hH⟩ => not_areLinearlyBiequivalent_embeddings.2 ⟨_, hH⟩

end Embeddings

section DoubledLoop

/-- The object of a 2-category in which every composite is a second copy of the identity. -/
inductive DoubledLoop (k : Type) : Type
  /-- The object. -/
  | point : DoubledLoop k

namespace DoubledLoop

/-- The 1-morphisms: the identity and the value of every composite. -/
structure Loop (k : Type) : Type where
  /-- Whether the 1-morphism is a composite. -/
  isComposite : Bool

variable {k : Type} [CommRing k]

/-- The 2-morphisms between any two 1-morphisms are the scalars. -/
instance : Category.{0} (Loop k) where
  Hom _ _ := k
  id _ := 1
  comp c d := c * d
  id_comp := one_mul
  comp_id := mul_one
  assoc := mul_assoc

instance : Preadditive (Loop k) where
  homGroup _ _ := inferInstanceAs (AddCommGroup k)
  add_comp _ _ _ := add_mul
  comp_add _ _ _ := mul_add

instance : Linear k (Loop k) where
  homModule _ _ := inferInstanceAs (Module k k)
  smul_comp _ _ _ := smul_mul_assoc
  comp_smul _ _ _ c r d := mul_smul_comm r c d

/-- The isomorphism of scalar one between two 1-morphisms. -/
def oneIso (f g : Loop k) : f ≅ g where
  hom := (1 : k)
  inv := (1 : k)
  hom_inv_id := mul_one (1 : k)
  inv_hom_id := mul_one (1 : k)

instance : Bicategory (DoubledLoop k) where
  Hom _ _ := Loop k
  id _ := ⟨false⟩
  comp _ _ := ⟨true⟩
  homCategory _ _ := inferInstance
  whiskerLeft _ _ _ c := c
  whiskerRight c _ := c
  associator _ _ _ := oneIso _ _
  leftUnitor _ := oneIso _ _
  rightUnitor _ := oneIso _ _
  id_whiskerLeft c := ((one_mul (c * 1 : k)).trans (mul_one (c : k))).symm
  comp_whiskerLeft _ _ _ _ c := ((one_mul (c * 1 : k)).trans (mul_one (c : k))).symm
  whiskerRight_id c := ((one_mul (c * 1 : k)).trans (mul_one (c : k))).symm
  whiskerRight_comp c _ _ := ((one_mul (c * 1 : k)).trans (mul_one (c : k))).symm
  whisker_assoc _ _ _ c _ := ((one_mul (c * 1 : k)).trans (mul_one (c : k))).symm
  whisker_exchange c d := mul_comm (d : k) c
  pentagon _ _ _ _ := congrArg (fun c : k => 1 * c) (mul_one (1 : k))
  triangle _ _ := mul_one (1 : k)

instance (a b : DoubledLoop k) : Preadditive (a ⟶ b) := inferInstanceAs (Preadditive (Loop k))

instance (a b : DoubledLoop k) : Linear k (a ⟶ b) := inferInstanceAs (Linear k (Loop k))

end DoubledLoop

variable (k : Type) [Field k]

/-- Scalars as 2-morphisms of a loop and of its double. -/
def toDoubledLoop : Linearisation k (Discrete PUnit.{1}) ⥤ᵖ DoubledLoop k where
  obj _ := .point
  map _ := 𝟙 _
  map₂ η := η.1
  mapId _ := Iso.refl _
  mapComp _ _ := DoubledLoop.oneIso _ _
  map₂_id _ := rfl
  map₂_comp _ _ := rfl
  map₂_whisker_left _ _ _ c := ((one_mul (c.1 * 1 : k)).trans (mul_one c.1)).symm
  map₂_whisker_right c _ := ((one_mul (c.1 * 1 : k)).trans (mul_one c.1)).symm
  map₂_associator _ _ _ := by
    show (1 : k) = 1 * (1 * (1 * (1 * 1)))
    simp
  map₂_left_unitor _ := by
    show (1 : k) = 1 * (1 * 1)
    simp
  map₂_right_unitor _ := by
    show (1 : k) = 1 * (1 * 1)
    simp

/-- Example: one object with one 1-morphism is equivalent to one object with two 1-morphisms, the
second of which is every composite. -/
theorem areLinearlyBiequivalent_doubledLoop :
    AreLinearlyBiequivalent k (Linearisation k (Discrete PUnit.{1})) (DoubledLoop k) := by
  refine ⟨toDoubledLoop k,
    ⟨fun _ _ => { map_add := rfl }, fun _ _ => { map_smul := fun _ _ => rfl }⟩,
    Pseudofunctor.IsBiequivalence.isEquivalence _ ⟨fun c => ⟨⟨⟨⟨⟩⟩⟩, ?_⟩, fun a b => ?_⟩⟩
  · cases c
    exact ⟨Bicategory.Equivalence.id _⟩
  · exact
      { faithful := ⟨fun h => Subtype.ext h⟩
        full := ⟨fun η => ⟨⟨η, Or.inr (Subsingleton.elim _ _)⟩, rfl⟩⟩
        essSurj := ⟨fun f =>
          ⟨⟨Discrete.eqToHom (Subsingleton.elim _ _)⟩, ⟨DoubledLoop.oneIso _ _⟩⟩⟩ }

variable {k} in
/-- No pseudofunctor from the first to the second keeps the identity and its composite on the
nose. -/
theorem not_strict_doubledLoop (F : Linearisation k (Discrete PUnit.{1}) ⥤ᵖ DoubledLoop k)
    (a : Linearisation k (Discrete PUnit.{1})) (h : F.map (𝟙 a) = 𝟙 (F.obj a)) :
    F.map (𝟙 a ≫ 𝟙 a) ≠ F.map (𝟙 a) ≫ F.map (𝟙 a) := fun h' =>
  Bool.noConfusion (congrArg (fun f : DoubledLoop.Loop k => f.isComposite) (h.symm.trans h'))

end DoubledLoop

section Composite

/-- Monoidal equivalence is transitive. -/
theorem areMonoidallyEquivalent_trans {k : Type w} [Field k] {B : Type u₁}
    [Bicategory.{w₁, v₁} B] [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)]
    {B' : Type*} [Bicategory B'] [∀ a b : B', Preadditive (a ⟶ b)]
    [∀ a b : B', Linear k (a ⟶ b)] {B'' : Type*} [Bicategory B'']
    [∀ a b : B'', Preadditive (a ⟶ b)] [∀ a b : B'', Linear k (a ⟶ b)]
    {MB : MonoidalBicategory B} {MB' : MonoidalBicategory B'} {MB'' : MonoidalBicategory B''}
    (h : AreMonoidallyEquivalent k MB MB') (h' : AreMonoidallyEquivalent k MB' MB'') :
    AreMonoidallyEquivalent k MB MB'' := by
  obtain ⟨H, hH⟩ := h
  obtain ⟨K, hK⟩ := h'
  exact ⟨MonoidalHomomorphism.ofData
      (SymBicatComp.compMonoidal H.toMonoidalHomomorphismData K.toMonoidalHomomorphismData)
      (MonoidalHomomorphismData.compMonoidal_hta1 _ _ H.hta1 K.hta1)
      (MonoidalHomomorphismData.compMonoidal_hta2 _ _ H.hta2 K.hta2),
    isLinearBiequivalence_comp hH hK⟩

/-- Braided equivalence is transitive. -/
theorem areBraidedEquivalent_trans {k : Type w} [Field k] {B : Type u₁}
    [Bicategory.{w₁, v₁} B] [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)]
    {B' : Type*} [Bicategory B'] [∀ a b : B', Preadditive (a ⟶ b)]
    [∀ a b : B', Linear k (a ⟶ b)] {B'' : Type*} [Bicategory B'']
    [∀ a b : B'', Preadditive (a ⟶ b)] [∀ a b : B'', Linear k (a ⟶ b)]
    {MB : MonoidalBicategory B} {MB' : MonoidalBicategory B'} {MB'' : MonoidalBicategory B''}
    {Br : BraidedMonoidalBicategory MB.toTensorAssociator MB.pentagonator MB.associahedron
      MB.tensorUnit MB.twoUnitors}
    {Br' : BraidedMonoidalBicategory MB'.toTensorAssociator MB'.pentagonator MB'.associahedron
      MB'.tensorUnit MB'.twoUnitors}
    {Br'' : BraidedMonoidalBicategory MB''.toTensorAssociator MB''.pentagonator
      MB''.associahedron MB''.tensorUnit MB''.twoUnitors}
    (h : AreBraidedEquivalent k Br Br') (h' : AreBraidedEquivalent k Br' Br'') :
    AreBraidedEquivalent k Br Br'' := by
  obtain ⟨H, hH⟩ := h
  obtain ⟨K, hK⟩ := h'
  exact ⟨BraidedMonoidalHomomorphism.ofData
      (SymBicatComp.compBraidedData H.toBraidedMonoidalHomomorphismData
        K.toBraidedMonoidalHomomorphismData)
      (MonoidalHomomorphismData.compMonoidal_hta1 _ _ H.hta1 K.hta1)
      (MonoidalHomomorphismData.compMonoidal_hta2 _ _ H.hta2 K.hta2)
      (SymBicatComp.compBraidedData_bha1 _ _ H.bha1 K.bha1)
      (SymBicatComp.compBraidedData_bha2 _ _ H.bha2 K.bha2),
    isLinearBiequivalence_comp hH hK⟩

end Composite

section Symmetry

/-- Monoidal equivalence is symmetric: for a target with linear whiskerings an inverse of a
monoidal equivalence is itself one, though no monoidal structure is asked of it. -/
theorem areMonoidallyEquivalent_symm {k : Type w} [Field k] {B : Type u₁}
    [Bicategory.{w₁, v₁} B] [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)]
    {B' : Type*} [Bicategory B'] [∀ a b : B', Preadditive (a ⟶ b)]
    [∀ a b : B', Linear k (a ⟶ b)] [LocallyLinear k B']
    {MB : MonoidalBicategory B} {MB' : MonoidalBicategory B'}
    (h : AreMonoidallyEquivalent k MB MB') : AreMonoidallyEquivalent k MB' MB :=
  HigherFusion.areMonoidallyEquivalent_symm k h

end Symmetry

end HigherFusion.EquivalenceSanity
