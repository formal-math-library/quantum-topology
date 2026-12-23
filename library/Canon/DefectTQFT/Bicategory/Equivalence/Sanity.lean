/-
Tests for equivalences of bicategories.
-/
import Canon.DefectTQFT.Bicategory.Equivalence
import Canon.CategoryTheory.Bicategory.Biequivalence.Sanity
import Canon.Lemmas.Bicategory.QuasiInverse
import Canon.Lemmas.Bicategory.SimpleClassCount
import Mathlib.CategoryTheory.Bicategory.Coherence
import Mathlib.CategoryTheory.Bicategory.InducedBicategory
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.CategoryTheory.Bicategory.SingleObj

/-!
# Tests for `DefectTQFT.IsBicategoryEquivalence`

* A pseudofunctor with an inverse up to pseudonatural equivalence is one; so is an identity.
* The map from a free bicategory to its strictification and the inclusion of a skeleton are
  equivalences; an inclusion of a full sub-bicategory is one if it meets every class of objects.
* A point is equivalent to two isomorphic objects, though it does not hit both.
* Missing an object up to equivalence, a 1-morphism up to isomorphism, or a 2-morphism fails, and
  so does identifying two 2-morphisms.
-/

namespace DefectTQFT.BicategoryEquivalenceSanity

universe w₁ w₂ v₁ v₂ u₁ u₂ u₃

open CategoryTheory Bicategory Pseudofunctor

/-- An inverse up to pseudonatural equivalence makes an equivalence of bicategories. -/
theorem of_quasiInverse {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂}
    [Bicategory.{w₂, v₂} C] (H : Pseudofunctor B C) (G : Pseudofunctor C B)
    (θ : StrongTrans (H.comp G) (Pseudofunctor.id B)) (hθ : θ.IsPseudonaturalEquivalence)
    (θ' : StrongTrans (G.comp H) (Pseudofunctor.id C)) (hθ' : θ'.IsPseudonaturalEquivalence) :
    IsBicategoryEquivalence H :=
  isBiequivalence_of_quasiInverse H G θ hθ θ' hθ'

/-- The identity is an equivalence. -/
theorem id_isBicategoryEquivalence {B : Type u₁} [Bicategory.{w₁, v₁} B] :
    IsBicategoryEquivalence (Pseudofunctor.id B) :=
  ⟨fun c => ⟨c, ⟨Bicategory.Equivalence.id c⟩⟩, fun a b =>
    show (𝟭 (a ⟶ b)).IsEquivalence from inferInstance⟩

/-- The free bicategory on a quiver is equivalent to its strictification, the category of paths. -/
theorem normalize_isBicategoryEquivalence (Q : Type u₁) [Quiver.{v₁} Q] :
    IsBicategoryEquivalence (FreeBicategory.normalize Q) :=
  ⟨fun a => ⟨a.as, ⟨Bicategory.Equivalence.id a⟩⟩, fun a b =>
    letI := @FreeBicategory.homCategory Q _ a b
    (FreeBicategory.normalizeEquiv (B := Q) a b).isEquivalence_functor⟩

/-- The inclusion of a full sub-bicategory is an equivalence if and only if every object is
equivalent to one of the sub-bicategory. -/
theorem forget_isBicategoryEquivalence_iff {B : Type u₁} [Bicategory.{w₁, v₁} B] {S : Type u₃}
    (f : S → B) : IsBicategoryEquivalence (InducedBicategory.forget (F := f)).toPseudofunctor ↔
      ∀ b, ∃ s, Nonempty (Bicategory.Equivalence (f s) b) := by
  refine ⟨fun h => h.1, fun h => ⟨h, fun a b => ?_⟩⟩
  have h₁ : ((InducedBicategory.forget (F := f)).toPseudofunctor.mapFunctor a b).Faithful :=
    ⟨fun {_ _ _ _} e => InducedBicategory.hom₂_ext e⟩
  have h₂ : ((InducedBicategory.forget (F := f)).toPseudofunctor.mapFunctor a b).Full :=
    ⟨fun η => ⟨⟨η⟩, rfl⟩⟩
  have h₃ : ((InducedBicategory.forget (F := f)).toPseudofunctor.mapFunctor a b).EssSurj :=
    ⟨fun p => ⟨InducedBicategory.mkHom p, ⟨Iso.refl _⟩⟩⟩
  exact { }

/-- Every bicategory has a skeleton, a full sub-bicategory in which equivalent objects are equal and
whose inclusion is an equivalence. -/
theorem exists_skeleton (B : Type u₁) [Bicategory.{w₁, v₁} B] : ∃ (S : Type u₁) (f : S → B),
    (∀ s t, Nonempty (Bicategory.Equivalence (f s) (f t)) → s = t) ∧
      IsBicategoryEquivalence (InducedBicategory.forget (F := f)).toPseudofunctor := by
  let r : Setoid B := ⟨fun a b => Nonempty (Bicategory.Equivalence a b),
    fun a => ⟨Bicategory.Equivalence.id a⟩, nonempty_equivalence_symm, nonempty_equivalence_trans⟩
  refine ⟨Quotient r, Quotient.out, fun s t h => ?_, (forget_isBicategoryEquivalence_iff _).2
    fun b => ⟨Quotient.mk r b, Quotient.mk_out b⟩⟩
  rw [← s.out_eq, ← t.out_eq]
  exact Quotient.sound h

/-- A point is equivalent to the codiscrete category on two objects. -/
theorem point_isBicategoryEquivalence :
    IsBicategoryEquivalence
      ((Functor.const (Discrete PUnit.{1})).obj (⟨false⟩ : Codiscrete Bool)).toPseudofunctor :=
  BiequivalenceSanity.isBiequivalence_codiscrete

/-- The point `0` of `0 ≤ 1` misses `1`. -/
theorem point_not_isBicategoryEquivalence :
    ¬ IsBicategoryEquivalence
      ((Functor.const (Discrete PUnit.{1})).obj (0 : Fin 2)).toPseudofunctor :=
  BiequivalenceSanity.not_isBiequivalence_const

/-- Two separate points miss the 1-morphism `0 ≤ 1`. -/
theorem points_not_isBicategoryEquivalence :
    ¬ IsBicategoryEquivalence (Discrete.functor (fun i : Fin 2 => i)).toPseudofunctor :=
  BiequivalenceSanity.not_isBiequivalence_discrete

/-- Categories and functors without natural transformations miss 2-morphisms of `Cat`. -/
theorem discrete_cat_not_isBicategoryEquivalence :
    ¬ IsBicategoryEquivalence ((𝟭 Cat.{0, 0}).toPseudofunctor') :=
  BiequivalenceSanity.discToCat_not_isBiequivalence

/-- Abelian groups under the tensor product, as the 1-morphisms of one object, are not equivalent
to a point: homomorphisms may differ. -/
theorem abelianGroups_not_isBicategoryEquivalence
    (F : Pseudofunctor (MonoidalSingleObj (ModuleCat.{0} ℤ))
      (LocallyDiscrete (Discrete PUnit.{1}))) :
    ¬ IsBicategoryEquivalence F := by
  rintro ⟨-, h⟩
  have := h (MonoidalSingleObj.star (ModuleCat ℤ)) (MonoidalSingleObj.star (ModuleCat ℤ))
  let f (φ : ℤ →ₗ[ℤ] ℤ) : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ := ModuleCat.ofHom φ
  have h0 : f 0 = f LinearMap.id :=
    (F.mapFunctor (MonoidalSingleObj.star (ModuleCat ℤ))
      (MonoidalSingleObj.star (ModuleCat ℤ))).map_injective (Subsingleton.elim _ _)
  exact zero_ne_one (congrArg (fun g => ModuleCat.Hom.hom g (1 : ℤ)) h0)

end DefectTQFT.BicategoryEquivalenceSanity
