/-
The left unit constraint of composition on families of vector spaces.
-/
import Canon.Lemmas.BraidedDualizability.FamilyAdjunction.RegularEq
import Canon.Lemmas.BraidedDualizability.FamilyDual.CentralComposite
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# The left unit constraint on families

* `FamilyDual.exists_leftUnitConstraint_fam`: a presentation of `famAlg f g` as a composite
  with the regular algebra on the left that is, along `regular_eq_famAlg`, the pairing
  `(x, y) ↦ x ∘ f ⊗ y` is the left unit constraint (clauses of `IsLeftUnitComposite`).
-/

namespace BraidedDualizability.FamilyDual

open CategoryTheory MonoidalCategory PrTensor
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped MonoidalLeftAction MonoidalRightAction

universe u

section Coherence

variable {V : Type*} [Category V] [MonoidalCategory V] [BraidedCategory V]

/-- The braiding of the unit with itself is trivial. -/
theorem braiding_unit_unit : (β_ (𝟙_ V) (𝟙_ V)).hom = 𝟙 _ := by
  rw [← cancel_mono (λ_ (𝟙_ V)).hom, Category.id_comp, braiding_leftUnitor]
  exact unitors_equal.symm

/-- The middle-four exchange with two units on the left, contracted. -/
theorem tensorμ_unit_left (x x' : V) :
    tensorμ (𝟙_ V) x (𝟙_ V) x' ≫ (λ_ (𝟙_ V)).hom ▷ (x ⊗ x') ≫ (λ_ (x ⊗ x')).hom =
      (λ_ x).hom ⊗ₘ (λ_ x').hom := by
  have h : (β_ x (𝟙_ V)).hom = (ρ_ x).hom ≫ (λ_ x).inv := by
    rw [Iso.eq_comp_inv, braiding_leftUnitor]
  simp only [tensorμ, h, tensorHom_def]
  monoidal

/-- The middle-four exchange of two units is trivial. -/
theorem tensorμ_unit_middle (X Y : V) : tensorμ X (𝟙_ V) (𝟙_ V) Y = 𝟙 _ := by
  simp only [tensorμ, braiding_unit_unit]
  monoidal

end Coherence

attribute [local instance] famPreadditive famLinear endofunctorMonoidalCategory sectLMonoidal
  sectRMonoidal CentralAlg.leftAction CentralAlg.rightAction CentralAlg.Composite.monoidal

variable {k : Type u} [Field k] {S T K : Type u}

/-- A presentation of `famAlg f g` as the composite of the regular algebra and itself that is,
along `regular_eq_famAlg`, the exterior tensor product `(x, y) ↦ x ∘ f ⊗ y` is the left unit
constraint: it has the clauses of `IsLeftUnitComposite`, with the left unitor in every degree. -/
theorem exists_leftUnitConstraint_fam (f : K → S) (g : K → T)
    (hu : letI := (famAlg (k := k) (id : S → S) id).rightAction
      letI := (famAlg (k := k) f g).leftAction
      IsRelativeDeligneKellyProduct k
        (compositeBalanced (k := k) (id : S → S) id f g f id fun _ => rfl))
    (l : CentralAlg.Composite (CentralAlg.regular (famBr k S)) (famAlg (k := k) f g)
      (famAlg (k := k) f g))
    (hl : HEq l (centralCompositeOfUniversal (k := k) (id : S → S) id f g f id
      (fun _ => rfl) hu)) :
    let A := famBr k S
    let F := famAlg (k := k) f g
    letI := (CentralAlg.regular A).rightAction
    letI := F.leftAction
    letI := F.monoidal
    letI := l.monoidal
    ∃ ψ : ∀ y : F.carrier, (l.balanced.functor.obj (𝟙_ A.carrier)).obj y ≅ y,
      (∀ {y y' : F.carrier} (u : y ⟶ y'),
        (l.balanced.functor.obj (𝟙_ A.carrier)).map u ≫ (ψ y').hom = (ψ y).hom ≫ u) ∧
      (∀ y y' : F.carrier,
        μ (Functor.uncurry.obj l.balanced.functor) (𝟙_ A.carrier, y) (𝟙_ A.carrier, y') ≫
            (Functor.uncurry.obj l.balanced.functor).map
                (Prod.mkHom (λ_ (𝟙_ A.carrier)).hom (𝟙 (y ⊗ y'))) ≫
              (ψ (y ⊗ y')).hom =
          (ψ y).hom ⊗ₘ (ψ y').hom) ∧
      (ε (Functor.uncurry.obj l.balanced.functor) ≫ (ψ (𝟙_ F.carrier)).hom =
        𝟙 (𝟙_ F.carrier)) ∧
      ∀ (a : A.carrier) (b : (famBr k T).carrier),
        l.centralIso.hom.app (a, b) =
          (l.balanced.functor.map ((ρ_ a).hom ≫ (λ_ a).inv ≫
                (𝟙_ A.carrier ◁ (λ_ a).inv))).app (F.right.obj b).1 ≫
            (l.balanced.balancing (𝟙_ A.carrier) a (F.right.obj b).1).hom ≫
              (ψ (a ⊙ₗ (F.right.obj b).1)).hom ≫
                (μ F.functor (a, 𝟙_ (famBr k T).bop.carrier) (𝟙_ A.carrier, b)).f ≫
                  (F.functor.map
                    (Prod.mkHom (ρ_ a).hom (λ_ (b : (famBr k T).bop.carrier)).hom)).f := by
  suffices key : ∀ (Φ : (famBr k S).carrier × (famBr k S).bop.carrier ⥤ Center (Fam k S))
      (M : Φ.Monoidal) (hb : TensorCat.IsProdBraided Φ)
      (hc : IsCocontinuousBilinear k (Functor.curry.obj (Φ ⋙ Center.forget (Fam k S)))),
      let R : CentralAlg (famBr k S) (famBr k S) :=
        { toTensCat := famTens k S, functor := Φ, monoidal := M, isProdBraided := hb,
          isCocontinuousBilinear := hc }
      R = famAlg (k := k) (id : S → S) id →
      ∀ hR : ∀ a b : Fam k S, (Φ.obj (a, b)).1 = a ⊗ b,
      ∀ l : CentralAlg.Composite R (famAlg (k := k) f g) (famAlg (k := k) f g),
        HEq l (centralCompositeOfUniversal (k := k) (id : S → S) id f g f id
          (fun _ => rfl) hu) →
        let A := famBr k S
        let F := famAlg (k := k) f g
        letI := R.rightAction
        letI := F.leftAction
        letI := F.monoidal
        letI := l.monoidal
        ∃ ψ : ∀ y : F.carrier, (l.balanced.functor.obj (𝟙_ A.carrier)).obj y ≅ y,
          (∀ {y y' : F.carrier} (u : y ⟶ y'),
            (l.balanced.functor.obj (𝟙_ A.carrier)).map u ≫ (ψ y').hom = (ψ y).hom ≫ u) ∧
          (∀ y y' : F.carrier,
            μ (Functor.uncurry.obj l.balanced.functor) (𝟙_ A.carrier, y)
                  (𝟙_ A.carrier, y') ≫
                (Functor.uncurry.obj l.balanced.functor).map
                    (Prod.mkHom (λ_ (𝟙_ A.carrier)).hom (𝟙 (y ⊗ y'))) ≫
                  (ψ (y ⊗ y')).hom =
              (ψ y).hom ⊗ₘ (ψ y').hom) ∧
          (ε (Functor.uncurry.obj l.balanced.functor) ≫ (ψ (𝟙_ F.carrier)).hom =
            𝟙 (𝟙_ F.carrier)) ∧
          ∀ (a : A.carrier) (b : (famBr k T).carrier),
            l.centralIso.hom.app (a, b) =
              (l.balanced.functor.map (eqToHom (hR a (𝟙_ A.carrier)) ≫
                    ((ρ_ a).hom ≫ (λ_ a).inv ≫ (𝟙_ A.carrier ◁ (λ_ a).inv)) ≫
                      𝟙_ A.carrier ◁ eqToHom (hR (𝟙_ A.carrier) a).symm)).app
                  (F.right.obj b).1 ≫
                (l.balanced.balancing (𝟙_ A.carrier) a (F.right.obj b).1).hom ≫
                  (ψ (a ⊙ₗ (F.right.obj b).1)).hom ≫
                    (μ F.functor (a, 𝟙_ (famBr k T).bop.carrier) (𝟙_ A.carrier, b)).f ≫
                      (F.functor.map
                        (Prod.mkHom (ρ_ a).hom (λ_ (b : (famBr k T).bop.carrier)).hom)).f by
    obtain ⟨ψ, h₁, h₂, h₃, h₄⟩ := key (CentralAlg.regular (famBr k S)).functor
      (CentralAlg.regular (famBr k S)).monoidal (CentralAlg.regular (famBr k S)).isProdBraided
      (CentralAlg.regular (famBr k S)).isCocontinuousBilinear regular_eq_famAlg
      (fun _ _ => rfl) l hl
    refine ⟨ψ, h₁, h₂, h₃, fun a b => (h₄ a b).trans ?_⟩
    let := (CentralAlg.regular (famBr k S)).rightAction
    let := (famAlg (k := k) f g).leftAction
    refine congrArg (fun t => (l.balanced.functor.map t).app _ ≫ _) ?_
    exact (Category.id_comp _).trans
      ((congrArg (fun t => _ ≫ t) (MonoidalCategory.whiskerLeft_id _ _)).trans
        (Category.comp_id _))
  intro Φ M hb hc R hR hR'
  obtain ⟨-, hΦ, hM⟩ := CentralAlg.mk.inj hR
  subst hΦ
  obtain rfl := eq_of_heq hM
  intro l hl
  obtain rfl := eq_of_heq hl
  refine
    ⟨fun y => isoMk fun p => λ_ (y p), fun {y y'} u => ?_, fun y y' => ?_, ?_, fun a b => ?_⟩
  · funext p
    exact (congrArg (· ≫ _) (id_tensorHom (𝟙_ (ModuleCat.{u} k)) (u p))).trans
      (leftUnitor_naturality (u p))
  · funext p
    refine Eq.trans ?_ (tensorμ_unit_left (V := ModuleCat.{u} k) (y p) (y' p))
    change tensorμ _ _ _ _ ≫ (((λ_ (𝟙_ (ModuleCat.{u} k))).hom ⊗ₘ 𝟙 (y p ⊗ y' p)) ≫
        (𝟙 (𝟙_ (ModuleCat.{u} k)) ⊗ₘ 𝟙 (y p ⊗ y' p))) ≫ (λ_ (y p ⊗ y' p)).hom = _
    rw [id_tensorHom_id, Category.comp_id, tensorHom_id]
  · funext p
    exact (λ_ (𝟙_ (ModuleCat.{u} k))).inv_hom_id
  · funext p
    let X : ModuleCat.{u} k := a (f p)
    let Y : ModuleCat.{u} k := b (g p)
    change (ρ_ X).hom ⊗ₘ (λ_ Y).hom =
      ((𝟙 _ ≫ ((ρ_ X).hom ≫ (λ_ X).inv ≫ 𝟙_ _ ◁ (λ_ X).inv) ≫ 𝟙_ _ ◁ 𝟙 (𝟙_ _ ⊗ X)) ⊗ₘ
          𝟙 (𝟙_ _ ⊗ Y)) ≫
        (move (𝟙_ _) (𝟙_ _ ⊗ Y) (Iso.refl X)).hom ≫
          (λ_ ((X ⊗ 𝟙_ _) ⊗ 𝟙_ _ ⊗ Y)).hom ≫
            (𝟙 _ ≫ tensorμ X (𝟙_ _) (𝟙_ _) Y) ≫ ((ρ_ X).hom ⊗ₘ (λ_ Y).hom)
    rw [Category.id_comp, tensorμ_unit_middle, move_hom, tensorHom_id]
    simp only [Iso.refl_hom, Category.id_comp]
    monoidal

end BraidedDualizability.FamilyDual
