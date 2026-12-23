/-
Tests for the relative tensor product over the category of the annulus.
-/
import Canon.Lemmas.Supplements.AnnulusCategory.Endofunctors
import Canon.Lemmas.Supplements.AnnulusTensor.Exchange
import Canon.FurtherTheorems.AnnulusTensor
import Canon.FurtherTheorems.AnnulusTensor.Witnesses.Graded
import Canon.FurtherTheorems.AnnulusTensor.Witnesses.Line
import Canon.FurtherTheorems.AnnulusTensor.Witnesses.Symmetric
import Canon.FurtherTheorems.AnnulusTensor.Witnesses.Twist
import Canon.Published3.Category.RegularBraidedModule
import Mathlib.CategoryTheory.Localization.Adjunction

/-!
# Tests for `Canon.FurtherTheorems.AnnulusTensor`

* Module categories over the annulus: an empty disc may be carried round freely; on the braided line
  the loops are known, and the double braiding alone is none; if discs can be turned, module
  categories over the annulus are the same as braided module categories, and the category itself is
  one, with a disc that goes round by the double braiding and turns twice.
* For the functor `A → End(M)`, the laws `Supplements.AnnulusTensor.IsAnnulusAutomorphism` are
  those of a module category over the annulus if `A` acts on `M` from the left, and those of a
  braided module category if it acts from the right.
* `Supplements.AnnulusTensor.IsOverAnnulus`: what it means, in terms of the two right actions
  alone, that discs can be moved over the annulus from one variable to the other.  The tensor
  product has such moves, and every functor with such moves factors through it.  The same holds for
  balancings in the literal sense, with `N` as a right and `M` as a left module category.
* Transformations out of the tensor product, and its uniqueness up to equivalence.
* Over a symmetric category `A`, if nothing happens on the way round the annulus, it is the relative
  Deligne–Kelly tensor product over `A`.
* If going round the annulus multiplies a disc by scalars on both factors, these agree or the disc
  contributes nothing.
* Flat bundles on the sphere with two marked points: representations of a commutative group, with a
  monodromy on each side of the annulus.  For equal monodromies the tensor product is the category
  of representations; for monodromies that a character tells apart it is the zero category, and the
  tensor product of representations is not universal.
* The sphere, for the graded vector spaces with the braiding given by a parameter that is not a root
  of unity: two discs are glued to the category of vector spaces, and `m ⊠ n` is the part of degree
  `0` of the tensor product.
-/

namespace Supplements.AnnulusTensor

universe w

open CategoryTheory MonoidalCategory MonoidalRightAction PrTensor TensorCat Limits
open FactorizationHomology.Bridge (leftActionOfRight)

noncomputable section

section Modules

open scoped MonoidalLeftAction
open EnrichedSanity.BraidLine (lab)

/-- A disc that is isomorphic to the empty one is carried round the annulus without effect. -/
theorem hom_eq_id_of_isAnnulusModule {A : Type*} [Category* A] [MonoidalCategory A]
    [BraidedCategory A] {M : Type*} [Category* M] [MonoidalLeftAction A M]
    {ν : ∀ (a : A) (m : M), a ⊙ₗ m ≅ a ⊙ₗ m} (h : IsAnnulusModule ν) {a : A} (e : a ≅ 𝟙_ A)
    (m : M) : (ν a m).hom = 𝟙 _ := by
  obtain ⟨h₁, -, h₃⟩ := h
  have hl : (λₗ[A] (𝟙_ A ⊙ₗ m)).hom = 𝟙_ A ⊴ₗ (λₗ[A] m).hom := by
    rw [← cancel_epi (αₗ (𝟙_ A) (𝟙_ A) m).hom, ← MonoidalLeftAction.leftUnitor_actionHom,
      ← MonoidalLeftAction.rightUnitor_actionHom, unitors_equal]
  have hu : (ν (𝟙_ A) m).hom = 𝟙 _ := by
    have e₁ := h₁ (λ_ (𝟙_ A)).hom (𝟙 m)
    have e₂ := h₁ (𝟙 (𝟙_ A)) (λₗ[A] m).hom
    have e₃ := h₃ (𝟙_ A) (𝟙_ A) m
    have hβ : (β_ (𝟙_ A) (𝟙_ A)).hom = 𝟙 _ := by
      rw [braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id]
    rw [MonoidalLeftAction.actionHom_id, e₃, hβ] at e₁
    rw [MonoidalLeftAction.id_actionHom, ← hl] at e₂
    simp only [MonoidalLeftAction.id_actionHomLeft, Category.id_comp,
      MonoidalLeftAction.leftUnitor_actionHom, Category.assoc, Iso.inv_hom_id_assoc,
      cancel_epi] at e₁
    rw [← e₂, ← MonoidalLeftAction.actionUnitIso_hom_naturality_assoc, cancel_epi] at e₁
    exact ((cancel_epi (ν (𝟙_ A) m).hom).1 ((Category.comp_id _).trans e₁)).symm
  have e₁ := h₁ e.hom (𝟙 m)
  rw [hu, MonoidalLeftAction.actionHom_id, Category.comp_id] at e₁
  rw [← cancel_mono (e.hom ⊵ₗ m), ← e₁, Category.id_comp]

/-- On the braided line, whose automorphisms are labelled by integers, the disc `a` is carried round
`m` with the label `2 * a * (a + m)`, up to a multiple of `a`. -/
theorem isAnnulusModule_braidLine_iff {ν : ∀ a m : EnrichedSanity.BraidLine, a ⊙ₗ m ≅ a ⊙ₗ m} :
    IsAnnulusModule ν ↔
      ∃ c : ℤ, ∀ a m, lab (ν a m).hom = 2 * a.val * (a.val + m.val) + c * a.val := by
  constructor
  · rintro ⟨-, h₁, h₂⟩
    have h₁ (a b m) := (id_tensor_iff_lab a b m).1 (h₁ a b m)
    have h₂ (a b m) := (tensor_iff_lab a b m).1 (h₂ a b m)
    have h₃ (a m : EnrichedSanity.BraidLine) :
        lab (ν a m).hom = lab (ν a (𝟙_ _)).hom + 2 * a.val * m.val := by
      have e : m ⊙ₗ 𝟙_ _ = m := EnrichedSanity.BraidLine.ext (add_zero m.val)
      have h := h₁ m a (𝟙_ _)
      rw [e] at h
      linarith
    let g : ℤ →+ ℤ := AddMonoidHom.mk' (fun x => lab (ν ⟨x⟩ (𝟙_ _)).hom - 2 * x * x) fun x y => by
      have h := h₂ ⟨x⟩ ⟨y⟩ (𝟙_ _)
      rw [h₃ ⟨x⟩] at h
      change lab (ν ⟨x + y⟩ (𝟙_ _)).hom = 2 * x * y + _ + (_ + 2 * x * (y + 0)) at h
      rw [h]
      ring
    refine ⟨g 1, fun a m => ?_⟩
    have h : g a.val = a.val * g 1 := by rw [← smul_eq_mul, ← map_zsmul, smul_eq_mul, mul_one]
    have h' : g a.val = lab (ν a (𝟙_ _)).hom - 2 * a.val * a.val := rfl
    rw [h₃]
    linarith
  · rintro ⟨c, h⟩
    refine ⟨natural_braidLine, fun a b m => (id_tensor_iff_lab a b m).2 ?_,
      fun a b m => (tensor_iff_lab a b m).2 ?_⟩
    · rw [h, h]
      change 2 * b.val * (b.val + (a.val + m.val)) + c * b.val = _
      ring
    · rw [h, h, h]
      change 2 * (a.val + b.val) * (a.val + b.val + m.val) + c * (a.val + b.val) =
        2 * a.val * b.val + (2 * b.val * (b.val + m.val) + c * b.val) +
          (2 * a.val * (a.val + (b.val + m.val)) + c * a.val)
      ring

/-- On the braided line the double braiding alone is no loop: the discs have to turn as well. -/
theorem not_isAnnulusModule_doubleBraiding :
    ¬ IsAnnulusModule fun a m : EnrichedSanity.BraidLine =>
      (show a ⊙ₗ m ≅ a ⊙ₗ m from β_ a m ≪≫ β_ m a) := by
  rw [isAnnulusModule_braidLine_iff]
  rintro ⟨c, h⟩
  have key (a : ℤ) : 0 = 2 * a * a + c * a := by
    have e := h ⟨a⟩ ⟨0⟩
    change lab ((β_ (⟨a⟩ : EnrichedSanity.BraidLine) (⟨0⟩ : EnrichedSanity.BraidLine)).hom ≫
      (β_ (⟨0⟩ : EnrichedSanity.BraidLine) (⟨a⟩ : EnrichedSanity.BraidLine)).hom) = _ at e
    rw [EnrichedSanity.BraidLine.lab_comp_of_eq _ _ rfl] at e
    change a * 0 + 0 * a = 2 * a * (a + 0) + c * a at e
    linarith
  have h₁ := key 1
  have h₂ := key 2
  omega

end Modules

section Functors

variable {A : Type*} [Category* A] [MonoidalCategory A] [BraidedCategory A]

attribute [local instance] endofunctorMonoidalCategory

open MonoidalLeftAction in
/-- **Agreement with the source.**  A loop makes the left module category `M` one over the annulus
exactly if it is an automorphism of the tensor functor `A → End(M)`, `a ↦ (m ↦ a ⊙ₗ m)`, that obeys
the laws (3.4) and (3.5). -/
theorem isAnnulusModule_iff_exists_isAnnulusAutomorphism {M : Type*} [Category* M]
    [MonoidalLeftAction A M] {ν : ∀ (a : A) (m : M), a ⊙ₗ m ≅ a ⊙ₗ m} :
    IsAnnulusModule ν ↔ ∃ η : curriedActionMop A M ≅ curriedActionMop A M,
      IsAnnulusAutomorphism (curriedActionMop A M) η ∧
        ∀ a m, (η.hom.app a).unmop.app m = (ν a m).hom :=
  Supplements.isAnnulusModule_iff_exists_isAnnulusAutomorphism

open MonoidalRightAction in
/-- For a right module category `M`, with the functor `a ↦ (m ↦ m ⊙ᵣ a)`, the same two laws are
those of a braided module category. -/
theorem exists_braidedModuleCategory_iff_exists_isAnnulusAutomorphism {M : Type*} [Category* M]
    [MonoidalRightAction A M] {ν : ∀ (m : M) (a : A), m ⊙ᵣ a ≅ m ⊙ᵣ a} :
    (∃ E : BraidedModuleCategory A M, E.aut = ν) ↔ ∃ η : curriedAction A M ≅ curriedAction A M,
      IsAnnulusAutomorphism (curriedAction A M) η ∧
        ∀ a m, (η.hom.app a).app m = (ν m a).hom := by
  constructor
  · rintro ⟨E, rfl⟩
    have hm {m n : M} (a : A) (g : m ⟶ n) : g ⊵ᵣ a ≫ (E.aut n a).hom =
        (E.aut m a).hom ≫ g ⊵ᵣ a := by
      simpa using E.aut_naturality g (𝟙 a)
    have ha {a b : A} (f : a ⟶ b) (m : M) : m ⊴ᵣ f ≫ (E.aut m b).hom =
        (E.aut m a).hom ≫ m ⊴ᵣ f := by
      simpa using E.aut_naturality (𝟙 m) f
    let η : curriedAction A M ≅ curriedAction A M :=
      NatIso.ofComponents (fun a => NatIso.ofComponents (fun m => E.aut m a) fun g => hm a g)
        fun f => NatTrans.ext (funext fun m => ha f m)
    refine ⟨η, ⟨fun a b => NatTrans.ext (funext fun m => E.aut_action m a b),
      fun a b => NatTrans.ext (funext fun m => (E.aut_tensor m a b).trans ?_)⟩, fun _ _ => rfl⟩
    change _ = m ⊴ᵣ (β_ a b).hom ≫ m ⊴ᵣ (β_ b a).hom ≫ (αᵣ m a b).hom ≫
      ((E.aut (m ⊙ᵣ a) b).hom ≫ (E.aut m a).hom ⊵ᵣ b) ≫ (αᵣ m a b).inv
    rw [Category.assoc]
  · rintro ⟨η, ⟨h₂, h₃⟩, h⟩
    have hm {m n : M} (a : A) (g : m ⟶ n) : g ⊵ᵣ a ≫ (ν n a).hom = (ν m a).hom ≫ g ⊵ᵣ a := by
      have e := (η.hom.app a).naturality g
      rw [h, h] at e
      exact e
    have ha {a b : A} (f : a ⟶ b) (m : M) : m ⊴ᵣ f ≫ (ν m b).hom = (ν m a).hom ≫ m ⊴ᵣ f := by
      rw [← h, ← h]
      exact congrArg (fun t => t.app m) (η.hom.naturality f)
    refine ⟨⟨ν, fun {m n a b} f g => ?_, fun m a b => ?_, fun m a b => ?_⟩, rfl⟩
    · rw [MonoidalRightAction.actionHom_def, Category.assoc, ha, reassoc_of% hm]
    · rw [← h, ← h]
      exact congrArg (fun t => t.app m) (h₂ a b)
    · rw [← Category.assoc (ν (m ⊙ᵣ a) b).hom, ← h, ← h, ← h]
      exact congrArg (fun t => t.app m) (h₃ a b)

end Functors

attribute [local instance] leftActionOfRight

section RightModules

variable {A : Type*} [Category* A] [MonoidalCategory A] {M : Type*} [Category* M]
  [MonoidalRightAction A M] {Γ : ∀ (m : M) (a : A), m ⊙ᵣ a ≅ m ⊙ᵣ a}

/-- Over a braided category `A` with a twist, which turns the discs, module categories over the
annulus are the same as braided module categories. -/
theorem isAnnulusModule_iff_exists_braidedModuleCategory [BraidedCategory A] {θ : 𝟭 A ≅ 𝟭 A}
    (hθ : IsTwist θ) : IsAnnulusModule (fun (a : A) (m : M) => (Γ m a).symm) ↔
      ∃ E : BraidedModuleCategory A M, ∀ m a,
        (E.aut m a).hom = m ⊴ᵣ (θ.hom.app a ≫ θ.hom.app a) ≫ (Γ m a).hom := by
  let t (a : A) : a ≅ a := θ.app a ≪≫ θ.app a
  have ht {a b : A} (f : a ⟶ b) : f ≫ (t b).hom = (t a).hom ≫ f := (θ ≪≫ θ).hom.naturality f
  have hc (a b : A) : (t (a ⊗ b)).hom ≫ (β_ b a).inv ≫ (β_ a b).inv =
      ((β_ a b).hom ≫ (β_ b a).hom) ≫ ((t a).hom ⊗ₘ (t b).hom) := by
    have h : (t (a ⊗ b)).hom =
        ((β_ a b).hom ≫ (β_ b a).hom ≫ ((θ.app a).hom ⊗ₘ (θ.app b).hom)) ≫
          (β_ a b).hom ≫ (β_ b a).hom ≫ ((θ.app a).hom ⊗ₘ (θ.app b).hom) :=
      congrArg₂ (· ≫ ·) (hθ a b) (hθ a b)
    have h' : (t a).hom ⊗ₘ (t b).hom = ((θ.app a).hom ⊗ₘ (θ.app b).hom) ≫
        ((θ.app a).hom ⊗ₘ (θ.app b).hom) := (tensorHom_comp_tensorHom _ _ _ _).symm
    rw [← ht, h, h']
    simp
  rw [isAnnulusModule_iff_isLoop]
  constructor
  · intro h
    obtain ⟨h₁, h₂, h₃⟩ := h.twist (Γ' := fun m a => actAut m (t a) ≪≫ Γ m a) ht hc fun _ _ => rfl
    exact ⟨⟨_, h₁, h₂, fun m a b => by
      rw [← actionHomRight_comp_assoc]
      exact h₃ m a b⟩, fun _ _ => rfl⟩
  · rintro ⟨E, hE⟩
    refine (isLoop_aut E).twist (t := fun a => (t a).inv) (fun f => (θ ≪≫ θ).inv.naturality f)
      (fun a b => ?_) fun m a => ?_
    · rw [Iso.inv_comp_eq, ← Category.assoc, hc]
      simp
    · rw [hE]
      exact (actionHomRight_inv_hom_assoc m (t a) _).symm

/-- A braided category `A` with a twist is a module category over the annulus, with `A` acting by
the tensor product: the disc `a` goes round `m` by the double braiding and turns twice. -/
theorem isAnnulusModule_regular [BraidedCategory A] {θ : 𝟭 A ≅ 𝟭 A} (hθ : IsTwist θ) :
    IsAnnulusModule fun (a m : A) => (show m ⊙ᵣ a ≅ m ⊙ᵣ a from
      β_ m a ≪≫ β_ a m ≪≫ whiskerLeftIso m (θ.app a ≪≫ θ.app a)) :=
  (isAnnulusModule_iff_exists_braidedModuleCategory (M := A) (Γ := fun m a =>
    (β_ m a ≪≫ β_ a m ≪≫ whiskerLeftIso m (θ.app a ≪≫ θ.app a)).symm) hθ).2
    ⟨Published3.regularBraidedModule A, fun m a => by
      change (β_ m a ≪≫ β_ a m).inv = m ◁ (θ.app a ≪≫ θ.app a).hom ≫
        (β_ m a ≪≫ β_ a m ≪≫ whiskerLeftIso m (θ.app a ≪≫ θ.app a)).inv
      simp⟩

/-- Every module category over a symmetric category `A` is one over the annulus, with the action of
a monoidal automorphism `s` of the identity functor of `A`. -/
theorem isAnnulusModule_of_symmetric [SymmetricCategory A] {s : ∀ a : A, a ≅ a}
    (hs : ∀ {a b : A} (f : a ⟶ b), f ≫ (s b).hom = (s a).hom ≫ f)
    (ht : ∀ a b : A, (s (a ⊗ b)).hom = (s a).hom ⊗ₘ (s b).hom)
    (hΓ : ∀ m a, (Γ m a).hom = m ⊴ᵣ (s a).hom) :
    IsAnnulusModule fun (a : A) (m : M) => (Γ m a).symm := by
  have hΓ' (m : M) (a : A) : Γ m a = actAut m (s a) := Iso.ext (hΓ m a)
  have h := laws_of_symmetric (ν := fun (a : A) (m : M) => (Γ m a).symm) (s := fun a => (s a).inv)
    (fun a m => congrArg Iso.inv (hΓ' m a))
    (fun {a b} f => by rw [Iso.comp_inv_eq, Category.assoc, hs, Iso.inv_hom_id_assoc])
    fun a b => congrArg Iso.inv (Iso.ext (ht a b) : s (a ⊗ b) = tensorIso (s a) (s b))
  exact ⟨h.1, h.2.1, h.2.2⟩

end RightModules

section General

variable {k : Type w} [Field k] {A : Type (w + 1)} [Category.{w} A] [MonoidalCategory A]
  [BraidedCategory A]
  {M : Type (w + 1)} [Category.{w} M] [Preadditive M] [Linear k M] [MonoidalRightAction A M]
  {N : Type (w + 1)} [Category.{w} N] [Preadditive N] [Linear k N] [MonoidalRightAction A N]
  {Q : Type (w + 1)} [Category.{w} Q] [Preadditive Q] [Linear k Q]
  {Q' : Type (w + 1)} [Category.{w} Q'] [Preadditive Q'] [Linear k Q']
  {L : Type (w + 1)} [Category.{w} L] [Preadditive L] [Linear k L]
  {Γ : ∀ (m : M) (a : A), m ⊙ᵣ a ≅ m ⊙ᵣ a} {E : BraidedModuleCategory A N}
  {T : M ⥤ N ⥤ Q} {T' : M ⥤ N ⥤ Q'}

variable (A) in
/-- Isomorphisms that move a disc from the first argument of a functor to the second. -/
abbrev Moves (F : M ⥤ N ⥤ L) : Type (w + 1) :=
  ∀ (m : M) (a : A) (n : N), (F.obj (m ⊙ᵣ a)).obj n ≅ (F.obj m).obj (n ⊙ᵣ a)

/-- The isomorphisms `σ` move discs over the annulus: they are natural, the empty disc does not
matter, two discs that are moved one after the other arrive exchanged by the braiding, and going
round the annulus counterclockwise before the move and clockwise after it does nothing. -/
def IsOverAnnulus (Γ : ∀ (m : M) (a : A), m ⊙ᵣ a ≅ m ⊙ᵣ a) (E : BraidedModuleCategory A N)
    {F : M ⥤ N ⥤ L} (σ : Moves A F) : Prop :=
  (∀ {m m' : M} {a a' : A} {n n' : N} (f : m ⟶ m') (g : a ⟶ a') (h : n ⟶ n'),
    (F.map (f ⊙ᵣₘ g)).app n ≫ (F.obj _).map h ≫ (σ m' a' n').hom =
      (σ m a n).hom ≫ (F.map f).app _ ≫ (F.obj m').map (h ⊙ᵣₘ g)) ∧
  (∀ m n, (σ m (𝟙_ A) n).hom ≫ (F.obj m).map (ρᵣ n).hom = (F.map (ρᵣ m).hom).app n) ∧
  (∀ m a b n, (F.map (αᵣ m a b).hom).app n ≫ (σ (m ⊙ᵣ a) b n).hom ≫ (σ m a (n ⊙ᵣ b)).hom =
    (σ m (a ⊗ b) n).hom ≫ (F.obj m).map (n ⊴ᵣ (β_ a b).hom ≫ (αᵣ n b a).hom)) ∧
  ∀ m a n, (F.map (Γ m a).hom).app n ≫ (σ m a n).hom ≫ (F.obj m).map (E.aut n a).hom =
    (σ m a n).hom

/-- Moves of discs over the annulus make a functor balanced. -/
def IsOverAnnulus.balancedFunctor {F : M ⥤ N ⥤ L} (hF : IsRightExactBilinear k F) {σ : Moves A F}
    (hσ : IsOverAnnulus Γ E σ) : BalancedFunctor k A M N L where
  functor := F
  isRightExactBilinear := hF
  balancing := σ
  balancing_naturality := hσ.1
  triangle := hσ.2.1
  pentagon := hσ.2.2.1

/-- Moves of discs over the annulus respect the loops. -/
theorem IsOverAnnulus.respectsLoops {F : M ⥤ N ⥤ L} (hF : IsRightExactBilinear k F)
    {σ : Moves A F} (hσ : IsOverAnnulus Γ E σ) :
    RespectsLoops Γ (fun (a : A) (n : N) => (E.aut n a).symm) (hσ.balancedFunctor hF) := by
  intro m a n
  change (F.map (Γ m a).hom).app n ≫ (σ m a n).hom = (σ m a n).hom ≫ (F.obj m).map (E.aut n a).inv
  rw [← cancel_mono ((F.obj m).map (E.aut n a).hom), Category.assoc, Category.assoc, hσ.2.2.2,
    ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.comp_id]

/-- The tensor product is cocontinuous in both variables, and discs can be moved in it over the
annulus. -/
theorem exists_isOverAnnulus (h : IsAnnulusTensorProduct k Γ E T) :
    IsCocontinuousBilinear k T ∧ ∃ σ : Moves A T, IsOverAnnulus Γ E σ := by
  obtain ⟨-, hQ, B, hB, rfl, hU⟩ := h
  have hl := ((hU Q).2.2 ((postcompBalanced k Q B hB).obj ⟨𝟭 Q, isCocontinuousLinear_id k⟩)).1
    ⟨_, ⟨Iso.refl _⟩⟩
  let σ : Moves A B.functor := fun m a n => B.balancing m a n
  refine ⟨hB, σ, B.balancing_naturality, B.triangle, B.pentagon, fun m a n => ?_⟩
  have h₁ : (B.functor.map (Γ m a).hom).app n ≫ (σ m a n).hom =
    (σ m a n).hom ≫ (B.functor.obj m).map (E.aut n a).inv := hl m a n
  rw [reassoc_of% h₁, ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
    Category.comp_id]

/-- Every cocontinuous functor of two variables in which discs can be moved over the annulus factors
through the tensor product. -/
theorem exists_factorization (h : IsAnnulusTensorProduct k Γ E T) [IsLocallyPresentable.{w} L]
    {F : M ⥤ N ⥤ L} (hF : IsCocontinuousBilinear k F) {σ : Moves A F}
    (hσ : IsOverAnnulus Γ E σ) : ∃ G : Q ⥤ L, IsCocontinuousLinear k G ∧
      Nonempty (T ⋙ (Functor.whiskeringRight N Q L).obj G ≅ F) := by
  obtain ⟨-, -, B, hB, rfl, hU⟩ := h
  obtain ⟨G, ⟨φ⟩⟩ := ((hU L).2.2 ⟨hσ.balancedFunctor hF.isRightExactBilinear, hF⟩).2
    (hσ.respectsLoops hF.isRightExactBilinear)
  exact ⟨G.obj, G.property,
    ⟨BalancedFunctor.functorIso ((cocontinuousBalanced k A M N L).ι.mapIso φ)⟩⟩

/-- Discs can be moved over the annulus from the first variable to the second exactly if the functor
is balanced with `N` as a right and `M` as a left module category over the annulus. -/
theorem exists_isOverAnnulus_iff {F : M ⥤ N ⥤ L} (hF : IsRightExactBilinear k F) :
    (∃ σ : Moves A F, IsOverAnnulus Γ E σ) ↔ ∃ B : BalancedFunctor k A N M L,
      B.functor = F.flip ∧ RespectsLoops E.aut (fun (a : A) (m : M) => (Γ m a).symm) B := by
  constructor
  · rintro ⟨σ, hσ⟩
    exact ⟨moveBack E (hσ.balancedFunctor hF), rfl, (hσ.respectsLoops hF).moveBack E⟩
  · rintro ⟨B, hB, hl⟩
    obtain rfl : F = B.functor.flip := by rw [hB]; rfl
    let B' := moveForth E B
    refine ⟨B'.balancing, B'.balancing_naturality, B'.triangle, B'.pentagon, fun m a n => ?_⟩
    have h : (B'.functor.map (Γ m a).hom).app n ≫ (B'.balancing m a n).hom =
      (B'.balancing m a n).hom ≫ (B'.functor.obj m).map (E.aut n a).inv := hl.moveForth E m a n
    change (B'.functor.map (Γ m a).hom).app n ≫ (B'.balancing m a n).hom ≫
      (B'.functor.obj m).map (E.aut n a).hom = (B'.balancing m a n).hom
    rw [reassoc_of% h, ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
      Category.comp_id]

/-- **Agreement with the source.**  The tensor product is balanced over the annulus, with `N` as a
right and `M` as a left module category. -/
theorem exists_balancedFunctor (h : IsAnnulusTensorProduct k Γ E T) :
    ∃ B : BalancedFunctor k A N M Q, B.functor = T.flip ∧
      RespectsLoops E.aut (fun (a : A) (m : M) => (Γ m a).symm) B :=
  (exists_isOverAnnulus_iff (exists_isOverAnnulus h).1.isRightExactBilinear).1
    (exists_isOverAnnulus h).2

/-- **Agreement with the source.**  Every cocontinuous functor that is balanced over the annulus,
with `N` as a right and `M` as a left module category, factors through the tensor product. -/
theorem exists_factorization_of_balancedFunctor (h : IsAnnulusTensorProduct k Γ E T)
    [IsLocallyPresentable.{w} L] {B : BalancedFunctor k A N M L}
    (hB : IsCocontinuousBilinear k B.functor)
    (hl : RespectsLoops E.aut (fun (a : A) (m : M) => (Γ m a).symm) B) :
    ∃ G : Q ⥤ L, IsCocontinuousLinear k G ∧
      Nonempty (T ⋙ (Functor.whiskeringRight N Q L).obj G ≅ B.functor.flip) := by
  have hF : IsCocontinuousBilinear k B.functor.flip := ⟨hB.2, hB.1⟩
  obtain ⟨σ, hσ⟩ := (exists_isOverAnnulus_iff hF.isRightExactBilinear).2 ⟨B, rfl, hl⟩
  exact exists_factorization h hF hσ

/-- A disc that is isomorphic to the empty one is carried round the annulus without effect. -/
theorem hom_eq_id_of_isAnnulusTensorProduct (h : IsAnnulusTensorProduct k Γ E T) {a : A}
    (e : a ≅ 𝟙_ A) (m : M) : (Γ m a).hom = 𝟙 _ := by
  rw [← cancel_mono (Γ m a).inv, Iso.hom_inv_id, Category.id_comp]
  exact (hom_eq_id_of_isAnnulusModule h.1 e m).symm

/-- The tensor product has all small colimits. -/
theorem hasColimitsOfSize (h : IsAnnulusTensorProduct k Γ E T) : HasColimitsOfSize.{w, w} Q := by
  have := h.2.1
  obtain ⟨κ, hκ, h'⟩ := IsLocallyPresentable.exists_cardinal.{w} Q
  infer_instance

/-- Transformations between cocontinuous functors on the tensor product are determined by their
components at the objects `m ⊠ n`. -/
theorem natTrans_ext (h : IsAnnulusTensorProduct k Γ E T) [IsLocallyPresentable.{w} L]
    {G G' : Q ⥤ L} (hG : IsCocontinuousLinear k G) (hG' : IsCocontinuousLinear k G')
    {θ θ' : G ⟶ G'} (hθ : ∀ m n, θ.app ((T.obj m).obj n) = θ'.app ((T.obj m).obj n)) : θ = θ' := by
  obtain ⟨-, -, B, hB, rfl, hU⟩ := h
  have := (hU L).2.1
  let a : (⟨G, hG⟩ : (cocontinuousLinear k Q L).FullSubcategory) ⟶ ⟨G', hG'⟩ :=
    ObjectProperty.homMk θ
  let a' : (⟨G, hG⟩ : (cocontinuousLinear k Q L).FullSubcategory) ⟶ ⟨G', hG'⟩ :=
    ObjectProperty.homMk θ'
  refine congrArg (fun t => t.hom) ((postcompBalanced k L B hB).map_injective (?_ : _ = _)
    (a₁ := a) (a₂ := a'))
  apply ObjectProperty.hom_ext
  apply BalancedFunctor.Hom.ext
  ext m n
  exact hθ m n

/-- The tensor product is unique: two of them differ by an equivalence that takes one functor of two
variables to the other. -/
theorem exists_equivalence (h : IsAnnulusTensorProduct k Γ E T)
    (h' : IsAnnulusTensorProduct k Γ E T') :
    ∃ e : Q ≌ Q', IsCocontinuousLinear k e.functor ∧
      Nonempty (T ⋙ (Functor.whiskeringRight N Q Q').obj e.functor ≅ T') := by
  obtain ⟨-, hQ, B, hB, rfl, hU⟩ := h
  obtain ⟨-, hQ', B', hB', rfl, hU'⟩ := h'
  obtain ⟨G, ⟨φ⟩⟩ := ((hU Q').2.2 ⟨B', hB'⟩).2 (((hU' Q').2.2 ((postcompBalanced k Q' B' hB').obj
    ⟨𝟭 Q', isCocontinuousLinear_id k⟩)).1 ⟨_, ⟨Iso.refl _⟩⟩)
  obtain ⟨G', ⟨φ'⟩⟩ := ((hU' Q).2.2 ⟨B, hB⟩).2 (((hU Q).2.2 ((postcompBalanced k Q B hB).obj
    ⟨𝟭 Q, isCocontinuousLinear_id k⟩)).1 ⟨_, ⟨Iso.refl _⟩⟩)
  have φ := (cocontinuousBalanced k A M N Q').ι.mapIso φ
  have φ' := (cocontinuousBalanced k A M N Q).ι.mapIso φ'
  have hG := G.property
  have hG' := G'.property
  have e₁ : B.postcomp (G.obj ⋙ G'.obj) (hG.comp k hG').isRightExactLinear ≅
      B.postcomp (𝟭 Q) (isCocontinuousLinear_id k).isRightExactLinear :=
    postcompCompIso B G.obj hG.isRightExactLinear G'.obj hG'.isRightExactLinear ≪≫
      BalancedFunctor.postcompIso φ G'.obj hG'.isRightExactLinear ≪≫ φ' ≪≫ (postcompIdIso B).symm
  have e₂ : B'.postcomp (G'.obj ⋙ G.obj) (hG'.comp k hG).isRightExactLinear ≅
      B'.postcomp (𝟭 Q') (isCocontinuousLinear_id k).isRightExactLinear :=
    postcompCompIso B' G'.obj hG'.isRightExactLinear G.obj hG.isRightExactLinear ≪≫
      BalancedFunctor.postcompIso φ' G.obj hG.isRightExactLinear ≪≫ φ ≪≫ (postcompIdIso B').symm
  have := (hU Q).1
  have := (hU Q).2.1
  have := (hU' Q').1
  have := (hU' Q').2.1
  have η : G.obj ⋙ G'.obj ≅ 𝟭 Q := (cocontinuousLinear k Q Q).ι.mapIso
    ((postcompBalanced k Q B hB).preimageIso (X := ⟨_, hG.comp k hG'⟩)
      (Y := ⟨_, isCocontinuousLinear_id k⟩) (ObjectProperty.isoMk _ e₁))
  have ε : G'.obj ⋙ G.obj ≅ 𝟭 Q' := (cocontinuousLinear k Q' Q').ι.mapIso
    ((postcompBalanced k Q' B' hB').preimageIso (X := ⟨_, hG'.comp k hG⟩)
      (Y := ⟨_, isCocontinuousLinear_id k⟩) (ObjectProperty.isoMk _ e₂))
  exact ⟨CategoryTheory.Equivalence.mk G.obj G'.obj η.symm ε, hG, ⟨BalancedFunctor.functorIso φ⟩⟩

/-- If every balanced functor respects the loops, the tensor product over the annulus is the
relative tensor product over `A`. -/
theorem iff_isRelativeDeligneKellyProduct
    (hM : IsAnnulusModule fun (a : A) (m : M) => (Γ m a).symm)
    (hl : ∀ (L : Type (w + 1)) [Category.{w} L] [Preadditive L] [Linear k L]
      (F : BalancedFunctor k A M N L) (m : M) (a : A) (n : N),
      (F.functor.map (Γ m a).hom).app n ≫ (F.balancing m a n).hom =
        (F.balancing m a n).hom ≫ (F.functor.obj m).map (E.aut n a).inv) :
    IsAnnulusTensorProduct k Γ E T ↔
      ∃ B : BalancedFunctor k A M N Q, B.functor = T ∧ IsRelativeDeligneKellyProduct k B := by
  constructor
  · rintro ⟨-, hQ, B, hB, hT, hU⟩
    exact ⟨B, hT, hQ, hB, fun L _ _ _ _ =>
      { full := (hU L).1
        faithful := (hU L).2.1
        essSurj := ⟨fun F => ((hU L).2.2 F).2 (hl L F.obj)⟩ }⟩
  · rintro ⟨B, hT, hB⟩
    refine ⟨hM, hB.isLocallyPresentable, B, hB.isCocontinuousBilinear, hT, fun L _ _ _ _ => ?_⟩
    have := hB.isEquivalence L
    exact ⟨inferInstance, inferInstance, fun F =>
      ⟨fun _ => hl L F.obj, fun _ => Functor.EssSurj.mem_essImage _ F⟩⟩

/-- If going round the annulus counterclockwise multiplies the disc `a` by `c` on the first factor
and by `d` on the second, then `m ⊙ᵣ a ⊠ n` is zero unless `c = d`. -/
theorem isZero_of_ne (h : IsAnnulusTensorProduct k Γ E T) {m : M} {a : A} {n : N} {c d : k}
    (hΓ : (Γ m a).hom = c • 𝟙 _) (hE : (E.aut n a).inv = d • 𝟙 _) (hcd : c ≠ d) :
    IsZero ((T.obj (m ⊙ᵣ a)).obj n) := by
  obtain ⟨hT, σ, -, -, -, hσ⟩ := exists_isOverAnnulus h
  refine isZero_of_smul hT (σ m a n) hΓ hE ?_ hcd
  rw [← cancel_mono ((T.obj m).map (E.aut n a).hom), Category.assoc, Category.assoc, hσ,
    ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.comp_id]

end General

section Symmetric

variable {k : Type w} [Field k] {A : Type (w + 1)} [Category.{w} A] [MonoidalCategory A]
  [SymmetricCategory A]
  {M : Type (w + 1)} [Category.{w} M] [Preadditive M] [Linear k M] [MonoidalRightAction A M]
  {N : Type (w + 1)} [Category.{w} N] [Preadditive N] [Linear k N] [MonoidalRightAction A N]

/-- Over a symmetric category `A`, if nothing happens on the way round the annulus, the tensor
product over the annulus is the relative tensor product over `A`. -/
theorem iff_of_eq_refl {Q : Type (w + 1)} [Category.{w} Q] [Preadditive Q] [Linear k Q]
    {Γ : ∀ (m : M) (a : A), m ⊙ᵣ a ≅ m ⊙ᵣ a} {E : BraidedModuleCategory A N} {T : M ⥤ N ⥤ Q}
    (hΓ : ∀ m a, Γ m a = Iso.refl _) (hE : ∀ n a, E.aut n a = Iso.refl _) :
    IsAnnulusTensorProduct k Γ E T ↔
      ∃ B : BalancedFunctor k A M N Q, B.functor = T ∧ IsRelativeDeligneKellyProduct k B :=
  iff_isRelativeDeligneKellyProduct (isAnnulusModule_of_symmetric (s := fun a => Iso.refl a)
    (by simp) (by simp) (by simp [hΓ])) fun L _ _ _ F m a n => by
    rw [hΓ, hE]
    have h₁ : (F.functor.map (𝟙 (m ⊙ᵣ a))).app n = 𝟙 _ := by
      rw [CategoryTheory.Functor.map_id, NatTrans.id_app]
    have h₂ : (F.functor.obj m).map (𝟙 (n ⊙ᵣ a)) = 𝟙 _ := CategoryTheory.Functor.map_id _ _
    exact ((congrArg (· ≫ _) h₁).trans (Category.id_comp _)).trans
      ((Category.comp_id _).symm.trans (congrArg (_ ≫ ·) h₂.symm))

/-- Over a symmetric category `A`, let going round the annulus counterclockwise act on every disc
`a` by `s a`, on `A` as on a module category `N`.  Then the tensor product of `A` and `N` over the
annulus is `N`, with `a ⊠ n = n ⊙ᵣ a`. -/
theorem isAnnulusTensorProduct_curriedAction [Preadditive A] [Linear k A]
    [IsLocallyPresentable.{w} N] (h : IsCocontinuousBilinear k (curriedAction A N))
    {Γ : ∀ m a : A, m ⊙ᵣ a ≅ m ⊙ᵣ a} {E : BraidedModuleCategory A N} {s : ∀ a : A, a ≅ a}
    (hs : ∀ {a b : A} (f : a ⟶ b), f ≫ (s b).hom = (s a).hom ≫ f)
    (ht : ∀ a b : A, (s (a ⊗ b)).hom = (s a).hom ⊗ₘ (s b).hom)
    (hΓ : ∀ m a, (Γ m a).hom = m ⊴ᵣ (s a).hom) (hE : ∀ n a, (E.aut n a).inv = n ⊴ᵣ (s a).hom) :
    IsAnnulusTensorProduct k Γ E (curriedAction A N) :=
  (iff_isRelativeDeligneKellyProduct (isAnnulusModule_of_symmetric hs ht hΓ)
    fun _ _ _ _ F m a n => by
      rw [hΓ, hE]
      exact map_actionHomRight_comp_balancing F m (s a).hom n).2
        ⟨BalancedFunctor.ofLeftAction k A N h.isRightExactBilinear, rfl,
          isRelativeDeligneKellyProduct_ofLeftAction inferInstance h⟩

end Symmetric

section Representations

variable (k : Type w) [Field k] {G : Type} [CommGroup G]

/-- Flat bundles on the sphere with two marked points, for a commutative structure group `G`.  On
both discs going round the annulus counterclockwise acts by the same element `z` of `G`.  Then the
tensor product over the annulus is the category of representations of `G`, with the tensor product
of representations. -/
theorem exists_isAnnulusTensorProduct_rep (z : G) :
    ∃ (Γ : ∀ X Y : Action (ModuleCat.{w} k) G, X ⊙ᵣ Y ≅ X ⊙ᵣ Y)
      (E : BraidedModuleCategory (Action (ModuleCat.{w} k) G) (Action (ModuleCat.{w} k) G)),
      (∀ X Y, (Γ X Y).hom.hom = X.V ◁ Y.ρ z) ∧ (∀ X Y, (E.aut X Y).inv.hom = X.V ◁ Y.ρ z) ∧
        IsAnnulusTensorProduct k Γ E (curriedAction _ _) := by
  have := PrTensorLemmas.isLocallyPresentable_action k G
  exact ⟨fun X Y => actAut X (elementAut z Y), braidedOfAut _ (fun X => (elementAut z X).symm)
    (comp_elementAut z⁻¹) (elementAut_tensor z⁻¹), fun X Y => rfl, fun X Y => rfl,
      isAnnulusTensorProduct_curriedAction (isCocontinuousBilinear_curriedAction k)
        (comp_elementAut z) (elementAut_tensor z) (fun X Y => rfl) fun X Y => rfl⟩

/-- If a character of `G` tells the monodromies on the two discs apart, the tensor product of
representations is not the tensor product over the annulus. -/
theorem not_isAnnulusTensorProduct_rep {z z' : G} {χ : G →* k} (hχ : χ z ≠ χ z')
    {Γ : ∀ X Y : Action (ModuleCat.{w} k) G, X ⊙ᵣ Y ≅ X ⊙ᵣ Y}
    {E : BraidedModuleCategory (Action (ModuleCat.{w} k) G) (Action (ModuleCat.{w} k) G)}
    (hΓ : ∀ X Y, (Γ X Y).hom.hom = X.V ◁ Y.ρ z) (hE : ∀ X Y, (E.aut X Y).inv.hom = X.V ◁ Y.ρ z') :
    ¬ IsAnnulusTensorProduct k Γ E (curriedAction _ _) := fun h =>
  not_isZero_curriedAction k χ
    (isZero_of_ne h (eq_smul_of_hom_eq (hΓ _ _)) (eq_smul_of_hom_eq (hE _ _)) hχ)

/-- If a character of `G` tells the monodromies on the two discs apart, there are no flat bundles:
the tensor product over the annulus is the zero category. -/
theorem exists_isZero_rep {z z' : G} {χ : G →* k} (hχ : χ z ≠ χ z')
    {Γ : ∀ X Y : Action (ModuleCat.{w} k) G, X ⊙ᵣ Y ≅ X ⊙ᵣ Y}
    {E : BraidedModuleCategory (Action (ModuleCat.{w} k) G) (Action (ModuleCat.{w} k) G)}
    (hΓ : ∀ X Y, (Γ X Y).hom.hom = X.V ◁ Y.ρ z) (hE : ∀ X Y, (E.aut X Y).inv.hom = X.V ◁ Y.ρ z') :
    ∃ (Q : Type (w + 1)) (_ : Category.{w} Q) (_ : Preadditive Q) (_ : Linear k Q)
      (T : Action (ModuleCat.{w} k) G ⥤ Action (ModuleCat.{w} k) G ⥤ Q),
      IsAnnulusTensorProduct k Γ E T ∧ ∀ X : Q, IsZero X := by
  refine ⟨_, _, _, _, (zeroBalanced k (Action (ModuleCat.{w} k) G) (Action (ModuleCat.{w} k) G)
      (Action (ModuleCat.{w} k) G)).functor, ⟨isAnnulusModule_of_symmetric (comp_elementAut z)
        (elementAut_tensor z) fun X Y => Action.Hom.ext (hΓ X Y),
          PrCat.isLocallyPresentable_zeroCat k, _, isCocontinuousBilinear_zeroBalanced k _ _ _, rfl,
            fun L _ _ _ _ => ⟨full_postcompBalanced_zeroBalanced k L,
              faithful_postcompBalanced_zeroBalanced k L, fun F => ?_⟩⟩, isZero_zeroCat⟩
  rw [essImage_postcompBalanced_zeroBalanced]
  constructor
  · exact fun h m a n => (h _ _).eq_of_src _ _
  · intro h m n
    exact (isZero_of_smul F.property (F.obj.balancing _ _ _) (eq_smul_of_hom_eq (hΓ _ _))
      (eq_smul_of_hom_eq (hE _ _)) (h (m ⊗ PrTensorLemmas.charRep (χ.comp invMonoidHom))
        (PrTensorLemmas.charRep χ) n) hχ).of_iso
          ((F.obj.functor.mapIso (tensorCharRepIso χ m).symm).app n)

end Representations

section Sphere

open CategoryTheory.Linear
open GradedObject.Monoidal (ιTensorObj)
open BraidedDualizability.FreeTest PrTensorLemmas

attribute [local instance] gradedObjectPreadditive gradedObjectLinear

/-- The sphere is glued from two discs.  For the graded vector spaces, braided by `q ^ (i * j)` in
the degrees `i` and `j`, where `q` is not a root of unity, its category is that of vector spaces,
and `X ⊠ Y` is the part of degree `0` of `X ⊗ Y`. -/
theorem exists_isAnnulusTensorProduct_graded (k : Type) [Field k] {q : kˣ}
    (hq : ∀ n : ℤ, q ^ n = 1 → n = 0) :
    letI := GradedModule.braidedCategory q
    ∃ Γ : ∀ X Y : GradedObject ℤ (ModuleCat.{0} k), X ⊙ᵣ Y ≅ X ⊙ᵣ Y,
      (∀ X Y i j n (h : i + j = n), ιTensorObj X Y i j n h ≫ (Γ X Y).hom n =
        ((q ^ (-(2 * j * n)) : kˣ) : k) • ιTensorObj X Y i j n h) ∧
      IsAnnulusTensorProduct k Γ (Published3.regularBraidedModule _)
        (curriedAction _ _ ⋙ (Functor.whiskeringRight _ _ _).obj (GradedObject.eval 0)) := by
  let := GradedModule.braidedCategory q
  let A := GradedObject ℤ (ModuleCat.{0} k)
  let s (a : A) : a ≅ a := (scaleIso fun i => q ^ (-(2 * i * i))).app a
  have := PrTensorLemmas.isLocallyPresentable_moduleCat k
  have := isLocallyPresentable_graded k ℤ
  have hA : IsCocontinuousBilinear k (curriedAction A A) :=
    have h := (isPrTensor_graded k ℤ).isCocontinuousBilinear_curriedTensor
    ⟨h.2, h.1⟩
  let B := BalancedFunctor.ofLeftAction k A A hA.isRightExactBilinear
  have hB : IsRelativeDeligneKellyProduct k B :=
    isRelativeDeligneKellyProduct_ofLeftAction inferInstance hA
  have hZ := isCocontinuousLinear_eval k
  have h : IsCocontinuousBilinear k (B.postcomp _ hZ.isRightExactLinear).functor :=
    ⟨fun a => (hA.1 a).comp k hZ, fun a => (hA.2 a).comp k hZ⟩
  refine ⟨discLoop s, ι_discLoop q, ?_, inferInstance, B.postcomp _ hZ.isRightExactLinear, h, rfl,
    fun L _ _ _ _ => ?_⟩
  · refine (isAnnulusModule_iff_exists_braidedModuleCategory (isTwist_scaleIso q)).2
      ⟨Published3.regularBraidedModule A, fun X Y => ?_⟩
    let θ := scaleIso (k := k) fun i => q ^ (i * i)
    have h₁ : (θ.hom.app Y ≫ θ.hom.app Y) ≫ (s Y).hom = 𝟙 _ := by
      funext i
      change ((((q ^ (i * i) : kˣ) : k) • 𝟙 (Y i)) ≫ (((q ^ (i * i) : kˣ) : k) • 𝟙 (Y i))) ≫
        (((q ^ (-(2 * i * i)) : kˣ) : k) • 𝟙 (Y i)) = 𝟙 (Y i)
      have h : -(2 * i * i) + i * i + i * i = 0 := by ring
      rw [Linear.comp_smul, Linear.comp_smul, Category.comp_id, Category.comp_id, smul_smul,
        smul_smul, ← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add, h, zpow_zero,
        Units.val_one, one_smul]
    change (β_ X Y ≪≫ β_ Y X).inv = X ◁ (θ.hom.app Y ≫ θ.hom.app Y) ≫ X ◁ (s Y).hom ≫
      (β_ X Y ≪≫ β_ Y X).inv
    rw [← whiskerLeft_comp_assoc, h₁, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  · have := (inDegreeZeroFullyFaithful k).full
    have := (inDegreeZeroFullyFaithful k).faithful
    let W := (MorphismProperty.isomorphisms (ModuleCat.{0} k)).inverseImage
      (GradedObject.eval (β := ℤ) 0)
    have : (GradedObject.eval (β := ℤ) 0).IsLocalization W := (evalZeroAdj k).isLocalization
    have := Localization.full_whiskeringLeft (GradedObject.eval (β := ℤ) 0) W L
    have := Localization.faithful_whiskeringLeft (GradedObject.eval (β := ℤ) 0) W L
    refine postcompBalanced_postcomp hB hZ h fun H hH => ?_
    exact (map_discLoop_iff s H).trans (map_discLoop_eq_id_iff hq hH)

end Sphere

end

end Supplements.AnnulusTensor
