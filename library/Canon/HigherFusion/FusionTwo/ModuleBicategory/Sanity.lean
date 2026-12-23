import Canon.HigherFusion.FusionTwo.ModuleBicategory
import Canon.HigherFusion.FusionTwo.ModuleComposite
import Canon.Lemmas.HigherFusion.FusionTwo.GradedTwoVect.Fusion
import Canon.Lemmas.HigherFusion.FusionTwo.GradedTwoVectBraided
import Canon.Lemmas.HigherFusion.FusionTwo.Module.DiscEndo
import Canon.Lemmas.HigherFusion.FusionTwo.RegularModule
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.CategoryTheory.Bicategory.LocallyGroupoid
import Canon.Lemmas.HigherFusion.FusionTwo.Module.LinearisedEndo
import Canon.Lemmas.HigherFusion.FusionTwo.Module.OrderedEndo

/-!
# Tests of the 2-category of module 2-functors

Its 1-cells compose as module transformations and its 2-cells are the modifications that commute
with the comparisons: on the regular module of `DiscDeloop G A` these are the constants. They need
not be invertible: on graded 2-vector spaces zero is one of them.
-/

namespace HigherFusion.ModuleBicategorySanity

open CategoryTheory Bicategory DiscDeloop DiscBase
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

section Discrete

variable {G A : Type} [AddMonoid G] [AddCommGroup A] {f : G → G → G → G → A}
  {hf : ∀ a b c d e : G, f b c d e + f a (b + c) d e + f a b c (d + e) =
      f a b c d + f a b (c + d) e + f (a + b) c d e}
  {h₂ : ∀ a c d : G, f a 0 c d = 0} {h₃ : ∀ a b d : G, f a b 0 d = 0}
  {q q' q'' : G → G → G → A} {r r' r'' : G → A}
  {hq : ∀ a b c m, q b c m + q a (b + c) m = q a b (c + m) + q (a + b) c m}
  {hr : ∀ a m, q a 0 m = r m}
  {hq' : ∀ a b c m, q' b c m + q' a (b + c) m = q' a b (c + m) + q' (a + b) c m}
  {hr' : ∀ a m, q' a 0 m = r' m}

set_option backward.isDefEq.respectTransparency false in
/-- The 2-cells of the identity transformation are constant. -/
theorem endo_constant
    (Γ : (𝟙 (DiscEndo.endo f hf h₂ h₃ q r hq hr) : DiscEndo.endo f hf h₂ h₃ q r hq hr ⟶ _) ⟶ 𝟙 _)
    (g : G) : val A (Γ.1.as.app ⟨g⟩) = val A (Γ.1.as.app ⟨0⟩) := by
  have h := congrArg (val A) (Γ.2 ⟨g⟩ ⟨0⟩)
  simp [ModuleTwoFunctor.id_comparison, ModuleTwoFunctor.idComparison, DiscEndo.endo_obj,
    DiscEndo.regular_actObj] at h
  exact (congrArg (fun x => val A (Γ.1.as.app ⟨x⟩)) (add_zero g)).symm.trans h

/-- The composite of 1-cells adds comparisons. -/
theorem comp_comparison (φ ψ : G →+ A) (c m : DiscDeloop G A) :
    let θ : DiscEndo.zero f hf h₂ h₃ ⟶ DiscEndo.zero f hf h₂ h₃ := DiscEndo.additive f hf h₂ h₃ φ
    let θ' : DiscEndo.zero f hf h₂ h₃ ⟶ DiscEndo.zero f hf h₂ h₃ := DiscEndo.additive f hf h₂ h₃ ψ
    val A ((θ ≫ θ').comparison c m).hom = φ c.pt + ψ c.pt := by
  intro θ θ'
  simp [θ, θ', ModuleTwoFunctor.comp_comparison, DiscEndo.additive,
    ModuleTwoFunctor.Transformation.compComparison]

/-- Composition of 1-cells and the identity are those of module transformations. -/
theorem comp_eq {F F' F'' : ModuleTwoFunctor (ModuleTwoCategory.regular (base f hf h₂ h₃))
    (ModuleTwoCategory.regular (base f hf h₂ h₃))} (θ : F ⟶ F') (θ' : F' ⟶ F'') :
    (θ ≫ θ').trans = θ.trans ≫ θ'.trans ∧ (𝟙 F : F ⟶ F).trans = 𝟙 F.toPseudofunctor :=
  ⟨rfl, rfl⟩

/-- A 2-cell whiskered by a 1-cell keeps its values. -/
theorem whisker_values {F F' F'' : ModuleTwoFunctor (ModuleTwoCategory.regular (base f hf h₂ h₃))
    (ModuleTwoCategory.regular (base f hf h₂ h₃))} (θ : F ⟶ F') {φ φ' : F' ⟶ F''} (Γ : φ ⟶ φ')
    (m : DiscDeloop G A) : val A ((θ ◁ Γ).1.as.app m) = val A (Γ.1.as.app m) := rfl

end Discrete

/-- The functor of the zero cocycle on `ℤ/2`. -/
abbrev twoZero : ModuleTwoFunctor
    (ModuleTwoCategory.regular (base (fun _ _ _ _ : ZMod 2 => (0 : ZMod 2))
      (fun _ _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)))
    (ModuleTwoCategory.regular (base (fun _ _ _ _ : ZMod 2 => (0 : ZMod 2))
      (fun _ _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl))) :=
  DiscEndo.zero _ _ _ _

/-- The constant 2-cell of an element. -/
def constant (z : ZMod 2) : (𝟙 twoZero : twoZero ⟶ twoZero) ⟶ 𝟙 twoZero :=
  ⟨⟨⟨fun _ => cell z, fun _ => val_injective (by simp [add_comm])⟩⟩, fun c m =>
    val_injective (by
      simp [ModuleTwoFunctor.id_comparison, ModuleTwoFunctor.idComparison])⟩

/-- The identity of the regular module of `ℤ/2` has two endomorphisms in the 2-category, where
four modifications of the underlying transformations exist. -/
theorem card_endo_id :
    Nat.card (@Quiver.Hom (twoZero ⟶ twoZero)
      (Bicategory.homCategory twoZero twoZero).toCategoryStruct.toQuiver (𝟙 twoZero) (𝟙 twoZero)) =
        2 := by
  change Nat.card ((𝟙 twoZero : twoZero ⟶ twoZero) ⟶ 𝟙 twoZero) = 2
  refine (Nat.card_eq_of_bijective constant ⟨fun a b h => ?_, fun Γ => ?_⟩).symm.trans
    (Nat.card_zmod 2)
  · exact congrArg (fun Γ : (𝟙 twoZero : twoZero ⟶ twoZero) ⟶ 𝟙 twoZero => Γ.1.as.app ⟨0⟩) h
  · refine ⟨val (ZMod 2) (Γ.1.as.app ⟨0⟩), Subtype.ext ?_⟩
    refine Pseudofunctor.StrongTrans.homCategory.ext fun m => ?_
    exact (endo_constant Γ m.pt).symm

section Graded

open GradedTwoVect
open scoped Classical

/-- Graded 2-vector spaces with two degrees as a module over themselves. -/
noncomputable abbrev graded : ModuleTwoCategory (untwisted ℚ (Multiplicative (ZMod 2)))
    (GradedTwoVect ℚ (Multiplicative (ZMod 2))) :=
  ModuleTwoCategory.regular (untwisted ℚ (Multiplicative (ZMod 2)))

/-- The 2-cells need not be invertible: for graded 2-vector spaces as a module over themselves, zero
is a 2-cell from the identity of the identity functor to itself. -/
theorem exists_not_isIso_homCategory :
    ∃ (F : ModuleTwoFunctor graded graded)
      (Γ : @Quiver.Hom (F ⟶ F) (Bicategory.homCategory F F).toCategoryStruct.toQuiver (𝟙 F) (𝟙 F)),
      ¬ @IsIso (F ⟶ F) (Bicategory.homCategory F F) (𝟙 F) (𝟙 F) Γ := by
  let F := ModuleTwoFunctor.id graded
  have hlin := monoidal_isLinear (k := ℚ) (fun _ : Fin 4 → Multiplicative (ZMod 2) => 1)
    (isNormalizedCocycle_one ℚ _)
  have hloc := hlin.toLocallyLinear
  have hact := isLinear_regular ℚ hlin
  have hl : ∀ {a b c : GradedTwoVect ℚ (Multiplicative (ZMod 2))} (f : a ⟶ b) (g h : b ⟶ c),
      f ◁ (0 : g ⟶ h) = 0 := fun f g h => by
    simpa using hloc.whiskerLeft_smul f (0 : ℚ) (0 : g ⟶ h)
  have hr : ∀ {a b c : GradedTwoVect ℚ (Multiplicative (ZMod 2))} (f g : a ⟶ b) (h : b ⟶ c),
      (0 : f ⟶ g) ▷ h = 0 := fun f g h => by
    simpa using hloc.smul_whiskerRight (0 : ℚ) (0 : f ⟶ g) h
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : (𝟙 F : F ⟶ F) ⟶ 𝟙 F, ∀ m, Γ.1.as.app m = (0 : 𝟙 m ⟶ 𝟙 m) := by
    refine ⟨⟨⟨⟨fun m => (0 : 𝟙 m ⟶ 𝟙 m), fun f => ?_⟩⟩, fun c m => ?_⟩, fun m => rfl⟩
    · erw [hl, hr, Limits.zero_comp, Limits.comp_zero]
    · have h0 := hact.map₂_add_smul_right (𝟙 (𝟙 c)) (0 : 𝟙 m ⟶ 𝟙 m) 0 (-1)
      simp only [smul_zero, add_zero, neg_smul, one_smul, add_neg_cancel] at h0
      refine ((congrArg (· ≫ _) (hl _ _ _)).trans Limits.zero_comp).trans (Eq.symm ?_)
      refine (congrArg (fun t => ((𝟙 F : F ⟶ F).comparison c m).hom ≫ t ▷ F.χApp c m) h0).trans ?_
      exact (congrArg (_ ≫ ·) (hr _ _ _)).trans Limits.comp_zero
  refine ⟨F, Γ, fun hI => ?_⟩
  let X : GradedTwoVect ℚ (Multiplicative (ZMod 2)) := ⟨Unit, fun _ => 1⟩
  have h1 := congrArg (fun Δ : (𝟙 F : F ⟶ F) ⟶ 𝟙 F => Δ.1.as.app X) (IsIso.hom_inv_id _ (I := hI))
  have h2 : (0 : 𝟙 X ⟶ 𝟙 X) = 𝟙 (𝟙 X) :=
    (Limits.zero_comp.symm.trans (congrArg (· ≫ _) (hΓ X).symm)).trans h1
  simpa [zero_mat, id_mat] using congrArg (fun t => GradedTwoVect.Hom₂.mat t () ()) h2

end Graded

/-- Over every monoidal 2-category zero is a 2-cell without an inverse when the trivial action on the
linearisation of a point is mapped to itself. -/
theorem not_isLocallyGroupoid {C : Type} [Bicategory.{0, 0} C] (MC : MonoidalBicategory C) :
    ¬ IsLocallyGroupoid (ModuleTwoFunctor (LinearisedEndo.trivialAction MC)
      (LinearisedEndo.trivialAction MC)) := by
  intro hG
  let F := LinearisedEndo.idPoint MC
  let Γ : (𝟙 F : F ⟶ F) ⟶ 𝟙 F :=
    ⟨⟨⟨fun _ => 0, fun _ => Linearisation.hom_ext ((zero_mul _).trans (mul_zero _).symm)⟩⟩,
      fun _ _ => Linearisation.hom_ext ((zero_mul _).trans (mul_zero _).symm)⟩
  have h : (0 : ZMod 2) * _ = 1 :=
    congrArg (fun Δ : (𝟙 F : F ⟶ F) ⟶ 𝟙 F => Linearisation.scalar (Δ.1.as.app ⟨⟨⟨⟩⟩⟩))
      (IsIso.hom_inv_id _ (I := (hG F F).all_isIso Γ))
  exact absurd ((zero_mul _).symm.trans h) (by decide)

/-- The elements of a commutative ordered monoid are endomorphisms of the identity of the trivial
action on its bicategory, and there is a 2-cell from `h` to `h'` if and only if `h ≤ h'`. -/
theorem nonempty_hom_element {C : Type} [Bicategory.{0, 0} C] (MC : MonoidalBicategory C)
    {H : Type} [CommMonoid H] [PartialOrder H] [MulLeftMono H] [MulRightMono H] (h h' : H) :
    Nonempty (@Quiver.Hom (OrderedEndo.identity H MC ⟶ OrderedEndo.identity H MC)
      (Bicategory.homCategory _ _).toCategoryStruct.toQuiver (OrderedEndo.element MC h)
      (OrderedEndo.element MC h')) ↔ h ≤ h' :=
  ⟨fun ⟨Γ⟩ => leOfHom (Γ.1.as.app ⟨⟩), fun e =>
    ⟨⟨⟨⟨fun _ => homOfLE e, fun _ => Subsingleton.elim _ _⟩⟩, fun _ _ => Subsingleton.elim _ _⟩⟩⟩

end HigherFusion.ModuleBicategorySanity
