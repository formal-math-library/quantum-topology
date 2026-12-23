import Canon.HigherFusion.FusionTwo.ModuleTransformation
import Canon.HigherFusion.FusionTwo.ModuleBicategory
import Canon.Lemmas.HigherFusion.FusionTwo.Module.ChaoticEndo
import Canon.Lemmas.HigherFusion.FusionTwo.Module.DiscEndo
import Canon.Lemmas.HigherFusion.FusionTwo.Module.DiscScaled

/-!
# Tests of identity and composite module transformations

In the chaotic bicategory of the skew sum the 1-cells show the number and order of the factors of
a component. On the regular module of `DiscDeloop G A` the comparisons are cochains, which are `0`
for an identity and add in a composite, also between functors with nonzero constraints. In any
module 2-category composition is associative and unital up to invertible module modifications,
whose components are the associators and the unitors.
-/

namespace HigherFusion.ModuleTransformationSanity

open CategoryTheory Bicategory DiscDeloop DiscBase
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

section Laws

open ModuleTwoFunctor

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N} {F G H K : ModuleTwoFunctor A B}

/-- The identity is a left unit up to an invertible module modification by left unitors. -/
theorem id_comp_law (θ : Transformation F G) :
    ∃ e : ((Transformation.id F).comp θ).trans ≅ θ.trans,
      Transformation.IsModuleModification e.hom ∧
        ∀ m, e.hom.as.app m = (λ_ (θ.trans.app m)).hom :=
  ⟨λ_ θ.trans, (leftUnitorIso θ).hom.2, fun _ => rfl⟩

/-- The identity is a right unit up to an invertible module modification by right unitors. -/
theorem comp_id_law (θ : Transformation F G) :
    ∃ e : (θ.comp (Transformation.id G)).trans ≅ θ.trans,
      Transformation.IsModuleModification e.hom ∧
        ∀ m, e.hom.as.app m = (ρ_ (θ.trans.app m)).hom :=
  ⟨ρ_ θ.trans, (rightUnitorIso θ).hom.2, fun _ => rfl⟩

/-- Composition is associative up to an invertible module modification by associators. -/
theorem comp_assoc_law (θ : Transformation F G) (φ : Transformation G H)
    (ψ : Transformation H K) :
    ∃ e : ((θ.comp φ).comp ψ).trans ≅ (θ.comp (φ.comp ψ)).trans,
      Transformation.IsModuleModification e.hom ∧
        ∀ m, e.hom.as.app m = (α_ (θ.trans.app m) (φ.trans.app m) (ψ.trans.app m)).hom :=
  ⟨α_ θ.trans φ.trans ψ.trans, (associatorIso θ φ ψ).hom.2, fun _ => rfl⟩

end Laws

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
  {hq'' : ∀ a b c m, q'' b c m + q'' a (b + c) m = q'' a b (c + m) + q'' (a + b) c m}
  {hr'' : ∀ a m, q'' a 0 m = r'' m}

/-- The comparison of an identity transformation is zero. -/
theorem id_comparison (c m : DiscDeloop G A) :
    val A ((ModuleTwoFunctor.Transformation.id (DiscEndo.endo f hf h₂ h₃ q r hq hr)).comparison
      c m).hom = 0 := by
  simp [ModuleTwoFunctor.Transformation.id, ModuleTwoFunctor.idComparison]

/-- The comparisons of two transformations add in their composite. -/
theorem comp_comparison {h h' : G → G → A}
    {hh : ∀ a b m, q a b m + h a (b + m) + h b m = h (a + b) m + q' a b m}
    {hu : ∀ m, r m + h 0 m = r' m}
    {hh' : ∀ a b m, q' a b m + h' a (b + m) + h' b m = h' (a + b) m + q'' a b m}
    {hu' : ∀ m, r' m + h' 0 m = r'' m} (c m : DiscDeloop G A) :
    val A (((DiscEndo.trans (f := f) (hf := hf) (h₂ := h₂) (h₃ := h₃) hq hr hq' hr' h hh hu).comp
      (DiscEndo.trans hq' hr' hq'' hr'' h' hh' hu')).comparison c m).hom =
        h c.pt m.pt + h' c.pt m.pt := by
  simp [ModuleTwoFunctor.Transformation.comp, ModuleTwoFunctor.Transformation.compComparison]

/-- An identity after a transformation keeps its comparison. -/
theorem id_comp_comparison {h : G → G → A}
    {hh : ∀ a b m, q a b m + h a (b + m) + h b m = h (a + b) m + q' a b m}
    {hu : ∀ m, r m + h 0 m = r' m} (c m : DiscDeloop G A) :
    val A (((ModuleTwoFunctor.Transformation.id (DiscEndo.endo f hf h₂ h₃ q r hq hr)).comp
      (DiscEndo.trans hq hr hq' hr' h hh hu)).comparison c m).hom = h c.pt m.pt := by
  simp [ModuleTwoFunctor.Transformation.comp, ModuleTwoFunctor.Transformation.compComparison,
    ModuleTwoFunctor.Transformation.id, ModuleTwoFunctor.idComparison]

/-- An identity before a transformation keeps its comparison. -/
theorem comp_id_comparison {h : G → G → A}
    {hh : ∀ a b m, q a b m + h a (b + m) + h b m = h (a + b) m + q' a b m}
    {hu : ∀ m, r m + h 0 m = r' m} (c m : DiscDeloop G A) :
    val A (((DiscEndo.trans (f := f) (hf := hf) (h₂ := h₂) (h₃ := h₃) hq hr hq' hr' h hh hu).comp
      (ModuleTwoFunctor.Transformation.id (DiscEndo.endo f hf h₂ h₃ q' r' hq' hr'))).comparison
        c m).hom = h c.pt m.pt := by
  simp [ModuleTwoFunctor.Transformation.comp, ModuleTwoFunctor.Transformation.compComparison,
    ModuleTwoFunctor.Transformation.id, ModuleTwoFunctor.idComparison]

/-- A transformation with an additive comparison other than zero is no identity. -/
theorem additive_ne_id (φ : G →+ A) (g : G) (hg : φ g ≠ 0) :
    DiscEndo.additive f hf h₂ h₃ φ ≠
      ModuleTwoFunctor.Transformation.id (DiscEndo.zero f hf h₂ h₃) := fun e => hg (by
  have h := congrArg (fun θ : ModuleTwoFunctor.Transformation (DiscEndo.zero f hf h₂ h₃)
    (DiscEndo.zero f hf h₂ h₃) => val A (θ.comparison ⟨g⟩ ⟨0⟩).hom) e
  simpa [DiscEndo.additive, id_comparison] using h)

/-- Between functors with constraints `d`, `d'`, `d''` the comparisons add in a composite and the
squares of the composite are `d - d''`. -/
theorem comp_scaled (d d' d'' : G → A) (φ ψ : G →+ A) (c m : DiscDeloop G A) (p : m ⟶ m) :
    let θ := (DiscScaled.trans f hf h₂ h₃ d d' φ).comp (DiscScaled.trans f hf h₂ h₃ d' d'' ψ)
    val A (θ.comparison c m).hom = φ c.pt + ψ c.pt ∧
      val A (θ.trans.naturality p).hom = d m.pt - d'' m.pt := by
  constructor
  · simp [ModuleTwoFunctor.Transformation.comp, ModuleTwoFunctor.Transformation.compComparison]
  · simp [ModuleTwoFunctor.Transformation.comp]
    change (0 : A) + ((d m.pt - d' m.pt) + (0 + ((d' m.pt - d'' m.pt) + 0))) = d m.pt - d'' m.pt
    abel

/-- The identity of a functor with constraint `d` has comparison and squares zero. -/
theorem id_scaled (d : G → A) (c m : DiscDeloop G A) (p : m ⟶ m) :
    let θ := ModuleTwoFunctor.Transformation.id (DiscScaled.endo f hf h₂ h₃ d)
    val A (θ.comparison c m).hom = 0 ∧ val A (θ.trans.naturality p).hom = 0 := by
  constructor <;> simp [ModuleTwoFunctor.Transformation.id, ModuleTwoFunctor.idComparison]

end Discrete

/-- On `ℤ/2` the identity and the comparison `c ↦ c` differ. -/
theorem id_of_zmod_two : DiscEndo.additive (fun _ _ _ _ : ZMod 2 => (0 : ZMod 2))
      (fun _ _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (AddMonoidHom.id (ZMod 2)) ≠
    ModuleTwoFunctor.Transformation.id _ :=
  additive_ne_id _ 1 (by decide)

section Chaotic

open ChaoticEndo

variable {φ φ' φ'' : ℕ → ℕ} {x x' x'' : ℕ}

/-- The components of an identity transformation are identity 1-cells. -/
theorem id_component (m : Skew) :
    num ((ModuleTwoFunctor.Transformation.id (endo φ x)).trans.app m) = 0 := rfl

/-- The component of a composite is the composite of the components, in this order. -/
theorem comp_component (y z : ℕ) (m : Skew) :
    num (((ChaoticEndo.trans (φ := φ) (φ' := φ') (x := x) (x' := x') y).comp
      (ChaoticEndo.trans (φ' := φ'') (x' := x'') z)).trans.app m) = 2 * y + z + 1 := rfl

/-- Of two endotransformations the first gives the first factor of the component. -/
theorem comp_component_endo (y z : ℕ) (m : Skew) :
    num (((ChaoticEndo.trans (φ := φ) (φ' := φ) (x := x) (x' := x) y).comp
      (ChaoticEndo.trans (φ := φ) (φ' := φ) (x := x) (x' := x) z)).trans.app m) = 2 * y + z + 1 :=
  rfl

end Chaotic

end HigherFusion.ModuleTransformationSanity
