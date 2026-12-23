import Canon.HigherFusion.FusionTwo.EndTensor
import Canon.HigherFusion.FusionTwo.EndUnit
import Canon.Lemmas.HigherFusion.FusionTwo.Module.DiscScaled
import Canon.Lemmas.HigherFusion.FusionTwo.Module.LinearEndModels

/-!
# Tests of composition as a pseudofunctor

The tensor product of two translations by permutations translates by the first and then by the
second, and two transpositions show the order. In the skew sum the tensor of two transformations
shows that it is the image of the first followed by the second. On 2-cells scalars multiply. The
identity 2-functor is a unit and the tensor is associative, up to equivalence. On the discrete
delooping the comparison of a horizontal composite adds those of the factors, and the constraints
for units and composites come from the second module 2-functor and the naturality squares.
-/

namespace HigherFusion.EndTensorSanity

open CategoryTheory Bicategory LinearEndModels ChaoticEndo CategoryTheory.Linearisation
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

attribute [local instance] fact_prime_two subsingleton_units_two skewPreadditive skewLinear

/-- The composite translation is by the product in the same order. -/
theorem obj_shift (σ τ π : S₃) :
    ((LinearModuleEnd.tensor (ZMod 2) permModule).obj (shift σ, shift τ)).1.obj ⟨⟨π⟩⟩ =
      ⟨⟨π * σ * τ⟩⟩ :=
  rfl

/-- The two orders of two transpositions differ. -/
theorem obj_shift_ne :
    ((LinearModuleEnd.tensor (ZMod 2) permModule).obj
        (shift (Equiv.swap 0 1), shift (Equiv.swap 1 2))).1.obj ⟨⟨1⟩⟩ ≠
      ((LinearModuleEnd.tensor (ZMod 2) permModule).obj
        (shift (Equiv.swap 1 2), shift (Equiv.swap 0 1))).1.obj ⟨⟨1⟩⟩ := by
  intro h
  exact absurd
    (congrArg (fun X : CategoryTheory.Linearisation (ZMod 2) (Discrete S₃) => X.as.as) h)
    (show (1 : S₃) * Equiv.swap 0 1 * Equiv.swap 1 2 ≠ 1 * Equiv.swap 1 2 * Equiv.swap 0 1 by
      decide)

/-- A composite applies the first factor first to 1-cells. -/
theorem obj_map (φ φ' : ℕ → ℕ) (x x' : ℕ) {X Y : Skew} (g : X ⟶ Y) :
    num (((LinearModuleEnd.tensor ℚ ChaoticEndo.module).obj
      (skewEnd φ x, skewEnd φ' x')).1.map g) = φ' (φ (num g)) :=
  rfl

/-- The tensor of two transformations is the image of the first followed by the second. -/
theorem map_component (φ φ' ψ ψ' : ℕ → ℕ) (x x' z z' y w : ℕ) (m : Skew) :
    let θ : skewEnd φ x ⟶ skewEnd φ' x' := skewHom y
    let τ : skewEnd ψ z ⟶ skewEnd ψ' z' := skewHom w
    num (((LinearModuleEnd.tensor ℚ ChaoticEndo.module).map (θ ×ₘ τ)).hom.trans.app m) =
      2 * ψ y + w + 1 :=
  rfl

/-- Scalars of modifications multiply. -/
theorem map₂_scalar {X X' Y Y' : LinearModuleEnd (ZMod 2) permModule} {f f' : X ⟶ X'}
    {g g' : Y ⟶ Y'} (η : f ⟶ f') (θ : g ⟶ g')
    (hY : ∀ {a b : CategoryTheory.Linearisation (ZMod 2) (Discrete S₃)} {p q : a ⟶ b} (c : p ⟶ q),
      scalar (Y.1.map₂ c) = scalar c)
    (m : CategoryTheory.Linearisation (ZMod 2) (Discrete S₃)) :
    scalar (((LinearModuleEnd.tensor (ZMod 2) permModule).map₂
      (show (f ×ₘ g) ⟶ (f' ×ₘ g') from η ×ₘ θ)).hom.1.as.app m) =
      scalar (η.hom.1.as.app m) * scalar (θ.hom.1.as.app (X'.1.obj m)) := by
  show scalar (Y.1.map₂ (η.hom.1.as.app m)) * scalar (θ.hom.1.as.app (X'.1.obj m)) = _
  rw [hY]

/-- On translations scalars of modifications multiply. -/
theorem map₂_scalar_shift {σ σ' τ τ' : S₃} {f f' : shift σ ⟶ shift σ'} {g g' : shift τ ⟶ shift τ'}
    (η : f ⟶ f') (θ : g ⟶ g') (m : CategoryTheory.Linearisation (ZMod 2) (Discrete S₃)) :
    scalar (((LinearModuleEnd.tensor (ZMod 2) permModule).map₂
      (show (f ×ₘ g) ⟶ (f' ×ₘ g') from η ×ₘ θ)).hom.1.as.app m) =
      scalar (η.hom.1.as.app m) * scalar (θ.hom.1.as.app ((shift σ').1.obj m)) :=
  map₂_scalar η θ (fun _ => rfl) m

section Comparisons

open DiscDeloop DiscBase

set_option backward.isDefEq.respectTransparency false in
/-- On the regular module of `DiscDeloop G A` the comparison of a horizontal composite is the sum
of the two comparisons and the squares of `χ` of the functor that carries the first. -/
theorem hcomp_comparison {G A : Type} [AddMonoid G] [AddCommGroup A] {f : G → G → G → G → A}
    {hf : ∀ a b c d e : G, f b c d e + f a (b + c) d e + f a b c (d + e) =
      f a b c d + f a b (c + d) e + f (a + b) c d e}
    {h₂ : ∀ a c d : G, f a 0 c d = 0} {h₃ : ∀ a b d : G, f a b 0 d = 0}
    (d e : G → A) (φ ψ : G →+ A) (c m : DiscDeloop G A) :
    val A ((ModuleTwoFunctor.hcompTransformation (DiscScaled.trans f hf h₂ h₃ d d φ)
      (DiscScaled.trans f hf h₂ h₃ e e ψ)).comparison c m).hom =
        φ c.pt + ψ c.pt + (e (c.pt + m.pt) - e m.pt) := by
  simp [ModuleTwoFunctor.hcompTransformation, ModuleTwoFunctor.comp_comparison_hom, pasteNat,
    ActionData.mergeRight, ModuleTwoFunctor.postTransformation,
    ModuleTwoFunctor.preTransformation, ModuleTwoFunctor.Transformation.postWhisker,
    ModuleTwoFunctor.Transformation.preWhisker, ModuleTwoFunctor.postComparison,
    ModuleTwoFunctor.preComparison]
  simp only [DiscEndo.regular_actObj, DiscScaled.endo_obj]
  abel

variable {G A : Type} [AddMonoid G] [AddCommGroup A] {f : G → G → G → G → A}
  {hf : ∀ a b c d e : G, f b c d e + f a (b + c) d e + f a b c (d + e) =
    f a b c d + f a b (c + d) e + f (a + b) c d e}
  {h₂ : ∀ a c d : G, f a 0 c d = 0} {h₃ : ∀ a b d : G, f a b 0 d = 0}

/-- On the regular module of `DiscDeloop G A` the unit constraint of horizontal composition is that
of the second module 2-functor. -/
theorem hcompIdIso_app (d e : G → A) (m : DiscDeloop G A) :
    val A ((ModuleTwoFunctor.hcompIdIso (DiscScaled.endo f hf h₂ h₃ d)
      (DiscScaled.endo f hf h₂ h₃ e)).hom.1.as.app m) = e m.pt := by
  refine (congrArg (val A) (hcompId_hom_app _ _ m)).trans ?_
  simp only [val_comp, val_rightUnitor_hom, zero_add]
  rfl

/-- On the regular module of `DiscDeloop G A` the composition constraint of horizontal composition
adds the constraint `-e` of the module 2-functor that carries the first transformations and the
square `e - e'` of the transformation that changes places with one of them. -/
theorem hcompCompIso_app (d d' d'' e e' e'' : G → A) (φ φ' ψ ψ' : G →+ A) (m : DiscDeloop G A) :
    val A ((ModuleTwoFunctor.hcompCompIso (DiscScaled.trans f hf h₂ h₃ d d' φ)
      (DiscScaled.trans f hf h₂ h₃ d' d'' φ') (DiscScaled.trans f hf h₂ h₃ e e' ψ)
      (DiscScaled.trans f hf h₂ h₃ e' e'' ψ')).hom.1.as.app m) = -e m.pt + (e m.pt - e' m.pt) := by
  refine (congrArg (val A) (hcompComp_hom_app _ _ _ _ m)).trans ?_
  simp only [val_comp, val_whiskerRight, DiscScaled.val_endo_mapComp, val_associator_hom,
    val_whiskerLeft, val_inv, neg_zero, DiscScaled.val_trans_trans_naturality, add_zero, zero_add]
  rfl

end Comparisons

section Laws

universe w w₁ v₁ u₁ w₂ v₂ u₂

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (k : Type w) [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] (A : ModuleTwoCategory MC M)

open ModuleTwoFunctor

/-- The identity module 2-functor is a unit for the tensor, up to equivalence, on both sides. -/
theorem obj_unit (F : LinearModuleEnd k A) :
    Nonempty (Bicategory.Equivalence
        ((LinearModuleEnd.tensor k A).obj (⟨ModuleTwoFunctor.id A, isLinear_id k⟩, F)) F) ∧
      Nonempty (Bicategory.Equivalence
        ((LinearModuleEnd.tensor k A).obj (F, ⟨ModuleTwoFunctor.id A, isLinear_id k⟩)) F) :=
  ⟨⟨Bicategory.Equivalence.mkOfAdjointifyCounit (InducedBicategory.isoMk (leftUnitUnitIso F.1))
      (InducedBicategory.isoMk (leftUnitCounitIso F.1).symm)⟩,
    ⟨Bicategory.Equivalence.mkOfAdjointifyCounit (InducedBicategory.isoMk (rightUnitUnitIso F.1))
      (InducedBicategory.isoMk (rightUnitCounitIso F.1).symm)⟩⟩

/-- The tensor is associative up to equivalence. -/
theorem obj_assoc (E F G : LinearModuleEnd k A) :
    Nonempty (Bicategory.Equivalence
      ((LinearModuleEnd.tensor k A).obj ((LinearModuleEnd.tensor k A).obj (E, F), G))
      ((LinearModuleEnd.tensor k A).obj (E, (LinearModuleEnd.tensor k A).obj (F, G)))) :=
  ⟨Bicategory.Equivalence.mkOfAdjointifyCounit
    (InducedBicategory.isoMk (assocUnitIso E.1 F.1 G.1))
    (InducedBicategory.isoMk (assocCounitIso E.1 F.1 G.1))⟩

/-- The image of the first transformation may as well come after the restriction of the second:
the tensor of two transformations is also that composite, up to isomorphism. -/
theorem map_interchange {E E' F F' : LinearModuleEnd k A} (θ : E ⟶ E') (φ : F ⟶ F') :
    Nonempty (((LinearModuleEnd.tensor k A).map (θ ×ₘ φ)).hom ≅
      preTransformation E.1 φ.hom ≫ postTransformation θ.hom F'.1) :=
  ⟨interchangeIso θ.hom φ.hom⟩

end Laws

end HigherFusion.EndTensorSanity
