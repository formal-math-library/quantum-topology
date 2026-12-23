import Canon.AlgebraicGeometry.Perverse.ExternalProduct
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.CategoryTheory.Action.Concrete
import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.Data.Fin.VecNotation

universe w u₁ v₁ u₂ v₂ u₃ v₃

open CategoryTheory Limits MonoidalCategory

namespace ExternalProductSanity

/-- `φ = (0, 0, 1) : Fin 3 → Fin 2`, with fibres `J₀ = {0, 1}` and `J₁ = {2}`. -/
def φ : Fin 3 → Fin 2 := ![0, 0, 1]

/-- The product `(M_i) ↦ ∏_i M_i` of a family of types, the external product of the
test model in which `Loc(X^S) = Type` for every `S`. -/
def piFunctor (I : Type) : (I → Type) ⥤ Type where
  obj M := ∀ i, M i
  map f := TypeCat.ofHom fun x i => f i (x i)

/-- The regular representation of `Ĝ^{J_i} = J_i → ℤ` (multiplicatively) on itself. -/
def regular (i : Fin 2) : Action Type ({j // φ j = i} → Multiplicative ℤ) :=
  Action.ofMulAction ({j // φ j = i} → Multiplicative ℤ) ({j // φ j = i} → Multiplicative ℤ)

/-- `g₀ = (1, 2, 5) ∈ Ĝ^J` for `Ĝ = ℤ`, written multiplicatively. -/
def g₀ : Fin 3 → Multiplicative ℤ := ![.ofAdd 1, .ofAdd 2, .ofAdd 5]

/-- On the factor `i = 0`, whose fibre is `J₀ = {0, 1}`, `g₀` acts through `g₀|_{J₀} = (1, 2)`:
the coordinate `j = 1` is translated by `g₀ 1 = 2`. -/
theorem externalProduct_action_fibre_zero
    (x : ∀ i : Fin 2, {j // φ j = i} → Multiplicative ℤ) :
    (((Action.externalProduct φ (Multiplicative ℤ) (fun _ => Type) (piFunctor (Fin 2))).obj
      regular).ρ g₀ x : ∀ i : Fin 2, {j // φ j = i} → Multiplicative ℤ) 0 ⟨1, by decide⟩ =
      .ofAdd 2 * x 0 ⟨1, by decide⟩ :=
  rfl

/-- On the factor `i = 1`, whose fibre is `J₁ = {2}`, `g₀` acts through `g₀ 2 = 5`. -/
theorem externalProduct_action_fibre_one
    (x : ∀ i : Fin 2, {j // φ j = i} → Multiplicative ℤ) :
    (((Action.externalProduct φ (Multiplicative ℤ) (fun _ => Type) (piFunctor (Fin 2))).obj
      regular).ρ g₀ x : ∀ i : Fin 2, {j // φ j = i} → Multiplicative ℤ) 1 ⟨2, by decide⟩ =
      .ofAdd 5 * x 1 ⟨2, by decide⟩ :=
  rfl

/-- `ψ = (0, 0) : Fin 2 → Fin 2`, not surjective: the fibre `J₁` over `1` is empty. -/
def ψ : Fin 2 → Fin 2 := ![0, 0]

/-- The regular representation of `Ĝ^{J_i} = J_i → ℤ` (multiplicatively) for `ψ`. -/
def regularψ (i : Fin 2) : Action Type ({j // ψ j = i} → Multiplicative ℤ) :=
  Action.ofMulAction ({j // ψ j = i} → Multiplicative ℤ) ({j // ψ j = i} → Multiplicative ℤ)

/-- Degenerate case: an empty fibre (`J₁ = ∅`, `Ĝ^∅ = 1`) is a factor on which every `g ∈ Ĝ^J`
acts as the identity. -/
theorem externalProduct_emptyFibre (g : Fin 2 → Multiplicative ℤ)
    (x : ∀ i : Fin 2, {j // ψ j = i} → Multiplicative ℤ) :
    (((Action.externalProduct ψ (Multiplicative ℤ) (fun _ => Type) (piFunctor (Fin 2))).obj
      regularψ).ρ g x : ∀ i : Fin 2, {j // ψ j = i} → Multiplicative ℤ) 1 = x 1 := by
  funext ⟨j, hj⟩
  fin_cases j <;> simp [ψ] at hj

section SelfDuality

variable {C : Type u₁} [Category.{v₁} C] {D : C → Type u₂} [∀ X, Category.{v₂} (D X)]
  [∀ X, Preadditive (D X)] [∀ X, HasZeroObject (D X)] [∀ X, HasShift (D X) ℤ]
  [∀ X (n : ℤ), (shiftFunctor (D X) n).Additive] [∀ X, Pretriangulated (D X)]
  (F : Triangulated.FourFunctorFormalism C D) [HasTerminal C] [MonoidalCategory (D (⊤_ C))]
  (Y : C) [HasBinaryProduct Y Y] {T : Type u₃} [Category.{v₃} T] (E : T ⥤ D (Y ⨯ Y))
  [E.IsLeftAdjoint]

/-- `u_{Shv(Y)}` represents `t ↦ Hom(⊠ t, (Δ_Y)_* ω_Y)`, with `ω_Y = γ^! 𝟙_pt`. -/
theorem selfDualityUnit_represents (t : T) :
    Nonempty ((t ⟶ F.selfDualityUnit Y E) ≃
      (E.obj t ⟶ (F.pushforward (diag Y)).obj
        ((F.pullbackShriek (terminal.from Y)).obj (𝟙_ (D (⊤_ C)))))) :=
  ⟨((Adjunction.ofIsLeftAdjoint E).homEquiv t _).symm⟩

/-- For `⊠` fully faithful (11.20), `⊠ u_{Shv(Y)} ⟶ (Δ_Y)_* ω_Y` is invertible if and only if
`(Δ_Y)_* ω_Y` lies in the essential image of `⊠`. -/
theorem isIso_selfDualityUnitToDiagonal_iff [E.Full] [E.Faithful] :
    IsIso (F.selfDualityUnitToDiagonal Y E) ↔
      E.essImage ((F.pushforward (diag Y)).obj
        ((F.pullbackShriek (terminal.from Y)).obj (𝟙_ (D (⊤_ C))))) :=
  (Adjunction.ofIsLeftAdjoint E).isIso_counit_app_iff_mem_essImage

/-- If `⊠` is an equivalence (as for `Y = pt`), then `⊠ u_{Shv(Y)} ≅ (Δ_Y)_* ω_Y` through the
counit. -/
theorem isIso_selfDualityUnitToDiagonal_of_isEquivalence [E.IsEquivalence] :
    IsIso (F.selfDualityUnitToDiagonal Y E) :=
  (Adjunction.ofIsLeftAdjoint E).isIso_counit_app_of_iso (E.objObjPreimageIso _).symm

end SelfDuality

section Lift

variable (I : Type w) {Ĝ : Type*} [Monoid Ĝ] {Sat : Type u₁} [Category.{v₁} Sat]
  {Loc : Type u₂} [Category.{v₂} Loc] {R : Type u₃} [Category.{v₃} R] {H : Sat ⥤ Loc}
  {i : Loc ⥤ R}

/-- Pushed along `i = i^*_η`, the lift `F_I` recovers the canonical stalk action:
`S ≅ i^*_η ∘ F_I` as functors `Sat_{X^I} ⥤ Rep(Ĝ^I, Rep(Gal))`. -/
theorem nonempty_iso_mapAction_satakeHypercohomologyLift (hi : i.FullyFaithful)
    (S : Sat ⥤ Action R (I → Ĝ)) (e : ∀ A, (S.obj A).V ≅ i.obj (H.obj A))
    (he : ∀ {A B : Sat} (f : A ⟶ B), (S.map f).hom ≫ (e B).hom = (e A).hom ≫ i.map (H.map f)) :
    Nonempty (S ≅ AlgebraicGeometry.satakeHypercohomologyLift I hi S e he ⋙
      i.mapAction (I → Ĝ)) := by
  have key : ∀ (X : Loc) (x : End (i.obj X)), i.map ((hi.mulEquivEnd X).symm x) = x :=
    fun X x => (hi.mulEquivEnd X).apply_symm_apply x
  refine ⟨NatIso.ofComponents (fun A => Action.mkIso (e A) fun g => ?_) fun f => ?_⟩
  · change (S.obj A).ρ g ≫ (e A).hom =
      (e A).hom ≫ i.map ((hi.mulEquivEnd (H.obj A)).symm ((e A).conj ((S.obj A).ρ g)))
    rw [key, Iso.conj_apply, Iso.hom_inv_id_assoc]
  · ext
    exact he f

/-- The regular representation of `Ĝ^I = Unit → ℤ` (multiplicatively) on itself. -/
def regularUnit : Action Type (Unit → Multiplicative ℤ) :=
  Action.ofMulAction (Unit → Multiplicative ℤ) (Unit → Multiplicative ℤ)

/-- Test model `Sat = Rep(Ĝ^I, Type)`, `H^* = forget`, `i = 𝟭`, `S = 𝟭`, `e = id`: `F_I` gives the
action back, so `g` acts on the regular representation by left multiplication. -/
theorem satakeHypercohomologyLift_regularUnit (g x : Unit → Multiplicative ℤ) :
    (((AlgebraicGeometry.satakeHypercohomologyLift Unit (H := Action.forget Type _)
      (Functor.FullyFaithful.id Type) (𝟭 (Action Type (Unit → Multiplicative ℤ)))
      (fun A => Iso.refl A.V)
      (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)).obj regularUnit).ρ g x :
        Unit → Multiplicative ℤ) = g * x :=
  rfl

end Lift

end ExternalProductSanity
