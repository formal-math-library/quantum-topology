/-
The algebra of internal endomorphisms of the unit object, for the action of a monoidal category
along a monoidal functor.
-/
import Canon.CategoryTheory.Monoidal.Module.InternalEnd
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Monoidal.Action.End
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Internal endomorphisms of the unit object

A monoidal functor `T : P ⥤ A` makes `A` a right module category over `P`, with `M · p = M ⊗ T p`.
When `T` has a right adjoint `T^R`, the unit object has an algebra of internal endomorphisms
`End_P(1)`, an algebra in `P`.

* `regularAction T`: the action.
* `unitEnd T`: the algebra `End_P(1)`.
* `nonempty_unitEnd_iso`: its underlying object is `T^R(1)`.
* `IsUnitEnd T E ev`: the algebra `E` with the map `ev : T E ⟶ 1` has the universal property, the
  product and the unit of `End_P(1)`; by `exists_isUnitEnd` the algebra `End_P(1)` has them.
-/

namespace Checks.InternalEnd

open CategoryTheory MonoidalCategory MonoidalRightAction MonObj Functor.OplaxMonoidal

universe v u u'

variable {A : Type u} [Category.{v} A] [MonoidalCategory A]
  {P : Type u'} [Category.{v} P] [MonoidalCategory P] (T : P ⥤ A) [T.Monoidal]

attribute [local instance] endofunctorMonoidalCategory in
/-- The right action `M · p = M ⊗ T p` of a monoidal category `P` on a monoidal category `A` along a
monoidal functor `T : P ⥤ A`. -/
@[reducible] def regularAction : MonoidalRightAction P A :=
  actionOfMonoidalFunctorToEndofunctor (T ⋙ tensoringRight A)

/-- The functor `p ↦ 1 · p` has a right adjoint when `T` has one, as the two are isomorphic. -/
theorem isLeftAdjoint_actionLeft [T.IsLeftAdjoint] :
    letI := regularAction T
    (actionLeft P (𝟙_ A)).IsLeftAdjoint := by
  let _ := regularAction T
  exact Functor.isLeftAdjoint_of_iso (F := T)
    (NatIso.ofComponents (fun p => (λ_ (T.obj p)).symm) fun f =>
      leftUnitor_inv_naturality (T.map f))

/-- The algebra `End_P(1)` of internal endomorphisms of the unit object of `A`, for the right action
of `P` along `T`. -/
noncomputable def unitEnd [T.IsLeftAdjoint] : Mon P :=
  letI := regularAction T
  haveI := isLeftAdjoint_actionLeft T
  internalEnd (𝟙_ A)

/-- The object of the algebra `End_P(1)` is the value `T^R(1)` of the right adjoint of `T`. -/
theorem nonempty_unitEnd_iso [T.IsLeftAdjoint] :
    Nonempty ((unitEnd T).X ≅ T.rightAdjoint.obj (𝟙_ A)) := by
  let _ := regularAction T
  have := isLeftAdjoint_actionLeft T
  exact ⟨(Adjunction.rightAdjointUniq (Adjunction.ofIsLeftAdjoint (actionLeft P (𝟙_ A)))
    ((Adjunction.ofIsLeftAdjoint T).ofNatIsoLeft (NatIso.ofComponents
      (fun p => (λ_ (T.obj p)).symm) fun f => leftUnitor_inv_naturality (T.map f)))).app (𝟙_ A)⟩

/-- The algebra `E` in `P` with the map `ev : T E ⟶ 1` is the algebra of internal endomorphisms of
the unit object for the action `M · p = M ⊗ T p`: every map `T p ⟶ 1` is `ev` after the image of
exactly one map `p ⟶ E`, the product of `E` evaluates both factors, and the unit of `E` evaluates to
the identity. -/
structure IsUnitEnd (E : P) [MonObj E] (ev : T.obj E ⟶ 𝟙_ A) : Prop where
  existsUnique : ∀ {p : P} (f : T.obj p ⟶ 𝟙_ A), ∃! g : p ⟶ E, T.map g ≫ ev = f
  mul_ev : T.map μ[E] ≫ ev = δ T E E ≫ (ev ⊗ₘ ev) ≫ (λ_ (𝟙_ A)).hom
  one_ev : T.map η[E] ≫ ev = Functor.OplaxMonoidal.η T

/-- The algebra `End_P(1)` with its evaluation has the universal property, the product and the unit
of `IsUnitEnd`. -/
theorem exists_isUnitEnd [T.IsLeftAdjoint] :
    ∃ ev : T.obj (unitEnd T).X ⟶ 𝟙_ A, IsUnitEnd T (unitEnd T).X ev := by
  let _ := regularAction T
  have := isLeftAdjoint_actionLeft T
  let adj := Adjunction.ofIsLeftAdjoint (actionLeft P (𝟙_ A))
  let E := (unitEnd T).X
  let e : 𝟙_ A ⊗ T.obj E ⟶ 𝟙_ A := internalHomEv (A := P) (𝟙_ A) (𝟙_ A)
  let φ (p : P) : (𝟙_ A ⊗ T.obj p ⟶ 𝟙_ A) ≃ (p ⟶ E) := adj.homEquiv p (𝟙_ A)
  have hφ : ∀ {p : P} (g : p ⟶ E), (φ p).symm g = 𝟙_ A ◁ T.map g ≫ e := fun g =>
    adj.homEquiv_counit _ _ g
  have he : ∀ {p : P} (f : 𝟙_ A ⊗ T.obj p ⟶ 𝟙_ A), 𝟙_ A ◁ T.map (φ p f) ≫ e = f := fun {p} f => by
    rw [← hφ, Equiv.symm_apply_apply]
  have hT : ∀ {p : P} (g : p ⟶ E), T.map g ≫ (λ_ (T.obj E)).inv ≫ e =
      (λ_ (T.obj p)).inv ≫ 𝟙_ A ◁ T.map g ≫ e := fun g => leftUnitor_inv_naturality_assoc _ _
  refine ⟨(λ_ (T.obj E)).inv ≫ e, fun {p} f => ⟨φ p ((λ_ (T.obj p)).hom ≫ f), ?_,
    fun g hg => ?_⟩, ?_, ?_⟩
  · exact (hT _).trans (by rw [he, Iso.inv_hom_id_assoc])
  · apply (φ p).symm.injective
    rw [Equiv.symm_apply_apply, hφ, ← hg]
    exact ((congrArg _ (hT g)).trans (Iso.hom_inv_id_assoc _ _)).symm
  · have h : μ[E] = φ (E ⊗ E) ((𝟙_ A ◁ δ T E E ≫ (α_ (𝟙_ A) (T.obj E) (T.obj E)).inv) ≫
        e ▷ T.obj E ≫ e) := rfl
    refine (hT μ[E]).trans ?_
    rw [h, he, tensorHom_def, Category.assoc, Category.assoc, ← leftUnitor_inv_naturality_assoc,
      leftUnitor_naturality, comp_whiskerRight, Category.assoc, Iso.hom_inv_id_assoc]
    congr 1
    monoidal
  · have h : η[E] = φ (𝟙_ P) (𝟙_ A ◁ Functor.OplaxMonoidal.η T ≫ (ρ_ (𝟙_ A)).hom) := rfl
    refine (hT η[E]).trans ?_
    rw [h, he, ← leftUnitor_inv_naturality_assoc, ← unitors_equal, Iso.inv_hom_id, Category.comp_id]

end Checks.InternalEnd
