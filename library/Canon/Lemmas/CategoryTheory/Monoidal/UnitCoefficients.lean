import Canon.Lemmas.CategoryTheory.Monoidal.ConvolutionKinds
import Canon.Lemmas.CategoryTheory.Monoidal.PushCoefficients

/-!
# Maps from the unit to pushforwards on the fibre

Let `D` have the convolution product of the objects over a commutative monoid object `U`.  The unit
of `D` is the pushforward of the unit along the unit of `U`.  This file computes the transposes of
the maps from the unit to a pushforward that are given by elements of a fibre.

## Main definitions

* `CategoryTheory.HasPush.unitArrow`: the universal arrow to the unit of `D`.

## Main results

* `CategoryTheory.HasPush.unitArrow_comp_coeff`: the transposes.
* `CategoryTheory.HasPush.exists_functional`: functionals on them.
-/

universe v₁ v₂ u₁ u₂

noncomputable section

namespace CategoryTheory

open MonoidalCategory CartesianMonoidalCategory GradedSystem ObjectProperty Functor.LaxMonoidal
  Functor.OplaxMonoidal

variable {S : Type u₁} [Category.{v₁} S] {𝒜 : S → Type u₂} [∀ A, Category.{v₂} (𝒜 A)]
  [∀ A, MonoidalCategory (𝒜 A)] [∀ A, SymmetricCategory (𝒜 A)] {F : TensorPullback 𝒜} {U E : S}
  {d : E ⟶ U} {c : 𝒜 E} [CartesianMonoidalCategory S] [MonObj U]

attribute [local instance] Hom.monoid Hom.commMonoid

/-- Maps from the unit to a represented system are given by arrows. -/
theorem GradedSystem.placedUnit_hom_comp_ofUnit {p : 𝟙_ S ⟶ E} (w : p ≫ d = 1)
    (u : 𝟙_ (𝒜 (𝟙_ S)) ⟶ (F.map p).obj c) :
    (placedUnit F U).hom ≫ ofUnit (Y := placed F d c) p w u = placedMap p w u := by
  refine hom_ext (fun {A} s => congrArg (· ≫ p) (toUnit_unique _ _)) fun {A} s => ?_
  obtain rfl : s = toUnit A := toUnit_unique _ _
  refine heq_of_eq ?_
  change η (F.map (toUnit A)) ≫ ε (F.map (toUnit A)) ≫ (F.map (toUnit A)).map u ≫
    (F.comp rfl).hom.app c = (F.map (toUnit A)).map u ≫ (F.comp rfl).hom.app c
  simp

variable [BraidedCategory S] [IsCommMonObj U] {D : Type*} [Category* D] {E' : D ⥤ 𝒜 U}
  [E'.IsEquivalence] [HasConvolution F U]

namespace HasPush

/-- Maps from the unit to a pushforward are maps of pushforwards. -/
theorem unitIso_hom_comp_coeff (h : HasPush F d c E') {p : 𝟙_ S ⟶ E} (w : p ≫ d = 1)
    (u : 𝟙_ (𝒜 (𝟙_ S)) ⟶ (F.map p).obj c) :
    letI := convolution F E'
    (unitIso F E').hom ≫ h.coeff w u = (unit F E').pushMap h p w u := by
  let := convolution F E'
  have e : (homMk (homMk (placedUnit F U).hom) : (unit F E').obj ⟶ 𝟙_ _) ≫
      mapOfUnit h.obj (j := p) w u = (unit F E').map h p w u :=
    ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _ (placedUnit_hom_comp_ofUnit w u))
  refine Eq.trans ?_ (congrArg (tensorReflection (E' ⋙ overBase F U)).map e)
  rw [Functor.map_comp]
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  exact Iso.inv_hom_id_assoc (convolutionUnitIso F E') _

variable (F E') in
/-- The universal arrow to the unit of `D`. -/
def unitArrow :
    letI := convolution F E'
    𝟙_ (𝒜 (𝟙_ S)) ⟶ (F.map 1).obj (E'.obj (𝟙_ D)) :=
  letI := convolution F E'
  (unit F E').arrow ≫ (F.map 1).map (E'.map (unitIso F E').hom)

theorem isUniversalArrowTo_unitArrow : (F.map 1).IsUniversalArrowTo (unitArrow F E') :=
  (Functor.IsUniversalArrowTo.postcomp_iff _ _).2 (unit F E').isUniversalArrowTo

/-- **Transposes of maps from the unit** to a pushforward. -/
theorem unitArrow_comp_coeff (h : HasPush F d c E') {p : 𝟙_ S ⟶ E} (w : p ≫ d = 1)
    (u : 𝟙_ (𝒜 (𝟙_ S)) ⟶ (F.map p).obj c) :
    letI := convolution F E'
    unitArrow F E' ≫ (F.map 1).map (E'.map (h.coeff w u)) =
      u ≫ (F.map p).map h.arrow ≫ (F.comp w).hom.app (E'.obj h.push) := by
  let := convolution F E'
  rw [← (unit F E').arrow_comp_pushMap h w u, ← unitIso_hom_comp_coeff, unitArrow, Category.assoc,
    ← Functor.map_comp, ← Functor.map_comp]

/-- **Functionals on the fibre** give functionals on the restriction of a pushforward. -/
theorem exists_functional (h : HasPush F d c E') {p : 𝟙_ S ⟶ E} (w : p ≫ d = 1)
    [IsIso ((F.map p).map h.arrow)] {M : 𝒜 (𝟙_ S)} (σ : (F.map p).obj c ⟶ M) :
    letI := convolution F E'
    ∃ ρ : (F.map 1).obj (E'.obj h.push) ⟶ M, ∀ u : 𝟙_ (𝒜 (𝟙_ S)) ⟶ (F.map p).obj c,
      unitArrow F E' ≫ (F.map 1).map (E'.map (h.coeff w u)) ≫ ρ = u ≫ σ := by
  let := convolution F E'
  refine ⟨(F.comp w).inv.app (E'.obj h.push) ≫ inv ((F.map p).map h.arrow) ≫ σ, fun u => ?_⟩
  rw [← Category.assoc, h.unitArrow_comp_coeff w u, Category.assoc, Category.assoc,
    Iso.hom_inv_id_app_assoc, IsIso.hom_inv_id_assoc]

end HasPush

end CategoryTheory

end
