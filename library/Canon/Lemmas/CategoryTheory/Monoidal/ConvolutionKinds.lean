import Canon.Lemmas.CategoryTheory.Monoidal.ConvolutionPush

/-!
# Convolution products of pushforwards of a kind

The unit of the convolution product is the pushforward of the unit.  So the pushforwards of objects
of a kind that contains the unit and is closed under exterior products are closed under convolution.

## Main definitions and results

* `CategoryTheory.HasPush.isUniversalArrowTo`: pushforwards have universal arrows.
* `CategoryTheory.HasPush.unitIso`: the unit as a pushforward.
* `CategoryTheory.pushesOf P`: the pushforwards of objects of a kind.
* `CategoryTheory.isMonoidal_pushesOf`: they are closed under convolution.
-/

universe v₁ v₂ u₁ u₂

noncomputable section

namespace CategoryTheory

open MonoidalCategory CartesianMonoidalCategory GradedSystem ObjectProperty

variable {S : Type u₁} [Category.{v₁} S] {𝒜 : S → Type u₂} [∀ A, Category.{v₂} (𝒜 A)]
  [∀ A, MonoidalCategory (𝒜 A)] [∀ A, SymmetricCategory (𝒜 A)] {F : TensorPullback 𝒜} {U E : S}
  {d : E ⟶ U} {c : 𝒜 E}

attribute [local instance] Hom.monoid Hom.commMonoid

variable [CartesianMonoidalCategory S] [MonObj U]

variable (F U) in
/-- The unit as an object with a degree. -/
def GradedSystem.placedUnit : placed F (1 : 𝟙_ S ⟶ U) (𝟙_ (𝒜 (𝟙_ S))) ≅
    𝟙_ (GradedSystem.{v₁} F U) :=
  ofIsUniversal (isUniversal_unit (F := F) (U := U))

variable [BraidedCategory S] [IsCommMonObj U] {D : Type*} [Category* D] {E' : D ⥤ 𝒜 U}
  [E'.IsEquivalence] [HasConvolution F U]

namespace HasPush

omit [BraidedCategory S] [IsCommMonObj U] [HasConvolution F U] in
/-- **Pushforwards have universal arrows.** -/
theorem isUniversalArrowTo (h : HasPush F d c E') :
    (F.map d).IsUniversalArrowTo h.arrow := fun W => by
  let i := E'.objObjPreimageIso W
  let e : (h.push ⟶ E'.objPreimage W) ≃ (E'.obj h.push ⟶ W) :=
    (Functor.FullyFaithful.ofFullyFaithful E').homEquiv.trans i.homToEquiv
  have he : (fun φ => h.arrow ≫ (F.map d).map φ) ∘ e =
      ((F.map d).mapIso i).homToEquiv ∘ h.pushEquiv (E'.objPreimage W) := funext fun f => by
    refine (congrArg (_ ≫ ·) ((F.map d).map_comp _ i.hom)).trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ (F.map d).map i.hom) ?_))
    exact (h.pushEquiv_apply f).symm
  refine (Function.Bijective.of_comp_iff _ e.bijective).1 ?_
  rw [he]
  exact ((F.map d).mapIso i).homToEquiv.bijective.comp (h.pushEquiv _).bijective

variable (F E')

/-- The unit has a pushforward. -/
theorem unit : HasPush F (1 : 𝟙_ S ⟶ U) (𝟙_ (𝒜 (𝟙_ S))) E' :=
  (tensorReflected _).prop_of_iso (isoMk _ (placedUnit F U)).symm (tensorReflected _).prop_unit

/-- **The unit of the convolution product** is the pushforward of the unit. -/
def unitIso :
    letI := convolution F E'
    (unit F E').push ≅ 𝟙_ D :=
  (tensorReflection _).mapIso (X := (unit F E').obj) (Y := 𝟙_ _)
    (ObjectProperty.isoMk _ (ObjectProperty.isoMk _ (placedUnit F U))) ≪≫
      (convolutionUnitIso F E').symm

end HasPush

variable (F E') in
/-- The pushforwards of objects of a kind. -/
def pushesOf (P : ∀ E, ObjectProperty (𝒜 E)) : ObjectProperty D :=
  fun N => ∃ (E : S) (d : E ⟶ U) (c : 𝒜 E) (h : HasPush F d c E'), P E c ∧ Nonempty (h.push ≅ N)

/-- **The pushforwards of a kind are closed under convolution** if the kind is closed under exterior
products. -/
theorem isMonoidal_pushesOf {P : ∀ E, ObjectProperty (𝒜 E)} (h₁ : P (𝟙_ S) (𝟙_ _))
    (h : ∀ {E E₁ : S} {c : 𝒜 E} {c₁ : 𝒜 E₁}, P E c → P E₁ c₁ →
      P (E ⊗ E₁) ((F.map (fst E E₁)).obj c ⊗ (F.map (snd E E₁)).obj c₁)) :
    letI := convolution F E'
    (pushesOf F E' P).IsMonoidal := by
  let := convolution F E'
  exact
    { prop_unit := ⟨_, _, _, HasPush.unit F E', h₁, ⟨HasPush.unitIso F E'⟩⟩
      prop_tensor := by
        rintro N N₁ ⟨E, d, c, h₂, hc, ⟨i⟩⟩ ⟨E₁, d₁, c₁, h₃, hc₁, ⟨i₁⟩⟩
        exact ⟨_, _, _, h₂.tensor h₃, h hc hc₁, ⟨h₂.tensorIso h₃ ≪≫ (i ⊗ᵢ i₁)⟩⟩ }

end CategoryTheory

end
