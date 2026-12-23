import Canon.FurtherTheory.MonoidalBimodule.Sanity
import Canon.Lemmas.ComparisonTheorems.MonoidalBimodule.BraidedProduct
import Canon.Lemmas.ComparisonTheorems.MonoidalBimodule.CentreExact
import Canon.Lemmas.ComparisonTheorems.MonoidalBimodule.Restriction
import Canon.Lemmas.TensorCat.VecG.CharacterLineator
import Canon.FurtherNotions.MonoidalBimodule.Restriction

/-!
# Tests for the restriction of monoidal bimodule structures to the two factors
-/

noncomputable section

namespace ComparisonTheorems.MonoidalBimodule.RestrictionSanity

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal TensorCat
open FurtherTheory MonoidalRightModuleSanity MonoidalBimoduleSanity

universe w v u

variable {k : Type w} [Field k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C]
  {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] {M : LinearMonoidalCat.{w, v, u} k}

section Pairs

/-- A monoidal endomorphism of a monoidal functor is the identity at the unit object. -/
theorem app_unit_of_isMonoidal {A B : Type*} [Category A] [MonoidalCategory A] [Category B]
    [MonoidalCategory B] {F : A ⥤ B} [F.Monoidal] {α : F ⟶ F} (h : NatTrans.IsMonoidal α) :
    α.app (𝟙_ A) = 𝟙 _ :=
  (cancel_epi (ε F)).1 (h.unit.trans (Category.comp_id _).symm)

/-- Property. An arrow from a pair to itself is the identity at the unit objects. -/
theorem app_unit (p : BimodulePair k C D M) (f : p ⟶ p) :
    f.1.1.hom.app (𝟙_ C) = 𝟙 _ ∧ f.2.1.hom.app (𝟙_ D) = 𝟙 _ :=
  ⟨app_unit_of_isMonoidal f.1.2, app_unit_of_isMonoidal f.2.2⟩

end Pairs

section Restriction

attribute [local instance] PrTensor.sectLMonoidal PrTensor.sectRMonoidal

variable {E : Type u} [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [BraidedCategory E] [IsFiniteMonoidal k C] [IsFiniteMonoidal k D] {K : C × D ⥤ E} [K.Monoidal]
  {hK : IsDeligneTensorProduct k (Functor.curry.obj K)}
  {bK : letI := reverseBraiding C; IsProdBraided K} {hE : IsRightExactBilinear k (curriedTensor E)}
  [IsFiniteMonoidal k M] (φ : BimoduleStructure hK bK hE M)

/-- Value. A bimodule structure `φ` restricts to `a ↦ φ (a ⊠ 𝟙)` and `b ↦ φ (𝟙 ⊠ b)`. -/
theorem restriction_obj (a : C) (b : D) :
    ((restriction hK bK hE M).obj φ).leftFunctor.obj a = φ.functor.obj (K.obj (a, 𝟙_ D)) ∧
      ((restriction hK bK hE M).obj φ).right.functor.obj b = φ.functor.obj (K.obj (𝟙_ C, b)) :=
  ⟨rfl, rfl⟩

/-- Value. The tensorator of the restriction to `D` is induced by the unit isomorphism of `C`. -/
theorem μ_restriction_right (b b' : D) :
    μ ((restriction hK bK hE M).obj φ).right.functor b b' =
      μ φ.functor (K.obj (𝟙_ C, b)) (K.obj (𝟙_ C, b')) ≫ φ.functor.map
        (μ K (𝟙_ C, b) (𝟙_ C, b') ≫ K.map (Prod.mkHom (λ_ (𝟙_ C)).hom (𝟙 (b ⊗ b')))) :=
  ((congrArg (_ ≫ ·) (φ.functor.map_comp _ _)).trans (Category.assoc _ _ _).symm).symm

/-- Value. Restriction sends an arrow to its components at the objects `a ⊠ 𝟙` and `𝟙 ⊠ b`. -/
theorem restriction_map {φ ψ : BimoduleStructure hK bK hE M} (f : φ ⟶ ψ) (a : C) (b : D) :
    ((restriction hK bK hE M).map f).1.1.hom.app a = f.1.hom.app (K.obj (a, 𝟙_ D)) ∧
      ((restriction hK bK hE M).map f).2.1.hom.app b = f.1.hom.app (K.obj (𝟙_ C, b)) :=
  ⟨rfl, rfl⟩

/-- Property. A bimodule structure `φ` is recovered from its restrictions `T` and `S` on pairs:
`φ (a ⊠ b) ≅ T a ⊗ S b`. -/
theorem exists_iso_pairFunctor :
    ∃ e : pairFunctor ((restriction hK bK hE M).obj φ).left ≅ K ⋙ φ.functor,
      NatTrans.IsMonoidal e.hom :=
  ⟨PrTensorLemmas.prodSectIso (K ⋙ φ.functor),
    @PrTensorLemmas.isMonoidal_prodSectIso C _ _ (reverseBraiding C) D _ _ _ _ _ _ _
      (K ⋙ φ.functor) _ _ _ rfl (fun _ _ => rfl) rfl (fun _ _ => rfl)
      (isProdBraided_comp bK φ.functor)⟩

/-- Property. Every pair is the restriction of a bimodule structure. -/
theorem exists_restriction_iso (hK : IsDeligneTensorProduct k (Functor.curry.obj K))
    (bK : letI := reverseBraiding C; IsProdBraided K)
    (hE : IsRightExactBilinear k (curriedTensor E)) (p : BimodulePair k C D M) :
    ∃ φ : BimoduleStructure hK bK hE M, Nonempty ((restriction hK bK hE M).obj φ ≅ p) := by
  have hM : IsFiniteMonoidal k M := inferInstance
  have h (A : Type u) [Category.{v} A] [Preadditive A] [Linear k A] (F : A ⥤ DrinfeldCenter M) :=
    isRightExactLinear_comp_forget_iff hM.abelian hM.tensor_bilinear F
  obtain ⟨⟨S, S₁, S₂, S₃, S₄⟩, ⟨⟨T, T₁, T₂, T₃, T₄⟩, hc⟩⟩ := p
  let _ : S.Braided := { braided := S₄ }
  obtain ⟨Φ, _, i, hΦ, hi⟩ :=
    let _ := reverseBraiding C
    let _ : T.Braided := { braided := T₄ }
    exists_braided_extension hK bK hE hM.abelian hM.tensor_bilinear ((h C T).2 ⟨T₁, T₂, T₃⟩)
      ((h D S).2 ⟨S₁, S₂, S₃⟩) fun a b => (hc a b).symm
  obtain ⟨h₁, h₂, h₃⟩ := (h E Φ).1 hΦ
  obtain ⟨⟨t, ht⟩, s, hs⟩ := exists_section_isos i hi
  exact ⟨⟨Φ, h₁, h₂, h₃⟩, ⟨(Groupoid.isoEquivHom _ _).symm (⟨t, ht⟩, ⟨s, hs⟩)⟩⟩

/-- The functor of a bimodule structure is right exact and linear as a functor to `M`. -/
theorem isRightExactLinear_comp_forget :
    IsRightExactLinear k (φ.functor ⋙ DrinfeldCenter.forget M) := by
  have hM : IsFiniteMonoidal k M := inferInstance
  exact (isRightExactLinear_comp_forget_iff hM.abelian hM.tensor_bilinear φ.functor).2
    ⟨φ.additive, φ.linear, φ.preservesFiniteColimits⟩

/-- Property. An arrow between restrictions comes from exactly one arrow of bimodule structures. -/
theorem existsUnique_map_eq (φ ψ : BimoduleStructure hK bK hE M)
    (f : (restriction hK bK hE M).obj φ ⟶ (restriction hK bK hE M).obj ψ) :
    ∃! g : φ ⟶ ψ, (restriction hK bK hE M).map g = f := by
  have hM : IsFiniteMonoidal k M := inferInstance
  obtain ⟨α, ⟨hα, h₁, h₂⟩, hu⟩ := @existsUnique_iso_of_restrictions k _ C _ _ _ D _ _ _ E _ _ _ _ M
    _ _ _ _ _ (reverseBraiding C) _ _ _ K _ hK bK hE hM.abelian hM.tensor_bilinear φ.functor
    ψ.functor _ _ (isRightExactLinear_comp_forget φ) (isRightExactLinear_comp_forget ψ)
    f.1.1 f.1.2 f.2.1 f.2.2
  refine ⟨⟨α, hα⟩, Prod.ext (Subtype.ext (Iso.ext (NatTrans.ext (funext h₁))))
    (Subtype.ext (Iso.ext (NatTrans.ext (funext h₂)))), ?_⟩
  rintro g rfl
  exact Subtype.ext (hu g.1 ⟨g.2, fun _ => rfl, fun _ => rfl⟩)

end Restriction

section Semion

open VecG groupCohomology

/-- The semion category acts on itself from the right by its braiding and from the left by the
inverse braiding. -/
def semionPair : BimodulePair ℂ semions.carrier semions.carrier semions :=
  haveI := preservesFiniteColimits_semionCat
  ⟨semionModule, braidedBimodule semions⟩

/-- The sign character of `ℤ/2`. -/
def sign : Multiplicative (ZMod 2) →* ℂˣ where
  toFun g := if g = genTwo then -1 else 1
  map_one' := if_neg (by decide)
  map_mul' g h := by
    have key : ∀ g h : Multiplicative (ZMod 2), (g * h = genTwo) ↔ ¬ (g = genTwo ↔ h = genTwo) := by
      decide
    by_cases hg : g = genTwo <;> by_cases hh : h = genTwo <;> simp [key, hg, hh]

/-- A character of the group gives a monoidal automorphism of every monoidal functor on graded
vector spaces. -/
theorem isMonoidal_character {G : Type} [Group G] {ω : mulCocycles₃ G ℂˣ} {B : Type*} [Category B]
    [MonoidalCategory B] (χ : G →* ℂˣ) (F : VecG ℂ ω ⥤ B) [F.Monoidal] :
    NatTrans.IsMonoidal (show F ⟶ F from Functor.whiskerRight (characterIso ω χ).hom F) where
  unit := by
    change ε F ≫ F.map ((characterIso ω χ).hom.app (𝟙_ _)) = ε F
    rw [characterIso_hom_app_unit, F.map_id, Category.comp_id]
  tensor X Y := by
    change μ F X Y ≫ F.map ((characterIso ω χ).hom.app (X ⊗ Y)) =
      (F.map ((characterIso ω χ).hom.app X) ⊗ₘ F.map ((characterIso ω χ).hom.app Y)) ≫ μ F X Y
    rw [characterIso_hom_app_tensor]
    exact (μ_natural F _ _).symm

/-- The sign of the degree is `-1` on the odd line. -/
theorem characterIso_sign_oddLine (i j : PUnit) :
    mat ((characterIso (mulAbelianCocycles₃.toCocycle semion) sign).hom.app oddLine) i j =
      mat (-𝟙 oddLine) i j := by
  rw [mat_neg_apply, mat_id_apply_self, characterIso_hom_app, mat_mono_apply]
  simp [sign]

/-- Example. The sign of the degree is an arrow from the semion pair to itself that changes the
first functor and not the second. -/
theorem exists_sign_arrow : ∃ f : semionPair ⟶ semionPair,
    f.1.1.hom.app oddLine = -𝟙 _ ∧ f.2.1 = Iso.refl _ :=
  let _ : semionPair.leftFunctor.Monoidal := semionPair.left.instMonoidal
  ⟨(⟨Functor.isoWhiskerRight (characterIso _ sign) semionPair.leftFunctor,
    isMonoidal_character sign semionPair.leftFunctor⟩, (𝟙 semionPair : semionPair ⟶ semionPair).2),
    DrinfeldCenter.hom_ext (hom_ext characterIso_sign_oddLine), rfl⟩

/-- The semion category is a finite monoidal category. -/
theorem isFiniteMonoidal_semions : IsFiniteMonoidal ℂ semions.carrier where
  toIsFiniteAbelian := inferInstance
  tensor_bilinear :=
    isRightExactBilinear_curriedTensor_of_rigid ℂ _ (IsMultitensor.rigid ℂ)

attribute [local instance] isFiniteMonoidal_semions

/-- Example. The semion category is a monoidal bimodule over itself, in the form of a functor on the
Deligne product, and this bimodule restricts to the semion pair. -/
theorem exists_restriction_iso_semionPair :
    ∃ (E : Type 1) (_ : Category.{0} E) (_ : Preadditive E) (_ : Linear ℂ E)
      (_ : MonoidalCategory E) (_ : BraidedCategory E) (K : semions.carrier × semions.carrier ⥤ E)
      (_ : K.Monoidal) (hK : IsDeligneTensorProduct ℂ (Functor.curry.obj K))
      (bK : @IsProdBraided _ _ _ (reverseBraiding semions.carrier) _ _ _ _ _ _ _ _ K _)
      (hE : IsRightExactBilinear ℂ (curriedTensor E)) (φ : BimoduleStructure hK bK hE semions),
      Nonempty ((restriction hK bK hE semions).obj φ ≅ semionPair) := by
  have hS := isFiniteMonoidal_semions.tensor_bilinear
  obtain ⟨E, _, _, _, _, _, K, _, -, hE, hK, bK⟩ := @exists_braidedProduct ℂ _ semions.carrier
    _ _ _ _ _ (reverseBraiding semions.carrier) semions.carrier _ _ _ _ _ _ hS hS
  exact ⟨E, _, _, _, _, _, K, _, hK, bK, hE, exists_restriction_iso hK bK hE semionPair⟩

end Semion

end ComparisonTheorems.MonoidalBimodule.RestrictionSanity

end
