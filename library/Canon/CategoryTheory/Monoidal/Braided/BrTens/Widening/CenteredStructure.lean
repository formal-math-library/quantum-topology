import Canon.CategoryTheory.Monoidal.Braided.BrTens
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.CategoryTheory.Presentable.StrongGenerator

noncomputable section

namespace CategoryTheory.BrTensWideningStructure

open MonoidalCategory MonoidalCategory.MonoidalLeftAction MonoidalCategory.MonoidalRightAction
  Functor.LaxMonoidal Functor.OplaxMonoidal Limits Pr Opposite

universe w v u u₁ v₁

section Vect

attribute [local instance] Cardinal.fact_isRegular_aleph0

/-- `Hom(ℚ, -)` is naturally isomorphic to the forgetful functor on rational vector spaces. -/
def coyonedaUnitIso :
    coyoneda.obj (op (ModuleCat.of ℚ ℚ)) ≅ forget (ModuleCat.{0} ℚ) :=
  NatIso.ofComponents
    (fun M => (ModuleCat.homLinearEquiv.trans (LinearMap.ringLmapEquivSelf ℚ ℚ M)).toEquiv.toIso)
    (by intros; rfl)

/-- The line `ℚ` is finitely presentable among rational vector spaces. -/
theorem isFinitelyPresentable_line : IsFinitelyPresentable.{0} (ModuleCat.of ℚ ℚ) := by
  rw [isFinitelyPresentable_iff_preservesFilteredColimitsOfSize]
  exact ⟨fun J _ _ => preservesColimitsOfShape_of_natIso coyonedaUnitIso.symm⟩

/-- The line `ℚ` separates rational vector spaces. -/
theorem isSeparating_line :
    (ObjectProperty.singleton (ModuleCat.of ℚ ℚ)).IsSeparating := by
  intro X Y f g hfg
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  have h1 : f.hom (LinearMap.toSpanSingleton ℚ X x 1) =
      g.hom (LinearMap.toSpanSingleton ℚ X x 1) :=
    congrArg (fun h : ModuleCat.of ℚ ℚ ⟶ Y => h.hom 1)
      (hfg _ ((ObjectProperty.singleton_iff _ _).2 rfl)
        (ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ X x)))
  rwa [LinearMap.toSpanSingleton_apply_one] at h1

/-- The line `ℚ` is a strong generator of rational vector spaces. -/
theorem isStrongGenerator_line :
    (ObjectProperty.singleton (ModuleCat.of ℚ ℚ)).IsStrongGenerator := by
  rw [ObjectProperty.isStrongGenerator_iff]
  refine ⟨isSeparating_line, fun X Y i _ hi => ?_⟩
  rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨(ModuleCat.mono_iff_injective i).1 inferInstance, fun y => ?_⟩
  obtain ⟨f, hf⟩ := hi _ ((ObjectProperty.singleton_iff _ _).2 rfl)
    (ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ Y y))
  refine ⟨f.hom 1, ?_⟩
  show i.hom (f.hom 1) = y
  exact (congrArg (fun g : ModuleCat.of ℚ ℚ ⟶ Y => g.hom 1) hf).trans
    (LinearMap.toSpanSingleton_apply_one ℚ Y y)

/-- Rational vector spaces form a locally presentable category. -/
theorem isLocallyPresentable_vect : IsLocallyPresentable.{0} (ModuleCat.{0} ℚ) where
  exists_cardinal :=
    ⟨_, Cardinal.fact_isRegular_aleph0,
      (IsCardinalLocallyPresentable.iff_exists_isStrongGenerator (ModuleCat.{0} ℚ)
        Cardinal.aleph0.{0}).2
        ⟨ObjectProperty.singleton (ModuleCat.of ℚ ℚ), inferInstance, isStrongGenerator_line,
          ObjectProperty.singleton_le_iff.2 isFinitelyPresentable_line⟩⟩

attribute [local instance] isLocallyPresentable_vect

/-- `Vect_ℚ`, the rational vector spaces, as an object of `Pr ℚ`. -/
abbrev vectRat : Pr.{0, 0, 1} ℚ := ⟨ModuleCat.{0} ℚ⟩

/-- `Vect_ℚ` with the tensor product of vector spaces is a tensor category in `Pr ℚ`. -/
theorem vectRat_isTensorCategory : IsTensorCategory ℚ vectRat where
  isBilinearCocontinuous_tensor :=
    ⟨fun _ => ⟨inferInstance, inferInstance, inferInstance⟩,
      fun Y => ⟨inferInstance, inferInstance,
        preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight Y)⟩⟩

end Vect

attribute [local instance] vectRat_isTensorCategory

section Regular

variable {k : Type w} [CommRing k] {X : Type u₁} [Category.{v₁} X] [MonoidalCategory X]
  (C : Pr.{w, v, u} k) [MonoidalCategory C] [IsTensorCategory k C]

/-- The regular `C`-`C`-bimodule: `C` acting on itself on both sides by the tensor product, with
the associator as middle associativity. -/
abbrev regularBimodule : BimoduleCategory C C C where
  isBilinearCocontinuous_leftAction := IsTensorCategory.isBilinearCocontinuous_tensor
  isBilinearCocontinuous_rightAction := IsTensorCategory.isBilinearCocontinuous_tensor
  middleAssoc := fun a m b => α_ a m b
  middleAssoc_naturality_left := by intros; simp
  middleAssoc_naturality_mid := by intros; simp
  middleAssoc_naturality_right := by intros; simp
  pentagon_left := by intros; simp
  pentagon_right := by intros; simp
  triangle_left := by intros; simp
  triangle_right := by intros; simp

attribute [local instance] regularBimodule

variable {C}

/-- The regular bimodule `C` is centered over any monoidal `F : X ⥤ Z(C)`, with
`η x m := (F x).β m`, the half-braiding of `F x`; no braiding of `X` is used. -/
def regularCentering (F : X ⥤ Center C) [F.Monoidal] : CenteredStructure F F C where
  η x c := (F.obj x).2.β c
  naturality_left f m := (F.map f).comm m
  naturality_right x _ _ g := (F.obj x).2.naturality g
  action_left x c m := (F.obj x).2.monoidal c m
  action_right x m d := (F.obj x).2.monoidal m d
  tensor x y c := by
    change ((F.obj (x ⊗ y)).2.β c).hom = (δ F x y).f ▷ c ≫
      (α_ (F.obj x).1 (F.obj y).1 c).hom ≫
      (F.obj x).1 ◁ ((F.obj y).2.β c).hom ≫
      (α_ (F.obj x).1 c (F.obj y).1).inv ≫
      ((F.obj x).2.β c).hom ▷ (F.obj y).1 ≫
      (α_ c (F.obj x).1 (F.obj y).1).hom ≫ c ◁ (μ F x y).f
    have h1 := (δ F x y).comm c
    have h2 : (δ F x y).f ≫ (μ F x y).f = 𝟙 _ := by
      rw [← Center.comp_f, Functor.Monoidal.δ_μ, Center.id_f]
    calc ((F.obj (x ⊗ y)).2.β c).hom
        = ((F.obj (x ⊗ y)).2.β c).hom ≫ c ◁ (δ F x y).f ≫ c ◁ (μ F x y).f := by
          rw [← whiskerLeft_comp, h2, whiskerLeft_id, Category.comp_id]
      _ = (δ F x y).f ▷ c ≫ ((F.obj x ⊗ F.obj y).2.β c).hom ≫ c ◁ (μ F x y).f := by
          rw [← reassoc_of% h1]
      _ = _ := by simp [Center.tensor_β]

end Regular

/-- The index category `X`: pairs of a word in two letters (an object of the discrete monoidal
category on the free monoid) and a rational vector space, with the product monoidal structure. -/
abbrev Idx : Type 1 := Discrete (FreeMonoid (Fin 2)) × ModuleCat.{0} ℚ

/-- The second projection `X ⥤ Vect_ℚ` is monoidal, with identity structure isomorphisms. -/
instance sndMonoidal : (Prod.snd (Discrete (FreeMonoid (Fin 2))) (ModuleCat.{0} ℚ)).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _ }

/-- The functor `X ⥤ Z(Vect_ℚ)`: forget the word, then `V ↦ (V, β_{V,-})`. It is monoidal and
not constant. -/
abbrev idxFunctor : Idx ⥤ Center vectRat :=
  Prod.snd (Discrete (FreeMonoid (Fin 2))) (ModuleCat.{0} ℚ) ⋙ Center.ofBraided vectRat

attribute [local instance] regularBimodule

/-- The witness: the regular bimodule `Vect_ℚ`, centered over `idxFunctor` on both sides by the
half-braidings, a centered structure indexed by `X`, which admits no braiding.

See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories, Conventions, p. 40.
Catalogue: qt-not-a-b-centered-structure-a-b-centered-bimodule-abbreviation. -/
def probeCentering : CenteredStructure idxFunctor idxFunctor vectRat :=
  regularCentering idxFunctor

/-- The centering of `probeCentering` at `(w, V)` and `m` is the symmetry `V ⊗ m ≅ m ⊗ V` of
`Vect_ℚ`, whatever the word `w`. -/
theorem probeCentering_η (w : FreeMonoid (Fin 2)) (V m : ModuleCat.{0} ℚ) :
    probeCentering.η (⟨w⟩, V) m = β_ V m :=
  rfl

/-- In the first factor of the index category the two letters do not commute: `a ⊗ b` and `b ⊗ a`
are distinct
objects of the discrete monoidal category on the free monoid. -/
theorem letters_tensor_ne :
    (⟨FreeMonoid.of 0⟩ ⊗ ⟨FreeMonoid.of 1⟩ : Discrete (FreeMonoid (Fin 2))) ≠
      ⟨FreeMonoid.of 1⟩ ⊗ ⟨FreeMonoid.of 0⟩ := by
  intro h
  have h1 := congrArg (fun x : Discrete (FreeMonoid (Fin 2)) => FreeMonoid.toList x.as) h
  simp at h1

/-- The assumption that the source makes and the declaration drops, negated at the witness: the
index category `X` of `probeCentering` carries no braiding at all (a braiding would give a
morphism `a ⊗ b ⟶ b ⊗ a` in the discrete first factor). So `X` is not `A × B` for braided `A`,
`B`, nor any braided category.

See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories, Conventions, p. 40.
Catalogue: qt-not-a-b-centered-structure-a-b-centered-bimodule-abbreviation. -/
theorem isEmpty_braided_idx : IsEmpty (BraidedCategory Idx) := by
  refine ⟨fun b => letters_tensor_ne ?_⟩
  let x : Idx := (⟨FreeMonoid.of 0⟩, 𝟙_ (ModuleCat.{0} ℚ))
  let y : Idx := (⟨FreeMonoid.of 1⟩, 𝟙_ (ModuleCat.{0} ℚ))
  exact Discrete.ext (Discrete.eq_of_hom (@BraidedCategory.braiding _ _ _ b x y).hom.1)

/-- The same construction at a braided index: at `X = Vect_ℚ`, a braided category, and the functor
`Center.ofBraided : Vect_ℚ ⥤ Z(Vect_ℚ)`, it centers the regular bimodule `Vect_ℚ`
by the braiding of `Vect_ℚ`;
that this is a case of the source is not shown here. -/
def printedCentering :
    CenteredStructure (Center.ofBraided vectRat) (Center.ofBraided vectRat) vectRat :=
  regularCentering (Center.ofBraided vectRat)

end CategoryTheory.BrTensWideningStructure
