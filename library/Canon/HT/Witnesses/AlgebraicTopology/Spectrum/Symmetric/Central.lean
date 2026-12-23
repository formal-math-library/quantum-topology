import Canon.AlgebraicTopology.Spectrum.Symmetric.Central
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Field.Rat
import Mathlib.CategoryTheory.Monoidal.Internal.Module
import Mathlib.RingTheory.Flat.Basic

open CategoryTheory Limits MonoidalCategory SymmetricSpectrum

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.Spectrum.Symmetric.Central

/-- `ℚ`-vector spaces. -/
abbrev Vect : Type 1 := ModuleCat.{0} ℚ

/-- `ker f × coker f`, the fibre and the cone of `f`. -/
def tri {X Y : Vect} (f : X ⟶ Y) : Vect :=
  ModuleCat.of ℚ (LinearMap.ker f.hom × (Y ⧸ LinearMap.range f.hom))

/-- The projection `ker f × coker f → X`. -/
def triProj {X Y : Vect} (f : X ⟶ Y) : tri f ⟶ X :=
  ModuleCat.ofHom ((LinearMap.ker f.hom).subtype.comp (LinearMap.fst ℚ _ _))

/-- The inclusion `Y → coker f → ker f × coker f`. -/
def triIncl {X Y : Vect} (f : X ⟶ Y) : Y ⟶ tri f :=
  ModuleCat.ofHom ((LinearMap.inr ℚ _ _).comp (LinearMap.range f.hom).mkQ)

/-- The naive groups: the underlying abelian group. -/
abbrev und : Vect ⥤ AddCommGrpCat.{0} := forget₂ (ModuleCat.{0} ℚ) AddCommGrpCat.{0}

/-- Elementwise criterion for exactness of `A → B → D` in `AddCommGrpCat`. -/
theorem exact_mk₂ {A B D : AddCommGrpCat.{0}} (a : A ⟶ B) (b : B ⟶ D) (w : ∀ x, b (a x) = 0)
    (h : ∀ y, b y = 0 → ∃ x, a x = y) : (ComposableArrows.mk₂ a b).Exact :=
  ComposableArrows.exact₂_mk _ (AddCommGrpCat.ext w) ((ShortComplex.ab_exact_iff _).2 h)

/-- Four arrows are exact when each consecutive pair is. -/
theorem exact_mk₄ {A₀ A₁ A₂ A₃ A₄ : AddCommGrpCat.{0}} (a : A₀ ⟶ A₁) (b : A₁ ⟶ A₂) (c : A₂ ⟶ A₃)
    (d : A₃ ⟶ A₄) (h₁ : (ComposableArrows.mk₂ a b).Exact) (h₂ : (ComposableArrows.mk₂ b c).Exact)
    (h₃ : (ComposableArrows.mk₂ c d).Exact) : (ComposableArrows.mk₄ a b c d).Exact :=
  ComposableArrows.exact_of_δ₀ h₁ (ComposableArrows.exact_of_δ₀ h₂ h₃)

/-- `ker f × coker f → X → Y` is exact. -/
theorem exact_triProj {X Y : Vect} (f : X ⟶ Y) :
    (ComposableArrows.mk₂ (und.map (triProj f)) (und.map f)).Exact :=
  exact_mk₂ _ _ (fun x => x.1.2)
    (fun y hy => ⟨(⟨y, LinearMap.mem_ker.2 hy⟩, 0), rfl⟩)

/-- `X → Y → ker f × coker f` is exact. -/
theorem exact_triIncl {X Y : Vect} (f : X ⟶ Y) :
    (ComposableArrows.mk₂ (und.map f) (und.map (triIncl f))).Exact :=
  exact_mk₂ _ _ (fun x => Prod.ext rfl ((Submodule.Quotient.mk_eq_zero _).2 ⟨x, rfl⟩))
    (fun _ hy => (Submodule.Quotient.mk_eq_zero _).1 (congrArg Prod.snd hy))

/-- `Y → ker f × coker f → X` is exact. -/
theorem exact_triIncl_triProj {X Y : Vect} (f : X ⟶ Y) :
    (ComposableArrows.mk₂ (und.map (triIncl f)) (und.map (triProj f))).Exact :=
  exact_mk₂ _ _ (fun _ => rfl) (fun z hz => by
    obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ z.2
    exact ⟨y, Prod.ext (Subtype.ext hz.symm) hy⟩)

/-- The map `coker f → coker g` induced by a commutative square `f ⟶ g`. -/
def cokMap {f g : Arrow Vect} (φ : f ⟶ g) :
    (f.right ⧸ LinearMap.range f.hom.hom) →ₗ[ℚ] (g.right ⧸ LinearMap.range g.hom.hom) :=
  (LinearMap.range f.hom.hom).mapQ _ φ.right.hom fun _ ⟨x, hx⟩ =>
    ⟨φ.left x, by
      rw [← hx, ← ConcreteCategory.comp_apply, Arrow.w, ConcreteCategory.comp_apply]⟩

/-- The map `ker f × coker f → ker g × coker g` induced by a commutative square `f ⟶ g`. -/
def triMap {f g : Arrow Vect} (φ : f ⟶ g) : tri f.hom ⟶ tri g.hom :=
  ModuleCat.ofHom (LinearMap.prodMap
    ((φ.left.hom.comp (LinearMap.ker f.hom.hom).subtype).codRestrict (LinearMap.ker g.hom.hom)
      fun x => by
        change g.hom (φ.left x.1) = 0
        rw [← ConcreteCategory.comp_apply, Arrow.w, ConcreteCategory.comp_apply, x.2, map_zero])
    (cokMap φ))

/-- `ker f × coker f` as a functor on arrows. -/
def triFunctor : Arrow Vect ⥤ Vect where
  obj f := tri f.hom
  map φ := triMap φ
  map_id _ := ModuleCat.hom_ext (LinearMap.ext fun ⟨_, y⟩ => by
    induction y using Submodule.Quotient.induction_on
    rfl)
  map_comp _ _ := ModuleCat.hom_ext (LinearMap.ext fun ⟨_, y⟩ => by
    induction y using Submodule.Quotient.induction_on
    rfl)

/-- The inclusion `Y → ker f × coker f`, natural in `f`. -/
def triInclTrans : Arrow.rightFunc ⟶ triFunctor where
  app f := triIncl f.hom
  naturality _ _ _ := ModuleCat.hom_ext (LinearMap.ext fun _ =>
    Prod.ext (Subtype.ext (map_zero _).symm) rfl)

/-- The projection `ker f × coker f → X`, natural in `f`. -/
def triProjTrans : triFunctor ⟶ Arrow.leftFunc where
  app f := triProj f.hom
  naturality _ _ _ := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

/-- `id × (−id)` on `ker f × coker f`: the comparison `F(f) → Ω C(f)`. -/
def negCoker (f : Arrow Vect) : tri f.hom ⟶ tri f.hom :=
  ModuleCat.ofHom (LinearMap.prodMap LinearMap.id (-LinearMap.id))

/-- `negCoker` is an involution. -/
theorem negCoker_negCoker (f : Arrow Vect) : negCoker f ≫ negCoker f = 𝟙 _ :=
  ModuleCat.hom_ext (LinearMap.ext fun _ => Prod.ext rfl (neg_neg _))

/-- `negCoker` as a natural transformation `F(f) → Ω C(f)` (with `Ω = 𝟭`). -/
def negCokerTrans : triFunctor ⟶ triFunctor ⋙ 𝟭 _ where
  app := negCoker
  naturality _ _ φ := ModuleCat.hom_ext (LinearMap.ext fun p => Prod.ext rfl
    (show -cokMap φ p.2 = cokMap φ (-p.2) from (map_neg _ _).symm))

/-- The algebraic setting on `ℚ`-vector spaces (see the module doc). -/
def algSetting : HomotopySetting.{0} Vect where
  naive _ := und
  stableEquivalence := MorphismProperty.isomorphisms _
  IsOmegaSpectrum _ := True
  hasTwoOutOfThreeProperty := inferInstance
  stableEquivalence_of_isIso_naive f h :=
    (have := h 0; isIso_of_reflects_iso f und : IsIso f)
  Q := 𝟭 _
  η := 𝟙 _
  isOmegaSpectrum_Q _ := trivial
  stableEquivalence_η X := (inferInstance : IsIso (𝟙 X))
  stableEquivalence_Q _ hf := hf
  isIso_naive _ _ _ f hf _ _ := (have : IsIso f := hf; inferInstance : IsIso (und.map f))
  susp := 𝟭 _
  loop := 𝟭 _
  adj := Adjunction.id
  stableEquivalence_susp _ hf := hf
  stableEquivalence_loop _ hf := hf
  stableEquivalence_unit X := (inferInstance : IsIso (𝟙 X))
  isOmegaSpectrum_loop _ := trivial
  naiveSusp _ := 𝟙 _
  naiveLoop _ := Iso.refl _
  naiveSusp_comp_naiveLoop_inv_app _ X := by
    change 𝟙 _ ≫ 𝟙 _ = und.map (𝟙 X)
    rw [CategoryTheory.Functor.map_id, Category.id_comp]
  free _ _ := ModuleCat.of ℚ ℚ
  freeClass _ _ _ f := f.hom (1 : ℚ)
  freeClass_comp _ _ _ _ _ _ := rfl
  freeClass_surjective _ _ X _ x :=
    ⟨ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ X x), one_smul ℚ (show X from x)⟩
  sphere := ModuleCat.of ℚ ℚ
  sphereIso := Iso.refl _
  fiber := triFunctor
  fiberIncl := triInclTrans
  fiberProj := triProjTrans
  exact_naive_fiber _ _ _ f := exact_mk₄ _ _ _ _ (exact_triProj f) (exact_triIncl f)
    (exact_triIncl_triProj f)
  stableEquivalence_fiber_map φ hl hr := by
    have : IsIso φ.left := hl
    have : IsIso φ.right := hr
    have := Arrow.isIso_of_isIso_left_of_isIso_right φ
    exact (inferInstance : IsIso (triFunctor.map φ))
  isOmegaSpectrum_fiber _ _ := trivial
  cone := triFunctor
  coneIncl := triInclTrans
  coneProj := triProjTrans
  exact_naive_cone _ _ _ f := exact_mk₄ _ _ _ _ (exact_triIncl f) (exact_triIncl_triProj f)
    (exact_triProj f)
  stableEquivalence_cone_map φ hl hr := by
    have : IsIso φ.left := hl
    have : IsIso φ.right := hr
    have := Arrow.isIso_of_isIso_left_of_isIso_right φ
    exact (inferInstance : IsIso (triFunctor.map φ))
  fiberToLoopCone := negCokerTrans
  stableEquivalence_fiberToLoopCone f :=
    (⟨negCoker f, negCoker_negCoker f, negCoker_negCoker f⟩ : IsIso (negCoker f))
  map_fiberIncl_comp_fiberToLoopCone _ _ :=
    AddCommGrpCat.ext fun _ => Prod.ext (Subtype.ext neg_zero.symm) rfl
  map_fiberToLoopCone_comp_loop_map_coneProj _ _ := AddCommGrpCat.ext fun _ => rfl

/-- The ring `R = ℚ[X]` as a `ℚ`-module. -/
abbrev polyRing : Vect := ModuleCat.of ℚ (AlgCat.of ℚ (Polynomial ℚ))

/-- `ℚ[X]` is a monoid object of `(ModuleCat ℚ, ⊗)`. -/
instance : MonObj polyRing := ModuleCat.MonModuleEquivalenceAlgebra.inverseObj _

/-- Flatness in the algebraic model: flat as a `ℚ`-module. -/
def IsFlatQ (M : Vect) : Prop := Module.Flat ℚ M

/-- The unit `𝕊 = ℚ` is flat. -/
theorem isFlatZ_unit : IsFlatQ (𝟙_ Vect) := Module.Flat.self

/-- The map `g : 𝕊 → ℚ[X]`, `1 ↦ X`. -/
def gX : 𝟙_ Vect ⟶ polyRing := ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ _ Polynomial.X)

/-- Model (Schwede, Symmetric spectra, Remark 6.40): the flat replacement `(𝕊, id, g)` of the unit
in the algebraic setting on `ℚ`-vector spaces, `𝕊 = ℚ` flat, carrying `g : 𝕊 → ℚ[X]`, `1 ↦ X`; it
represents the true class `x = X ∈ π₀ ℚ[X]`. -/
def flatUnitReplacementX : algSetting.FlatUnitReplacement IsFlatQ polyRing where
  Z := 𝟙_ Vect
  isFlat := isFlatZ_unit
  f := 𝟙 _
  stableEquivalence_f := (inferInstance : IsIso (𝟙 (𝟙_ Vect)))
  g := gX

/-- The map `f` of the replacement is the identity of `𝕊`. -/
theorem flatUnitReplacementX_f : flatUnitReplacementX.f = 𝟙 _ := rfl

/-- The represented class `g(f⁻¹(1)) = g(1)` is `X`. -/
theorem flatUnitReplacementX_class : flatUnitReplacementX.g.hom (1 : ℚ) = Polynomial.X :=
  one_smul ℚ (Polynomial.X : Polynomial ℚ)

/-- The class is not zero: the replacement represents a non-trivial element of `π₀R`. -/
theorem flatUnitReplacementX_class_ne_zero : flatUnitReplacementX.g.hom (1 : ℚ) ≠ 0 := by
  rw [flatUnitReplacementX_class]
  exact Polynomial.X_ne_zero

end HT.Witnesses.AlgebraicTopology.Spectrum.Symmetric.Central
