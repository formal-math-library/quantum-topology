import Canon.Lemmas.ComplementaryLemmas.SynEtDifferentials.Pullback

/-!
# The presheaf of relative differentials

The relative differentials `Γ(U, Ω_{U/X})` form a presheaf of modules on the small syntomic-étale
site of `X`.
-/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry

set_option backward.isDefEq.respectTransparency.types false

namespace ComplementaryLemmas.SynEtDifferentials

variable {U U' U'' X : Scheme.{u}} {f : U ⟶ X} {f' : U' ⟶ X} {f'' : U'' ⟶ X}

/-- Pullback of relative differentials along `g`. -/
def pullback (g : U' ⟶ U) (hg : g ≫ f = f') :
    f.relativeDifferentials →ₛₗ[g.appTop.hom] f'.relativeDifferentials where
  toFun ω := (exists_pullback g hg ω).choose
  map_add' ω₁ ω₂ := by
    refine relativeDifferentials_ext g hg (ω₁ + ω₂).2 (exists_pullback g hg (ω₁ + ω₂)).choose_spec
      fun c c' hV hW ↦ ?_
    exact (congrArg₂ (· + ·) ((exists_pullback g hg ω₁).choose_spec c c' hV hW)
      ((exists_pullback g hg ω₂).choose_spec c c' hV hW)).trans
        (map_add (chartMap g hg c c' hV hW) (ω₁.1 c) (ω₂.1 c)).symm
  map_smul' a ω := by
    refine relativeDifferentials_ext g hg (a • ω).2 (exists_pullback g hg (a • ω)).choose_spec
      fun c c' hV hW ↦ ?_
    have h : g.appLE c.1.1.1 c'.1.1.1 hV (U.presheaf.map (homOfLE le_top).op a) =
        U'.presheaf.map (homOfLE le_top).op (g.appTop a) := by
      rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, Scheme.Hom.map_appLE]
      rfl
    change (U'.presheaf.map (homOfLE le_top).op (g.appTop a) : Γ(U', c'.1.1.1)) •
      (show f'.kaehlerAt c' from (exists_pullback g hg ω).choose.1 c') =
        chartMap g hg c c' hV hW ((U.presheaf.map (homOfLE le_top).op a : Γ(U, c.1.1.1)) •
          (show f.kaehlerAt c from ω.1 c))
    rw [map_smulₛₗ, ← h]
    exact congrArg _ ((exists_pullback g hg ω).choose_spec c c' hV hW)

/-- On charts, the pullback is the pullback of differentials of algebras. -/
theorem pullback_apply (g : U' ⟶ U) (hg : g ≫ f = f') (ω : f.relativeDifferentials)
    (c : f.KaehlerChart) (c' : f'.KaehlerChart) (hV : c'.1.1.1 ≤ g ⁻¹ᵁ c.1.1.1)
    (hW : c'.1.2.1 ≤ c.1.2.1) :
    (pullback g hg ω).1 c' = f.kaehlerChartMap g f' hg c c' hV hW (ω.1 c) :=
  (exists_pullback g hg ω).choose_spec c c' hV hW

/-- A family is the pullback if it is so on small charts. -/
theorem eq_pullback (g : U' ⟶ U) (hg : g ≫ f = f') (ω : f.relativeDifferentials)
    (ω' : f'.relativeDifferentials) (h : ∀ c c' hV hW,
      ω'.1 c' = f.kaehlerChartMap g f' hg c c' hV hW (ω.1 c)) : ω' = pullback g hg ω :=
  relativeDifferentials_ext g hg ω.2 h (pullback_apply g hg ω)

/-- Pullback along the identity is the identity. -/
theorem pullback_id (ω : f.relativeDifferentials) :
    pullback (𝟙 U) (Category.id_comp f) ω = ω := by
  refine (eq_pullback _ _ _ _ fun c c' hV hW ↦ ?_).symm
  have hV' : c'.1.1.1 ≤ c.1.1.1 := by simpa using hV
  have h : U.presheaf.map (homOfLE hV').op = (𝟙 U : U ⟶ U).appLE c.1.1.1 c'.1.1.1 hV := by
    rw [Scheme.Hom.appLE, Scheme.Hom.id_app]
    exact (Category.id_comp _).symm
  refine (ω.2 c c' hV' hW).trans (?_ : f.kaehlerRestrict c c' hV' hW (ω.1 c) =
    chartMap (𝟙 U) (Category.id_comp f) c c' hV hW (ω.1 c))
  exact kaehlerMap_congr_of_eq _ _ h _

/-- Pullbacks compose. -/
theorem pullback_pullback (g : U' ⟶ U) (hg : g ≫ f = f') (h : U'' ⟶ U') (hh : h ≫ f' = f'')
    (ω : f.relativeDifferentials) : pullback h hh (pullback g hg ω) =
      pullback (h ≫ g) (by rw [Category.assoc, hg, hh]) ω := by
  refine eq_pullback _ _ _ _ fun c c'' hV hW ↦ eq_of_locally c'' _ _ fun u hu ↦ ?_
  obtain ⟨V, V', hV', huV, h₁, h₂, h₃⟩ := exists_chart h hh c'' (g ⁻¹ᵁ c.1.1.1) u hu (hV hu)
  let c' : f'.KaehlerChart := ⟨(V', c''.1.2), hV'⟩
  refine ⟨V, h₁, huV, ?_⟩
  refine ((pullback h hh (pullback g hg ω)).2 c'' (shrink c'' V h₁) h₁ le_rfl).symm.trans ?_
  refine (pullback_apply h hh _ c' (shrink c'' V h₁) h₂ le_rfl).trans ?_
  refine (congrArg (chartMap h hh c' (shrink c'' V h₁) h₂ le_rfl)
    (pullback_apply g hg ω c c' h₃ hW)).trans ?_
  refine (chartMap_chartMap g hg h hh c c' (shrink c'' V h₁) h₃ hW h₂ le_rfl (ω.1 c)).trans ?_
  exact (kaehlerRestrict_chartMap _ _ _ _ _ _ _ _ _ _).symm

/-- **The presheaf of relative differentials** `U ↦ Γ(U, Ω_{U/X})`. -/
def presheaf (X : Scheme.{u}) (p : ℕ) :
    PresheafOfModules.{u} (X.synEtStructurePresheaf p ⋙ forget₂ CommRingCat RingCat) where
  obj U := ModuleCat.of Γ(U.unop.left, ⊤) U.unop.hom.relativeDifferentials
  map {_ U'} g := ModuleCat.ofHom (Y := (ModuleCat.restrictScalars g.unop.left.appTop.hom).obj
      (ModuleCat.of Γ(U'.unop.left, ⊤) U'.unop.hom.relativeDifferentials))
    { toFun := pullback g.unop.left (MorphismProperty.Over.w g.unop)
      map_add' := map_add _
      map_smul' := (pullback g.unop.left (MorphismProperty.Over.w g.unop)).map_smul' }
  map_id U := by
    ext ω
    exact pullback_id ω
  map_comp g h := by
    ext ω
    exact (pullback_pullback _ _ _ _ ω).symm

end ComplementaryLemmas.SynEtDifferentials
