/-
The finite semisimple categories in the presentable setting are the module categories of semisimple
algebras of finite dimension.
-/
import Canon.Lemmas.Checks.PrTensorValues.CompactObjects
import Canon.Lemmas.PrTensor.EquivalenceEnoughProjectives
import Canon.Lemmas.PrTensor.Fusion
import Canon.Lemmas.PrTensor.IndObjects
import Canon.Lemmas.PrTensor.IndSimple
import Canon.Lemmas.PrTensor.ModuleCompact
import Canon.Lemmas.PrTensor.SemisimpleRing
import Canon.Lemmas.TensorCat.Dual.DeligneSemisimple
import Canon.Lemmas.TensorCat.Finite.Morita

/-!
# Finite semisimple categories in the presentable setting

A category is finite semisimple in the presentable setting when it is the ind-completion of a finite
semisimple linear category.

## Main statements

* `Checks.PrFusion.isFiniteSemisimple_iff_exists_equivalence_moduleCat`: these are the categories
  equivalent to the modules over a semisimple algebra of finite dimension.
* `Checks.PrFusion.isFiniteSemisimple_iff_isDirectSumOfSimples`: these are the categories with
  enough compact projectives in which every object is a direct sum of simple objects, there are
  finitely many simple objects up to isomorphism and the endomorphisms of a simple object form a
  finite-dimensional space.
-/

universe u

open CategoryTheory Limits Opposite PrTensor PrTensorLemmas

namespace Checks.PrFusion

variable {k : Type u} [Field k] {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]
  {M₀ : Type (u + 1)} [Category.{u} M₀] [Preadditive M₀] [Linear k M₀]

variable (k) in
/-- The modules over an algebra have enough compact projectives. -/
theorem hasEnoughCompactProjectives_moduleCat (B : Type u) [Ring B] [Algebra k B] :
    HasEnoughCompactProjectives k (ModuleCat.{u} B) :=
  ⟨inferInstance, PUnit.{u + 1}, fun _ => ModuleCat.of B B, fun _ =>
    preservesColimits_linearCoyoneda_of_preservesFiniteColimits k _
      (isFinitelyPresentable_regular B) (preservesFiniteColimits_linearCoyoneda_of_projective k _),
    colimitsClosure_ofObj_regular_eq_top B⟩

/-- An equivalence out of an ind-completion is linear when its restriction is. -/
theorem linear_of_iso {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N]
    {I : M₀ ⥤ M} [I.Linear k] (hI : IsIndCompletion I) (E : M ≌ N)
    {I' : M₀ ⥤ N} [I'.Linear k] (θ : I ⋙ E.functor ≅ I') : E.functor.Linear k := by
  have key (Y : M) (r : k) : E.functor.map (r • 𝟙 Y) = r • 𝟙 (E.functor.obj Y) := by
    obtain ⟨J, _, _, F, c, ⟨hc⟩, ⟨e⟩⟩ := hI.exists_isColimit Y
    have h₁ (X : M₀) : E.functor.map (r • 𝟙 (I.obj X)) = r • 𝟙 (E.functor.obj (I.obj X)) := by
      have h : E.functor.map (I.map (r • 𝟙 X)) ≫ θ.hom.app X = θ.hom.app X ≫ I'.map (r • 𝟙 X) :=
        θ.hom.naturality _
      rw [I'.map_smul, I'.map_id, Linear.comp_smul, Category.comp_id, I.map_smul, I.map_id] at h
      rw [← cancel_mono (θ.hom.app X), h, Linear.smul_comp, Category.id_comp]
    have h₂ (X : M₀) (p : I.obj X ⟶ c.pt) : E.functor.map p ≫ E.functor.map (r • 𝟙 c.pt) =
        E.functor.map p ≫ (r • 𝟙 (E.functor.obj c.pt)) := by
      have h : p ≫ (r • 𝟙 c.pt) = (r • 𝟙 (I.obj X)) ≫ p := by simp
      rw [← Functor.map_comp, h, Functor.map_comp, h₁]
      simp
    have h₃ : E.functor.map (r • 𝟙 c.pt) = r • 𝟙 (E.functor.obj c.pt) :=
      (isColimitOfPreserves E.functor hc).hom_ext fun j => h₂ (F.obj j) (c.ι.app j)
    have h₄ : r • 𝟙 Y = e.inv ≫ (r • 𝟙 c.pt) ≫ e.hom := by simp
    rw [h₄, Functor.map_comp, Functor.map_comp, h₃]
    simp [← Functor.map_comp]
  refine ⟨fun {X Y} f r => ?_⟩
  rw [← Category.id_comp (E.functor.map f), ← Linear.smul_comp, ← key, ← Functor.map_comp,
    Linear.smul_comp, Category.id_comp]

/-- An ind-completion of a finite semisimple category is the category of modules over a semisimple
algebra of finite dimension. -/
theorem exists_equivalence_moduleCat [TensorCat.IsFiniteAbelian k M₀] [TensorCat.IsSemisimple M₀]
    (I : M₀ ⥤ M) [I.Linear k] (hI : IsIndCompletion I) :
    ∃ (B : Type u) (_ : Ring B) (_ : Algebra k B) (E : M ≌ ModuleCat.{u} B),
      Module.Finite k B ∧ IsSemisimpleRing B ∧ E.functor.Additive ∧ E.functor.Linear k := by
  obtain ⟨B, _, _, _, e, _, _⟩ := TensorCat.IsFiniteAbelian.exists_equivalence_fgModuleCat k M₀
  have : IsNoetherianRing B := IsNoetherianRing.of_finite k B
  have hB : IsSemisimpleRing B := TensorCat.FiniteModules.isSemisimple_iff_isSemisimpleRing.1
    (TensorCat.IsSemisimple.of_isEquivalence e.functor)
  have := hI.full
  have := hI.faithful
  have := hI.hasFilteredColimits
  obtain ⟨E, ⟨i⟩⟩ := exists_equivalence_ind hI.isFinitelyPresentable_obj hI.exists_isColimit
  let G := forget₂ (FGModuleCat.{u} B) (ModuleCat.{u} B)
  have hG (X : FGModuleCat.{u} B) : IsFinitelyPresentable.{u} (G.obj X) :=
    (isFinitelyPresentable_iff_finite (G.obj X)).2 (inferInstanceAs (Module.Finite B X))
  obtain ⟨E', ⟨i'⟩⟩ := exists_equivalence_ind (I := e.functor ⋙ G) (fun X => hG _) fun Y => by
    let θ : (fgSubFunctor Y ⋙ e.inverse) ⋙ e.functor ⋙ G ≅ fgSubFunctor Y ⋙ G :=
      Functor.isoWhiskerLeft (fgSubFunctor Y) (Functor.isoWhiskerRight e.counitIso G)
    exact ⟨FGSub Y, inferInstance, inferInstance, fgSubFunctor Y ⋙ e.inverse,
      (Cocone.precompose θ.hom).obj (fgSubCocone Y),
      ⟨(IsColimit.precomposeHomEquiv θ _).symm (isColimitFGSubCocone Y)⟩, ⟨Iso.refl _⟩⟩
  let T : M ≌ ModuleCat.{u} B := E.trans E'.symm
  have θ : I ⋙ T.functor ≅ e.functor ⋙ G :=
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (i ≪≫ i'.symm) E'.inverse ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (e.functor ⋙ G) E'.unitIso.symm ≪≫
        Functor.rightUnitor _
  have : HasBinaryBiproducts M :=
    have : HasBinaryProducts M := Adjunction.hasLimitsOfShape_of_equivalence T.functor
    HasBinaryBiproducts.of_hasBinaryProducts
  have : T.functor.Additive := Functor.additive_of_preserves_binary_products _
  have : G.Additive := { map_add := rfl }
  have : G.Linear k := ⟨fun _ _ => rfl⟩
  exact ⟨B, inferInstance, inferInstance, T, inferInstance, hB, inferInstance,
    linear_of_iso hI T θ⟩

omit [Preadditive M] [Preadditive M₀] in
/-- A category equivalent to an ind-completion of `M₀` is an ind-completion of `M₀`. -/
theorem isIndCompletion_comp_equivalence {N : Type (u + 1)} [Category.{u} N] {I : M₀ ⥤ M}
    (hI : IsIndCompletion I) (E : M ≌ N) : IsIndCompletion (I ⋙ E.functor) where
  full := have := hI.full; inferInstance
  faithful := have := hI.faithful; inferInstance
  isFinitelyPresentable_obj X := by
    have := Cardinal.fact_isRegular_aleph0.{u}
    have := hI.isFinitelyPresentable_obj X
    exact isCardinalPresentable_of_equivalence (I.obj X) Cardinal.aleph0.{u} E
  hasFilteredColimits :=
    have := hI.hasFilteredColimits
    ⟨fun J _ _ => Adjunction.hasColimitsOfShape_of_equivalence E.inverse⟩
  exists_isColimit Y := by
    obtain ⟨J, _, _, F, c, ⟨hc⟩, ⟨e⟩⟩ := hI.exists_isColimit (E.inverse.obj Y)
    exact ⟨J, inferInstance, inferInstance, F, E.functor.mapCocone c,
      ⟨isColimitOfPreserves E.functor hc⟩, ⟨E.functor.mapIso e ≪≫ E.counitIso.app Y⟩⟩

variable (k M) in
/-- **The finite semisimple categories in the presentable setting are the module categories of
semisimple algebras of finite dimension.** -/
theorem isFiniteSemisimple_iff_exists_equivalence_moduleCat :
    IsFiniteSemisimple k M ↔
      ∃ (B : Type u) (_ : Ring B) (_ : Algebra k B) (E : M ≌ ModuleCat.{u} B),
        Module.Finite k B ∧ IsSemisimpleRing B ∧ E.functor.Additive ∧ E.functor.Linear k := by
  constructor
  · rintro ⟨M₀, _, _, _, I, _, _, _, _, hI⟩
    exact exists_equivalence_moduleCat I hI
  · rintro ⟨B, _, _, E, _, hB, _, _⟩
    have : IsNoetherianRing B := IsNoetherianRing.of_finite k B
    let G := forget₂ (FGModuleCat.{u} B) (ModuleCat.{u} B)
    have : G.Additive := { map_add := rfl }
    have : G.Linear k := ⟨fun _ _ => rfl⟩
    have hG : IsIndCompletion G :=
      { full := inferInstance
        faithful := inferInstance
        isFinitelyPresentable_obj := fun X =>
          (isFinitelyPresentable_iff_finite (G.obj X)).2 (inferInstanceAs (Module.Finite B X))
        hasFilteredColimits := inferInstance
        exists_isColimit := fun Y => ⟨FGSub Y, inferInstance, inferInstance, fgSubFunctor Y,
          fgSubCocone Y, ⟨isColimitFGSubCocone Y⟩, ⟨Iso.refl _⟩⟩ }
    have : E.inverse.Additive := E.inverse_additive
    have : E.inverse.Linear k := inferInstance
    exact ⟨FGModuleCat.{u} B, inferInstance, inferInstance, inferInstance, G ⋙ E.inverse,
      inferInstance, TensorCat.FiniteModules.isFiniteAbelian k B,
      TensorCat.FiniteModules.isSemisimple_iff_isSemisimpleRing.2 hB, inferInstance,
      isIndCompletion_comp_equivalence hG E.symm⟩

/-- Let every object be a direct sum of simple objects, and let the endomorphisms of a simple object
form a finite-dimensional space. Then so do the morphisms between two compact objects. -/
theorem finite_hom_of_finite_end (hE : HasEnoughCompactProjectives k M)
    (hS : ∀ X : M, IsDirectSumOfSimples X)
    (hEnd : ∀ S : M, Simple S → Module.Finite k (S ⟶ S)) {X Y : M}
    (hX : IsFinitelyPresentable.{u} X) (hY : IsFinitelyPresentable.{u} Y) :
    Module.Finite k (X ⟶ Y) := by
  obtain ⟨hA, rfl⟩ := exists_abelian hE
  have h₁ (S T : M) (_ : Simple S) (_ : Simple T) : Module.Finite k (S ⟶ T) := by
    by_cases! h : ∀ f : S ⟶ T, f = 0
    · have : Subsingleton (S ⟶ T) := ⟨fun f g => (h f).trans (h g).symm⟩
      infer_instance
    · obtain ⟨f, hf⟩ := h
      have := isIso_of_hom_simple hf
      have := hEnd S inferInstance
      exact Module.Finite.equiv (Linear.homCongr k (Iso.refl S) (asIso f))
  obtain ⟨n, S, b, hS₁, ⟨hb⟩, ⟨e⟩⟩ := (isFinitelyPresentable_iff_isSemisimpleObject hE hS X).1 hX
  obtain ⟨m, T, c, hT₁, ⟨hc⟩, ⟨e'⟩⟩ := (isFinitelyPresentable_iff_isSemisimpleObject hE hS Y).1 hY
  have (i : Fin n) (j : Fin m) := h₁ (S i) (T j) (hS₁ i) (hT₁ j)
  let φ : (b.pt ⟶ c.pt) →ₗ[k] (∀ (i : Fin n) (j : Fin m), S i ⟶ T j) :=
    { toFun := fun f i j => b.ι i ≫ f ≫ c.π j
      map_add' := fun f g => by funext i j; simp
      map_smul' := fun r f => by funext i j; simp }
  have : Module.Finite k (b.pt ⟶ c.pt) := Module.Finite.of_injective φ fun f g hfg =>
    hb.isColimit.hom_ext fun ⟨i⟩ => hc.isLimit.hom_ext fun ⟨j⟩ =>
      (Category.assoc _ _ _).trans ((congrFun (congrFun hfg i) j).trans (Category.assoc _ _ _).symm)
  exact Module.Finite.equiv (Linear.homCongr k e e').symm

variable (k M) in
/-- **The finite semisimple categories in the presentable setting are the categories with enough
compact projectives in which every object is a direct sum of simple objects, there are finitely many
simple objects up to isomorphism and the endomorphisms of each simple object form a
finite-dimensional space.** -/
theorem isFiniteSemisimple_iff_isDirectSumOfSimples :
    IsFiniteSemisimple k M ↔ HasEnoughCompactProjectives k M ∧ (∀ X : M, IsDirectSumOfSimples X) ∧
      (∃ (n : ℕ) (S : Fin n → M),
        (∀ i, Simple (S i)) ∧ ∀ X : M, Simple X → ∃ i, Nonempty (X ≅ S i)) ∧
      ∀ S : M, Simple S → Module.Finite k (S ⟶ S) := by
  constructor
  · rintro ⟨M₀, _, _, _, I, _, _, _, _, hI⟩
    obtain ⟨B, _, _, E, _, _, _, _⟩ := exists_equivalence_moduleCat (k := k) I hI
    have := hI.full
    have := hI.faithful
    have hss (X : M₀) := TensorCat.IsSemisimple.isSemisimpleObject X
    have hK : HasKernels M₀ := by
      obtain ⟨a, ha⟩ := TensorCat.IsLocallyFinite.abelian (k := k) (C := M₀)
      subst ha
      infer_instance
    have hd (Y : M) : ∃ (J : Type u) (_ : SmallCategory J) (F : J ⥤ M₀) (c : Cocone (F ⋙ I)),
        Nonempty (IsColimit c) ∧ Nonempty (c.pt ≅ Y) := by
      obtain ⟨J, _, _, F, c, h⟩ := hI.exists_isColimit Y
      exact ⟨J, _, F, c, h⟩
    refine ⟨hasEnoughCompactProjectives_of_isEquivalence k E.inverse
      (hasEnoughCompactProjectives_moduleCat k B), fun X => ?_,
      exists_fin_simple_of_ind I hss hd (TensorCat.IsFiniteAbelian.finite_simples k),
      fun S hS => ?_⟩
    · obtain ⟨ι, S, c, hS, ⟨hc⟩, ⟨e⟩⟩ := exists_cofan_simple_of_isSemisimpleRing B (E.functor.obj X)
      exact ⟨ι, fun i => E.inverse.obj (S i), Cofan.mk _ fun i => E.inverse.map (c.inj i),
        fun i => have := hS i; simple_obj E.inverse (S i),
        ⟨isColimitCofanMkObjOfIsColimit E.inverse S c.inj hc⟩,
        ⟨E.unitIso.app X ≪≫ E.inverse.mapIso e⟩⟩
    · obtain ⟨S', hS', ⟨e⟩⟩ := exists_simple_iso_obj I hss hd S
      have : Module.Finite k (S' ⟶ S') := TensorCat.IsLocallyFinite.finite_hom _ _
      exact Module.Finite.of_surjective
        ((Linear.homCongr k e.symm e.symm).toLinearMap ∘ₗ I.mapLinearMap k)
        ((Linear.homCongr k _ _).surjective.comp I.map_surjective)
  · rintro ⟨hE, hS, hn, hEnd⟩
    exact ⟨(ObjectProperty.isFinitelyPresentable.{u} M).FullSubcategory, inferInstance,
      inferInstance, inferInstance, (ObjectProperty.isFinitelyPresentable.{u} M).ι, inferInstance,
      isFiniteAbelian_compact hE hS hn fun _ _ => finite_hom_of_finite_end hE hS hEnd,
      isSemisimple_compact hE hS, inferInstance, isIndCompletion_compact hE⟩

end Checks.PrFusion
