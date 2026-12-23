import Canon.Geometry.Manifold.Analytic.Distribution
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.CochainComplexOpposite
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Topology.Sheaves.Abelian


universe w

open scoped Manifold ContDiff
open TopologicalSpace CategoryTheory Opposite Set

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ω M] [I.Boundaryless]

def temperedHomSections (F : (TopCat.of M).Presheaf (ModuleCat.{0} ℂ)) (U : Opens M) :
    Submodule ℂ ((V : {V : Opens M // V ≤ U}) →
      F.obj (op V.1) →ₗ[ℂ] (distributionPresheaf I M).obj (op V.1)) where
  carrier := {φ | (∀ (V W : Opens M) (hV : V ≤ U) (hW : W ≤ V) (s : F.obj (op V)),
      φ ⟨W, hW.trans hV⟩ ((F.map (homOfLE hW).op).hom s) =
        ((distributionPresheaf I M).map (homOfLE hW).op).hom (φ ⟨V, hV⟩ s)) ∧
    ∀ V : {V : Opens M // V ≤ U}, IsCompact (closure (V.1 : Set M)) → closure (V.1 : Set M) ⊆ U →
      IsSubanalytic I (V.1 : Set M) → ∀ s, IsTemperedDistribution (φ V s)}
  add_mem' {a b} ha hb := by
    refine ⟨fun V W hV hW s => by
      simp only [Pi.add_apply, LinearMap.add_apply, ha.1 V W hV hW s, hb.1 V W hV hW s, map_add],
      fun V h₁ h₂ h₃ s p => ?_⟩
    obtain ⟨W₁, hp₁, v₁, e₁⟩ := ha.2 V h₁ h₂ h₃ s p
    obtain ⟨W₂, hp₂, v₂, e₂⟩ := hb.2 V h₁ h₂ h₃ s p
    have hc : ∀ {A B C : Opens M} (i : A ≤ B) (j : B ≤ C) (u : distributionSections I M C),
        distributionRestrict i (distributionRestrict j u) = distributionRestrict (i.trans j) u :=
      fun i j u => (congrArg (fun g => ModuleCat.Hom.hom g u)
        ((distributionPresheaf I M).map_comp (homOfLE j).op (homOfLE i).op)).symm
    have hadd : ∀ {A B : Opens M} (i : A ≤ B) (x y : (distributionPresheaf I M).obj (op B)),
        distributionRestrict i (x + y) = distributionRestrict i x + distributionRestrict i y :=
      fun i x y => ((distributionPresheaf I M).map (homOfLE i).op).hom.map_add x y
    have hc' : ∀ {A B C : Opens M} (i : A ≤ B) (j : B ≤ C)
        (u : (distributionPresheaf I M).obj (op C)),
        distributionRestrict i (distributionRestrict j u) = distributionRestrict (i.trans j) u :=
      fun i j u => hc i j u
    have k₁ := congrArg (distributionRestrict
      (inf_le_inf_left V.1 inf_le_left : V.1 ⊓ (W₁ ⊓ W₂) ≤ V.1 ⊓ W₁)) e₁
    have k₂ := congrArg (distributionRestrict
      (inf_le_inf_left V.1 inf_le_right : V.1 ⊓ (W₁ ⊓ W₂) ≤ V.1 ⊓ W₂)) e₂
    simp only [hc'] at k₁ k₂
    refine ⟨W₁ ⊓ W₂, ⟨hp₁, hp₂⟩,
      distributionRestrict inf_le_left v₁ + distributionRestrict inf_le_right v₂, ?_⟩
    simp only [Pi.add_apply, LinearMap.add_apply, hadd, map_add, hc, k₁, k₂]
  zero_mem' := ⟨fun _ _ _ _ _ => by simp only [Pi.zero_apply, LinearMap.zero_apply, map_zero],
    fun _ _ _ _ _ _ => ⟨⊤, trivial, 0,
      ((distributionPresheaf I M).map (homOfLE inf_le_left).op).hom.map_zero.trans
        (map_zero (distributionRestrict _)).symm⟩⟩
  smul_mem' c a ha := ⟨fun V W hV hW s => by
      simp only [Pi.smul_apply, LinearMap.smul_apply, ha.1 V W hV hW s, map_smul],
    fun V h₁ h₂ h₃ s p => by
      obtain ⟨W, hp, v, e⟩ := ha.2 V h₁ h₂ h₃ s p
      refine ⟨W, hp, c • v, ?_⟩
      have hsmul : ∀ x : (distributionPresheaf I M).obj (op V.1), distributionRestrict
          (inf_le_left : V.1 ⊓ W ≤ V.1) (c • x) = c • distributionRestrict inf_le_left x :=
        fun x => ((distributionPresheaf I M).map (homOfLE inf_le_left).op).hom.map_smul c x
      simp only [Pi.smul_apply, LinearMap.smul_apply, hsmul, map_smul, e]⟩

def temperedHomPresheaf (F : (TopCat.of M).Presheaf (ModuleCat.{0} ℂ)) :
    (TopCat.of M).Presheaf (ModuleCat.{0} ℂ) where
  obj U := ModuleCat.of ℂ (temperedHomSections I F U.unop)
  map i := ModuleCat.ofHom
    { toFun := fun φ => ⟨fun V => φ.1 ⟨V.1, V.2.trans (leOfHom i.unop)⟩,
        fun V W hV hW s => φ.2.1 V W (hV.trans (leOfHom i.unop)) hW s,
        fun V h₁ h₂ h₃ s => φ.2.2 ⟨V.1, V.2.trans (leOfHom i.unop)⟩ h₁
          (h₂.trans (leOfHom i.unop)) h₃ s⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

def extendableHomSections (F : (TopCat.of M).Presheaf (ModuleCat.{0} ℂ)) (U : Opens M) :
    Submodule ℂ ((V : {V : Opens M // V ≤ U}) →
      F.obj (op V.1) →ₗ[ℂ] (distributionPresheaf I M).obj (op V.1)) where
  carrier := {φ | (∀ (V W : Opens M) (hV : V ≤ U) (hW : W ≤ V) (s : F.obj (op V)),
      φ ⟨W, hW.trans hV⟩ ((F.map (homOfLE hW).op).hom s) =
        ((distributionPresheaf I M).map (homOfLE hW).op).hom (φ ⟨V, hV⟩ s)) ∧
    ∀ V : {V : Opens M // V ≤ U}, IsCompact (closure (V.1 : Set M)) → closure (V.1 : Set M) ⊆ U →
      IsSubanalytic I (V.1 : Set M) → ∀ s, ∃ u : distributionSections I M ⊤,
        distributionRestrict le_top u = φ V s}
  add_mem' {a b} ha hb := ⟨fun V W hV hW s => by
      simp only [Pi.add_apply, LinearMap.add_apply, ha.1 V W hV hW s, hb.1 V W hV hW s, map_add],
    fun V h₁ h₂ h₃ s => by
      obtain ⟨u, hu⟩ := ha.2 V h₁ h₂ h₃ s
      obtain ⟨u', hu'⟩ := hb.2 V h₁ h₂ h₃ s
      exact ⟨u + u', by rw [map_add, hu, hu']; rfl⟩⟩
  zero_mem' := ⟨fun _ _ _ _ _ => by simp only [Pi.zero_apply, LinearMap.zero_apply, map_zero],
    fun _ _ _ _ _ => ⟨0, map_zero _⟩⟩
  smul_mem' c a ha := ⟨fun V W hV hW s => by
      simp only [Pi.smul_apply, LinearMap.smul_apply, ha.1 V W hV hW s, map_smul],
    fun V h₁ h₂ h₃ s => by
      obtain ⟨u, hu⟩ := ha.2 V h₁ h₂ h₃ s
      exact ⟨c • u, by rw [map_smul, hu]; rfl⟩⟩

variable (M) in
abbrev RConstructibleSheaf :=
  ObjectProperty.FullSubcategory fun F : (TopCat.of M).Sheaf (ModuleCat.{0} ℂ) =>
    F.IsRConstructible I

def temperedHomFunctor :
    (RConstructibleSheaf I M)ᵒᵖ ⥤ (TopCat.of M).Presheaf (ModuleCat.{0} ℂ) where
  obj F := temperedHomPresheaf I F.unop.obj.obj
  map g :=
    { app := fun _ => ModuleCat.ofHom
        { toFun := fun φ => ⟨fun V => φ.1 V ∘ₗ (g.unop.hom.hom.app (op V.1)).hom,
            fun V W hV hW s => (congrArg (φ.1 ⟨W, hW.trans hV⟩) (congrArg (fun h => h.hom s)
              (g.unop.hom.hom.naturality (homOfLE hW).op))).trans (φ.2.1 V W hV hW _),
            fun V h₁ h₂ h₃ _ => φ.2.2 V h₁ h₂ h₃ _⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      naturality := fun _ _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

instance temperedHomFunctor_preservesZeroMorphisms :
    (temperedHomFunctor I (M := M)).PreservesZeroMorphisms where
  map_zero F G := by
    refine NatTrans.ext (funext fun U => ModuleCat.hom_ext (LinearMap.ext fun φ => ?_))
    change (_ : temperedHomSections I G.unop.obj.obj U.unop) = _
    refine Subtype.ext (funext fun V => LinearMap.ext fun s => ?_)
    show φ.1 V 0 = 0
    exact map_zero _

def temperedHomComplex : (CochainComplex (RConstructibleSheaf I M) ℤ)ᵒᵖ ⥤
    CochainComplex ((TopCat.of M).Presheaf (ModuleCat.{0} ℂ)) ℤ :=
  (CochainComplex.opEquivalence _).functor ⋙
    (temperedHomFunctor I).mapHomologicalComplex (ComplexShape.up ℤ)

def derivedTemperedHom [HasDerivedCategory.{w} ((TopCat.of M).Presheaf (ModuleCat.{0} ℂ))] :
    (CochainComplex (RConstructibleSheaf I M) ℤ)ᵒᵖ ⥤
      DerivedCategory ((TopCat.of M).Presheaf (ModuleCat.{0} ℂ)) :=
  temperedHomComplex I ⋙ DerivedCategory.Q

end
