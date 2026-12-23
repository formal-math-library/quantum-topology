import Canon.ClassicalLanglands.Hypercohomology
import Canon.Lemmas.ClassicalLanglands.Acyclic.Splitting
import Canon.Lemmas.ClassicalLanglands.AcyclicComplexes
import Mathlib.Topology.Sheaves.Flasque

/-!
# Hypercohomology of complexes of flasque sheaves

Flasque sheaves of `k`-modules are adapted to global sections, so the hypercohomology of a
bounded below complex of flasque sheaves is the cohomology of its complex of global sections.

## Main results

* `ClassicalLanglands.isAcyclicClass_isFlasque`: flasque sheaves are adapted to global sections.
* `ClassicalLanglands.nonempty_hypercohomologyIso_of_isFlasque`: the comparison.
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite

universe u

namespace ClassicalLanglands

variable (k : Type u) [CommRing k] (X : TopCat.{u})

/-- The underlying sheaves of abelian groups. -/
abbrev toAbelianSheaf : TopCat.Sheaf (ModuleCat.{u} k) X ⥤ TopCat.Sheaf AddCommGrpCat.{u} X :=
  sheafCompose _ (forget₂ (ModuleCat.{u} k) AddCommGrpCat.{u})

instance additive_toAbelianSheaf : (toAbelianSheaf k X).Additive where
  map_add := by intros; rfl

instance preservesFiniteLimits_toAbelianSheaf : PreservesFiniteLimits (toAbelianSheaf k X) := by
  have h₁ : PreservesFiniteLimits (toAbelianSheaf k X ⋙
      sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :=
    inferInstanceAs (PreservesFiniteLimits
      (sheafToPresheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k) ⋙
        (Functor.whiskeringRight (Opens X)ᵒᵖ (ModuleCat.{u} k) AddCommGrpCat.{u}).obj
          (forget₂ (ModuleCat.{u} k) AddCommGrpCat.{u})))
  have h₂ : ReflectsFiniteLimits
      (sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :=
    { reflects := fun J _ _ => inferInstance }
  exact @preservesFiniteLimits_of_reflects_of_preserves _ _ _ _ _ _ (toAbelianSheaf k X)
    (sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) h₁ h₂

instance preservesFiniteLimits_globalSections : PreservesFiniteLimits (globalSections k X) :=
  inferInstanceAs (PreservesFiniteLimits
    (sheafToPresheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k) ⋙
      (evaluation _ _).obj (op (⊤ : Opens X))))

variable {k X}

/-- A short exact sequence of sheaves of modules is one of sheaves of abelian groups. -/
theorem shortExact_map_toAbelianSheaf {S : ShortComplex (TopCat.Sheaf (ModuleCat.{u} k) X)}
    (hS : S.ShortExact) : (S.map (toAbelianSheaf k X)).ShortExact := by
  have := hS.mono_f
  have := hS.epi_g
  exact
    { exact := hS.exact.map_of_mono_of_preservesKernel _ inferInstance inferInstance
      mono_f := inferInstanceAs (Mono ((toAbelianSheaf k X).map S.f))
      epi_g := by
        rw [← TopCat.Sheaf.isLocallySurjective_iff_epi]
        have h := (TopCat.Sheaf.isLocallySurjective_iff_epi S.g).2 hS.epi_g
        rw [TopCat.Presheaf.isLocallySurjective_iff] at h ⊢
        exact h }

/-- **Flasque sheaves of modules are adapted to global sections.** -/
theorem isAcyclicClass_isFlasque :
    (globalSections k X).IsAcyclicClass (fun F => TopCat.Sheaf.IsFlasque F) where
  of_isZero {F} hF := ⟨fun {U V} i => (ModuleCat.epi_iff_surjective _).2 fun s => ⟨0, by
    have : Subsingleton (F.obj.obj V) := ModuleCat.subsingleton_of_isZero
      ((sheafToPresheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k) ⋙
        (evaluation _ _).obj V).map_isZero hF)
    exact Subsingleton.elim _ _⟩⟩
  of_injective F _ := ⟨fun {U V} i => (ModuleCat.epi_iff_surjective _).2
    (TopCat.Sheaf.resSection_surjective_of_injective F i.unop.le)⟩
  of_iso {F G} e hF := ⟨fun {U V} i => (ModuleCat.epi_iff_surjective _).2 fun s => by
    obtain ⟨t, ht⟩ := (ModuleCat.epi_iff_surjective _).1 (hF.epi i) (e.inv.hom.app V s)
    refine ⟨e.hom.hom.app U t, ?_⟩
    refine (ConcreteCategory.congr_hom (e.hom.hom.naturality i) t).symm.trans ?_
    change e.hom.hom.app V (F.obj.map i t) = s
    rw [ht]
    exact ConcreteCategory.congr_hom (congr_app (congrArg (·.hom) e.inv_hom_id) V) s⟩
  biprod {F G} hF hG := ⟨fun {U V} i => (ModuleCat.epi_iff_surjective _).2 fun s => by
    obtain ⟨a, ha⟩ := (ModuleCat.epi_iff_surjective _).1 (hF.epi i)
      ((biprod.fst : F ⊞ G ⟶ F).hom.app V s)
    obtain ⟨b, hb⟩ := (ModuleCat.epi_iff_surjective _).1 (hG.epi i)
      ((biprod.snd : F ⊞ G ⟶ G).hom.app V s)
    refine ⟨(biprod.inl : F ⟶ F ⊞ G).hom.app U a + (biprod.inr : G ⟶ F ⊞ G).hom.app U b, ?_⟩
    have h1 := ConcreteCategory.congr_hom ((biprod.inl : F ⟶ F ⊞ G).hom.naturality i) a
    have h2 := ConcreteCategory.congr_hom ((biprod.inr : G ⟶ F ⊞ G).hom.naturality i) b
    rw [map_add]
    refine (congrArg₂ (· + ·) h1.symm h2.symm).trans ?_
    change (biprod.inl : F ⟶ F ⊞ G).hom.app V (F.obj.map i a) +
      (biprod.inr : G ⟶ F ⊞ G).hom.app V (G.obj.map i b) = s
    rw [ha, hb]
    exact ConcreteCategory.congr_hom
      (congr_app (congrArg (·.hom) (biprod.total : _ = 𝟙 (F ⊞ G))) V) s⟩
  epi_map {S} hS h := by
    have : TopCat.Sheaf.IsFlasque (S.map (toAbelianSheaf k X)).X₁ :=
      ⟨fun i => (AddCommGrpCat.epi_iff_surjective _).2
        ((ModuleCat.epi_iff_surjective _).1 (h.epi i))⟩
    exact (ModuleCat.epi_iff_surjective _).2 ((AddCommGrpCat.epi_iff_surjective _).1
      (TopCat.Sheaf.IsFlasque.epi_of_shortExact (shortExact_map_toAbelianSheaf hS) (U := ⊤)))
  of_shortExact {S} hS h₁ h₂ := by
    have : TopCat.Sheaf.IsFlasque (S.map (toAbelianSheaf k X)).X₁ :=
      ⟨fun i => (AddCommGrpCat.epi_iff_surjective _).2
        ((ModuleCat.epi_iff_surjective _).1 (h₁.epi i))⟩
    have : TopCat.Sheaf.IsFlasque (S.map (toAbelianSheaf k X)).X₂ :=
      ⟨fun i => (AddCommGrpCat.epi_iff_surjective _).2
        ((ModuleCat.epi_iff_surjective _).1 (h₂.epi i))⟩
    have h₃ := TopCat.Sheaf.IsFlasque.of_shortExact_of_isFlasque₁₂
      (shortExact_map_toAbelianSheaf hS)
    exact ⟨fun i => (ModuleCat.epi_iff_surjective _).2
      ((AddCommGrpCat.epi_iff_surjective _).1 (h₃.epi i))⟩

/-- **The hypercohomology of a complex of sheaves in a class adapted to global sections is the
cohomology of its global sections.** -/
theorem nonempty_hypercohomologyIso_of_isAcyclicClass
    {P : ObjectProperty (TopCat.Sheaf (ModuleCat.{u} k) X)}
    (hP : (globalSections k X).IsAcyclicClass P)
    (K : CochainComplex.Plus (TopCat.Sheaf (ModuleCat.{u} k) X)) (hK : ∀ i, P (K.obj.X i))
    (n : ℤ) :
    Nonempty ((hypercohomology k X n).obj K ≅
      (((globalSections k X).mapHomologicalComplex (ComplexShape.up ℤ)).obj K.obj).homology n) := by
  let := HasDerivedCategory.standard (TopCat.Sheaf (ModuleCat.{u} k) X)
  let := HasDerivedCategory.standard (ModuleCat.{u} k)
  have := hP.isIso_rightDerivedFunctorPlusUnit_app K hK
  exact ⟨(DerivedCategory.Plus.homologyFunctor _ n).mapIso
      (asIso ((globalSections k X).rightDerivedFunctorPlusUnit.app
        ((HomotopyCategory.Plus.quotient _).obj K))).symm ≪≫
    (DerivedCategory.homologyFunctor _ n).mapIso
      ((DerivedCategory.quotientCompQhIso (ModuleCat.{u} k)).app _) ≪≫
    (DerivedCategory.homologyFunctorFactors _ n).app _⟩

/-- **Hypercohomology of a complex of flasque sheaves is the cohomology of its global
sections.** -/
theorem nonempty_hypercohomologyIso_of_isFlasque
    (K : CochainComplex.Plus (TopCat.Sheaf (ModuleCat.{u} k) X))
    (hK : ∀ i, TopCat.Sheaf.IsFlasque (K.obj.X i)) (n : ℤ) :
    Nonempty ((hypercohomology k X n).obj K ≅
      (((globalSections k X).mapHomologicalComplex (ComplexShape.up ℤ)).obj K.obj).homology n) :=
  nonempty_hypercohomologyIso_of_isAcyclicClass isAcyclicClass_isFlasque K hK n

end ClassicalLanglands

end
