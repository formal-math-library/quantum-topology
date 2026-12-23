import Canon.Lemmas.Algebra.Homology.AlternatingCech.Natural
import Canon.Lemmas.Algebra.Homology.AlternatingCech.QuasiIso
import Canon.Lemmas.Algebra.Homology.LocalizedHomology
import Mathlib.Algebra.Category.ModuleCat.Localization

/-!
# Localisation of the Čech cohomology of complexes of diagrams

A map of systems of complexes of modules, to one on which a multiplicative set acts invertibly, is
a localisation on the cohomology of the alternating Čech complexes as soon as it is one on the
cohomology of the complexes at each set.  So a transformation of exact functors to diagrams gives
a localisation on the Čech cohomology of a complex if it is one on its cohomology objects.

## Main results

* `CategoryTheory.AlternatingCech.isLocalizedModule_homologyMap_of_homology`
* `CategoryTheory.AlternatingCech.isLocalizedModule_homologyMap_totalOn`
-/

universe v v' u'

open CategoryTheory Limits

noncomputable section

namespace CategoryTheory.AlternatingCech

variable {R : Type v} [CommRing R] (𝒮 : Submonoid R) {ι : Type} [LinearOrder ι]
  {U : Finset (Finset ι)}

variable (R) in
/-- Localisation as an endofunctor of the category of modules. -/
abbrev localization : ModuleCat.{v} R ⥤ ModuleCat.{v} R where
  obj M := ModuleCat.of R (LocalizedModule 𝒮 M)
  map {M N} f := ModuleCat.ofHom
    (IsLocalizedModule.map 𝒮 (LocalizedModule.mkLinearMap 𝒮 M)
      (LocalizedModule.mkLinearMap 𝒮 N) f.hom)
  map_id _ := ModuleCat.hom_ext (IsLocalizedModule.map_id 𝒮 _)
  map_comp {M N L} f g := ModuleCat.hom_ext
    (IsLocalizedModule.map_comp' 𝒮 (LocalizedModule.mkLinearMap 𝒮 M)
      (LocalizedModule.mkLinearMap 𝒮 N) (LocalizedModule.mkLinearMap 𝒮 L) f.hom g.hom)

variable (R) in
/-- The map to the localisation. -/
def localizationUnit : 𝟭 (ModuleCat.{v} R) ⟶ localization R 𝒮 where
  app M := ModuleCat.ofHom (LocalizedModule.mkLinearMap 𝒮 M)
  naturality M N f := ModuleCat.hom_ext <| LinearMap.ext fun (x : M) ↦ by
    show LocalizedModule.mkLinearMap 𝒮 N (f.hom x) =
      IsLocalizedModule.map 𝒮 (LocalizedModule.mkLinearMap 𝒮 M)
        (LocalizedModule.mkLinearMap 𝒮 N) f.hom (LocalizedModule.mkLinearMap 𝒮 M x)
    rw [IsLocalizedModule.map_apply]

/-- Maps out of a localisation to a module on which the set acts invertibly are determined on the
module. -/
theorem localization_hom_ext {M N : ModuleCat.{v} R}
    (hN : ∀ x : 𝒮, IsUnit (algebraMap R (Module.End R N) x))
    {a b : (localization R 𝒮).obj M ⟶ N}
    (h : (localizationUnit R 𝒮).app M ≫ a = (localizationUnit R 𝒮).app M ≫ b) : a = b :=
  ModuleCat.hom_ext <| IsLocalizedModule.ext 𝒮 (LocalizedModule.mkLinearMap 𝒮 M) hN
    (by simpa [ModuleCat.hom_ext_iff, localizationUnit] using h)

instance : (localization R 𝒮).Additive where
  map_add {M N f g} := localization_hom_ext 𝒮
    (fun x ↦ IsLocalizedModule.map_units (LocalizedModule.mkLinearMap 𝒮 N) x) <| by
      rw [← (localizationUnit R 𝒮).naturality, Preadditive.comp_add,
        ← (localizationUnit R 𝒮).naturality, ← (localizationUnit R 𝒮).naturality,
        Functor.id_map, Functor.id_map, Functor.id_map, Preadditive.add_comp]

variable {G G' : Finset ι ⥤ CochainComplex (ModuleCat.{v} R) ℤ}

variable (G) in
/-- The map to the localised system. -/
def toLocalization :
    G ⟶ G ⋙ (localization R 𝒮).mapHomologicalComplex (ComplexShape.up ℤ) where
  app s :=
    { f := fun p ↦ (localizationUnit R 𝒮).app ((G.obj s).X p)
      comm' := fun p q _ ↦ ((localizationUnit R 𝒮).naturality ((G.obj s).d p q)).symm }
  naturality _ _ g := HomologicalComplex.hom_ext _ _ fun p ↦
    (localizationUnit R 𝒮).naturality ((G.map g).f p)

/-- The lift of a map to a module on which the set acts invertibly. -/
def localizationLift {M N : ModuleCat.{v} R} (f : M ⟶ N)
    (hN : ∀ x : 𝒮, IsUnit (algebraMap R (Module.End R N) x)) :
    (localization R 𝒮).obj M ⟶ N :=
  ModuleCat.ofHom (IsLocalizedModule.lift 𝒮 (LocalizedModule.mkLinearMap 𝒮 M) f.hom hN)

theorem localizationUnit_lift {M N : ModuleCat.{v} R} (f : M ⟶ N)
    (hN : ∀ x : 𝒮, IsUnit (algebraMap R (Module.End R N) x)) :
    (localizationUnit R 𝒮).app M ≫ localizationLift 𝒮 f hN = f :=
  ModuleCat.hom_ext <|
    IsLocalizedModule.lift_comp 𝒮 (LocalizedModule.mkLinearMap 𝒮 M) f.hom hN

/-- A map to a system on which the set acts invertibly factors through the localisation. -/
def liftLocalization (α : G ⟶ G') (hunit : ∀ s p (x : 𝒮),
    IsUnit (algebraMap R (Module.End R ((G'.obj s).X p)) x)) :
    G ⋙ (localization R 𝒮).mapHomologicalComplex (ComplexShape.up ℤ) ⟶ G' where
  app s :=
    { f := fun p ↦ localizationLift 𝒮 ((α.app s).f p) (hunit s p)
      comm' := fun p q _ ↦ localization_hom_ext 𝒮 (hunit s q) <| by
        refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (G'.obj s).d p q)
          (localizationUnit_lift 𝒮 ((α.app s).f p) (hunit s p)))).trans ?_
        refine ((α.app s).comm p q).trans ?_
        refine Eq.symm ((Category.assoc _ _ _).symm.trans ?_)
        refine (congrArg (· ≫ _)
          ((localizationUnit R 𝒮).naturality ((G.obj s).d p q)).symm).trans ?_
        exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (localizationUnit_lift 𝒮 _ _)) }
  naturality s t g := HomologicalComplex.hom_ext _ _ fun p ↦
    localization_hom_ext 𝒮 (hunit t p) <| by
      refine (Category.assoc _ _ _).symm.trans ?_
      refine (congrArg (· ≫ _) ((localizationUnit R 𝒮).naturality ((G.map g).f p)).symm).trans ?_
      refine ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (localizationUnit_lift 𝒮 _ _))).trans ?_
      refine (congrArg (fun e ↦ HomologicalComplex.Hom.f e p) (α.naturality g)).trans ?_
      exact (congrArg (· ≫ (G'.map g).f p) (localizationUnit_lift 𝒮 _ (hunit s p))).symm.trans
        (Category.assoc _ _ _)

omit [LinearOrder ι] in
theorem toLocalization_comp_lift (α : G ⟶ G') (hunit : ∀ s p (x : 𝒮),
    IsUnit (algebraMap R (Module.End R ((G'.obj s).X p)) x)) :
    toLocalization 𝒮 G ≫ liftLocalization 𝒮 α hunit = α :=
  NatTrans.ext <| funext fun _ ↦ HomologicalComplex.hom_ext _ _ fun _ ↦
    localizationUnit_lift 𝒮 _ _

/-- **Localisation of Čech cohomology.** A map of systems to one on which the set acts invertibly
that localises the cohomology at each set localises the Čech cohomology. -/
theorem isLocalizedModule_homologyMap_of_homology (hU : IsUpperFamily U) (α : G ⟶ G')
    (hunit : ∀ s p (x : 𝒮), IsUnit (algebraMap R (Module.End R ((G'.obj s).X p)) x))
    (h : ∀ s ∈ U, ∀ p,
      IsLocalizedModule 𝒮 (HomologicalComplex.homologyMap (α.app s) p).hom) (n : ℤ) :
    IsLocalizedModule 𝒮 (HomologicalComplex.homologyMap ((totalFunctor hU).map α) n).hom := by
  let α₁ := toLocalization 𝒮 G
  let α₂ := liftLocalization 𝒮 α hunit
  have h₁ (s : Finset ι) (p : ℤ) : IsLocalizedModule 𝒮 ((α₁.app s).f p).hom :=
    inferInstanceAs (IsLocalizedModule 𝒮 (LocalizedModule.mkLinearMap 𝒮 ((G.obj s).X p)))
  have hcomp (s : Finset ι) (p : ℤ) : HomologicalComplex.homologyMap (α.app s) p =
      HomologicalComplex.homologyMap (α₁.app s) p ≫
        HomologicalComplex.homologyMap (α₂.app s) p := by
    rw [← HomologicalComplex.homologyMap_comp, ← NatTrans.comp_app, toLocalization_comp_lift]
  have hq : ∀ s ∈ U, QuasiIso (α₂.app s) := fun s hs ↦ by
    rw [quasiIso_iff]
    intro p
    rw [quasiIsoAt_iff_isIso_homologyMap]
    exact ModuleCat.isIso_of_isLocalizedModule_comp
      (HomologicalComplex.isLocalizedModule_homologyMap 𝒮 (α₁.app s) (h₁ s) p)
      (hcomp s p ▸ h s hs p)
  have : QuasiIso ((totalFunctor hU).map α₂) := quasiIso_mapTotal hU α₂ hq
  have h₂ := isLocalizedModule_homologyMap 𝒮 hU α₁ (fun s _ ↦ h₁ s) n
  rw [show α = α₁ ≫ α₂ from (toLocalization_comp_lift 𝒮 α hunit).symm, Functor.map_comp,
    HomologicalComplex.homologyMap_comp, ModuleCat.hom_comp]
  exact IsLocalizedModule.of_linearEquiv 𝒮 _
    (asIso (HomologicalComplex.homologyMap ((totalFunctor hU).map α₂) n)).toLinearEquiv

variable {E : Type u'} [Category.{v'} E] [Abelian E] {Φ Φ' : E ⥤ Finset ι ⥤ ModuleCat.{v} R}
  [Φ.Additive] [Φ'.Additive]
  [∀ s, PreservesFiniteLimits (Φ ⋙ (evaluation (Finset ι) (ModuleCat.{v} R)).obj s)]
  [∀ s, PreservesFiniteColimits (Φ ⋙ (evaluation (Finset ι) (ModuleCat.{v} R)).obj s)]
  [∀ s, PreservesFiniteLimits (Φ' ⋙ (evaluation (Finset ι) (ModuleCat.{v} R)).obj s)]
  [∀ s, PreservesFiniteColimits (Φ' ⋙ (evaluation (Finset ι) (ModuleCat.{v} R)).obj s)]

/-- **Localisation of the Čech cohomology of a complex.** A transformation of exact functors to
diagrams that localises the values at the cohomology objects localises the Čech cohomology. -/
theorem isLocalizedModule_homologyMap_totalOn (hU : IsUpperFamily U) (τ : Φ ⟶ Φ')
    (hunit : ∀ X s (x : 𝒮), IsUnit (algebraMap R (Module.End R ((Φ'.obj X).obj s)) x))
    (K : CochainComplex E ℤ)
    (h : ∀ s ∈ U, ∀ p, IsLocalizedModule 𝒮 ((τ.app (K.homology p)).app s).hom) (n : ℤ) :
    IsLocalizedModule 𝒮
      (HomologicalComplex.homologyMap ((totalOnMap hU τ).app K) n).hom := by
  refine isLocalizedModule_homologyMap_of_homology 𝒮 hU ((systemMap τ).app K)
    (fun s p ↦ hunit (K.X p) s) (fun s hs p ↦ ?_) n
  let σ := Functor.whiskerRight τ ((evaluation (Finset ι) (ModuleCat.{v} R)).obj s)
  show IsLocalizedModule 𝒮 (ShortComplex.homologyMap ((K.sc p).mapNatTrans σ)).hom
  rw [ShortComplex.homologyMap_mapNatTrans, ModuleCat.hom_comp, ModuleCat.hom_comp]
  have hσ : IsLocalizedModule 𝒮 (σ.app (K.sc p).homology).hom := h s hs p
  let e := ((K.sc p).mapHomologyIso
    (Φ' ⋙ (evaluation (Finset ι) (ModuleCat.{v} R)).obj s)).symm.toLinearEquiv
  let e' := ((K.sc p).mapHomologyIso
    (Φ ⋙ (evaluation (Finset ι) (ModuleCat.{v} R)).obj s)).toLinearEquiv
  have hright := IsLocalizedModule.of_linearEquiv_right 𝒮 (σ.app (K.sc p).homology).hom e'
  exact IsLocalizedModule.of_linearEquiv 𝒮
    ((σ.app (K.sc p).homology).hom ∘ₗ e'.toLinearMap) e

end CategoryTheory.AlternatingCech
