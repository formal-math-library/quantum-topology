import Canon.Lemmas.ClassicalLanglands.Hypercohomology.Flasque
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.CategoryTheory.Abelian.Injective.Ext
import Mathlib.CategoryTheory.Abelian.Injective.Resolution
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic

/-!
# Hypercohomology and the cohomology of sheaves in Mathlib

Mathlib defines the cohomology `Sheaf.H` of a sheaf of abelian groups as a group of extensions of
the constant sheaf `ℤ`. For a sheaf `F` of `k`-modules on a topological space, seen as a complex in
degree `0`, the hypercohomology is the cohomology of the underlying sheaf of abelian groups: an
injective resolution of `F` is a flasque resolution of the underlying sheaf, and flasque sheaves are
adapted to global sections.

## Main results

* `CategoryTheory.Functor.IsAcyclicClass.nonempty_homology_iso`: complexes with terms in an adapted
  class, quasi-isomorphic to one complex, have images with the same cohomology.
* `CategoryTheory.InjectiveResolution.nonempty_homology_addEquiv_ext`: `Ext` through the values of a
  representable functor on an injective resolution.
* `ClassicalLanglands.nonempty_hypercohomology_addEquiv`: the comparison with `Sheaf.H`.
-/

noncomputable section

universe w v v' u u'

open CategoryTheory Limits TopologicalSpace Opposite

namespace CategoryTheory.Functor.IsAcyclicClass

variable {C : Type u} [Category.{v} C] [Abelian C] {D : Type u'} [Category.{v'} D] [Abelian D]
  {F : C ⥤ D} [F.Additive] [PreservesFiniteLimits F] [EnoughInjectives C] {P : ObjectProperty C}

/-- Two bounded below complexes with terms in the class that are quasi-isomorphic to one complex
have images with the same cohomology. -/
theorem nonempty_homology_iso (hP : F.IsAcyclicClass P) {M K L : CochainComplex.Plus C}
    (f : M ⟶ K) (g : M ⟶ L) [QuasiIso f.hom] [QuasiIso g.hom] (hK : ∀ n, P (K.obj.X n))
    (hL : ∀ n, P (L.obj.X n)) (n : ℤ) :
    Nonempty (((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K.obj).homology n ≅
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj L.obj).homology n) := by
  let := HasDerivedCategory.standard C
  let := HasDerivedCategory.standard D
  have hQ {N : CochainComplex.Plus C} (h : M ⟶ N) [QuasiIso h.hom] :
      IsIso (DerivedCategory.Plus.Q.map h) :=
    Localization.inverts DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso C) _
      ((HomotopyCategory.quotient_map_mem_quasiIso_iff _).2 ‹_›)
  have e (N : CochainComplex.Plus C) (hN : ∀ n, P (N.obj.X n)) :
      Nonempty ((DerivedCategory.Plus.Q ⋙ F.rightDerivedFunctorPlus ⋙
        DerivedCategory.Plus.homologyFunctor D n).obj N ≅
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj N.obj).homology n) := by
    have := hP.isIso_rightDerivedFunctorPlusUnit_app N hN
    exact ⟨(DerivedCategory.Plus.homologyFunctor _ n).mapIso (asIso
        (F.rightDerivedFunctorPlusUnit.app ((HomotopyCategory.Plus.quotient _).obj N))).symm ≪≫
      (DerivedCategory.homologyFunctor _ n).mapIso ((DerivedCategory.quotientCompQhIso D).app _) ≪≫
      (DerivedCategory.homologyFunctorFactors _ n).app _⟩
  obtain ⟨eK⟩ := e K hK
  obtain ⟨eL⟩ := e L hL
  have := hQ f
  have := hQ g
  exact ⟨eK.symm ≪≫ (F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D n).mapIso
    ((asIso (DerivedCategory.Plus.Q.map f)).symm ≪≫ asIso (DerivedCategory.Plus.Q.map g)) ≪≫ eL⟩

end CategoryTheory.Functor.IsAcyclicClass

namespace CategoryTheory.InjectiveResolution

open CochainComplex HomComplex Abelian

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] {X Y : C}

/-- If the additive functor `G` is represented by `X`, then `Extⁿ(X, Y)` is the cohomology of the
values of `G` on an injective resolution of `Y`. -/
theorem nonempty_homology_addEquiv_ext (R : InjectiveResolution Y) (G : C ⥤ AddCommGrpCat.{v'})
    [G.Additive] (α : ∀ Z, G.obj Z ≃+ (X ⟶ Z))
    (hα : ∀ {Z Z' : C} (g : Z ⟶ Z') (s : G.obj Z), α Z' (G.map g s) = α Z s ≫ g) (n : ℕ) :
    Nonempty (((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj R.cochainComplex).homology n ≃+
      Ext X Y n) := by
  let K := (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj R.cochainComplex
  let S := K.sc' ((n : ℤ) - 1) n (n + 1)
  have hS (s : G.obj (R.cochainComplex.X n)) :
      s ∈ S.g.hom.ker ↔ α _ s ≫ R.cochainComplex.d n (n + 1) = 0 := by
    rw [← hα]
    exact (map_eq_zero_iff _ (α _).injective).symm
  let φ : S.g.hom.ker →+ CohomologyClass ((singleFunctor C 0).obj X) R.cochainComplex n :=
    AddMonoidHom.mk' (fun s => .mk (Cocycle.fromSingleMk (α _ s.1) (zero_add _) _ rfl
      ((hS _).1 s.2))) fun s t => by
        rw [← CohomologyClass.mk_add, ← Cocycle.fromSingleMk_add]
        congr 2
        exact map_add (α _) s.1 t.1
  have hφ : Function.Surjective φ := by
    intro x
    obtain ⟨x, rfl⟩ := x.mk_surjective
    obtain ⟨f, hf, rfl⟩ := Cocycle.fromSingleMk_surjective x n (zero_add _) _ rfl
    refine ⟨⟨(α _).symm f, (hS _).2 (by rwa [AddEquiv.apply_symm_apply])⟩, ?_⟩
    change CohomologyClass.mk (Cocycle.fromSingleMk (α _ ((α _).symm f)) _ _ _ _) = _
    congr 2
    exact (α _).apply_symm_apply f
  have hk : S.abToCycles.range = φ.ker := by
    ext s
    refine Iff.trans ?_ ((CohomologyClass.mk_eq_zero_iff _).trans
      (Cocycle.fromSingleMk_mem_coboundaries_iff _ _ _ _ _ ((n : ℤ) - 1) (by simp))).symm
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨α _ t, (hα _ _).symm⟩
    · rintro ⟨g, hg⟩
      refine ⟨(α _).symm g, Subtype.ext ((α _).injective ((hα _ _).trans ?_))⟩
      rw [AddEquiv.apply_symm_apply]
      exact hg
  exact ⟨(K.homologyIsoSc' _ _ _ (by simp) (by simp) ≪≫
    S.abHomologyIso).addCommGroupIsoToAddEquiv.trans
      ((QuotientAddGroup.quotientAddEquivOfEq hk).trans
        ((QuotientAddGroup.quotientKerEquivOfSurjective φ hφ).trans
          R.extAddEquivCohomologyClass.symm))⟩

end CategoryTheory.InjectiveResolution

namespace ClassicalLanglands

variable {k : Type u} [CommRing k] {X : TopCat.{u}}

variable (X) in
/-- The category of sheaves of abelian groups on `X`, as a category of sheaves on a site. -/
abbrev AbelianSheaf : Type (u + 1) :=
  CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}

variable (X) in
/-- The sections of sheaves of abelian groups, as a functor of the open set. -/
abbrev abelianSections : (Opens X)ᵒᵖ ⥤ AbelianSheaf X ⥤ AddCommGrpCat.{u} :=
  sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{u}

instance additive_abelianSections (U : (Opens X)ᵒᵖ) : ((abelianSections X).obj U).Additive where
  map_add := by intros; rfl

instance preservesFiniteLimits_abelianSections (U : (Opens X)ᵒᵖ) :
    PreservesFiniteLimits ((abelianSections X).obj U) :=
  inferInstanceAs (PreservesFiniteLimits
    (sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} ⋙ (evaluation _ _).obj U))

/-- An injective sheaf of abelian groups is flasque: for `V ≤ U` the map of the free abelian sheaves
on `V` and on `U` is a monomorphism. -/
theorem isFlasque_of_injective (F : AbelianSheaf X) [Injective F] : TopCat.Sheaf.IsFlasque F := by
  refine ⟨fun {U V} i => (AddCommGrpCat.epi_iff_surjective _).2 fun s => ?_⟩
  let P : Opens X ⥤ TopCat.Presheaf AddCommGrpCat.{u} X :=
    yoneda ⋙ (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.free
  let e (W : Opens X) : (P.obj W ⟶ F.obj) ≃ F.obj.obj (op W) :=
    ((AddCommGrpCat.adj.whiskerRight _).homEquiv (yoneda.obj W) F.obj).trans yonedaEquiv
  have he : ∀ (φ : P.obj U.unop ⟶ F.obj),
      e V.unop (P.map i.unop ≫ φ) = F.obj.map i (e U.unop φ) := fun φ =>
    (congrArg yonedaEquiv ((AddCommGrpCat.adj.whiskerRight (Opens X)ᵒᵖ).homEquiv_naturality_left
      (yoneda.map i.unop) φ)).trans (yonedaEquiv_naturality _ i.unop).symm
  let adj := sheafificationAdjunction (Opens.grothendieckTopology X) AddCommGrpCat.{u}
  have : Mono (P.map i.unop) := by
    have : ∀ W, Mono ((P.map i.unop).app W) := fun W =>
      inferInstanceAs (Mono (AddCommGrpCat.free.map ((yoneda.map i.unop).app W)))
    exact NatTrans.mono_of_mono_app _
  let φ : (presheafToSheaf _ _).obj (P.obj V.unop) ⟶ F := (adj.homEquiv _ _).symm ((e _).symm s)
  let ψ := Injective.factorThru φ ((presheafToSheaf _ _).map (P.map i.unop))
  refine ⟨e _ (adj.homEquiv _ _ ψ), ?_⟩
  rw [← he]
  refine (congrArg (e V.unop) (adj.homEquiv_naturality_left (P.map i.unop) ψ).symm).trans ?_
  rw [Injective.comp_factorThru]
  exact (congrArg (e _) ((adj.homEquiv _ _).apply_symm_apply _)).trans ((e _).apply_symm_apply s)

/-- Flasque sheaves of abelian groups are adapted to global sections. -/
theorem isAcyclicClass_abelianSections (W : (Opens X)ᵒᵖ) :
    ((abelianSections X).obj W).IsAcyclicClass fun F => TopCat.Sheaf.IsFlasque F where
  of_isZero {F} hF := ⟨fun {U V} i =>
    (((abelianSections X).obj V).map_isZero hF).epi (((abelianSections X).map i).app F)⟩
  of_injective F _ := isFlasque_of_injective F
  of_iso {F G} e hF := ⟨fun {U V} i => by
    have : Epi (((abelianSections X).map i).app F) := hF.epi i
    have h : ((abelianSections X).map i).app G = ((abelianSections X).obj U).map e.inv ≫
        ((abelianSections X).map i).app F ≫ ((abelianSections X).obj V).map e.hom := by
      rw [← ((abelianSections X).map i).naturality, ← Functor.map_comp_assoc, e.inv_hom_id,
        CategoryTheory.Functor.map_id, Category.id_comp]
    change Epi (((abelianSections X).map i).app G)
    rw [h]
    infer_instance⟩
  biprod {F G} hF hG := ⟨fun {U V} i => by
    have : Epi (((abelianSections X).map i).app F) := hF.epi i
    have : Epi (((abelianSections X).map i).app G) := hG.epi i
    change Epi (((abelianSections X).map i).app (F ⊞ G))
    rw [Preadditive.epi_iff_cancel_zero]
    intro Z g hg
    have h (A : AbelianSheaf X) (j : A ⟶ F ⊞ G) [Epi (((abelianSections X).map i).app A)] :
        ((abelianSections X).obj V).map j ≫ g = 0 := by
      rw [← cancel_epi (((abelianSections X).map i).app A), comp_zero, ← Category.assoc,
        ← ((abelianSections X).map i).naturality, Category.assoc, hg, comp_zero]
    rw [← Category.id_comp g, ← ((abelianSections X).obj V).map_id, ← biprod.total,
      Functor.map_add, Preadditive.add_comp, Functor.map_comp, Functor.map_comp, Category.assoc,
      Category.assoc, h, h, comp_zero, comp_zero, add_zero]⟩
  epi_map {S} hS h := by
    have : TopCat.Sheaf.IsFlasque S.X₁ := h
    exact TopCat.Sheaf.IsFlasque.epi_of_shortExact hS
  of_shortExact {S} hS h₁ h₂ := by
    have : TopCat.Sheaf.IsFlasque S.X₁ := h₁
    have : TopCat.Sheaf.IsFlasque S.X₂ := h₂
    exact TopCat.Sheaf.IsFlasque.of_shortExact_of_isFlasque₁₂ hS

/-- Global sections are the morphisms out of the constant sheaf `ℤ`. -/
def constantHomEquiv (F : AbelianSheaf X) : ((abelianSections X).obj (op ⊤)).obj F ≃+
    ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
      (AddCommGrpCat.of (ULift ℤ)) ⟶ F) :=
  (((constantSheafAdj _ AddCommGrpCat.{u} isTerminalTop).homAddEquiv _ F).trans
    (AddCommGrpCat.uliftZMultiplesAddEquiv _)).symm

theorem constantHomEquiv_map {F G : AbelianSheaf X} (g : F ⟶ G)
    (s : ((abelianSections X).obj (op ⊤)).obj F) :
    constantHomEquiv G (((abelianSections X).obj (op ⊤)).map g s) = constantHomEquiv F s ≫ g := by
  obtain ⟨f, rfl⟩ := (constantHomEquiv F).symm.surjective s
  rw [AddEquiv.apply_symm_apply]
  refine (AddEquiv.symm_apply_eq (constantHomEquiv G).symm).2 ?_
  exact (congrArg (AddCommGrpCat.uliftZMultiplesAddEquiv _)
    ((constantSheafAdj (Opens.grothendieckTopology X) AddCommGrpCat.{u}
      isTerminalTop).homEquiv_naturality_right f g)).symm

variable (k X) in
/-- The underlying sheaf of abelian groups of a sheaf of `k`-modules. -/
abbrev underlyingAbelianSheaf : TopCat.Sheaf (ModuleCat.{u} k) X ⥤ AbelianSheaf X :=
  sheafCompose _ (forget₂ (ModuleCat.{u} k) AddCommGrpCat.{u})

instance additive_underlyingAbelianSheaf : (underlyingAbelianSheaf k X).Additive where
  map_add := by intros; rfl

instance preservesHomology_underlyingAbelianSheaf : (underlyingAbelianSheaf k X).PreservesHomology :=
  ((underlyingAbelianSheaf k X).exact_tfae.out 0 2).1 fun _ hS => shortExact_map_toAbelianSheaf hS

/-- A quasi-isomorphism induces an isomorphism on hypercohomology. -/
theorem isIso_hypercohomology_map {K L : CochainComplex.Plus (TopCat.Sheaf (ModuleCat.{u} k) X)}
    (f : K ⟶ L) [QuasiIso f.hom] (n : ℤ) : IsIso ((hypercohomology k X n).map f) := by
  let := HasDerivedCategory.standard (TopCat.Sheaf (ModuleCat.{u} k) X)
  have : IsIso (DerivedCategory.Plus.Q.map f) :=
    Localization.inverts DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso _) _
      ((HomotopyCategory.quotient_map_mem_quasiIso_iff _).2 ‹_›)
  dsimp only [hypercohomology, Functor.comp_map]
  infer_instance

/-- **The hypercohomology of one sheaf is Mathlib's sheaf cohomology.** For a sheaf `F` of
`k`-modules, as a complex in degree `0`, it is the cohomology `Sheaf.H` of the underlying sheaf of
abelian groups. -/
theorem nonempty_hypercohomology_addEquiv (F : TopCat.Sheaf (ModuleCat.{u} k) X)
    [HasExt.{w} (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})] (n : ℕ) :
    Nonempty ((hypercohomology k X n).obj
      ⟨(CochainComplex.singleFunctor _ 0).obj F, 0, inferInstance⟩ ≃+
      CategoryTheory.Sheaf.H ((sheafCompose (Opens.grothendieckTopology X)
        (forget₂ (ModuleCat.{u} k) AddCommGrpCat.{u})).obj F) n) := by
  let F' : AbelianSheaf X := (underlyingAbelianSheaf k X).obj F
  let K : CochainComplex.Plus (TopCat.Sheaf (ModuleCat.{u} k) X) :=
    ⟨(CochainComplex.singleFunctor _ 0).obj F, 0, inferInstance⟩
  obtain ⟨L, -, f, hf⟩ := CochainComplex.Plus.exists_quasiIso_injective K 0
  have hf' : QuasiIso f.hom := hf
  let I := (InjectiveObject.ι (TopCat.Sheaf (ModuleCat.{u} k) X)).mapCochainComplexPlus.obj L
  have hI (i : ℤ) : TopCat.Sheaf.IsFlasque (I.obj.X i) := by
    have : Injective (I.obj.X i) := (L.obj.X i).property
    exact isAcyclicClass_isFlasque.of_injective (I.obj.X i)
  have := isIso_hypercohomology_map f n
  obtain ⟨e₁⟩ := nonempty_hypercohomologyIso_of_isFlasque I hI n
  let R : InjectiveResolution F' := injectiveResolution F'
  obtain ⟨e₄⟩ := R.nonempty_homology_addEquiv_ext ((abelianSections X).obj (op ⊤)) constantHomEquiv
    constantHomEquiv_map n
  let M : CochainComplex.Plus (AbelianSheaf X) :=
    ⟨(CochainComplex.singleFunctor _ 0).obj F', 0, inferInstance⟩
  let R' : CochainComplex.Plus (AbelianSheaf X) := ⟨R.cochainComplex, 0, inferInstance⟩
  let e₀ := (HomologicalComplex.singleMapHomologicalComplex (underlyingAbelianSheaf k X)
    (ComplexShape.up ℤ) 0).app F
  let f' : M ⟶ (underlyingAbelianSheaf k X).mapCochainComplexPlus.obj I := ObjectProperty.homMk
    (e₀.inv ≫ ((underlyingAbelianSheaf k X).mapHomologicalComplex _).map f.hom)
  let g' : M ⟶ R' := ObjectProperty.homMk R.ι'
  have : QuasiIso f'.hom := by
    have h : QuasiIso (((underlyingAbelianSheaf k X).mapHomologicalComplex
        (ComplexShape.up ℤ)).map f.hom) := inferInstance
    have h' : QuasiIso e₀.inv := inferInstance
    exact (quasiIso_iff_comp_left e₀.inv _).2 h
  have : QuasiIso g'.hom := inferInstanceAs (QuasiIso R.ι')
  obtain ⟨e₃⟩ := (isAcyclicClass_abelianSections (X := X) (op ⊤)).nonempty_homology_iso f' g'
    (fun i => ⟨fun j => (AddCommGrpCat.epi_iff_surjective _).2
      ((ModuleCat.epi_iff_surjective _).1 ((hI i).epi j))⟩)
    (fun i => isFlasque_of_injective (R.cochainComplex.X i)) n
  let G := forget₂ (ModuleCat.{u} k) AddCommGrpCat.{u}
  let A := ((globalSections k X).mapHomologicalComplex (ComplexShape.up ℤ)).obj I.obj
  let e₂ : G.obj (A.homology n) ≅ ((((abelianSections X).obj (op ⊤)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj ((underlyingAbelianSheaf k X).mapCochainComplexPlus.obj
        I).obj).homology n :=
    ((A.sc n).mapHomologyIso G).symm
  exact ⟨(G.mapIso (asIso ((hypercohomology k X n).map f) ≪≫ e₁) ≪≫ e₂ ≪≫
    e₃).addCommGroupIsoToAddEquiv.trans e₄⟩

end ClassicalLanglands

end
