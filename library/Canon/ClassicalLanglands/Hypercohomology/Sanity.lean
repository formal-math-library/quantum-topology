import Canon.ClassicalLanglands.Hypercohomology
import Canon.Lemmas.ClassicalLanglands.SheafCohomology
import Canon.Topology.Sheaves.Constructible
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.Double
import Mathlib.Topology.Sheaves.Skyscraper

/-!
# Tests of hypercohomology

Quasi-isomorphisms give isomorphisms, a complex of injective sheaves computes its own
hypercohomology, `H⁰` of a sheaf is the module of its global sections, negative degrees vanish
for complexes in non-negative degrees, and for one sheaf the hypercohomology is the cohomology
`Sheaf.H` of Mathlib.
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite

universe w u

namespace ClassicalLanglands

variable (k : Type u) [CommRing k] (X : TopCat.{u})

/-- A quasi-isomorphism induces an isomorphism on every hypercohomology module. -/
theorem hypercohomology_map_isIso (n : ℤ)
    {K L : CochainComplex.Plus (TopCat.Sheaf (ModuleCat.{u} k) X)} (f : K ⟶ L)
    [QuasiIso f.hom] : IsIso ((hypercohomology k X n).map f) := by
  let := HasDerivedCategory.standard (TopCat.Sheaf (ModuleCat.{u} k) X)
  have : IsIso (DerivedCategory.Plus.Q.map f) := by
    apply Localization.inverts (DerivedCategory.Plus.Qh) (HomotopyCategory.Plus.quasiIso _)
    rw [HomotopyCategory.Plus.quasiIso_iff]
    intro i
    have e := (HomotopyCategory.homologyFunctorFactors (TopCat.Sheaf (ModuleCat.{u} k) X)
      (ComplexShape.up ℤ) i)
    exact (NatIso.isIso_map_iff e f.hom).2 ((quasiIsoAt_iff_isIso_homologyMap f.hom i).1 inferInstance)
  dsimp only [hypercohomology, Functor.comp_map]
  infer_instance

/-- A bounded below complex of injective sheaves computes its hypercohomology by global
sections. -/
theorem hypercohomology_of_injective (n : ℤ)
    (K : CochainComplex.Plus (InjectiveObject (TopCat.Sheaf (ModuleCat.{u} k) X))) :
    Nonempty ((hypercohomology k X n).obj
        ((InjectiveObject.ι _).mapCochainComplexPlus.obj K) ≅
      (((globalSections k X).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((InjectiveObject.ι _).mapCochainComplexPlus.obj K).obj).homology n) := by
  let := HasDerivedCategory.standard (TopCat.Sheaf (ModuleCat.{u} k) X)
  let := HasDerivedCategory.standard (ModuleCat.{u} k)
  let I := (HomotopyCategory.Plus.quotient _).obj
    ((InjectiveObject.ι (TopCat.Sheaf (ModuleCat.{u} k) X)).mapCochainComplexPlus.obj K)
  exact ⟨(DerivedCategory.Plus.homologyFunctor _ n).mapIso
      (asIso ((globalSections k X).rightDerivedFunctorPlusUnit.app I)).symm ≪≫
    (DerivedCategory.homologyFunctor _ n).mapIso
      ((DerivedCategory.quotientCompQhIso (ModuleCat.{u} k)).app
        (((globalSections k X).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          ((InjectiveObject.ι _).mapCochainComplexPlus.obj K).obj)) ≪≫
    (DerivedCategory.homologyFunctorFactors _ n).app _⟩

/-- For every quasi-isomorphism from `K` to a bounded below complex `I` of injective sheaves,
`Hⁿ(X, K)` is the `n`-th cohomology of `Γ(X, I)`. -/
theorem hypercohomology_of_resolution (n : ℤ)
    {K : CochainComplex.Plus (TopCat.Sheaf (ModuleCat.{u} k) X)}
    (I : CochainComplex.Plus (InjectiveObject (TopCat.Sheaf (ModuleCat.{u} k) X)))
    (f : K ⟶ (InjectiveObject.ι _).mapCochainComplexPlus.obj I) [QuasiIso f.hom] :
    Nonempty ((hypercohomology k X n).obj K ≅
      (((globalSections k X).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((InjectiveObject.ι _).mapCochainComplexPlus.obj I).obj).homology n) := by
  have := hypercohomology_map_isIso k X n f
  obtain ⟨e⟩ := hypercohomology_of_injective k X n I
  exact ⟨asIso ((hypercohomology k X n).map f) ≪≫ e⟩

/-- The sheaf `F`, as a complex in degree `0`. -/
def inDegreeZero (F : TopCat.Sheaf (ModuleCat.{u} k) X) :
    CochainComplex.Plus (TopCat.Sheaf (ModuleCat.{u} k) X) :=
  ⟨(CochainComplex.singleFunctor _ 0).obj F, 0, inferInstance⟩

/-- Below the degrees of the complex the hypercohomology vanishes. -/
theorem isZero_hypercohomology (K : CochainComplex.Plus (TopCat.Sheaf (ModuleCat.{u} k) X))
    (n i : ℤ) [K.obj.IsStrictlyGE n] (hi : i < n) :
    IsZero ((hypercohomology k X i).obj K) := by
  obtain ⟨L, hL, f, hf⟩ := CochainComplex.Plus.exists_quasiIso_injective K n
  have : QuasiIso f.hom := hf
  have := hypercohomology_map_isIso k X i f
  obtain ⟨e⟩ := hypercohomology_of_injective k X i L
  refine IsZero.of_iso ?_ (asIso ((hypercohomology k X i).map f) ≪≫ e)
  have : CochainComplex.IsStrictlyGE
      ((InjectiveObject.ι _).mapCochainComplexPlus.obj L).obj n :=
    (CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff _ (InjectiveObject.ι _) _).2 hL
  exact (HomologicalComplex.exactAt_iff_isZero_homology _ _).1
    (ShortComplex.exact_of_isZero_X₂ _ ((globalSections k X).map_isZero
      (CochainComplex.isZero_of_isStrictlyGE _ n i hi)))

/-- `H⁰` of a sheaf is its module of global sections. -/
theorem hypercohomology_zero (F : TopCat.Sheaf (ModuleCat.{u} k) X) :
    Nonempty ((hypercohomology k X 0).obj (inDegreeZero k X F) ≅ F.presheaf.obj (op ⊤)) := by
  have : (inDegreeZero k X F).obj.IsStrictlyGE 0 := inferInstanceAs
    (CochainComplex.IsStrictlyGE ((CochainComplex.singleFunctor _ 0).obj F) 0)
  obtain ⟨L, hL, f, hf⟩ := CochainComplex.Plus.exists_quasiIso_injective (inDegreeZero k X F) 0
  have hfi : QuasiIso f.hom := hf
  have := hypercohomology_map_isIso k X 0 f
  obtain ⟨e⟩ := hypercohomology_of_injective k X 0 L
  let M := ((InjectiveObject.ι _).mapCochainComplexPlus.obj L).obj
  have hM : M.IsStrictlyGE 0 :=
    (CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff _ (InjectiveObject.ι _) _).2 hL
  let G := ((globalSections k X).mapHomologicalComplex (.up ℤ)).obj M
  have h₁ : M.d (-1) 0 = 0 := (M.isZero_of_isStrictlyGE 0 (-1)).eq_of_src _ _
  have h₂ : G.d (-1) 0 = 0 := by
    change (globalSections k X).map (M.d (-1) 0) = 0
    rw [h₁, Functor.map_zero]
  have : PreservesFiniteLimits (globalSections k X) := by
    have : PreservesFiniteLimits (TopCat.Sheaf.forget (ModuleCat.{u} k) X) :=
      inferInstanceAs (PreservesFiniteLimits (sheafToPresheaf _ _))
    have : PreservesFiniteLimits
        ((evaluation (Opens X)ᵒᵖ (ModuleCat.{u} k)).obj (op ⊤)) :=
      ⟨fun J _ _ => inferInstance⟩
    exact comp_preservesFiniteLimits _ _
  have hk : IsLimit (KernelFork.ofι ((globalSections k X).map (M.iCycles 0)) (by
      rw [← Functor.map_comp, M.iCycles_d, Functor.map_zero]) :
        KernelFork ((globalSections k X).map (M.d 0 1))) :=
    KernelFork.mapIsLimit _ (M.cyclesIsKernel 0 1 (by simp)) _
  exact ⟨asIso ((hypercohomology k X 0).map f) ≪≫ e ≪≫
    (G.isoHomologyπ (-1) 0 (by simp) h₂).symm ≪≫
    IsLimit.conePointUniqueUpToIso (G.cyclesIsKernel 0 1 (by simp)) hk ≪≫
    (globalSections k X).mapIso (M.isoHomologyπ (-1) 0 (by simp) h₁ ≪≫
      (asIso (HomologicalComplex.homologyMap f.hom 0)).symm ≪≫
      HomologicalComplex.singleObjHomologySelfIso _ 0 F)⟩

/-- For one sheaf this is Mathlib's cohomology of sheaves: the hypercohomology of a sheaf of
`k`-modules, as a complex in degree `0`, is the cohomology `Sheaf.H` of the underlying sheaf of
abelian groups. -/
theorem nonempty_hypercohomology_inDegreeZero_addEquiv (F : TopCat.Sheaf (ModuleCat.{u} k) X)
    [HasExt.{w} (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})] (n : ℕ) :
    Nonempty ((hypercohomology k X n).obj (inDegreeZero k X F) ≃+
      CategoryTheory.Sheaf.H ((sheafCompose (Opens.grothendieckTopology X)
        (forget₂ (ModuleCat.{u} k) AddCommGrpCat.{u})).obj F) n) :=
  nonempty_hypercohomology_addEquiv F n

open scoped Classical in
/-- The skyscraper sheaf with fibre `k` has `H⁰ = k`, so hypercohomology need not vanish. -/
theorem hypercohomology_zero_skyscraper (p : X) :
    Nonempty ((hypercohomology k X 0).obj
      (inDegreeZero k X (skyscraperSheaf p (ModuleCat.of k k))) ≅ ModuleCat.of k k) := by
  obtain ⟨e⟩ := hypercohomology_zero k X (skyscraperSheaf p (ModuleCat.of k k))
  exact ⟨e ≪≫ eqToIso (if_pos (Set.mem_univ p))⟩

/-- It agrees with the derived functor of sections over the whole space. -/
theorem hypercohomology_eq_sectionsOver (n : ℤ) :
    letI := HasDerivedCategory.standard (TopCat.Sheaf (ModuleCat.{u} k) X)
    letI := HasDerivedCategory.standard (ModuleCat.{u} k)
    hypercohomology k X n = DerivedCategory.Plus.Q ⋙ TopCat.Sheaf.hypercohomology (R := k) ⊤ ⋙
      DerivedCategory.Plus.homologyFunctor (ModuleCat.{u} k) n := rfl

section Counterexample

open scoped Classical

/-- Three points `a = some true`, `b = some false`, `η = none`, where the non-empty open sets are
those containing `η`. -/
abbrev TwoClosedPoints : Type u := ULift.{u} (Option Bool)

/-- The topology whose non-empty open sets contain `η`. -/
local instance : TopologicalSpace TwoClosedPoints.{u} where
  IsOpen U := U.Nonempty → ⟨none⟩ ∈ U
  isOpen_univ _ := Set.mem_univ _
  isOpen_inter U V hU hV h := ⟨hU (h.mono Set.inter_subset_left), hV (h.mono Set.inter_subset_right)⟩
  isOpen_sUnion S hS h := by
    obtain ⟨x, U, hU, hx⟩ := h
    exact ⟨U, hU, hS U hU ⟨x, hx⟩⟩

/-- The space of two closed points and a common generic point. -/
abbrev threePoints : TopCat.{u} := TopCat.of TwoClosedPoints.{u}

/-- The sheaf with value `k` at the point `p`. -/
abbrev pointSheaf (p : threePoints.{u}) : TopCat.Sheaf (ModuleCat.{u} k) threePoints.{u} :=
  skyscraperSheaf p (ModuleCat.of k k)

theorem none_mem {U : Opens threePoints.{u}} {x : threePoints.{u}} (h : x ∈ U) :
    (⟨none⟩ : threePoints.{u}) ∈ U :=
  U.2 ⟨x, h⟩

/-- Restriction from the generic point to the point `p`. -/
def toPoint (p : threePoints.{u}) : pointSheaf k ⟨none⟩ ⟶ pointSheaf k p :=
  ⟨{ app := fun U =>
      if h : p ∈ U.unop then eqToHom ((if_pos (none_mem h)).trans (if_pos h).symm)
      else ((if_neg h).symm.ndrec terminalIsTerminal).from _
     naturality := fun U V i => by
      by_cases h : p ∈ V.unop
      · have hU : p ∈ U.unop := leOfHom i.unop h
        simp [h, hU, none_mem h]
        exact (eqToHom_trans _ _).trans (eqToHom_trans _ _).symm
      · exact ((if_neg h).symm.ndrec terminalIsTerminal).hom_ext _ _ }⟩

theorem isIso_toPoint {p : threePoints.{u}} {U : Opens threePoints.{u}} (h : p ∈ U) :
    IsIso ((toPoint k p).hom.app (op U)) := by
  have e : (toPoint k p).hom.app (op U) = eqToHom ((if_pos (none_mem h)).trans (if_pos h).symm) :=
    dif_pos h
  rw [e]
  exact (eqToIso ((if_pos (none_mem h)).trans (if_pos h).symm)).isIso_hom

theorem isZero_pointSheaf {p : threePoints.{u}} {U : Opens threePoints.{u}} (h : p ∉ U) :
    IsZero ((pointSheaf k p).presheaf.obj (op U)) :=
  IsZero.of_iso (IsZero.of_iso (isZero_zero _)
    (terminalIsTerminal.uniqueUpToIso HasZeroObject.zeroIsTerminal)) (eqToIso (if_neg h))

/-- The open set of the two points `none` and `some c`. -/
def branch (c : Bool) : Opens threePoints.{u} :=
  ⟨{⟨none⟩, ⟨some c⟩}, fun _ => Or.inl rfl⟩

theorem not_mem_branch (c : Bool) : (⟨some !c⟩ : threePoints.{u}) ∉ branch c := by
  rintro (h | h)
  · simpa using congrArg ULift.down h
  · simpa using congrArg ULift.down h

/-- The map from the sheaf of the generic point to those of the two closed points. -/
abbrev restrictBoth : pointSheaf k (⟨none⟩ : threePoints.{u}) ⟶
    pointSheaf k ⟨some true⟩ ⊞ pointSheaf k ⟨some false⟩ :=
  biprod.lift (toPoint k _) (toPoint k _)

theorem eq_zero_of_toPoint_comp_add {Z : TopCat.Sheaf (ModuleCat.{u} k) threePoints.{u}} (c : Bool)
    (g : pointSheaf k ⟨some c⟩ ⟶ Z) (g' : pointSheaf k ⟨some !c⟩ ⟶ Z)
    (hg : toPoint k ⟨some c⟩ ≫ g + toPoint k ⟨some !c⟩ ≫ g' = 0) : g = 0 := by
  have key : ∀ U : Opens threePoints.{u}, (⟨some !c⟩ : threePoints.{u}) ∉ U →
      g.hom.app (op U) = 0 := by
    intro U hU
    by_cases hc : (⟨some c⟩ : threePoints.{u}) ∈ U
    · have := isIso_toPoint k hc
      have h := NatTrans.congr_app (congrArg (fun f => f.hom) hg) (op U)
      rw [← cancel_epi ((toPoint k ⟨some c⟩).hom.app (op U)), comp_zero]
      change (toPoint k ⟨some c⟩).hom.app (op U) ≫ g.hom.app (op U) +
        (toPoint k ⟨some !c⟩).hom.app (op U) ≫ g'.hom.app (op U) = 0 at h
      rwa [(isZero_pointSheaf k hU).eq_of_tgt ((toPoint k ⟨some !c⟩).hom.app (op U)) 0,
        zero_comp, add_zero] at h
    · exact (isZero_pointSheaf k hc).eq_of_src _ _
  apply CategoryTheory.Sheaf.hom_ext
  ext ⟨U⟩ s
  change g.hom.app (op U) s = 0
  refine Z.eq_of_locally_eq₂ (homOfLE inf_le_left : U ⊓ branch c ⟶ U) (homOfLE inf_le_left :
    U ⊓ branch (!c) ⟶ U) ?_ _ _ ?_ ?_
  · intro x hx
    rcases x with ⟨_ | d⟩
    · exact Or.inl ⟨hx, Or.inl rfl⟩
    · obtain rfl | rfl : d = c ∨ d = !c := by cases d <;> cases c <;> simp
      · exact Or.inl ⟨hx, Or.inr rfl⟩
      · exact Or.inr ⟨hx, Or.inr rfl⟩
  all_goals rw [map_zero]; refine (NatTrans.naturality_apply g.hom _ s).symm.trans ?_
  · rw [key (U ⊓ branch c) fun h => not_mem_branch c h.2]
    rfl
  · have hc : (⟨some c⟩ : threePoints.{u}) ∉ U ⊓ branch (!c) := fun h => by
      exact not_mem_branch (!c) (by rw [Bool.not_not]; exact h.2)
    rw [(isZero_pointSheaf k hc).eq_of_src (g.hom.app (op (U ⊓ branch (!c)))) 0]
    rfl

theorem epi_restrictBoth : Epi (restrictBoth k) := by
  rw [Preadditive.epi_iff_cancel_zero]
  intro Z g hg
  have h : toPoint k (⟨some true⟩ : threePoints.{u}) ≫ biprod.inl ≫ g +
      toPoint k ⟨some false⟩ ≫ biprod.inr ≫ g = 0 := by
    rw [← Category.assoc, ← Category.assoc, ← Preadditive.add_comp, ← biprod.lift_eq]
    exact hg
  apply biprod.hom_ext'
  · rw [comp_zero]
    exact eq_zero_of_toPoint_comp_add k true _ _ h
  · rw [comp_zero]
    exact eq_zero_of_toPoint_comp_add k false _ _ ((add_comm _ _).trans h)

theorem not_epi_sections [Nontrivial k] :
    ¬ Epi ((globalSections k threePoints.{u}).map (restrictBoth k)) := by
  intro hepi
  have ht : (⟨some true⟩ : threePoints.{u}) ∈ (⊤ : Opens threePoints.{u}) := trivial
  have hf : (⟨some false⟩ : threePoints.{u}) ∈ (⊤ : Opens threePoints.{u}) := trivial
  have := isIso_toPoint k ht
  have := isIso_toPoint k hf
  let Γ := globalSections k threePoints.{u}
  have : IsIso (Γ.map (toPoint k ⟨some true⟩)) := isIso_toPoint k ht
  have : IsIso (Γ.map (toPoint k ⟨some false⟩)) := isIso_toPoint k hf
  have h0 : Γ.map (biprod.fst (X := pointSheaf k (⟨some true⟩ : threePoints.{u}))
        (Y := pointSheaf k ⟨some false⟩)) ≫ inv (Γ.map (toPoint k ⟨some true⟩)) -
      Γ.map biprod.snd ≫ inv (Γ.map (toPoint k ⟨some false⟩)) = 0 := by
    rw [← cancel_epi (Γ.map (restrictBoth k)), comp_zero, Preadditive.comp_sub,
      ← Category.assoc, ← Γ.map_comp, biprod.lift_fst, ← Category.assoc, ← Γ.map_comp,
      biprod.lift_snd, IsIso.hom_inv_id, IsIso.hom_inv_id, sub_self]
  have h1 := congrArg (fun f => Γ.map biprod.inl ≫ f) h0
  simp only [Preadditive.comp_sub, ← Category.assoc, ← Γ.map_comp, biprod.inl_fst, biprod.inl_snd,
    Γ.map_id, Γ.map_zero, zero_comp, comp_zero, sub_zero, Category.id_comp] at h1
  have hz : IsZero (Γ.obj (pointSheaf k (⟨none⟩ : threePoints.{u}))) := by
    rw [IsZero.iff_id_eq_zero, ← IsIso.hom_inv_id (Γ.map (toPoint k ⟨some true⟩)), h1, comp_zero]
  exact not_subsingleton k (ModuleCat.subsingleton_of_isZero
    (hz.of_iso (eqToIso (if_pos (Set.mem_univ _)).symm)))

/-- Cohomology of global sections taken degree by degree is not invariant under
quasi-isomorphisms: on this space it turns a quasi-isomorphism into a map that is not an
isomorphism in degree `1`. Hence it differs from `hypercohomology`. -/
theorem exists_quasiIso_not_isIso_sections [Nontrivial k] :
    ∃ (K L : CochainComplex.Plus (TopCat.Sheaf (ModuleCat.{u} k) threePoints.{u})) (f : K ⟶ L),
      QuasiIso f.hom ∧ ¬ IsIso (((globalSections k threePoints.{u}).mapHomologicalComplex
        (ComplexShape.up ℤ) ⋙ HomologicalComplex.homologyFunctor _ _ 1).map f.hom) := by
  have := epi_restrictBoth k
  let φ := restrictBoth.{u} k
  let L : CochainComplex (TopCat.Sheaf (ModuleCat.{u} k) threePoints.{u}) ℤ :=
    HomologicalComplex.double φ (c := ComplexShape.up ℤ)
    (show (ComplexShape.up ℤ).Rel 0 1 from zero_add 1)
  let e₀ : L.X 0 ≅ _ := HomologicalComplex.doubleXIso₀ φ _
  let e₁ : L.X 1 ≅ _ := HomologicalComplex.doubleXIso₁ φ _ zero_ne_one
  have hd : L.d 0 1 = e₀.hom ≫ φ ≫ e₁.inv := HomologicalComplex.double_d φ _ zero_ne_one
  let f : (CochainComplex.singleFunctor _ 0).obj (kernel φ) ⟶ L :=
    HomologicalComplex.mkHomFromSingle (kernel.ι φ ≫ e₀.inv) fun j hj => by
      obtain rfl : (1 : ℤ) = j := by simpa using hj
      simp [hd, kernel.condition_assoc]
  have hL : L.IsStrictlyGE 0 := by
    rw [CochainComplex.isStrictlyGE_iff]
    exact fun i hi => HomologicalComplex.isZero_double_X φ _ i (by lia) (by lia)
  have hq : QuasiIso f := by
    refine ⟨fun i => ?_⟩
    by_cases h0 : i = 0
    · subst h0
      rw [quasiIsoAt_iff' f (-1) 0 1 (by simp) (by simp), ShortComplex.quasiIso_iff_of_zeros]
      · refine ⟨?_, ?_⟩
        · refine ShortComplex.exact_of_iso (ShortComplex.isoMk
            (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (kernel φ)).symm e₀.symm
            e₁.symm ?_ ?_) (ShortComplex.exact_of_f_is_kernel
              (ShortComplex.mk (kernel.ι φ) φ (kernel.condition φ)) (kernelIsKernel φ))
          · simp [f]
            exact Iso.inv_hom_id_assoc _ _
          · change e₀.inv ≫ L.d 0 1 = φ ≫ e₁.inv
            rw [hd, Iso.inv_hom_id_assoc]
        · change Mono (f.f 0)
          have : f.f 0 = (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (kernel φ)).hom ≫
              kernel.ι φ ≫ e₀.inv := by
            simp [f]
            rfl
          rw [this]
          have : Mono (kernel.ι φ ≫ e₀.inv) := mono_comp _ _
          exact mono_comp' (SplitMono.mono ⟨(HomologicalComplex.singleObjXSelf
            (ComplexShape.up ℤ) 0 (kernel φ)).inv, Iso.hom_inv_id _⟩) this
      · rfl
      · rfl
      · exact (L.isZero_of_isStrictlyGE 0 (-1)).eq_of_src _ _
    · refine (quasiIsoAt_iff_exactAt f i (HomologicalComplex.exactAt_single_obj _ _ _ _ h0)).2 ?_
      by_cases h1 : i = 1
      · subst h1
        rw [HomologicalComplex.exactAt_iff' _ 0 1 2 (by simp) (by simp),
          ShortComplex.exact_iff_epi _ (HomologicalComplex.double_d_eq_zero₀ φ (c := ComplexShape.up ℤ) (zero_add 1) 1 2
            one_ne_zero)]
        change Epi (L.d 0 1)
        rw [hd]
        infer_instance
      · exact ShortComplex.exact_of_isZero_X₂ (L.sc i)
          (HomologicalComplex.isZero_double_X φ (c := ComplexShape.up ℤ) (zero_add 1) i h0 h1)
  refine ⟨⟨_, 0, inferInstance⟩, ⟨L, 0, hL⟩, ObjectProperty.homMk f, hq, fun hiso => ?_⟩
  let Γ := globalSections k threePoints.{u}
  have hK : IsZero (((Γ.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      ((CochainComplex.singleFunctor _ 0).obj (kernel φ))).homology 1) :=
    (HomologicalComplex.exactAt_iff_isZero_homology _ _).1 (ShortComplex.exact_of_isZero_X₂ _
      (Γ.map_isZero (HomologicalComplex.isZero_single_obj_X _ _ _ _ one_ne_zero)))
  have hL1 := hK.of_iso (@asIso _ _ _ _ (((globalSections k threePoints.{u}).mapHomologicalComplex
    (ComplexShape.up ℤ) ⋙ HomologicalComplex.homologyFunctor _ _ 1).map f) hiso).symm
  have hex := (HomologicalComplex.exactAt_iff_isZero_homology _ _).2 hL1
  rw [HomologicalComplex.exactAt_iff' _ 0 1 2 (by simp) (by simp),
    ShortComplex.exact_iff_epi _ (by
      change Γ.map (L.d 1 2) = 0
      rw [HomologicalComplex.double_d_eq_zero₀ φ (c := ComplexShape.up ℤ) (zero_add 1) 1 2
            one_ne_zero, Γ.map_zero])] at hex
  change Epi (Γ.map (L.d 0 1)) at hex
  rw [hd, Γ.map_comp, Γ.map_comp] at hex
  have := epi_of_epi (Γ.map e₀.hom) (Γ.map φ ≫ Γ.map e₁.inv)
  apply not_epi_sections k
  have e : (Γ.map φ ≫ Γ.map e₁.inv) ≫ Γ.map e₁.hom = Γ.map φ := by
    rw [Category.assoc, ← Γ.map_comp, e₁.inv_hom_id, Γ.map_id, Category.comp_id]
  change Epi (Γ.map φ)
  rw [← e]
  exact epi_comp _ _

end Counterexample

end ClassicalLanglands

end
