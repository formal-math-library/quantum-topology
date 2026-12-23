import Canon.Lemmas.Algebra.SimplicialModules.Grothendieck
import Canon.Lemmas.Algebra.SimplicialModules.HomotopyConstant
import Canon.Lemmas.LanglandsStatement.Whittaker.DerivedPresentation
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Colimits

/-!
# The free module of rank one over a simplicial ring in the derived category

Maps out of the free module of rank one over a simplicial ring are the elements of level zero, so
it is projective and, in the derived category of simplicial modules, compact.  An object whose
homology has bijective operators is zero as soon as it receives no nonzero map from its shifts,
and these objects are closed under coproducts.

## Main results

* `SimplicialDifferential.factorsFiniteSums_unit`.
* `SimplicialDifferential.HasBijectiveOperators.sigma`.
* `SimplicialDifferential.isZero_of_unit_shift`.
-/

universe w' u

open CategoryTheory Opposite Limits Simplicial ZeroObject
open CategoryTheory.Triangulated.CompactThick

noncomputable section

namespace SimplicialDifferential

section Unit

variable {R : SimplexCategoryᵒᵖ ⥤ RingCat.{u}}

/-- Maps out of the free module of rank one agree when they agree at the one of level zero. -/
theorem unit_hom_ext {M : PresheafOfModules.{u} R} {f g : PresheafOfModules.unit R ⟶ M}
    (h : f.app (op ⦋0⦌) (1 : R.obj (op ⦋0⦌)) = g.app (op ⦋0⦌) (1 : R.obj (op ⦋0⦌))) : f = g := by
  refine PresheafOfModules.hom_ext fun p => ModuleCat.hom_ext (LinearMap.ext_ring ?_)
  let θ : op ⦋0⦌ ⟶ p := (SimplexCategory.const p.unop ⦋0⦌ 0).op
  have key : ∀ φ : PresheafOfModules.unit R ⟶ M,
      φ.app p (1 : R.obj p) = M.map θ (φ.app (op ⦋0⦌) (1 : R.obj (op ⦋0⦌))) := fun φ =>
    (congrArg (φ.app p) (PresheafOfModules.unit_map_one R θ).symm).trans
      (PresheafOfModules.naturality_apply φ θ _)
  exact (key f).trans ((congrArg (M.map θ) h).trans (key g).symm)

/-- An element of level zero is a map out of the free module of rank one. -/
theorem exists_unit_hom (M : PresheafOfModules.{u} R) (x : M.obj (op ⦋0⦌)) :
    ∃ f : PresheafOfModules.unit R ⟶ M, f.app (op ⦋0⦌) (1 : R.obj (op ⦋0⦌)) = x := by
  refine ⟨(PresheafOfModules.unitHomEquiv M).symm (PresheafOfModules.sectionsMk
    (fun p => M.map (SimplexCategory.const p.unop ⦋0⦌ 0).op x) fun p q f => ?_), ?_⟩
  · exact (M.map_comp_apply _ f x).symm.trans
      (M.congr_map_apply (Quiver.Hom.unop_inj (Subsingleton.elim _ _)) x)
  · refine (one_smul _ _).trans ?_
    have h₀ : (SimplexCategory.const (op ⦋0⦌).unop ⦋0⦌ 0).op = 𝟙 (op ⦋0⦌) :=
      Quiver.Hom.unop_inj (Subsingleton.elim _ _)
    exact (M.congr_map_apply h₀ x).trans (ConcreteCategory.congr_hom (M.map_id (op ⦋0⦌)) x)

/-- The free module of rank one is projective. -/
theorem projective_unit : Projective (PresheafOfModules.unit R) where
  factors {E X} f e _ := by
    have : Epi (e.app (op ⦋0⦌)) := inferInstance
    obtain ⟨y, hy⟩ :=
      (ModuleCat.epi_iff_surjective (e.app (op ⦋0⦌))).1 this (f.app (op ⦋0⦌) (1 : R.obj (op ⦋0⦌)))
    obtain ⟨g, hg⟩ := exists_unit_hom E y
    exact ⟨g, unit_hom_ext ((congrArg (e.app (op ⦋0⦌)) hg).trans hy)⟩

variable [IsGrothendieckAbelian.{u} (PresheafOfModules.{u} R)]
  [HasDerivedCategory.{w'} (PresheafOfModules.{u} R)]

/-- **The free module of rank one is compact.** -/
theorem factorsFiniteSums_unit :
    factorsFiniteSums.{u} (DerivedCategory (PresheafOfModules.{u} R))
      ((DerivedCategory.singleFunctor (PresheafOfModules.{u} R) 0).obj
        (PresheafOfModules.unit R)) := fun J Y _ f => by
  classical
  have := projective_unit (R := R)
  let H := DerivedCategory.homologyFunctor (PresheafOfModules.{u} R) 0
  let H₀ := H ⋙ PresheafOfModules.evaluation R (op ⦋0⦌)
  let e := DerivedCategory.singleHomologyIso (PresheafOfModules.unit R)
  let φ := e.inv ≫ H.map f
  let x : H₀.obj (∐ Y) := φ.app (op ⦋0⦌) (1 : R.obj (op ⦋0⦌))
  have key : ∃ s : Finset J, H₀.map (sigmaRestrict Y s) x = x := by
    let S : Submodule (R.obj (op ⦋0⦌)) (H₀.obj (∐ Y)) :=
      ⨆ j, LinearMap.range (H₀.map (Sigma.ι Y j)).hom
    have hS : S = ⊤ := by
      have hq : ModuleCat.ofHom S.mkQ = 0 :=
        (isColimitOfPreserves H₀ (coproductIsCoproduct Y)).hom_ext fun ⟨j⟩ => by
          rw [comp_zero]
          exact ModuleCat.hom_ext (LinearMap.ext fun y => (Submodule.Quotient.mk_eq_zero _).2
            (Submodule.mem_iSup_of_mem j ⟨y, rfl⟩))
      refine eq_top_iff.2 fun y _ => ?_
      exact (Submodule.Quotient.mk_eq_zero S).1
        (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hq) y)
    obtain ⟨s, hs⟩ := Submodule.mem_iSup_iff_exists_finset.1 (hS ▸ Submodule.mem_top : x ∈ S)
    refine ⟨s, ?_⟩
    have hle : (⨆ j ∈ s, LinearMap.range (H₀.map (Sigma.ι Y j)).hom) ≤
        LinearMap.eqLocus (H₀.map (sigmaRestrict Y s)).hom LinearMap.id := by
      refine iSup₂_le fun j hj => ?_
      rintro _ ⟨y, rfl⟩
      show (H₀.map (Sigma.ι Y j) ≫ H₀.map (sigmaRestrict Y s)).hom y = _
      rw [← Functor.map_comp, ι_sigmaRestrict_of_mem Y hj]
      rfl
    exact hle hs
  obtain ⟨s, hs⟩ := key
  refine ⟨s, (DerivedCategory.existsUnique_map_homologyFunctor φ).unique (unit_hom_ext ?_) rfl⟩
  rw [Functor.map_comp, ← Category.assoc]
  exact hs

end Unit

variable {A : SimplicialObject CommRingCat.{u}}

/-- **Presheaves with bijective operators are closed under coproducts.** -/
theorem HasBijectiveOperators.sigma {J : Type u}
    {M : J → PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)}
    (h : ∀ j, HasBijectiveOperators (M j)) : HasBijectiveOperators (∐ M) := by
  intro p p' θ
  let T := PresheafOfModules.toPresheaf.{u} (A ⋙ forget₂ CommRingCat RingCat)
  let τ := Functor.whiskerLeft T ((CategoryTheory.evaluation SimplexCategoryᵒᵖ Ab.{u}).map θ)
  have : ∀ j, IsIso (τ.app ((Discrete.functor M).obj j)) := fun j =>
    (ConcreteCategory.isIso_iff_bijective _).2 (h j.as θ)
  let e : Discrete.functor M ⋙ T ⋙ (CategoryTheory.evaluation _ _).obj p ≅
      Discrete.functor M ⋙ T ⋙ (CategoryTheory.evaluation _ _).obj p' :=
    Discrete.natIso fun j => asIso (τ.app ((Discrete.functor M).obj j))
  have h₁ := isColimitOfPreserves (T ⋙ (CategoryTheory.evaluation _ _).obj p) (coproductIsCoproduct M)
  have h₂ := isColimitOfPreserves (T ⋙ (CategoryTheory.evaluation _ _).obj p')
    (coproductIsCoproduct M)
  have he : (h₁.coconePointsIsoOfNatIso h₂ e).hom = τ.app (∐ M) := h₁.hom_ext fun j => by
    rw [IsColimit.comp_coconePointsIsoOfNatIso_hom]
    exact (τ.naturality (Sigma.ι M j.as)).symm
  have : IsIso (τ.app (∐ M)) := he ▸ inferInstance
  exact ConcreteCategory.bijective_of_isIso (τ.app (∐ M))

variable [HasDerivedCategory.{w'} (PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat))]

/-- **An object with homotopy-constant homology that receives no nonzero map from a shift of the
free module of rank one is zero.** -/
theorem isZero_of_unit_shift
    {X : DerivedCategory (PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat))}
    (hX : ∀ i, HasBijectiveOperators ((DerivedCategory.homologyFunctor _ i).obj X))
    (h : ∀ (n : ℤ) (f : ((DerivedCategory.singleFunctor _ 0).obj
      (PresheafOfModules.unit (A ⋙ forget₂ CommRingCat RingCat)))⟦n⟧ ⟶ X), f = 0) : IsZero X := by
  let R := A ⋙ forget₂ CommRingCat RingCat
  let H := DerivedCategory.homologyFunctor (PresheafOfModules.{u} R) 0
  have := projective_unit (R := R)
  have h₀ : ∀ n : ℤ, Subsingleton ((H.obj (X⟦n⟧)).obj (op ⦋0⦌)) := fun n => by
    suffices ∀ c : (H.obj (X⟦n⟧)).obj (op ⦋0⦌), c = 0 from
      ⟨fun a b => (this a).trans (this b).symm⟩
    intro c
    obtain ⟨φ, hφ⟩ := exists_unit_hom (H.obj (X⟦n⟧)) c
    obtain ⟨g, hg, -⟩ := DerivedCategory.existsUnique_map_homologyFunctor (Y := X⟦n⟧) φ
    have hg0 : g = 0 := (shiftFunctor _ (-n)).map_injective
      ((cancel_mono ((shiftShiftNeg X n).hom)).1
        ((h (-n) (g⟦-n⟧' ≫ (shiftShiftNeg X n).hom)).trans
          (by rw [Functor.map_zero, zero_comp])))
    rw [hg0, Functor.map_zero, comp_zero] at hg
    rw [← hφ, ← hg]
    rfl
  have hH : ∀ n : ℤ, IsZero ((DerivedCategory.homologyFunctor (PresheafOfModules.{u} R) n).obj X) :=
    fun n => by
    let e := (H.shiftIso n 0 n (add_zero n)).app X
    have hsub : Subsingleton
        (((DerivedCategory.homologyFunctor (PresheafOfModules.{u} R) n).obj X).obj (op ⦋0⦌)) :=
      @Equiv.subsingleton _ _
        ((PresheafOfModules.evaluation R (op ⦋0⦌)).mapIso e).toLinearEquiv.toEquiv.symm (h₀ n)
    rw [IsZero.iff_id_eq_zero]
    refine PresheafOfModules.hom_ext fun p => ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    obtain ⟨y, rfl⟩ := (hX n (SimplexCategory.const p.unop ⦋0⦌ 0).op).2 x
    rw [Subsingleton.elim y 0, map_zero]
    exact map_zero _
  have hi : IsIso (0 : X ⟶ (0 : DerivedCategory (PresheafOfModules.{u} R))) :=
    (DerivedCategory.isIso_iff _ _).2 fun n =>
      ⟨0, (hH n).eq_of_src _ _, (Functor.map_isZero _ (isZero_zero _)).eq_of_src _ _⟩
  exact (isZero_zero _).of_iso (asIso (0 : X ⟶ (0 : DerivedCategory (PresheafOfModules.{u} R))))

end SimplicialDifferential

end
