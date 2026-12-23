import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Homology.Opposite
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Abelian.Ext
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.SimpleModule.InjectiveProjective

/-!
# Dual complexes

The dual `Hom_R(L, R)` of a chain complex `L` of modules over a commutative ring `R`: it takes
homotopy equivalences to quasi-isomorphisms, is exact over a field, and a perfect complex is its
double dual.

## Main results

* `ChainComplex.quasiIso_dualMap`: homotopy equivalences.
* `ChainComplex.dualHomologyIso`: the cohomology of the dual, over a field.
* `ChainComplex.doubleDual`: the double dual of a perfect complex.
* `ChainComplex.exists_quasiIso_dual_lift`: maps out of the dual of a perfect complex.
-/

universe u

open CategoryTheory Limits

noncomputable section

namespace ChainComplex

variable {R : Type u} [CommRing R] {L L' : ChainComplex (ModuleCat.{u} R) ℤ}
  {T T' : CochainComplex (ModuleCat.{u} R) ℤ}

/-- The dual complex is zero in the degrees where the complex is. -/
theorem isZero_dual_X {i : ℤ} (h : IsZero (L.X i)) :
    IsZero ((L.linearYonedaObj R (ModuleCat.of R R)).X i) := by
  have : Subsingleton (L.X i ⟶ ModuleCat.of R R) := ⟨fun f g => h.eq_of_src f g⟩
  exact ModuleCat.isZero_of_subsingleton (ModuleCat.of R (L.X i ⟶ ModuleCat.of R R))

/-- The dual complex has no cohomology in the degrees where the complex is zero. -/
theorem isZero_dual_homology {i : ℤ} (h : IsZero (L.X i)) :
    IsZero ((L.linearYonedaObj R (ModuleCat.of R R)).homology i) :=
  ShortComplex.isZero_homology_of_isZero_X₂ _ (isZero_dual_X h)

/-- The ring in one degree is a bounded complex of finite projective modules. -/
theorem isPerfect_single (n : ℤ) : let S : ChainComplex (ModuleCat.{u} R) ℤ :=
      (HomologicalComplex.single _ (ComplexShape.down ℤ) n).obj (ModuleCat.of R R)
    (∀ i, Module.Finite R (S.X i) ∧ Module.Projective R (S.X i)) ∧
      {i | Nontrivial (S.X i)}.Finite := by
  intro S
  have h (i : ℤ) (hi : i ≠ n) : Subsingleton (S.X i) :=
    ModuleCat.subsingleton_of_isZero (HomologicalComplex.isZero_single_obj_X _ _ _ _ hi)
  refine ⟨fun i => ?_, (Set.finite_singleton n).subset fun i hi => ?_⟩
  · obtain rfl | hi := eq_or_ne i n
    · let e := (HomologicalComplex.singleObjXSelf (ComplexShape.down ℤ) i
        (ModuleCat.of R R)).toLinearEquiv.symm
      exact ⟨Module.Finite.equiv e, Module.Projective.of_equiv e⟩
    · have := h i hi
      exact ⟨inferInstance, inferInstance⟩
  · by_contra hn
    have := h i hn
    exact not_nontrivial (S.X i) hi

/-- The dual of `R` in homological degree `n` has cohomology `R` in degree `n`. -/
theorem nonempty_dual_single_homology (n : ℤ) {S : ChainComplex (ModuleCat.{u} R) ℤ}
    (e : S.X n ≅ ModuleCat.of R R) (h : ∀ i ≠ n, IsZero (S.X i)) :
    Nonempty ((S.linearYonedaObj R (ModuleCat.of R R)).homology n ≅ ModuleCat.of R R) := by
  let D := S.linearYonedaObj R (ModuleCat.of R R)
  have hp : D.d (n - 1) n = 0 := (isZero_dual_X (h _ (by omega))).eq_of_src _ _
  have hn : D.d n (n + 1) = 0 := (isZero_dual_X (h _ (by omega))).eq_of_tgt _ _
  exact ⟨(D.isoHomologyπ (n - 1) n (by simp) hp).symm ≪≫ D.iCyclesIso n (n + 1) (by simp) hn ≪≫
    ((Linear.homCongr R e (Iso.refl _)).trans
      (ModuleCat.homLinearEquiv.trans (LinearMap.ringLmapEquivSelf R R R))).toModuleIso⟩

/-- A complex receives a quasi-isomorphism from the dual of `R` in homological degree `n` when it
has cohomology `R` in degree `n` alone. -/
theorem exists_quasiIso_dual_single_iff (n : ℤ) {S : ChainComplex (ModuleCat.{u} R) ℤ}
    (e : S.X n ≅ ModuleCat.of R R) (h : ∀ i ≠ n, IsZero (S.X i)) :
    (∃ f : S.linearYonedaObj R (ModuleCat.of R R) ⟶ T, QuasiIso f) ↔
      Nonempty (T.homology n ≅ ModuleCat.of R R) ∧ ∀ i ≠ n, IsZero (T.homology i) := by
  let D := S.linearYonedaObj R (ModuleCat.of R R)
  obtain ⟨a⟩ := nonempty_dual_single_homology n e h
  have hD : ∀ i ≠ n, IsZero (D.homology i) := fun i hi => isZero_dual_homology (h i hi)
  constructor
  · rintro ⟨f, _⟩
    exact ⟨⟨(isoOfQuasiIsoAt f n).symm ≪≫ a⟩, fun i hi =>
      (hD i hi).of_iso (isoOfQuasiIsoAt f i).symm⟩
  · rintro ⟨⟨b⟩, hT⟩
    have : D.IsStrictlyLE n := (CochainComplex.isStrictlyLE_iff _ _).2 fun i hi =>
      isZero_dual_X (h i (by omega))
    have : D.IsStrictlyGE n := (CochainComplex.isStrictlyGE_iff _ _).2 fun i hi =>
      isZero_dual_X (h i (by omega))
    obtain ⟨A, ⟨c⟩⟩ := CochainComplex.exists_iso_single D n
    let c' := (HomologicalComplex.homologyMapIso c n).symm ≪≫ a
    let s : A ≅ T.homology n := (HomologicalComplex.singleObjHomologySelfIso _ n A).symm ≪≫ c' ≪≫
      b.symm
    have : Projective A := Projective.of_iso (s ≪≫ b).symm
      ((IsProjective.iff_projective R).1 inferInstance)
    let z := Projective.factorThru s.hom (T.homologyπ n)
    have hz : z ≫ T.homologyπ n = s.hom := Projective.factorThru_comp _ _
    let F := HomologicalComplex.mkHomFromSingle (z ≫ T.iCycles n) fun j _ => by simp
    have hF : HomologicalComplex.homologyMap F n =
        (HomologicalComplex.singleObjHomologySelfIso _ n A).hom ≫ s.hom := by
      have h' : HomologicalComplex.cyclesMap F n =
          (HomologicalComplex.singleObjCyclesSelfIso _ n A).hom ≫ z := by
        rw [← cancel_mono (T.iCycles n), HomologicalComplex.cyclesMap_i,
          HomologicalComplex.mkHomFromSingle_f, HomologicalComplex.singleObjCyclesSelfIso_hom]
        simp only [Category.assoc]
      rw [← cancel_epi (HomologicalComplex.homologyπ _ n), HomologicalComplex.homologyπ_naturality,
        h', Category.assoc, hz, HomologicalComplex.homologyπ_singleObjHomologySelfIso_hom_assoc]
    have : QuasiIso F := ⟨fun i => by
      obtain rfl | hi := eq_or_ne i n
      · rw [quasiIsoAt_iff_isIso_homologyMap, hF]
        infer_instance
      · exact (quasiIsoAt_iff_exactAt F i (HomologicalComplex.exactAt_single_obj _ _ _ _ hi)).2
          ((HomologicalComplex.exactAt_iff_isZero_homology _ _).2 (hT i hi))⟩
    exact ⟨c.hom ≫ F, inferInstance⟩

/-- Precomposition with a chain map. -/
def dualMap (φ : L ⟶ L') :
    L'.linearYonedaObj R (ModuleCat.of R R) ⟶ L.linearYonedaObj R (ModuleCat.of R R) :=
  (HomologicalComplex.unopFunctor _ _).map ((((linearYoneda R (ModuleCat.{u} R)).obj
    (ModuleCat.of R R)).rightOp.mapHomologicalComplex _).map φ).op

/-- **A homotopy equivalence gives a quasi-isomorphism of dual complexes.** -/
theorem quasiIso_dualMap (h : HomotopyEquiv L L') : QuasiIso (dualMap h.hom) := by
  have : QuasiIso ((((linearYoneda R (ModuleCat.{u} R)).obj
      (ModuleCat.of R R)).rightOp.mapHomologicalComplex _).map h.hom) :=
    (Functor.mapHomotopyEquiv _ h).quasiIso_hom
  exact inferInstanceAs (QuasiIso ((HomologicalComplex.unopFunctor _ _).map _))

/-- Over a field, passing to the dual vector space is exact. -/
theorem preservesHomology_dual (hR : IsField R) :
    ((linearYoneda R (ModuleCat.{u} R)).obj (ModuleCat.of R R)).rightOp.PreservesHomology := by
  let := hR.toField
  have hI : Injective (ModuleCat.of R R) :=
    (Module.injective_iff_injective_object R R).1 (Module.injective_of_isSemisimpleRing R R)
  refine Functor.preservesHomology_of_map_exact _ fun S hS => ?_
  rw [← ShortComplex.exact_unop_iff, ShortComplex.moduleCat_exact_iff]
  intro (f : S.X₂ ⟶ ModuleCat.of R R) (hf : S.f ≫ f = 0)
  exact ⟨hS.descToInjective f hf, hS.comp_descToInjective f hf⟩

variable (L) in
/-- **Over a field, the cohomology of the dual complex is dual to the homology of the complex.** -/
def dualHomologyIso (hR : IsField R) (i : ℤ) :
    (L.linearYonedaObj R (ModuleCat.of R R)).homology i ≅
      ModuleCat.of R (Module.Dual R (L.homology i)) :=
  have := preservesHomology_dual hR
  HomologicalComplex.homologyUnop _ i ≪≫
    ((L.sc i).mapHomologyIso
      ((linearYoneda R (ModuleCat.{u} R)).obj (ModuleCat.of R R)).rightOp).unop.symm ≪≫
    ModuleCat.homLinearEquiv.toModuleIso

/-- The dual complex of a cochain complex. -/
abbrev dualChain (D : CochainComplex (ModuleCat.{u} R) ℤ) : ChainComplex (ModuleCat.{u} R) ℤ :=
  ((((linearYoneda R (ModuleCat.{u} R)).obj (ModuleCat.of R R)).rightOp.mapHomologicalComplex
    (ComplexShape.up ℤ)).obj D).unop

/-- A finite projective module is its double dual. -/
def doubleDualModule (M : ModuleCat.{u} R) [Module.Finite R M] [Module.Projective R M] :
    M ≅ ModuleCat.of R (ModuleCat.of R (M ⟶ ModuleCat.of R R) ⟶ ModuleCat.of R R) :=
  let e : (M ⟶ ModuleCat.of R R) ≃ₗ[R] Module.Dual R M := ModuleCat.homLinearEquiv
  let e' : (ModuleCat.of R (M ⟶ ModuleCat.of R R) ⟶ ModuleCat.of R R) ≃ₗ[R]
    Module.Dual R (M ⟶ ModuleCat.of R R) := ModuleCat.homLinearEquiv
  ((Module.evalEquiv R M).trans (e.dualMap.trans e'.symm)).toModuleIso

variable (hf : ∀ i, Module.Finite R (L.X i) ∧ Module.Projective R (L.X i))

/-- **A complex of finite projective modules is its double dual.** -/
def doubleDual : L ≅ dualChain (L.linearYonedaObj R (ModuleCat.of R R)) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i => @doubleDualModule _ _ (L.X i) (hf i).1 (hf i).2) fun i j _ => by
      refine ModuleCat.hom_ext (LinearMap.ext fun x =>
        ModuleCat.hom_ext (LinearMap.ext fun f => ?_))
      rfl

/-- A cochain complex of finite projective modules is its double dual. -/
def doubleDualCochain (hT : ∀ i, Module.Finite R (T.X i) ∧ Module.Projective R (T.X i)) :
    T ≅ (dualChain T).linearYonedaObj R (ModuleCat.of R R) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i => @doubleDualModule _ _ (T.X i) (hT i).1 (hT i).2) fun i j _ => by
      refine ModuleCat.hom_ext (LinearMap.ext fun x =>
        ModuleCat.hom_ext (LinearMap.ext fun f => ?_))
      rfl

include hf in
/-- The dual of a complex of finite projective modules consists of such modules. -/
theorem finite_projective_dual (i : ℤ) :
    Module.Finite R ((L.linearYonedaObj R (ModuleCat.of R R)).X i) ∧
      Module.Projective R ((L.linearYonedaObj R (ModuleCat.of R R)).X i) := by
  have := (hf i).1
  have := (hf i).2
  let e : Module.Dual R (L.X i) ≃ₗ[R] (L.linearYonedaObj R (ModuleCat.of R R)).X i :=
    (ModuleCat.homLinearEquiv (M := L.X i) (N := ModuleCat.of R R) (S := R)).symm
  exact ⟨Module.Finite.equiv e, Module.Projective.of_equiv e⟩

variable (hb : {i | Nontrivial (L.X i)}.Finite)

include hf hb

/-- The dual of a perfect complex is K-projective. -/
theorem isKProjective_dual : (L.linearYonedaObj R (ModuleCat.of R R)).IsKProjective := by
  obtain ⟨n, hn⟩ := hb.bddAbove
  have (i : ℤ) : Projective ((L.linearYonedaObj R (ModuleCat.of R R)).X i) :=
    (IsProjective.iff_projective _).1 (finite_projective_dual hf i).2
  have : (L.linearYonedaObj R (ModuleCat.of R R)).IsStrictlyLE n :=
    (CochainComplex.isStrictlyLE_iff _ _).2 fun i hi =>
      isZero_dual_X (@ModuleCat.isZero_of_subsingleton _ _ _
        (not_nontrivial_iff_subsingleton.1 fun h => absurd (hn h) (by omega)))
  exact CochainComplex.isKProjective_of_projective _ n

/-- **Quasi-isomorphisms out of the dual of a perfect complex lift along quasi-isomorphisms.** -/
theorem exists_quasiIso_dual_lift (g : T' ⟶ T) [QuasiIso g]
    (f : L.linearYonedaObj R (ModuleCat.of R R) ⟶ T) [QuasiIso f] :
    ∃ f' : L.linearYonedaObj R (ModuleCat.of R R) ⟶ T', QuasiIso f' := by
  let := HasDerivedCategory.standard (ModuleCat.{u} R)
  have := isKProjective_dual hf hb
  let e := DerivedCategory.quotientCompQhIso (ModuleCat.{u} R)
  obtain ⟨φ, hφ⟩ := (CochainComplex.IsKProjective.Qh_map_bijective
    (L.linearYonedaObj R (ModuleCat.of R R)) _).surjective
    (e.hom.app _ ≫ DerivedCategory.Q.map f ≫ inv (DerivedCategory.Q.map g) ≫ e.inv.app T')
  obtain ⟨f', rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective φ
  have h : DerivedCategory.Q.map f' =
      DerivedCategory.Q.map f ≫ inv (DerivedCategory.Q.map g) := by
    refine (cancel_epi (e.hom.app _)).1 ((e.hom.naturality f').symm.trans ?_)
    exact (congrArg (· ≫ e.hom.app T') hφ).trans (by simp)
  exact ⟨f', (DerivedCategory.isIso_Q_map_iff_quasiIso _ f').1 (h ▸ inferInstance)⟩

end ChainComplex

namespace CochainComplex

variable {R : Type u} [CommRing R] (W : ℤ → ModuleCat.{u} R)
  {T : CochainComplex (ModuleCat.{u} R) ℤ}

/-- The complex of a family of modules, without differential. -/
def formal : CochainComplex (ModuleCat.{u} R) ℤ where
  X := W
  d _ _ := 0

/-- It is its own cohomology. -/
def formalHomologyIso (i : ℤ) : (formal W).homology i ≅ W i :=
  ((formal W).isoHomologyπ (i - 1) i (by simp) rfl).symm ≪≫
    (formal W).iCyclesIso i (i + 1) (by simp) rfl

variable {W}

/-- **A complex with projective cohomology is quasi-isomorphic to its cohomology.** -/
theorem exists_quasiIso_formal (hW : ∀ i, Projective (W i)) (e : ∀ i, W i ≅ T.homology i) :
    ∃ f : formal W ⟶ T, QuasiIso f := by
  let e' (i : ℤ) : (formal W).X i ≅ T.homology i := e i
  have (i : ℤ) : Projective ((formal W).X i) := hW i
  let z (i : ℤ) : (formal W).X i ⟶ T.cycles i := Projective.factorThru (e' i).hom (T.homologyπ i)
  have hz (i : ℤ) : z i ≫ T.homologyπ i = (e' i).hom := Projective.factorThru_comp _ _
  let f : formal W ⟶ T :=
    { f := fun i => z i ≫ T.iCycles i
      comm' := fun i j _ => by
        rw [Category.assoc, HomologicalComplex.iCycles_d, comp_zero]
        exact zero_comp.symm }
  refine ⟨f, ⟨fun i => ?_⟩⟩
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have h₁ : IsIso ((formal W).homologyπ i) :=
    ((formal W).isoHomologyπ (i - 1) i (by simp) rfl).isIso_hom
  have h₂ : IsIso ((formal W).iCycles i) :=
    ((formal W).iCyclesIso i (i + 1) (by simp) rfl).isIso_hom
  have h : (formal W).homologyπ i ≫ HomologicalComplex.homologyMap f i =
      (formal W).iCycles i ≫ (e' i).hom := by
    have h' : HomologicalComplex.cyclesMap f i = (formal W).iCycles i ≫ z i := by
      rw [← cancel_mono (T.iCycles i), HomologicalComplex.cyclesMap_i, Category.assoc]
    rw [HomologicalComplex.homologyπ_naturality, h', Category.assoc, hz]
  have : IsIso ((formal W).homologyπ i ≫ HomologicalComplex.homologyMap f i) := by
    rw [h]
    infer_instance
  exact IsIso.of_isIso_comp_left ((formal W).homologyπ i) _

end CochainComplex

end
