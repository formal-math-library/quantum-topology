import Canon.DerivedGeometry.QuasiCoherentComplexes
import Mathlib.Algebra.Category.ModuleCat.Projective
import Canon.Lemmas.Algebra.Homology.KProjectiveKFlat
import Canon.Lemmas.ClassicalLanglands.KFlatUnit
import Canon.Lemmas.ClassicalLanglands.Coherent.Approximation.FinitePresentation

/-!
# K-flat complexes with zero differential

A complex with zero differential and projective terms is K-projective, hence K-flat.  So a
complex with zero differential whose terms have projective sections over affine opens is a K-flat
complex of quasi-coherent sheaves; this gives complexes with prescribed cohomology sheaves.

## Main results

* `AlgebraicGeometry.Scheme.isKFlatQuasicoherent_of_d_eq_zero`
* `AlgebraicGeometry.Scheme.isKFlatQuasicoherent_single_unit_degree`
* `AlgebraicGeometry.Scheme.exists_isKFlatQuasicoherent_unbounded`
* `AlgebraicGeometry.Scheme.exists_isKFlatQuasicoherent_not_finitePresentation`
* `AlgebraicGeometry.Scheme.d_eq_zero_of_tupleIso`, `isZero_X_of_tupleIso`: isomorphic tuples
  have zero differentials and vanishing terms in the same degrees.
-/

universe u

open CategoryTheory Limits Opposite HomologicalComplex

noncomputable section

namespace CochainComplex

variable {C : Type*} [Category C] [Abelian C]

/-- A complex with zero differential and projective terms is K-projective. -/
theorem isKProjective_of_d_eq_zero (K : CochainComplex C ℤ) (hd : ∀ i j, K.d i j = 0)
    [∀ n, Projective (K.X n)] : K.IsKProjective where
  nonempty_homotopy_zero {L} f hL := by
    have key : ∀ i j, (ComplexShape.up ℤ).Rel j i →
        ∃ h : K.X i ⟶ L.X j, h ≫ L.d j i = f.f i := fun i j r => by
      have hex := (L.exactAt_iff' j i (i + 1) (by simp at r; simp; omega) (by simp)).1 (hL i)
      have hf : f.f i ≫ L.d i (i + 1) = 0 := by rw [f.comm, hd, zero_comp]
      exact ⟨hex.liftFromProjective (f.f i) hf, hex.liftFromProjective_comp _ _⟩
    choose h hh using key
    refine ⟨(Homotopy.ofEq ?_).trans (Homotopy.nullHomotopy' h)⟩
    ext i
    rw [Homotopy.nullHomotopicMap'_f (k₂ := i - 1) (k₀ := i + 1) (by simp) (by simp), hd,
      zero_comp, zero_add, hh]

end CochainComplex

namespace AlgebraicGeometry.Scheme

/-- The complex with the given terms and zero differential. -/
def zeroDifferential {C : Type*} [Category C] [HasZeroMorphisms C] (M : ℤ → C) :
    CochainComplex C ℤ where
  X := M
  d _ _ := 0

/-- The homology of a complex with zero differential is its term. -/
def homologyIsoOfDEqZero {C : Type*} [Category C] [Abelian C] (K : CochainComplex C ℤ)
    (hd : ∀ i j, K.d i j = 0) (n : ℤ) : K.homology n ≅ K.X n :=
  (ShortComplex.LeftHomologyData.ofZeros (K.sc n) (hd _ _) (hd _ _)).homologyIso

variable {X : Scheme.{u}}

/-- A complex with zero differential, quasi-coherent terms and projective sections over affine
opens is a K-flat complex of quasi-coherent sheaves. -/
theorem isKFlatQuasicoherent_of_d_eq_zero {K : CochainComplex X.Modules ℤ}
    (hq : ∀ n, (K.X n).IsQuasicoherent) (hd : ∀ i j, K.d i j = 0)
    (hp : ∀ U : X.Opens, IsAffineOpen U → ∀ n, Module.Projective Γ(X, U) Γ(K.X n, U)) :
    isKFlatQuasicoherent X K := by
  refine ⟨hq, fun U hU => ?_⟩
  have : ∀ n, Projective ((sectionsComplex K U).X n) := fun n =>
    (IsProjective.iff_projective (R := Γ(X, U)) Γ(K.X n, U)).1 (hp U hU n)
  have := CochainComplex.isKProjective_of_d_eq_zero (sectionsComplex K U) fun i j =>
    (congrArg (Modules.toPresheafOfModules X ⋙ PresheafOfModules.evaluation _ (op U)).map
      (hd i j)).trans (Functor.map_zero _ _ _)
  exact CochainComplex.isKFlat_of_isKProjective _

/-- The sections of a zero sheaf are a projective module. -/
theorem projective_sections_of_isZero {M : X.Modules} (h : IsZero M) (U : X.Opens) :
    Module.Projective Γ(X, U) Γ(M, U) := by
  have : Subsingleton Γ(M, U) := ⟨fun s t =>
    (congrArg (fun φ : M ⟶ M => Modules.Hom.app φ U s) (h.eq_of_src (𝟙 M) 0)).trans
      (congrArg (fun φ : M ⟶ M => Modules.Hom.app φ U t) (h.eq_of_src (𝟙 M) 0)).symm⟩
  infer_instance

/-- Projectivity of sections passes to isomorphic sheaves. -/
theorem projective_sections_of_iso {M N : X.Modules} (e : M ≅ N) (U : X.Opens)
    [Module.Projective Γ(X, U) Γ(M, U)] : Module.Projective Γ(X, U) Γ(N, U) := by
  let f := Modules.Hom.appLinearMap e.hom U
  let g := Modules.Hom.appLinearMap e.inv U
  refine Module.Projective.of_split g f (LinearMap.ext fun x => ?_)
  exact congrArg (fun φ : N ⟶ N => Modules.Hom.app φ U x) e.inv_hom_id

/-- The sections of a sheaf isomorphic to the structure sheaf are a projective module. -/
theorem projective_sections_of_iso_unit {M : X.Modules}
    (e : M ≅ SheafOfModules.unit X.ringCatSheaf) (U : X.Opens) :
    Module.Projective Γ(X, U) Γ(M, U) :=
  @projective_sections_of_iso X _ M e.symm U
    (inferInstanceAs (Module.Projective Γ(X, U) Γ(X, U)))

/-- The structure sheaf in any degree is a K-flat complex of quasi-coherent sheaves. -/
theorem isKFlatQuasicoherent_single_unit_degree (X : Scheme.{u}) (n : ℤ) :
    isKFlatQuasicoherent X ((HomologicalComplex.single X.Modules (ComplexShape.up ℤ) n).obj
      (SheafOfModules.unit X.ringCatSheaf)) := by
  refine isKFlatQuasicoherent_of_d_eq_zero (fun m => ?_) (fun _ _ => rfl) fun U _ m => ?_
  · by_cases h : m = n
    · subst h
      exact (Modules.qcProp X).prop_of_iso (singleObjXSelf _ m _).symm
        Modules.isQuasicoherent_functionsModule
    · exact (Modules.qcProp X).prop_of_isZero (isZero_single_obj_X _ _ _ _ h)
  · by_cases h : m = n
    · subst h
      exact projective_sections_of_iso_unit (singleObjXSelf _ m _) U
    · exact projective_sections_of_isZero (isZero_single_obj_X _ _ _ _ h) U

/-- The structure sheaf of a non-empty scheme is not zero. -/
theorem not_isZero_structureSheaf [Nonempty X] :
    ¬ IsZero (SheafOfModules.unit X.ringCatSheaf : X.Modules) := fun h => by
  have : Nonempty (⊤ : X.Opens) := ⟨⟨Classical.arbitrary _, trivial⟩⟩
  exact one_ne_zero (α := Γ(X, ⊤))
    (congrArg (fun φ : (SheafOfModules.unit X.ringCatSheaf : X.Modules) ⟶ _ =>
      Modules.Hom.app φ ⊤ (1 : Γ(X, ⊤))) (h.eq_of_src (𝟙 _) 0))

open scoped ZeroObject in
/-- On a non-empty scheme some K-flat complex of quasi-coherent sheaves has non-zero cohomology
in every non-negative degree. -/
theorem exists_isKFlatQuasicoherent_unbounded (X : Scheme.{u}) [Nonempty X] :
    ∃ K : CochainComplex X.Modules ℤ, isKFlatQuasicoherent X K ∧
      (∀ i j, K.d i j = 0) ∧ (∀ n : ℤ, 0 ≤ n → ¬ IsZero (K.homology n)) ∧
        ∀ n : ℤ, IsZero (K.homology n) ∨
          Nonempty (K.homology n ≅ SheafOfModules.unit X.ringCatSheaf) := by
  let M : ℤ → X.Modules := fun n => if 0 ≤ n then SheafOfModules.unit X.ringCatSheaf else 0
  refine ⟨zeroDifferential M, isKFlatQuasicoherent_of_d_eq_zero (fun n => ?_) (fun _ _ => rfl)
    (fun U _ n => ?_), fun _ _ => rfl, fun n hn h => ?_,
    fun n => ?_⟩
  · change (M n).IsQuasicoherent
    by_cases hn : 0 ≤ n
    · exact (Modules.qcProp X).prop_of_iso (eqToIso (if_pos hn).symm)
        Modules.isQuasicoherent_functionsModule
    · exact (Modules.qcProp X).prop_of_isZero ((isZero_zero _).of_iso (eqToIso (if_neg hn)))
  · change Module.Projective Γ(X, U) Γ(M n, U)
    by_cases hn : 0 ≤ n
    · exact projective_sections_of_iso_unit (eqToIso (if_pos hn)) U
    · exact projective_sections_of_isZero ((isZero_zero _).of_iso (eqToIso (if_neg hn))) U
  · exact not_isZero_structureSheaf ((h.of_iso
      (homologyIsoOfDEqZero (zeroDifferential M) (fun _ _ => rfl) n).symm).of_iso
        (eqToIso (if_pos hn)).symm)
  · let i := homologyIsoOfDEqZero (zeroDifferential M) (fun _ _ => rfl) n
    by_cases hn : 0 ≤ n
    · exact Or.inr ⟨i ≪≫ eqToIso (if_pos hn)⟩
    · exact Or.inl ((isZero_zero _).of_iso (i ≪≫ eqToIso (if_neg hn)))

section Field

variable (k : Type u) [Field k]

/-- Over a field every module of sections is projective. -/
theorem projective_sections_spec_field (M : (Spec (CommRingCat.of k)).Modules)
    (U : (Spec (CommRingCat.of k)).Opens) :
    Module.Projective Γ(Spec (CommRingCat.of k), U) Γ(M, U) := by
  have : Subsingleton (Spec (CommRingCat.of k)) :=
    inferInstanceAs (Subsingleton (PrimeSpectrum k))
  by_cases hU : Nonempty U
  · obtain rfl : U = ⊤ := by
      obtain ⟨x⟩ := hU
      ext y
      exact iff_of_true (Subsingleton.elim x.1 y ▸ x.2) trivial
    let : Field Γ(Spec (CommRingCat.of k), ⊤) :=
      ((Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv.toMulEquiv.isField
        (Field.toIsField k)).toField
    infer_instance
  · obtain rfl : U = ⊥ := by
      ext y
      exact iff_of_false (fun h => hU ⟨⟨y, h⟩⟩) (by simp)
    have := Module.subsingleton Γ(Spec (CommRingCat.of k), ⊥) Γ(M, ⊥)
    infer_instance

/-- On the spectrum of a field every complex with zero differential and quasi-coherent terms is
K-flat. -/
theorem isKFlatQuasicoherent_zeroDifferential_field (M : ℤ → (Spec (CommRingCat.of k)).Modules)
    (hq : ∀ n, (M n).IsQuasicoherent) :
    isKFlatQuasicoherent _ (zeroDifferential M) :=
  isKFlatQuasicoherent_of_d_eq_zero hq (fun _ _ => rfl) fun U _ n =>
    projective_sections_spec_field k (M n) U

/-- An infinite-dimensional vector space gives a sheaf without finitely generated global
sections. -/
theorem not_finite_sections_tilde_finsupp :
    ¬ Module.Finite Γ(Spec (CommRingCat.of k), ⊤)
      Γ(tilde (ModuleCat.of (CommRingCat.of k) (ℕ →₀ k)), ⊤) := fun hfin => by
  let F := tilde (ModuleCat.of (CommRingCat.of k) (ℕ →₀ k))
  let σ : Γ(Spec (CommRingCat.of k), ⊤) →+* k := (Scheme.ΓSpecIso (CommRingCat.of k)).hom.hom
  have : RingHomSurjective σ := ⟨(ConcreteCategory.bijective_of_isIso
    (Scheme.ΓSpecIso (CommRingCat.of k)).hom).2⟩
  let g : Γ(F, ⊤) →ₛₗ[σ] (moduleSpecΓFunctor.obj F : ModuleCat (CommRingCat.of k)) :=
    { toFun := id
      map_add' := fun _ _ => rfl
      map_smul' := fun r x => (congrArg (· • x) (ConcreteCategory.congr_hom
        (Scheme.ΓSpecIso (CommRingCat.of k)).hom_inv_id r)).symm }
  have : Module.Finite k (moduleSpecΓFunctor.obj F : ModuleCat (CommRingCat.of k)) :=
    Module.Finite.of_surjective g Function.surjective_id
  let e : (ℕ →₀ k) ≃ₗ[k] (moduleSpecΓFunctor.obj F : ModuleCat (CommRingCat.of k)) :=
    (tilde.toTildeΓNatIso.app (ModuleCat.of (CommRingCat.of k) (ℕ →₀ k))).toLinearEquiv
  have : Module.Finite k (ℕ →₀ k) := Module.Finite.equiv e.symm
  have : Finite ℕ := Module.Finite.finite_basis (Finsupp.basisSingleOne (R := k) (ι := ℕ))
  exact not_finite ℕ

/-- An infinite-dimensional vector space gives a sheaf that is not of finite presentation. -/
theorem not_isFinitePresentation_tilde_finsupp :
    ¬ SheafOfModules.IsFinitePresentation (R := (Spec (CommRingCat.of k)).ringCatSheaf)
      (tilde (ModuleCat.of (CommRingCat.of k) (ℕ →₀ k))) := fun h =>
  not_finite_sections_tilde_finsupp k (Modules.hasFiniteSections_of_isFinitePresentation
    (tilde (ModuleCat.of (CommRingCat.of k) (ℕ →₀ k))) ⊤ (isAffineOpen_top _))

/-- Some bounded K-flat complex of quasi-coherent sheaves on a point has cohomology in degree
zero that is not of finite presentation. -/
theorem exists_isKFlatQuasicoherent_not_finitePresentation :
    ∃ K : CochainComplex (Spec (CommRingCat.of k)).Modules ℤ,
      isKFlatQuasicoherent _ K ∧ (∀ i j, K.d i j = 0) ∧
      (∀ n : ℤ, n ≠ 0 → IsZero (K.homology n)) ∧
      ¬ SheafOfModules.IsFinitePresentation (R := (Spec (CommRingCat.of k)).ringCatSheaf)
        (K.homology 0) ∧
      ¬ Module.Finite Γ(Spec (CommRingCat.of k), ⊤) Γ(K.X 0, ⊤) := by
  let F := tilde (ModuleCat.of (CommRingCat.of k) (ℕ →₀ k))
  let K := (HomologicalComplex.single _ (ComplexShape.up ℤ) (0 : ℤ)).obj F
  refine ⟨K, isKFlatQuasicoherent_of_d_eq_zero (fun n => ?_) (fun _ _ => rfl)
    (fun U _ n => projective_sections_spec_field k _ U), fun _ _ => rfl,
    fun n hn => isZero_single_obj_homology (ComplexShape.up ℤ) 0 F n hn, fun h => ?_,
    fun h => not_finite_sections_tilde_finsupp k ?_⟩
  · by_cases h : n = 0
    · subst h
      exact (Modules.qcProp _).prop_of_iso (singleObjXSelf _ 0 _).symm inferInstance
    · exact (Modules.qcProp _).prop_of_isZero (isZero_single_obj_X _ _ _ _ h)
  · refine not_isFinitePresentation_tilde_finsupp k ?_
    exact (SheafOfModules.isFinitePresentation
      (Spec (CommRingCat.of k)).ringCatSheaf).prop_of_iso
      (singleObjHomologySelfIso (ComplexShape.up ℤ) 0 F) h
  · let i := singleObjXSelf (ComplexShape.up ℤ) (0 : ℤ) F
    refine Module.Finite.of_surjective (Modules.Hom.appLinearMap i.hom ⊤) fun y =>
      ⟨Modules.Hom.app i.inv ⊤ y, ?_⟩
    exact congrArg (fun φ : F ⟶ F => Modules.Hom.app φ ⊤ y) i.inv_hom_id

end Field

section Tuples

open KFlatTuple

variable {S : Scheme.{u}} {P : ObjectProperty (Over S)}

/-- A multilinear map out of complexes with zero differential takes its values in cycles. -/
theorem d_app_eq_zero {X Y : Scheme.{u}} {f : Y ⟶ X} {ι : Type} [Fintype ι] [LinearOrder ι]
    {K : ι → CochainComplex X.Modules ℤ} {L : CochainComplex Y.Modules ℤ}
    (φ : ComplexMultilinearMap f K L) (hK : ∀ a i j, (K a).d i j = 0) (U : X.Opens)
    (x : ∀ a, GradedSection (K a) U) (n : ℤ) :
    (L.d n (n + 1)).app (f ⁻¹ᵁ U) (φ.app U x n) = 0 := by
  refine (φ.leibniz U x n).trans (Finset.sum_eq_zero fun a _ => ?_)
  have hd : (x a).differential = ⟨(x a).1 + 1, (0 : Γ(X, U)) • 0⟩ := by
    refine Sigma.ext rfl (heq_of_eq ?_)
    change ((K a).d (x a).1 ((x a).1 + 1)).app U (x a).2 = _
    rw [hK, zero_smul]
    rfl
  refine (congrArg (fun t => _ • t) ?_).trans (smul_zero _)
  refine (congrArg (fun t => φ.app U (Function.update x a t) _) hd).trans ?_
  exact (φ.map_smul U x a _ 0 0 _).trans
    ((congrArg (· • _) (map_zero (f.app U).hom)).trans (zero_smul _ _))

/-- A map in one variable vanishes in a degree in which its source does. -/
theorem app_eq_zero_of_isZero_X {X Y : Scheme.{u}} {f : Y ⟶ X} {ι : Type} [Fintype ι]
    [LinearOrder ι] [Subsingleton ι] {K : ι → CochainComplex X.Modules ℤ}
    {L : CochainComplex Y.Modules ℤ} (φ : ComplexMultilinearMap f K L) (a : ι) {n : ℤ}
    (hK : IsZero ((K a).X n)) (U : X.Opens) (y : ∀ a, GradedSection (K a) U) :
    φ.app U y n = 0 := by
  by_cases hn : ∑ b, (y b).1 = n
  swap
  · exact φ.app_eq_zero U y n hn
  have hs : Function.update y a ⟨n, (0 : Γ(X, U)) • 0⟩ = y := by
    refine Function.update_eq_self_iff.2 ?_
    have ha : (y a).1 = n := (Fintype.sum_subsingleton _ a).symm.trans hn
    generalize y a = t at ha
    obtain ⟨m, t⟩ := t
    obtain rfl : m = n := ha
    refine Sigma.ext rfl (heq_of_eq ((zero_smul _ _).trans ?_))
    exact (congrArg (fun φ : (K a).X m ⟶ (K a).X m => Modules.Hom.app φ U t)
      (hK.eq_of_src (𝟙 _) 0)).symm
  rw [← hs]
  exact (φ.map_smul U y a n 0 0 n).trans
    ((congrArg (· • _) (map_zero (f.app U).hom)).trans (zero_smul _ _))

/-- A composite of multilinear maps through complexes with zero differential takes its values in
cycles. -/
theorem d_comp_app_eq_zero {X Y Z : Scheme.{u}} {f : Y ⟶ X} {g : Z ⟶ Y} {ι κ : Type} [Fintype ι]
    [LinearOrder ι] [Fintype κ] [LinearOrder κ] {σ : κ → Type} [∀ j, Fintype (σ j)]
    [∀ j, LinearOrder (σ j)] {K : ι → CochainComplex X.Modules ℤ}
    {M : κ → CochainComplex Y.Modules ℤ} {N : CochainComplex Z.Modules ℤ}
    (eq : (Σ j, σ j) ≃ ι) (he : ∀ j, StrictMono fun a => eq ⟨j, a⟩)
    (φ : ∀ j, ComplexMultilinearMap f (fun a : σ j => K (eq ⟨j, a⟩)) (M j))
    (ψ : ComplexMultilinearMap g M N) (hM : ∀ j i i', (M j).d i i' = 0) (U : X.Opens)
    (x : ∀ a, GradedSection (K a) U) (n : ℤ) :
    (N.d n (n + 1)).app _ ((ComplexMultilinearMap.comp eq he φ ψ).app U x n) = 0 := by
  have h := d_app_eq_zero ψ hM (f ⁻¹ᵁ U) (ComplexMultilinearMap.innerValues eq φ U x) n
  refine (map_zsmul ((N.d n (n + 1)).app _).hom _ _).trans ?_
  exact (congrArg (fun t : Γ(N.X (n + 1), g ⁻¹ᵁ (f ⁻¹ᵁ U)) => _ • t) h).trans (smul_zero _)

/-- A tuple of complexes isomorphic to one with zero differentials has zero differentials. -/
theorem d_eq_zero_of_tupleIso {A B : KFlatTuple P} (e : A ≅ B)
    (hA : ∀ a i j, (A.complex a).obj.d i j = 0) (b : Fin B.arity) (i j : ℤ) :
    (B.complex b).obj.d i j = 0 := by
  by_cases h : (ComplexShape.up ℤ).Rel i j
  swap
  · exact (B.complex b).obj.shape i j h
  obtain rfl : i + 1 = j := h
  suffices key : ∀ f : B ⟶ B, f = e.inv ≫ e.hom → ∀ U x, ((B.complex b).obj.d i (i + 1)).app
      (f.base.left ⁻¹ᵁ U) ((f.map b).app U x i) = 0 by
    ext U s
    let x : ∀ a : {a : Fin B.arity // some a = some b}, GradedSection (B.complex a.1).obj U :=
      Function.update (fun _ => ⟨i, 0⟩) ⟨b, rfl⟩ ⟨i, s⟩
    have hx : (x ⟨b, rfl⟩).component i = s := by
      simp only [x, Function.update_self]
      exact GradedSection.component_self (⟨i, s⟩ : GradedSection (B.complex b).obj U)
    refine Eq.trans (congrArg (((B.complex b).obj.d i (i + 1)).app U) hx.symm) ?_
    exact key (𝟙 B) e.inv_hom_id.symm U x
  rintro f rfl U x
  exact d_comp_app_eq_zero (fiberEquiv e.inv.index e.hom.index b) (fun _ _ _ h => h)
    (fun j => e.inv.map j.1) (e.hom.map b) (fun a => hA a.1) U x i

/-- The entries of a tuple vanish in a degree if those of an isomorphic tuple of one complex
do. -/
theorem isZero_X_of_tupleIso {X Y : P.FullSubcategory}
    {K : (isKFlatQuasicoherent X.obj.left).FullSubcategory}
    {L : (isKFlatQuasicoherent Y.obj.left).FullSubcategory}
    (e : (⟨X, 1, fun _ => K⟩ : KFlatTuple P) ≅ ⟨Y, 1, fun _ => L⟩) {n : ℤ}
    (hK : IsZero (K.obj.X n)) : IsZero (L.obj.X n) := by
  suffices key : ∀ f : (⟨Y, 1, fun _ => L⟩ : KFlatTuple P) ⟶ ⟨Y, 1, fun _ => L⟩,
      f = e.inv ≫ e.hom → ∀ U x, (f.map ⟨0, Nat.one_pos⟩).app U x n = 0 by
    refine (IsZero.iff_id_eq_zero _).2 ?_
    ext U s
    exact (GradedSection.component_self (⟨n, s⟩ : GradedSection L.obj U)).symm.trans
      (key (𝟙 _) e.inv_hom_id.symm U fun _ => ⟨n, s⟩)
  rintro f rfl U x
  obtain ⟨i, -, hi⟩ := Option.bind_eq_some_iff.1
    (congrFun (congrArg Hom.index e.inv_hom_id) ⟨0, Nat.one_pos⟩ :
      (e.inv.index ⟨0, Nat.one_pos⟩).bind e.hom.index = some ⟨0, Nat.one_pos⟩)
  refine (congrArg (fun t => _ • t) ?_).trans (smul_zero _)
  have : Subsingleton {j // e.hom.index j = some ⟨0, Nat.one_pos⟩} :=
    inferInstanceAs (Subsingleton {j : Fin 1 // _})
  exact app_eq_zero_of_isZero_X (e.hom.map _) ⟨i, hi⟩ hK _ _

end Tuples

end AlgebraicGeometry.Scheme
