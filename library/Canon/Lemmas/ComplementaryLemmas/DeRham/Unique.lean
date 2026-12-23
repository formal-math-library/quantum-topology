import Canon.AlgebraicGeometry.DeRham.Comparison
import Canon.Lemmas.ComplementaryLemmas.DeRham.ExteriorDerivative
import Mathlib.Topology.Sheaves.SheafCondition.Sites

/-!
# Uniqueness of the algebraic de Rham complex

Any two algebraic de Rham complexes of a scheme over a field are isomorphic, by an isomorphism that
is the identity on the differential forms over affine open subsets.

## Main results

* `ComplementaryLemmas.DeRham.exists_iso`: uniqueness of the complex.
* `ComplementaryLemmas.DeRham.exists_linearEquiv`: uniqueness of its cohomology and Hodge filtration.
-/

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace

noncomputable section

universe u

namespace ComplementaryLemmas.DeRham

variable {E : Type u} [Field E] {X : Scheme.{u}} {s : X ⟶ Spec (.of E)}

/-- The affine open subsets are a basis of the topology. -/
theorem isBasis_range_affineOpens (X : Scheme.{u}) :
    Opens.IsBasis (Set.range (Subtype.val : X.affineOpens → X.Opens)) := by
  rw [Subtype.range_val]
  exact X.isBasis_affineOpens

/-- The identity on the differential forms over an affine open subset, as a map between the sections
of two de Rham complexes. -/
def sectionsMap (K K' : Scheme.DeRhamComplex s) (p : ℕ) (U : X.affineOpens) :
    (K.complex.X (p : ℤ)).obj.obj (op U.1) ⟶ (K'.complex.X (p : ℤ)).obj.obj (op U.1) :=
  ModuleCat.ofHom
    { toFun x := (K'.sectionsEquiv U p).symm (K.sectionsEquiv U p x)
      map_add' x y := by rw [map_add, map_add]
      map_smul' c x := by
        rw [K.sectionsEquiv_smul, RingHom.id_apply, AddEquiv.symm_apply_eq, K'.sectionsEquiv_smul,
          AddEquiv.apply_symm_apply] }

theorem sectionsEquiv_sectionsMap (K K' : Scheme.DeRhamComplex s) (p : ℕ) (U : X.affineOpens)
    (x : (K.complex.X (p : ℤ)).obj.obj (op U.1)) :
    K'.sectionsEquiv U p ((sectionsMap K K' p U).hom x) = K.sectionsEquiv U p x :=
  AddEquiv.apply_symm_apply _ _

/-- Additive maps on the sections of a de Rham complex over an affine open subset agree if they
agree on the forms `a db₁ ∧ ⋯ ∧ db_p`. -/
theorem sections_hom_ext (K : Scheme.DeRhamComplex s) {p : ℕ} {U : X.affineOpens} {M : Type*}
    [AddCommGroup M] {f g : (K.complex.X (p : ℤ)).obj.obj (op U.1) →+ M}
    (h : letI := Scheme.sectionsAlgebraOverSpec s U.1
      ∀ (a : Γ(X, U.1)) (b : Fin p → Γ(X, U.1)),
        f ((K.sectionsEquiv U p).symm
          (a • exteriorPower.ιMulti _ p fun i => KaehlerDifferential.D E _ (b i))) =
        g ((K.sectionsEquiv U p).symm
          (a • exteriorPower.ιMulti _ p fun i => KaehlerDifferential.D E _ (b i)))) : f = g := by
  let := Scheme.sectionsAlgebraOverSpec s U.1
  ext x
  obtain ⟨y, rfl⟩ := (K.sectionsEquiv U p).symm.surjective x
  induction y using forms_induction with
  | zero => rw [map_zero, map_zero, map_zero]
  | add y z hy hz => rw [map_add, map_add, map_add, hy, hz]
  | smul a b => exact h a b

/-- The identity on the differential forms commutes with restrictions. -/
theorem sectionsMap_naturality (K K' : Scheme.DeRhamComplex s) (p : ℕ) {U V : X.affineOpens}
    (h : V.1 ≤ U.1) : (K.complex.X (p : ℤ)).obj.map (homOfLE h).op ≫ sectionsMap K K' p V =
      sectionsMap K K' p U ≫ (K'.complex.X (p : ℤ)).obj.map (homOfLE h).op := by
  refine ModuleCat.hom_ext (LinearMap.toAddMonoidHom_injective
    (sections_hom_ext K fun a b => (K'.sectionsEquiv V p).injective ?_))
  refine (sectionsEquiv_sectionsMap K K' p V _).trans ?_
  refine (K.sectionsEquiv_restrict U V h p a b).trans ?_
  refine (K'.sectionsEquiv_restrict U V h p a b).symm.trans ?_
  refine congrArg _ (congrArg _ ?_)
  exact (congrArg (K'.sectionsEquiv U p).symm ((K.sectionsEquiv U p).apply_symm_apply _)).symm

/-- The identity on the differential forms, as a map between the sheaves of two de Rham
complexes. -/
def sheafMap (K K' : Scheme.DeRhamComplex s) (p : ℕ) :
    K.complex.X (p : ℤ) ⟶ K'.complex.X (p : ℤ) where
  hom := TopCat.Sheaf.restrictHomEquivHom _ _ (isBasis_range_affineOpens X)
    { app U := sectionsMap K K' p U.unop
      naturality _ _ f := sectionsMap_naturality K K' p f.unop.hom.le }

theorem sheafMap_app (K K' : Scheme.DeRhamComplex s) (p : ℕ) (U : X.affineOpens) :
    (sheafMap K K' p).hom.app (op U.1) = sectionsMap K K' p U :=
  TopCat.Sheaf.extend_hom_app _ _ (isBasis_range_affineOpens X) _ U

theorem sectionsMap_comp (K K' : Scheme.DeRhamComplex s) (p : ℕ) (U : X.affineOpens) :
    sectionsMap K K' p U ≫ sectionsMap K' K p U = 𝟙 _ := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => (K.sectionsEquiv U p).injective ?_)
  exact (sectionsEquiv_sectionsMap K' K p U _).trans (sectionsEquiv_sectionsMap K K' p U x)

instance (K K' : Scheme.DeRhamComplex s) (p : ℕ) : IsIso (sheafMap K K' p) := by
  refine TopCat.Sheaf.isIso_iff_isIso_basis (isBasis_range_affineOpens X) fun U => ?_
  rw [sheafMap_app]
  exact ⟨sectionsMap K' K p U, sectionsMap_comp K K' p U, sectionsMap_comp K' K p U⟩

/-- The identity on the differential forms commutes with the differentials. -/
theorem sheafMap_d (K K' : Scheme.DeRhamComplex s) (p : ℕ) :
    sheafMap K K' p ≫ K'.complex.d (p : ℤ) ((p + 1 : ℕ) : ℤ) =
      K.complex.d (p : ℤ) ((p + 1 : ℕ) : ℤ) ≫ sheafMap K K' (p + 1) := by
  refine Sheaf.hom_ext (TopCat.Sheaf.hom_ext _ _ (isBasis_range_affineOpens X) fun U => ?_)
  change (sheafMap K K' p).hom.app (op U.1) ≫ (K'.complex.d _ _).hom.app (op U.1) =
    (K.complex.d _ _).hom.app (op U.1) ≫ (sheafMap K K' (p + 1)).hom.app (op U.1)
  rw [sheafMap_app, sheafMap_app]
  refine ModuleCat.hom_ext (LinearMap.toAddMonoidHom_injective
    (sections_hom_ext K fun a b => (K'.sectionsEquiv U (p + 1)).injective ?_))
  refine Eq.trans ?_ (sectionsEquiv_sectionsMap K K' (p + 1) U _).symm
  refine Eq.trans ?_ (K.sectionsEquiv_d U p a b).symm
  refine Eq.trans ?_ (K'.sectionsEquiv_d U p a b)
  exact congrArg (fun y => K'.sectionsEquiv U (p + 1) (((K'.complex.d (p : ℤ)
    ((p + 1 : ℕ) : ℤ)).hom.app (op U.1)).hom ((K'.sectionsEquiv U p).symm y)))
      ((K.sectionsEquiv U p).apply_symm_apply _)

/-- The isomorphism in one degree. -/
def component (K K' : Scheme.DeRhamComplex s) : ∀ p : ℤ, K.complex.X p ≅ K'.complex.X p
  | .ofNat p => asIso (sheafMap K K' p)
  | .negSucc p => (K.isZero_X_of_neg _ (Int.negSucc_lt_zero p)).iso
      (K'.isZero_X_of_neg _ (Int.negSucc_lt_zero p))

/-- **The algebraic de Rham complex is unique.** Two de Rham complexes of a scheme over a field are
isomorphic by an isomorphism that is the identity on the differential forms over every affine open
subset. -/
theorem exists_iso (K K' : Scheme.DeRhamComplex s) : ∃ e : K.complex ≅ K'.complex,
    ∀ (U : X.affineOpens) (p : ℕ) (x : (K.complex.X (p : ℤ)).obj.obj (op U.1)),
      K'.sectionsEquiv U p (((e.hom.f (p : ℤ)).hom.app (op U.1)).hom x) =
        K.sectionsEquiv U p x := by
  refine ⟨HomologicalComplex.Hom.isoOfComponents (component K K') fun i j hij => ?_,
    fun U p x => ?_⟩
  · obtain rfl : i + 1 = j := hij
    match i with
    | .ofNat p => exact sheafMap_d K K' p
    | .negSucc p => exact (K.isZero_X_of_neg _ (Int.negSucc_lt_zero p)).eq_of_src _ _
  · refine Eq.trans (congrArg _ ?_) (sectionsEquiv_sectionsMap K K' p U x)
    exact congrArg (fun f => f.hom x) (sheafMap_app K K' p U)

section Hodge

/-- A map of de Rham complexes restricted to the parts in degrees at least `p`. -/
def truncMap {K K' : Scheme.DeRhamComplex s} (φ : K.complex ⟶ K'.complex) (p : ℕ) :
    K.truncGE p ⟶ K'.truncGE p where
  f i := if h : (p : ℤ) ≤ i then eqToHom (X := (K.truncGE p).X i) (if_pos h) ≫ φ.f i ≫
    eqToHom (Y := (K'.truncGE p).X i) (if_pos h).symm else 0
  comm' i j hij := by
    have hij : i + 1 = j := hij
    by_cases hi : (p : ℤ) ≤ i
    · have hj : (p : ℤ) ≤ j := by omega
      simp [Scheme.DeRhamComplex.truncGE, hi, hj]
    · have hd : (K.truncGE p).d i j = 0 := dif_neg fun h => hi h.1
      simp [hi, hd]

theorem truncMap_comp_truncGEι {K K' : Scheme.DeRhamComplex s} (φ : K.complex ⟶ K'.complex)
    (p : ℕ) : truncMap φ p ≫ K'.truncGEι p = K.truncGEι p ≫ φ := by
  ext i : 1
  by_cases hi : (p : ℤ) ≤ i
  · simp only [truncMap, Scheme.DeRhamComplex.truncGEι, HomologicalComplex.comp_f, hi, ↓reduceDIte,
      Category.assoc]
    exact congrArg (_ ≫ φ.f i ≫ ·) (eqToHom_trans _ _) |>.trans (by simp)
  · simp [truncMap, Scheme.DeRhamComplex.truncGEι, hi]

universe w

variable [HasDerivedCategory.{w} (Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} E))]

/-- Maps of de Rham complexes keep the Hodge filtration. -/
theorem comp_mem_hodgeFiltration {K K' : Scheme.DeRhamComplex s} (φ : K.complex ⟶ K'.complex)
    {p m : ℕ} {z : K.cohomology m} (hz : z ∈ K.hodgeFiltration p m) :
    (show K'.cohomology m from z ≫ (shiftFunctor _ (m : ℤ)).map (DerivedCategory.Q.map φ)) ∈
      K'.hodgeFiltration p m := by
  obtain ⟨f, rfl⟩ := hz
  refine ⟨f ≫ (shiftFunctor _ (m : ℤ)).map (DerivedCategory.Q.map (truncMap φ p)), ?_⟩
  change (f ≫ _) ≫ (shiftFunctor _ (m : ℤ)).map (DerivedCategory.Q.map (K'.truncGEι p)) =
    (f ≫ (shiftFunctor _ (m : ℤ)).map (DerivedCategory.Q.map (K.truncGEι p))) ≫ _
  rw [Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp,
    ← Functor.map_comp, truncMap_comp_truncGEι]

/-- **De Rham cohomology with its Hodge filtration** does not depend on the choice of the de Rham
complex. -/
theorem exists_linearEquiv (K K' : Scheme.DeRhamComplex s) (m : ℕ) :
    ∃ e : K.cohomology m ≃ₗ[E] K'.cohomology m, ∀ p,
      (K.hodgeFiltration p m).map e.toLinearMap = K'.hodgeFiltration p m := by
  obtain ⟨φ, -⟩ := exists_iso K K'
  let ψ := (shiftFunctor _ (m : ℤ)).mapIso (DerivedCategory.Q.mapIso φ)
  let e : K.cohomology m ≃ₗ[E] K'.cohomology m := Linear.homCongr E (Iso.refl _) ψ
  have he (z) : e z = z ≫ ψ.hom :=
    (Linear.homCongr_apply _ _ _ _).trans (congrArg (· ≫ ψ.hom) (Category.id_comp z))
  have he' (z) : e.symm z = z ≫ ψ.inv :=
    (Linear.homCongr_symm_apply _ _ _ _).trans (Category.id_comp _)
  refine ⟨e, fun p => le_antisymm ?_ fun z hz => ⟨e.symm z, ?_, e.apply_symm_apply z⟩⟩
  · rintro _ ⟨z, hz, rfl⟩
    change e z ∈ _
    rw [he]
    exact comp_mem_hodgeFiltration φ.hom hz
  · rw [he']
    exact comp_mem_hodgeFiltration φ.inv hz

end Hodge

end ComplementaryLemmas.DeRham
