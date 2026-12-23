import Canon.Lemmas.ClassicalLanglands.LocalSystemCohomology.AffineCurve
import Canon.Lemmas.ClassicalLanglands.LocalSystemCohomology.ExactDifferentials
import Canon.Lemmas.ClassicalLanglands.LocalSystemCohomology.TrivialBundle

/-!
# De Rham cohomology of the trivial representation on an affine curve

For a local system over a field `R` on the smooth affine curve `Spec C` the first de Rham
cohomology of the trivial representation is `R ⊗ (Ω¹ / dC)`, the differentials of `C` modulo exact
ones.

## Main results

* `LocalSystemCohomology.covariantDerivative_oneSection`: the constant section is horizontal.
* `LocalSystemCohomology.nonempty_deRhamCohomology_one_equiv_modExact`.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory TopologicalSpace Opposite
  AlgebraicGeometry AlgebraicGeometry.Scheme.diagonalNeighbourhood AlgebraicGeometry.SchemeTorsor
  TensorProduct KaehlerDifferential
open ClassicalLanglands hiding associatedBundle
open ClassicalLanglands.CurveBridge (constants)

namespace LocalSystemCohomology

section Sections

variable {A : CommRingCat.{u}} {Y : Scheme.{u}} (f : Y ⟶ Spec A)

/-- The global sections of a module are those of the underlying sheaf over the constants. -/
def sectionsEquiv (M : Y.Modules) :
    Γ(M, ⊤) ≃+ (globalSections A Y.toTopCat).obj ((Scheme.Modules.toConstantScalars f).obj M) where
  toFun s := s
  invFun s := s
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- The constants act on the global sections of a module as functions. -/
theorem sectionsEquiv_smul (M : Y.Modules) (a : A) (s : Γ(M, ⊤)) :
    sectionsEquiv f M (Scheme.Modules.globalScalars f a • s) = a • sectionsEquiv f M s :=
  congrArg (fun b : Γ(Y, ⊤) => sectionsEquiv f M (b • s))
    (ConcreteCategory.congr_hom (Y.presheaf.map_id (op ⊤)) _).symm

/-- The composite of two maps of sheaves on global sections. -/
theorem map_comp_sectionsEquiv {M N : Y.Modules} {F : TopCat.Sheaf (ModuleCat.{u} A) Y.toTopCat}
    (φ : (Scheme.Modules.toConstantScalars f).obj M ⟶ (Scheme.Modules.toConstantScalars f).obj N)
    (ψ : (Scheme.Modules.toConstantScalars f).obj N ⟶ F) (s : Γ(M, ⊤)) :
    ((globalSections A Y.toTopCat).map ψ).hom (sectionsEquiv f N ((φ.hom.app (op ⊤)).hom s)) =
      ((globalSections A Y.toTopCat).map (φ ≫ ψ)).hom (sectionsEquiv f M s) :=
  rfl

end Sections

variable {k : Type u} [Field k]

section Forms

variable {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X S : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) (X ⊗ S)}
  (c : P.ConnectionAlongFst) {A : CommRingCat.{u}} (sA : S.left ⟶ Spec A) (V : FDComod.{u, u} k H)

variable (P) in
/-- The one-forms with values in an associated bundle, from the module of one-forms. -/
def formsEquiv : (globalSections A _).obj ((ConnectionAlongFst.scalars sA).obj
    (ConnectionAlongFst.formsModule P V)) ≃ₗ[A] (globalSections A _).obj
      (ConnectionAlongFst.oneForms P sA V) :=
  ((globalSections A _).mapIso (ConnectionAlongFst.formsIso P sA V)).toLinearEquiv

/-- The derivative on global sections. -/
theorem formsEquiv_derivativeApp (s : Γ(P.associatedBundle V, ⊤)) :
    formsEquiv P sA V (sectionsEquiv _ _ (c.derivativeApp sA V ⊤ s)) =
      ((globalSections A _).map (c.covariantDerivative sA V)).hom (sectionsEquiv _ _ s) := by
  have h : c.derivative sA V ≫ (ConnectionAlongFst.formsIso P sA V).hom =
      c.covariantDerivative sA V := by
    rw [ConnectionAlongFst.derivative, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← h]
  exact map_comp_sectionsEquiv _ (c.derivative sA V) (ConnectionAlongFst.formsIso P sA V).hom s

/-- **The constant section of the trivial bundle is horizontal.** -/
theorem covariantDerivative_oneSection :
    ((globalSections A _).map (c.covariantDerivative sA (FDComod.unitObj k H))).hom
      (sectionsEquiv _ _ (P.oneSection ⊤)) = 0 := by
  rw [← formsEquiv_derivativeApp, ConnectionAlongFst.derivativeApp_oneSection, map_zero, map_zero]

end Forms

/-- The functions on `X_R` as an algebra over `R`. -/
@[implicit_reducible]
def functionsAlgebra (X : Over (Spec (CommRingCat.of k))) (R : CommAlgCat.{u} k) :
    Algebra R Γ((X ⊗ (algSpec (CommRingCat.of k)).obj (op R)).left, ⊤) :=
  (Scheme.Modules.globalScalars (R := CommRingCat.of R)
    ((CartesianMonoidalCategory.snd X _).left ≫ 𝟙 _)).toAlgebra

attribute [local instance] functionsAlgebra

section Affine

variable {X : Over (Spec (CommRingCat.of k))}

/-- A map to the global sections that is linear over the functions is linear over the scalars. -/
def scalarsEquiv {R : CommAlgCat.{u} k}
    {M : (X ⊗ (algSpec (CommRingCat.of k)).obj (op R)).left.Modules} {N : Type u} [AddCommGroup N]
    [Module Γ((X ⊗ (algSpec (CommRingCat.of k)).obj (op R)).left, ⊤) N] [Module R N]
    [IsScalarTower R Γ((X ⊗ (algSpec (CommRingCat.of k)).obj (op R)).left, ⊤) N]
    (e : N ≃ₗ[Γ((X ⊗ (algSpec (CommRingCat.of k)).obj (op R)).left, ⊤)] Γ(M, ⊤)) :
    N ≃ₗ[R] (globalSections R _).obj ((Scheme.Modules.toConstantScalars (R := CommRingCat.of R)
      ((CartesianMonoidalCategory.snd X _).left ≫ 𝟙 _)).obj M) :=
  { e.toAddEquiv.trans (sectionsEquiv (A := CommRingCat.of R) _ M) with
    map_smul' := fun r n => by
      refine Eq.trans ?_ (sectionsEquiv_smul (A := CommRingCat.of R) _ M r (e n))
      refine congrArg (sectionsEquiv (A := CommRingCat.of R) _ M) ?_
      exact (congrArg e (algebraMap_smul _ r n).symm).trans (e.map_smul _ n) }

variable [IsSeparated X.hom]

/-- Over a field the differentials of an affine curve are the functions on the neighbourhood that
vanish on the diagonal. -/
theorem exists_isFormsMap_spec {K : Type u} [CommRing K] (hK : IsField K)
    (t : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k)) [IsAffine (X ⊗ Over.mk t).left] :
    letI := (Scheme.Modules.globalScalars (R := CommRingCat.of K)
      ((CartesianMonoidalCategory.snd X (Over.mk t)).left ≫ 𝟙 _)).toAlgebra
    ∃ θ : Ω[Γ((X ⊗ Over.mk t).left, ⊤)⁄K] →+
        Γ((firstOver X ⊗ Over.mk t).left, (firstFst X ▷ Over.mk t).left ⁻¹ᵁ ⊤),
      ConnectionAlongFst.IsFormsMap θ := by
  obtain ⟨F, rfl⟩ : ∃ F : Field K, F.toCommRing = ‹CommRing K› := ⟨hK.toField, rfl⟩
  have h := ConnectionAlongFst.exists_isFormsMap (X := X) t
    (isAffineOpen_top (X ⊗ Over.mk t).left)
  have e : constants (CartesianMonoidalCategory.snd X (Over.mk t)).left ⊤ =
      Scheme.Modules.globalScalars (R := CommRingCat.of K)
        ((CartesianMonoidalCategory.snd X (Over.mk t)).left ≫ 𝟙 _) := RingHom.ext fun c => by
    refine (ConcreteCategory.congr_hom ((X ⊗ Over.mk t).left.presheaf.map_id (op ⊤)) _).trans ?_
    exact congrArg (fun f : (X ⊗ Over.mk t).left ⟶ Spec (CommRingCat.of K) =>
      Scheme.Modules.globalScalars f c) (Category.comp_id _).symm
  rw [e] at h
  exact h

variable [IsAffine X.left] {R : CommAlgCat.{u} k} (hR : IsField R)

include hR in
/-- The same for the spectrum of an algebra. -/
theorem exists_isFormsMap_top :
    ∃ θ : Ω[Γ((X ⊗ (algSpec (CommRingCat.of k)).obj (op R)).left, ⊤)⁄R] →+
        Γ((firstOver X ⊗ (algSpec (CommRingCat.of k)).obj (op R)).left,
          (firstFst X ▷ (algSpec (CommRingCat.of k)).obj (op R)).left ⁻¹ᵁ ⊤),
      ConnectionAlongFst.IsFormsMap θ :=
  have : IsAffine (X ⊗ Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k R)))).left :=
    isAffine_tensor R
  exists_isFormsMap_spec (X := X) hR (Spec.map (CommRingCat.ofHom (algebraMap k R)))

variable {H : Type u} [CommRing H] [HopfAlgebra k H]

include hR in
/-- The one-forms with values in the trivial bundle over an affine curve are the differentials, and
the derivatives are the exact ones. -/
theorem exists_formSectionsEquiv
    (P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))
      (X ⊗ (algSpec (CommRingCat.of k)).obj (op R))) (c : P.ConnectionAlongFst) :
    ∃ e : Ω[Γ((X ⊗ (algSpec (CommRingCat.of k)).obj (op R)).left, ⊤)⁄R] ≃ₗ[R]
        (globalSections R _).obj (ConnectionAlongFst.oneForms P (A := CommRingCat.of R) (𝟙 _)
          (FDComod.unitObj k H)),
      (LinearMap.range (D R _).toLinearMap).map e.toLinearMap = LinearMap.range
        ((globalSections R _).map (c.covariantDerivative (A := CommRingCat.of R) (𝟙 _)
          (FDComod.unitObj k H))).hom := by
  obtain ⟨θ, hθ⟩ := exists_isFormsMap_top (X := X) hR
  obtain ⟨e, -, he⟩ := hθ.exists_equiv (P := P)
  have h := fun b => (congrArg (fun m => formsEquiv P (A := CommRingCat.of R) (𝟙 _)
    (FDComod.unitObj k H) (sectionsEquiv _ _ m)) (he c (𝟙 _) b)).trans
      (formsEquiv_derivativeApp c _ _ _)
  refine ⟨(scalarsEquiv e).trans (formsEquiv P (A := CommRingCat.of R) (𝟙 _) _),
    le_antisymm ?_ ?_⟩
  · rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩
    exact ⟨_, (h b).symm⟩
  · rintro _ ⟨s, rfl⟩
    obtain ⟨s, rfl⟩ := (sectionsEquiv (A := CommRingCat.of R) _ _).surjective s
    obtain ⟨b, rfl⟩ := (P.bijective_smul_oneSection ⊤).2 s
    exact ⟨_, ⟨b, rfl⟩, h b⟩

end Affine

/-- The functions on a fibre product of spectra are the tensor product. -/
theorem isPushout_of_isPullback_spec {A B C : CommRingCat.{u}} {f : A ⟶ B} {g : A ⟶ C}
    {P : Scheme.{u}} {p : P ⟶ Spec B} {q : P ⟶ Spec C}
    (h : IsPullback p q (Spec.map f) (Spec.map g)) :
    IsPushout f g ((Scheme.ΓSpecIso B).inv ≫ p.appTop) ((Scheme.ΓSpecIso C).inv ≫ q.appTop) :=
  (isPushout_appTop_of_isPullback h).of_iso (Scheme.ΓSpecIso _) (Scheme.ΓSpecIso _)
    (Scheme.ΓSpecIso _) (Iso.refl _) (Scheme.ΓSpecIso_naturality f) (Scheme.ΓSpecIso_naturality g)
    (by simp) (by simp)

variable (C : Type u) [CommRing C] [Algebra k C]

/-- The differentials modulo exact ones of the functions on `Spec C × Spec R`. -/
theorem nonempty_modExact_functions_equiv (R : CommAlgCat.{u} k) :
    Nonempty (ModExact R Γ(((Spec (CommRingCat.of C)).asOver (Spec (CommRingCat.of k)) ⊗
        (algSpec (CommRingCat.of k)).obj (op R)).left, ⊤) ≃ₗ[R] R ⊗[k] ModExact k C) := by
  let X := (Spec (CommRingCat.of C)).asOver (Spec (CommRingCat.of k))
  let B := Γ((X ⊗ (algSpec (CommRingCat.of k)).obj (op R)).left, ⊤)
  have hp : IsPullback (CartesianMonoidalCategory.fst X ((algSpec (CommRingCat.of k)).obj
      (op R))).left ((CartesianMonoidalCategory.snd X _).left ≫ 𝟙 _)
      (Spec.map (CommRingCat.ofHom (algebraMap k C)))
      (Spec.map (CommRingCat.ofHom (algebraMap k R))) := by
    rw [Category.comp_id]
    exact IsPullback.of_hasPullback _ _
  have h := isPushout_of_isPullback_spec hp
  let _ : Algebra C B := ((Scheme.ΓSpecIso (CommRingCat.of C)).inv ≫
    (CartesianMonoidalCategory.fst X _).left.appTop).hom.toAlgebra
  let _ : Algebra k B := ((algebraMap R B).comp (algebraMap k R)).toAlgebra
  have : IsScalarTower k R B := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k C B := .of_algebraMap_eq fun c =>
    (ConcreteCategory.congr_hom h.w c).symm
  have : Algebra.IsPushout k R C B := .symm (CommRingCat.isPushout_iff_isPushout.1 h)
  exact nonempty_modExact_equiv k R C B

instance isSeparated_spec_asOver :
    IsSeparated ((Spec (CommRingCat.of C)).asOver (Spec (CommRingCat.of k))).hom :=
  inferInstanceAs (IsSeparated (Spec.map _))

variable {C} {H : Type u} [CommRing H] [HopfAlgebra k H]
  [SmoothOfRelativeDimension 1 ((Spec (CommRingCat.of C)).asOver (Spec (CommRingCat.of k))).hom]

/-- **The first de Rham cohomology of the trivial representation on an affine curve** is the
differentials modulo the exact ones. -/
theorem nonempty_deRhamCohomology_one_equiv_modExact
    (A : LocalSystemPoint ((Spec (CommRingCat.of C)).asOver (Spec (CommRingCat.of k)))
      ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))
    (hA : IsField A.toBunPoint.algebra) :
    Nonempty (A.deRhamCohomology (FDComod.unitObj k H) 1 ≃ₗ[A.toBunPoint.algebra]
      A.toBunPoint.algebra ⊗[k] ModExact k C) := by
  have : IsAffine ((Spec (CommRingCat.of C)).asOver (Spec (CommRingCat.of k))).left :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of C)))
  obtain ⟨e₁⟩ := nonempty_deRhamCohomology_one_equiv A hA (FDComod.unitObj k H)
  obtain ⟨e₂, he₂⟩ := exists_formSectionsEquiv hA A.toBunPoint.torsor A.connection
  obtain ⟨e₃⟩ := nonempty_modExact_functions_equiv C A.toBunPoint.algebra
  exact ⟨(e₁.trans (Submodule.Quotient.equiv _ _ e₂ he₂).symm).trans e₃⟩

end LocalSystemCohomology
