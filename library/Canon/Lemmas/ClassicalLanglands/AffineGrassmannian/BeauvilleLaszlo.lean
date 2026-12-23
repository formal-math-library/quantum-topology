/-
Restriction from a curve to the disc at a point.
-/
import Canon.ClassicalLanglands.AffineGrassmannian
import Canon.ClassicalLanglands.BeilinsonDrinfeld
import Canon.Lemmas.ClassicalLanglands.AffineGrassmannian.CurveParameter
import Canon.Lemmas.ClassicalLanglands.AffineGrassmannian.Disc
import Canon.Lemmas.ClassicalLanglands.AffineGrassmannian.ParameterClasses
import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.GluingClasses

/-!
# Restriction to the disc at a point

Let `X` be separated and locally of finite type over a field, `x` a rational point and `t` a
uniformiser at `x`.  For an affine group with a matrix model, inverse image along the disc is
bijective from classes of torsors on `X × Spec R` trivialised away from `x` to classes of torsors
on `Spec R⟦t⟧` trivialised on `Spec R((t))`.

## Main results

* `AlgebraicGeometry.IsUniformizerAt.restrictToDisc_bijective`: the bijection.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits
open AlgebraicGeometry.BeilinsonDrinfeld (chartMap isOpenImmersion_whiskerRight_left)
open BeilinsonDrinfeldGrassmannian (IsOpenPair isPullback_of_preimage)
open scoped TensorProduct PowerSeries

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- The product of an affine open with an affine scheme is open in the product. -/
theorem isOpenImmersion_chartMap_includeRight {A : Type u} [CommRing A] [Algebra k A]
    (w : (Spec (.of A)).asOver (Spec (CommRingCat.of k)) ⟶ X) [IsOpenImmersion w.left]
    (R : Type u) [CommRing R] [Algebra k R] :
    IsOpenImmersion
      (chartMap R w (Algebra.TensorProduct.includeRight : A →ₐ[k] R ⊗[k] A)).left := by
  have heq : chartMap R w (Algebra.TensorProduct.includeRight : A →ₐ[k] R ⊗[k] A) =
      specTensorHom R A ≫ (β_ _ _).hom ≫ w ▷ _ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [chartMap, specTensorHom]
    · have : IsScalarTower.toAlgHom k R (R ⊗[k] A) = Algebra.TensorProduct.includeLeft := rfl
      simp [chartMap, specTensorHom, this]
  have := isOpenImmersion_whiskerRight_left w ((Spec (.of R)).asOver (Spec (.of k)))
  have h2 : IsIso (specTensorHom (k := k) R A).left :=
    inferInstanceAs (IsIso ((Over.forget _).map (specTensorHom (k := k) R A)))
  have h3 : IsIso (β_ ((Spec (.of R)).asOver (Spec (.of k)))
      ((Spec (.of A)).asOver (Spec (.of k)))).hom.left :=
    inferInstanceAs (IsIso ((Over.forget _).map (β_ ((Spec (.of R)).asOver (Spec (.of k)))
      ((Spec (.of A)).asOver (Spec (.of k)))).hom))
  rw [heq, Over.comp_left, Over.comp_left]
  infer_instance

/-- A point of the product over a point of an affine open lies in the product with the open. -/
theorem mem_range_chartMap_includeRight {A : Type u} [CommRing A] [Algebra k A]
    (w : (Spec (.of A)).asOver (Spec (CommRingCat.of k)) ⟶ X)
    (R : Type u) [CommRing R] [Algebra k R]
    (y : (X ⊗ (Spec (.of R)).asOver (Spec (.of k))).left)
    (hy : (fst X ((Spec (.of R)).asOver (Spec (.of k)))).left y ∈ Set.range w.left) :
    y ∈ Set.range
      (chartMap R w (Algebra.TensorProduct.includeRight : A →ₐ[k] R ⊗[k] A)).left := by
  let T := (Spec (.of R)).asOver (Spec (CommRingCat.of k))
  have hsq := (isPullback_map_fst w T).map (Over.forget _)
  obtain ⟨q, hq⟩ := hy
  obtain ⟨p, hp, -⟩ := Scheme.exists_preimage_of_isPullback hsq y q hq.symm
  let e := specTensorIso (k := k) R A ≪≫ β_ _ _
  refine ⟨e.inv.left p, ?_⟩
  have heq : e.inv ≫ chartMap R w Algebra.TensorProduct.includeRight =
      lift (fst _ T ≫ w) (snd _ T) := by
    rw [Iso.inv_comp_eq]
    apply CartesianMonoidalCategory.hom_ext
    · simp [e, chartMap, T]
    · have : IsScalarTower.toAlgHom k R (R ⊗[k] A) = Algebra.TensorProduct.includeLeft := rfl
      simp [e, chartMap, T, this]
  exact (congrArg (fun φ : _ ⟶ X ⊗ T => φ.left p) heq).trans hp

/-- An algebra map that inverts `f` extends to the localisation at `f`. -/
theorem exists_algHom_away {S K T : Type*} [CommRing S] [Algebra k S] [CommRing K] [Algebra k K]
    [Algebra S K] [IsScalarTower k S K] [CommRing T] [Algebra k T] {f : S}
    [IsLocalization.Away f K] (g : S →ₐ[k] T) (hu : IsUnit (g f)) :
    ∃ ψ : K →ₐ[k] T, ψ.comp (IsScalarTower.toAlgHom k S K) = g :=
  ⟨IsLocalization.Away.liftAlgHom f hu, AlgHom.ext fun a => IsLocalization.Away.lift_eq f hu a⟩

namespace IsUniformizerAt

variable {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage x)}

variable {A : Type u} [CommRing A] [Algebra k A]
  {w : (Spec (.of A)).asOver (Spec (CommRingCat.of k)) ⟶ X} {t₀ : A} {e : A →ₐ[k] k⟦X⟧}

/-- The expansion of the functions on `Spec A × Spec R` given by an expansion of those on
`Spec A`. -/
def expansionWith (e : A →ₐ[k] k⟦X⟧) (R : Type u) [CommRing R] [Algebra k R] :
    R ⊗[k] A →ₐ[k] R⟦X⟧ :=
  Algebra.TensorProduct.lift (IsScalarTower.toAlgHom k R R⟦X⟧)
    ((PowerSeries.mapAlgHom (Algebra.ofId k R)).comp e) fun _ _ => .all _ _

/-- The expansion of the base change of the parameter. -/
theorem expansionWith_one_tmul (R : Type u) [CommRing R] [Algebra k R]
    (he : e t₀ = PowerSeries.X) :
    expansionWith e R ((1 : R) ⊗ₜ[k] t₀) = PowerSeries.X := by
  rw [expansionWith, Algebra.TensorProduct.lift_tmul, map_one, one_mul, AlgHom.comp_apply, he]
  exact PowerSeries.map_X _

/-- The expansion is linear over the base. -/
theorem expansionWith_algebraMap (R : Type u) [CommRing R] [Algebra k R] (e : A →ₐ[k] k⟦X⟧)
    (r : R) : expansionWith e R (algebraMap R (R ⊗[k] A) r) = algebraMap R R⟦X⟧ r := by
  rw [expansionWith, Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.lift_tmul,
    map_one, mul_one]
  rfl

/-- The chart followed by the expansion is the family of discs. -/
theorem algHomEquivSpec_expansionWith_comp (ht : IsUniformizerAt x t)
    (hdisc : discMap ht = algHomEquivSpec e ≫ w) (R : Type u) [CommRing R] [Algebra k R] :
    algHomEquivSpec (expansionWith e R) ≫
      chartMap R w (Algebra.TensorProduct.includeRight : A →ₐ[k] R ⊗[k] A) = discMapOver ht R := by
  apply CartesianMonoidalCategory.hom_ext
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_fst _ _)).trans
      (Eq.trans ?_ (lift_fst _ _).symm))
    refine Eq.trans ?_ (congrArg (_ ≫ ·) hdisc.symm)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ w) ?_).trans (Category.assoc _ _ _))
    refine (algHomEquivSpec_comp _ _).symm.trans ?_
    rw [show (expansionWith e R).comp Algebra.TensorProduct.includeRight =
      (PowerSeries.mapAlgHom (Algebra.ofId k R)).comp e from
        Algebra.TensorProduct.lift_comp_includeRight _ _ fun _ _ => Commute.all _ _]
    exact algHomEquivSpec_comp _ _
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_snd _ _)).trans
      (Eq.trans ?_ (lift_snd _ _).symm))
    refine (algHomEquivSpec_comp _ _).symm.trans ?_
    exact Over.OverMorphism.ext
      (congrArg (fun g : R →+* R⟦X⟧ => Spec.map (CommRingCat.ofHom g))
        (RingHom.ext (expansionWith_algebraMap R e)))

/-- The chart contains every point over the point of the curve, and meets the part away from it
in the basic open of the parameter. -/
theorem exists_isPullback_chartMap [IsSeparated X.hom] (hw : IsOpenImmersion w.left)
    (hxw : ratPointImage x ∈ Set.range w.left)
    (hzero : ∀ p : PrimeSpectrum A, w.left p = ratPointImage x ↔ t₀ ∈ p.asIdeal)
    (R : Type u) [CommRing R] [Algebra k R] :
    ∃ iO, IsPullback (algHomEquivSpec
        (IsScalarTower.toAlgHom k (R ⊗[k] A) (Localization.Away ((1 : R) ⊗ₜ[k] t₀)))) iO
        (chartMap R w (Algebra.TensorProduct.includeRight : A →ₐ[k] R ⊗[k] A))
        (openInclusion (punctureAt x ((Spec (.of R)).asOver (Spec (CommRingCat.of k))))) ∧
      IsOpenPair (chartMap R w (Algebra.TensorProduct.includeRight : A →ₐ[k] R ⊗[k] A))
        (openInclusion (punctureAt x ((Spec (.of R)).asOver (Spec (CommRingCat.of k))))) := by
  let O := punctureAt x ((Spec (.of R)).asOver (Spec (CommRingCat.of k)))
  let f : R ⊗[k] A := (1 : R) ⊗ₜ[k] t₀
  let K := Localization.Away f
  let jW := chartMap R w (Algebra.TensorProduct.includeRight : A →ₐ[k] R ⊗[k] A)
  have hjW : IsOpenImmersion jW.left := isOpenImmersion_chartMap_includeRight w R
  have hfst : ∀ p : PrimeSpectrum (R ⊗[k] A), (fst X _).left (jW.left p) =
      w.left (PrimeSpectrum.comap
        (Algebra.TensorProduct.includeRight : A →ₐ[k] R ⊗[k] A).toRingHom p) := fun p =>
    congrArg (fun φ : (Spec (.of (R ⊗[k] A))).asOver (Spec (.of k)) ⟶ X => φ.left p)
      (lift_fst _ _)
  have hrange : ∀ p : PrimeSpectrum (R ⊗[k] A),
      p ∈ Set.range (PrimeSpectrum.comap (algebraMap (R ⊗[k] A) K)) ↔ jW.left p ∈ O := fun p => by
    rw [PrimeSpectrum.localization_away_comap_range K f]
    show _ ↔ ¬((fst X _).left (jW.left p) = ratPointImage x)
    rw [hfst, hzero]
    rfl
  have hK : IsOpenImmersion
      (algHomEquivSpec (IsScalarTower.toAlgHom k (R ⊗[k] A) K)).left := by
    rw [algHomEquivSpec_left]
    exact IsOpenImmersion.of_isLocalization f
  have hO : IsOpenImmersion (openInclusion O).left := inferInstanceAs (IsOpenImmersion O.ι)
  let iO : (Spec (.of K)).asOver (Spec (.of k)) ⟶ Over.mk (O.ι ≫ (X ⊗ _).hom) :=
    Over.homMk
      (IsOpenImmersion.lift O.ι
        (algHomEquivSpec (IsScalarTower.toAlgHom k (R ⊗[k] A) K) ≫ jW).left (by
          rintro _ ⟨q, rfl⟩
          rw [Scheme.Opens.range_ι]
          exact (hrange (PrimeSpectrum.comap (algebraMap (R ⊗[k] A) K) q)).1 ⟨q, rfl⟩))
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (IsOpenImmersion.lift_fac _ _ _)).trans
          (Over.w (algHomEquivSpec (IsScalarTower.toAlgHom k (R ⊗[k] A) K) ≫ jW))))
  have wO : iO ≫ openInclusion O =
      algHomEquivSpec (IsScalarTower.toAlgHom k (R ⊗[k] A) K) ≫ jW :=
    Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)
  refine ⟨iO, isPullback_of_preimage wO.symm fun z p hp => (hrange z).2 (hp ▸ p.2),
    hjW, hO, fun y => ?_⟩
  by_cases hy : (fst X _).left y = ratPointImage x
  · exact Or.inl (mem_range_chartMap_includeRight w R y (hy ▸ hxw))
  · exact Or.inr ⟨⟨y, hy⟩, rfl⟩

/-- **Restriction to the disc is bijective**: a torsor on `X × Spec R` trivialised away from `x`
is the same as a torsor on the disc at `x` trivialised on the punctured disc. -/
theorem restrictToDisc_bijective [IsSeparated X.hom] [LocallyOfFiniteType X.hom]
    (ht : IsUniformizerAt x t) {H : Type u} [CommRing H] [HopfAlgebra k H]
    [Algebra.FinitePresentation k H] (M : HopfAlgebra.MatrixModel k H) (R : CommAlgCat.{u} k) :
    Function.Bijective
      ((restrictToDisc ((Spec (.of H)).asOver (Spec (CommRingCat.of k))) ht).app R) := by
  obtain ⟨A, _, _, w, e, t₀, hw, hpar, he, hdisc, hxw, hzero⟩ := ht.exists_parameterChart
  obtain ⟨iO, hD, hpair⟩ := exists_isPullback_chartMap hw hxw hzero R
  have hB₁ := BeilinsonDrinfeldGrassmannian.pullback_bijective
    (G := (Spec (.of H)).asOver (Spec (CommRingCat.of k))) hD hpair
  let f : R ⊗[k] A := (1 : R) ⊗ₜ[k] t₀
  let φ := expansionWith e R
  have hφ : φ f = PowerSeries.X := expansionWith_one_tmul R he
  have hunit : IsUnit ((IsScalarTower.toAlgHom k R⟦X⟧ (LaurentSeries R)).comp φ f) := by
    rw [AlgHom.comp_apply, hφ]
    exact IsLocalization.map_units (LaurentSeries R)
      (⟨PowerSeries.X, 1, pow_one _⟩ : Submonoid.powers (PowerSeries.X : R⟦X⟧))
  obtain ⟨ψ, hψ⟩ := exists_algHom_away (K := Localization.Away f)
    ((IsScalarTower.toAlgHom k R⟦X⟧ (LaurentSeries R)).comp φ) hunit
  have w' : algHomEquivSpec ψ ≫
      algHomEquivSpec (IsScalarTower.toAlgHom k (R ⊗[k] A) (Localization.Away f)) =
      algHomEquivSpec (IsScalarTower.toAlgHom k R⟦X⟧ (LaurentSeries R)) ≫ algHomEquivSpec φ := by
    rw [← algHomEquivSpec_comp, ← algHomEquivSpec_comp, hψ]
  have : IsLocalization.Away (φ f) (LaurentSeries R) := by
    rw [hφ]; exact LaurentSeries.of_powerSeries_localization
  have hB₂ := M.pullback_bijective_of_isParameter (R := R) φ ψ w' (hpar.one_tmul R)
    (by rw [hφ]; exact PowerSeries.isParameter_X) (expansionWith_algebraMap R e)
  have hcomp := algHomEquivSpec_expansionWith_comp ht hdisc R
  have hcomp' : algHomEquivSpec ψ ≫ iO = puncturedDiscMapOver R ht := by
    refine hom_ext_openInclusion ?_
    rw [Category.assoc, ← hD.w, reassoc_of% w', hcomp]
    exact (puncturedDiscMapOver_comp ht R).symm
  refine Eq.mp (congrArg Function.Bijective ?_) (hB₂.comp hB₁)
  funext c
  exact (TrivialisedTorsor.Class.pullback_pullback c _ iO hD.w.symm _ _ w').trans
    (TrivialisedTorsor.Class.pullback_congr c hcomp hcomp' _)

end IsUniformizerAt

end AlgebraicGeometry

end
