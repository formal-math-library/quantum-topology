/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Linked.PointTransition
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.CoordinateCover
import Canon.Lemmas.ClassicalLanglands.Picard.AbelJacobi.SectionBundle
import Canon.Lemmas.FurtherProofs.LoopAtlas.SectionNear
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.ReductiveTorsors.CurveTorsors

/-!
# Points of torsors over two charts

A torsor of a reductive group on a curve has a point over a non-empty open subset, and then one near
the missing points. So it has points over two charts, and these differ by root elements and a point
of the torus.

## Main results

* `ClassicalLanglands.exists_points_chart`
-/

noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open HopfAlgebra ClassicalLanglands.BunG BeilinsonDrinfeldGrassmannian
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open LanglandsSpectral (groupPoint)

universe u

namespace ClassicalLanglands

/-- A map that lands in an open subscheme factors through it. -/
theorem exists_comp_eq_of_isOpenImmersion {B : Scheme.{u}} {V Y S : Over B} (j : V ⟶ Y)
    [IsOpenImmersion j.left] (a : S ⟶ Y) (h : Set.range a.left ⊆ Set.range j.left) :
    ∃ l : S ⟶ V, l ≫ j = a :=
  ⟨Over.homMk (IsOpenImmersion.lift j.left a.left h) (by
    rw [← Over.w j, IsOpenImmersion.lift_fac_assoc, Over.w]),
      Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)⟩

/-- The localisation at a function is an open subscheme. -/
theorem isOpenImmersion_away {k A : Type u} [Field k] [CommRing A] [Algebra k A] (b : A) :
    IsOpenImmersion (algHomEquivSpec (IsScalarTower.toAlgHom k A (Localization.Away b))).left :=
  inferInstanceAs (IsOpenImmersion (Spec.map
    (CommRingCat.ofHom (algebraMap A (Localization.Away b)))))

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X Y : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

/-- **A torsor on a curve has a point over one of two charts.** -/
theorem exists_point_chart₀ [CharZero k] [ConnectedSpace (PrimeSpectrum H)]
    (hH : HopfAlgebra.IsReductive k H) (P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y)
    (e : X ⟶ Y) :
    ∃ (C : TwoChartCover X.hom)
      (σ : (Spec (.of C.toTwoChartCurve.A₀)).asOver (Spec (.of k)) ⟶ P.tot),
      σ ≫ P.proj = C.ι₀ ≫ e := by
  have : Algebra.FinitePresentation k H := .of_finiteType.1 ‹_›
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  have : Algebra.FiniteType k C.toTwoChartCurve.A₀ := C.toTwoChartCurve.finiteType₀
  obtain ⟨T, q, hq⟩ := BunG.exists_isBaseChange_torsor P (C.ι₀ ≫ e)
  obtain ⟨b, hb, ⟨s⟩⟩ := SatakeTheory.CoarseFunctor.exists_section_away k hH T
  have : IsDomain (Localization.Away b) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hb)
  let i := algHomEquivSpec (IsScalarTower.toAlgHom k C.toTwoChartCurve.A₀ (Localization.Away b))
  have hi : IsOpenImmersion i.left := isOpenImmersion_away b
  have hc : IsOpenImmersion C.ι₀.left := C.isOpenPair_ι.left
  have hj : IsOpenImmersion (i ≫ C.ι₀).left := by
    rw [Over.comp_left]
    infer_instance
  have hne : Nonempty (i ≫ C.ι₀).left.opensRange :=
    ⟨⟨(i ≫ C.ι₀).left (⊥ : PrimeSpectrum (Localization.Away b)), ⟨_, rfl⟩⟩⟩
  have : Nonempty (⊤ : X.left.Opens) := hne.map fun x ↦ ⟨x.1, trivial⟩
  obtain ⟨C', hC', -⟩ := Picard.exists_twoChartCover_le X.hom
    (U := (i ≫ C.ι₀).left.opensRange) (V := ⊤) (by simp)
  obtain ⟨l, hl⟩ := exists_comp_eq_of_isOpenImmersion (i ≫ C.ι₀) C'.ι₀
    (C'.isAffineOpen₀.range_fromSpec.le.trans hC')
  refine ⟨C', l ≫ T.point (s.restrictScalars k) ≫ q, ?_⟩
  have h : (s.restrictScalars k).comp (IsScalarTower.toAlgHom k C.toTwoChartCurve.A₀ T.A) =
      IsScalarTower.toAlgHom k C.toTwoChartCurve.A₀ (Localization.Away b) := AlgHom.ext s.commutes
  simp only [Category.assoc]
  rw [hq.isPullback.w, AffineTorsor.point_proj_assoc, h, ← hl, Category.assoc, Category.assoc]

omit [IsAlgClosed k] in
/-- The coordinate of the second chart has a zero. -/
theorem _root_.ClassicalLanglands.Picard.TwoChartCurve.not_isUnit_s (C : TwoChartCurve k) :
    ¬ IsUnit C.s := fun h ↦ by
  have : IsLocalHom (Polynomial.aeval C.s : Polynomial k →ₐ[k] C.A₁).toRingHom :=
    C.finite₁.to_isIntegral.isLocalHom (transcendental_iff_injective.1 C.transcendental₁)
  exact Polynomial.not_isUnit_X (IsLocalHom.map_nonunit (f := (Polynomial.aeval C.s :
    Polynomial k →ₐ[k] C.A₁).toRingHom) (Polynomial.X : Polynomial k)
      (show IsUnit (Polynomial.aeval C.s Polynomial.X) by rwa [Polynomial.aeval_X]))

/-- **A torsor on a curve has points over two charts** that differ by root elements and a point of
the torus. -/
theorem exists_points_chart [CharZero k] [ConnectedSpace (PrimeSpectrum H)]
    (hH : HopfAlgebra.IsReductive k H) {ι Λ M : Type*} [AddCommGroup Λ] [AddCommGroup M]
    (D : CellDatum k H ι Λ M) (P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y)
    (e : X ⟶ Y) :
    ∃ (C : TwoChartCover X.hom)
      (σ₀ : (Spec (.of C.toTwoChartCurve.A₀)).asOver (Spec (.of k)) ⟶ P.tot)
      (σ₁ : (Spec (.of C.toTwoChartCurve.A₁)).asOver (Spec (.of k)) ⟶ P.tot),
      σ₀ ≫ P.proj = C.ι₀ ≫ e ∧ σ₁ ≫ P.proj = C.ι₁ ≫ e ∧
        ∃ γ ∈ D.elementary C.toTwoChartCurve.A, ∃ t : Multiplicative Λ →* C.toTwoChartCurve.A,
          lift (algHomEquivSpec C.toTwoChartCurve.i₀ ≫ σ₀) (groupPoint (γ * D.tor t)) ≫ P.act =
            algHomEquivSpec C.toTwoChartCurve.i₁ ≫ σ₁ := by
  have : Algebra.FinitePresentation k H := .of_finiteType.1 ‹_›
  have : Algebra.Smooth k H := hH.1
  obtain ⟨C, σ, hσ⟩ := exists_point_chart₀ hH P e
  have : Algebra.FiniteType k C.toTwoChartCurve.A₁ := C.toTwoChartCurve.finiteType₁
  obtain ⟨T, q, hq⟩ := BunG.exists_isBaseChange_torsor P (C.ι₁ ≫ e)
  obtain ⟨w, hw, hw'⟩ := hq.isPullback.exists_lift (algHomEquivSpec C.toTwoChartCurve.i₀ ≫ σ)
    (algHomEquivSpec C.toTwoChartCurve.i₁) (by
      rw [Category.assoc, hσ, ← Category.assoc, C.isPullback_ι.w, Category.assoc])
  obtain ⟨s₀, rfl⟩ := T.exists_point_eq w
  let _ := C.toTwoChartCurve.i₁.toRingHom.toAlgebra
  have := C.toTwoChartCurve.isLocalization₁
  let a : C.toTwoChartCurve.A ≃ₐ[C.toTwoChartCurve.A₁] Localization.Away C.toTwoChartCurve.s :=
    IsLocalization.algEquiv (Submonoid.powers C.toTwoChartCurve.s) _ _
  let s : T.A →ₐ[C.toTwoChartCurve.A₁] Localization.Away C.toTwoChartCurve.s :=
    a.toAlgHom.comp { s₀ with commutes' := AffineTorsor.apply_algebraMap_of_point_proj hw' }
  obtain ⟨h, s', hc, hs⟩ := D.exists_section_near T (b := C.toTwoChartCurve.s) (fun h ↦
    Polynomial.X_ne_zero (transcendental_iff_injective.1 C.toTwoChartCurve.transcendental₁
      (by simpa using h))) s
  -- the open part of the second chart where the new section lives
  let i := algHomEquivSpec (IsScalarTower.toAlgHom k C.toTwoChartCurve.A₁ (Localization.Away h))
  have hi : IsOpenImmersion i.left := isOpenImmersion_away h
  have hι : IsOpenImmersion C.ι₁.left := C.isOpenPair_ι.right
  have hι₀ : IsOpenImmersion C.ι₀.left := C.isOpenPair_ι.left
  have hj : IsOpenImmersion (i ≫ C.ι₁).left := by
    rw [Over.comp_left]
    infer_instance
  have hh : h ≠ 0 := fun e ↦ C.toTwoChartCurve.not_isUnit_s (isCoprime_zero_right.1 (e ▸ hc))
  have : IsDomain (Localization.Away h) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hh)
  have hcov : C.U₀ ⊔ (i ≫ C.ι₁).left.opensRange = ⊤ := by
    refine top_unique fun x _ ↦ ?_
    obtain ⟨y, rfl⟩ | ⟨y, rfl⟩ := C.isOpenPair_ι.covers x
    · exact .inl (C.isAffineOpen₀.range_fromSpec.le ⟨y, rfl⟩)
    by_cases hy : h ∈ (show PrimeSpectrum C.toTwoChartCurve.A₁ from y).asIdeal
    · obtain ⟨z, rfl⟩ := (PrimeSpectrum.localization_away_comap_range C.toTwoChartCurve.A
        C.toTwoChartCurve.s).ge fun hs ↦ (show PrimeSpectrum C.toTwoChartCurve.A₁ from y).2.ne_top
          ((Ideal.eq_top_iff_one _).2 (by
            obtain ⟨u, v, huv⟩ := hc
            exact huv ▸ add_mem (Ideal.mul_mem_left _ u hs) (Ideal.mul_mem_left _ v hy)))
      exact .inl ((congrArg (· ∈ C.U₀)
        (congr($(congrArg CommaMorphism.left C.isPullback_ι.w) z))).mp
          (C.isAffineOpen₀.range_fromSpec.le ⟨_, rfl⟩))
    · obtain ⟨z, rfl⟩ := (PrimeSpectrum.localization_away_comap_range (Localization.Away h) h).ge hy
      exact .inr ⟨z, rfl⟩
  have : Nonempty C.U₀ := C.nonempty_inf.map fun x ↦ ⟨x.1, x.2.1⟩
  have : Nonempty (i ≫ C.ι₁).left.opensRange :=
    ⟨⟨(i ≫ C.ι₁).left (⊥ : PrimeSpectrum (Localization.Away h)), ⟨_, rfl⟩⟩⟩
  obtain ⟨C', hC₀, hC₁⟩ := Picard.exists_twoChartCover_le X.hom hcov
  -- the maps from the charts of the finer cover
  obtain ⟨l₀, hl₀⟩ := exists_comp_eq_of_isOpenImmersion C.ι₀ C'.ι₀
    (C'.isAffineOpen₀.range_fromSpec.le.trans ((SetLike.coe_subset_coe.2 hC₀).trans
      C.isAffineOpen₀.range_fromSpec.ge))
  obtain ⟨l₁, hl₁⟩ := exists_comp_eq_of_isOpenImmersion (i ≫ C.ι₁) C'.ι₁
    (C'.isAffineOpen₁.range_fromSpec.le.trans hC₁)
  obtain ⟨l, hl, hl'⟩ := C.isPullback_ι.exists_lift (algHomEquivSpec C'.toTwoChartCurve.i₀ ≫ l₀)
    (algHomEquivSpec C'.toTwoChartCurve.i₁ ≫ l₁ ≫ i) (by
      rw [Category.assoc, Category.assoc, Category.assoc, hl₀, hl₁, C'.isPullback_ι.w])
  obtain ⟨r, rfl⟩ := algHomEquivSpec.surjective l₁
  obtain ⟨f₀, rfl⟩ := algHomEquivSpec.surjective l
  let ρ := C'.toTwoChartCurve.i₁.comp r
  let _ : Algebra C.toTwoChartCurve.A₁ C'.toTwoChartCurve.A := (ρ.comp
    (IsScalarTower.toAlgHom k C.toTwoChartCurve.A₁ (Localization.Away h))).toRingHom.toAlgebra
  have : IsScalarTower k C.toTwoChartCurve.A₁ C'.toTwoChartCurve.A := .of_algebraMap_eq fun c ↦
    ((ρ.comp (IsScalarTower.toAlgHom k C.toTwoChartCurve.A₁ (Localization.Away h))).commutes c).symm
  have hf₀ : f₀.comp C.toTwoChartCurve.i₁ = ρ.comp
      (IsScalarTower.toAlgHom k C.toTwoChartCurve.A₁ (Localization.Away h)) :=
    algHomEquivSpec.injective (by
      rw [algHomEquivSpec_comp, hl', algHomEquivSpec_comp, algHomEquivSpec_comp, Category.assoc])
  obtain ⟨γ, hγ, t, ht⟩ := hs
    (({ f₀ with commutes' := DFunLike.congr_fun hf₀ } : _ →ₐ[_] _).comp a.symm.toAlgHom)
    { ρ with commutes' := fun _ ↦ rfl }
  refine ⟨C', l₀ ≫ σ, algHomEquivSpec r ≫ T.point (s'.restrictScalars k) ≫ q, ?_, ?_, γ, hγ, t, ?_⟩
  · rw [Category.assoc, hσ, reassoc_of% hl₀]
  · have h : (s'.restrictScalars k).comp (IsScalarTower.toAlgHom k C.toTwoChartCurve.A₁ T.A) =
        IsScalarTower.toAlgHom k C.toTwoChartCurve.A₁ (Localization.Away h) :=
      AlgHom.ext s'.commutes
    simp only [Category.assoc]
    rw [hq.isPullback.w, AffineTorsor.point_proj_assoc, h, ← hl₁, Category.assoc, Category.assoc]
  · have h₁ := AffineTorsor.comp_point_assoc T ρ (s'.restrictScalars k) q
    have h₂ := AffineTorsor.comp_point_assoc T f₀ s₀ q
    rw [hw, reassoc_of% hl] at h₂
    rw [h₂, hq.lift_act, AffineTorsor.lift_point]
    refine Eq.trans (congrArg (T.point · ≫ q) (Eq.trans ?_ ht.symm)) (h₁.symm.trans ?_)
    · refine congrArg (T.isAlgebraCoaction.act · _) (AlgHom.ext fun x ↦ congrArg f₀ ?_)
      exact (a.symm_apply_apply (s₀ x)).symm
    · rw [algHomEquivSpec_comp, Category.assoc]

end ClassicalLanglands
