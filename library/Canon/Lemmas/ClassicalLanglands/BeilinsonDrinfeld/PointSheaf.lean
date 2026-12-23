import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.Chart
import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.OpenFamilyGlue
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.Algebra.Category.Ring.Constructions

/-!
# Points of the Beilinson–Drinfeld Grassmannian form a Zariski sheaf

Where charts exist locally, the complement of the graphs is flatly dense.  Then points over
`Spec R` are determined on, and glue from, the members of a cover by basic opens.

## Main results

* `AlgebraicGeometry.BeilinsonDrinfeld.isFlatlyDense_offGraphs`
* `AlgebraicGeometry.BeilinsonDrinfeld.Point.ext_of_span`: points are separated.
* `AlgebraicGeometry.BeilinsonDrinfeld.Point.exists_glue`: points glue.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits
open scoped TensorProduct
open BeilinsonDrinfeldGrassmannian (IsOpenFamily IsFlatlyDense)

namespace AlgebraicGeometry.BeilinsonDrinfeld

section General

variable {k : CommRingCat.{u}} {X T T' : Over (Spec k)}

/-- Changing the test scheme in a product is a base change. -/
theorem isPullback_whiskerLeft_snd (X : Over (Spec k)) (f : T' ⟶ T) :
    IsPullback (X ◁ f) (snd X T') (snd X T) f :=
  ⟨⟨whiskerLeft_snd X f⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => lift (s.fst ≫ fst X T) s.snd)
    (fun s => CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp [s.condition]))
    (fun s => by simp)
    (fun s m h₁ h₂ => CartesianMonoidalCategory.hom_ext _ _
      (by simpa using congrArg (· ≫ fst X T) h₁) (by simpa using h₂))⟩⟩

variable [IsSeparated X.hom] {I : Type u} [Finite I]

/-- The complement of the graphs over a changed test scheme is the inverse image. -/
theorem offGraphs_comp_eq (f : T' ⟶ T) (x : T ⟶ power X I) :
    offGraphs (f ≫ x) = (X ◁ f).left ⁻¹ᵁ offGraphs x := by
  refine le_antisymm (offGraphs_comp_le f x) fun z hz => mem_offGraphs.2 ?_
  rintro i ⟨t, rfl⟩
  rw [coord_comp] at hz
  exact mem_offGraphs.1 (show _ ∈ offGraphs x from hz) i ⟨f.left t,
    (congrArg (fun g => g.left t) (graph_comp_whiskerLeft f (coord x i))).symm⟩

variable {G : Over (Spec k)} [GrpObj G]

omit [IsSeparated X.hom] in
/-- Equal points have equal classes on any smaller open. -/
theorem Point.cls_eq_of_eq [IsSeparated X.hom] {P Q : Point X G I T} (h : P = Q)
    {U : (X ⊗ T).left.Opens} (hU : U ≤ offGraphs P.x) :
    P.cls.pullbackOpen (𝟙 _) hU = Q.cls.pullbackOpen (𝟙 _) (h ▸ hU) := by
  subst h
  rfl

end General

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} {I : Type u} [Finite I]
  {R : Type u} [CommRing R] [Algebra k R] {N : ℕ} {g : Fin N → R}

/-- The map of spectra of a localisation at an element. -/
abbrev awayMap (r : R) :
    (Spec (.of (Localization.Away r))).asOver (Spec (.of k)) ⟶ (Spec (.of R)).asOver (Spec (.of k)) :=
  algHomEquivSpec (IsScalarTower.toAlgHom k R (Localization.Away r))

/-- Elements spanning the unit ideal give an open cover by basic opens. -/
theorem isOpenFamily_awayMap (hg : Ideal.span (Set.range g) = ⊤) :
    IsOpenFamily fun i => awayMap (k := k) (g i) := by
  refine ⟨fun i => ?_, fun z => ?_⟩
  · rw [algHomEquivSpec_left]
    exact IsOpenImmersion.of_isLocalization (g i)
  · obtain ⟨i, hi⟩ : ∃ i, g i ∉ (show PrimeSpectrum R from z).asIdeal := by
      by_contra hne
      push Not at hne
      exact (show PrimeSpectrum R from z).isPrime.ne_top
        (top_unique (hg ▸ Ideal.span_le.2 (Set.range_subset_iff.2 hne)))
    exact ⟨i, (PrimeSpectrum.localization_away_comap_range (Localization.Away (g i)) (g i)).ge hi⟩

/-- The cover of `X × Spec R` by the basic opens of `Spec R`. -/
theorem isOpenFamily_whiskerLeft_awayMap (hg : Ideal.span (Set.range g) = ⊤) :
    IsOpenFamily fun i => X ◁ awayMap (k := k) (g i) :=
  (isOpenFamily_awayMap hg).of_isPullback fun i => isPullback_whiskerLeft_snd X (awayMap (g i))

/-- The overlap of two members of the cover. -/
theorem isPullback_awayMap (r r' : R) :
    IsPullback
      (algHomEquivSpec (Algebra.TensorProduct.includeLeft : Localization.Away r →ₐ[k]
        Localization.Away r ⊗[R] Localization.Away r'))
      (algHomEquivSpec (Algebra.TensorProduct.includeRight.restrictScalars k :
        Localization.Away r' →ₐ[k] Localization.Away r ⊗[R] Localization.Away r'))
      (awayMap r) (awayMap r') := by
  have h := isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_tensorProduct R (Localization.Away r) (Localization.Away r'))
  exact IsPullback.of_map (Over.forget _) (Over.OverMorphism.ext h.w) h

/-- The overlap of two members of the cover of `X × Spec R`. -/
theorem isPullback_whiskerLeft_awayMap (r r' : R) :
    IsPullback
      (X ◁ algHomEquivSpec (Algebra.TensorProduct.includeLeft : Localization.Away r →ₐ[k]
        Localization.Away r ⊗[R] Localization.Away r'))
      (X ◁ algHomEquivSpec (Algebra.TensorProduct.includeRight.restrictScalars k :
        Localization.Away r' →ₐ[k] Localization.Away r ⊗[R] Localization.Away r'))
      (X ◁ awayMap r) (X ◁ awayMap r') := by
  have h := isPullback_awayMap (k := k) r r'
  refine IsPullback.of_bot ?_ ?_ (isPullback_whiskerLeft_snd X (awayMap r'))
  · rw [whiskerLeft_snd, whiskerLeft_snd]
    exact (isPullback_whiskerLeft_snd X _).paste_vert h
  · rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp, h.w]

variable [IsSeparated X.hom] {G : Over (Spec (CommRingCat.of k))} [GrpObj G] [IsAffine G.left]

/-- **Points over `Spec R` are determined on a cover by basic opens.** -/
theorem Point.ext_of_span (hg : Ideal.span (Set.range g) = ⊤)
    {a b : Point X G I ((Spec (.of R)).asOver (Spec (.of k)))}
    (hU : IsFlatlyDense (offGraphs a.x))
    (h : ∀ i, a.map (awayMap (g i)) = b.map (awayMap (g i))) : a = b := by
  obtain ⟨x, c⟩ := a
  obtain ⟨y, d⟩ := b
  obtain rfl : x = y := (isOpenFamily_awayMap hg).hom_ext fun i => congrArg Point.x (h i)
  refine congrArg (Point.mk x) (BeilinsonDrinfeldGrassmannian.eq_of_pullbackOpen_openFamily hU
    (isOpenFamily_whiskerLeft_awayMap hg) fun i => ?_)
  have e := Point.cls_eq_of_eq (h i) (offGraphs_comp_eq (awayMap (g i)) x).ge
  exact ((BeilinsonDrinfeldGrassmannian.pullbackOpen_comp c (Category.id_comp _) _ _ le_rfl).symm.trans
    e).trans (BeilinsonDrinfeldGrassmannian.pullbackOpen_comp d (Category.id_comp _) _ _ le_rfl)

variable [Flat G.hom] [LocallyOfFinitePresentation G.hom]

/-- **Points over the members of a cover by basic opens glue.** -/
theorem Point.exists_glue (hg : Ideal.span (Set.range g) = ⊤)
    (hU : ∀ x : (Spec (.of R)).asOver (Spec (.of k)) ⟶ power X I, IsFlatlyDense (offGraphs x))
    (a : ∀ i, Point X G I ((Spec (.of (Localization.Away (g i)))).asOver (Spec (.of k))))
    (h : ∀ (i j : Fin N) (B : Type u) [CommRing B] [Algebra k B]
      (f : Localization.Away (g i) →ₐ[k] B) (f' : Localization.Away (g j) →ₐ[k] B),
      f.comp (IsScalarTower.toAlgHom k R (Localization.Away (g i))) =
        f'.comp (IsScalarTower.toAlgHom k R (Localization.Away (g j))) →
      (a i).map (algHomEquivSpec f) = (a j).map (algHomEquivSpec f')) :
    ∃ p : Point X G I ((Spec (.of R)).asOver (Spec (.of k))),
      ∀ i, p.map (awayMap (g i)) = a i := by
  let f₁ : ∀ i j, Localization.Away (g i) →ₐ[k]
      Localization.Away (g i) ⊗[R] Localization.Away (g j) := fun i j =>
    Algebra.TensorProduct.includeLeft
  let f₂ : ∀ i j, Localization.Away (g j) →ₐ[k]
      Localization.Away (g i) ⊗[R] Localization.Away (g j) := fun i j =>
    Algebra.TensorProduct.includeRight.restrictScalars k
  have hf := fun i j => h i j _ (f₁ i j) (f₂ i j) (AlgHom.ext fun r => by
    show algebraMap R (Localization.Away (g i)) r ⊗ₜ[R] (1 : Localization.Away (g j)) =
      (1 : Localization.Away (g i)) ⊗ₜ[R] algebraMap R (Localization.Away (g j)) r
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul])
  obtain ⟨x, hx⟩ := (isOpenFamily_awayMap (k := k) hg).exists_desc_overlaps (fun i => (a i).x)
    fun i j T p q _ hpq => by
      obtain ⟨t, rfl, rfl⟩ : ∃ t, t ≫ algHomEquivSpec (f₁ i j) = p ∧
          t ≫ algHomEquivSpec (f₂ i j) = q :=
        ⟨_, (isPullback_awayMap (g i) (g j)).lift_fst _ _ hpq,
          (isPullback_awayMap (g i) (g j)).lift_snd _ _ hpq⟩
      rw [Category.assoc, Category.assoc]
      exact congrArg (t ≫ ·) (congrArg Point.x (hf i j))
  have hle : ∀ i, (X ◁ awayMap (k := k) (g i)).left ⁻¹ᵁ offGraphs x ≤ offGraphs (a i).x :=
    fun i => by
    rw [← hx i]
    exact (offGraphs_comp_eq _ x).ge
  obtain ⟨d, hd⟩ := BeilinsonDrinfeldGrassmannian.exists_pullbackOpen_openFamily (hU x)
    (isOpenFamily_whiskerLeft_awayMap hg)
    (fun i j => isPullback_whiskerLeft_awayMap (g i) (g j))
    (fun i => (a i).cls.pullbackOpen (𝟙 _) (hle i)) fun i j => by
      refine Eq.trans ?_ ((Point.cls_eq_of_eq (hf i j) ?_).trans ?_)
      · refine (BeilinsonDrinfeldGrassmannian.pullbackOpen_comp _ (Category.comp_id _) _ _ ?_).trans
          (BeilinsonDrinfeldGrassmannian.pullbackOpen_comp _ (Category.id_comp _) _ _ _).symm
        exact (X ◁ algHomEquivSpec (f₁ i j)).left.preimage_mono (hle i)
      · refine le_trans ((X ◁ algHomEquivSpec (f₁ i j)).left.preimage_mono (hle i)) ?_
        exact (offGraphs_comp_eq _ _).ge
      · exact (BeilinsonDrinfeldGrassmannian.pullbackOpen_comp _ (Category.id_comp _) _ _
          ((BeilinsonDrinfeldGrassmannian.preimage_le_of_comp_eq
            (isPullback_whiskerLeft_awayMap (g i) (g j)).w (offGraphs x)).trans
              ((X ◁ algHomEquivSpec (f₂ i j)).left.preimage_mono (hle j)))).trans
          (BeilinsonDrinfeldGrassmannian.pullbackOpen_comp _ (Category.comp_id _) _ _ _).symm
  refine ⟨⟨x, d⟩, fun i => Point.ext_of_pullbackOpen (hx i) ?_⟩
  have hi : offGraphs (a i).x ≤ (X ◁ awayMap (k := k) (g i)).left ⁻¹ᵁ offGraphs x := by
    rw [← hx i]
    exact offGraphs_comp_le _ x
  refine (BeilinsonDrinfeldGrassmannian.pullbackOpen_comp d (Category.id_comp _) _ _ hi).trans ?_
  have e := congrArg (fun t => TrivialisedTorsor.Class.pullbackOpen t (𝟙 _) hi) (hd i)
  refine ((BeilinsonDrinfeldGrassmannian.pullbackOpen_comp d (Category.id_comp _) _ _ _).symm.trans
    e).trans ?_
  exact (BeilinsonDrinfeldGrassmannian.pullbackOpen_comp _ (Category.id_comp _) _ _ le_rfl).trans
    (TrivialisedTorsor.Class.pullbackOpen_id _ le_rfl)

section Chart

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {R : Type u} [CommRing R] [Algebra k R] {g : Fin N → R} {𝒲 : ChartFamily X}

/-- **Where charts exist locally, the complement of the graphs is flatly dense.** -/
theorem isFlatlyDense_offGraphs (hg : Ideal.span (Set.range g) = ⊤)
    (x : (Spec (.of R)).asOver (Spec (.of k)) ⟶ power X I)
    (hC : ∀ j, Nonempty (Chart 𝒲 (awayMap (g j) ≫ x))) : IsFlatlyDense (offGraphs x) := by
  let C := fun j => Classical.choice (hC j)
  let m : ∀ j, (Spec (.of (C j).S)).asOver (Spec (.of k)) ⟶
      X ⊗ (Spec (.of R)).asOver (Spec (.of k)) := fun j =>
    chartMap (Localization.Away (g j)) (𝒲.w (C j).h) (C j).a ≫ X ◁ awayMap (g j)
  have hW := isOpenFamily_whiskerLeft_awayMap (X := X) hg
  let c : ∀ j, Spec (CommRingCat.of (C j).S) ⟶ (X ⊗ (Spec (.of R)).asOver (Spec (.of k))).left :=
    fun j => (m j).left
  have : ∀ j, IsOpenImmersion (c j) := fun j => by
    have := (C j).isPointChart.isOpenImmersion
    have := hW.isOpenImmersion j
    show IsOpenImmersion (m j).left
    rw [Over.comp_left]
    infer_instance
  refine BeilinsonDrinfeldGrassmannian.isFlatlyDense_of_cover c (fun j => (C j).eqn)
    (fun j a b hab => sub_eq_zero.1 ((C j).isBandDivisor.regular_pow 1 (a - b) ?_))
    (fun j z hz => ?_) fun y => ?_
  · rw [pow_one, mul_sub, sub_eq_zero]
    exact hab
  · exact offGraphs_comp_le (awayMap (g j)) x
      (((C j).isPointChart.mem_offGraphs_iff (C j).isGraphChart_coordinate
        (fun _ => (C j).mem_sections) z).2 hz)
  · obtain ⟨j, y', rfl⟩ := hW.covers y
    obtain ⟨z, rfl⟩ | hy := (C j).isPointChart.mem_range_or_mem_offGraphs y'
    · exact Or.inr ⟨j, z, rfl⟩
    · exact Or.inl (offGraphs_comp_le (awayMap (g j)) x hy)

end Chart

end AlgebraicGeometry.BeilinsonDrinfeld
