import Canon.AlgebraicGeometry.Morphisms.Smooth
import Canon.ClassicalLanglands.DModule.Dimension
import Canon.Lemmas.AlgebraicGeometry.RepresentableLocal.AffineSpaceSmooth
import Canon.Lemmas.AlgebraicGeometry.SmoothGeometricallyReduced
import Canon.Lemmas.DerivedGeometry.AffineDerivationOperator
import Canon.Lemmas.RingTheory.AffineDimension.BaseChange
import Canon.Lemmas.RingTheory.DimensionOfTangent
import Canon.Lemmas.RingTheory.InseparableDifferentials
import Canon.Lemmas.RingTheory.JacobianCriterion
import Canon.Lemmas.RingTheory.RegularLocal.SmoothOfRegular
import Canon.Lemmas.Topology.KrullDimensionCover
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
import Mathlib.RingTheory.RingHom.Smooth

/-!
# Tests for the parts of a scheme of a given dimension

A point lies in the part of dimension `r` exactly when near it the scheme is the zero locus of `c`
equations in affine space of dimension `r + c` whose derivatives are independent at the point. The
parts are disjoint and their union is the smooth locus. Near a point of the part of dimension `r`
the differentials are free of rank `r` and the fibres have dimension `r`. For a smooth scheme over a
field this part is the union of the connected components of Krull dimension `r`.

The examples are affine space, the disjoint union of a point and a line, the family of hyperbolas
`x y = t` with its node, the curve `y ^ 2 = x ^ p - a` in characteristic `p`, and schemes without
any part, such as truncated polynomials and inseparable extensions of a field.
-/

namespace ClassicalLanglands.DimensionTests

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory DerivedGeometry DifferentialOperatorSheafTests
  TopologicalSpace

section General

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}

/-- A point lies in the part of dimension `n` exactly when near it the scheme is standard smooth of
relative dimension `n` over the base. -/
theorem mem_dimensionLocus_iff {n : ℕ} {x : X.left} : x ∈ dimensionLocus X n ↔
    ∃ (V : (Spec (CommRingCat.of k)).Opens) (U : X.left.Opens) (e : U ≤ X.hom ⁻¹ᵁ V),
      IsAffineOpen V ∧ IsAffineOpen U ∧ x ∈ U ∧
        (X.hom.appLE V U e).hom.IsStandardSmoothOfRelativeDimension n := by
  refine ⟨fun h => ?_, fun ⟨V, U, e, hV, hU, hx, h⟩ => ?_⟩
  · obtain ⟨(W : X.left.Opens), hW', hxW⟩ := Opens.mem_sSup.1 h
    have hW : SmoothOfRelativeDimension n (W.ι ≫ X.hom) := hW'
    obtain ⟨V, hV, U, hU, hxU, e, hn⟩ :=
      hW.exists_isStandardSmoothOfRelativeDimension ⟨x, hxW⟩
    have e' : W.ι ''ᵁ U ≤ X.hom ⁻¹ᵁ V := by
      rintro _ ⟨y, hy, rfl⟩
      exact e hy
    refine ⟨V, W.ι ''ᵁ U, e', hV, hU.image_of_isOpenImmersion W.ι, ⟨_, hxU, rfl⟩, ?_⟩
    rw [← Scheme.Hom.appLE_comp_appLE W.ι X.hom V (W.ι ''ᵁ U) U e'
      (W.ι.preimage_image_eq U).ge, Scheme.Opens.ι_appLE] at hn
    exact (congrArg CommRingCat.Hom.hom ((congrArg _ (X.left.presheaf.map_id _)).trans
      (Category.comp_id _))) ▸ hn
  · refine Opens.mem_sSup.2 ⟨U, ⟨fun y => ⟨V, hV, ⊤, ?_, trivial, fun z _ => e z.2, ?_⟩⟩, hx⟩
    · have : IsAffine U.toScheme := hU
      exact isAffineOpen_top _
    · have hU : U.ι ''ᵁ ⊤ = U := U.ι.image_top_eq_opensRange.trans U.opensRange_ι
      have h' : ∀ (W : X.left.Opens) (hW : W = U),
          (X.hom.appLE V W (hW.le.trans e)).hom.IsStandardSmoothOfRelativeDimension n := by
        rintro _ rfl
        exact h
      rw [← Scheme.Hom.appLE_comp_appLE U.ι X.hom V (U.ι ''ᵁ ⊤) ⊤ (hU.le.trans e)
        (U.ι.preimage_image_eq ⊤).ge, Scheme.Opens.ι_appLE]
      exact (congrArg CommRingCat.Hom.hom ((congrArg _ (X.left.presheaf.map_id _)).trans
        (Category.comp_id _))).symm ▸ h' _ hU

/-- The part of dimension `n` consists of the points at which the structure morphism is smooth of
relative dimension `n`. -/
theorem mem_dimensionLocus_iff_smoothOfRelativeDimensionAt {n : ℕ} {x : X.left} :
    x ∈ dimensionLocus X n ↔ X.hom.SmoothOfRelativeDimensionAt n x :=
  Opens.mem_sSup.trans ⟨fun ⟨U, hU, hx⟩ => ⟨U, hx, hU⟩, fun ⟨U, hx, hU⟩ => ⟨U, hU, hx⟩⟩

/-- **Any base.** The points at which a morphism to any scheme is smooth of relative dimension `n`
are, over each affine open of the target, those of the part of dimension `n`. -/
theorem smoothOfRelativeDimensionAt_iff_mem_dimensionLocus {X S : Scheme.{u}} (f : X ⟶ S) {n : ℕ}
    {R : Type u} [CommRing R] (i : Spec (CommRingCat.of R) ⟶ S) [IsOpenImmersion i]
    (x : ↥(Limits.pullback f i)) :
    f.SmoothOfRelativeDimensionAt n (Limits.pullback.fst f i x) ↔
      x ∈ dimensionLocus (Over.mk (Limits.pullback.snd f i)) n := by
  rw [mem_dimensionLocus_iff_smoothOfRelativeDimensionAt]
  refine ⟨fun ⟨U, hU, h⟩ => ⟨Limits.pullback.fst f i ⁻¹ᵁ U, hU, ?_⟩, fun ⟨W, hW, h⟩ =>
    ⟨(W.ι ≫ Limits.pullback.fst f i).opensRange, ⟨⟨x, hW⟩, rfl⟩, ?_⟩⟩
  · have h0 : SmoothOfRelativeDimension n
        (((Limits.pullback.fst f i ⁻¹ᵁ U).ι ≫ Limits.pullback.snd f i) ≫ i) := by
      rw [Category.assoc, ← Limits.pullback.condition, ← Category.assoc, ← morphismRestrict_ι,
        Category.assoc]
      simpa using smoothOfRelativeDimension_comp (n := 0) (m := n)
        (Limits.pullback.fst f i ∣_ U) (U.ι ≫ f)
    have := smoothOfRelativeDimension_isStableUnderBaseChange (n := n)
    have h1 := IsPullback.of_horiz_isIso
      ⟨(Category.id_comp ((Limits.pullback.fst f i ⁻¹ᵁ U).ι ≫ Limits.pullback.snd f i)).trans
        (Category.comp_id _).symm⟩
    simpa using MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension n)
      (h1.paste_vert (IsKernelPair.id_of_mono i)) h0
  · have e : (W.ι ≫ Limits.pullback.fst f i).opensRange.ι ≫ f =
        (W.ι ≫ Limits.pullback.fst f i).isoOpensRange.inv ≫
          (W.ι ≫ Limits.pullback.snd f i) ≫ i := by
      rw [Category.assoc, ← Limits.pullback.condition, Iso.eq_inv_comp]
      simp
    have : SmoothOfRelativeDimension n (W.ι ≫ Limits.pullback.snd f i) := h
    rw [e]
    simpa using smoothOfRelativeDimension_comp (n := 0) (m := n + 0)
      (W.ι ≫ Limits.pullback.fst f i).isoOpensRange.inv ((W.ι ≫ Limits.pullback.snd f i) ≫ i)

/-- The part of dimension `n` is everything exactly when the scheme is smooth of relative dimension
`n`. -/
theorem dimensionLocus_eq_top_iff {n : ℕ} :
    dimensionLocus X n = ⊤ ↔ SmoothOfRelativeDimension n X.hom := by
  refine ⟨fun h => ⟨fun x => ?_⟩, fun _ => eq_top_iff.2 (le_sSup ?_)⟩
  · obtain ⟨V, U, e, hV, hU, hx, hn⟩ := mem_dimensionLocus_iff.1 (h.ge (Opens.mem_top x))
    exact ⟨V, hV, U, hU, hx, e, hn⟩
  · simpa using smoothOfRelativeDimension_comp (n := 0) (m := n) (⊤ : X.left.Opens).ι X.hom

/-- A scheme smooth of relative dimension `n` is its part of dimension `n`. -/
theorem dimensionLocus_eq_top (n : ℕ) [SmoothOfRelativeDimension n X.hom] :
    dimensionLocus X n = ⊤ :=
  dimensionLocus_eq_top_iff.2 inferInstance

/-- The part of dimension `n` contains every open subscheme smooth of relative dimension `n`. -/
theorem opensRange_le_dimensionLocus (n : ℕ) {Y : Scheme.{u}} (j : Y ⟶ X.left)
    [IsOpenImmersion j] [SmoothOfRelativeDimension n (j ≫ X.hom)] :
    j.opensRange ≤ dimensionLocus X n := by
  refine le_sSup (show SmoothOfRelativeDimension n (j.opensRange.ι ≫ X.hom) from ?_)
  have e : j.opensRange.ι ≫ X.hom = j.isoOpensRange.inv ≫ j ≫ X.hom := by
    rw [Scheme.Hom.isoOpensRange_inv_comp_assoc]
  rw [e]
  simpa using smoothOfRelativeDimension_comp (n := 0) (m := n) j.isoOpensRange.inv (j ≫ X.hom)

/-- So a non-empty open subscheme smooth of relative dimension `n` makes that part non-empty. -/
theorem ne_bot_of_openImmersion (n : ℕ) {Y : Scheme.{u}} [Nonempty Y] (j : Y ⟶ X.left)
    [IsOpenImmersion j] [SmoothOfRelativeDimension n (j ≫ X.hom)] : dimensionLocus X n ≠ ⊥ :=
  fun h => (h ▸ opensRange_le_dimensionLocus n j ⟨Classical.arbitrary Y, rfl⟩ :
    j (Classical.arbitrary Y) ∈ (⊥ : X.left.Opens))

/-- The part of dimension `n` is smooth. -/
theorem smooth_dimensionLocus {n : ℕ} {x : X.left} (hx : x ∈ dimensionLocus X n) :
    ∃ U : X.left.Opens, x ∈ U ∧ Smooth (U.ι ≫ X.hom) := by
  obtain ⟨U, hU, hxU⟩ := Opens.mem_sSup.1 hx
  exact ⟨U, hxU, @SmoothOfRelativeDimension.smooth n _ _ _ hU⟩

/-- The parts of dimension `n` are local: along an open immersion they correspond. -/
theorem mem_dimensionLocus_openImmersion_iff {Y : Over (Spec (CommRingCat.of k))} (j : Y ⟶ X)
    [IsOpenImmersion j.left] {n : ℕ} {y : Y.left} :
    j.left y ∈ dimensionLocus X n ↔ y ∈ dimensionLocus Y n := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨(U : X.left.Opens), hU, hxU⟩ := Opens.mem_sSup.1 h
    have : SmoothOfRelativeDimension n (U.ι ≫ X.hom) := hU
    refine Opens.mem_sSup.2 ⟨j.left ⁻¹ᵁ U, ?_, hxU⟩
    change SmoothOfRelativeDimension n ((j.left ⁻¹ᵁ U).ι ≫ Y.hom)
    rw [← Over.w j, ← Category.assoc, ← morphismRestrict_ι, Category.assoc]
    simpa using smoothOfRelativeDimension_comp (n := 0) (m := n) (j.left ∣_ U) (U.ι ≫ X.hom)
  · obtain ⟨(U : Y.left.Opens), hU, hxU⟩ := Opens.mem_sSup.1 h
    have : SmoothOfRelativeDimension n ((U.ι ≫ j.left) ≫ X.hom) := by
      rw [Category.assoc, Over.w]
      exact hU
    exact opensRange_le_dimensionLocus n (U.ι ≫ j.left) ⟨⟨y, hxU⟩, rfl⟩

/-- A basic open of an affine scheme over `k` lies over `k`. -/
theorem specOver_away (A : Type u) [CommRing A] [Algebra k A] (f : A) :
    Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away f))) ≫ (specOver k A).hom =
      Spec.map (CommRingCat.ofHom (algebraMap k (Localization.Away f))) :=
  (Spec.map_comp _ _).symm.trans (by
    rw [← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq])

/-- A point of an affine scheme lies in the part of dimension `n` exactly when the algebra is
standard smooth of relative dimension `n` on a basic open around it. -/
theorem mem_dimensionLocus_specOver_iff (A : Type u) [CommRing A] [Algebra k A] {n : ℕ}
    {x : PrimeSpectrum A} : x ∈ dimensionLocus (specOver k A) n ↔
      ∃ f ∉ x.asIdeal, Algebra.IsStandardSmoothOfRelativeDimension n k (Localization.Away f) := by
  refine ⟨fun hx => ?_, fun ⟨f, hf, h⟩ => ?_⟩
  · obtain ⟨(W : (specOver k A).left.Opens), hW', hxW⟩ := Opens.mem_sSup.1 hx
    have hW : SmoothOfRelativeDimension n (W.ι ≫ (specOver k A).hom) := hW'
    obtain ⟨_, ⟨_, ⟨h, rfl⟩, rfl⟩, hxh, hle⟩ :=
      PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hxW W.2
    let j : Spec (.of (Localization.Away h)) ⟶ (specOver k A).left :=
      Spec.map (CommRingCat.ofHom (algebraMap A _))
    have : IsOpenImmersion j := inferInstance
    have hj : Set.range j ⊆ Set.range W.ι := by
      rw [Scheme.Opens.range_ι]
      exact (PrimeSpectrum.localization_away_comap_range (Localization.Away h) h).le.trans hle
    have hsm : SmoothOfRelativeDimension n (j ≫ (specOver k A).hom) := by
      rw [← IsOpenImmersion.lift_fac W.ι j hj, Category.assoc]
      simpa using smoothOfRelativeDimension_comp (n := 0) (m := n) (IsOpenImmersion.lift W.ι j hj)
        (W.ι ≫ (specOver k A).hom)
    rw [specOver_away, HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension n)] at hsm
    obtain ⟨s, hs, hst⟩ := hsm
    have hp : (x.asIdeal.map (algebraMap A (Localization.Away h))).IsPrime := by
      apply IsLocalization.isPrime_of_isPrime_disjoint (.powers h) _ _ inferInstance
      rwa [Ideal.disjoint_powers_iff_notMem_of_isPrime]
    obtain ⟨t, hts, ht⟩ : ∃ t ∈ s, t ∉ x.asIdeal.map (algebraMap A (Localization.Away h)) := by
      by_contra! hc
      exact hp.ne_top (top_le_iff.1 (hs ▸ Ideal.span_le.2 hc))
    have : IsLocalization.Away (h * (IsLocalization.Away.sec h t).1) (Localization.Away t) :=
      .mul_of_associated _ _ t <| IsLocalization.Away.associated_sec_fst h t
    let e : Localization.Away (h * (IsLocalization.Away.sec h t).1) ≃ₐ[A] Localization.Away t :=
      Localization.algEquiv _ _
    refine ⟨h * (IsLocalization.Away.sec h t).1, Ideal.IsPrime.mul_notMem inferInstance hxh
      fun hmem => ht ?_, ?_⟩
    · rw [Ideal.mem_iff_of_associated (IsLocalization.Away.associated_sec_fst h t).symm]
      exact Ideal.mem_map_of_mem _ hmem
    · have hst := hst t hts
      rw [CommRingCat.hom_ofHom, ← IsScalarTower.algebraMap_eq,
        RingHom.isStandardSmoothOfRelativeDimension_algebraMap] at hst
      exact .of_algEquiv n (e.restrictScalars k).symm
  · let j : Spec (.of (Localization.Away f)) ⟶ (specOver k A).left :=
      Spec.map (CommRingCat.ofHom (algebraMap A _))
    have : IsOpenImmersion j := inferInstance
    have hsm : SmoothOfRelativeDimension n (j ≫ (specOver k A).hom) := by
      rw [specOver_away, HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension n)]
      exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
        ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap _).2 h)
    refine opensRange_le_dimensionLocus n j (?_ : x ∈ Set.range j)
    exact (PrimeSpectrum.localization_away_comap_range (Localization.Away f) f).ge hf

variable (X) in
/-- Every point lies in an affine chart. -/
theorem exists_chart (x : X.left) : ∃ (A : Type u) (_ : CommRing A) (_ : Algebra k A)
    (j : specOver k A ⟶ X) (y : PrimeSpectrum A), IsOpenImmersion j.left ∧ j.left y = x := by
  obtain ⟨_, ⟨T, hT, rfl⟩, hxT, -⟩ :=
    X.left.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  let φ : CommRingCat.of k ⟶ Γ(X.left, T) := Spec.preimage (hT.fromSpec ≫ X.hom)
  let _ : Algebra k Γ(X.left, T) := φ.hom.toAlgebra
  obtain ⟨y, hy⟩ : x ∈ Set.range hT.fromSpec := hT.range_fromSpec.ge hxT
  exact ⟨Γ(X.left, T), inferInstance, inferInstance,
    Over.homMk hT.fromSpec (Spec.map_preimage _).symm, y, hT.isOpenImmersion_fromSpec, hy⟩

/-- A point lies in the part of dimension `n` exactly when it has an affine chart that is standard
smooth of relative dimension `n`. -/
theorem mem_dimensionLocus_iff_exists_chart {n : ℕ} {x : X.left} : x ∈ dimensionLocus X n ↔
    ∃ (A : Type u) (_ : CommRing A) (_ : Algebra k A) (j : specOver k A ⟶ X)
      (y : PrimeSpectrum A), IsOpenImmersion j.left ∧ j.left y = x ∧
        Algebra.IsStandardSmoothOfRelativeDimension n k A := by
  refine ⟨fun hx => ?_, fun ⟨A, _, _, j, y, _, hy, h⟩ => ?_⟩
  · obtain ⟨A, _, _, j, y, _, rfl⟩ := exists_chart X x
    obtain ⟨f, hf, h⟩ := (mem_dimensionLocus_specOver_iff A).1
      ((mem_dimensionLocus_openImmersion_iff j).1 hx)
    obtain ⟨z, hz⟩ := (PrimeSpectrum.localization_away_comap_range (Localization.Away f) f).ge hf
    let i : specOver k (Localization.Away f) ⟶ specOver k A :=
      Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap _ _))) (specOver_away A f)
    have : IsOpenImmersion i.left := inferInstanceAs (IsOpenImmersion (Spec.map _))
    refine ⟨_, _, _, i ≫ j, z, ?_, ?_, h⟩
    · rw [Over.comp_left]
      infer_instance
    · exact (Scheme.Hom.comp_apply i.left j.left z).trans (congrArg j.left hz)
  · have : SmoothOfRelativeDimension n (specOver k A).hom := by
      change SmoothOfRelativeDimension n (Spec.map _)
      rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension n)]
      exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
        ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap _).2 h)
    exact hy ▸ (mem_dimensionLocus_openImmersion_iff j).2
      ((dimensionLocus_eq_top n).ge (Opens.mem_top y))

/-- The parts of different dimensions are disjoint. -/
theorem dimensionLocus_inf_eq_bot {n m : ℕ} (h : n ≠ m) :
    dimensionLocus X n ⊓ dimensionLocus X m = ⊥ := by
  refine eq_bot_iff.2 fun x ⟨hn, hm⟩ => h ?_
  obtain ⟨A, _, _, j, y, _, rfl⟩ := exists_chart X x
  obtain ⟨f, hf, hfn⟩ := (mem_dimensionLocus_specOver_iff A).1
    ((mem_dimensionLocus_openImmersion_iff j).1 hn)
  obtain ⟨g, hg, hgm⟩ := (mem_dimensionLocus_specOver_iff A).1
    ((mem_dimensionLocus_openImmersion_iff j).1 hm)
  let B := Localization.Away (algebraMap A (Localization.Away f) g)
  let C := Localization.Away (algebraMap A (Localization.Away g) f)
  have : IsLocalization.Away (f * g) B := .mul' (Localization.Away f) B f g
  have : IsLocalization.Away (f * g) C := .mul (Localization.Away g) C g f
  have : Algebra.IsStandardSmoothOfRelativeDimension 0 (Localization.Away f) B :=
    .localization_away (algebraMap A (Localization.Away f) g)
  have : Algebra.IsStandardSmoothOfRelativeDimension 0 (Localization.Away g) C :=
    .localization_away (algebraMap A (Localization.Away g) f)
  have : Algebra.IsStandardSmoothOfRelativeDimension (0 + n) k B :=
    .trans _ _ k (Localization.Away f) B
  have : Algebra.IsStandardSmoothOfRelativeDimension (0 + m) k C :=
    .trans _ _ k (Localization.Away g) C
  have : Algebra.IsStandardSmoothOfRelativeDimension (0 + m) k B := .of_algEquiv (S := C) _
    ((IsLocalization.algEquiv (.powers (f * g)) C B).restrictScalars k)
  have : Nontrivial B := by
    obtain ⟨z, -⟩ := (PrimeSpectrum.localization_away_comap_range B (f * g)).ge
      (Ideal.IsPrime.mul_notMem y.2 hf hg)
    exact z.nontrivial
  simpa using
    (Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential (R := k) (S := B)
      (0 + n)).symm.trans
    (Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential (R := k) (S := B)
      (0 + m))

/-- Near a point of the part of dimension `n` the differentials are free of rank `n`. -/
theorem exists_free_differentials {n : ℕ} {x : X.left} (hx : x ∈ dimensionLocus X n) :
    ∃ (A : Type u) (_ : CommRing A) (_ : Algebra k A) (j : specOver k A ⟶ X)
      (y : PrimeSpectrum A), IsOpenImmersion j.left ∧ j.left y = x ∧
        Module.Free A Ω[A⁄k] ∧ Module.rank A Ω[A⁄k] = n := by
  obtain ⟨A, _, _, j, y, hj, hy, h⟩ := mem_dimensionLocus_iff_exists_chart.1 hx
  have : Nontrivial A := ⟨0, 1, fun h0 => y.2.ne_top ((Ideal.eq_top_iff_one _).2 (h0 ▸ zero_mem _))⟩
  have := Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth n (R := k) (S := A)
  exact ⟨A, _, _, j, y, hj, hy, inferInstance,
    Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential n⟩

/-- Together the parts of all dimensions are the smooth locus. -/
theorem iSup_dimensionLocus_eq_smoothLocus [LocallyOfFinitePresentation X.hom] :
    ⨆ n, dimensionLocus X n = X.hom.smoothLocus := by
  refine le_antisymm (iSup_le fun n => sSup_le fun U hU x hx => ?_) fun x hx => ?_
  · have : SmoothOfRelativeDimension n (U.ι ≫ X.hom) := hU
    have : Smooth (U.ι ≫ X.hom) := SmoothOfRelativeDimension.smooth n _
    have h := (Scheme.Hom.preimage_smoothLocus_eq U.ι X.hom).trans (Scheme.Hom.smoothLocus_eq_top _)
    exact h.ge (show (⟨x, hx⟩ : U) ∈ ⊤ from trivial)
  · let W := X.hom.smoothLocus
    have : Smooth (W.ι ≫ X.hom) := Scheme.Hom.smoothLocus_eq_top_iff.1
      ((Scheme.Hom.preimage_smoothLocus_eq W.ι X.hom).symm.trans W.ι_preimage_self)
    obtain ⟨U, hU, V, hV, hxV, e, h⟩ := Smooth.exists_isStandardSmooth (W.ι ≫ X.hom) ⟨x, hx⟩
    let _ := ((W.ι ≫ X.hom).appLE U V e).hom.toAlgebra
    obtain ⟨ι, σ, _, _, ⟨P⟩⟩ := h
    have hP : ((W.ι ≫ X.hom).appLE U V e).hom.IsStandardSmoothOfRelativeDimension P.dimension :=
      ⟨ι, σ, ‹_›, ‹_›, P, rfl⟩
    let j : Over.mk (W.ι ≫ X.hom) ⟶ X := Over.homMk W.ι
    have : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion W.ι)
    exact Opens.mem_iSup.2 ⟨P.dimension, (mem_dimensionLocus_openImmersion_iff j (y := ⟨x, hx⟩)).2
      (mem_dimensionLocus_iff.2 ⟨U, V, e, hU, hV, hxV, hP⟩)⟩

/-- A smooth scheme is covered by its parts. -/
theorem iSup_dimensionLocus_eq_top [Smooth X.hom] : ⨆ n, dimensionLocus X n = ⊤ :=
  iSup_dimensionLocus_eq_smoothLocus.trans X.hom.smoothLocus_eq_top

/-- A scheme smooth of relative dimension `n` has no part of another dimension. -/
theorem dimensionLocus_eq_bot {n m : ℕ} [SmoothOfRelativeDimension n X.hom] (h : m ≠ n) :
    dimensionLocus X m = ⊥ := by
  simpa [dimensionLocus_eq_top n] using dimensionLocus_inf_eq_bot (X := X) h

section Equations

open MvPolynomial

/-- **Jacobian criterion.** A point of the zero locus of equations in affine space lies in the part
whose dimension is the number of variables less the number of equations exactly when the derivatives
of the equations are linearly independent there. -/
theorem mem_dimensionLocus_zeroLocus_iff {ι σ : Type} [Finite ι] [Finite σ]
    (g : σ → MvPolynomial ι k) {I : Ideal (MvPolynomial ι k)} (hI : Ideal.span (Set.range g) = I)
    {n : ℕ} (hn : Nat.card ι = n + Nat.card σ) (x : PrimeSpectrum (MvPolynomial ι k ⧸ I)) :
    x ∈ dimensionLocus (specOver k (MvPolynomial ι k ⧸ I)) n ↔
      LinearIndependent x.asIdeal.ResidueField fun (a : σ) (i : ι) =>
        algebraMap (MvPolynomial ι k ⧸ I) x.asIdeal.ResidueField
          (Ideal.Quotient.mk I (pderiv i (g a))) := by
  subst hI
  rw [mem_dimensionLocus_specOver_iff]
  exact ⟨fun ⟨_, hf, _⟩ =>
      JacobianCriterion.linearIndependent_of_isStandardSmooth g hn x.asIdeal hf,
    JacobianCriterion.exists_notMem_isStandardSmooth_of_linearIndependent g hn x.asIdeal⟩

/-- **The definition by equations.** A scheme is smooth of relative dimension `r` at a point exactly
when a neighbourhood of the point is the zero locus of `c` equations in affine space of dimension
`r + c` whose derivatives are linearly independent at the point. -/
theorem mem_dimensionLocus_iff_exists_equations {r : ℕ} {x : X.left} : x ∈ dimensionLocus X r ↔
    ∃ (c : ℕ) (g : Fin c → MvPolynomial (Fin (r + c)) k)
      (j : specOver k (MvPolynomial (Fin (r + c)) k ⧸ Ideal.span (Set.range g)) ⟶ X)
      (y : PrimeSpectrum (MvPolynomial (Fin (r + c)) k ⧸ Ideal.span (Set.range g))),
      IsOpenImmersion j.left ∧ j.left y = x ∧
        LinearIndependent y.asIdeal.ResidueField fun (a : Fin c) (i : Fin (r + c)) =>
          algebraMap (MvPolynomial (Fin (r + c)) k ⧸ Ideal.span (Set.range g))
            y.asIdeal.ResidueField (Ideal.Quotient.mk _ (pderiv i (g a))) := by
  refine ⟨fun hx => ?_, fun ⟨c, g, j, y, hj, hy, h⟩ => hy ▸
    (mem_dimensionLocus_openImmersion_iff j).2
      ((mem_dimensionLocus_zeroLocus_iff g rfl (by simp) y).2 h)⟩
  obtain ⟨A, _, _, j, y₀, _, hy₀, h⟩ := mem_dimensionLocus_iff_exists_chart.1 hx
  obtain ⟨ι, σ, _, _, P₀, hP⟩ := h.out
  have hcard : Nat.card ι = r + Nat.card σ := by
    have := P₀.card_relations_le_card_vars_of_isFinite
    rw [Algebra.Presentation.dimension] at hP
    omega
  let P := P₀.reindex (Finite.equivFinOfCardEq hcard).symm (Finite.equivFin σ).symm
  let g : Fin (Nat.card σ) → MvPolynomial (Fin (r + Nat.card σ)) k := P.relation
  let e : (MvPolynomial (Fin (r + Nat.card σ)) k ⧸ Ideal.span (Set.range g)) ≃ₐ[k] A :=
    (Ideal.quotientEquivAlgOfEq k P.span_range_relation_eq_ker).trans
      (P.quotientEquiv.restrictScalars k)
  let i : specOver k (MvPolynomial (Fin (r + Nat.card σ)) k ⧸ Ideal.span (Set.range g)) ⟶
      specOver k A :=
    Over.homMk (Spec.map e.symm.toRingEquiv.toCommRingCatIso.hom) ((Spec.map_comp _ _).symm.trans
      (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext e.symm.commutes))))
  have : IsIso i.left := inferInstanceAs (IsIso (Spec.map _))
  obtain ⟨y, hy⟩ : y₀ ∈ Set.range i.left := i.left.surjective y₀
  have hij : IsOpenImmersion (i ≫ j).left := by
    rw [Over.comp_left]
    infer_instance
  have hx' : (i ≫ j).left y = x :=
    (Scheme.Hom.comp_apply i.left j.left y).trans ((congrArg j.left hy).trans hy₀)
  exact ⟨_, g, i ≫ j, y, hij, hx', (mem_dimensionLocus_zeroLocus_iff g rfl (by simp) y).1
    ((mem_dimensionLocus_openImmersion_iff (i ≫ j)).1 (hx' ▸ hx))⟩

end Equations

end General

section Field

open scoped TensorProduct

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- The spectrum of a non-zero algebra that is standard smooth of relative dimension `n` over a
field has Krull dimension `n`. -/
theorem topologicalKrullDim_of_isStandardSmooth (A : Type u) [CommRing A] [Algebra k A]
    [Nontrivial A] (n : ℕ) [Algebra.IsStandardSmoothOfRelativeDimension n k A] :
    topologicalKrullDim (PrimeSpectrum A) = n := by
  have := Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth n (R := k) (S := A)
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
    ← Algebra.FiniteType.ringKrullDim_baseChange k (AlgebraicClosure k) A]
  exact Algebra.ringKrullDim_eq_of_isStandardSmoothOfRelativeDimension (AlgebraicClosure k) n

/-- For a smooth scheme over a field the part of dimension `n` is the union of the connected
components of Krull dimension `n`. -/
theorem mem_dimensionLocus_iff_topologicalKrullDim [Smooth X.hom] {n : ℕ} {x : X.left} :
    x ∈ dimensionLocus X n ↔ topologicalKrullDim (connectedComponent x) = n := by
  have key (m : ℕ) (hx : x ∈ dimensionLocus X m) :
      topologicalKrullDim (connectedComponent x) = m := by
    have hcl : IsClopen (dimensionLocus X m : Set X.left) := by
      refine ⟨⟨?_⟩, (dimensionLocus X m).2⟩
      have h : (dimensionLocus X m : Set X.left)ᶜ =
          (⨆ (i) (_ : i ≠ m), dimensionLocus X i : X.left.Opens) := by
        ext y
        simp only [Set.mem_compl_iff, SetLike.mem_coe, Opens.mem_iSup]
        refine ⟨fun hy => ?_, fun ⟨i, him, hi⟩ hy => (dimensionLocus_inf_eq_bot him).le ⟨hi, hy⟩⟩
        obtain ⟨i, hi⟩ := Opens.mem_iSup.1
          ((iSup_dimensionLocus_eq_top (X := X)).ge (Opens.mem_top y))
        exact ⟨i, fun him => hy (him ▸ hi), hi⟩
      exact h ▸ Opens.isOpen _
    have hsub := hcl.connectedComponent_subset hx
    refine le_antisymm ?_ ?_
    · choose A _ _ j z hj hz hA using fun y : dimensionLocus X m =>
        mem_dimensionLocus_iff_exists_chart.1 y.2
      refine topologicalKrullDim_le_of_subset_iUnion_range
        (fun y : dimensionLocus X m => ((j y).left : PrimeSpectrum (A y) → X.left))
        (fun y => (j y).left.isOpenEmbedding)
        (fun y hy => Set.mem_iUnion.2 ⟨⟨y, hsub hy⟩, z _, hz _⟩) fun y => ?_
      have : Nontrivial (A y) := (z y).nontrivial
      exact (topologicalKrullDim_subspace_le _ _).trans
        (topologicalKrullDim_of_isStandardSmooth (k := k) (A y) m).le
    · obtain ⟨A, _, _, j, y, _, rfl, hA⟩ := mem_dimensionLocus_iff_exists_chart.1 hx
      have := Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth m (R := k) (S := A)
      have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k _
      obtain ⟨o, ho, ⟨z, hz⟩, hle⟩ :=
        NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent
          (irreducibleComponent y) (irreducibleComponent_mem_irreducibleComponents _)
      obtain ⟨_, ⟨_, ⟨f, rfl⟩, rfl⟩, hzf, hfo⟩ :=
        PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hz ho
      let B := Localization.Away f
      have : Algebra.IsStandardSmoothOfRelativeDimension 0 A B := .localization_away f
      have : Algebra.IsStandardSmoothOfRelativeDimension (0 + m) k B := .trans _ _ k A B
      obtain ⟨w, -⟩ := (PrimeSpectrum.localization_away_comap_range B f).ge hzf
      have : Nontrivial B := w.nontrivial
      have hd := topologicalKrullDim_of_isStandardSmooth (k := k) B (0 + m)
      rw [zero_add] at hd
      have hmem (v : PrimeSpectrum B) :
          j.left (PrimeSpectrum.comap (algebraMap A B) v) ∈ connectedComponent (j.left y) :=
        (isIrreducible_irreducibleComponent.isConnected.isPreconnected.image _
          j.left.continuous.continuousOn).subset_connectedComponent
          ⟨y, mem_irreducibleComponent, rfl⟩
          ⟨_, hle (hfo ((PrimeSpectrum.localization_away_comap_range B f).le ⟨v, rfl⟩)), rfl⟩
      exact hd.ge.trans ((j.left.isOpenEmbedding.comp
        (PrimeSpectrum.localization_away_isOpenEmbedding
          B f)).isInducing.codRestrict hmem).topologicalKrullDim_le
  refine ⟨key n, fun h => ?_⟩
  obtain ⟨m, hm⟩ := Opens.mem_iSup.1 ((iSup_dimensionLocus_eq_top (X := X)).ge (Opens.mem_top x))
  obtain rfl : m = n := by exact_mod_cast (key m hm).symm.trans h
  exact hm

/-- Over a perfect field a point of an affine scheme of finite type lies in one of the parts exactly
when its local ring is regular. -/
theorem exists_mem_dimensionLocus_iff_isRegularLocalRing [PerfectField k] {A : Type u} [CommRing A]
    [Algebra k A] [Algebra.FiniteType k A] {x : PrimeSpectrum A} :
    (∃ n, x ∈ dimensionLocus (specOver k A) n) ↔
      IsRegularLocalRing (Localization.AtPrime x.asIdeal) := by
  have : Algebra.FinitePresentation k A := Algebra.FinitePresentation.of_finiteType.1 ‹_›
  refine ⟨fun ⟨n, hx⟩ => ?_, fun _ => ?_⟩
  · obtain ⟨f, hf, h⟩ := (mem_dimensionLocus_specOver_iff A).1 hx
    have := Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth n (R := k)
      (S := Localization.Away f)
    exact Algebra.isRegularLocalRing_of_mem_smoothLocus k x
      (Algebra.basicOpen_subset_smoothLocus_iff_smooth.2 inferInstance hf)
  · have : Algebra.IsSmoothAt k x.asIdeal := Algebra.mem_smoothLocus_of_isRegularLocalRing k x
    obtain ⟨f, hf, h⟩ := Algebra.IsSmoothAt.exists_notMem_isStandardSmooth k x.asIdeal
    obtain ⟨ι, σ, _, _, ⟨P⟩⟩ := h
    exact ⟨P.dimension, (mem_dimensionLocus_specOver_iff A).2
      ⟨f, hf, P.isStandardSmoothOfRelativeDimension rfl⟩⟩

end Field

/-- Near a point of the part of dimension `n` the fibres of the structure morphism have dimension
`n`. -/
theorem exists_ringKrullDim_fiber {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}
    {n : ℕ} {x : X.left} (hx : x ∈ dimensionLocus X n) :
    ∃ (A : Type u) (_ : CommRing A) (_ : Algebra k A) (j : specOver k A ⟶ X)
      (y : PrimeSpectrum A), IsOpenImmersion j.left ∧ j.left y = x ∧
        ∀ (q : Ideal k) [q.IsPrime], Nontrivial (q.Fiber A) → ringKrullDim (q.Fiber A) = n := by
  obtain ⟨A, _, _, j, y, hj, hy, h⟩ := mem_dimensionLocus_iff_exists_chart.1 hx
  refine ⟨A, _, _, j, y, hj, hy, fun q _ _ => ?_⟩
  rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  exact topologicalKrullDim_of_isStandardSmooth (k := q.ResidueField) (q.Fiber A) n

section Examples

instance (k : Type u) [CommRing k] :
    SmoothOfRelativeDimension 0 (Over.mk (𝟙 (Spec (CommRingCat.of k)))).hom :=
  inferInstanceAs (SmoothOfRelativeDimension 0 (𝟙 (Spec (CommRingCat.of k))))

/-- The base has dimension zero over itself, whatever its Krull dimension. -/
theorem dimensionLocus_point (k : Type u) [CommRing k] :
    dimensionLocus (Over.mk (𝟙 (Spec (CommRingCat.of k)))) 0 = ⊤ :=
  dimensionLocus_eq_top (X := Over.mk (𝟙 (Spec (CommRingCat.of k)))) 0

variable (k : Type u) [Field k]

instance smoothOfRelativeDimension_polynomial :
    SmoothOfRelativeDimension 1 (specOver k (MvPolynomial Unit k)).hom := by
  change SmoothOfRelativeDimension 1 (Spec.map _)
  rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1), CommRingCat.hom_ofHom]
  refine RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
    ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap _).2 ?_)
  simpa using Algebra.isStandardSmoothOfRelativeDimension_mvPolynomial k Unit

/-- A point has no part of positive dimension. -/
theorem dimensionLocus_point_succ (n : ℕ) :
    dimensionLocus (Over.mk (𝟙 (Spec (CommRingCat.of k)))) (n + 1) = ⊥ :=
  dimensionLocus_eq_bot (X := Over.mk (𝟙 (Spec (CommRingCat.of k)))) n.succ_ne_zero

/-- The affine line has dimension one. -/
theorem dimensionLocus_line : dimensionLocus (specOver k (MvPolynomial Unit k)) 1 = ⊤ :=
  dimensionLocus_eq_top 1

/-- The affine line has no part of dimension zero. -/
theorem dimensionLocus_line_zero : dimensionLocus (specOver k (MvPolynomial Unit k)) 0 = ⊥ :=
  dimensionLocus_eq_bot (n := 1) zero_ne_one

/-- Affine `n`-space has dimension `n` and no part of another dimension. -/
theorem dimensionLocus_affineSpace (n : ℕ) :
    dimensionLocus (specOver k (MvPolynomial (Fin n) k)) n = ⊤ ∧
      ∀ m ≠ n, dimensionLocus (specOver k (MvPolynomial (Fin n) k)) m = ⊥ := by
  have : SmoothOfRelativeDimension n (specOver k (MvPolynomial (Fin n) k)).hom := by
    change SmoothOfRelativeDimension n (Spec.map _)
    rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension n), CommRingCat.hom_ofHom]
    refine RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
      ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap _).2 ?_)
    simpa using Algebra.isStandardSmoothOfRelativeDimension_mvPolynomial k (Fin n)
  exact ⟨dimensionLocus_eq_top n, fun m hm => dimensionLocus_eq_bot (n := n) hm⟩

/-- Some scheme, the disjoint union of a point and a line, has a part of dimension zero that is
neither empty nor everything, and a part of dimension one that is not empty. -/
theorem exists_dimensionLocus_proper : ∃ X : Over (Spec (CommRingCat.of k)),
    dimensionLocus X 0 ≠ ⊥ ∧ dimensionLocus X 0 ≠ ⊤ ∧ dimensionLocus X 1 ≠ ⊥ := by
  let pointAndLine : Over (Spec (CommRingCat.of k)) := Over.mk (Limits.coprod.desc
    (𝟙 (Spec (CommRingCat.of k))) (specOver k (MvPolynomial Unit k)).hom)
  have h1 : dimensionLocus pointAndLine 1 ≠ ⊥ := by
    let j : (specOver k (MvPolynomial Unit k)).left ⟶ pointAndLine.left := Limits.coprod.inr
    have e : j ≫ pointAndLine.hom = (specOver k (MvPolynomial Unit k)).hom :=
      Limits.coprod.inr_desc _ _
    have : SmoothOfRelativeDimension 1 (j ≫ pointAndLine.hom) :=
      e ▸ smoothOfRelativeDimension_polynomial k
    have : Nonempty (specOver k (MvPolynomial Unit k)).left :=
      inferInstanceAs (Nonempty (PrimeSpectrum (MvPolynomial Unit k)))
    have : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion
      (Limits.coprod.inr : _ ⟶ Spec (CommRingCat.of k) ⨿ (specOver k (MvPolynomial Unit k)).left))
    exact ne_bot_of_openImmersion 1 j
  have h0 : dimensionLocus pointAndLine 0 ≠ ⊥ := by
    let j : Spec (CommRingCat.of k) ⟶ pointAndLine.left := Limits.coprod.inl
    have e : j ≫ pointAndLine.hom = 𝟙 (Spec (CommRingCat.of k)) :=
      Limits.coprod.inl_desc _ _
    have : SmoothOfRelativeDimension 0 (j ≫ pointAndLine.hom) := e ▸ inferInstance
    have : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion
      (Limits.coprod.inl : _ ⟶ Spec (CommRingCat.of k) ⨿ (specOver k (MvPolynomial Unit k)).left))
    exact ne_bot_of_openImmersion 0 j
  refine ⟨pointAndLine, h0, fun htop => h1 ?_, h1⟩
  simpa [htop] using dimensionLocus_inf_eq_bot (X := pointAndLine) (zero_ne_one' ℕ)

open Polynomial in
/-- The scheme of the truncated polynomials `k[x]/(x ^ m)` with `m ≥ 2`, which is not reduced, has
no part of any dimension. -/
theorem dimensionLocus_truncated {m : ℕ} (hm : 2 ≤ m) (n : ℕ) :
    dimensionLocus (specOver k (k[X] ⧸ Ideal.span {(X : k[X]) ^ m})) n = ⊥ := by
  let A := k[X] ⧸ Ideal.span {(X : k[X]) ^ m}
  let t : A := Ideal.Quotient.mk _ X
  have ht : t ^ m = 0 := (map_pow _ _ _).symm.trans
    (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _))
  have ht0 : t ≠ 0 := fun h => by
    have h1 := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 h)
    have h2 := X_pow_dvd_iff.1 h1 1 hm
    simp at h2
  refine sSup_eq_bot.2 fun U (hU : SmoothOfRelativeDimension n _) => ?_
  by_contra hne
  obtain ⟨x, hx⟩ := (Opens.ne_bot_iff_nonempty U).1 hne
  have hP (P : PrimeSpectrum A) (q : k[X]) :
      Ideal.Quotient.mk (Ideal.span {(X : k[X]) ^ m}) q ∈ P.asIdeal ↔ q.coeff 0 = 0 := by
    have h : Ideal.Quotient.mk (Ideal.span {(X : k[X]) ^ m}) q =
        Ideal.Quotient.mk _ q.divX * t + algebraMap k A (q.coeff 0) := by
      conv_lhs => rw [← q.divX_mul_X_add, map_add, map_mul]
      rfl
    have htP : t ∈ P.asIdeal := P.2.mem_of_pow_mem m (ht ▸ P.asIdeal.zero_mem)
    rw [h, Ideal.add_mem_iff_right _ (P.asIdeal.mul_mem_left _ htP)]
    refine ⟨fun h => not_not.1 fun hc => P.2.ne_top
      (Ideal.eq_top_of_isUnit_mem _ h ((Ne.isUnit hc).map _)), fun h => ?_⟩
    rw [h, map_zero]
    exact P.asIdeal.zero_mem
  have : Subsingleton (PrimeSpectrum A) := ⟨fun P Q => PrimeSpectrum.ext (Ideal.ext fun a => by
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [hP, hP])⟩
  have htop : U = ⊤ := eq_top_iff.2 fun y _ => (Subsingleton.elim (α := PrimeSpectrum A) x y) ▸ hx
  subst htop
  have : Smooth ((⊤ : (specOver k A).left.Opens).ι ≫ (specOver k A).hom) :=
    SmoothOfRelativeDimension.smooth n _
  have : IsReduced (⊤ : (specOver k A).left.Opens).toScheme :=
    isReduced_of_smooth (K := k) ((⊤ : (specOver k A).left.Opens).ι ≫ (specOver k A).hom)
  have : IsReduced (Spec (CommRingCat.of A)) :=
    isReduced_of_isOpenImmersion (Scheme.topIso (specOver k A).left).inv
  have : _root_.IsReduced A := (affine_isReduced_iff (CommRingCat.of A)).1 this
  exact ht0 (eq_zero_of_pow_eq_zero ht)

end Examples

section Hyperbolas

open MvPolynomial

variable {k : Type u} [CommRing k]

/-- The family of hyperbolas `x y = t` is smooth of relative dimension one away from the points
where `x` and `y` vanish both. -/
theorem mem_dimensionLocus_hyperbola_iff (t : k)
    (P : PrimeSpectrum (MvPolynomial (Fin 2) k ⧸ Ideal.span {X 0 * X 1 - C t})) :
    P ∈ dimensionLocus (specOver k (MvPolynomial (Fin 2) k ⧸ Ideal.span {X 0 * X 1 - C t})) 1 ↔
      ¬ (Ideal.Quotient.mk _ (X 0) ∈ P.asIdeal ∧ Ideal.Quotient.mk _ (X 1) ∈ P.asIdeal) := by
  rw [mem_dimensionLocus_zeroLocus_iff (fun _ : Unit => X 0 * X 1 - C t) (by simp) (by simp),
    linearIndependent_unique_iff, Ne, funext_iff, not_iff_not, Fin.forall_fin_two]
  simp [and_comm]

/-- If the base has a single point over which `t` vanishes, just one point of the family of
hyperbolas `x y = t` is not smooth: the node in that fibre. -/
theorem existsUnique_notMem_dimensionLocus_hyperbola (t : k) [ht : (Ideal.span {t}).IsMaximal] :
    ∃! P, P ∉ dimensionLocus
      (specOver k (MvPolynomial (Fin 2) k ⧸ Ideal.span {X 0 * X 1 - C t})) 1 := by
  let I : Ideal (MvPolynomial (Fin 2) k) := Ideal.span {X 0 * X 1 - C t}
  let ψ : MvPolynomial (Fin 2) k →+* k ⧸ Ideal.span {t} :=
    (Ideal.Quotient.mk (Ideal.span {t})).comp constantCoeff
  have hψ : ∀ a ∈ I, ψ a = 0 := fun a ha => by
    have : I ≤ RingHom.ker ψ := Ideal.span_le.2 (by simp [ψ, RingHom.mem_ker])
    exact this ha
  let φ : MvPolynomial (Fin 2) k ⧸ I →+* k ⧸ Ideal.span {t} := Ideal.Quotient.lift I ψ hψ
  have hφ : Function.Surjective φ := Ideal.Quotient.lift_surjective_of_surjective _ _
    (Ideal.Quotient.mk_surjective.comp fun c => ⟨C c, constantCoeff_C _ c⟩)
  have hmax : (RingHom.ker φ).IsMaximal := by
    let _ := Ideal.Quotient.field (Ideal.span {t})
    exact RingHom.ker_isMaximal_of_surjective φ hφ
  refine ⟨⟨RingHom.ker φ, hmax.isPrime⟩, ?_, fun Q hQ => PrimeSpectrum.ext
    (hmax.eq_of_le Q.2.ne_top fun a ha => ?_).symm⟩
  · exact fun h => (mem_dimensionLocus_hyperbola_iff t _).1 h
      ⟨(Ideal.Quotient.lift_mk I ψ hψ).trans (by simp [ψ]),
        (Ideal.Quotient.lift_mk I ψ hψ).trans (by simp [ψ])⟩
  · obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨hx, hy⟩ := not_not.1 ((mem_dimensionLocus_hyperbola_iff t Q).not.1 hQ)
    have hX (i : Fin 2) : Ideal.Quotient.mk I (X i) ∈ Q.asIdeal := by
      fin_cases i
      exacts [hx, hy]
    have h0 (p : MvPolynomial (Fin 2) k) :
        Ideal.Quotient.mk I p - Ideal.Quotient.mk I (C (constantCoeff p)) ∈ Q.asIdeal := by
      induction p using MvPolynomial.induction_on with
      | C c => simp
      | add p q hp hq =>
        convert! Q.asIdeal.add_mem hp hq using 1
        simp only [map_add]
        ring
      | mul_X p i _ => simpa using Q.asIdeal.mul_mem_left _ (hX i)
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 ha)
    have ht : Ideal.Quotient.mk I (C t) =
        Ideal.Quotient.mk I (X 0) * Ideal.Quotient.mk I (X 1) := by
      rw [← map_mul, eq_comm, Ideal.Quotient.mk_eq_mk_iff_sub_mem]
      exact Ideal.mem_span_singleton_self _
    refine (Submodule.sub_mem_iff_left _ ?_).1 (h0 p)
    rw [hs, C_mul, map_mul, ht]
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ hx)

/-- So over the integers the family `x y = 7` has one point that is not smooth. -/
theorem existsUnique_notMem_dimensionLocus_int : ∃! P, P ∉ dimensionLocus
    (specOver ℤ (MvPolynomial (Fin 2) ℤ ⧸ Ideal.span {X 0 * X 1 - C (7 : ℤ)})) 1 := by
  have : (Ideal.span {(7 : ℤ)}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible
    (Nat.prime_iff_prime_int.1 (by decide : Nat.Prime 7)).irreducible
  exact existsUnique_notMem_dimensionLocus_hyperbola 7

end Hyperbolas

open Polynomial in
/-- **Free differentials do not suffice.** If the derivative of `f ≠ 0` is zero, as it is for
`x ^ p` and `x ^ p - a` in characteristic `p`, the differentials of `k[x]/(f)` are free of rank one,
but its spectrum has no part of any dimension. -/
theorem dimensionLocus_of_derivative_eq_zero {k : Type u} [Field k] {f : k[X]} (hf : f ≠ 0)
    (hf' : derivative f = 0) :
    Nonempty (Ω[k[X] ⧸ Ideal.span {f}⁄k] ≃ₗ[k[X] ⧸ Ideal.span {f}] k[X] ⧸ Ideal.span {f}) ∧
      ∀ n, dimensionLocus (specOver k (k[X] ⧸ Ideal.span {f})) n = ⊥ := by
  obtain ⟨e⟩ := KaehlerDifferential.nonempty_equiv_of_derivative_eq_zero hf'
  refine ⟨⟨e⟩, fun n => eq_bot_iff.2 fun x hx => ?_⟩
  obtain ⟨g, hg, h⟩ := (mem_dimensionLocus_specOver_iff _).1 hx
  let A := k[X] ⧸ Ideal.span {f}
  let B := Localization.Away g
  obtain ⟨w, -⟩ := (PrimeSpectrum.localization_away_comap_range B g).ge hg
  have : Nontrivial B := w.nontrivial
  have : Module.Finite k A := (AdjoinRoot.powerBasis hf).finite
  have : IsArtinianRing A := isArtinian_of_tower k inferInstance
  have hn := topologicalKrullDim_of_isStandardSmooth (k := k) B n
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
    ringKrullDimZero_iff_ringKrullDim_eq_zero.1 inferInstance] at hn
  let b : Module.Basis Unit B Ω[B⁄k] := Module.Basis.ofIsLocalizedModule B (.powers g)
    (KaehlerDifferential.map k k A B) ((Module.Basis.singleton Unit A).map e.symm)
  have h1 := Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential
    (R := k) (S := B) n
  rw [rank_eq_card_basis b, ← Nat.cast_inj.1 hn] at h1
  simp at h1

open MvPolynomial in
/-- In odd characteristic `p` the curve `y ^ 2 = x ^ p - a` is smooth exactly where `y` does not
vanish. -/
theorem mem_dimensionLocus_curve_iff {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hp : p ≠ 2) (a : k)
    (P : PrimeSpectrum (MvPolynomial (Fin 2) k ⧸ Ideal.span {X 1 ^ 2 - (X 0 ^ p - C a)})) :
    P ∈ dimensionLocus
        (specOver k (MvPolynomial (Fin 2) k ⧸ Ideal.span {X 1 ^ 2 - (X 0 ^ p - C a)})) 1 ↔
      Ideal.Quotient.mk _ (X 1) ∉ P.asIdeal := by
  have h2 : (2 : k) ≠ 0 := fun h => hp (by
    have := (CharP.cast_eq_zero_iff k p 2).1 (by exact_mod_cast h)
    exact (Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 this)
  rw [mem_dimensionLocus_zeroLocus_iff (fun _ : Unit => X 1 ^ 2 - (X 0 ^ p - C a)) (by simp)
    (by simp), linearIndependent_unique_iff, Ne, funext_iff, not_iff_not, Fin.forall_fin_two]
  have hu : Ideal.Quotient.mk (Ideal.span {X 1 ^ 2 - (X 0 ^ p - C a)}) 2 ∉ P.asIdeal := fun h =>
    P.2.ne_top (Ideal.eq_top_of_isUnit_mem _ h ((h2.isUnit.map C).map (Ideal.Quotient.mk _)))
  simp [pderiv_X, hu]

end

end ClassicalLanglands.DimensionTests
