import Canon.Lemmas.AlgebraicGeometry.RationalPoints.Homogeneous
import Canon.Lemmas.ClassicalLanglands.DifferentialOperators.SmoothCoordinates
import Canon.Lemmas.ClassicalLanglands.IndScheme.OfExhaustion
import Canon.Lemmas.ClassicalLanglands.LocalFrame.ComponentDimension
import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.Exhausted
import Canon.Lemmas.Topology.KrullDimensionCover

/-
Smoothness and dimension of an orbit inside the scheme of its reduced closure.
-/

/-!
# Orbits in their reduced closures

Let the reduced closure of a set `s` of rational points of a functor be a scheme `Y`, with `s` the
points of an open `U`.  Automorphisms of the functor that preserve `s` act on `Y` and on `U`; if
they move any point of `s` to any other then `U` is smooth, in characteristic zero of relative
dimension its dimension when it is irreducible, and this is the dimension of `s`.

## Main results

* `AlgebraicGeometry.smoothOfRelativeDimension_of_isReduced_of_topologicalKrullDim`:
  irreducible smooth schemes.
* `AlgebraicGeometry.exists_iso_of_automorphism`: automorphisms act on the reduced closure.
* `AlgebraicGeometry.smooth_of_transitive`: an orbit is smooth.
* `AlgebraicGeometry.smoothOfRelativeDimension_of_transitive`: of its dimension.
-/

noncomputable section

universe u w

open CategoryTheory Opposite Topology TopologicalSpace

namespace AlgebraicGeometry

section Dimension

variable {k : Type u} [Field k] [CharZero k]

/-- A standard smooth domain has its relative dimension as Krull dimension. -/
theorem ringKrullDim_eq_of_isStandardSmoothOfRelativeDimension {A : Type u} [CommRing A]
    [Algebra k A] [IsDomain A] {n : ℕ} [h : Algebra.IsStandardSmoothOfRelativeDimension n k A] :
    ringKrullDim A = n := by
  have := Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth n (R := k) (S := A)
  have hr := Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential (R := k) (S := A) n
  obtain ⟨ι, σ, _, _, P, hP⟩ := h
  let b := P.basisKaehler
  have := Fintype.ofFinite ((Set.range P.map)ᶜ : Set ι)
  have hc : Fintype.card ((Set.range P.map)ᶜ : Set ι) = n := by
    rw [rank_eq_card_basis b] at hr
    exact_mod_cast hr
  let e : Fin n ≃ ((Set.range P.map)ᶜ : Set ι) := (finCongr hc.symm).trans (Fintype.equivFin _).symm
  let c : DerivedGeometry.CoordinateSystem k A (Fin n) :=
    ⟨fun i => P.val (e i), b.reindex e.symm, fun i => by simp [b, P.basisKaehler_apply]⟩
  rw [← ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot A)]
  exact c.ringKrullDim_quotient_minimalPrime
    (⟨⟨Ideal.isPrime_bot, le_rfl⟩, fun q _ _ => bot_le⟩ : (⊥ : Ideal A) ∈ minimalPrimes A)

attribute [local instance] DerivedGeometry.sectionsAlgebra

/-- An irreducible reduced smooth scheme over a field of characteristic zero is smooth of relative
dimension its dimension. -/
theorem smoothOfRelativeDimension_of_isReduced_of_topologicalKrullDim
    {X : Over (Spec (CommRingCat.of k))} [IrreducibleSpace X.left] [IsReduced X.left] [Smooth X.hom]
    {d : ℕ}
    (hd : topologicalKrullDim X.left = d) : SmoothOfRelativeDimension d X.hom := by
  have : IsIntegral X.left := isIntegral_of_irreducibleSpace_of_isReduced X.left
  choose n V hV hx hn using ClassicalLanglands.exists_standardSmooth_nhd (X := X)
  have hdim : ∀ x, topologicalKrullDim (V x : Set X.left) = n x := fun x => by
    have : Nonempty (V x) := ⟨⟨x, hx x⟩⟩
    have := hn x
    rw [← ringKrullDim_eq_of_isStandardSmoothOfRelativeDimension (k := k)
      (A := Γ(X.left, V x)) (n := n x), ← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    exact IsHomeomorph.topologicalKrullDim_eq _ (hV x).isoSpec.hom.homeomorph.isHomeomorph
  have hconst : ∀ x y, n x = n y := fun x y => by
    obtain ⟨z, hzx, hzy⟩ := nonempty_preirreducible_inter (V x).2 (V y).2 ⟨x, hx x⟩ ⟨y, hx y⟩
    exact ClassicalLanglands.eq_of_mem_dimensionLocus (hV y) (hn y) hzy
      (ClassicalLanglands.le_dimensionLocus (hV x) (hn x) hzx)
  let x₀ : X.left := Classical.arbitrary _
  have hn₀ : topologicalKrullDim X.left = n x₀ := le_antisymm
    (topologicalKrullDim_le_of_isOpenEmbedding_cover (fun x => (Subtype.val : V x → X.left))
      (fun x => (V x).2.isOpenEmbedding_subtypeVal) (fun x => ⟨x, ⟨x, hx x⟩, rfl⟩)
      fun x => ((hdim x).trans (congrArg Nat.cast (hconst x x₀))).le)
    ((hdim x₀).symm.trans_le IsInducing.subtypeVal.topologicalKrullDim_le)
  have hnd : ∀ x, n x = d := fun x => by
    rw [hd] at hn₀
    exact (hconst x x₀).trans (by exact_mod_cast hn₀.symm)
  refine ⟨fun x => ?_⟩
  obtain ⟨W, hW, hxW⟩ := Opens.mem_sSup.1
    (ClassicalLanglands.le_dimensionLocus (hV x) (hnd x ▸ hn x) (hx x))
  change X.left.Opens at W
  have hW' : SmoothOfRelativeDimension d (W.ι ≫ X.hom) := hW
  obtain ⟨U, hU, V', hV', hxV', e, h⟩ :=
    hW'.exists_isStandardSmoothOfRelativeDimension ⟨x, hxW⟩
  refine ⟨U, hU, W.ι ''ᵁ V', hV'.image_of_isOpenImmersion W.ι, ⟨⟨x, hxW⟩, hxV', rfl⟩, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact e hy
  · rw [← Scheme.Hom.appLE_comp_appLE W.ι X.hom U (W.ι ''ᵁ V') V' (by
        rintro _ ⟨y, hy, rfl⟩
        exact e hy) (W.ι.preimage_image_eq V').ge, Scheme.Opens.ι_appLE] at h
    simpa only [show (homOfLE (le_refl (W.ι ''ᵁ V'))).op = 𝟙 (op (W.ι ''ᵁ V')) from
      Subsingleton.elim _ _, CategoryTheory.Functor.map_id, Category.comp_id] using! h

end Dimension

variable {k : Type u} [Field k] [IsAlgClosed k] {F : CommAlgCat.{u} k ⥤ Type (max u w)}
  {s : Set (F.obj (CommAlgCat.of k k))} {Y : Over (Spec (CommRingCat.of k))}
  (eY : schemePointsUlift.{u, w} Y ≅ (pointsClosure F s).toFunctor)

omit [IsAlgClosed k] in
/-- A natural endomorphism that maps `s` into itself maps its reduced closure into itself. -/
theorem app_mem_pointsClosure (a : F ⟶ F) (ha : ∀ p ∈ s, a.app (CommAlgCat.of k k) p ∈ s)
    {R : CommAlgCat.{u} k} {p : F.obj R} (hp : p ∈ (pointsClosure F s).obj R) :
    a.app R p ∈ (pointsClosure F s).obj R := by
  obtain ⟨W, hW, hW'⟩ := (isClosedSubfunctor_pointsClosure s).exists_comap (fun R => a.app R)
    fun φ x => NatTrans.naturality_apply a φ x
  have := pointsClosure_le hW (fun q hq => by
    rw [hW']
    exact subset_pointsClosure s (ha q hq)) R hp
  rwa [hW'] at this

omit [IsAlgClosed k] in
/-- An automorphism of the functor that preserves `s` acts on the scheme of its reduced closure. -/
theorem exists_iso_of_automorphism (a : F ≅ F)
    (ha : ∀ p, a.hom.app (CommAlgCat.of k k) p ∈ s ↔ p ∈ s) :
    ∃ σ : Y ≅ Y, ∀ R y, (eY.hom.app R ((schemePointsMap.{u, w} σ.hom).app R y)).1 =
      a.hom.app R (eY.hom.app R y).1 := by
  let β := eY.hom ≫ Subfunctor.ι (pointsClosure F s)
  have hβ : ∀ R, Function.Injective (β.app R) := fun R y y' h =>
    ((isIso_iff_bijective _).1 (inferInstance : IsIso (eY.hom.app R))).1 (Subtype.ext h)
  have key : ∀ b : F ⟶ F, (∀ p ∈ s, b.app (CommAlgCat.of k k) p ∈ s) →
      ∀ R z, ∃ z', β.app R z' = (β ≫ b).app R z := fun b hb R z => by
    obtain ⟨z', hz'⟩ := ((isIso_iff_bijective _).1 (inferInstance : IsIso (eY.hom.app R))).2
      ⟨_, app_mem_pointsClosure b hb (eY.hom.app R z).2⟩
    exact ⟨z', congrArg Subtype.val hz'⟩
  obtain ⟨f, hf⟩ := exists_hom_of_subfunctor (β ≫ a.hom) β hβ (key _ fun p hp => (ha p).2 hp)
  obtain ⟨g, hg⟩ := exists_hom_of_subfunctor (β ≫ a.inv) β hβ (key _ fun p hp =>
    (ha _).1 (by rwa [Iso.inv_hom_id_app_apply]))
  have hf' : ∀ R y, β.app R ((schemePointsMap.{u, w} f).app R y) = a.hom.app R (β.app R y) :=
    fun R y => ConcreteCategory.congr_hom (NatTrans.congr_app hf R) y
  have hg' : ∀ R y, β.app R ((schemePointsMap.{u, w} g).app R y) = a.inv.app R (β.app R y) :=
    fun R y => ConcreteCategory.congr_hom (NatTrans.congr_app hg R) y
  refine ⟨⟨f, g, Scheme.schemePoints_hom_ext fun R z => ?_,
    Scheme.schemePoints_hom_ext fun R z => ?_⟩, hf'⟩
  · refine congrArg ULift.down (hβ R (a₁ := (schemePointsMap.{u, w} (f ≫ g)).app R ⟨z⟩)
      (a₂ := ⟨z ≫ 𝟙 Y⟩) ?_)
    refine ((congrArg (β.app R) (schemePointsMap_comp_app f g R _).symm).trans ((hg' R _).trans
      ((congrArg (a.inv.app R) (hf' R _)).trans (Iso.hom_inv_id_app_apply a R _)))).trans ?_
    exact congrArg (fun z => β.app R ⟨z⟩) (Category.comp_id z).symm
  · refine congrArg ULift.down (hβ R (a₁ := (schemePointsMap.{u, w} (g ≫ f)).app R ⟨z⟩)
      (a₂ := ⟨z ≫ 𝟙 Y⟩) ?_)
    refine ((congrArg (β.app R) (schemePointsMap_comp_app g f R _).symm).trans ((hf' R _).trans
      ((congrArg (a.hom.app R) (hg' R _)).trans (Iso.inv_hom_id_app_apply a R _)))).trans ?_
    exact congrArg (fun z => β.app R ⟨z⟩) (Category.comp_id z).symm

variable [LocallyOfFiniteType Y.hom] (U : Y.left.Opens)
  (hU : ∀ y, rationalImage y ∈ U ↔ (eY.hom.app (CommAlgCat.of k k) y).1 ∈ s)
  (hs : ∀ p ∈ s, ∀ q ∈ s, ∃ a : F ≅ F, (∀ r, a.hom.app (CommAlgCat.of k k) r ∈ s ↔ r ∈ s) ∧
    a.hom.app (CommAlgCat.of k k) p = q)
include eY hU hs

/-- **An orbit is smooth.** -/
theorem smooth_of_transitive : Smooth (U.ι ≫ Y.hom) := by
  have : JacobsonSpace Y.left := LocallyOfFiniteType.jacobsonSpace Y.hom
  have : IsReduced Y.left := isReduced_of_iso_pointsClosure eY
  refine smooth_of_forall_exists_iso _ fun x x' hx hx' => ?_
  have hcl : ∀ x : (U : Scheme.{u}), IsClosed ({x} : Set (U : Scheme.{u})) →
      ∃ y : (schemePointsUlift.{u, w} Y).obj (CommAlgCat.of k k), rationalImage y = U.ι x := by
    intro x hx
    refine range_rationalImage.{u, w}.ge (mem_closedPoints_iff.2 ?_)
    refine isClosed_singleton_of_isLocallyClosed_singleton ?_
    rw [← Set.image_singleton (f := fun z : (U : Scheme.{u}) => U.ι z)]
    exact hx.isLocallyClosed.image U.ι.isOpenEmbedding.isInducing
      U.ι.isOpenEmbedding.isOpen_range.isLocallyClosed
  obtain ⟨y, hy⟩ := hcl x hx
  obtain ⟨y', hy'⟩ := hcl x' hx'
  have hyU : rationalImage y ∈ U := hy ▸ x.2
  have hyU' : rationalImage y' ∈ U := hy' ▸ x'.2
  obtain ⟨a, ha, hap⟩ := hs _ ((hU y).1 hyU) _ ((hU y').1 hyU')
  obtain ⟨σ, hσ⟩ := exists_iso_of_automorphism eY a ha
  have hpre : σ.hom.left ⁻¹ᵁ U = U := by
    have hmem : ∀ z ∈ closedPoints Y.left, σ.hom.left z ∈ U ↔ z ∈ U := fun z hz => by
      obtain ⟨z, rfl⟩ := range_rationalImage.{u, w}.ge hz
      rw [← rationalImage_map, hU, hU, hσ, ha]
    have hclosure : ∀ A B : Y.left.Opens, (∀ z ∈ closedPoints Y.left, z ∈ A ↔ z ∈ B) → A ≤ B := by
      intro A B h z hz
      by_contra hzB
      obtain ⟨t, ⟨htA, htB⟩, ht⟩ := nonempty_inter_closedPoints (Z := (A : Set Y.left) ∩ (↑B)ᶜ)
        ⟨z, hz, hzB⟩ (A.2.isLocallyClosed.inter B.2.isClosed_compl.isLocallyClosed)
      exact htB ((h t ht).1 htA)
    exact le_antisymm (hclosure _ _ hmem) (hclosure _ _ fun z hz => (hmem z hz).symm)
  let b : (U : Scheme.{u}) ⟶ U := (Y.left.isoOfEq hpre).inv ≫ σ.hom.left ∣_ U
  have : IsIso σ.hom.left := inferInstanceAs (IsIso ((Over.forget _).map σ.hom))
  have hb : b ≫ U.ι = U.ι ≫ σ.hom.left := by
    rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, Scheme.isoOfEq_inv_ι]
  refine ⟨asIso b, ?_, U.ι.isOpenEmbedding.injective ?_⟩
  · rw [asIso_hom, ← Category.assoc, hb, Category.assoc, Over.w]
  · rw [asIso_hom, ← Scheme.Hom.comp_apply, hb, Scheme.Hom.comp_apply, ← hy, ← hy',
      ← rationalImage_map]
    refine congrArg rationalImage (((isIso_iff_bijective _).1
      (inferInstance : IsIso (eY.hom.app (CommAlgCat.of k k)))).1 (Subtype.ext ?_))
    rw [hσ, hap]

variable [CharZero k]

/-- **An irreducible orbit is smooth of relative dimension its dimension.** -/
theorem smoothOfRelativeDimension_of_transitive (hne : s.Nonempty)
    (hirr : @IsIrreducible _ (zariskiTopologyPoints F) s) {d : ℕ}
    (hd : pointsDimension F s = d) : SmoothOfRelativeDimension d (U.ι ≫ Y.hom) := by
  have := irreducibleSpace_of_iso_pointsClosure eY hirr
  have : IsReduced Y.left := isReduced_of_iso_pointsClosure eY
  obtain ⟨p, hp⟩ := hne
  obtain ⟨y, hy⟩ := ((isIso_iff_bijective _).1 (inferInstance :
    IsIso (eY.hom.app (CommAlgCat.of k k)))).2 ⟨p, subset_pointsClosure s hp⟩
  have hne' : (U : Set Y.left).Nonempty :=
    ⟨_, (hU y).2 (by rw [hy]; exact hp)⟩
  have : IrreducibleSpace (U : Scheme.{u}) :=
    Subtype.irreducibleSpace ⟨hne', (IrreducibleSpace.isIrreducible_univ Y.left).2.open_subset U.2
      (Set.subset_univ _)⟩
  have := smooth_of_transitive eY U hU hs
  have : Smooth (Over.mk (U.ι ≫ Y.hom)).hom := this
  have : IrreducibleSpace (Over.mk (U.ι ≫ Y.hom)).left := ‹IrreducibleSpace (U : Scheme.{u})›
  have : IsReduced (Over.mk (U.ι ≫ Y.hom)).left := inferInstanceAs (IsReduced (U : Scheme.{u}))
  refine smoothOfRelativeDimension_of_isReduced_of_topologicalKrullDim
    (X := Over.mk (U.ι ≫ Y.hom)) ?_
  have himage : closedPointEmbedding eY '' (Subtype.val ⁻¹' (U : Set Y.left)) = s := by
    ext q
    refine ⟨?_, fun hq => ?_⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨z, rfl⟩ := rationalImageEquiv.surjective x
      rw [closedPointEmbedding_rationalImageEquiv]
      exact (hU z).1 hx
    · obtain ⟨z, hz⟩ := ((isIso_iff_bijective _).1 (inferInstance :
        IsIso (eY.hom.app (CommAlgCat.of k k)))).2 ⟨q, subset_pointsClosure s hq⟩
      exact ⟨rationalImageEquiv z, (hU z).2 (by rw [hz]; exact hq),
        (closedPointEmbedding_rationalImageEquiv eY z).trans (congrArg Subtype.val hz)⟩
  rw [← hd, ← himage]
  exact (pointsDimension_image_closedPointEmbedding eY
    (isClosedSubfunctor_pointsClosure s) U.2.isLocallyClosed).symm

end AlgebraicGeometry
