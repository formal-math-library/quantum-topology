import Canon.DerivedGeometry.ClosedSupport
import Canon.DerivedGeometry.DeRham.Sanity
import Canon.DerivedGeometry.QCoh.Sanity
import Canon.Lemmas.AlgebraicGeometry.DoubledLine
import Canon.Lemmas.DerivedGeometry.AlgebraEdges
import Canon.Lemmas.DerivedGeometry.AlgebraLocusScheme
import Canon.Lemmas.DerivedGeometry.DModCoproduct
import Canon.Lemmas.DerivedGeometry.EmptyDMod
import Canon.Lemmas.DerivedGeometry.FunctorPrestack
import Canon.Lemmas.DerivedGeometry.FunctorPrestackVertices
import Canon.Lemmas.DerivedGeometry.KilledTwoPoints
import Canon.Lemmas.DerivedGeometry.MapOfAlgebraEdge
import Canon.Lemmas.DerivedGeometry.NonzeroDModule
import Canon.Lemmas.DerivedGeometry.PullbackZeroValues
import Canon.Lemmas.DerivedGeometry.SliceTriangle
import Canon.Lemmas.DerivedGeometry.UnderlyingScheme.Unique
import Canon.Lemmas.DerivedGeometry.VanishingLocus
import Canon.Lemmas.DerivedGeometry.ZeroSheafPoint
import Canon.Lemmas.DerivedGeometry.ZeroValues
import Canon.Lemmas.InfinityCat.TwoCells
import Canon.Lemmas.InfinityCat.UnitObjects
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Tests for closed immersions with complement and the D-modules killed by a map

For maps of schemes, seen as maps of the prestacks of their functors of points, the notion is the
classical one: so the origin of the affine line with the punctured line qualifies, and affine
space of infinite dimension and the line with doubled origin do not.
For `c : k` the locus where `c` vanishes is closed in `Spec k`, with the locus where it is
invertible as complement.  For a domain and `c` neither zero nor a unit the opposite order fails;
over a nontrivial ring a pair of identities fails, and so does a pair of empty pieces.  The
identity kills exactly the zero objects, so not every D-module on the point, and a map from a
prestack without points kills every D-module.  On two points a D-module can be killed by the
inclusion of one alone; the punctured line does not kill the structure sheaf of the line, and a
closed subscheme with nilpotent equations kills the zero D-modules alone.

The identity of `Spec A` is the map of the identity of `A`, and of no other edge, and the origin
of the affine line is that of `X ↦ 0`; the point of an edge gives the edge back.  So maps `A → B`
of algebras, up to homotopy, are the maps `Spec B ⟶ Spec A`, and composites go to composites.
-/

namespace DerivedGeometry

namespace ClosedSupportSanity

universe u

open CategoryTheory Simplicial Opposite AlgebraicGeometry Polynomial MonoidalCategory
  CartesianMonoidalCategory

variable {k : Type u} [CommRing k]

/-- Example: the locus of `c = 0`, with the locus where `c` is a unit. -/
theorem isClosedImmersionWithComplement_vanishing (c : k) :
    Prestack.IsClosedImmersionWithComplement (vanishingInclusion c) (invertingInclusion c) :=
  exists_underlying_vanishing_inverting c

/-- In particular the origin of the line over `ℚ`, with the punctured line. -/
theorem isClosedImmersionWithComplement_origin :
    Prestack.IsClosedImmersionWithComplement (vanishingInclusion (X : ℚ[X]))
      (invertingInclusion (X : ℚ[X])) :=
  isClosedImmersionWithComplement_vanishing _

/-- A point of a scheme over `k` lies over the contraction of its prime. -/
theorem hom_point {X₀ : Over (Spec (CommRingCat.of k))} {L : CommAlgCat.{u} k}
    (a : (algSpec (CommRingCat.of k)).obj (op L) ⟶ X₀) (t : PrimeSpectrum L) :
    X₀.hom (a.left t) =
      (PrimeSpectrum.comap (algebraMap k L) t : PrimeSpectrum k) :=
  congrArg (fun m => m t) (Over.w a)

/-- Non-example: the locus where a non-zero non-unit of a domain is invertible is not closed with
its zero locus as open complement. -/
theorem not_swapped [IsDomain k] (c : k) (hc : c ≠ 0) (hu : ¬ IsUnit c) :
    ¬ Prestack.IsClosedImmersionWithComplement (invertingInclusion c) (vanishingInclusion c) := by
  rintro ⟨X₀, Z₀, W₀, eX, eZ, eW, i₀, j₀, hX, hZ, hW, hi, hj, -, -, -, hclosed, -, -⟩
  have := hclosed
  let A : CommAlgCat.{u} k := CommAlgCat.of k k
  let K : CommAlgCat.{u} k := CommAlgCat.of k (FractionRing k)
  have hK : IsUnit (algebraMap k K c) :=
    isUnit_iff_ne_zero.2 ((map_ne_zero_iff _ (IsFractionRing.injective k (FractionRing k))).2 hc)
  let g : A ⟶ K := CommAlgCat.ofHom (Algebra.ofId k (FractionRing k))
  let y := locusPoint _ _ eX hX A trivial
  let x := locusPoint _ _ eZ hZ K hK
  have hxy : x ≫ i₀ = (algSpec (CommRingCat.of k)).map g.op ≫ y :=
    (locusPoint_comp _ _ eZ hZ _ eX hX (fun _ _ => trivial) hi K hK).trans
      (locusPoint_map _ _ eX hX trivial trivial g).symm
  obtain ⟨m, hm, hcm⟩ := Ideal.exists_le_maximal (Ideal.span {c})
    (Ideal.span_singleton_eq_top.not.2 hu)
  let η : PrimeSpectrum k := ⟨⊥, Ideal.isPrime_bot⟩
  let μ : PrimeSpectrum k := ⟨m, hm.isPrime⟩
  let ξ : PrimeSpectrum (FractionRing k) := ⟨⊥, Ideal.isPrime_bot⟩
  have hξ : i₀.left (x.left ξ) = y.left η := by
    refine (congrArg (fun t => t.left ξ) hxy).trans (congrArg y.left ?_)
    exact PrimeSpectrum.ext
      (Ideal.comap_bot_of_injective _ (IsFractionRing.injective k (FractionRing k)))
  obtain ⟨z, hz⟩ : y.left μ ∈ Set.range i₀.left :=
    (((PrimeSpectrum.le_iff_specializes η μ).1 (bot_le : (⊥ : Ideal k) ≤ m)).map
      y.left.continuous).mem_closed i₀.left.isClosedEmbedding.isClosed_range ⟨_, hξ⟩
  obtain ⟨L, a, t, hL, rfl⟩ := exists_property_algHom_residueField _ _ eZ hZ z
  have h : PrimeSpectrum.comap (algebraMap k L) t = μ := by
    refine (hom_point a t).symm.trans ?_
    rw [← Over.w i₀, Scheme.Hom.comp_apply, hz]
    exact (hom_point y μ).trans (PrimeSpectrum.ext (Ideal.comap_id m))
  have hct : algebraMap k L c ∈ (t : PrimeSpectrum L).asIdeal :=
    (congrArg (c ∈ ·.asIdeal) h).mpr (hcm (Ideal.mem_span_singleton_self c))
  exact (t : PrimeSpectrum L).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hct hL)

/-- Non-example: two identities, as their images meet. -/
theorem not_identities [Nontrivial k] :
    ¬ Prestack.IsClosedImmersionWithComplement (𝟙 (everywhereLocus k)) (𝟙 (everywhereLocus k)) := by
  rintro ⟨X₀, Z₀, W₀, eX, eZ, eW, i₀, j₀, hX, hZ, hW, hi, hj, -, -, -, -, -, hr⟩
  let A : CommAlgCat.{u} k := CommAlgCat.of k k
  obtain ⟨η⟩ : Nonempty (PrimeSpectrum k) := inferInstance
  have h : (locusPoint _ _ eX hX A trivial).left η ∈ Set.range j₀.left :=
    ⟨_, congrArg (fun t => t.left η)
      (locusPoint_comp _ _ eW hW _ eX hX (fun _ h => h) hj A trivial)⟩
  rw [hr] at h
  exact h ⟨_, congrArg (fun t => t.left η)
    (locusPoint_comp _ _ eZ hZ _ eX hX (fun _ h => h) hi A trivial)⟩

/-- Non-example: two pieces without points do not cover `Spec k`. -/
theorem not_empty_pieces [Nontrivial k] :
    ¬ Prestack.IsClosedImmersionWithComplement (vanishingInclusion (1 : k))
      (invertingInclusion (0 : k)) := by
  rintro ⟨X₀, Z₀, W₀, eX, eZ, eW, i₀, j₀, hX, hZ, hW, -, -, -, -, -, -, -, hr⟩
  obtain ⟨η⟩ : Nonempty (PrimeSpectrum k) := inferInstance
  let y := (locusPoint _ _ eX hX (CommAlgCat.of k k) trivial).left η
  by_cases h : y ∈ Set.range i₀.left
  · obtain ⟨z, -⟩ := h
    obtain ⟨L, a, t, hL, -⟩ := exists_property_algHom_residueField _ _ eZ hZ z
    have h₀ : IsUnit (0 : L) := by
      rw [← hL, map_one]
      exact isUnit_one
    exact (t : PrimeSpectrum L).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ (zero_mem _) h₀)
  · obtain ⟨z, -⟩ : y ∈ Set.range j₀.left := hr ▸ h
    obtain ⟨L, a, t, hL, -⟩ := exists_property_algHom_residueField _ _ eW hW z
    rw [map_zero] at hL
    exact (t : PrimeSpectrum L).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ (zero_mem _) hL)

/-! ### Schemes -/

section Schemes

open Limits

variable {X₀ Z₀ W₀ : Over (Spec (CommRingCat.of k))}

/-- The map of the prestacks of functors of points of a map of schemes. -/
noncomputable abbrev schemeMap (f : Z₀ ⟶ X₀) :=
  functorPrestackMap ((Scheme.schemePoints (CommRingCat.of k)).map f)

/-- Between the prestacks of functors of points of schemes this is the classical notion. -/
theorem isClosedImmersionWithComplement_schemes_iff (i₀ : Z₀ ⟶ X₀) (j₀ : W₀ ⟶ X₀) :
    Prestack.IsClosedImmersionWithComplement (schemeMap i₀) (schemeMap j₀) ↔
      IsSeparated X₀.hom ∧ LocallyOfFiniteType X₀.hom ∧ QuasiCompact X₀.hom ∧
        IsClosedImmersion i₀.left ∧ IsOpenImmersion j₀.left ∧
        Set.range j₀.left = (Set.range i₀.left)ᶜ := by
  constructor
  · rintro ⟨X₁, Z₁, W₁, eX, eZ, eW, i₁, j₁, hX, hZ, hW, hi, hj, hs, hf, hq, hc, ho, hr⟩
    obtain ⟨a, ha⟩ := hX.exists_iso isUnderlyingScheme_functorPrestack
    obtain ⟨c, hc'⟩ := hZ.exists_iso isUnderlyingScheme_functorPrestack
    obtain ⟨d, hd⟩ := hW.exists_iso isUnderlyingScheme_functorPrestack
    have hmap : ∀ {A B D : Over (Spec (CommRingCat.of k))} (f : A ⟶ B) (g : B ⟶ D),
        (nerveMap (CategoryOfElements.map ((Scheme.schemePoints (CommRingCat.of k)).map (f ≫ g))) :
          schemePointsNerve A ⟶ schemePointsNerve D) =
        nerveMap (CategoryOfElements.map ((Scheme.schemePoints (CommRingCat.of k)).map f)) ≫
          nerveMap (CategoryOfElements.map ((Scheme.schemePoints (CommRingCat.of k)).map g)) :=
      fun f g => by rw [CategoryTheory.Functor.map_comp]; rfl
    have e₁ : i₀ = c.inv ≫ i₁ ≫ a.hom := by
      refine ((Iso.eq_inv_comp c).2 (hZ.hom_ext ?_))
      rw [hmap, hmap, reassoc_of% hc', ← isUnderlyingMap_functorPrestackMap i₀, ← ha]
      exact (reassoc_of% hi) _
    have e₂ : j₀ = d.inv ≫ j₁ ≫ a.hom := by
      refine ((Iso.eq_inv_comp d).2 (hW.hom_ext ?_))
      rw [hmap, hmap, reassoc_of% hd, ← isUnderlyingMap_functorPrestackMap j₀, ← ha]
      exact (reassoc_of% hj) _
    have : ∀ {A B : Over (Spec (CommRingCat.of k))} (f : A ≅ B), IsIso f.hom.left :=
      fun f => inferInstanceAs (IsIso ((Over.forget _).map f.hom))
    have hc₁ : IsIso c.inv.left := this c.symm
    have hd₁ : IsIso d.inv.left := this d.symm
    have ha₁ := this a
    have ha₂ : IsIso a.inv.left := this a.symm
    have hrange : ∀ {A B : Over (Spec (CommRingCat.of k))} (g : A ≅ B) (f : B ⟶ X₁),
        Set.range (g.hom ≫ f ≫ a.hom).left = a.hom.left '' Set.range f.left := fun g f => by
      have := this g
      ext x
      constructor
      · rintro ⟨y, rfl⟩; exact ⟨_, ⟨g.hom.left y, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
        obtain ⟨y, rfl⟩ := g.hom.left.surjective y
        exact ⟨y, rfl⟩
    have := hf
    have := hq
    have := hc
    have := ho
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← Over.w a.inv]; infer_instance
    · rw [← Over.w a.inv]; infer_instance
    · rw [← Over.w a.inv]; infer_instance
    · rw [e₁]; exact inferInstanceAs (IsClosedImmersion (c.inv.left ≫ i₁.left ≫ a.hom.left))
    · rw [e₂]; exact inferInstanceAs (IsOpenImmersion (d.inv.left ≫ j₁.left ≫ a.hom.left))
    · rw [e₁, e₂]
      exact (hrange d.symm j₁).trans ((congrArg _ hr).trans
        ((Set.image_compl_eq (a.hom.left.homeomorph.bijective)).trans
          (congrArg _ (hrange c.symm i₁).symm)))
  · rintro ⟨hs, hf, hq, hc, ho, hr⟩
    exact ⟨X₀, Z₀, W₀, classicalElements _, classicalElements _, classicalElements _, i₀, j₀,
      isUnderlyingScheme_functorPrestack, isUnderlyingScheme_functorPrestack,
      isUnderlyingScheme_functorPrestack, isUnderlyingMap_functorPrestackMap i₀,
      isUnderlyingMap_functorPrestackMap j₀, hs, hf, hq, hc, ho, hr⟩


/-- Example: the origin of the affine line over `ℚ`, with the punctured line. -/
theorem isClosedImmersionWithComplement_origin_affineLine :
    let line := CommAlgCat.of ℚ ℚ[X]
    Prestack.IsClosedImmersionWithComplement
      (schemeMap ((algSpec (CommRingCat.of ℚ)).map
        (CommAlgCat.ofHom (aeval (0 : ℚ)) : line ⟶ CommAlgCat.of ℚ ℚ).op))
      (schemeMap ((algSpec (CommRingCat.of ℚ)).map
        (CommAlgCat.ofHom (IsScalarTower.toAlgHom ℚ ℚ[X] (Localization.Away (X : ℚ[X]))) :
          line ⟶ CommAlgCat.of ℚ (Localization.Away (X : ℚ[X]))).op)) := by
  intro line
  have hev : Function.Surjective (aeval (R := ℚ) (0 : ℚ)).toRingHom := fun c => ⟨C c, by simp⟩
  refine (isClosedImmersionWithComplement_schemes_iff _ _).2
    ⟨inferInstanceAs (IsSeparated (Spec.map _)), ?_, inferInstanceAs (QuasiCompact (Spec.map _)),
      IsClosedImmersion.spec_of_surjective _ hev, IsOpenImmersion.of_isLocalization (X : ℚ[X]), ?_⟩
  · refine (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2 ?_
    show (algebraMap ℚ ℚ[X]).FiniteType
    exact RingHom.finiteType_algebraMap.2 inferInstance
  · change Set.range (PrimeSpectrum.comap (algebraMap ℚ[X] (Localization.Away (X : ℚ[X])))) =
      (Set.range (PrimeSpectrum.comap (aeval (R := ℚ) (0 : ℚ)).toRingHom))ᶜ
    rw [PrimeSpectrum.localization_away_comap_range (Localization.Away (X : ℚ[X])) X,
      range_comap_of_surjective _ _ hev, PrimeSpectrum.basicOpen_eq_zeroLocus_compl,
      ← PrimeSpectrum.zeroLocus_span {(X : ℚ[X])}]
    congr 3
    ext p
    rw [Ideal.mem_span_singleton, X_dvd_iff, RingHom.mem_ker, coeff_zero_eq_aeval_zero]
    rfl

/-- The empty scheme over `Spec k`. -/
noncomputable abbrev emptyOver (k : Type u) [CommRing k] : Over (Spec (CommRingCat.of k)) :=
  Over.mk (emptyIsInitial.to (Spec (CommRingCat.of k)))

/-- The map from the empty scheme. -/
noncomputable abbrev fromEmpty : emptyOver k ⟶ X₀ :=
  Over.homMk (emptyIsInitial.to X₀.left) (emptyIsInitial.hom_ext _ _)

/-- The whole scheme, with the empty complement, qualifies exactly for separated schemes of
finite type. -/
theorem isClosedImmersionWithComplement_whole_iff :
    Prestack.IsClosedImmersionWithComplement (schemeMap (𝟙 X₀)) (schemeMap (fromEmpty (X₀ := X₀))) ↔
      IsSeparated X₀.hom ∧ LocallyOfFiniteType X₀.hom ∧ QuasiCompact X₀.hom := by
  refine (isClosedImmersionWithComplement_schemes_iff _ _).trans
    ⟨fun h => ⟨h.1, h.2.1, h.2.2.1⟩, fun h => ⟨h.1, h.2.1, h.2.2,
      inferInstanceAs (IsClosedImmersion (𝟙 X₀.left)),
      inferInstanceAs (IsOpenImmersion (emptyIsInitial.to X₀.left)), ?_⟩⟩
  ext x
  simp only [Set.mem_range, Set.mem_compl_iff]
  exact iff_of_false (fun ⟨e, _⟩ => (inferInstance : IsEmpty (∅ : Scheme.{u})).false e)
    (not_not.2 ⟨x, rfl⟩)

/-- Non-example: affine space of infinite dimension, which is not of finite type. -/
theorem not_of_infinite_dimension :
    ¬ Prestack.IsClosedImmersionWithComplement
      (schemeMap (𝟙 ((algSpec (CommRingCat.of ℚ)).obj (op (CommAlgCat.of ℚ (MvPolynomial ℕ ℚ))))))
      (schemeMap fromEmpty) := fun h => by
  obtain ⟨-, hf, -⟩ := isClosedImmersionWithComplement_whole_iff.1 h
  have hf' : (algebraMap ℚ (MvPolynomial ℕ ℚ)).FiniteType :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).1 hf
  exact FieldExamples.not_finiteType_mvPolynomial_nat ℚ (RingHom.finiteType_algebraMap.1 hf')

/-- Non-example: the line with doubled origin, which is of finite type and not separated. -/
theorem not_of_doubled_origin (k : Type u) [Field k] :
    ¬ Prestack.IsClosedImmersionWithComplement
      (schemeMap (𝟙 (Over.mk (DoubledLine.toSpec k)))) (schemeMap fromEmpty) :=
  fun h => DoubledLine.not_isSeparated_toSpec k (isClosedImmersionWithComplement_whole_iff.1 h).1

end Schemes

/-! ### Maps of spectra from edges -/

/-- The point of the identity of `A` is the identity point. -/
theorem edgePoint_id (A : (animatedAlgebras k) _⦋0⦌) :
    Prestack.Spec.edgePoint (SSet.Edge.id A) = Prestack.Spec.identityPoint A := by
  have h : CartesianMonoidalCategory.snd (Δ[0] : SSet.{u + 1}) Δ[1] ≫
      SSet.yonedaEquiv.symm (SSet.Edge.id A).edge = SSet.const A := by
    have h₁ : SSet.yonedaEquiv.symm (SSet.Edge.id A).edge = SSet.const A := by
      rw [Equiv.symm_apply_eq]
      have hc : (⦋1⦌ : SimplexCategory).const ⦋0⦌ 0 = SimplexCategory.σ 0 := Subsingleton.elim _ _
      change (animatedAlgebras k).map (SimplexCategory.σ 0).op A =
        (animatedAlgebras k).map ((⦋1⦌ : SimplexCategory).const ⦋0⦌ 0).op A
      rw [hc]
    rw [h₁, SSet.comp_const]
  unfold Prestack.Spec.edgePoint Prestack.Spec.identityPoint
  congr 1

/-- The point of an edge lies over its target. -/
theorem proj_edgePoint {A B : (animatedAlgebras k) _⦋0⦌} (e : SSet.Edge A B) :
    (Prestack.Spec A).proj.app _ (Prestack.Spec.edgePoint e) = B :=
  SSet.yonedaEquiv_const B

/-- The point of an edge gives the edge back. -/
theorem legEdge_edgePoint {A B : (animatedAlgebras k) _⦋0⦌} (e : SSet.Edge A B) :
    InfinityCat.altSlice.legEdge (Prestack.Spec.edgePoint e) (SSet.stdSimplex.obj₀Equiv.symm 0) =
      e.edge :=
  SSet.yonedaEquiv_symm_app_id e.edge

/-- Example: the identity of `Spec A` is the map of the identity of `A`. -/
theorem isMapOfAlgebraEdge_id (A : (animatedAlgebras k) _⦋0⦌) :
    Prestack.IsMapOfAlgebraEdge (SSet.Edge.id A) (𝟙 (Prestack.Spec A)) :=
  (edgePoint_id A).symm

/-- A map comes from at most one edge. -/
theorem edge_eq_of_isMapOfAlgebraEdge {A B : (animatedAlgebras k) _⦋0⦌} {e e' : SSet.Edge A B}
    {f : Prestack.Spec B ⟶ Prestack.Spec A} (h : Prestack.IsMapOfAlgebraEdge e f)
    (h' : Prestack.IsMapOfAlgebraEdge e' f) : e.edge = e'.edge := by
  rw [← legEdge_edgePoint e, ← legEdge_edgePoint e']
  exact congrArg (fun p => InfinityCat.altSlice.legEdge p _) (h.symm.trans h')

/-- Non-example: the identity is the map of no endomorphism of an algebra other than the
identity. -/
theorem not_isMapOfAlgebraEdge_id {R : CommAlgCat.{u} k} {φ : R ⟶ R} (h : φ ≠ 𝟙 R) :
    ¬ Prestack.IsMapOfAlgebraEdge (discreteEdge φ) (𝟙 (Prestack.Spec _)) := fun hφ =>
  discreteEdge_ne_id h (edge_eq_of_isMapOfAlgebraEdge hφ (isMapOfAlgebraEdge_id _))

/-- Different maps of ordinary algebras have different edges. -/
theorem eq_of_discreteEdge_eq {R S : CommAlgCat.{u} k} {φ ψ : R ⟶ S}
    (h : (discreteEdge φ).edge = (discreteEdge ψ).edge) : φ = ψ := by
  have h' : (nerveMap (discretePiZero k)).app (op ⦋1⦌) (ComposableArrows.mk₁ φ) =
      (nerveMap (discretePiZero k)).app (op ⦋1⦌) (ComposableArrows.mk₁ ψ) := by
    rw [← ofAlgebraFunctor_piZero_eq]
    exact congrArg (fun z => (animatedAlgebras.piZero k).app (op ⦋1⦌) z) h
  have : (discretePiZero k).Faithful := Functor.Faithful.of_iso (discretePiZeroIso k).symm
  refine (discretePiZero k).map_injective (InfinityCat.mk₁_injective ?_)
  refine Eq.trans ?_ (h'.trans ?_)
  · exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  · exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- Example: the origin of the affine line is the map of `X ↦ 0`, and not that of `X ↦ 1`. -/
theorem exists_isMapOfAlgebraEdge_origin :
    let ev (c : ℚ) : CommAlgCat.of ℚ ℚ[X] ⟶ CommAlgCat.of ℚ ℚ := CommAlgCat.ofHom (aeval c)
    ∃ f, Prestack.IsMapOfAlgebraEdge (discreteEdge (ev 0)) f ∧
      ¬ Prestack.IsMapOfAlgebraEdge (discreteEdge (ev 1)) f := by
  intro ev
  obtain ⟨f, hf⟩ := Prestack.exists_isMapOfAlgebraEdge (discreteEdge (ev 0))
  refine ⟨f, hf, fun h => ?_⟩
  have h' := congrArg (fun g => g.hom X)
    (eq_of_discreteEdge_eq (edge_eq_of_isMapOfAlgebraEdge hf h))
  simp [ev] at h'

/-- Every point of `Spec A` over `C` is the point of a map `A → C`. -/
theorem exists_edgePoint_eq {A C : (animatedAlgebras k) _⦋0⦌} (p : (Prestack.Spec A).points _⦋0⦌)
    (hp : (Prestack.Spec A).proj.app _ p = C) :
    ∃ e : SSet.Edge A C, Prestack.Spec.edgePoint e = p := by
  subst hp
  refine ⟨slicePointEdge p, Subtype.ext (Prod.ext ?_ (InfinityCat.altSlice.snd_eq_const p).symm)⟩
  change (fst _ _ ▷ Δ[1]) ≫ snd _ _ ≫ SSet.yonedaEquiv.symm (SSet.yonedaEquiv _) = _
  rw [Equiv.symm_apply_apply, ← Category.assoc, ← Category.assoc]
  refine (congrArg (· ≫ p.1.1) ?_).trans (Category.id_comp p.1.1)
  have h (f g : (Δ[0] ⊗ Δ[0]) ⊗ Δ[1] ⟶ (Δ[0] : SSet.{u + 1})) : f = g :=
    SSet.stdSimplex.isTerminalObj₀.hom_ext f g
  exact hom_ext _ _ (hom_ext _ _ (h _ _) (h _ _)) rfl

/-- Every map of spectra is the map of a map of algebras. -/
theorem exists_edge_isMapOfAlgebraEdge {A B : (animatedAlgebras k) _⦋0⦌}
    (f : Prestack.Spec B ⟶ Prestack.Spec A) :
    ∃ e : SSet.Edge A B, Prestack.IsMapOfAlgebraEdge e f :=
  (exists_edgePoint_eq _ (by
    rw [← NatTrans.comp_app_apply, Prestack.Hom.points_proj]
    exact Prestack.Spec.proj_identityPoint B)).imp fun _ => Eq.symm

/-- Every map of algebras has a map of spectra, and any other one is homotopic to it over
algebras. -/
theorem exists_isMapOfAlgebraEdge_homotopy {A B : (animatedAlgebras k) _⦋0⦌} (e : SSet.Edge A B) :
    ∃ f : Prestack.Spec B ⟶ Prestack.Spec A, Prestack.IsMapOfAlgebraEdge e f ∧
      ∀ g, Prestack.IsMapOfAlgebraEdge e g →
        ∃ H : (Prestack.Spec B).points ⊗ Δ[1] ⟶ (Prestack.Spec A).points,
          SSet.ι₀ ≫ H = Prestack.Hom.points f ∧ SSet.ι₁ ≫ H = Prestack.Hom.points g ∧
            H ≫ (Prestack.Spec A).proj = fst _ _ ≫ (Prestack.Spec B).proj := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨f, hf⟩ := Prestack.exists_isMapOfAlgebraEdge e
  refine ⟨f, hf, fun g hg => ?_⟩
  obtain ⟨H, h₀, h₁, h₂⟩ := SSet.leftFibrations.exists_homotopy_of_isStronglyInitial
    (Prestack.Spec A).property (InfinityCat.HomInitial.isStronglyInitial_identity B)
    (Prestack.Hom.points f) (Prestack.Hom.points g)
    ((Prestack.Hom.points_proj f).trans (Prestack.Hom.points_proj g).symm) (hf.trans hg.symm)
  exact ⟨H, h₀, h₁, h₂.trans (congrArg _ (Prestack.Hom.points_proj f))⟩

open SSet.Truncated in
/-- The composite of the maps of two maps of algebras is the map of a composite of these. -/
theorem exists_isMapOfAlgebraEdge_comp {A B C : (animatedAlgebras k) _⦋0⦌} {e : SSet.Edge A B}
    {e' : SSet.Edge B C} {f : Prestack.Spec B ⟶ Prestack.Spec A}
    {g : Prestack.Spec C ⟶ Prestack.Spec B} (hf : Prestack.IsMapOfAlgebraEdge e f)
    (hg : Prestack.IsMapOfAlgebraEdge e' g) :
    ∃ h : SSet.Edge A C, Nonempty (SSet.Edge.CompStruct e e' h) ∧
      Prestack.IsMapOfAlgebraEdge h (g ≫ f) := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨h, hh⟩ := exists_edge_isMapOfAlgebraEdge (g ≫ f)
  refine ⟨h, ?_, hh⟩
  have hp : (Prestack.Hom.points f).app _ (Prestack.Spec.edgePoint e') =
      Prestack.Spec.edgePoint h := (congrArg ((Prestack.Hom.points f).app _) hg.symm).trans hh
  have hs {A B : (animatedAlgebras k) _⦋0⦌} (e : SSet.Edge A B) :
      (slicePointEdge (Prestack.Spec.edgePoint e)).edge = e.edge :=
    Equiv.apply_symm_apply SSet.yonedaEquiv e.edge
  obtain ⟨s⟩ := (InfinityCat.HomInitial.isStronglyInitial_identity B).nonempty_edge
    (Prestack.Spec.edgePoint e')
  obtain ⟨D, ⟨c₁⟩, ⟨c₂⟩⟩ := exists_compStruct_slicePointEdge s
  obtain ⟨D', ⟨c₃⟩, ⟨c₄⟩⟩ := exists_compStruct_slicePointEdge
    ((s.map (Prestack.Hom.points f)).ofEq hf hp)
  let t : SSet.Edge B C := (forgetEdge s).ofEq (Prestack.Spec.proj_identityPoint B)
    (Prestack.Spec.proj_edgePoint_eq e')
  let v : SSet.Edge B C := D.ofEq rfl (Prestack.Spec.proj_edgePoint_eq e')
  let w : SSet.Edge A C := D'.ofEq rfl (Prestack.Spec.proj_edgePoint_eq h)
  have r₁ : Nonempty (SSet.Edge.CompStruct (SSet.Edge.id B) t v) :=
    ⟨SSet.Edge.CompStruct.mk c₁.simplex (c₁.d₂.trans
      ((congrArg SSet.yonedaEquiv (SSet.comp_const _ _)).trans
        (congrArg (fun g => (animatedAlgebras k).map g B)
          (congrArg Quiver.Hom.op (Subsingleton.elim _ _))))) c₁.d₀ c₁.d₁⟩
  have r₂ : Nonempty (SSet.Edge.CompStruct (SSet.Edge.id B) e' v) :=
    ⟨SSet.Edge.CompStruct.mk c₂.simplex c₂.d₂ (c₂.d₀.trans (hs e')) c₂.d₁⟩
  have r₃ : Nonempty (SSet.Edge.CompStruct e t w) :=
    ⟨SSet.Edge.CompStruct.mk c₃.simplex (c₃.d₂.trans (hs e)) (c₃.d₀.trans
      (congrArg (fun t => t.app _ s.edge) (Prestack.Hom.points_proj f))) c₃.d₁⟩
  have r₄ : Nonempty (SSet.Edge.CompStruct (SSet.Edge.id A) h w) :=
    ⟨SSet.Edge.CompStruct.mk c₄.simplex c₄.d₂ (c₄.d₀.trans (hs h)) c₄.d₁⟩
  rw [InfinityCat.TwoCells.nonempty_compStruct_iff] at r₁ r₂ r₃ r₄ ⊢
  have key {A B : (animatedAlgebras k) _⦋0⦌} {a b : SSet.Edge A B}
      (h : HomotopyCategory.homMk (SSet.Edge.id A).toTruncated ≫
        HomotopyCategory.homMk a.toTruncated = HomotopyCategory.homMk b.toTruncated) :
      HomotopyCategory.homMk a.toTruncated = HomotopyCategory.homMk b.toTruncated :=
    (Category.id_comp _).symm.trans ((congrArg (· ≫ _) (HomotopyCategory.homMk_id
      (V := (SSet.truncation 2).obj (animatedAlgebras k)) A).symm).trans h)
  exact (congrArg _ ((key r₂).trans (key r₁).symm)).trans (r₃.trans (key r₄).symm)

/-! ### Killed D-modules -/

variable [Algebra ℚ k]

/-- A map from a prestack without points kills every D-module. -/
theorem dmodKilledBy_of_isEmpty {X W : Prestack k} (hW : ∀ d, IsEmpty (W.points.obj d))
    (j : W ⟶ X) (M : (Prestack.DMod X : SSet.{u + 1}) _⦋0⦌) :
    M ∈ (Prestack.dmodKilledBy j).obj (op ⦋0⦌) :=
  (InfinityCat.vertex_mem_fullSubcomplex_iff M).2 (Prestack.isZeroVertex_dmod_of_isEmpty hW _)

/-- On the prestack without points there is a D-module, killed by the identity. -/
theorem exists_mem_dmodKilledBy_empty :
    ∃ M : (Prestack.DMod (emptyLocus k) : SSet.{u + 1}) _⦋0⦌,
      M ∈ (Prestack.dmodKilledBy (𝟙 (emptyLocus k))).obj (op ⦋0⦌) :=
  (Prestack.nonempty_dmod_of_isEmpty isEmpty_points_emptyLocus).elim fun M =>
    ⟨M, dmodKilledBy_of_isEmpty isEmpty_points_emptyLocus _ M⟩

/-- Example: on two points some D-module is killed by the inclusion of one point and not by that of
the other. -/
theorem exists_killed_twoPoints [Nontrivial k] (b : Bool) :
    ∃ M : (Prestack.DMod (twoPointPrestack k) : SSet.{u + 1}) _⦋0⦌,
      M ∈ (Prestack.dmodKilledBy (twoPointPrestack.sect k b)).obj (op ⦋0⦌) ∧
        M ∉ (Prestack.dmodKilledBy (twoPointPrestack.sect k !b)).obj (op ⦋0⦌) :=
  (Prestack.exists_isZeroVertex_pullback_sect b).imp fun M h =>
    ⟨(InfinityCat.vertex_mem_fullSubcomplex_iff M).2 h.1,
      fun h' => h.2 ((InfinityCat.vertex_mem_fullSubcomplex_iff M).1 h')⟩

/-- The identity kills the zero objects alone. -/
theorem mem_dmodKilledBy_id_iff (X : Prestack k)
    (M : (Prestack.DMod X : SSet.{u + 1}) _⦋0⦌) :
    M ∈ (Prestack.dmodKilledBy (𝟙 X)).obj (op ⦋0⦌) ↔
      SSet.IsZeroVertex (Prestack.DMod X : SSet.{u + 1}) M := by
  have h : Prestack.underlyingPullback (Prestack.deRhamMap (𝟙 X)) = 𝟙 _ := by
    rw [DeRhamSanity.deRhamMap_id, ← cancel_mono (Prestack.QCoh _).ι]
    exact ((QCohSanity.underlyingPullback_comp _ (𝟙 _)).2.trans (by
      rw [QCohSanity.pullback_id, Category.comp_id])).trans (Category.id_comp _).symm
  refine (InfinityCat.vertex_mem_fullSubcomplex_iff M).trans ?_
  change SSet.IsZeroVertex _ ((Prestack.underlyingPullback (Prestack.deRhamMap (𝟙 X))).app _ M) ↔ _
  rw [h]
  rfl

/-- Non-example: over a nontrivial ring some D-module on the point is not killed by the identity,
as there is a non-zero one. -/
theorem exists_not_mem_dmodKilledBy_id [Nontrivial k] :
    ∃ M : (Prestack.DMod (Prestack.point k) : SSet.{u + 1}) _⦋0⦌,
      M ∉ (Prestack.dmodKilledBy (𝟙 (Prestack.point k))).obj (op ⦋0⦌) :=
  (Prestack.exists_not_isZeroVertex_dmod_point k).imp fun M hM h =>
    hM ((mem_dmodKilledBy_id_iff _ M).1 h)

section Field

variable {K : Type u} [Field K] [CharZero K] {Y W : Prestack K}

/-- A D-module is killed by the pullback along `j` exactly when its values at the images of the dg
points of `W_dR` are zero modules. -/
theorem mem_dmodKilledBy_iff (j : W ⟶ Y) (M : (Prestack.DMod Y : SSet.{u + 1}) _⦋0⦌) :
    M ∈ (Prestack.dmodKilledBy j).obj (op ⦋0⦌) ↔
      ∀ y : (Prestack.dgPoints (Prestack.deRham W) : SSet.{u + 1}) _⦋0⦌,
        SSet.IsZeroVertex (InfinityCat.underlying (modProj ((Prestack.dgPoints.algebra
            (Prestack.deRham Y)).app _ ((Prestack.dgPointsMap (Prestack.deRhamMap j)).app _ y))) :
              SSet.{u + 1})
          ((Prestack.underlyingEvaluation (Prestack.deRham Y)
            ((Prestack.dgPointsMap (Prestack.deRhamMap j)).app _ y)).app _ M) :=
  (InfinityCat.vertex_mem_fullSubcomplex_iff M).trans
    (Prestack.isZeroVertex_underlyingPullback_iff (Prestack.deRhamMap j) M)

/-- D-modules on a disjoint union can be chosen on each part, and such a D-module is killed by the
inclusions of the parts on which it is zero. -/
theorem exists_dmod_of_parts {ι : Type (u + 1)} {Y' : ι → Prestack K} (f : ∀ i, Y' i ⟶ Y)
    (hf : ∀ n, Function.Bijective fun p : Σ i, (Y' i).points.obj n =>
      (Prestack.Hom.points (f p.1)).app n p.2)
    (N : ∀ i, (Prestack.DMod (Y' i) : SSet.{u + 1}) _⦋0⦌) :
    ∃ M : (Prestack.DMod Y : SSet.{u + 1}) _⦋0⦌, ∀ i,
      M ∈ (Prestack.dmodKilledBy (f i)).obj (op ⦋0⦌) ↔
        SSet.IsZeroVertex (Prestack.DMod (Y' i) : SSet.{u + 1}) (N i) := by
  obtain ⟨M, hM, hN⟩ := Prestack.exists_dmodPullback_eq f hf (op ⦋0⦌)
    (InfinityCat.NFin.pt.{u + 1} 1) (fun i => (N i).1)
    fun i => (QCohSanity.mem_QCoh_iff _ (N i).1).1 (N i).2
  refine ⟨⟨M, (QCohSanity.mem_QCoh_iff _ M).2 hM⟩, fun i =>
    (InfinityCat.vertex_mem_fullSubcomplex_iff _).trans
      (iff_of_eq (congrArg (SSet.IsZeroVertex _) (Subtype.ext (hN i))))⟩

/-- The ground field is no zero module. -/
theorem not_isZeroVertex_unitObject :
    ¬ SSet.IsZeroVertex (moduleCategory (groundSemifree K)) (unitObject (groundSemifree K)) := by
  have := quasicategory_moduleCategory (groundSemifree K)
  exact fun h => Prestack.ZeroOnPoint.not_subsingleton_end_ground (k := K)
    ⟨fun f g => (InfinityCat.isZero_hoObj h).eq_of_src f g⟩

/-- The structure sheaf is not killed by the pullback to a prestack with points over all
algebras. -/
theorem structureSheaf_not_mem_dmodKilledBy (j : W ⟶ Y)
    (hW : ∀ A : (animatedAlgebras K) _⦋0⦌, ∃ w : W.points _⦋0⦌, W.proj.app _ w = A) :
    Prestack.structureSheaf (Prestack.deRham Y) ∉ (Prestack.dmodKilledBy j).obj (op ⦋0⦌) := by
  intro h
  let R := algebraVertex (groundSemifree K)
  let a := (toAnimated K).app _ R
  obtain ⟨w, hw⟩ := hW ((animatedAlgebras.reducedPoints K).app _ a)
  let p : (Prestack.deRham W).points _⦋0⦌ := ⟨(w, a), hw⟩
  let y : (Prestack.dgPoints (Prestack.deRham W) : SSet.{u + 1}) _⦋0⦌ := ⟨(p, R), rfl⟩
  have hy := (mem_dmodKilledBy_iff j _).1 h y
  have hu : (Prestack.underlyingEvaluation (Prestack.deRham Y)
      ((Prestack.dgPointsMap (Prestack.deRhamMap j)).app _ y)).app _
        (Prestack.structureSheaf (Prestack.deRham Y)) = unitObject (groundSemifree K) :=
    Subtype.ext (Subtype.ext ((Prestack.evaluation_structureSheaf _ _).trans
      (unitSection_algebraVertex (groundSemifree K))))
  rw [hu] at hy
  exact not_isZeroVertex_unitObject hy

/-- Example: the structure sheaf of the affine line is not killed by the punctured line. -/
theorem structureSheaf_not_killed_puncturedLine :
    let line := CommAlgCat.of ℚ ℚ[X]
    Prestack.structureSheaf (Prestack.deRham (functorPrestack ((Scheme.schemePoints
        (CommRingCat.of ℚ)).obj ((algSpec (CommRingCat.of ℚ)).obj (op line))))) ∉
      (Prestack.dmodKilledBy (schemeMap ((algSpec (CommRingCat.of ℚ)).map
        (CommAlgCat.ofHom (IsScalarTower.toAlgHom ℚ ℚ[X] (Localization.Away (X : ℚ[X]))) :
          line ⟶ CommAlgCat.of ℚ (Localization.Away (X : ℚ[X]))).op))).obj (op ⦋0⦌) := by
  intro line
  refine structureSheaf_not_mem_dmodKilledBy _ fun A => ?_
  have h : IsUnit (aeval (1 : piZeroObj A) (X : ℚ[X])) := by
    rw [aeval_X]
    exact isUnit_one
  let φ : Localization.Away (X : ℚ[X]) →ₐ[ℚ] piZeroObj A :=
    IsLocalization.liftAlgHom (M := Submonoid.powers (X : ℚ[X])) (f := aeval (1 : piZeroObj A))
      fun y => by
        obtain ⟨n, hn⟩ := y.2
        rw [← hn, map_pow]
        exact h.pow n
  exact ⟨functorPoint _ A ((algSpec (CommRingCat.of ℚ)).map (CommAlgCat.ofHom φ).op), rfl⟩

/-- If `j` reaches all points over reduced algebras, it kills the zero D-modules alone. -/
theorem mem_dmodKilledBy_iff_of_reduced (j : W ⟶ Y)
    (hj : ∀ x : Y.points _⦋0⦌, IsReduced (piZeroObj (Y.proj.app _ x)) →
      ∃ w : W.points _⦋0⦌, (Prestack.Hom.points j).app _ w = x)
    (M : (Prestack.DMod Y : SSet.{u + 1}) _⦋0⦌) :
    M ∈ (Prestack.dmodKilledBy j).obj (op ⦋0⦌) ↔
      SSet.IsZeroVertex (Prestack.DMod Y : SSet.{u + 1}) M := by
  refine (mem_dmodKilledBy_iff j M).trans (Iff.trans ?_
    (Prestack.isZeroVertex_qcoh_iff (Prestack.deRham Y) M).symm)
  refine ⟨fun h y => ?_, fun h y => h _⟩
  obtain ⟨w, hw⟩ := hj y.1.1.1.1 (by
    rw [show Y.proj.app _ y.1.1.1.1 = _ from y.1.1.2]
    exact DeRhamSanity.isReduced_piZero_reducedPoints _ 0)
  let p : (Prestack.deRham W).points _⦋0⦌ := ⟨(w, y.1.1.1.2), by
    change W.proj.app _ w = _
    rw [← Prestack.Hom.points_proj j, NatTrans.comp_app_apply, hw]
    exact y.1.1.2⟩
  let y' : (Prestack.dgPoints (Prestack.deRham W) : SSet.{u + 1}) _⦋0⦌ := ⟨(p, y.1.2), y.2⟩
  have hy : (Prestack.dgPointsMap (Prestack.deRhamMap j)).app _ y' = y :=
    Subtype.ext (Prod.ext (Subtype.ext (Prod.ext hw rfl)) rfl)
  exact hy ▸ h y'

/-- D-modules do not see nilpotents: the closed subscheme of an affine scheme cut out by nilpotent
functions kills the zero D-modules alone. -/
theorem mem_dmodKilledBy_nilpotent_iff {R S : CommAlgCat.{u} K} (φ : R ⟶ S)
    (hφ : Function.Surjective φ.hom) (hn : ∀ r, φ.hom r = 0 → IsNilpotent r)
    (M : (Prestack.DMod (functorPrestack ((Scheme.schemePoints (CommRingCat.of K)).obj
      ((algSpec (CommRingCat.of K)).obj (op R)))) : SSet.{u + 1}) _⦋0⦌) :
    M ∈ (Prestack.dmodKilledBy (schemeMap ((algSpec (CommRingCat.of K)).map φ.op))).obj (op ⦋0⦌) ↔
      SSet.IsZeroVertex (Prestack.DMod _ : SSet.{u + 1}) M := by
  have : (algSpec (CommRingCat.of K)).Full := algSpec.instFull
  refine mem_dmodKilledBy_iff_of_reduced _ (fun x hA => ?_) M
  obtain ⟨g, hg⟩ := exists_functorPoint_eq x
  obtain ⟨f, rfl⟩ := (algSpec (CommRingCat.of K)).map_surjective g
  let ψ : S ⟶ piZeroObj ((functorPrestack _).proj.app _ x) := CommAlgCat.ofHom
    (AlgHom.liftOfSurjective φ.hom hφ f.unop.hom fun r hr => ((hn r hr).map f.unop.hom).eq_zero)
  have hψ : ψ.op ≫ φ.op = f := congrArg Quiver.Hom.op
    (CommAlgCat.hom_ext (AlgHom.liftOfSurjective_comp φ.hom hφ f.unop.hom _))
  refine ⟨functorPoint _ _ ((algSpec (CommRingCat.of K)).map ψ.op),
    (functorPrestackMap_functorPoint _ _ _).trans (Eq.trans (congrArg _ ?_) hg)⟩
  exact ((algSpec (CommRingCat.of K)).map_comp ψ.op φ.op).symm.trans
    (congrArg (algSpec (CommRingCat.of K)).map hψ)

end Field

end ClosedSupportSanity

end DerivedGeometry
