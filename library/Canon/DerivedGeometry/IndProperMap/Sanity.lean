import Canon.DerivedGeometry.IndProperMap
import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.ProjectiveLineChart
import Canon.Lemmas.DerivedGeometry.IndProper.ElementsIso
import Canon.Lemmas.DerivedGeometry.IndProper.GluedLines
import Canon.Lemmas.DerivedGeometry.IndProper.IndSchemePoints
import Canon.Lemmas.DerivedGeometry.IndProper.InfinitePoints
import Canon.Lemmas.DerivedGeometry.IndProper.ProperMaps
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.ZMod

/-!
# Tests of ind-proper maps on reduced algebras

Over the point the ind-proper prestacks include the unions of proper schemes along closed
immersions, so every proper scheme, such as the projective line, every finite algebra and infinite
sets of points.  The open complement `Spec ℤ[1/2] ⟶ Spec ℤ` of `Spec 𝔽₂` is not ind-proper, as a
proper scheme over `ℤ` with a point over `ℤ[1/2]` has one in characteristic two; and the empty
prestack is not ind-proper over the point, as it has no point over the zero algebra while every
filtered colimit of schemes has.  A filtered colimit of finite schemes along maps that are no closed
immersions need not be ind-proper.

Over other targets the ind-proper maps include the identities, the proper maps of derived schemes
and so those of schemes.
-/

noncomputable section

namespace DerivedGeometry.IndProperMapSanity

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet Limits
  AlgebraicGeometry

open Prestack

variable {k : Type u} [CommRing k]

/-! ### Ind-schemes over the point -/

/-- A prestack whose points over reduced finitely generated algebras are those of a filtered colimit
of proper schemes along closed immersions is ind-proper over the point. -/
theorem isIndProperOnReduced_of_isEquivalenceOver {J : Type u} [SmallCategory J] [IsFiltered J]
    (D : J ⥤ Over (AlgebraicGeometry.Spec (CommRingCat.of k)))
    (hD : ∀ {a b : J} (t : a ⟶ b), IsClosedImmersion (D.map t).left)
    (hp : ∀ a, IsProper (D.obj a).hom) {X : Prestack k}
    {e : (restrictedPoints X (reducedFiniteTypeAlgebras k) : SSet.{u + 1}) ⟶ _}
    (he : InfinityCat.IsEquivalenceOver (restrictedPoints.base X _)
      (elementsProjection (colimit (D ⋙ Scheme.schemePoints (CommRingCat.of k)))) e) :
    IsIndProperOnReduced (toPoint X) := by
  intro R s
  obtain ⟨e₀, e, he₀, hev, he, hcomm⟩ := exists_indSchemePoints D R he (toPoint X) s
    (Subcomplex.lift_ι _ _ : restrictedPointsMap (fibreProduct.snd (toPoint X) s)
      (reducedFiniteTypeAlgebras k) ≫ _ = _) (identityRestrictedPoint R) rfl rfl
  exact ⟨J, inferInstance, inferInstance, productDiagram D _, productDiagramSnd D _,
    fun t => isClosedImmersion_productDiagram D _ t (hD t),
    fun a => isProper_productDiagramSnd D _ (hp a), e₀, e, he₀, hev, he, hcomm⟩

/-- **Ind-proper ind-schemes.**  The points of a filtered union of proper schemes along closed
immersions form a prestack that is ind-proper over the point. -/
theorem isIndProperOnReduced_indScheme {J : Type u} [SmallCategory J] [IsFiltered J]
    (D : J ⥤ Over (AlgebraicGeometry.Spec (CommRingCat.of k)))
    (hD : ∀ {a b : J} (t : a ⟶ b), IsClosedImmersion (D.map t).left)
    (hp : ∀ a, IsProper (D.obj a).hom) :
    IsIndProperOnReduced (toPoint (functorPrestack
      (colimit (D ⋙ Scheme.schemePoints (CommRingCat.of k))))) :=
  have ⟨_, he⟩ := exists_isEquivalenceOver_functorPrestack (Iso.refl _) (reducedFiniteType k)
  isIndProperOnReduced_of_isEquivalenceOver D hD hp he

/-- An infinite set of points, the union of its finite subsets, is ind-proper over the point. -/
theorem isIndProperOnReduced_infinitePoints (K : Type u) [Field K] :
    IsIndProperOnReduced (toPoint (functorPrestack (infinitePoints K))) :=
  isIndProperOnReduced_indScheme (pointsDiagram K) (isClosedImmersion_pointsDiagram K)
    (isProper_pointsDiagram K)

/-- A proper scheme is ind-proper over the point. -/
theorem isIndProperOnReduced_scheme (X : Over (AlgebraicGeometry.Spec (CommRingCat.of k)))
    [IsProper X.hom] : IsIndProperOnReduced (toPoint (functorPrestack
      ((Scheme.schemePoints (CommRingCat.of k)).obj X))) :=
  have ⟨_, he⟩ := exists_isEquivalenceOver_functorPrestack (schemePointsColimitIso X)
    (reducedFiniteType k)
  isIndProperOnReduced_of_isEquivalenceOver ((Functor.const (Discrete PUnit.{u + 1})).obj X)
    (fun _ => inferInstanceAs (IsClosedImmersion (𝟙 X.left))) (fun _ => ‹_›) he

/-- The projective line is ind-proper over the point. -/
theorem isIndProperOnReduced_projectiveLine :
    IsIndProperOnReduced (toPoint (functorPrestack
      ((Scheme.schemePoints (CommRingCat.of k)).obj (projectiveLine k)))) :=
  isIndProperOnReduced_scheme (projectiveLine k)

/-! ### Maps to other targets -/

/-- The identity of every prestack is ind-proper: its base change to `S` is `S`. -/
theorem isIndProperOnReduced_id (Z : Prestack k) : IsIndProperOnReduced (𝟙 Z) :=
  DerivedGeometry.isIndProperOnReduced_id Z

/-- A proper map of derived schemes is ind-proper. -/
theorem isIndProperOnReduced_of_isProperMap {Y Z : Prestack k} {f : Y ⟶ Z}
    (hf : IsProperMap f.hom) : IsIndProperOnReduced f :=
  DerivedGeometry.isIndProperOnReduced_of_isProperMap hf

/-- A proper map of schemes is ind-proper. -/
theorem isIndProperOnReduced_schemeMap {X Y : Over (AlgebraicGeometry.Spec (CommRingCat.of k))}
    (f : X ⟶ Y) (hf : IsProper f.left) : IsIndProperOnReduced
      (functorPrestackMap ((Scheme.schemePoints (CommRingCat.of k)).map f)) :=
  isIndProperOnReduced_of_isProperMap
    ((FurtherNotions.DerivedAlgebras.isProperMap_functorPrestackMap_iff f).2 hf)

/-! ### Affine prestacks over the point -/

/-- The affine prestack of a reduced finitely generated algebra. -/
abbrev affine (A : (reducedFiniteType k).FullSubcategory) : Prestack k :=
  Prestack.Spec ((reducedFiniteTypeAlgebras k).app _ (ComposableArrows.mk₀ A))

/-- The affine prestack of a finite reduced algebra is ind-proper over the point. -/
theorem isIndProperOnReduced_toPoint_of_finite (A : (reducedFiniteType k).FullSubcategory)
    [Module.Finite k A.obj] : IsIndProperOnReduced (toPoint (affine A)) := by
  intro R s
  let Y := (algSpec (CommRingCat.of k)).obj (op A.obj)
  obtain ⟨e₀, e, he₀, hev, he, hcomm⟩ := exists_productSchemePoints A R (toPoint (affine A)) s
    (Subcomplex.lift_ι _ _ : restrictedPointsMap (fibreProduct.snd (toPoint (affine A)) s)
      (reducedFiniteTypeAlgebras k) ≫ _ = _) (identityRestrictedPoint R) rfl rfl
  have : IsFinite Y.hom := (IsFinite.SpecMap_iff (CommRingCat.ofHom (algebraMap k A.obj))).2
    (RingHom.finite_algebraMap.2 ‹_›)
  have : IsProper Y.hom := inferInstance
  refine ⟨Discrete PUnit.{u + 1}, inferInstance, inferInstance, _, _, fun {a b} t => ?_,
    fun a => ?_,
    e₀, e, he₀, hev, he, hcomm⟩
  · dsimp
    infer_instance
  · exact (inferInstance :
      IsProper (pullback.fst ((algSpec (CommRingCat.of k)).obj (op R.obj)).hom Y.hom))

/-- Over every reduced finitely generated algebra a point of the colimit is a point of the fibre
product: the equivalence has an inverse over these algebras. -/
theorem exists_point_of_element {X : Prestack k} {F : CommAlgCat.{u} k ⥤ Type u}
    {e : (restrictedPoints X (reducedFiniteTypeAlgebras k) : SSet.{u + 1}) ⟶
      nerve ((reducedFiniteType k).ι ⋙ F).Elements}
    (he : InfinityCat.IsEquivalenceOver (restrictedPoints.base X _) (elementsProjection F) e)
    (B : (reducedFiniteType k).FullSubcategory) (c : F.obj B.obj) :
    ∃ w, (restrictedPoints.base X (reducedFiniteTypeAlgebras k)).app (op ⦋0⦌) w =
      ComposableArrows.mk₀ B := by
  obtain ⟨-, g, hg, -, -⟩ := he
  refine ⟨g.app (op ⦋0⦌) (ComposableArrows.mk₀
    (Functor.elementsMk ((reducedFiniteType k).ι ⋙ F) B c)), ?_⟩
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app hg (op ⦋0⦌)) _).trans
    (ComposableArrows.ext₀ rfl)

/-- A point over an algebra gives an element over it. -/
theorem exists_element_of_point {X : Prestack k} {F : CommAlgCat.{u} k ⥤ Type u}
    {e : (restrictedPoints X (reducedFiniteTypeAlgebras k) : SSet.{u + 1}) ⟶
      nerve ((reducedFiniteType k).ι ⋙ F).Elements}
    (he : InfinityCat.IsEquivalenceOver (restrictedPoints.base X _) (elementsProjection F) e)
    {B : (reducedFiniteType k).FullSubcategory}
    {w : (restrictedPoints X (reducedFiniteTypeAlgebras k) : SSet.{u + 1}) _⦋0⦌}
    (hw : (restrictedPoints.base X (reducedFiniteTypeAlgebras k)).app (op ⦋0⦌) w =
      ComposableArrows.mk₀ B) : Nonempty (F.obj B.obj) := by
  have h : (elementsProjection F).app (op ⦋0⦌) (e.app (op ⦋0⦌) w) = ComposableArrows.mk₀ B :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app he.1 (op ⦋0⦌)) w).trans hw
  have hv : ((e.app (op ⦋0⦌) w : ComposableArrows ((reducedFiniteType k).ι ⋙ F).Elements 0).obj
      0).1 = B :=
    congrArg (fun v : ComposableArrows (reducedFiniteType k).FullSubcategory 0 => v.obj 0) h
  exact hv ▸ ⟨((e.app (op ⦋0⦌) w : ComposableArrows ((reducedFiniteType k).ι ⋙ F).Elements 0).obj
    0).2⟩

/-- The zero algebra. -/
def zeroAlgebra (k : Type u) [CommRing k] : (reducedFiniteType k).FullSubcategory :=
  ⟨CommAlgCat.of k PUnit.{u + 1}, (inferInstance : Algebra.FiniteType k PUnit.{u + 1}),
    ⟨fun _ _ => Subsingleton.elim _ _⟩⟩

/-- The prestack without points. -/
def noPoints (k : Type u) [CommRing k] : Prestack k :=
  ⟨Over.mk (⊥ : (animatedAlgebras k).Subcomplex).ι, by
    rintro _ _ _ ⟨i, hi⟩
    exact ⟨fun {σ τ} sq => (σ.app (op ⦋0⦌) ((SSet.horn.ι i (Fin.last _) hi.ne').app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0))).2.elim⟩⟩

/-- The prestack without points is not ind-proper over the point. -/
theorem not_isIndProperOnReduced_noPoints : ¬ IsIndProperOnReduced (toPoint (noPoints k)) := by
  intro h
  obtain ⟨J, _, _, D, q, -, -, e₀, e, -, -, he, -⟩ :=
    h (zeroAlgebra k) (toPoint (affine (zeroAlgebra k)))
  obtain ⟨a⟩ := IsFiltered.nonempty (C := J)
  have hE : IsEmpty ((algSpec (CommRingCat.of k)).obj (op (zeroAlgebra k).obj)).left :=
    inferInstanceAs (IsEmpty (PrimeSpectrum PUnit.{u + 1}))
  have hI := isInitialOfIsEmpty
    (X := ((algSpec (CommRingCat.of k)).obj (op (zeroAlgebra k).obj)).left)
  obtain ⟨w, -⟩ := exists_point_of_element he (zeroAlgebra k)
    (((colimit.ι (D ⋙ Scheme.schemePoints (CommRingCat.of k)) a).app (zeroAlgebra k).obj)
      (Over.homMk (hI.to _) (hI.hom_ext _ _)))
  exact ((Hom.points (fibreProduct.fst _ _)).app _
    ((restrictedPoints.point _ _).app _ w)).2.elim

/-! ### The two strata of `Spec ℤ` -/

/-- The algebra `ℤ/2`. -/
def modTwo : (reducedFiniteType ℤ).FullSubcategory :=
  ⟨CommAlgCat.of ℤ (ZMod 2), (inferInstance : Algebra.FiniteType ℤ (ZMod 2)),
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    (inferInstance : IsReduced (ZMod 2))⟩

/-- The closed point `Spec 𝔽₂` of `Spec ℤ` is ind-proper over the point. -/
theorem isIndProperOnReduced_modTwo : IsIndProperOnReduced (toPoint (affine modTwo)) :=
  have : Finite modTwo.obj := (inferInstance : Finite (ZMod 2))
  have : Module.Finite ℤ modTwo.obj := Module.Finite.of_finite
  isIndProperOnReduced_toPoint_of_finite modTwo

/-- The algebra `ℤ[1/2]`. -/
def halfInts : (reducedFiniteType ℤ).FullSubcategory :=
  ⟨CommAlgCat.of ℤ (Localization.Away (2 : ℤ)),
    (IsLocalization.finiteType_of_monoid_fg (Submonoid.powers (2 : ℤ))
      (Localization.Away (2 : ℤ))),
    have : IsDomain (Localization.Away (2 : ℤ)) :=
      IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors two_ne_zero)
    (inferInstance : IsReduced (Localization.Away (2 : ℤ)))⟩

/-- The algebra `ℤ`. -/
def ints : (reducedFiniteType ℤ).FullSubcategory :=
  ⟨CommAlgCat.of ℤ ℤ, (inferInstance : Algebra.FiniteType ℤ ℤ), (inferInstance : IsReduced ℤ)⟩

/-- A proper scheme over `ℤ` with a point over `ℤ[1/2]` has a point over a nonzero reduced
finitely generated algebra in which two vanishes. -/
theorem exists_point_two_eq_zero {X : Over (AlgebraicGeometry.Spec (CommRingCat.of ℤ))}
    [IsProper X.hom] (φ : (algSpec (CommRingCat.of ℤ)).obj (op halfInts.obj) ⟶ X) :
    ∃ B : (reducedFiniteType ℤ).FullSubcategory, Nontrivial B.obj ∧ (2 : B.obj) = 0 ∧
      Nonempty ((algSpec (CommRingCat.of ℤ)).obj (op B.obj) ⟶ X) := by
  have : IsDomain (Localization.Away (2 : ℤ)) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors two_ne_zero)
  let η : PrimeSpectrum ℤ := ⟨⊥, Ideal.isPrime_bot⟩
  have hη : η ∈ Set.range X.hom.base := by
    let y : PrimeSpectrum (Localization.Away (2 : ℤ)) := ⟨⊥, Ideal.isPrime_bot⟩
    refine ⟨φ.left.base y, ?_⟩
    change (φ.left ≫ X.hom).base y = η
    rw [Over.w φ]
    exact PrimeSpectrum.ext (Ideal.comap_bot_of_injective
      (algebraMap ℤ (Localization.Away (2 : ℤ)))
      (IsLocalization.injective (Localization.Away (2 : ℤ))
        (powers_le_nonZeroDivisors_of_noZeroDivisors two_ne_zero)))
  have h2 : (Ideal.span {(2 : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime two_ne_zero).2
      (by simpa using Nat.prime_iff_prime_int.1 Nat.prime_two)
  obtain ⟨x, hx⟩ : (⟨_, h2⟩ : PrimeSpectrum ℤ) ∈ Set.range X.hom.base := by
    refine X.hom.isClosedMap.isClosed_range.closure_subset_iff.2 (Set.singleton_subset_iff.2 hη) ?_
    exact specializes_iff_mem_closure.1 ((PrimeSpectrum.le_iff_specializes η ⟨_, h2⟩).1 bot_le)
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ := X.left.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ x) isOpen_univ
  let m := (hU : IsAffineOpen U).fromSpec
  obtain ⟨y, hy⟩ : x ∈ Set.range m.base := by rwa [(hU : IsAffineOpen U).range_fromSpec]
  let ψ : CommRingCat.of ℤ ⟶ Γ(X.left, U) := AlgebraicGeometry.Spec.preimage (m ≫ X.hom)
  have : IsOpenImmersion m := IsAffineOpen.isOpenImmersion_fromSpec hU
  have : LocallyOfFiniteType (m ≫ X.hom) :=
    have : LocallyOfFiniteType X.hom := inferInstance
    MorphismProperty.comp_mem @LocallyOfFiniteType m X.hom inferInstance inferInstance
  have hψ : Spec.map ψ = m ≫ X.hom := Spec.map_preimage _
  have hfin : ψ.hom.FiniteType := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).1
    (hψ ▸ inferInstance)
  have hy₂ : (2 : Γ(X.left, U)) ∈ y.asIdeal := by
    have hc : (Spec.map ψ).base y = ⟨_, h2⟩ := by
      rw [hψ, Scheme.Hom.comp_apply, hy, hx]
    have hm : (2 : ℤ) ∈ y.asIdeal.comap ψ.hom := by
      rw [show y.asIdeal.comap ψ.hom = Ideal.span {2} from congrArg PrimeSpectrum.asIdeal hc]
      exact Ideal.mem_span_singleton_self 2
    simpa using hm
  have hC : Algebra.FiniteType ℤ Γ(X.left, U) := RingHom.finiteType_algebraMap.1
    ((Subsingleton.elim ψ.hom (algebraMap ℤ Γ(X.left, U))) ▸ hfin)
  let π : CommRingCat.of ↑Γ(X.left, U) ⟶ CommRingCat.of (Γ(X.left, U) ⧸ y.asIdeal) :=
    CommRingCat.ofHom (Ideal.Quotient.mk y.asIdeal)
  have := y.isPrime
  have : IsDomain (Γ(X.left, U) ⧸ y.asIdeal) := Ideal.Quotient.isDomain y.asIdeal
  refine ⟨⟨CommAlgCat.of ℤ (Γ(X.left, U) ⧸ y.asIdeal),
    (Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℤ y.asIdeal)
      Ideal.Quotient.mk_surjective),
    (inferInstance : IsReduced (Γ(X.left, U) ⧸ y.asIdeal))⟩,
    (inferInstance : Nontrivial (Γ(X.left, U) ⧸ y.asIdeal)), ?_,
    ⟨Over.homMk (Spec.map π ≫ m) (specZIsTerminal.hom_ext _ _)⟩⟩
  exact (map_ofNat (Ideal.Quotient.mk y.asIdeal) 2).symm.trans
    (Ideal.Quotient.eq_zero_iff_mem.2 hy₂)

/-- The open complement `Spec ℤ[1/2]` is not ind-proper over the point. -/
theorem not_isIndProperOnReduced_halfInts :
    ¬ IsIndProperOnReduced (toPoint (affine halfInts)) := by
  intro hf
  let j := reducedFiniteTypeAlgebras ℤ
  let f := toPoint (affine halfInts)
  let s := toPoint (affine ints)
  obtain ⟨J, _, _, D, q, -, hq, e₀, e, he₀, -, he, -⟩ := hf ints s
  have sq := isPullback_restrictedPoints_fibreProduct_point f s j
    (a := restrictedPointsMap (fibreProduct.fst f s) j) (Subcomplex.lift_ι _ _)
    (b := restrictedPointsMap (fibreProduct.snd f s) j) (Subcomplex.lift_ι _ _)
  obtain ⟨wR, hwR⟩ := exists_point_of_element he₀ halfInts
    (Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap ℤ (Localization.Away (2 : ℤ)))))
      (specZIsTerminal.hom_ext _ _))
  obtain ⟨v, hv₁, -⟩ := Types.exists_of_isPullback
    (sq.map ((CategoryTheory.evaluation _ _).obj (op ⦋0⦌)))
    (identityRestrictedPoint halfInts) wR hwR.symm
  have hv : (restrictedPoints.base _ j).app (op ⦋0⦌) v = ComposableArrows.mk₀ halfInts :=
    (congrArg ((restrictedPoints.base (affine halfInts) j).app (op ⦋0⦌)) hv₁).trans rfl
  obtain ⟨c⟩ := exists_element_of_point he hv
  obtain ⟨a, φ, -⟩ := Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves ((CategoryTheory.evaluation (CommAlgCat.{0} ℤ) (Type 0)).obj halfInts.obj)
      (colimit.isColimit (D ⋙ Scheme.schemePoints (CommRingCat.of ℤ)))) c
  have : IsProper (D.obj a).hom := by
    have hS : IsProper ((algSpec (CommRingCat.of ℤ)).obj (op ints.obj)).hom :=
      have : IsIso ((algSpec (CommRingCat.of ℤ)).obj (op ints.obj)).hom :=
        inferInstanceAs (IsIso (Spec.map (𝟙 (CommRingCat.of ℤ))))
      inferInstance
    exact Over.w (q.app a) ▸ MorphismProperty.comp_mem @IsProper _ _ (hq a) hS
  obtain ⟨B, hB, h2, ⟨p⟩⟩ := exists_point_two_eq_zero φ
  obtain ⟨w, hw⟩ := exists_point_of_element he B
    ((colimit.ι (D ⋙ Scheme.schemePoints (CommRingCat.of ℤ)) a).app B.obj p)
  obtain ⟨eA, -, heA, -⟩ := exists_isEquivalenceOver_specPoints halfInts
    (identityRestrictedPoint halfInts) rfl rfl
  have hw' : (restrictedPoints.base (affine halfInts) j).app (op ⦋0⦌)
      ((restrictedPointsMap (fibreProduct.fst f s) j).app (op ⦋0⦌) w) =
        ComposableArrows.mk₀ B := hw
  obtain ⟨z⟩ := exists_element_of_point
    (F := (Scheme.schemePoints (CommRingCat.of ℤ)).obj
      ((algSpec (CommRingCat.of ℤ)).obj (op halfInts.obj))) heA hw'
  let ρ : Localization.Away (2 : ℤ) →+* B.obj :=
    ((algSpec.fullyFaithful (R := CommRingCat.of ℤ)).preimage z).unop.hom.toRingHom
  have hu := (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (2 : ℤ)) (2 : ℤ)).map ρ
  rw [map_ofNat, map_ofNat, h2] at hu
  exact zero_ne_one (α := B.obj) (hu.unit_spec ▸ (isUnit_zero_iff.1 hu))

/-! ### A colimit along maps that are no closed immersions -/

/-- Two copies of `Spec ℤ` glued along more and more primes, a filtered colimit of finite schemes,
are not ind-proper over the point: the gluing maps are no closed immersions. -/
theorem not_isIndProperOnReduced_gluedLines :
    ¬ IsIndProperOnReduced (toPoint (functorPrestack
      (colimit (gluedLines ⋙ Scheme.schemePoints (CommRingCat.of ℤ))))) := by
  intro hf
  let h := Scheme.schemePoints (CommRingCat.of ℤ)
  let S := (algSpec (CommRingCat.of ℤ)).obj (op ints.obj)
  obtain ⟨J, _, _, D, q, hD, hq, e₀, e, -, -, he, -⟩ := hf ints (toPoint (affine ints))
  obtain ⟨_, heX⟩ := exists_isEquivalenceOver_functorPrestack
    (Iso.refl (colimit (gluedLines ⋙ h))) (reducedFiniteType ℤ)
  obtain ⟨_, e', -, -, he', -⟩ := exists_indSchemePoints gluedLines ints heX (toPoint _)
    (toPoint (affine ints)) (Subcomplex.lift_ι _ _ : restrictedPointsMap (fibreProduct.snd
      (toPoint _) (toPoint _)) (reducedFiniteTypeAlgebras ℤ) ≫ _ = _) (identityRestrictedPoint ints)
    rfl rfl
  obtain ⟨i⟩ := InfinityCat.nonempty_iso_of_isEquivalenceOver_elements he he'
  have hS : IsProper S.hom :=
    have : IsIso S.hom := inferInstanceAs (IsIso (Spec.map (𝟙 (CommRingCat.of ℤ))))
    inferInstance
  have hp (a : J) : IsProper (D.obj a).hom :=
    Over.w (q.app a) ▸ MorphismProperty.comp_mem @IsProper _ _ (hq a) hS
  refine false_of_iso_gluedLines (fun _ h => h) D hD (fun a => (hp a).toIsSeparated)
    (i.hom ≫ Functor.whiskerLeft _
      (colimMap (Functor.whiskerRight (productDiagramFst gluedLines S) h))) fun B => ?_
  refine Function.Bijective.comp (g := (colimMap (Functor.whiskerRight
    (productDiagramFst gluedLines S) h)).app B.obj) ?_ (i.app B).toEquiv.bijective
  have hb := bijective_productDiagram gluedLines S B.obj
  have hs (s s' : (algSpec (CommRingCat.of ℤ)).obj (op B.obj) ⟶ S) : s = s' :=
    Over.OverMorphism.ext (specZIsTerminal.hom_ext _ _)
  refine ⟨fun x y e => hb.1 (Prod.ext e (hs _ _)), fun x => ?_⟩
  obtain ⟨y, hy⟩ := hb.2 (x, Over.homMk ((algSpec (CommRingCat.of ℤ)).obj (op B.obj)).hom
    (specZIsTerminal.hom_ext _ _))
  exact ⟨y, congrArg Prod.fst hy⟩

end DerivedGeometry.IndProperMapSanity

end
