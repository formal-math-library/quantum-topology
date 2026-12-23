import Canon.ClassicalLanglands.Picard.AbelJacobi
import Canon.ClassicalLanglands.Picard.TensorMap
import Canon.DerivedGeometry.AmpleSheaf.Sanity
import Canon.DerivedGeometry.ClassicalAmong.Extension.Sanity
import Canon.DerivedGeometry.ClassifyingStack.Sanity
import Canon.DerivedGeometry.PointPrestack.Sanity
import Canon.LanglandsStatement.RankOne.Poincare
import Canon.LanglandsStatement.RankOne.PoincareBundle
import Canon.Lemmas.ClassicalLanglands.ConstantPicardMap
import Canon.Lemmas.ClassicalLanglands.Picard.AffineLine
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.FieldPoints
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.TrivialTorus
import Canon.Lemmas.DerivedGeometry.CoherentSheavesIso
import Canon.Lemmas.DerivedGeometry.EmptyDMod
import Canon.Lemmas.DerivedGeometry.FibreProductRange
import Canon.Lemmas.DerivedGeometry.MappingPrestack.MappingFibrationPairs
import Canon.Lemmas.DerivedGeometry.QCohPullback
import Canon.Lemmas.DerivedGeometry.ToDeRham
import Canon.Lemmas.DerivedGeometry.ZeroSheafPoint
import Canon.Lemmas.InfinityCat.LocalAlongInjective
import Canon.Lemmas.InfinityCat.Operators.TensorIso
import Canon.Lemmas.InfinityCat.Operators.TensorUnique
import Canon.Lemmas.LanglandsTheory.RankOne.CyclicPicard.Eigen
import Canon.Lemmas.LanglandsTheory.PoincareCharacterisation
import Canon.Lemmas.LanglandsSpectral.RK1.PointDeRham
import Canon.Lemmas.LanglandsStatement.RankOne.AbelJacobiMapExists
import Canon.Lemmas.LanglandsStatement.RankOne.BasePoint
import Canon.Lemmas.LanglandsStatement.RankOne.ConstantSystem
import Canon.Lemmas.LanglandsStatement.RankOne.DegreeWeight
import Canon.Lemmas.LanglandsStatement.RankOne.EigenRestriction
import Canon.Lemmas.LanglandsStatement.RankOne.OtherPicardMaps
import Canon.Lemmas.LanglandsStatement.RankOne.PointLineBundle
import Canon.Lemmas.LanglandsStatement.RankOne.TrivialPoint
import Canon.Lemmas.LanglandsStatement.RankOne.WeilPairing
import Canon.Models.LanglandsTheory.SignLineBundle
import Canon.Lemmas.AdditionalLemmas.EigenLineBundle
import Canon.Lemmas.LanglandsStatement.RankOne.TensorMaps
import Canon.Lemmas.StatementNotions.RankOneTransform.PicardMaps

/-!
# Tests for Poincaré line bundles

**Generating line bundles.** On a prestack without points, and on the point over a field, the
structure sheaf generates the line bundles; the zero sheaf of the point does not.  Where the line
bundles form an infinite cyclic group a generator generates with both signs and every exponent, and
neither the structure sheaf nor the square of a generator does.

**Local systems.** The universal local system of a sheaf on the target is universal: every pullback
of the sheaf along a family of maps `X_dR ⟶ Z` is its pullback along a map to `LS`.  On trivial
local systems it gives back the sheaf.

**Poincaré bundles.**

* Example: for the trivial torus the structure sheaf is one, on every smooth projective curve.  For
  `𝔾ₘ` the existence is part of the theorem `LanglandsStatement.fourierTransform_rankOne`.
* For the classifying stack of `𝔾ₘ` they are those of `FurtherTheory.IsPoincareLineBundle`.
* The value at `O(x)` is the fibre of the local system at `x`, the value at the trivial line bundle
  is trivial, and values multiply.  On a curve this fixes the value at every line bundle, and with
  the trivial local systems a line bundle of degree `d` pairs to the `d`-th power of `L`.
* As in the Weil pairing of two line bundles, the value at `M(x)` is the value at `M` times the
  fibre of the local system at `x`, and the connection of the local system does not enter.
* All this is proved for bundles on `LS × Pic_dR`.  The value at `O(x)`, multiplicativity,
  uniqueness, the example and the non-examples are proved for line bundles without connection as
  well, on `Maps(X, Z) × Pic`, for both kinds at once.
* The two kinds agree on `LS × Pic`, where the connections on `X` and along `Pic` are forgotten:
  they have isomorphic values at every line bundle on the curve.
* Non-examples: the constant map in place of the Abel–Jacobi map, the first projection in place of
  the tensor product, a target that is no classifying stack or that of the square roots of unity, a
  line bundle that does not generate, the trivial bundle for a non-trivial `L`.  On the affine line,
  where every point is a principal divisor, only the trivial line bundle has a Poincaré bundle.

**Eigen line bundles.** The restriction of a Poincaré bundle to a local system is one.  In every
family its value at `M(x)` is the value at `M` times the fibre of the local system at `x`.
Non-examples: line bundles on `Pic_dR` that restrict to the local system and lack the Hecke
property, and line bundles that have it and do not restrict to the local system.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry DerivedGeometry.Prestack ClassicalLanglands
  DerivedGeometry.Prestack.ZeroOnPoint LanglandsStatement.RankOne InfinityCat.Operators

namespace LanglandsStatement.PoincareSanity

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- The sheaves on the product of the local systems and the de Rham Picard prestack of a curve. -/
abbrev KernelSheaf {k : Type u} [CommRing k] [Algebra ℚ k] (X : Over (Spec (CommRingCat.of k)))
    (Z : Prestack k) : Type (u + 1) :=
  (QCoh (prod (localSystems X Z) (picardPrestack X).deRham) : SSet.{u + 1}) _⦋0⦌

/-- The sheaves on the product of the line bundles and the Picard prestack of a curve. -/
abbrev BundleSheaf {k : Type u} [CommRing k] [Algebra ℚ k] (X : Over (Spec (CommRingCat.of k)))
    (Z : Prestack k) : Type (u + 1) :=
  (QCoh (prod (maps (schemePrestack X).toPrestack Z) (picardPrestack X).toPrestack) :
    SSet.{u + 1}) _⦋0⦌

/-- The spectrum of the ground ring. -/
abbrev ground (k : Type u) [CommRing k] : Over (Spec (CommRingCat.of k)) :=
  Over.mk (𝟙 (Spec (CommRingCat.of k)))

/-- The points of the Picard prestack of a curve, as maps of the prestack of `Spec k` to it. -/
abbrev PointMap {k : Type u} [CommRing k] (X : Over (Spec (CommRingCat.of k))) :=
  (schemePrestack (Over.mk (𝟙 (Spec (CommRingCat.of k))))).toBasedCategory ⥤ᵇ
    (picardPrestack X).toBasedCategory

/-- The sheaves on a curve with the ground ring as parameters. -/
abbrev CurveModules {k : Type u} [CommRing k] (X : Over (Spec (CommRingCat.of k))) :=
  (X ⊗ (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k))).left.Modules

/-- An Abel–Jacobi map is given by a line bundle inverse to the ideal of the diagonal. -/
private theorem exists_diagonal {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}
    {a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    (ha : IsDiagonalMap a) : ∃ L : (X ⊗ X).left.LineBundle,
      Nonempty (Scheme.Modules.tensorObj L.1
        (Scheme.Modules.idealModule (lift (𝟙 X) (𝟙 X)).left) ≅ SheafOfModules.unit _) ∧
      Nonempty (a ≅ LanglandsStatement.toPicardPrestack (LanglandsStatement.pointOfBundle L)) := by
  obtain ⟨L, hL, h, e⟩ := ha
  exact ⟨⟨L, hL⟩, h, e⟩

/-- The fourth of five conditions. -/
abbrev fourthCondition {Q A B C T E : Prop} (_ : Q = (A ∧ B ∧ C ∧ T ∧ E)) : Prop := T

/-- The condition on the tensor product map in the definition of a Poincaré bundle: its values at
pairs of line bundles are the tensor products, naturally in the pair.  It is read off from the
definition, where it depends on `m` alone. -/
abbrev IsTensorProductMap {k : Type u} [CommRing k] [Algebra ℚ k]
    {X : Over (Spec (CommRingCat.of k))}
    (m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory) : Prop :=
  fourthCondition (Q := IsPoincareBundle (structureSheaf (point k)) (constantPicardMap X) m
    (structureSheaf _)) rfl

/-- The values of a tensor product map are the tensor products. -/
theorem hasTensorValues {k : Type u} [CommRing k] [Algebra ℚ k]
    {X : Over (Spec (CommRingCat.of k))}
    {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    (hm : IsTensorProductMap m) : HasTensorValues m := by
  first
  | exact IsTensorMap.hasTensorValues hm
  | exact HasTensorValues.of_isTensorMap hm
  | exact fun _ => ⟨hm.choose _ _ _, hm.choose_spec.1 _ _ _⟩

/-- A tensor product map is isomorphic to the tensor product of the library. -/
theorem nonempty_iso_picardTensor {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}
    {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    (hm : Nonempty (m ≅ FurtherTheory.picardTensor X)) :
    Nonempty (m ≅ FurtherTheory.picardTensor X) :=
  hm

/-- The tensor product of the library is a tensor product map. -/
theorem isTensorMap_picardTensor {k : Type u} [CommRing k] [Algebra ℚ k]
    (X : Over (Spec (CommRingCat.of k))) :
    IsTensorProductMap (FurtherTheory.picardTensor X) := by
  first
  | exact FurtherTheory.isTensorMap_picardTensor X
  | exact ⟨fun _ _ _ => 𝟙 _, fun _ _ _ => IsHomLift.id rfl,
      fun _ _ _ _ _ _ _ _ _ => (Category.id_comp _).trans (Category.comp_id _).symm⟩

/-- The sheaf of a pullback is the pullback of the sheaf. -/
theorem pullback_val {X Y : Prestack k} (f : X ⟶ Y) (M : (QCoh Y : SSet.{u + 1}) _⦋0⦌) :
    ((underlyingPullback f).app (op ⦋0⦌) M).1 = (Prestack.pullback f).app (op ⦋0⦌) M.1 := rfl

/-- Two pullbacks in a row are the pullback along the composite. -/
theorem pullback_pullback {X Y Z : Prestack k} (f : X ⟶ Y) (g : Y ⟶ Z)
    (M : (QCoh Z : SSet.{u + 1}) _⦋0⦌) :
    (underlyingPullback f).app (op ⦋0⦌) ((underlyingPullback g).app (op ⦋0⦌) M) =
      (underlyingPullback (f ≫ g)).app (op ⦋0⦌) M := by
  rw [← NatTrans.comp_app_apply, (QCohSanity.underlyingPullback_comp f g).1]

/-- Pullback along an endomorphism of the point does nothing. -/
theorem pullback_point_self (f : point k ⟶ point k) (M : (QCoh (point k) : SSet.{u + 1}) _⦋0⦌) :
    (underlyingPullback f).app (op ⦋0⦌) M = M := by
  obtain rfl : f = 𝟙 _ := PointPrestackSanity.map_unique _ _
  refine Subtype.ext ?_
  rw [pullback_val, QCohSanity.pullback_id]
  rfl

/-- The structure sheaf pulls back to the structure sheaf. -/
theorem pullback_unit {X Y : Prestack k} (f : X ⟶ Y) :
    (underlyingPullback f).app (op ⦋0⦌) (structureSheaf Y) = structureSheaf X :=
  Subtype.ext ((pullback_val f _).trans (pullback_structureSheaf f))

/-- If an object with a left inverse has one endomorphism then a unit has one. -/
theorem subsingleton_end_of_isTensorOf_right {C : SymmetricMonoidalInfinityCategory.{u}}
    {x y o : (underlying C.proj : SSet.{u}) _⦋0⦌} {t : C.total _⦋0⦌}
    (h : InfinityCat.IsTensorOf C.proj ![y.1, x.1] t) (h₁ : InfinityCat.IsTensorOf C.proj ![] t)
    (ho : InfinityCat.IsTensorOf C.proj ![] o.1) [Subsingleton (hoObj x ⟶ hoObj x)] :
    Subsingleton (hoObj o ⟶ hoObj o) := by
  obtain ⟨w, -, e, he, hpe⟩ := id h₁
  have := (Operators.isStronglyCocartesian_edgeClass (FinPtd.fold.{u} 0) e he hpe).toIsHomLift
  have ht := IsHomLift.codomain_eq (homotopyIndex C.proj) (FinPtd.fold.{u} 0)
    (Operators.edgeClass C e)
  obtain ⟨a⟩ := Operators.nonempty_iso_tensor_of_isTensorOf h ht
  obtain ⟨b⟩ := Operators.nonempty_iso_unit_of_isTensorOf h₁ ht
  obtain ⟨c⟩ := Operators.nonempty_iso_unit_of_isTensorOf ho (Operators.underlyingColour o).2
  have hF : ∀ z : (underlying C.proj : SSet.{u}) _⦋0⦌,
      (Operators.underlyingColour z ⟶ Operators.underlyingColour z) ≃
        (hoObj z ⟶ hoObj z) := fun z =>
    (Functor.FullyFaithful.ofFullyFaithful (Operators.underlyingToColours C)).homEquiv.symm
  have : Subsingleton (Operators.underlyingColour x ⟶ Operators.underlyingColour x) :=
    (hF x).subsingleton
  have := Operators.subsingleton_end_unit (a.symm ≪≫ b)
  have : Subsingleton (Operators.underlyingColour o ⟶ Operators.underlyingColour o) :=
    (c.homCongr c).subsingleton
  exact (hF o).symm.subsingleton

/-- The zero sheaf has no inverse on the point. -/
theorem not_hasUnitTensor_zeroSheaf [Nontrivial k] {M : (QCoh (point k) : SSet.{u + 1}) _⦋0⦌}
    (hM : IsConnectiveSheaf (point k) M) :
    ¬ HasUnitTensor (point k) (zeroSheaf (point k)) M := fun ⟨o, h, h₀⟩ =>
  AmpleSheafSanity.not_isLineBundle_zeroSheaf
    ⟨AmpleSheafSanity.isConnectiveSheaf_zeroSheaf _, M, hM, o, h, h₀⟩

/-- The zero sheaf is no inverse of a sheaf on the point. -/
theorem not_hasUnitTensor_zeroSheaf_right [Nontrivial k]
    (M : (QCoh (point k) : SSet.{u + 1}) _⦋0⦌) :
    ¬ HasUnitTensor (point k) M (zeroSheaf (point k)) := by
  rintro ⟨t, ht, ht₀⟩
  have := quasicategory_dgAlgebra k
  let R := groundSemifree k
  let y := AmpleSheafSanity.groundDGPoint k
  let C : SymmetricMonoidalInfinityCategory :=
    ⟨Mod (algebraVertex R), modProj (algebraVertex R), isSymmetricMonoidal_modProj R⟩
  have hF : IsSymMonFunctor (qcohProj (point k)) C.proj (evaluation _ y) :=
    isSymMonFunctor_evaluation (isCoCartesianFamily_moduleFamilyProj k) _ y
  let z : (underlying C.proj : SSet.{u + 1}) _⦋0⦌ := moduleObject R (zeroSemifree R)
  let m : (underlying C.proj : SSet.{u + 1}) _⦋0⦌ :=
    (underlyingEvaluation _ y).app (op ⦋0⦌) M
  have : Subsingleton (hoObj z ⟶ hoObj z) := subsingleton_end_zero
  refine not_subsingleton_end_ground (subsingleton_end_of_isTensorOf_right (C := C) (x := z)
    (y := m) (o := moduleObject R (SemifreeModule.unit R.1.obj))
    ((congrArg (fun x => InfinityCat.IsTensorOf C.proj x _) ?_).mp (ht.map hF))
    ((congrArg (fun x => InfinityCat.IsTensorOf C.proj x _) (funext fun i => i.elim0)).mp
      (ht₀.map hF))
    ((AmpleSheafSanity.isTensorOf_empty_iff _ _).2 (isUnitVertex_unitObject R)))
  funext i
  fin_cases i
  · rfl
  · exact Subtype.ext ((evaluation_zeroSheaf _ y).trans
      ((CoherentNerve.eq_vertexOf_obj (C := (moduleTuples k).Obj) _).trans
        (CoherentNerve.eq_vertexOf_obj (C := (moduleTuples k).Obj) z.1.1).symm))

/-! ### Generating line bundles -/

/-- Example: on a prestack without points the structure sheaf generates. -/
theorem isGeneratingLineBundle_of_isEmpty (Z : Prestack k) (hZ : ∀ n, IsEmpty (Z.points _⦋n⦌)) :
    IsGeneratingLineBundle Z (structureSheaf Z) := by
  refine ⟨AmpleSheafSanity.isLineBundle_structureSheaf Z, fun M _ =>
    ⟨0, structureSheaf Z, AmpleSheafSanity.isPowerOf_structureSheaf Z 0, Or.inl ?_⟩⟩
  obtain rfl : M = structureSheaf Z := Subtype.ext
    ((QCohSanity.existsUnique_vertex_of_isEmpty Z hZ _).unique
      ((QCohSanity.mem_QCoh_iff Z _).1 M.2)
      ((QCohSanity.mem_QCoh_iff Z _).1 (structureSheaf Z).2))
  exact ⟨Iso.refl _⟩

/-- Non-example: the zero sheaf of the point does not generate. -/
theorem not_isGeneratingLineBundle_zeroSheaf [Nontrivial k] :
    ¬ IsGeneratingLineBundle (point k) (zeroSheaf (point k)) := fun h =>
  AmpleSheafSanity.not_isLineBundle_zeroSheaf h.1

/-- If every line bundle is trivial then every line bundle generates. -/
theorem isGeneratingLineBundle_structureSheaf_of_forall_iso (Z : Prestack k)
    (h : ∀ M, IsLineBundle Z M → Nonempty (hoObj M ≅ hoObj (structureSheaf Z))) :
    IsGeneratingLineBundle Z (structureSheaf Z) :=
  ⟨AmpleSheafSanity.isLineBundle_structureSheaf Z, fun M hM =>
    ⟨1, structureSheaf Z, AmpleSheafSanity.isPowerOf_structureSheaf Z 1, Or.inl (h M hM)⟩⟩

/-- Over a characteristic zero field every line bundle on the point is the first power of the
structure sheaf, which therefore generates. -/
theorem isGeneratingLineBundle_structureSheaf_point {F : Type u} [Field F] [CharZero F] :
    IsGeneratingLineBundle (point F) (structureSheaf (point F)) := by
  refine ⟨AmpleSheafSanity.isLineBundle_structureSheaf _, fun M hM => ?_⟩
  exact ⟨1, _, AmpleSheafSanity.isPowerOf_structureSheaf _ 1,
    Or.inl (nonempty_iso_structureSheaf_point M hM)⟩

/-! ### Local systems of rank one -/

variable {X : Over (Spec (CommRingCat.of k))}

/-- With values in the point the universal bundle is constant. -/
theorem universalBundle_point (L : (QCoh (point k) : SSet.{u + 1}) _⦋0⦌) :
    universalBundle (X := X) L = (underlyingPullback (toPoint _)).app (op ⦋0⦌) L :=
  congrArg (fun f => (underlyingPullback f).app (op ⦋0⦌) L) (PointPrestackSanity.map_unique _ _)

/-- With values in the point the bundle of a point of `LS` is constant. -/
theorem bundleOfPoint_point (L : (QCoh (point k) : SSet.{u + 1}) _⦋0⦌)
    (σ : point k ⟶ localSystems X (point k)) :
    bundleOfPoint L σ = (underlyingPullback (toPoint _)).app (op ⦋0⦌) L := by
  refine (congrArg _ (universalBundle_point L)).trans ((pullback_pullback _ _ L).trans ?_)
  exact congrArg (fun f => (underlyingPullback f).app (op ⦋0⦌) L)
    (PointPrestackSanity.map_unique _ _)

/-- The local system of the point given by a map `X_dR ⟶ Z` is the pullback along the map. -/
theorem bundleOfPoint_pointOfSystem {Z : Prestack k} (L : (QCoh Z : SSet.{u + 1}) _⦋0⦌)
    (f : schemeDeRham X ⟶ Z) :
    bundleOfPoint L (pointOfSystem f) = (underlyingPullback f).app (op ⦋0⦌) L :=
  (pullback_pullback _ _ L).trans
    (congrArg (fun g : schemeDeRham X ⟶ Z => (underlyingPullback g).app (op ⦋0⦌) L)
      (lift_pointOfSystem_eval f))

/-- The universal bundle of the structure sheaf is the structure sheaf. -/
theorem universalBundle_structureSheaf (Z : Prestack k) :
    universalBundle (X := X) (structureSheaf Z) = structureSheaf _ :=
  pullback_unit _

/-- The universal bundle and the bundle of each point of a line bundle are line bundles. -/
theorem isLineBundle_universalBundle {Z : Prestack k} {L : (QCoh Z : SSet.{u + 1}) _⦋0⦌}
    (hL : IsLineBundle Z L) (σ : point k ⟶ localSystems X Z) :
    IsLineBundle _ (universalBundle (X := X) L) ∧ IsLineBundle _ (bundleOfPoint L σ) :=
  ⟨AmpleSheafSanity.isLineBundle_pullback Z _ hL,
    AmpleSheafSanity.isLineBundle_pullback _ _ (AmpleSheafSanity.isLineBundle_pullback Z _ hL)⟩

/-- The zero sheaf gives bundles that are not isomorphic to line bundles, if the de Rham
prestack of the scheme has a section. -/
theorem isEmpty_iso_bundleOfPoint_zero [Nontrivial k] (s : point k ⟶ schemeDeRham X)
    (σ : point k ⟶ localSystems X (point k))
    {M : (QCoh (schemeDeRham X) : SSet.{u + 1}) _⦋0⦌} (hM : IsLineBundle _ M) :
    IsEmpty (hoObj M ≅ hoObj (bundleOfPoint (zeroSheaf (point k)) σ)) := by
  refine ⟨fun i => (isEmpty_iso_zeroSheaf s hM).false ?_⟩
  have h : (underlyingPullback s).app (op ⦋0⦌) (bundleOfPoint (zeroSheaf (point k)) σ) =
      zeroSheaf (point k) :=
    (congrArg _ (bundleOfPoint_point _ σ)).trans
      ((pullback_pullback _ _ _).trans (pullback_point_self _ _))
  have h' := map_iso (underlyingPullback s) ⟨i⟩
  rw [h] at h'
  exact h'.some

/-- Non-example: the universal bundle of the zero sheaf is no line bundle. -/
theorem not_isLineBundle_universalBundle_zero [Nontrivial k] (s : point k ⟶ schemeDeRham X)
    (σ : point k ⟶ localSystems X (point k)) :
    ¬ IsLineBundle _ (universalBundle (X := X) (zeroSheaf (point k))) := fun h =>
  (isEmpty_iso_bundleOfPoint_zero s σ
    (AmpleSheafSanity.isLineBundle_pullback _ (prod.lift (toPoint _ ≫ σ) (𝟙 _)) h)).false
      (Iso.refl _)

/-- Non-example: for the zero sheaf the bundle at a point is no line bundle. -/
theorem exists_bundleOfPoint_not_isLineBundle [Nontrivial k] :
    ∃ σ : point k ⟶ localSystems (Over.mk (𝟙 (Spec (CommRingCat.of k)))) (point k),
      ¬ IsLineBundle _ (bundleOfPoint (zeroSheaf (point k)) σ) := by
  obtain ⟨σ⟩ := BasePoint.nonempty_point_localSystems (Over.mk (𝟙 (Spec (CommRingCat.of k))))
  exact ⟨σ, fun h =>
    (isEmpty_iso_bundleOfPoint_zero (BasePoint.baseSection k) σ h).false (Iso.refl _)⟩

variable (a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory)

/-- Example: with values in the point the structure sheaf is an eigen line bundle. -/
theorem isEigenLineBundle_structureSheaf
    (m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory)
    (σ : point k ⟶ localSystems X (point k)) :
    IsEigenLineBundle (structureSheaf (point k)) a m σ (structureSheaf _) := by
  have key : ∀ {W : Prestack k} {x y z : (QCoh W : SSet.{u + 1}) _⦋0⦌},
      x = structureSheaf W → y = structureSheaf W → z = structureSheaf W →
        InfinityCat.IsTensorOf (qcohProj W) ![x.1, y.1] z.1 := by
    intro W x y z hx hy hz
    subst hx hy hz
    refine (congrArg (fun x => InfinityCat.IsTensorOf (qcohProj _) x _) ?_).mp
      (AmpleSheafSanity.isPowerOf_structureSheaf _ 2)
    funext i
    fin_cases i <;> rfl
  have hb : bundleOfPoint (structureSheaf (point k)) σ = structureSheaf _ :=
    (bundleOfPoint_point _ σ).trans (pullback_unit _)
  refine ⟨AmpleSheafSanity.isLineBundle_structureSheaf _, ⟨eqToIso (congrArg hoObj ?_)⟩, ?_⟩
  · exact (pullback_unit _).trans hb.symm
  · refine key ?_ (pullback_unit _) (pullback_unit _)
    exact (congrArg _ hb).trans (pullback_unit _)

/-- Non-example: for the zero sheaf no sheaf is an eigen line bundle. -/
theorem not_isEigenLineBundle_zero [Nontrivial k]
    (m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory)
    (s : point k ⟶ schemeDeRham X)
    (σ : point k ⟶ localSystems X (point k))
    (d : (QCoh (picardPrestack X).deRham : SSet.{u + 1}) _⦋0⦌) :
    ¬ IsEigenLineBundle (zeroSheaf (point k)) a m σ d := by
  rintro ⟨hd, ⟨i⟩, -⟩
  exact (isEmpty_iso_bundleOfPoint_zero s σ
    (AmpleSheafSanity.isLineBundle_pullback _ _ hd)).false i

/-- Non-example: on `Spec k`, with the constant map to its Picard prestack, no point of `LS` has an
eigen line bundle for the zero sheaf. -/
theorem not_isEigenLineBundle_base [Nontrivial k]
    (m : (picardSquare (Over.mk (𝟙 (Spec (CommRingCat.of k))))).toBasedCategory ⥤ᵇ
      (picardPrestack (Over.mk (𝟙 (Spec (CommRingCat.of k))))).toBasedCategory)
    (σ : point k ⟶ localSystems (Over.mk (𝟙 (Spec (CommRingCat.of k)))) (point k))
    (d : (QCoh (picardPrestack (Over.mk (𝟙 (Spec (CommRingCat.of k))))).deRham :
      SSet.{u + 1}) _⦋0⦌) :
    ¬ IsEigenLineBundle (zeroSheaf (point k))
      (constantPicardMap (Over.mk (𝟙 (Spec (CommRingCat.of k))))) m σ d :=
  not_isEigenLineBundle_zero _ m (BasePoint.baseSection k) σ d

/-! ### A non-trivial line bundle -/

section NontrivialLineBundle

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Z : Prestack k}
  {X : Over (Spec (CommRingCat.of k))}

/-- Up to isomorphism a power of the structure sheaf, and a sheaf inverse to it, is itself. -/
theorem nonempty_iso_structureSheaf_of_isPowerOf {n : ℕ} {M t : (QCoh Z : SSet.{u + 1}) _⦋0⦌}
    (ht : IsPowerOf (qcohProj Z) n (structureSheaf Z).1 t.1)
    (h : Nonempty (hoObj M ≅ hoObj t) ∨ HasUnitTensor Z M t) :
    Nonempty (hoObj M ≅ hoObj (structureSheaf Z)) := by
  have := quasicategory_dgAlgebra k
  let C : SymmetricMonoidalInfinityCategory.{u + 1} := ⟨_, qcohProj Z,
    isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) Z⟩
  have := isEquivalence_underlyingToColours C
  obtain ⟨c⟩ := nonempty_iso_of_isTensorOf (C := C) ht
    (AmpleSheafSanity.isPowerOf_structureSheaf Z n) (underlyingColour (C := C) t).2
    (underlyingColour (C := C) (structureSheaf Z)).2
  rcases h with ⟨⟨i⟩⟩ | ⟨o, ho, ho₀⟩
  · exact ⟨i ≪≫ (underlyingToColours C).preimageIso c⟩
  obtain ⟨w, -, e, he, hpe⟩ := id ho₀
  have := (isStronglyCocartesian_edgeClass (C := C) (FinPtd.fold.{u + 1} 0) e he hpe).toIsHomLift
  have hT := IsHomLift.codomain_eq (homotopyIndex C.proj) (FinPtd.fold.{u + 1} 0) (edgeClass C e)
  obtain ⟨a⟩ := nonempty_iso_tensor_of_isTensorOf (C := C) (x := M) (y := t) ho hT
  obtain ⟨b⟩ := nonempty_iso_unit_of_isTensorOf (C := C) ho₀ hT
  obtain ⟨d⟩ := nonempty_iso_unit_of_isTensorOf (C := C)
    ((AmpleSheafSanity.isTensorOf_empty_iff _ _).2 (isUnitVertex_structureSheaf Z))
    (underlyingColour (C := C) (structureSheaf Z)).2
  exact ⟨(underlyingToColours C).preimageIso
    ((ρ_ _).symm ≪≫ whiskerLeftIso _ (c ≪≫ d).symm ≪≫ a.symm ≪≫ b ≪≫ d.symm)⟩

/-- Non-example: where a line bundle is not trivial the trivial bundle does not generate. -/
theorem not_isGeneratingLineBundle_structureSheaf {L : (QCoh Z : SSet.{u + 1}) _⦋0⦌}
    (hL : IsLineBundle Z L) (hne : IsEmpty (hoObj L ≅ hoObj (structureSheaf Z))) :
    ¬ IsGeneratingLineBundle Z (structureSheaf Z) := fun h =>
  have ⟨_, _, ht, h'⟩ := h.2 L hL
  hne.false (nonempty_iso_structureSheaf_of_isPowerOf ht h').some

/-- On the family over `Z` of trivial local systems the universal one restricts to `L` at every
point of `X`. -/
theorem exists_pullback_universalBundle_eq (L : (QCoh Z : SSet.{u + 1}) _⦋0⦌)
    (s : point k ⟶ schemeDeRham X) :
    ∃ φ : Z ⟶ prod (localSystems X Z) (schemeDeRham X),
      (underlyingPullback φ).app (op ⦋0⦌) (universalBundle L) = L := by
  obtain ⟨c, hc⟩ := exists_constantFamily X Z
  refine ⟨prod.lift c (toPoint Z ≫ s), ?_⟩
  refine (pullback_pullback _ _ L).trans ?_
  have h := hc (𝟙 Z) (toPoint Z ≫ s)
  rw [Category.id_comp] at h
  exact (congrArg (fun f => (underlyingPullback f).app (op ⦋0⦌) L) h).trans
    (congrArg (fun φ => φ.app (op ⦋0⦌) L) (underlyingPullback_refl Z))

/-- The universal property: every family of maps `X_dR ⟶ Z` over a prestack `W` comes from a map
`W ⟶ LS`, along which the universal local system of each sheaf is its pullback. -/
theorem exists_map_forall_pullback_universalBundle {W : Prestack k}
    (f : prod W (schemeDeRham X) ⟶ Z) :
    ∃ g : W ⟶ localSystems X Z, ∀ L : (QCoh Z : SSet.{u + 1}) _⦋0⦌,
      (underlyingPullback (prod.map g (𝟙 (schemeDeRham X)))).app (op ⦋0⦌) (universalBundle L) =
        (underlyingPullback f).app (op ⦋0⦌) L := by
  obtain ⟨e, he⟩ := mappingFibration.exists_uncurry_eq (N := (schemeDeRham X).obj) W.property f.hom
  refine ⟨ObjectProperty.homMk e, fun L => (pullback_pullback _ _ L).trans
    (congrArg (fun g => (underlyingPullback g).app (op ⦋0⦌) L)
      (ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)))⟩
  exact congrArg CommaMorphism.left he

/-- For line bundles: the families of sheaves on `X_dR` that are pullbacks of `L` along maps to `Z`
are the pullbacks of the universal one along maps to `LS`.  For `Z = pt/𝔾ₘ` they are the families of
line bundles with connection. -/
theorem exists_pullback_universalBundle_iso_iff {W : Prestack k} (L : (QCoh Z : SSet.{u + 1}) _⦋0⦌)
    (E : (QCoh (prod W (schemeDeRham X)) : SSet.{u + 1}) _⦋0⦌) :
    (∃ g : W ⟶ localSystems X Z, Nonempty (hoObj ((underlyingPullback
      (prod.map g (𝟙 (schemeDeRham X)))).app (op ⦋0⦌) (universalBundle L)) ≅ hoObj E)) ↔
      ∃ f : prod W (schemeDeRham X) ⟶ Z,
        Nonempty (hoObj ((underlyingPullback f).app (op ⦋0⦌) L) ≅ hoObj E) := by
  refine ⟨fun ⟨g, h⟩ => ⟨_, (show (underlyingPullback _).app _ (universalBundle L) = _ from
    pullback_pullback _ _ L) ▸ h⟩, fun ⟨f, h⟩ => ?_⟩
  obtain ⟨g, hg⟩ := exists_map_forall_pullback_universalBundle f
  exact ⟨g, (hg L).symm ▸ h⟩

/-- So the local systems of the points of `LS` are the pullbacks of `L` along maps `X_dR ⟶ Z`. -/
theorem exists_bundleOfPoint_iso_iff (L : (QCoh Z : SSet.{u + 1}) _⦋0⦌)
    (E : (QCoh (schemeDeRham X) : SSet.{u + 1}) _⦋0⦌) :
    (∃ σ : point k ⟶ localSystems X Z, Nonempty (hoObj (bundleOfPoint L σ) ≅ hoObj E)) ↔
      ∃ f : schemeDeRham X ⟶ Z,
        Nonempty (hoObj ((underlyingPullback f).app (op ⦋0⦌) L) ≅ hoObj E) :=
  ⟨fun ⟨σ, h⟩ => ⟨_, (show bundleOfPoint L σ = _ from pullback_pullback _ _ L) ▸ h⟩,
    fun ⟨f, h⟩ => ⟨pointOfSystem f, (bundleOfPoint_pointOfSystem L f).symm ▸ h⟩⟩

/-- Example: the universal local system of a non-trivial line bundle is non-trivial. -/
theorem isEmpty_iso_universalBundle_structureSheaf {L : (QCoh Z : SSet.{u + 1}) _⦋0⦌}
    (hne : IsEmpty (hoObj L ≅ hoObj (structureSheaf Z))) (s : point k ⟶ schemeDeRham X) :
    IsEmpty (hoObj (structureSheaf _) ≅ hoObj (universalBundle (X := X) L)) := by
  refine ⟨fun i => ?_⟩
  obtain ⟨φ, hφ⟩ := exists_pullback_universalBundle_eq L s
  obtain ⟨j⟩ := map_iso (underlyingPullback φ) ⟨i⟩
  rw [hφ, pullback_unit] at j
  exact hne.false j.symm

variable {a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
  {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
  {L : (QCoh Z : SSet.{u + 1}) _⦋0⦌}
  {P : (QCoh (prod (localSystems X Z) (picardPrestack X).deRham) : SSet.{u + 1}) _⦋0⦌}

/-- The universal local systems of two sheaves are isomorphic only if the sheaves are: on trivial
local systems they give the sheaves back. -/
theorem nonempty_iso_of_universalBundle {L' : (QCoh Z : SSet.{u + 1}) _⦋0⦌}
    (s : point k ⟶ schemeDeRham X)
    (h : Nonempty (hoObj (universalBundle (X := X) L) ≅ hoObj (universalBundle (X := X) L'))) :
    Nonempty (hoObj L ≅ hoObj L') := by
  obtain ⟨c, hc⟩ := exists_constantFamily X Z
  have key : ∀ M : (QCoh Z : SSet.{u + 1}) _⦋0⦌,
      (underlyingPullback (prod.lift c (toPoint Z ≫ s))).app (op ⦋0⦌)
        (universalBundle (X := X) M) = M := fun M => by
    have h := hc (𝟙 Z) (toPoint Z ≫ s)
    rw [Category.id_comp] at h
    exact (pullback_pullback _ _ M).trans ((congrArg (fun f => (underlyingPullback f).app
      (op ⦋0⦌) M) h).trans (congrArg (fun φ => φ.app (op ⦋0⦌) M) (underlyingPullback_refl Z)))
  have h' := map_iso (underlyingPullback (prod.lift c (toPoint Z ≫ s))) h
  rwa [key, key] at h'

variable [Quasicategory (DGAlgebra k)]

/-- The class of a sheaf in the monoid of isomorphism classes. -/
abbrev classOf {Y : Prestack k} (M : (QCoh Y : SSet.{u + 1}) _⦋0⦌) :=
  toSkeleton (underlyingColour (C := ⟨(QCohTensor Y : SSet.{u + 1}), qcohProj Y,
    isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) Y⟩) M)

/-- Two sheaves are inverse to each other exactly if their classes have product `1`. -/
theorem hasUnitTensor_iff {Y : Prestack k} (M N : (QCoh Y : SSet.{u + 1}) _⦋0⦌) :
    HasUnitTensor Y M N ↔ classOf M * classOf N = 1 := by
  let C : SymmetricMonoidalInfinityCategory.{u + 1} :=
    ⟨(QCohTensor Y : SSet.{u + 1}), qcohProj Y,
      isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) Y⟩
  have hO := (AmpleSheafSanity.isTensorOf_empty_iff _ _).2 (isUnitVertex_structureSheaf Y)
  obtain ⟨d⟩ := nonempty_iso_unit_of_isTensorOf (C := C) hO
    (underlyingColour (C := C) (structureSheaf Y)).2
  refine ⟨fun ⟨o, ho, ho₀⟩ => ?_, fun h => ?_⟩
  · obtain ⟨w, -, e, he, hpe⟩ := id ho₀
    have := (isStronglyCocartesian_edgeClass (C := C) (FinPtd.fold.{u + 1} 0) e he hpe).toIsHomLift
    have hT := IsHomLift.codomain_eq (homotopyIndex C.proj) (FinPtd.fold.{u + 1} 0) (edgeClass C e)
    obtain ⟨a⟩ := nonempty_iso_tensor_of_isTensorOf (C := C) (x := M) (y := N) ho hT
    obtain ⟨b⟩ := nonempty_iso_unit_of_isTensorOf (C := C) ho₀ hT
    exact (Skeleton.toSkeleton_tensorObj _ _).symm.trans (Quotient.sound ⟨a.symm ≪≫ b⟩)
  · obtain ⟨i⟩ := Quotient.exact ((Skeleton.toSkeleton_tensorObj _ _).trans h)
    exact ⟨_, (InfinityCat.Operators.isTensorOf_pair_iff (C := C)).2
      ⟨(show underlyingColour (C := C) (structureSheaf Y) ≅ 𝟙_ _ from d) ≪≫ i.symm⟩, hO⟩

/-- The sheaves with class `1` are the trivial ones. -/
theorem classOf_eq_one_iff {Y : Prestack k} {M : (QCoh Y : SSet.{u + 1}) _⦋0⦌} :
    classOf M = 1 ↔ Nonempty (hoObj M ≅ hoObj (structureSheaf Y)) := by
  let C : SymmetricMonoidalInfinityCategory.{u + 1} :=
    ⟨(QCohTensor Y : SSet.{u + 1}), qcohProj Y,
      isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) Y⟩
  obtain ⟨d⟩ := nonempty_iso_unit_of_isTensorOf (C := C)
    ((AmpleSheafSanity.isTensorOf_empty_iff _ _).2 (isUnitVertex_structureSheaf Y))
    (underlyingColour (C := C) (structureSheaf Y)).2
  have := isEquivalence_underlyingToColours C
  refine ⟨fun h => ?_, fun ⟨i⟩ => Quotient.sound ⟨(underlyingToColours C).mapIso i ≪≫ d⟩⟩
  obtain ⟨i⟩ := Quotient.exact h
  exact ⟨(underlyingToColours C).preimageIso (i ≪≫ d.symm)⟩

/-- An inverse of an eigen line bundle restricts to an inverse of the local system. -/
theorem hasUnitTensor_restrict_of_inverse
    {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    {σ : point k ⟶ localSystems X Z}
    {d d' : (QCoh (picardPrestack X).deRham : SSet.{u + 1}) _⦋0⦌}
    (hd : IsEigenLineBundle L a m σ d) (h : HasUnitTensor _ d d') :
    HasUnitTensor (schemeDeRham X) ((underlyingPullback
      (ClassicalPrestack.deRhamMap a : schemeDeRham X ⟶ _)).app (op ⦋0⦌) d')
      (bundleOfPoint L σ) := by
  let f : schemeDeRham X ⟶ _ := ClassicalPrestack.deRhamMap a
  let r := (underlyingPullback f).app (op ⦋0⦌) d
  let r' := (underlyingPullback f).app (op ⦋0⦌) d'
  have hr : HasUnitTensor _ r r' := by
    obtain ⟨o, ho, ho₀⟩ := h
    have hF := isSymMonFunctor_pullback (isCoCartesianFamily_moduleFamilyProj k) f
    refine ⟨(Prestack.pullback f).app _ o, ?_, (congrArg
      (fun z => InfinityCat.IsTensorOf (qcohProj _) z _) (funext fun i => i.elim0)).mp (ho₀.map hF)⟩
    refine (congrArg (fun z => InfinityCat.IsTensorOf (qcohProj _) z _) ?_).mp (ho.map hF)
    funext i
    fin_cases i <;> rfl
  rw [hasUnitTensor_iff] at hr
  obtain ⟨i⟩ := hd.2.1
  have hi : classOf r = classOf (bundleOfPoint L σ) :=
    Quotient.sound ⟨(underlyingToColours _).mapIso i⟩
  exact (hasUnitTensor_iff _ _).2
    ((mul_comm _ _).trans ((congrArg (fun x => x * classOf r') hi.symm).trans hr))

end NontrivialLineBundle

/-! ### Poincaré bundles: examples and values -/

section PoincareBundle

variable {k : Type u} [CommRing k] [Algebra ℚ k] {X : Over (Spec (CommRingCat.of k))}
  {Z : Prestack k} {L : (QCoh Z : SSet.{u + 1}) _⦋0⦌}
  {a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
  {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
  {P : KernelSheaf X Z}

/-- The laws of a Poincaré bundle without the conditions on the torus and on the maps. -/
theorem hasPoincareLaws (hP : IsPoincareBundle L a m P) : HasPoincareLaws L a m P :=
  hP.2.2.2.2

/-- On `LS × Pic_dR` the laws of a Poincaré bundle are those of `HasPoincareLaws`. -/
theorem isPoincareBundle_iff_hasPoincareLaws : IsPoincareBundle L a m P ↔
    (∃ (Λ : Type) (_ : AddCommGroup Λ) (_ : Module.Free ℤ Λ) (_ : Module.Finite ℤ Λ)
        (η : classifyingPoints k (AddMonoidAlgebra k Λ) ⟶ Z.obj),
      IsClassifyingStack k (AddMonoidAlgebra k Λ) η) ∧
      IsGeneratingLineBundle Z L ∧ IsDiagonalMap a ∧
      IsTensorProductMap m ∧ HasPoincareLaws L a m P :=
  Iff.rfl

/-- Example: for the trivial torus over a field of characteristic zero all local systems of rank one
are trivial, and the structure sheaf is a Poincaré bundle for every scheme with an Abel–Jacobi map.
-/
theorem isPoincareBundle_structureSheaf {F : Type u} [Field F] [CharZero F]
    {X : Over (Spec (CommRingCat.of F))}
    {a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    (ha : IsDiagonalMap a) (hm : IsTensorProductMap m) :
    IsPoincareBundle (structureSheaf (point F)) a m (structureSheaf _) := by
  refine ⟨⟨PUnit, inferInstance, inferInstance, inferInstance, _,
    isClassifyingStack_trivialTorus F⟩, isGeneratingLineBundle_structureSheaf_point, ha, hm,
    AmpleSheafSanity.isLineBundle_structureSheaf _, ?_, ?_⟩
  · exact ⟨eqToIso (congrArg hoObj
      ((pullback_unit _).trans (universalBundle_structureSheaf (point F)).symm))⟩
  · simp only [pullback_unit]
    refine (congrArg (fun x => InfinityCat.IsTensorOf (qcohProj _) x _) ?_).mp
      (AmpleSheafSanity.isPowerOf_structureSheaf _ 2)
    funext i
    fin_cases i <;> rfl

/-- A Poincaré bundle is a line bundle, and so is its restriction to each point of `LS`. -/
theorem isLineBundle_of_isPoincareBundle (h : IsPoincareBundle L a m P)
    (σ : point k ⟶ localSystems X Z) :
    IsLineBundle _ ((underlyingPullback (prod.lift (toPoint _ ≫ σ) (𝟙 _))).app (op ⦋0⦌) P) :=
  AmpleSheafSanity.isLineBundle_pullback _ _ (hasPoincareLaws h).1

omit [Algebra ℚ k] in
/-- A map to a product after another map. -/
theorem comp_lift {V W A B : Prestack k} (g : V ⟶ W) (f : W ⟶ A) (h : W ⟶ B) :
    g ≫ prod.lift f h = prod.lift (g ≫ f) (g ≫ h) :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext (Limits.pullback.hom_ext
    ((Category.assoc _ _ _).trans ((congrArg (Hom.points g ≫ ·)
      (Limits.pullback.lift_fst _ _ _)).trans (Limits.pullback.lift_fst _ _ _).symm))
    ((Category.assoc _ _ _).trans ((congrArg (Hom.points g ≫ ·)
      (Limits.pullback.lift_snd _ _ _)).trans (Limits.pullback.lift_snd _ _ _).symm))))

/-- **The value at `O(x)`**: a Poincaré bundle pairs the local system of a map `f : X_dR ⟶ Z` with
the line bundle `O(x)` of a point `x` to the fibre of the local system `f^* L` at `x`. -/
theorem nonempty_iso_value_point (hP : IsPoincareBundle L a m P) (f : schemeDeRham X ⟶ Z)
    (x : point k ⟶ schemeDeRham X) :
    Nonempty (hoObj ((underlyingPullback (prod.lift (pointOfSystem f)
        (x ≫ ClassicalPrestack.deRhamMap a))).app (op ⦋0⦌) P) ≅
      hoObj ((underlyingPullback x).app (op ⦋0⦌) ((underlyingPullback f).app (op ⦋0⦌) L))) := by
  obtain ⟨e⟩ := (hasPoincareLaws hP).nonempty_iso_familyValue_abelJacobi (pointOfSystem f) x
  refine ⟨e ≪≫ eqToIso (congrArg hoObj ?_)⟩
  refine (congrArg (fun g : point k ⟶ Z => (underlyingPullback g).app (op ⦋0⦌) L) ?_).trans
    (pullback_pullback x f L).symm
  have h : prod.lift (pointOfSystem f) x =
      x ≫ prod.lift (toPoint (schemeDeRham X) ≫ pointOfSystem f) (𝟙 (schemeDeRham X)) := by
    rw [comp_lift, Category.comp_id, ← Category.assoc,
      PointPrestackSanity.map_unique (x ≫ toPoint _) (𝟙 _), Category.id_comp]
  rw [h, Category.assoc, lift_pointOfSystem_eval]

/-- **Multiplicativity**: in every family the value of a Poincaré bundle at a tensor product of line
bundles is the tensor product of the values. -/
theorem isTensorOf_familyValue_restrict (hP : IsPoincareBundle L a m P) {W : Prestack k}
    (s : W ⟶ localSystems X Z) (p : W ⟶ (picardSquare X).deRham) :
    InfinityCat.IsTensorOf (qcohProj W)
      ![(familyValue s P (p ≫ ClassicalPrestack.deRhamMap (picardSquareFst X))).1,
        (familyValue s P (p ≫ ClassicalPrestack.deRhamMap (picardSquareSnd X))).1]
      (familyValue s P (p ≫ ClassicalPrestack.deRhamMap m)).1 :=
  (hasPoincareLaws hP).isTensorOf_familyValue _ p

/-- The restriction of a Poincaré bundle to a point `σ` is an eigen line bundle of `σ`. -/
theorem isEigenLineBundle_restrict (hP : IsPoincareBundle L a m P)
    (σ : point k ⟶ localSystems X Z) :
    IsEigenLineBundle L a m σ
      ((underlyingPullback (prod.lift (toPoint _ ≫ σ) (𝟙 _))).app (op ⦋0⦌) P) := by
  obtain ⟨i⟩ := (hasPoincareLaws hP).2.1
  exact ⟨isLineBundle_of_isPoincareBundle hP σ, Prestack.nonempty_iso_pullback_of_square
    (Prestack.prod.slice_comm σ (ClassicalPrestack.deRhamMap a)) (Iso.refl _) i,
    AdditionalLemmas.isTensorOf_pointTwist (hasPoincareLaws hP) σ (Iso.refl _)⟩

/-- **The value at the trivial line bundle** is trivial, for every family of local systems. -/
theorem nonempty_iso_value_trivial (hP : IsPoincareBundle L a m P) {W : Prestack k}
    (s : W ⟶ localSystems X Z) (F : PointMap X)
    (hF : Nonempty (bundleAt (F.obj (groundObject k)) ≅ SheafOfModules.unit _)) :
    Nonempty (hoObj (familyValue s P ((toPoint W ≫ BasePoint.baseSection k) ≫
      ClassicalPrestack.deRhamMap F)) ≅ hoObj (structureSheaf W)) := by
  have := quasicategory_dgAlgebra k
  exact classOf_eq_one_iff.1
    ((hasPoincareLaws hP).familyClass_eq_one (hasTensorValues hP.2.2.2.1) _ s F hF)

end PoincareBundle

/-! ### Poincaré bundles: non-examples -/

section NonExamples

variable {k : Type u} [CommRing k] [Algebra ℚ k] {X : Over (Spec (CommRingCat.of k))}
  {Z : Prestack k} {L : (QCoh Z : SSet.{u + 1}) _⦋0⦌}
  {a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
  {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
  {P : KernelSheaf X Z}

/-- Non-example: the trivial bundle on `LS × Pic_dR` is no Poincaré bundle of a non-trivial line
bundle, if the de Rham prestack of the scheme has a point. -/
theorem not_isPoincareBundle_structureSheaf (hne : IsEmpty (hoObj L ≅ hoObj (structureSheaf Z)))
    (s : point k ⟶ schemeDeRham X) : ¬ IsPoincareBundle L a m (structureSheaf _) := fun hP => by
  obtain ⟨i⟩ := (hasPoincareLaws hP).2.1
  exact (isEmpty_iso_universalBundle_structureSheaf hne s).false
    (eqToIso (congrArg hoObj (pullback_unit _).symm) ≪≫ i)

/-- Non-example: a target without points is no classifying stack of a torus. -/
theorem not_isPoincareBundle_of_isEmpty (hZ : ∀ n, IsEmpty (Z.points _⦋n⦌)) :
    ¬ IsPoincareBundle L a m P := by
  rintro ⟨⟨Λ, _, _, _, η, -⟩, -⟩
  exact (hZ 0).false (η.left.app _ (trivialTorsor k _))

/-- Non-example: the square roots of unity are no torus.  Over the rationals a Poincaré bundle does
not have their classifying stack for a target, since they have a torsor that is not trivial. -/
theorem not_isPoincareBundle_rootsOfUnity {X : Over (Spec (CommRingCat.of ℚ))} {Z : Prestack ℚ}
    {η : classifyingPoints ℚ (AddMonoidAlgebra ℚ (ZMod 2)) ⟶ Z.obj}
    (h : IsClassifyingStack ℚ (AddMonoidAlgebra ℚ (ZMod 2)) η) (L : (QCoh Z : SSet.{1}) _⦋0⦌)
    (a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory)
    (m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory)
    (P : (QCoh (prod (localSystems X Z) (picardPrestack X).deRham) : SSet.{1}) _⦋0⦌) :
    ¬ IsPoincareBundle L a m P := by
  rintro ⟨⟨Λ, _, _, _, η', h'⟩, -⟩
  have := HopfAlgebra.smooth_of_finiteType_of_charZero ℚ (AddMonoidAlgebra ℚ (ZMod 2))
  obtain ⟨z, hz, hz'⟩ := MainEquivalence.exists_isEmpty_edge h MainEquivalence.rootTwoTorsor
    (HopfAlgebra.AffineTorsor.isLocallyTrivial_of_smooth _)
      MainEquivalence.isEmpty_trivialisation_rootTwoTorsor
  exact not_isEmpty_iff.2 (nonempty_edge_of_torsors h' nonempty_torusHom
    (ClassifyingStackSanity.proj_trivialTorsor _ η) hz) hz'

open scoped Polynomial in
/-- The origin of the affine line. -/
def origin (k : Type u) [CommRing k] :
    Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ AffineLine.line (.of k) :=
  Over.homMk (Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := k) (0 : k)).toRingHom)) (by
    refine (Spec.map_comp _ _).symm.trans ((congrArg Spec.map ?_).trans (Spec.map_id _))
    exact CommRingCat.hom_ext (RingHom.ext fun r => Polynomial.aeval_C (0 : k) r))

/-- On the affine line every point is a principal divisor, so `O(x)` is trivial for every point `x`:
a Poincaré bundle exists for the trivial line bundle alone. -/
theorem nonempty_iso_structureSheaf_of_affineLine
    {a : (schemePrestack (AffineLine.line (.of k))).toBasedCategory ⥤ᵇ
      (picardPrestack (AffineLine.line (.of k))).toBasedCategory}
    {m : (picardSquare (AffineLine.line (.of k))).toBasedCategory ⥤ᵇ
      (picardPrestack (AffineLine.line (.of k))).toBasedCategory}
    {P : KernelSheaf (AffineLine.line (.of k)) Z} (hP : IsPoincareBundle L a m P) :
    Nonempty (hoObj L ≅ hoObj (structureSheaf Z)) := by
  have := quasicategory_dgAlgebra k
  let x := ClassicalPrestack.ofFunctorMap ((Scheme.schemePoints (.of k)).map (origin k))
  exact classOf_eq_one_iff.1 ((hasPoincareLaws hP).toSkeleton_eq_one
    (hasTensorValues hP.2.2.2.1) _ x
    (IsAbelJacobiMap.nonempty_bundleAt_iso_unit (exists_diagonal hP.2.2.1)
      (AffineLine.nonempty_idealModule_graph_iso _ (𝟙 _)) _))

open LanglandsTheory.RankOne.CyclicPicard in
/-- Non-example: a generating line bundle that is not trivial has no Poincaré bundle on the affine
line, since a restriction to the universal local system cannot be multiplicative. -/
theorem exists_forall_not_isPoincareBundle_affineLine :
    ∃ (k : Type) (_ : CommRing k) (_ : Algebra ℚ k) (L : (QCoh (point k) : SSet.{1}) _⦋0⦌),
      IsGeneratingLineBundle (point k) L ∧
      ∀ (a : (schemePrestack (AffineLine.line (.of k))).toBasedCategory ⥤ᵇ
          (picardPrestack (AffineLine.line (.of k))).toBasedCategory)
        (m : (picardSquare (AffineLine.line (.of k))).toBasedCategory ⥤ᵇ
          (picardPrestack (AffineLine.line (.of k))).toBasedCategory)
        (P : KernelSheaf (AffineLine.line (.of k)) (point k)), ¬ IsPoincareBundle L a m P := by
  obtain ⟨L, M, hL, -, h, hne⟩ := exists_generator_and_inverse
  have := quasicategory_dgAlgebra GluedPlanes
  refine ⟨GluedPlanes, inferInstance, inferInstance, L, hL, fun a m P hP => ?_⟩
  have hi := nonempty_iso_structureSheaf_of_affineLine hP
  have hM := (hasUnitTensor_iff M L).1 h
  rw [classOf_eq_one_iff.2 hi, mul_one, classOf_eq_one_iff] at hM
  exact hne.false (hM.some ≪≫ hi.some.symm)

open LanglandsTheory.RankOne.CyclicPicard in
/-- Non-example: where the structure sheaf does not generate the line bundles of the target, it has
no Poincaré bundle, although all its laws hold for the structure sheaf of `LS × Pic_dR`. -/
theorem exists_forall_not_isPoincareBundle_structureSheaf :
    ∃ (k : Type) (_ : CommRing k) (_ : Algebra ℚ k),
      ∀ (a : (schemePrestack (AffineLine.line (.of k))).toBasedCategory ⥤ᵇ
          (picardPrestack (AffineLine.line (.of k))).toBasedCategory)
        (m : (picardSquare (AffineLine.line (.of k))).toBasedCategory ⥤ᵇ
          (picardPrestack (AffineLine.line (.of k))).toBasedCategory)
        (P : KernelSheaf (AffineLine.line (.of k)) (point k)),
        ¬ IsPoincareBundle (structureSheaf (point k)) a m P := by
  obtain ⟨L, M, -, -, -, h, -⟩ := exists_generator_gluedPlanes
  exact ⟨GluedPlanes, inferInstance, inferInstance, fun a m P hP => h hP.2.1⟩

end NonExamples

/-! ### Poincaré bundles on a curve -/

section Curve

open FurtherTheory Scheme.LineClass Autoduality in
/-- The map `x ↦ O(x)` of a smooth projective curve is an Abel–Jacobi map. -/
theorem isAbelJacobiMap_abelJacobi {k : Type u} [Field k] [IsAlgClosed k]
    (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom] :
    IsDiagonalMap (FurtherTheory.abelJacobi X) := by
  obtain ⟨e⟩ := mk_eq_one_iff.1 (show Scheme.LineClass.mk _ (diagonalBundle X).2 *
      graphIdealClass (𝟙 X) = 1 from by
    rw [show Scheme.LineClass.mk _ (diagonalBundle X).2 = (graphIdealClass (𝟙 X))⁻¹ from
      (Scheme.LineClass.inv_mk _).symm, inv_mul_cancel])
  exact ⟨(diagonalBundle X).1, (diagonalBundle X).2, ⟨e⟩, ⟨Iso.refl _⟩⟩

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {Z : Prestack k} {L : (QCoh Z : SSet.{u + 1}) _⦋0⦌}
  {a a' : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
  {m m' : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
  {P P' : KernelSheaf X Z}

variable (X) in
/-- Example: every smooth projective curve has a Poincaré bundle for the trivial torus. -/
theorem isPoincareBundle_abelJacobi :
    IsPoincareBundle (structureSheaf (point k)) (FurtherTheory.abelJacobi X)
      (FurtherTheory.picardTensor X) (structureSheaf _) :=
  isPoincareBundle_structureSheaf (isAbelJacobiMap_abelJacobi X) (isTensorMap_picardTensor X)

/-- **Uniqueness**: two Poincaré bundles of one line bundle, whatever the maps used, have isomorphic
values at every line bundle on the curve, for every family of local systems. -/
theorem nonempty_iso_value (hP : IsPoincareBundle L a m P) (hP' : IsPoincareBundle L a' m' P')
    {W : Prestack k} (s : W ⟶ localSystems X Z) (F : PointMap X) :
    Nonempty (hoObj (familyValue s P (constantMap W F)) ≅
      hoObj (familyValue s P' (constantMap W F))) :=
  LanglandsTheory.Poincare.nonempty_iso_familyValue_constantMap (hasPoincareLaws hP)
    (hasPoincareLaws hP') (IsAbelJacobiMap.hasPointValues (exists_diagonal hP.2.2.1))
    (IsAbelJacobiMap.hasPointValues (exists_diagonal hP'.2.2.1))
    (hasTensorValues hP.2.2.2.1) (hasTensorValues hP'.2.2.2.1) s F

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- **Twisting by a point**: as for the Weil pairing of two line bundles, the value at `M(x)` is the
tensor product of the value at `M` and the fibre of the local system at `x`. -/
theorem isTensorOf_value_twist (hP : IsPoincareBundle L a m P) {W : Prestack k}
    (s : W ⟶ localSystems X Z) (F : PointMap X)
    (x : (schemePrestack (Over.mk (𝟙 (Spec (CommRingCat.of k))))).toBasedCategory ⥤ᵇ
      (schemePrestack X).toBasedCategory) :
    InfinityCat.IsTensorOf (qcohProj W)
      ![(familyValue s P (constantMap W F)).1, (fibreAt L s x).1]
      (familyValue s P (constantMap W ((ClassicalPrestack.prodLift F (x.comp a)).comp m))).1 :=
  (hasPoincareLaws hP).isTensorOf_familyValue_twist s F x

/-- **The underlying pairing**: the values of a Poincaré bundle depend on the fibres of the local
systems alone, so not on their connections. -/
theorem nonempty_iso_value_of_fibreAt (hP : IsPoincareBundle L a m P) {W : Prestack k}
    (s s' : W ⟶ localSystems X Z)
    (h : ∀ x, Nonempty (hoObj (fibreAt L s x) ≅ hoObj (fibreAt L s' x))) (F : PointMap X) :
    Nonempty (hoObj (familyValue s P (constantMap W F)) ≅
      hoObj (familyValue s' P (constantMap W F))) :=
  (hasPoincareLaws hP).nonempty_iso_familyValue_of_fibreAt
    (IsAbelJacobiMap.hasPointValues (exists_diagonal hP.2.2.1))
    (hasTensorValues hP.2.2.2.1) s s' h F

/-- **The degree**: a Poincaré bundle pairs a line bundle of degree `d` on the curve with the
trivial local systems by the `d`-th power of the class of `L`. -/
theorem exists_familyClass_eq_zpow_degree (hP : IsPoincareBundle L a m P) :
    ∃ (hZ : IsSymmetricMonoidal (qcohProj Z)) (c : Z ⟶ localSystems X Z),
      ∀ (F : PointMap X) {M : CurveModules X}
        (hM : M.IsInvertible),
        pointBundleClass (F.obj (groundObject k)) (F.w_obj _) = Scheme.LineClass.mk M hM →
        ∀ d : ℤ, HasFibreDegree M d →
          ∃ g : Units _, Units.val g = toSkeleton (underlyingColour
              (C := ⟨(QCohTensor Z : SSet.{u + 1}), qcohProj Z, hZ⟩) L) ∧
            familyClass hZ c P (constantMap Z F) = Units.val (g ^ d) := by
  obtain ⟨c, hc⟩ := exists_constantFamily X Z
  have := quasicategory_dgAlgebra k
  have hZ : IsSymmetricMonoidal (qcohProj Z) :=
    isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) Z
  refine ⟨hZ, c, fun F M hM hF d hd => ?_⟩
  obtain ⟨g, hg, e⟩ := (hasPoincareLaws hP).exists_units_familyClass_constantFamily
    (IsAbelJacobiMap.hasPointValues (exists_diagonal hP.2.2.1)) (hasTensorValues hP.2.2.2.1)
    hZ hc (𝟙 Z) F hM hF hd
  rw [Category.id_comp] at e
  exact ⟨g, hg.trans (congrArg (fun φ => toSkeleton (underlyingColour
    (C := ⟨(QCohTensor Z : SSet.{u + 1}), qcohProj Z, hZ⟩) (φ.app (op ⦋0⦌) L)))
      (underlyingPullback_refl Z)), e⟩

/-- Non-example: the constant map at the trivial line bundle does not do for the Abel–Jacobi map. -/
theorem not_isPoincareBundle_constantPicardMap :
    ¬ IsPoincareBundle L (constantPicardMap X) m P := fun hP =>
  not_hasPointValues_constantPicardMap X
    (IsAbelJacobiMap.hasPointValues (exists_diagonal hP.2.2.1))

/-- Non-example: the first projection does not do for the tensor product. -/
theorem not_isPoincareBundle_picardSquareFst :
    ¬ IsPoincareBundle L a (picardSquareFst X) P := fun hP =>
  not_hasTensorValues_picardSquareFst X
    (IsAbelJacobiMap.hasPointValues (exists_diagonal hP.2.2.1))
    (hasTensorValues hP.2.2.2.1)

end Curve

/-! ### Line bundles with and without connection -/

section Functors

variable {k : Type u} [CommRing k] [Algebra ℚ k] {X : Over (Spec (CommRingCat.of k))}
  {Z : Prestack k} {L : (QCoh Z : SSet.{u + 1}) _⦋0⦌}

/-- The universal property: every family of maps `S ⟶ Z` over a prestack `W` comes from a map
`W ⟶ Maps(S, Z)`, along which the tautological line bundle of each sheaf is its pullback. -/
theorem exists_map_forall_pullback_tautologicalLineBundle {S W : Prestack k} (f : prod W S ⟶ Z) :
    ∃ g : W ⟶ maps S Z, ∀ L : (QCoh Z : SSet.{u + 1}) _⦋0⦌,
      (underlyingPullback (prod.map g (𝟙 S))).app (op ⦋0⦌) (tautologicalLineBundle L S) =
        (underlyingPullback f).app (op ⦋0⦌) L := by
  obtain ⟨e, he⟩ := mappingFibration.exists_uncurry_eq (N := S.obj) W.property f.hom
  refine ⟨ObjectProperty.homMk e, fun L => (pullback_pullback _ _ L).trans
    (congrArg (fun g => (underlyingPullback g).app (op ⦋0⦌) L)
      (ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)))⟩
  exact congrArg CommaMorphism.left he

/-- On the family over `Z` of trivial line bundles the tautological one is `L` at every point. -/
theorem exists_pullback_tautologicalLineBundle_eq {S : Prestack k} (x : point k ⟶ S) :
    ∃ φ : Z ⟶ prod (maps S Z) S, ∀ L : (QCoh Z : SSet.{u + 1}) _⦋0⦌,
      (underlyingPullback φ).app (op ⦋0⦌) (tautologicalLineBundle L S) = L := by
  obtain ⟨g, hg⟩ := exists_map_forall_pullback_tautologicalLineBundle (prod.fst Z S)
  refine ⟨prod.lift (𝟙 Z) (toPoint Z ≫ x) ≫ prod.map g (𝟙 S), fun L => ?_⟩
  have h : prod.lift (𝟙 Z) (toPoint Z ≫ x) ≫ prod.fst Z S = 𝟙 Z :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext (Limits.pullback.lift_fst _ _ _))
  rw [← pullback_pullback, hg, pullback_pullback, h]
  exact congrArg (fun φ => φ.app (op ⦋0⦌) L) (underlyingPullback_refl Z)

variable {D : ClassicalPrestack k → Prestack k}
  (t : D = ClassicalPrestack.toPrestack ⊕' D = ClassicalPrestack.deRham)
  {Y U V : ClassicalPrestack k}

omit [Algebra ℚ k] in
/-- The maps of morphisms are functorial. -/
theorem mapUnder_comp (f : Y.toBasedCategory ⥤ᵇ U.toBasedCategory)
    (g : U.toBasedCategory ⥤ᵇ V.toBasedCategory) :
    mapUnder t (f.comp g) = mapUnder t f ≫ mapUnder t g := by
  rcases t with rfl | rfl
  exacts [ClassicalExtensionSanity.toPrestackMap_comp f g, rfl]

omit [Algebra ℚ k] in
/-- Isomorphic morphisms have homotopic maps. -/
theorem areNaturallyEquivalentOver_mapUnder {f g : Y.toBasedCategory ⥤ᵇ U.toBasedCategory}
    (α : f ⟶ g) : AreNaturallyEquivalentOver (D U).proj (Hom.points (mapUnder t f))
      (Hom.points (mapUnder t g)) := by
  have := animatedAlgebras.quasicategory k
  rcases t with rfl | rfl
  · have e := ClassicalExtensionSanity.unit_naturality f
    have e' := ClassicalExtensionSanity.unit_naturality g
    exact (isLocalAlong_of_leftAnodyne _ (ClassicalExtensionSanity.leftAnodyne_unit Y)
      U.toPrestack.property).areNaturallyEquivalentOver
        U.toPrestack.property (f := (ClassicalPrestack.toPrestackMap f).hom)
        (f' := (ClassicalPrestack.toPrestackMap g).hom) (by
          rw [e, e']
          exact areNaturallyEquivalentOver_of_overHomotopy (T := Y.animatedPoints)
            U.toPrestack.property
            (InfinityCat.nerveHomotopy α.toNatTrans ≫ (ClassicalExtensionSanity.unit U).left)
            ((Category.assoc _ _ _).symm.trans
              (congrArg (· ≫ _) (InfinityCat.ι₀_nerveHomotopy α.toNatTrans)))
            ((Category.assoc _ _ _).symm.trans
              (congrArg (· ≫ _) (InfinityCat.ι₁_nerveHomotopy α.toNatTrans)))
            ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
              (Over.w (ClassicalExtensionSanity.unit U))).trans ((Category.assoc _ _ _).symm.trans
                ((congrArg (· ≫ _) (ClassicalPrestack.nerveHomotopy_pointsProjection α)).trans
                  (Category.assoc _ _ _))))))
  · exact areNaturallyEquivalentOver_of_overHomotopy (T := Y.deRham.obj) U.deRham.property _
      (ClassicalPrestack.ι₀_deRhamHomotopy α) (ClassicalPrestack.ι₁_deRhamHomotopy α)
      (ClassicalPrestack.deRhamHomotopy_proj α)

/-- Pullbacks along homotopic families are isomorphic. -/
theorem nonempty_iso_pullback_lift {W A B S : Prestack k} (s : W ⟶ A) (b : W ⟶ S) {q q' : S ⟶ B}
    (h : AreNaturallyEquivalentOver B.proj (Hom.points q) (Hom.points q'))
    (M : (QCoh (prod A B) : SSet.{u + 1}) _⦋0⦌) :
    Nonempty (hoObj ((underlyingPullback (prod.lift s (b ≫ q))).app (op ⦋0⦌) M) ≅
      hoObj ((underlyingPullback (prod.lift s (b ≫ q'))).app (op ⦋0⦌) M)) := by
  obtain ⟨-, K, h₀, h₁, hK, -⟩ := h
  let H := Hom.points b ▷ Δ[1] ≫ K
  have hH : H ≫ B.proj = fst _ _ ≫ W.proj := by
    rw [Category.assoc, hK, whiskerRight_fst_assoc, Hom.points_proj, Hom.points_proj]
  have hl : (fst W.points Δ[1] ≫ Hom.points s) ≫ A.proj = H ≫ B.proj :=
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Hom.points_proj s))).trans hH.symm
  have e₀ : ι₀ ≫ H = Hom.points (b ≫ q) :=
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ K) (ι₀_comp (Hom.points b)))).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h₀))
  have e₁ : ι₁ ≫ H = Hom.points (b ≫ q') :=
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ K) (ι₁_comp (Hom.points b)))).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h₁))
  have key : ∀ (e : W.points ⟶ W.points ⊗ Δ[1]) (_ : e ≫ fst _ _ = 𝟙 _)
      (p : W ⟶ B) (_ : e ≫ H = Hom.points p),
      e ≫ Limits.pullback.lift (fst _ _ ≫ Hom.points s) H hl = Hom.points (prod.lift s p) :=
    fun e he p hp => by
      refine Limits.pullback.hom_ext ?_ ?_
      · refine ((Category.assoc _ _ _).trans
          (congrArg (e ≫ ·) (Limits.pullback.lift_fst _ _ _))).trans ?_
        rw [reassoc_of% he]
        exact (Limits.pullback.lift_fst _ _ _).symm
      · exact (((Category.assoc _ _ _).trans
          (congrArg (e ≫ ·) (Limits.pullback.lift_snd _ _ _))).trans hp).trans
            (Limits.pullback.lift_snd _ _ _).symm
  exact nonempty_iso_underlyingPullback_of_homotopy
    (Limits.pullback.lift (fst _ _ ≫ Hom.points s) H hl)
    ((Limits.pullback.lift_snd_assoc _ _ _ _).trans hH) (key ι₀ (by simp) _ e₀)
    (key ι₁ (by simp) _ e₁) M

variable {W : Prestack k}
  {a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
  {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
  {P : (QCoh (prod (maps (D (schemePrestack X)) Z) (D (picardPrestack X))) : SSet.{u + 1}) _⦋0⦌}
  (s : W ⟶ maps (D (schemePrestack X)) Z)

/-- The value of `P` at a family `s` of maps `D X ⟶ Z` and a family `p` of points of `D Pic`. -/
abbrev valueAt (P : (QCoh (prod (maps (D (schemePrestack X)) Z) (D (picardPrestack X))) :
    SSet.{u + 1}) _⦋0⦌) (p : W ⟶ D (picardPrestack X)) : (QCoh W : SSet.{u + 1}) _⦋0⦌ :=
  (underlyingPullback (prod.lift s p)).app (op ⦋0⦌) P

/-- A value after a map of line bundles is a value of the pullback along the map. -/
theorem valueAt_comp (p : W ⟶ D Y)
    (f : Y.toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory) :
    valueAt s P (p ≫ mapUnder t f) = (underlyingPullback (prod.lift s p)).app (op ⦋0⦌)
      ((underlyingPullback (prod.map (𝟙 _) (mapUnder t f))).app (op ⦋0⦌) P) := by
  rw [pullback_pullback, prod.lift_map, Category.comp_id]

/-- **The value at `O(x)`** is the fibre at `x`, for families of line bundles with or without
connection and families of points. -/
theorem nonempty_iso_valueAt_abelJacobi (hP : IsPoincareBundle L a m P t)
    (x : W ⟶ D (schemePrestack X)) :
    Nonempty (hoObj (valueAt s P (x ≫ mapUnder t a)) ≅ hoObj ((underlyingPullback
      (prod.lift s x)).app (op ⦋0⦌) (tautologicalLineBundle L (D (schemePrestack X))))) := by
  rw [valueAt_comp]
  exact map_iso _ hP.2.2.2.2.2.1

/-- **Multiplicativity**: the value at a tensor product of line bundles is the tensor product. -/
theorem isTensorOf_valueAt (hP : IsPoincareBundle L a m P t) (p : W ⟶ D (picardSquare X)) :
    InfinityCat.IsTensorOf (qcohProj W)
      ![(valueAt s P (p ≫ mapUnder t (picardSquareFst X))).1,
        (valueAt s P (p ≫ mapUnder t (picardSquareSnd X))).1]
      (valueAt s P (p ≫ mapUnder t m)).1 := by
  let pull (f : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory) :=
    (underlyingPullback (prod.map (𝟙 _) (mapUnder t f))).app (op ⦋0⦌) P
  have h := isTensorOf_underlyingPullback (prod.lift s p)
    (M := ![pull (picardSquareFst X), pull (picardSquareSnd X)]) (t := pull m)
    (by convert hP.2.2.2.2.2.2 using 1; funext i; fin_cases i <;> rfl)
  rw [valueAt_comp, valueAt_comp, valueAt_comp]
  convert h using 1
  funext i
  fin_cases i <;> rfl

/-- A Poincaré bundle is one for isomorphic maps as well. -/
theorem isPoincareBundle_of_hom
    {a' : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    {m' : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    (hP : IsPoincareBundle L a m P t) (ha : IsDiagonalMap a')
    (hm : IsTensorProductMap m')
    (α : a ⟶ a') (β : m ⟶ m') : IsPoincareBundle L a' m' P t := by
  have := quasicategory_dgAlgebra k
  obtain ⟨h₁, h₂, -, -, h₃, h₄, h₅⟩ := hP
  have key {Y : ClassicalPrestack k}
      {f g : Y.toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory} (γ : f ⟶ g) :
      Nonempty (hoObj ((underlyingPullback (prod.map (𝟙 (maps (D (schemePrestack X)) Z))
          (mapUnder t f))).app (op ⦋0⦌) P) ≅
        hoObj ((underlyingPullback (prod.map (𝟙 (maps (D (schemePrestack X)) Z))
          (mapUnder t g))).app (op ⦋0⦌) P)) :=
    nonempty_iso_pullback_lift (prod.fst _ _ ≫ 𝟙 _) (prod.snd _ _)
      (areNaturallyEquivalentOver_mapUnder t γ) P
  refine ⟨h₁, h₂, ha, hm, h₃, ⟨(key α).some.symm ≪≫ h₄.some⟩, ?_⟩
  let C : SymmetricMonoidalInfinityCategory.{u + 1} := ⟨_, qcohProj _,
    isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k)
      (prod (maps (D (schemePrestack X)) Z) (D (picardSquare X)))⟩
  obtain ⟨e⟩ := (InfinityCat.Operators.isTensorOf_pair_iff (C := C)).1 h₅
  exact (InfinityCat.Operators.isTensorOf_pair_iff (C := C)).2
    ⟨(underlyingToColours C).mapIso (key β).some.symm ≪≫ e⟩

/-- Example: for the trivial torus over a field of characteristic zero the structure sheaf is a
Poincaré bundle, for line bundles with and without connection. -/
theorem isPoincareBundle_structureSheaf_of {F : Type u} [Field F] [CharZero F]
    {X : Over (Spec (CommRingCat.of F))} {D : ClassicalPrestack F → Prestack F}
    (t : D = ClassicalPrestack.toPrestack ⊕' D = ClassicalPrestack.deRham)
    {a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    (ha : IsDiagonalMap a) (hm : IsTensorProductMap m) :
    IsPoincareBundle (structureSheaf (point F)) a m (structureSheaf _) t := by
  refine ⟨⟨PUnit, inferInstance, inferInstance, inferInstance, _,
    isClassifyingStack_trivialTorus F⟩, isGeneratingLineBundle_structureSheaf_point, ha, hm,
    AmpleSheafSanity.isLineBundle_structureSheaf _,
    ⟨eqToIso (congrArg hoObj ((pullback_unit _).trans (pullback_unit _).symm))⟩, ?_⟩
  simp only [pullback_unit]
  refine (congrArg (fun x => InfinityCat.IsTensorOf (qcohProj _) x _) ?_).mp
    (AmpleSheafSanity.isPowerOf_structureSheaf _ 2)
  funext i
  fin_cases i <;> rfl

/-- Non-example: the trivial bundle is no Poincaré bundle of a non-trivial line bundle. -/
theorem not_isPoincareBundle_structureSheaf_of
    (hne : IsEmpty (hoObj L ≅ hoObj (structureSheaf Z))) (x : point k ⟶ D (schemePrestack X)) :
    ¬ IsPoincareBundle L a m (structureSheaf _) t := by
  intro hP
  obtain ⟨φ, hφ⟩ := exists_pullback_tautologicalLineBundle_eq (Z := Z) x
  obtain ⟨i⟩ := map_iso (underlyingPullback φ) hP.2.2.2.2.2.1
  rw [hφ] at i
  exact hne.false (i.symm ≪≫ eqToIso (congrArg hoObj
    ((pullback_pullback _ _ _).trans (pullback_unit _))))

/-- Isomorphic line bundles have isomorphic values. -/
theorem nonempty_iso_valueAt_of_hom (b : W ⟶ D Y)
    {f g : Y.toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory} (α : f ⟶ g) :
    Nonempty (hoObj (valueAt s P (b ≫ mapUnder t f)) ≅
      hoObj (valueAt s P (b ≫ mapUnder t g))) :=
  nonempty_iso_pullback_lift s b (areNaturallyEquivalentOver_mapUnder t α) P

omit [Algebra ℚ k] in
/-- The map of a composite after a family. -/
theorem comp_mapUnder_comp (b : W ⟶ D Y) (f : Y.toBasedCategory ⥤ᵇ U.toBasedCategory)
    (g : U.toBasedCategory ⥤ᵇ V.toBasedCategory) :
    (b ≫ mapUnder t f) ≫ mapUnder t g = b ≫ mapUnder t (f.comp g) := by
  rw [Category.assoc, mapUnder_comp]

variable [Quasicategory (DGAlgebra k)]

/-- The class of a tensor product of two sheaves is the product of their classes. -/
theorem classOf_eq_mul {M N T : (QCoh W : SSet.{u + 1}) _⦋0⦌}
    (h : InfinityCat.IsTensorOf (qcohProj W) ![M.1, N.1] T.1) :
    classOf T = classOf M * classOf N := by
  let C : SymmetricMonoidalInfinityCategory.{u + 1} := ⟨(QCohTensor W : SSet.{u + 1}), qcohProj W,
    isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) W⟩
  obtain ⟨e⟩ := nonempty_iso_tensor_of_isTensorOf (C := C) (x := M) (y := N) h
    (underlyingColour (C := C) T).2
  rw [classOf, classOf, classOf, ← Skeleton.toSkeleton_tensorObj]
  exact Quotient.sound ⟨e⟩

/-- Isomorphic sheaves have one class. -/
theorem classOf_congr {M N : (QCoh W : SSet.{u + 1}) _⦋0⦌} (h : Nonempty (hoObj M ≅ hoObj N)) :
    classOf M = classOf N :=
  Quotient.sound ⟨(underlyingToColours (⟨(QCohTensor W : SSet.{u + 1}), qcohProj W,
    isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) W⟩ :
      SymmetricMonoidalInfinityCategory.{u + 1})).mapIso h.some⟩

/-- The classes of the values multiply. -/
theorem classOf_valueAt_mul (hP : IsPoincareBundle L a m P t) (b : W ⟶ D Y)
    (f g : Y.toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory) :
    classOf (valueAt s P (b ≫ mapUnder t ((ClassicalPrestack.prodLift f g).comp m))) =
      classOf (valueAt s P (b ≫ mapUnder t f)) * classOf (valueAt s P (b ≫ mapUnder t g)) := by
  let b' := b ≫ mapUnder t (ClassicalPrestack.prodLift f g)
  have e₀ : b' ≫ mapUnder t m = b ≫ mapUnder t ((ClassicalPrestack.prodLift f g).comp m) :=
    comp_mapUnder_comp t b _ m
  have e₁ : b' ≫ mapUnder t (picardSquareFst X) = b ≫ mapUnder t f :=
    (comp_mapUnder_comp t b _ _).trans (congrArg (fun h => b ≫ mapUnder t h)
      (ClassicalPrestack.prodLift_comp_fiberProductFst f g))
  have e₂ : b' ≫ mapUnder t (picardSquareSnd X) = b ≫ mapUnder t g :=
    (comp_mapUnder_comp t b _ _).trans (congrArg (fun h => b ≫ mapUnder t h)
      (ClassicalPrestack.prodLift_comp_fiberProductSnd f g))
  rw [← e₀, ← e₁, ← e₂]
  exact classOf_eq_mul (isTensorOf_valueAt t s hP b')

end Functors

section ToDeRham

variable (k : Type u) [CommRing k]

/-- The reduced quotients of the components of discrete animated algebras. -/
def reducedComponents : CommAlgCat.{u} k ⥤ CommAlgCat.{u} k :=
  (exists_functor_ofAlgebraFunctor_piZero k).choose ⋙ CommAlgCat.nilradicalReduction k

/-- The quotient maps of algebras to them. -/
def toReducedComponents : 𝟭 _ ⟶ reducedComponents k :=
  CommAlgCat.toReduction k ≫ Functor.whiskerRight
    (exists_functor_ofAlgebraFunctor_piZero k).choose_spec.1.some.inv
    (CommAlgCat.nilradicalReduction k)

variable {k} (Q : CommAlgCat.{u} k ⥤ Type u)

/-- The restriction of points to reduced quotients. -/
def restrictPoints : Q.Elements ⥤ Q.Elements where
  obj x := Functor.elementsMk Q ((reducedComponents k).obj x.1)
    (Q.map ((toReducedComponents k).app x.1) x.2)
  map {x y} f := CategoryOfElements.homMk _ _ ((reducedComponents k).map f.1) (by
    change Q.map ((reducedComponents k).map f.1) (Q.map ((toReducedComponents k).app x.1) x.2) =
      Q.map ((toReducedComponents k).app y.1) y.2
    rw [← Functor.map_comp_apply, ← (toReducedComponents k).naturality, Functor.map_comp_apply]
    exact congrArg _ f.2)
  map_id _ := CategoryOfElements.ext _ _ _ ((reducedComponents k).map_id _)
  map_comp _ _ := CategoryOfElements.ext _ _ _ ((reducedComponents k).map_comp _ _)

/-- The restriction of chains of points. -/
def restrictMap : (ClassicalPrestack.ofFunctor Q).points ⟶ (ClassicalPrestack.ofFunctor Q).points :=
  nerveMap (restrictPoints Q)

/-- The pairs of the restriction of a point and its algebra are points of the de Rham prestack. -/
theorem range_restrictMap_le : Subcomplex.range (lift (restrictMap Q)
      ((ClassicalPrestack.ofFunctor Q).pointsProjection ≫ animatedAlgebras.ofAlgebraFunctor k)) ≤
    fibreProduct (ClassicalPrestack.ofFunctor Q).pointsProjection
      (animatedAlgebras.reducedPiZero k) :=
  range_lift_le_fibreProduct _ _ (congrArg ((ClassicalPrestack.ofFunctor Q).pointsProjection ≫ ·)
    (congrArg (· ≫ nerveMap (CommAlgCat.nilradicalReduction k))
      (exists_functor_ofAlgebraFunctor_piZero k).choose_spec.2.symm))

/-- The points of a prestack in sets as points of its de Rham prestack, by restriction to reduced
quotients. -/
def toDeRhamPoints : (ClassicalPrestack.ofFunctor Q).animatedPoints ⟶
    (ClassicalPrestack.ofFunctor Q).deRham.obj :=
  Over.homMk (Subcomplex.lift _ (range_restrictMap_le Q)) rfl

/-- The natural map `Y ⟶ Y_dR` of a prestack in sets, which restricts points to reduced quotients,
exists. -/
theorem exists_toDeRham : ∃ e : (ClassicalPrestack.ofFunctor Q).toPrestack ⟶
      (ClassicalPrestack.ofFunctor Q).deRham,
    ClassicalExtensionSanity.unit _ ≫ e.hom = toDeRhamPoints Q := by
  have := ClassicalExtensionSanity.leftAnodyne_unit (ClassicalPrestack.ofFunctor Q) _
    (ClassicalPrestack.ofFunctor Q).deRham.property
  have sq : CommSq (toDeRhamPoints Q).left
      (ClassicalExtensionSanity.unit (ClassicalPrestack.ofFunctor Q)).left
      (ClassicalPrestack.ofFunctor Q).deRham.proj (ClassicalPrestack.ofFunctor Q).toPrestack.proj :=
    ⟨(Over.w (toDeRhamPoints Q)).trans (Over.w (ClassicalExtensionSanity.unit _)).symm⟩
  exact ⟨ObjectProperty.homMk (Over.homMk sq.lift sq.fac_right),
    Over.OverMorphism.ext sq.fac_left⟩

/-- The natural map `Y ⟶ Y_dR` of a prestack in sets. -/
def toDeRham : (ClassicalPrestack.ofFunctor Q).toPrestack ⟶
    (ClassicalPrestack.ofFunctor Q).deRham :=
  (exists_toDeRham Q).choose

variable {Q} {Q' : CommAlgCat.{u} k ⥤ Type u}

/-- A morphism of points over the map to the reduced quotient ends in the restriction. -/
theorem eq_restrictPoints {y z : Q.Elements} (g : y ⟶ z) {R : CommAlgCat.{u} k} (hy : y.1 = R)
    (hz : z.1 = (reducedComponents k).obj R)
    (hg : g.1 = eqToHom hy ≫ (toReducedComponents k).app R ≫ eqToHom hz.symm) :
    z = (restrictPoints Q).obj y := by
  subst hy
  obtain ⟨S, s⟩ := z
  obtain rfl : S = (reducedComponents k).obj y.1 := hz
  have e : g.1 = (toReducedComponents k).app y.1 := by simpa using hg
  exact congrArg (Functor.elementsMk Q _) (g.2.symm.trans (congrArg (fun h => Q.map h y.2) e))

/-- Restriction of points commutes with morphisms of prestacks in sets. -/
theorem restrictPoints_comp {G : Q.Elements ⥤ Q'.Elements}
    (hG : G ⋙ CategoryOfElements.π Q' = CategoryOfElements.π Q) :
    restrictPoints Q ⋙ G = G ⋙ restrictPoints Q' := by
  have hp : (restrictPoints Q ⋙ G) ⋙ CategoryOfElements.π Q' =
      (G ⋙ restrictPoints Q') ⋙ CategoryOfElements.π Q' :=
    (congrArg (restrictPoints Q ⋙ ·) hG).trans (congrArg (· ⋙ reducedComponents k) hG.symm)
  have hobj (x : Q.Elements) :
      G.obj ((restrictPoints Q).obj x) = (restrictPoints Q').obj (G.obj x) := by
    let φ : x ⟶ (restrictPoints Q).obj x :=
      CategoryOfElements.homMk _ _ ((toReducedComponents k).app x.1) rfl
    exact eq_restrictPoints (G.map φ) (Functor.congr_obj hG x)
      (Functor.congr_obj hG _) (Functor.congr_hom hG φ)
  refine CategoryTheory.Functor.ext hobj fun x y f => CategoryOfElements.ext _ _ _ ?_
  have key : (CategoryOfElements.π Q').map ((restrictPoints Q ⋙ G).map f) =
      (CategoryOfElements.π Q').map (eqToHom (hobj x) ≫
        (G ⋙ restrictPoints Q').map f ≫ eqToHom (hobj y).symm) := by
    rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
    exact Functor.congr_hom hp f
  exact key

/-- On points the maps to the de Rham prestacks are natural. -/
theorem toDeRhamPoints_naturality (G : (ClassicalPrestack.ofFunctor Q).toBasedCategory ⥤ᵇ
      (ClassicalPrestack.ofFunctor Q').toBasedCategory) :
    toDeRhamPoints Q ≫ (ClassicalPrestack.deRhamMap G).hom =
      ClassicalPrestack.animatedPointsMap G ≫ toDeRhamPoints Q' := by
  let ι (Q : CommAlgCat.{u} k ⥤ Type u) := (fibreProduct
    (ClassicalPrestack.ofFunctor Q).pointsProjection (animatedAlgebras.reducedPiZero k)).ι
  let r (Q : CommAlgCat.{u} k ⥤ Type u) := lift (restrictMap Q)
    ((ClassicalPrestack.ofFunctor Q).pointsProjection ≫ animatedAlgebras.ofAlgebraFunctor k)
  have h (Q : CommAlgCat.{u} k ⥤ Type u) : (toDeRhamPoints Q).left ≫ ι Q = r Q :=
    Subcomplex.lift_ι _ (range_restrictMap_le Q)
  have h' : (ClassicalPrestack.deRhamMap G).hom.left ≫ ι Q' =
      ι Q ≫ ClassicalPrestack.pointsMap G ▷ _ :=
    Subcomplex.lift_ι _ (ClassicalPrestack.range_deRhamMap_le G)
  have hr : restrictMap Q ≫ ClassicalPrestack.pointsMap G =
      ClassicalPrestack.pointsMap G ≫ restrictMap Q' :=
    congrArg (fun F : Q.Elements ⥤ Q'.Elements => nerveMap F)
      (restrictPoints_comp (G := G.toFunctor) G.w)
  have key : r Q ≫ ClassicalPrestack.pointsMap G ▷ _ = ClassicalPrestack.pointsMap G ≫ r Q' := by
    rw [lift_whiskerRight, CartesianMonoidalCategory.comp_lift, hr, ← Category.assoc,
      ClassicalPrestack.pointsMap_pointsProjection]
  refine Over.OverMorphism.ext ((cancel_mono (ι Q')).1 ?_)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h').trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (h Q)).trans
      (key.trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (h Q'))).symm))))

/-- The natural maps to de Rham prestacks are natural up to homotopy. -/
theorem areNaturallyEquivalentOver_toDeRham
    (G : (ClassicalPrestack.ofFunctor Q).toBasedCategory ⥤ᵇ
      (ClassicalPrestack.ofFunctor Q').toBasedCategory) :
    AreNaturallyEquivalentOver (ClassicalPrestack.ofFunctor Q').deRham.proj
      (Hom.points (ClassicalPrestack.toPrestackMap G ≫ toDeRham Q'))
      (Hom.points (toDeRham Q ≫ ClassicalPrestack.deRhamMap G)) := by
  have := animatedAlgebras.quasicategory k
  let g := toDeRham Q ≫ ClassicalPrestack.deRhamMap G
  have e : ClassicalExtensionSanity.unit _ ≫ (ClassicalPrestack.toPrestackMap G).hom ≫
      (toDeRham Q').hom = ClassicalExtensionSanity.unit _ ≫ g.hom := by
    change _ = ClassicalExtensionSanity.unit _ ≫ (toDeRham Q).hom ≫
      (ClassicalPrestack.deRhamMap G).hom
    rw [← Category.assoc, ClassicalExtensionSanity.unit_naturality, Category.assoc, toDeRham,
      (exists_toDeRham Q').choose_spec, ← Category.assoc, toDeRham, (exists_toDeRham Q).choose_spec,
      toDeRhamPoints_naturality]
  refine (isLocalAlong_of_leftAnodyne _ (ClassicalExtensionSanity.leftAnodyne_unit _)
    (ClassicalPrestack.ofFunctor Q').deRham.property).areNaturallyEquivalentOver
      (ClassicalPrestack.ofFunctor Q').deRham.property
      (f := (ClassicalPrestack.toPrestackMap G ≫ toDeRham Q').hom) (f' := g.hom) ?_
  refine areNaturallyEquivalentOver_of_overHomotopy
    (T := (ClassicalPrestack.ofFunctor Q).animatedPoints)
    (ClassicalPrestack.ofFunctor Q').deRham.property
    (fst _ _ ≫ (ClassicalExtensionSanity.unit _ ≫ g.hom).left) ?_ ?_
    ((Category.assoc _ _ _).trans (congrArg (fst _ _ ≫ ·) (Over.w _)))
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (ι₀_fst _)).trans
      ((Category.id_comp _).trans (congrArg CommaMorphism.left e.symm)))
  · rw [← Category.assoc, ι₁_fst, Category.id_comp]

variable (X : Over (Spec (CommRingCat.of k)))

/-- The natural map `X ⟶ X_dR` of a scheme. -/
def schemeToDeRham : (schemePrestack X).toPrestack ⟶ (schemePrestack X).deRham :=
  toDeRham ((Scheme.schemePoints (CommRingCat.of k)).obj X)

variable [Algebra ℚ k] (Z : Prestack k)

/-- There is a map from the local systems of rank one to the line bundles on `X` along which the
tautological line bundle becomes the universal local system on `LS × X`. -/
theorem exists_forgetConnection : ∃ g : localSystems X Z ⟶ maps (schemePrestack X).toPrestack Z,
    ∀ L : (QCoh Z : SSet.{u + 1}) _⦋0⦌, (underlyingPullback (prod.map g (𝟙 _))).app (op ⦋0⦌)
        (tautologicalLineBundle L (schemePrestack X).toPrestack) =
      (underlyingPullback (prod.map (𝟙 _) (schemeToDeRham X))).app (op ⦋0⦌)
        (universalBundle L) := by
  obtain ⟨g, hg⟩ := exists_map_forall_pullback_tautologicalLineBundle
    (prod.map (𝟙 (localSystems X Z)) (schemeToDeRham X) ≫
      ObjectProperty.homMk (universalLocalSystem X Z))
  exact ⟨g, fun L => (hg L).trans (pullback_pullback _ _ L).symm⟩

/-- The map that forgets the connections of local systems. -/
def forgetConnection : localSystems X Z ⟶ maps (schemePrestack X).toPrestack Z :=
  (exists_forgetConnection X Z).choose

end ToDeRham

section FunctorsOnCurves

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {Z : Prestack k} {L : (QCoh Z : SSet.{u + 1}) _⦋0⦌}
  {a a' : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
  {m m' : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
  {D D' : ClassicalPrestack k → Prestack k}
  {t : D = ClassicalPrestack.toPrestack ⊕' D = ClassicalPrestack.deRham}
  {t' : D' = ClassicalPrestack.toPrestack ⊕' D' = ClassicalPrestack.deRham}
  {P : (QCoh (prod (maps (D (schemePrestack X)) Z) (D (picardPrestack X))) : SSet.{u + 1}) _⦋0⦌}
  {P' : (QCoh (prod (maps (D' (schemePrestack X)) Z) (D' (picardPrestack X))) :
    SSet.{u + 1}) _⦋0⦌}

/-- For the classifying stack of `𝔾ₘ` the Poincaré bundles, for some Abel–Jacobi map and some tensor
product map, are the Poincaré line bundles of `FurtherTheory.IsPoincareLineBundle`. -/
theorem isPoincareBundle_iff_isPoincareLineBundle {P : KernelSheaf X Z}
    {η : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z.obj}
    (hη : IsClassifyingStack k (AddMonoidAlgebra k ℤ) η) :
    (∃ (a₀ : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory)
        (m₀ : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory),
      IsPoincareBundle L a₀ m₀ P) ↔ FurtherTheory.IsPoincareLineBundle L P :=
  ⟨fun ⟨_, _, h⟩ => ⟨⟨η, hη⟩, _, _, h⟩, fun ⟨_, a₀, m₀, h⟩ => ⟨a₀, m₀, h⟩⟩

/-- Two Poincaré bundles, for line bundles with or without connection, have isomorphic values at
every line bundle on the curve if they have isomorphic values at the line bundles of points. -/
theorem nonempty_iso_valueAt_of_forall_point (hP : IsPoincareBundle L a m P t)
    (hP' : IsPoincareBundle L a' m' P' t') {W : Prestack k}
    {s : W ⟶ maps (D (schemePrestack X)) Z} {s' : W ⟶ maps (D' (schemePrestack X)) Z}
    {b : W ⟶ D (schemePrestack (ground k))} {b' : W ⟶ D' (schemePrestack (ground k))}
    (h : ∀ G : (schemePrestack (ground k)).toBasedCategory ⥤ᵇ (schemePrestack X).toBasedCategory,
      Nonempty (hoObj (valueAt s P ((b ≫ mapUnder t G) ≫ mapUnder t a)) ≅
        hoObj (valueAt s' P' ((b' ≫ mapUnder t' G) ≫ mapUnder t' a')))) (F : PointMap X) :
    Nonempty (hoObj (valueAt s P (b ≫ mapUnder t F)) ≅
      hoObj (valueAt s' P' (b' ≫ mapUnder t' F))) := by
  have := quasicategory_dgAlgebra k
  have hm := hasTensorValues (m := m) hP.2.2.2.1
  have hm' := hasTensorValues (m := m') hP'.2.2.2.1
  have hW := isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) W
  let v (G : PointMap X) := ((hP.2.2.2.2.1.pullback
    (prod.lift s (b ≫ mapUnder t G))).isUnit_toSkeleton hW).unit
  let v' (G : PointMap X) := ((hP'.2.2.2.2.1.pullback
    (prod.lift s' (b' ≫ mapUnder t' G))).isUnit_toSkeleton hW).unit
  have hv (G G' : PointMap X) (e : pointBundleClass (G.obj (groundObject k)) (G.w_obj _) =
      pointBundleClass (G'.obj (groundObject k)) (G'.w_obj _)) : v G = v G' ∧ v' G = v' G' := by
    obtain ⟨α⟩ := nonempty_natTrans_of_pointBundleClass_eq G G' e
    exact ⟨Units.ext (classOf_congr (nonempty_iso_valueAt_of_hom t s b α)),
      Units.ext (classOf_congr (nonempty_iso_valueAt_of_hom t' s' b' α))⟩
  have hpoint (G : (schemePrestack (ground k)).toBasedCategory ⥤ᵇ
      (schemePrestack X).toBasedCategory) : v (G.comp a) = v' (G.comp a') := by
    refine Units.ext (classOf_congr ?_)
    rw [← comp_mapUnder_comp, ← comp_mapUnder_comp]
    exact h G
  obtain ⟨M, hM, hFM⟩ := Scheme.LineClass.mk_surjective
    (pointBundleClass (F.obj (groundObject k)) (F.w_obj _))
  obtain ⟨E⟩ := DetCohomology.nonempty_twoChartCover X.hom
  obtain ⟨ev, hev, -⟩ := exists_hasLineDegree_iff E
    ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k))).hom
  obtain ⟨g, hg, hvF⟩ := value_eq_zpow
    (IsAbelJacobiMap.hasPointValues (exists_diagonal hP.2.2.1)) hm
    (fun G => v G / v' G) (fun G => Group.isUnit _)
    (fun G G' e => congrArg₂ (· / ·) (hv _ _ e).1 (hv _ _ e).2)
    (fun G G' => by
      rw [show v ((ClassicalPrestack.prodLift G G').comp m) = v G * v G' from
          Units.ext (classOf_valueAt_mul t s hP b G G'),
        show v' ((ClassicalPrestack.prodLift G G').comp m) = v' G * v' G' from
          (hv _ _ ((pointBundleClass_prodLift hm G G').trans
            (pointBundleClass_prodLift hm' G G').symm)).2.trans
              (Units.ext (classOf_valueAt_mul t' s' hP' b' G G')), mul_div_mul_comm])
    (fun G => div_eq_one.2 ((hpoint G).trans (hv _ _
      (LanglandsTheory.Poincare.pointBundleClass_comp_eq
        (IsAbelJacobiMap.hasPointValues (exists_diagonal hP'.2.2.1))
        (IsAbelJacobiMap.hasPointValues (exists_diagonal hP.2.2.1)) G)).2)) F hM hFM.symm
          ((hev ⟨M, hM⟩ (ev ⟨M, hM⟩)).2 rfl)
  rw [show g = 1 from Units.ext hg, one_zpow, Units.val_one] at hvF
  have := isEquivalence_underlyingToColours (⟨(QCohTensor W : SSet.{u + 1}), qcohProj W, hW⟩ :
      SymmetricMonoidalInfinityCategory.{u + 1})
  obtain ⟨i⟩ := Quotient.exact (congrArg Units.val (div_eq_one.1 hvF))
  exact ⟨(underlyingToColours _).preimageIso i⟩

/-- **Uniqueness**, for line bundles with or without connection: two Poincaré bundles of one line
bundle have isomorphic values at every line bundle on the curve, for every family. -/
theorem nonempty_iso_valueAt {P' : (QCoh (prod (maps (D (schemePrestack X)) Z)
      (D (picardPrestack X))) : SSet.{u + 1}) _⦋0⦌}
    (hP : IsPoincareBundle L a m P t) (hP' : IsPoincareBundle L a' m' P' t)
    {W : Prestack k} (s : W ⟶ maps (D (schemePrestack X)) Z)
    (b : W ⟶ D (schemePrestack (ground k))) (F : PointMap X) :
    Nonempty (hoObj (valueAt s P (b ≫ mapUnder t F)) ≅
      hoObj (valueAt s P' (b ≫ mapUnder t F))) :=
  nonempty_iso_valueAt_of_forall_point hP hP' (fun _ =>
    ⟨(nonempty_iso_valueAt_abelJacobi t s hP _).some ≪≫
      (nonempty_iso_valueAt_abelJacobi t s hP' _).some.symm⟩) F

/-- **The two Poincaré bundles agree** on `LS × Pic`: at every line bundle on the curve the one with
connection has the value that the one without connection has when the connections of the local
systems are forgotten. -/
theorem nonempty_iso_valueAt_forgetConnection {P : BundleSheaf X Z} {P' : KernelSheaf X Z}
    (hP : IsPoincareBundle L a m P) (hP' : IsPoincareBundle L a' m' P')
    {W : Prestack k} (s : W ⟶ localSystems X Z) (b : W ⟶ (schemePrestack (ground k)).toPrestack)
    (F : PointMap X) :
    Nonempty (hoObj (valueAt (s ≫ forgetConnection X Z) P (b ≫ ClassicalPrestack.toPrestackMap F)) ≅
      hoObj (valueAt s P' ((b ≫ schemeToDeRham (ground k)) ≫ ClassicalPrestack.deRhamMap F))) := by
  let g := forgetConnection X Z
  have hg := (exists_forgetConnection X Z).choose_spec L
  refine nonempty_iso_valueAt_of_forall_point (t := .inl rfl) (t' := .inr rfl) hP hP'
    (fun G => ?_) F
  let q := b ≫ ClassicalPrestack.toPrestackMap G
  have e₁ : (underlyingPullback (prod.lift s q)).app (op ⦋0⦌)
      ((underlyingPullback (prod.map g (𝟙 _))).app (op ⦋0⦌)
        (tautologicalLineBundle L (schemePrestack X).toPrestack)) =
      (underlyingPullback (prod.lift (s ≫ g) q)).app (op ⦋0⦌)
        (tautologicalLineBundle L (schemePrestack X).toPrestack) :=
    (pullback_pullback _ _ _).trans (congrArg (fun f => (underlyingPullback f).app (op ⦋0⦌) _)
      ((prod.lift_map _ _ _ _).trans (congrArg (prod.lift _) (Category.comp_id _))))
  have e₂ : (underlyingPullback (prod.lift s q)).app (op ⦋0⦌)
      ((underlyingPullback (prod.map (𝟙 _) (schemeToDeRham X))).app (op ⦋0⦌)
        (universalBundle L)) =
      (underlyingPullback (prod.lift s (b ≫ ClassicalPrestack.toPrestackMap G ≫
        schemeToDeRham X))).app (op ⦋0⦌) (universalBundle L) :=
    (pullback_pullback _ _ _).trans (congrArg (fun f => (underlyingPullback f).app (op ⦋0⦌) _)
      ((prod.lift_map _ _ _ _).trans (congrArg₂ prod.lift (Category.comp_id _)
        (Category.assoc _ _ _))))
  obtain ⟨j⟩ := nonempty_iso_pullback_lift s b (areNaturallyEquivalentOver_toDeRham G)
    (universalBundle L)
  exact ⟨(nonempty_iso_valueAt_abelJacobi (.inl rfl) (s ≫ g) hP _).some ≪≫
    eqToIso (congrArg hoObj (e₁.symm.trans ((congrArg _ hg).trans e₂))) ≪≫ j ≪≫
    (nonempty_iso_valueAt_abelJacobi (.inr rfl) s hP' _).some.symm⟩

/-- Non-examples, for line bundles with or without connection: the constant map does not do for the
Abel–Jacobi map, nor the first projection for the tensor product. -/
theorem not_isPoincareBundle_other_maps :
    ¬ IsPoincareBundle L (constantPicardMap X) m P t ∧
      ¬ IsPoincareBundle L a (picardSquareFst X) P t :=
  ⟨fun hP => not_hasPointValues_constantPicardMap X
      (IsAbelJacobiMap.hasPointValues (exists_diagonal hP.2.2.1)),
    fun hP => not_hasTensorValues_picardSquareFst X
      (IsAbelJacobiMap.hasPointValues (exists_diagonal hP.2.2.1))
      (hasTensorValues hP.2.2.2.1)⟩

end FunctorsOnCurves

section Examples

/-- Some prestack has a trivial line bundle that does not generate. -/
theorem exists_structureSheaf_not_generating (k : Type u) [CommRing k] [Algebra ℚ k]
    [Nontrivial k] : ∃ Z : Prestack k,
      IsLineBundle Z (structureSheaf Z) ∧ ¬ IsGeneratingLineBundle Z (structureSheaf Z) := by
  obtain ⟨Z, L, hL, hne⟩ := SignLineBundle.exists_isLineBundle_not_iso k
  exact ⟨Z, AmpleSheafSanity.isLineBundle_structureSheaf Z,
    not_isGeneratingLineBundle_structureSheaf hL hne⟩

/-- Some universal local system of a line bundle is non-trivial. -/
theorem exists_universalBundle_not_iso_structureSheaf (k : Type u) [CommRing k] [Algebra ℚ k]
    [Nontrivial k] : ∃ (Z : Prestack k) (L : (QCoh Z : SSet.{u + 1}) _⦋0⦌), IsEmpty
      (hoObj (structureSheaf _) ≅
        hoObj (universalBundle (X := Over.mk (𝟙 (Spec (CommRingCat.of k)))) L)) := by
  obtain ⟨Z, L, -, hne⟩ := SignLineBundle.exists_isLineBundle_not_iso k
  exact ⟨Z, L, isEmpty_iso_universalBundle_structureSheaf hne (BasePoint.baseSection k)⟩

open LanglandsTheory.RankOne.CyclicPicard in
/-- Some line bundle on a point is not inverse to itself, even after pullback to a prestack with a
point. -/
theorem exists_forall_not_hasUnitTensor_pullback :
    ∃ (k : Type) (_ : CommRing k) (_ : Algebra ℚ k) (L : (QCoh (point k) : SSet.{1}) _⦋0⦌),
      IsLineBundle (point k) L ∧ ∀ {Y : Prestack k} (_ : point k ⟶ Y) (f : Y ⟶ point k),
        ¬ HasUnitTensor Y ((underlyingPullback f).app (op ⦋0⦌) L)
          ((underlyingPullback f).app (op ⦋0⦌) L) := by
  obtain ⟨L, M, hL, -, h, hne⟩ := exists_generator_and_inverse
  have := quasicategory_dgAlgebra GluedPlanes
  refine ⟨GluedPlanes, inferInstance, inferInstance, L, hL.1, fun {Y} y f h' => ?_⟩
  have e := hasUnitTensor_pullback y h'
  rw [pullback_pullback, pullback_point_self] at e
  have hc : classOf M = classOf L :=
    left_inv_eq_right_inv ((hasUnitTensor_iff M L).1 h) ((hasUnitTensor_iff L L).1 e)
  obtain ⟨i⟩ := Quotient.exact hc
  have := isEquivalence_underlyingToColours
    (⟨(QCohTensor (point GluedPlanes) : SSet.{1}), qcohProj _,
      isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj _) _⟩ :
        SymmetricMonoidalInfinityCategory.{1})
  exact hne.false ((underlyingToColours _).preimageIso i)

/-- The universal local system has the sign of `L`: in general it is not inverse to `L`. -/
theorem exists_universalBundle_not_inverse :
    ∃ (k : Type) (_ : CommRing k) (_ : Algebra ℚ k) (L : (QCoh (point k) : SSet.{1}) _⦋0⦌),
      IsLineBundle (point k) L ∧
        ¬ HasUnitTensor _ ((underlyingPullback (toPoint _)).app (op ⦋0⦌) L)
          (universalBundle (X := Over.mk (𝟙 (Spec (CommRingCat.of k)))) L) := by
  obtain ⟨k, _, _, L, hL, h⟩ := exists_forall_not_hasUnitTensor_pullback
  obtain ⟨σ⟩ := BasePoint.nonempty_point_localSystems (Over.mk (𝟙 (Spec (CommRingCat.of k))))
  refine ⟨k, inferInstance, inferInstance, L, hL, ?_⟩
  rw [universalBundle_point]
  exact h (prod.lift σ (BasePoint.baseSection k)) (toPoint _)

/-- The local system of a point of `LS` has the sign of `L`: in general it is not inverse to
`L`. -/
theorem exists_bundleOfPoint_not_inverse :
    ∃ (k : Type) (_ : CommRing k) (_ : Algebra ℚ k) (L : (QCoh (point k) : SSet.{1}) _⦋0⦌)
      (σ : point k ⟶ localSystems (Over.mk (𝟙 (Spec (CommRingCat.of k)))) (point k)),
      IsLineBundle (point k) L ∧
        ¬ HasUnitTensor _ ((underlyingPullback (toPoint _)).app (op ⦋0⦌) L)
          (bundleOfPoint L σ) := by
  obtain ⟨k, _, _, L, hL, h⟩ := exists_forall_not_hasUnitTensor_pullback
  obtain ⟨σ⟩ := BasePoint.nonempty_point_localSystems (Over.mk (𝟙 (Spec (CommRingCat.of k))))
  refine ⟨k, inferInstance, inferInstance, L, σ, hL, ?_⟩
  rw [bundleOfPoint_point]
  exact h (BasePoint.baseSection k) (toPoint _)

open LanglandsTheory.RankOne in
/-- A generating line bundle can have an inverse that is none of its powers; then neither the
structure sheaf nor its square generates. -/
theorem exists_generator_inverse_not_power :
    ∃ (k : Type) (_ : CommRing k) (_ : Algebra ℚ k) (L M : (QCoh (point k) : SSet.{1}) _⦋0⦌),
      IsGeneratingLineBundle (point k) L ∧ IsLineBundle (point k) M ∧
      (∀ n t, IsPowerOf (qcohProj (point k)) n L.1 t.1 → IsEmpty (hoObj M ≅ hoObj t)) ∧
      ¬ IsGeneratingLineBundle (point k) (structureSheaf (point k)) ∧
      ∃ t, IsPowerOf (qcohProj (point k)) 2 L.1 t.1 ∧ ¬ IsGeneratingLineBundle (point k) t :=
  ⟨CyclicPicard.GluedPlanes, inferInstance, inferInstance,
    CyclicPicard.exists_generator_gluedPlanes⟩

open LanglandsTheory.RankOne.CyclicPicard in
/-- A generating line bundle generates with exponents above one: a line bundle can be neither the
zeroth nor the first power of a generator nor inverse to one of them. -/
theorem exists_generator_exponent_above_one :
    ∃ (k : Type) (_ : CommRing k) (_ : Algebra ℚ k) (L N : (QCoh (point k) : SSet.{1}) _⦋0⦌),
      IsGeneratingLineBundle (point k) L ∧ IsLineBundle (point k) N ∧
      ∀ n ≤ 1, ∀ s, IsPowerOf (qcohProj (point k)) n L.1 s.1 →
        IsEmpty (hoObj N ≅ hoObj s) ∧ ¬ HasUnitTensor (point k) N s := by
  refine ⟨GluedPlanes, inferInstance, inferInstance, ?_⟩
  obtain ⟨g₀, hg₀⟩ := exists_generator_pic
  obtain ⟨g, hgen, hfree⟩ := exists_generator_zeroHomology GluedPlanes hg₀
  obtain ⟨L, hL, hLc⟩ := exists_lineBundle_hasClass GluedPlanes g
  obtain ⟨N, hN, hNc⟩ := exists_lineBundle_hasClass GluedPlanes (g ^ 2)
  refine ⟨L, N, isGeneratingLineBundle_of_hasClass GluedPlanes hgen hL hLc, hN,
    fun n hn s hs => ?_⟩
  have hsc := hasClass_of_isPowerOf GluedPlanes hs hLc
  refine ⟨⟨fun i => ?_⟩, fun h => ?_⟩
  · have e := (hNc.nonempty_iso_iff (deg_groundSemifree_eq_bot GluedPlanes) hsc).1
      (nonempty_hoObj_iso_iff.1 ⟨i⟩)
    have := hfree (2 - n) (by rw [zpow_sub, zpow_natCast, ← e, zpow_two, sq, mul_inv_cancel])
    omega
  · have e := (hasUnitTensor_iff_mul_eq_one GluedPlanes hNc hsc).1 h
    have := hfree (2 + n) (by rw [zpow_add, zpow_natCast, zpow_two, ← sq, e])
    omega

/-- A line bundle that restricts to the inverse of the local system alone is no eigen line bundle,
whatever the tensor product map. -/
theorem exists_dual_not_isEigenLineBundle :
    ∃ (k : Type) (_ : CommRing k) (_ : Algebra ℚ k) (L : (QCoh (point k) : SSet.{1}) _⦋0⦌)
      (σ : point k ⟶ localSystems (Over.mk (𝟙 (Spec (CommRingCat.of k)))) (point k))
      (d : (QCoh (picardPrestack (Over.mk (𝟙 (Spec (CommRingCat.of k))))).deRham :
        SSet.{1}) _⦋0⦌),
      IsLineBundle _ d ∧
      HasUnitTensor (schemeDeRham (ground k)) ((underlyingPullback
        (ClassicalPrestack.deRhamMap (constantPicardMap (ground k)) :
          schemeDeRham (ground k) ⟶ _)).app (op ⦋0⦌) d) (bundleOfPoint L σ) ∧
      ∀ m : (picardSquare (ground k)).toBasedCategory ⥤ᵇ
          (picardPrestack (ground k)).toBasedCategory,
        ¬ IsEigenLineBundle L (constantPicardMap (ground k)) m σ d := by
  obtain ⟨L, σ, d, -, hd, hne⟩ := LanglandsTheory.RankOne.CyclicPicard.exists_eigen_dual
  exact ⟨_, inferInstance, inferInstance, L, σ, d, hd.1,
    hd.2.resolve_left (not_nonempty_iff.2 hne), fun _ h => not_nonempty_iff.2 hne h.2.1⟩

end Examples

end LanglandsStatement.PoincareSanity

/-! ### Eigen line bundles -/

namespace AdditionalLemmas.EigenLineBundleSanity

open LanglandsStatement LanglandsStatement.PoincareSanity

/-- The map `(x, M) ↦ m (a x, M)` at the points given by two maps. -/
theorem deRhamMap_prodLift_twist {k : Type u} [CommRing k] {A B C W : ClassicalPrestack k}
    (a : A.toBasedCategory ⥤ᵇ B.toBasedCategory)
    (m : (B.prod B).toBasedCategory ⥤ᵇ C.toBasedCategory)
    (x : W.toBasedCategory ⥤ᵇ A.toBasedCategory) (M : W.toBasedCategory ⥤ᵇ B.toBasedCategory) :
    ClassicalPrestack.deRhamMap (ClassicalPrestack.prodLift x M) ≫
      ClassicalPrestack.deRhamMap ((ClassicalPrestack.prodLift
        ((ClassicalPrestack.fiberProductFst _ _).comp a)
          (ClassicalPrestack.fiberProductSnd _ _)).comp m) =
        ClassicalPrestack.deRhamMap ((ClassicalPrestack.prodLift (x.comp a) M).comp m) :=
  (deRhamMap_comp _ _).symm.trans (congrArg ClassicalPrestack.deRhamMap
    (rfl : (ClassicalPrestack.prodLift x M).comp ((ClassicalPrestack.prodLift
        ((ClassicalPrestack.fiberProductFst _ _).comp a)
          (ClassicalPrestack.fiberProductSnd _ _)).comp m) =
            (ClassicalPrestack.prodLift (x.comp a) M).comp m))

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- Tensor products of sheaves are kept by pullback. -/
theorem isTensorOf_pullback {V W : Prestack k} (f : V ⟶ W) {x y t : (QCoh W : SSet.{u + 1}) _⦋0⦌}
    (h : InfinityCat.IsTensorOf (qcohProj W) ![x.1, y.1] t.1) :
    InfinityCat.IsTensorOf (qcohProj V)
      ![((underlyingPullback f).app (op ⦋0⦌) x).1, ((underlyingPullback f).app (op ⦋0⦌) y).1]
      ((underlyingPullback f).app (op ⦋0⦌) t).1 := by
  have := quasicategory_dgAlgebra k
  refine (congrArg (fun z => InfinityCat.IsTensorOf (qcohProj V) z _) ?_).mp
    (h.map (isSymMonFunctor_pullback (isCoCartesianFamily_moduleFamilyProj k) f))
  funext i
  fin_cases i <;> rfl

variable {X : Over (Spec (CommRingCat.of k))} {Z : Prestack k} {L : (QCoh Z : SSet.{u + 1}) _⦋0⦌}
  {a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
  {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
  {σ : point k ⟶ localSystems X Z}
  {d : (QCoh (picardPrestack X).deRham : SSet.{u + 1}) _⦋0⦌}

/-- **The Hecke operator at a point**: in every family, the value of an eigen line bundle of `σ` at
`M(x)` is the tensor product of the fibre of the local system at `x` and the value at `M`. -/
theorem isTensorOf_value (hd : IsEigenLineBundle L a m σ d) {W : ClassicalPrestack k}
    (x : W.toBasedCategory ⥤ᵇ (schemePrestack X).toBasedCategory)
    (M : W.toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory) :
    InfinityCat.IsTensorOf (qcohProj W.deRham)
      ![((underlyingPullback (ClassicalPrestack.deRhamMap x : _ ⟶ schemeDeRham X)).app (op ⦋0⦌)
          (bundleOfPoint L σ)).1,
        ((underlyingPullback (ClassicalPrestack.deRhamMap M)).app (op ⦋0⦌) d).1]
      ((underlyingPullback (ClassicalPrestack.deRhamMap
        ((ClassicalPrestack.prodLift (x.comp a) M).comp m))).app (op ⦋0⦌) d).1 := by
  have h := isTensorOf_pullback (ClassicalPrestack.deRhamMap (ClassicalPrestack.prodLift x M))
    hd.2.2
  have key : ∀ {V V' V'' : Prestack k} {f : V ⟶ V'} {g : V' ⟶ V''} {h : V ⟶ V''} (_ : f ≫ g = h)
      (N : (QCoh V'' : SSet.{u + 1}) _⦋0⦌), ((underlyingPullback f).app (op ⦋0⦌)
        ((underlyingPullback g).app (op ⦋0⦌) N)).1 = ((underlyingPullback h).app (op ⦋0⦌) N).1 := by
    rintro _ _ _ f g _ rfl N
    exact congrArg Subtype.val (pullback_pullback f g N)
  refine (congrArg₂ (InfinityCat.IsTensorOf (qcohProj W.deRham)) (funext fun i => ?_)
    (key (deRhamMap_prodLift_twist a m x M) d)).mp h
  fin_cases i
  · exact key (deRhamMap_prodLift_fst x M) (bundleOfPoint L σ)
  · exact key (deRhamMap_prodLift_snd x M) d

/-- **Two points**: the pullback of an eigen line bundle along `(x, y) ↦ O(x + y)` is the exterior
product of two copies of the local system. -/
theorem isTensorOf_value_add (hd : IsEigenLineBundle L a m σ d) {W : ClassicalPrestack k}
    (x y : W.toBasedCategory ⥤ᵇ (schemePrestack X).toBasedCategory) :
    InfinityCat.IsTensorOf (qcohProj W.deRham)
      ![((underlyingPullback (ClassicalPrestack.deRhamMap x : _ ⟶ schemeDeRham X)).app (op ⦋0⦌)
          (bundleOfPoint L σ)).1,
        ((underlyingPullback (ClassicalPrestack.deRhamMap y : _ ⟶ schemeDeRham X)).app (op ⦋0⦌)
          (bundleOfPoint L σ)).1]
      ((underlyingPullback (ClassicalPrestack.deRhamMap
        ((ClassicalPrestack.prodLift (x.comp a) (y.comp a)).comp m))).app (op ⦋0⦌) d).1 := by
  refine isTensorOf_pair_congr ⟨Iso.refl _⟩ ?_ ⟨Iso.refl _⟩ (isTensorOf_value hd x (y.comp a))
  obtain ⟨i⟩ := ZeroOnPoint.map_iso
    (underlyingPullback (ClassicalPrestack.deRhamMap y : _ ⟶ schemeDeRham X)) hd.2.1
  refine ⟨eqToIso (congrArg hoObj ?_) ≪≫ i⟩
  refine Eq.trans ?_ (pullback_pullback (ClassicalPrestack.deRhamMap y : _ ⟶ schemeDeRham X)
    (ClassicalPrestack.deRhamMap a) d).symm
  exact congrArg (fun f => (underlyingPullback f).app (op ⦋0⦌) d) (deRhamMap_comp y a)

/-! ### Constant line bundles -/

section Constant

variable {L M : (QCoh (point k) : SSet.{u + 1}) _⦋0⦌} (σ : point k ⟶ localSystems X (point k))

/-- Along every map from `X` the constant line bundle of `L` on `Pic_dR` restricts to the constant
local system. -/
theorem nonempty_iso_restriction_constant :
    Nonempty (hoObj ((underlyingPullback (ClassicalPrestack.deRhamMap a : schemeDeRham X ⟶ _)).app
        (op ⦋0⦌) ((underlyingPullback (toPoint (picardPrestack X).deRham)).app (op ⦋0⦌) L)) ≅
      hoObj (bundleOfPoint L σ)) :=
  ⟨eqToIso (congrArg hoObj ((pullback_pullback _ _ L).trans (bundleOfPoint_point L σ).symm))⟩

variable {σ}

/-- If a constant line bundle on `Pic_dR` is an eigen line bundle of a constant local system, then its
sheaf is that of the local system, and is its own square. -/
theorem nonempty_iso_and_isTensorOf_of_constant
    (hd : IsEigenLineBundle L a m σ
      ((underlyingPullback (toPoint (picardPrestack X).deRham)).app (op ⦋0⦌) M))
    (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) :
    Nonempty (hoObj M ≅ hoObj L) ∧
      InfinityCat.IsTensorOf (qcohProj (point k)) ![L.1, M.1] M.1 := by
  let p := ClassicalPrestack.ofFunctorMap ((Scheme.schemePoints (.of k)).map x)
  let s : point k ⟶ schemeDeRham X := BasePoint.baseSection k ≫ ClassicalPrestack.deRhamMap p
  have h := isTensorOf_pullback (BasePoint.baseSection k) (isTensorOf_value hd p (p.comp a))
  have key : ∀ {Y Y' : Prestack k} (f : point k ⟶ Y) (g : Y ⟶ Y')
      (N : (QCoh (point k) : SSet.{u + 1}) _⦋0⦌), (underlyingPullback f).app (op ⦋0⦌)
        ((underlyingPullback g).app (op ⦋0⦌)
          ((underlyingPullback (toPoint Y')).app (op ⦋0⦌) N)) = N := fun f g N =>
    (congrArg _ (pullback_pullback _ _ N)).trans
      ((pullback_pullback _ _ N).trans (pullback_point_self _ N))
  constructor
  · obtain ⟨i⟩ := ZeroOnPoint.map_iso (underlyingPullback s) hd.2.1
    exact ⟨eqToIso (congrArg hoObj (key s (ClassicalPrestack.deRhamMap a) M).symm) ≪≫ i ≪≫
      eqToIso (congrArg hoObj ((congrArg _ (bundleOfPoint_point L σ)).trans
        ((pullback_pullback _ _ L).trans (pullback_point_self _ L))))⟩
  · refine (congrArg₂ (InfinityCat.IsTensorOf (qcohProj (point k))) (funext fun i => ?_)
      (congrArg Subtype.val (key _ _ M))).mp h
    fin_cases i
    · refine Eq.trans ?_ (congrArg Subtype.val (key (BasePoint.baseSection k)
        (ClassicalPrestack.deRhamMap p : _ ⟶ schemeDeRham X) L))
      exact congrArg (fun N => ((underlyingPullback (BasePoint.baseSection k)).app (op ⦋0⦌)
        ((underlyingPullback (ClassicalPrestack.deRhamMap p : _ ⟶ schemeDeRham X)).app
          (op ⦋0⦌) N)).1) (bundleOfPoint_point L σ)
    · exact congrArg Subtype.val (key _ _ M)

end Constant

open LanglandsTheory.RankOne.CyclicPicard in
/-- Over some ring there is a non-trivial line bundle. -/
theorem exists_isLineBundle_not_iso :
    ∃ (k : Type) (_ : CommRing k) (_ : Algebra ℚ k) (L : (QCoh (point k) : SSet.{1}) _⦋0⦌),
      IsLineBundle (point k) L ∧ IsEmpty (hoObj L ≅ hoObj (structureSheaf (point k))) := by
  obtain ⟨L, M, hL, -, h, hne⟩ := exists_generator_and_inverse
  have := quasicategory_dgAlgebra GluedPlanes
  refine ⟨GluedPlanes, inferInstance, inferInstance, L, hL.1, ⟨fun i => ?_⟩⟩
  have hM := (hasUnitTensor_iff M L).1 h
  rw [classOf_eq_one_iff.2 ⟨i⟩, mul_one, classOf_eq_one_iff] at hM
  exact hne.false (hM.some ≪≫ i.symm)

/-- **Non-example**: a non-trivial constant line bundle on `Pic_dR` restricts to the constant local
system along the Abel–Jacobi map of the affine line, but does not have the Hecke property. -/
theorem exists_constant_not_isEigenLineBundle :
    ∃ (k : Type) (_ : CommRing k) (_ : Algebra ℚ k) (L : (QCoh (point k) : SSet.{1}) _⦋0⦌),
      IsLineBundle (point k) L ∧
      ∀ (a : (schemePrestack (AffineLine.line (.of k))).toBasedCategory ⥤ᵇ
          (picardPrestack (AffineLine.line (.of k))).toBasedCategory)
        (m : (picardSquare (AffineLine.line (.of k))).toBasedCategory ⥤ᵇ
          (picardPrestack (AffineLine.line (.of k))).toBasedCategory)
        (σ : point k ⟶ localSystems (AffineLine.line (.of k)) (point k)),
        ¬ IsEigenLineBundle L a m σ ((underlyingPullback (toPoint _)).app (op ⦋0⦌) L) := by
  obtain ⟨k, _, _, L, hL, hne⟩ := exists_isLineBundle_not_iso
  have := quasicategory_dgAlgebra k
  refine ⟨k, inferInstance, inferInstance, L, hL, fun a m σ hd => ?_⟩
  obtain ⟨i⟩ := (isTensorOf_pair_iff (C := ⟨(QCohTensor (point k) : SSet.{1}), qcohProj _,
    isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj _) _⟩)).1
      (nonempty_iso_and_isTensorOf_of_constant hd (origin k)).2
  have hc : classOf L = classOf L * classOf L :=
    Eq.trans (Quotient.sound ⟨i⟩) (Skeleton.toSkeleton_tensorObj _ _)
  obtain ⟨M, -, o, ho, ho₀⟩ := hL.2
  have hM : classOf M * classOf L = 1 :=
    (mul_comm _ _).trans ((hasUnitTensor_iff L M).1 ⟨o, ho, ho₀⟩)
  have e := congrArg (classOf M * ·) hc
  rw [← mul_assoc, hM, one_mul] at e
  exact hne.false (classOf_eq_one_iff.1 e.symm).some

/-- **Non-example**: a non-trivial constant line bundle on `Pic_dR` has the Hecke property for the
trivial local system, but does not restrict to it along the Abel–Jacobi map. -/
theorem exists_constant_not_isEigenLineBundle_structureSheaf :
    ∃ (k : Type) (_ : CommRing k) (_ : Algebra ℚ k) (M : (QCoh (point k) : SSet.{1}) _⦋0⦌),
      IsLineBundle (point k) M ∧
      ∀ (a : (schemePrestack (AffineLine.line (.of k))).toBasedCategory ⥤ᵇ
          (picardPrestack (AffineLine.line (.of k))).toBasedCategory)
        (m : (picardSquare (AffineLine.line (.of k))).toBasedCategory ⥤ᵇ
          (picardPrestack (AffineLine.line (.of k))).toBasedCategory)
        (σ : point k ⟶ localSystems (AffineLine.line (.of k)) (point k)),
        ¬ IsEigenLineBundle (structureSheaf (point k)) a m σ
          ((underlyingPullback (toPoint _)).app (op ⦋0⦌) M) := by
  obtain ⟨k, _, _, M, hM, hne⟩ := exists_isLineBundle_not_iso
  exact ⟨k, inferInstance, inferInstance, M, hM, fun a m σ hd =>
    hne.false (nonempty_iso_and_isTensorOf_of_constant hd (origin k)).1.some⟩

end AdditionalLemmas.EigenLineBundleSanity

end
