import Canon.ClassicalLanglands.Picard.Maps.AbelJacobi
import Canon.ClassicalLanglands.Picard.Maps.Tensor
import Canon.DerivedGeometry.AmpleSheaf
import Canon.DerivedGeometry.ClassicalAmong.Extension
import Canon.DerivedGeometry.ClassifyingStack
import Canon.DerivedGeometry.PointPrestack
import Canon.DerivedGeometry.PrestackProduct
import Canon.LanglandsStatement.LocalSystem
import Canon.Lemmas.ClassicalLanglands.Picard.AbelJacobiUnique
import Canon.AlgebraicTopology.Quasicategory.Stable
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# The Poincaré line bundle of a curve

For `Z = pt/𝔾_m` the line bundles on a prestack `S` are the maps `S ⟶ Z`, and a generating line
bundle on `Z` gives the universal one on `Maps(S, Z) × S`.  Let `S` be a curve `X`, or `X_dR`, whose
line bundles are the local systems of rank one on `X`.  The Poincaré bundle is the line bundle on
`Maps(X, Z) × Pic`, or on `Maps(X_dR, Z) × Pic_dR`, that restricts to the universal one along the
Abel–Jacobi map and is multiplicative for the tensor product of line bundles on `X`.

## Main definitions

* `DerivedGeometry.Prestack.IsGeneratingLineBundle Z L`: `L` generates the line bundles on `Z`.
* `LanglandsStatement.universalBundle L`, `LanglandsStatement.bundleOfPoint L σ`: local systems
  as sheaves on de Rham prestacks.
* `LanglandsStatement.tautologicalLineBundle L S`: the universal line bundle on `Maps(S, Z) × S`.
* `LanglandsStatement.IsPoincareBundle L a m P`: `P` is a Poincaré bundle.
* `LanglandsStatement.IsEigenLineBundle L a m σ d`: `d` restricts to `σ` and has the Hecke property.
-/

noncomputable section

universe u

open CategoryTheory Simplicial SSet AlgebraicGeometry DerivedGeometry InfinityCat

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] (Z : Prestack k)

/-- The tensor product of the sheaves `M` and `N` is a unit. -/
def HasUnitTensor (M N : (QCoh Z : SSet.{u + 1}) _⦋0⦌) : Prop :=
  ∃ o : (QCohTensor Z : SSet.{u + 1}) _⦋0⦌,
    IsTensorOf (qcohProj Z) ![M.1, N.1] o ∧ IsTensorOf (qcohProj Z) ![] o

/-- A line bundle `L` on `Z` **generates** if every line bundle on `Z` is a tensor power of it or
inverse to one.  On `pt/𝔾_m` over a field these are the tautological line bundle and its dual.  The
line bundle on `pt/𝔾_m` of the character of weight one generates:
`SatakeTheory.Tori.exists_standardLine`.

See more: standard textbooks
Convention: a condition on an object, as tensor powers are fixed up to equivalence only. -/
def IsGeneratingLineBundle (L : (QCoh Z : SSet.{u + 1}) _⦋0⦌) : Prop :=
  IsLineBundle Z L ∧ ∀ M : (QCoh Z : SSet.{u + 1}) _⦋0⦌, IsLineBundle Z M →
    ∃ (n : ℕ) (t : (QCoh Z : SSet.{u + 1}) _⦋0⦌),
      IsPowerOf (qcohProj Z) n L.1 t.1 ∧
        (Nonempty (hoObj M ≅ hoObj t) ∨ HasUnitTensor Z M t)

end DerivedGeometry.Prestack

namespace LanglandsStatement

open ClassicalLanglands

variable {k : Type u} [CommRing k] [Algebra ℚ k] {X : Over (Spec (CommRingCat.of k))}
  {Z : Prestack k} (L : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌)

/-- The universal local system as a sheaf: the pullback of `L` to `LS × X_dR` along evaluation.
For `Z = pt/𝔾_m` and a generating `L` it is the universal line bundle with connection on `X`.
Here `X` is any scheme over any commutative `ℚ`-algebra `k`; in the source it is a smooth and
complete curve over a field of characteristic zero.

See more: glc-i-construction-functor p.13
Convention: any target Z and sheaf L are allowed; LS is the first factor. -/
def universalBundle :
    (Prestack.QCoh (Prestack.prod (localSystems X Z) (schemeDeRham X)) : SSet.{u + 1}) _⦋0⦌ :=
  (Prestack.underlyingPullback (ObjectProperty.homMk (universalLocalSystem X Z) :
    Prestack.prod (localSystems X Z) (schemeDeRham X) ⟶ Z)).app _ L

/-- The local system of a point `σ` of `LS` as a sheaf on `X_dR`: the restriction of the
universal one to `σ`.  Here `X` is any scheme over any commutative `ℚ`-algebra `k`; in the source
it is a smooth and complete curve over a field of characteristic zero.

See more: glc-i-construction-functor p.13
Convention: any target Z and sheaf L are allowed; points are maps from the point. -/
def bundleOfPoint (σ : Prestack.point k ⟶ localSystems X Z) :
    (Prestack.QCoh (schemeDeRham X) : SSet.{u + 1}) _⦋0⦌ :=
  (Prestack.underlyingPullback (Prestack.prod.lift (Prestack.toPoint (schemeDeRham X) ≫ σ)
    (𝟙 (schemeDeRham X)))).app _ (universalBundle L)

variable (a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory)
  (m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory)

omit [Algebra ℚ k] in
/-- The maps between prestacks form a left fibration. -/
theorem leftFibrations_maps (S Z : Prestack k) :
    leftFibrations (mappingFibration S.obj Z.obj).hom :=
  have := animatedAlgebras.quasicategory k
  mappingFibration.leftFibrations_hom Z.property

/-- The prestack of maps from `S` to `Z`. -/
def maps (S Z : Prestack k) : Prestack k :=
  ⟨mappingFibration S.obj Z.obj, leftFibrations_maps S Z⟩

/-- The **universal line bundle** on `Maps(S, Z) × S`, for a line bundle `L` on `Z`: the pullback of
`L` along the evaluation map `Maps(S, Z) × S ⟶ Z`.  For `S = X_dR` it is `universalBundle L`.

See more: standard textbooks
Convention: any prestacks S and Z and any quasi-coherent sheaf L on Z are allowed; the prestack of maps is the first factor. -/
def tautologicalLineBundle (S : Prestack k) :
    (Prestack.QCoh (Prestack.prod (maps S Z) S) : SSet.{u + 1}) _⦋0⦌ :=
  (Prestack.underlyingPullback
    (ObjectProperty.homMk (mappingFibration.eval S.obj Z.obj) : _ ⟶ Z)).app _ L

/-- The map `D Y ⟶ D W` of a morphism `f : Y ⟶ W`. -/
def mapUnder {D : ClassicalPrestack k → Prestack k}
    (t : D = ClassicalPrestack.toPrestack ⊕' D = ClassicalPrestack.deRham)
    {Y W : ClassicalPrestack k} (f : Y.toBasedCategory ⥤ᵇ W.toBasedCategory) : D Y ⟶ D W :=
  match D, t with
  | _, .inl rfl => ClassicalPrestack.toPrestackMap f
  | _, .inr rfl => ClassicalPrestack.deRhamMap f

set_option maxHeartbeats 1000000 in
/-- A sheaf `P` on `Maps(D X, Z) × D Pic` is a **Poincaré line bundle** if it is a line bundle that
pairs a line bundle `E` on `D X` with the line bundle `O(x)` of a point `x` of `X` to the fibre of
`E` at `x`, and is multiplicative in the line bundle on `X`.  On a smooth projective curve `X` these
are exactly the sheaves isomorphic to the line bundle of the Weil pairing, for `X_dR` with its
connection along `Pic`: `LanglandsStatement.exists_isPoincareBundle_iff`, for `T = 𝔾_m` over an
algebraically closed field of characteristic zero.  Here `D` is one of two functors:

* `D Y = Y`: then `P` is the bundle on `Bun_T × Bun_Ť` given by the Weil pairing;
* `D Y = Y_dR`: then `E` is a local system `σ` of rank one, and `P` is a bundle on `LS × Pic_dR`,
  the Poincaré line bundle with its connection along `Pic`: on `LS × Pic` it is the inverse image of
  the bundle of the Weil pairing.

In detail:

* `Z` is the classifying stack `pt/T` of a split torus `T`, and `L` generates its line bundles; so
  `T` is `𝔾_m` or trivial, and `LS` consists of the local systems of rank one;
* `a` is the Abel–Jacobi map `X ⟶ Pic` and `m` the tensor product `Pic × Pic ⟶ Pic`;
* the pullback of `P` to `Maps(D X, Z) × D X` along `a` is the universal line bundle given by `L`,
  for `X_dR` the universal local system;
* its pullback to `Maps(D X, Z) × D (Pic × Pic)` along `m` is the tensor product of those along the
  two projections.

By these two laws Ben-Zvi, Sakellaridis and Venkatesh describe the bundle of the Weil pairing
(*Relative Langlands duality*, Proposition 11.2.4 on page 228; for D-modules on page 226).
Here `k` is any commutative `ℚ`-algebra; in the source it is a field of characteristic zero.

See more: glc-i-construction-functor p.13
Convention: P lies on Bun_T × Bun_Ť (1.5.1) or, for D Y = Y_dR, on LS × Pic_dR, as FMenh (1.5.2) asks: the Weil pairing's bundle, there with its connection along Pic, fixed on a curve by its values at O(x) and multiplicativity; T: split torus of rank at most one; P may be the dual; X: any scheme with such an a. -/
def IsPoincareBundle {D : ClassicalPrestack k → Prestack k}
    (P : (Prestack.QCoh (Prestack.prod (maps (D (schemePrestack X)) Z) (D (picardPrestack X))) :
      SSet.{u + 1}) _⦋0⦌)
    (t : D = ClassicalPrestack.toPrestack ⊕' D = ClassicalPrestack.deRham := by
      first | (exact .inr rfl) | (exact .inl rfl)) : Prop :=
  (∃ (Λ : Type) (_ : AddCommGroup Λ) (_ : Module.Free ℤ Λ) (_ : Module.Finite ℤ Λ)
      (η : classifyingPoints k (AddMonoidAlgebra k Λ) ⟶ Z.obj),
    IsClassifyingStack k (AddMonoidAlgebra k Λ) η) ∧
    Prestack.IsGeneratingLineBundle Z L ∧ IsDiagonalMap a ∧
    (∃ e : ∀ (R : CommAlgCat.{u} k) (M N : (picardPoints X).obj ⟨R⟩),
        tensorPoint M N ⟶ m.obj (pairPoint M N),
      (∀ R M N, (picardPrestack X).p.IsHomLift (𝟙 R) (e R M N)) ∧
      ∀ (R S : CommAlgCat.{u} k) (f : R ⟶ S) (M N : (picardPoints X).obj ⟨R⟩)
        (M' N' : (picardPoints X).obj ⟨S⟩) v w,
        e R M N ≫ m.map (pairPointHom (X := X) f v w : pairPoint M N ⟶ pairPoint M' N') =
          (tensorPointHom (X := X) f v w : tensorPoint M N ⟶ tensorPoint M' N') ≫ e S M' N') ∧
    Prestack.IsLineBundle _ P ∧
    let pullAlong {Y : ClassicalPrestack k}
        (f : Y.toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory) :=
      (Prestack.underlyingPullback (Prestack.prod.map (𝟙 _) (mapUnder t f))).app _ P
    Nonempty (hoObj (pullAlong a) ≅ hoObj (tautologicalLineBundle L (D (schemePrestack X)))) ∧
      IsTensorOf (Prestack.qcohProj _)
        ![(pullAlong (picardSquareFst X)).1, (pullAlong (picardSquareSnd X)).1] (pullAlong m).1

/-- The map `X × Pic ⟶ Pic`, `(x, M) ↦ M(x)`, that the Abel–Jacobi map `a` and the tensor product
`m` give. -/
def pointTwist : ((schemePrestack X).prod (picardPrestack X)).toBasedCategory ⥤ᵇ
    (picardPrestack X).toBasedCategory :=
  (ClassicalPrestack.prodLift ((ClassicalPrestack.fiberProductFst _ _).comp a)
    (ClassicalPrestack.fiberProductSnd _ _)).comp m

/-- A sheaf `d` on `Pic_dR` is an **eigen line bundle** of the point `σ` of `LS` if it is a line
bundle and

* its pullback along the Abel–Jacobi map `a` is the local system of `σ`;
* it has the **Hecke property**: its pullback to `(X × Pic)_dR` along `(x, M) ↦ M(x)` is the
  exterior tensor product of the local system of `σ` and `d`.

The second condition is asked over all of `Pic`.  It fixes the first up to a constant line bundle.
Here `X` is any scheme over any commutative `ℚ`-algebra `k`; in the source it is a smooth and
complete curve over a field of characteristic zero.

See more: glc-i-construction-functor p.13
Convention: a line bundle on Pic_dR is a line bundle with connection; any based maps a and m are allowed, the Abel–Jacobi map and the tensor product of line bundles being the case of the source. -/
def IsEigenLineBundle (σ : Prestack.point k ⟶ localSystems X Z)
    (d : (Prestack.QCoh (picardPrestack X).deRham : SSet.{u + 1}) _⦋0⦌) : Prop :=
  Prestack.IsLineBundle _ d ∧
    Nonempty (hoObj ((Prestack.underlyingPullback
        (ClassicalPrestack.deRhamMap a : schemeDeRham X ⟶ _)).app _ d) ≅
      hoObj (bundleOfPoint L σ)) ∧
    IsTensorOf (Prestack.qcohProj ((schemePrestack X).prod (picardPrestack X)).deRham)
      ![((Prestack.underlyingPullback (ClassicalPrestack.deRhamMap
            (ClassicalPrestack.fiberProductFst _ _) : _ ⟶ schemeDeRham X)).app _
          (bundleOfPoint L σ)).1,
        ((Prestack.underlyingPullback (ClassicalPrestack.deRhamMap
            (ClassicalPrestack.fiberProductSnd _ _))).app _ d).1]
      ((Prestack.underlyingPullback (ClassicalPrestack.deRhamMap (pointTwist a m))).app _ d).1

end LanglandsStatement

end
