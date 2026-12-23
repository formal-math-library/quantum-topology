import Canon.Lemmas.DerivedGeometry.RanContractible.Devissage
import Canon.Lemmas.DerivedGeometry.RanContractible.HorizontalFunctions
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Affine charts as points

The affine opens of a scheme of finite type over a field as points in finitely generated algebras,
their restrictions, and the lifting of points through them.

## Main results

* `DerivedGeometry.RanContractible.piece`: the algebra of an affine open.
* `DerivedGeometry.RanContractible.redPoint`: the point in the reduced quotient of a point.
* `DerivedGeometry.RanContractible.exists_map_piecePoint_eq`: points in an affine open come from it.
* `DerivedGeometry.RanContractible.exists_away_factor`: near the generic point, a point in a domain
  comes from an affine open of a given cover.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite

noncomputable section

namespace DerivedGeometry.RanContractible

variable {k : Type u} [Field k] (X : Over (Spec (.of k)))

/-- The functor of points of `X` on finitely generated algebras. -/
abbrev algebraPoints : Algebras k ⥤ Type u :=
  ObjectProperty.ι _ ⋙ (Scheme.schemePoints (.of k)).obj X

/-- The points of `X` in the reduced quotients. -/
abbrev reducedPoints : Algebras k ⥤ Type u :=
  reduction k ⋙ (Scheme.schemePoints (.of k)).obj X

/-- The projection of an algebra to its reduced quotient. -/
def toReduction (A : Algebras k) : A.1 ⟶ (reduction k).obj A :=
  CommAlgCat.ofHom (Ideal.Quotient.mkₐ k (nilradical A.1))

/-- The point in the reduced quotients given by a point. -/
def redPoint : algebraPoints X ⟶ reducedPoints X where
  app A := ((Scheme.schemePoints (.of k)).obj X).map (toReduction A)
  naturality A B f := by
    refine (((Scheme.schemePoints (.of k)).obj X).map_comp _ _).symm.trans ?_
    refine Eq.trans ?_ (((Scheme.schemePoints (.of k)).obj X).map_comp _ _)
    exact congrArg _ (CommAlgCat.hom_ext (AlgHom.ext fun a => rfl))

variable [LocallyOfFiniteType X.hom]

/-- The functions on an affine open as a finitely generated algebra. -/
def piece {U : X.left.Opens} (hU : IsAffineOpen U) : Algebras k :=
  ⟨HorizontalFamily.functions X U, HorizontalFamily.finiteType_functions X hU⟩

/-- The point of an affine open. -/
def piecePoint {U : X.left.Opens} (hU : IsAffineOpen U) :
    (algebraPoints X).obj (piece X hU) :=
  HorizontalFamily.affinePoint X hU

/-- The restriction of functions. -/
def pieceRes {U V : X.left.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (e : V ≤ U) :
    piece X hU ⟶ piece X hV :=
  ObjectProperty.homMk (CommAlgCat.ofHom (X := HorizontalFamily.functions X U)
    (Y := HorizontalFamily.functions X V) (AlgHom.mk (X.left.presheaf.map (homOfLE e).op).hom
      fun c => congrArg (fun t => t.hom c) (HorizontalFamily.algebraMap_comp_appLE X e le_top)))

/-- Restriction takes the point of an affine open to that of a smaller one. -/
theorem map_pieceRes_piecePoint {U V : X.left.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (e : V ≤ U) : (algebraPoints X).map (pieceRes X hU hV e) (piecePoint X hU) = piecePoint X hV := by
  refine Over.OverMorphism.ext ?_
  exact hU.map_fromSpec hV (homOfLE e).op

/-- A point which lands in an affine open comes from its point. -/
theorem exists_map_piecePoint_eq {U : X.left.Opens} (hU : IsAffineOpen U) {A : Algebras k}
    (x : (algebraPoints X).obj A) (hx : Set.range x.left ⊆ (U : Set X.left)) :
    ∃ θ : piece X hU ⟶ A, (algebraPoints X).map θ (piecePoint X hU) = x := by
  obtain ⟨θ₀, hθ⟩ := Spec.map_surjective
    (IsOpenImmersion.lift hU.fromSpec x.left (hU.range_fromSpec.symm ▸ hx))
  have hθx : Spec.map θ₀ ≫ hU.fromSpec = x.left := by
    rw [hθ]
    exact IsOpenImmersion.lift_fac _ _ _
  have hθk : CommRingCat.ofHom (algebraMap k (HorizontalFamily.functions X U)) ≫ θ₀ =
      CommRingCat.ofHom (algebraMap k A.1) := by
    apply Spec.map_injective
    refine (Spec.map_comp _ _).trans ?_
    refine (congrArg (Spec.map θ₀ ≫ ·) (piecePoint X hU).w.symm).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    exact (congrArg (· ≫ X.hom) hθx).trans x.w
  exact ⟨ObjectProperty.homMk (CommAlgCat.ofHom (X := HorizontalFamily.functions X U) (Y := A.1)
    (AlgHom.mk θ₀.hom fun c => congrArg (fun h => h.hom c) hθk)), Over.OverMorphism.ext hθx⟩

/-- Near the generic point a point in a domain comes from one of a cover by affine opens. -/
theorem exists_away_factor {ι : Type*} (U : ι → X.left.Opens) (hU : ∀ i, IsAffineOpen (U i))
    (hcov : ∀ p, ∃ i, p ∈ U i) (A : Algebras k) [IsDomain A.1] (x : (algebraPoints X).obj A) :
    ∃ (B : Algebras k) (l : A ⟶ B) (i : ι) (θ : piece X (hU i) ⟶ B),
      IsDomain B.1 ∧ Function.Injective l.hom.hom ∧
        (algebraPoints X).map θ (piecePoint X (hU i)) = (algebraPoints X).map l x := by
  let η : PrimeSpectrum A.1 := ⟨⊥, Ideal.isPrime_bot⟩
  let xc : PrimeSpectrum A.1 → X.left := x.left
  have hxc : Continuous xc := x.left.continuous
  obtain ⟨i, hi⟩ := hcov (xc η)
  obtain ⟨_, ⟨b, rfl⟩, hb, hsub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
      (show η ∈ xc ⁻¹' (U i : Set X.left) from hi) ((U i).isOpen.preimage hxc)
  have hb0 : b ≠ 0 := fun h => hb (by simp [η, h])
  have : Algebra.FiniteType k A.1 := A.2
  let B : Algebras k := ⟨CommAlgCat.of k (Localization.Away b),
    Algebra.FiniteType.trans (S := A.1) inferInstance
      (IsLocalization.finiteType_of_monoid_fg (Submonoid.powers b) _)⟩
  let l : A ⟶ B :=
    ObjectProperty.homMk (CommAlgCat.ofHom (IsScalarTower.toAlgHom k A.1 (Localization.Away b)))
  have hle : Submonoid.powers b ≤ nonZeroDivisors A.1 := powers_le_nonZeroDivisors_of_noZeroDivisors hb0
  have hr : Set.range ((algebraPoints X).map l x).left ⊆ (U i : Set X.left) := by
    rintro _ ⟨p, rfl⟩
    apply hsub
    exact (PrimeSpectrum.localization_away_comap_range (Localization.Away b) b).le
      (Set.mem_range_self (f := PrimeSpectrum.comap (algebraMap A.1 (Localization.Away b))) p)
  obtain ⟨θ, hθ⟩ := exists_map_piecePoint_eq X (hU i) _ hr
  exact ⟨B, l, i, θ, IsLocalization.isDomain_localization hle,
    IsLocalization.injective (Localization.Away b) hle, hθ⟩

end DerivedGeometry.RanContractible
