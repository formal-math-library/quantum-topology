import Canon.ClassicalLanglands.Picard.LineBundle.Sanity
import Canon.ClassicalLanglands.Picard.Maps.Tensor.Witnesses.DualNumbers
import Canon.Lemmas.ClassicalLanglands.Picard.TensorMapUnique

/-!
# Tests of tensor product maps of the Picard stack

* The tensor product maps are exactly the morphisms isomorphic to the tensor product of line
  bundles. In particular every scheme has one.
* The automorphism `(c, d)` of a pair of line bundles, for invertible functions `c` and `d`, becomes
  the identity only if `c * d = 1`.
* On a curve degrees add.
* The first projection of the square is no tensor product map if there is a non-trivial bundle.
* The values at pairs of bundles do not suffice: over the dual numbers there is a morphism with all
  the right values that is no tensor product map, because it forgets automorphisms.
-/

noncomputable section

namespace ClassicalLanglands.PicardTensorMapTests

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite DerivedGeometry
open PicardMapsTests
open PicardPrestackTests (baseChange)

variable {k : CommRingCat.{u}} {X : Over (Spec k)} {R : CommAlgCat.{u} k}
  {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}

/-- **The tensor product maps are the morphisms isomorphic to the tensor product.** -/
theorem isTensorMap_iff : IsTensorMap m ↔ Nonempty (m ≅ FurtherTheory.picardTensor X) :=
  ⟨fun h => h.nonempty_iso (FurtherTheory.isTensorMap_picardTensor X), fun ⟨i⟩ =>
    (FurtherTheory.isTensorMap_picardTensor X).of_iso i.symm⟩

/-- **Values:** the value at a pair of line bundles on `X_R` is their tensor product. -/
theorem nonempty_iso_tensorObj (hm : IsTensorMap m) (L M N : (baseChange X R).LineBundle)
    (h : m.obj (pairOf X R L M) = pointOf X R N) :
    Nonempty (N.1 ≅ Scheme.Modules.tensorObj L.1 M.1) :=
  isTensorMap_pair hm.hasTensorValues L M N h

/-- **Functions multiply:** the automorphism `(c, d)` of a pair of line bundles becomes the identity
only if `c * d = 1`. -/
theorem map_pairScale_eq_id_iff_of_isTensorMap (hm : IsTensorMap m)
    (L M : (baseChange X R).LineBundle) (c d : (Γ(baseChange X R, ⊤))ˣ) :
    m.map (pairScale L M c d) = 𝟙 _ ↔ c * d = 1 :=
  map_pairScale_eq_id_iff (isTensorMap_iff.1 hm) L M c d

/-- **On a curve degrees add.** -/
theorem hasFibreDegree_add {K : Type u} [Field K] [IsAlgClosed K]
    {X : Over (Spec (CommRingCat.of K))} [IsSmoothProjectiveCurve X.hom]
    {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    (hm : IsTensorMap m) (P : (picardSquare X).obj) {d e : ℤ}
    (hd : HasFibreDegree (bundleAt ((picardSquareFst X).obj P)) d)
    (he : HasFibreDegree (bundleAt ((picardSquareSnd X).obj P)) e) :
    HasFibreDegree (bundleAt (m.obj P)) (d + e) := by
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  obtain ⟨i⟩ := hm.hasTensorValues P
  have hL (b : (picardPrestack X).obj) : (bundleAt b).IsInvertible :=
    FurtherTheory.PicardTensorSanity.isInvertible_bundleAt b
  exact ((hd.pullback _).tensorObj C (he.pullback _) ((hL _).pullback _)
    ((hL _).pullback _)).of_iso i.symm

/-- If the first projection of the square is a tensor product map, then all line bundles are
trivial. -/
theorem nonempty_iso_unit_of_isTensorMap_fst (h : IsTensorMap (picardSquareFst X))
    (M : (baseChange X R).LineBundle) : Nonempty (M.1 ≅ SheafOfModules.unit _) := by
  let O := Scheme.LineBundle.trivial (baseChange X R)
  obtain ⟨i⟩ := nonempty_iso_tensorObj h O M O rfl
  obtain ⟨j⟩ := Scheme.Modules.nonempty_tensorObj_unit_iso M.1
  exact ⟨j.symm ≪≫ i.symm⟩

/-- The integers, as the base ring. -/
abbrev integers : CommRingCat.{0} :=
  CommRingCat.of ℤ

/-- The ring `ℤ[√-5]` as an algebra over the integers. -/
abbrev sqrtNegFiveAlgebra : CommAlgCat.{0} integers :=
  CommAlgCat.of ℤ (Zsqrtd (-5))

/-- Over `ℤ` the scheme `Spec ℤ` has a non-trivial line bundle over an algebra. -/
theorem exists_nontrivial_bundle :
    ∃ M : (baseChange (𝟙_ (Over (Spec integers))) sqrtNegFiveAlgebra).LineBundle,
      IsEmpty (M.1 ≅ SheafOfModules.unit _) := by
  let T := (algSpec integers).obj (op sqrtNegFiveAlgebra)
  let q : (𝟙_ (Over (Spec integers)) ⊗ T).left ⟶ T.left := (λ_ T).hom.left
  let q' : T.left ⟶ (𝟙_ (Over (Spec integers)) ⊗ T).left := (λ_ T).inv.left
  have hq : q' ≫ q = 𝟙 _ := congrArg (fun f : T ⟶ T => f.left) (λ_ T).inv_hom_id
  let E : T.left.Modules := tilde Scheme.LineBundleSanity.evenModule
  refine ⟨⟨(Scheme.Modules.pullback q).obj E,
    Scheme.LineBundleSanity.isInvertible_evenModule.pullback q⟩, ⟨fun e => ?_⟩⟩
  exact Scheme.LineBundleSanity.isEmpty_iso_evenModule.false
    (((Scheme.Modules.pullbackId T.left).app E).symm ≪≫
      eqToIso (congrArg (fun f => (Scheme.Modules.pullback f).obj E) hq.symm) ≪≫
      ((Scheme.Modules.pullbackComp q' q).app E).symm ≪≫
      (Scheme.Modules.pullback q').mapIso e ≪≫ Scheme.Modules.pullbackUnitIso q')

/-- **The first projection** of the square of the Picard stack of `Spec ℤ` is not a tensor product
map. -/
theorem not_isTensorMap_fst : ¬ IsTensorMap (picardSquareFst (𝟙_ (Over (Spec integers)))) :=
  fun h => let ⟨M, hM⟩ := exists_nontrivial_bundle
    let ⟨e⟩ := nonempty_iso_unit_of_isTensorMap_fst h M
    hM.false e

/-- **The values do not suffice.**  Over the dual numbers the morphism `(L, M) ↦ σ^* (L ⊗ M)`, where
`σ` is the endomorphism that factors through the point, takes each pair of line bundles to its
tensor product, but it is no tensor product map: it forgets the automorphism `(1 + ε, 1)`. -/
theorem exists_values_not_isTensorMap [Nontrivial k] :
    ∃ (X : Over (Spec k)) (m : (picardSquare X).toBasedCategory ⥤ᵇ
        (picardPrestack X).toBasedCategory),
      (∀ (R : CommAlgCat.{u} k) (L M : (picardPoints X).obj ⟨R⟩),
        ∃ e : tensorPoint L M ⟶ m.obj (pairPoint L M),
          (picardPrestack X).p.IsHomLift (𝟙 R) e) ∧ ¬ IsTensorMap m := by
  refine ⟨DualPoint.scheme k, DualPoint.collapsedTensor k,
    fun R L M => DualPoint.exists_hom_collapsedTensor L.of M.of, fun h => ?_⟩
  let O := Scheme.LineBundle.trivial (baseChange (DualPoint.scheme k) (CommAlgCat.of k k))
  have h₁ := (map_pairScale_eq_id_iff_of_isTensorMap h O O (DualPoint.productUnit k) 1).1
    (DualPoint.collapsedTensor_map_pairScale O O)
  exact DualPoint.productUnit_ne_one k ((mul_one _).symm.trans h₁)

end ClassicalLanglands.PicardTensorMapTests

end
