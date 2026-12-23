import Canon.Lemmas.InfinityCat.Operators.TensorIso
import Canon.Lemmas.LanglandsStatement.RankOne.PoincareMultiplicative

/-!
# The Hecke property of the restrictions of a Poincaré bundle

The restriction of a Poincaré bundle to a point `σ` of the stack of local systems is a line bundle
on `Pic_dR`.  As the Poincaré bundle is multiplicative for the tensor product of line bundles, the
pullback of the restriction along `(x, M) ↦ M(x)` is the exterior product of the local system of `σ`
with the restriction itself.

## Main results

* `AdditionalLemmas.isTensorOf_pointTwist`: the Hecke property of a sheaf isomorphic to the restriction.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite SSet AlgebraicGeometry DerivedGeometry InfinityCat

namespace AdditionalLemmas

section DeRhamMap

variable {k : Type u} [CommRing k] {A B C : ClassicalPrestack k}

/-- The map of de Rham prestacks of a composite. -/
theorem deRhamMap_comp (F : A.toBasedCategory ⥤ᵇ B.toBasedCategory)
    (G : B.toBasedCategory ⥤ᵇ C.toBasedCategory) :
    ClassicalPrestack.deRhamMap (F.comp G) =
      ClassicalPrestack.deRhamMap F ≫ ClassicalPrestack.deRhamMap G :=
  rfl

/-- The first component of a map to a product, on de Rham prestacks. -/
theorem deRhamMap_prodLift_fst (F : A.toBasedCategory ⥤ᵇ B.toBasedCategory)
    (G : A.toBasedCategory ⥤ᵇ C.toBasedCategory) :
    ClassicalPrestack.deRhamMap (ClassicalPrestack.prodLift F G) ≫
      ClassicalPrestack.deRhamMap (ClassicalPrestack.fiberProductFst _ _) =
        ClassicalPrestack.deRhamMap F :=
  (deRhamMap_comp _ _).symm.trans (congrArg ClassicalPrestack.deRhamMap
    (rfl : (ClassicalPrestack.prodLift F G).comp (ClassicalPrestack.fiberProductFst _ _) = F))

/-- The second component of a map to a product, on de Rham prestacks. -/
theorem deRhamMap_prodLift_snd (F : A.toBasedCategory ⥤ᵇ B.toBasedCategory)
    (G : A.toBasedCategory ⥤ᵇ C.toBasedCategory) :
    ClassicalPrestack.deRhamMap (ClassicalPrestack.prodLift F G) ≫
      ClassicalPrestack.deRhamMap (ClassicalPrestack.fiberProductSnd _ _) =
        ClassicalPrestack.deRhamMap G :=
  (deRhamMap_comp _ _).symm.trans (congrArg ClassicalPrestack.deRhamMap
    (rfl : (ClassicalPrestack.prodLift F G).comp (ClassicalPrestack.fiberProductSnd _ _) = G))

end DeRhamMap

open InfinityCat.Operators in
/-- Whether a sheaf is the tensor product of two others depends on the sheaves up to isomorphism
alone. -/
theorem isTensorOf_pair_congr {k : Type u} [CommRing k] [Algebra ℚ k] {W : Prestack k}
    {x y t x' y' t' : (Prestack.QCoh W : SSet.{u + 1}) _⦋0⦌}
    (hx : Nonempty (hoObj x ≅ hoObj x')) (hy : Nonempty (hoObj y ≅ hoObj y'))
    (ht : Nonempty (hoObj t ≅ hoObj t')) (h : IsTensorOf (Prestack.qcohProj W) ![x.1, y.1] t.1) :
    IsTensorOf (Prestack.qcohProj W) ![x'.1, y'.1] t'.1 := by
  have := quasicategory_dgAlgebra k
  let C : SymmetricMonoidalInfinityCategory.{u + 1} :=
    ⟨(Prestack.QCohTensor W : SSet.{u + 1}), Prestack.qcohProj W,
      Prestack.isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) W⟩
  let F := underlyingToColours C
  obtain ⟨e⟩ := (isTensorOf_pair_iff (C := C)).1 h
  exact (isTensorOf_pair_iff (C := C)).2 ⟨(F.mapIso ht.some).symm ≪≫ e ≪≫
    MonoidalCategory.tensorIso (F.mapIso hx.some) (F.mapIso hy.some)⟩

open ClassicalLanglands LanglandsStatement

variable {k : Type u} [CommRing k] [Algebra ℚ k] {X : Over (Spec (CommRingCat.of k))}
  {Z : Prestack k} {L : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌}
  {a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
  {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
  {P : (Prestack.QCoh (Prestack.prod (localSystems X Z) (picardPrestack X).deRham) :
    SSet.{u + 1}) _⦋0⦌}

/-- **The Hecke property.**  Let `d` be a sheaf on `Pic_dR` isomorphic to the restriction of a
Poincaré bundle at `σ`.  Its pullback along `(x, M) ↦ m (a x, M)`, for an Abel–Jacobi map `a` and the
tensor product `m` the map `(x, M) ↦ M(x)`, is the exterior product of the local system of `σ` with
`d`. -/
theorem isTensorOf_pointTwist (hP : HasPoincareLaws L a m P)
    (σ : Prestack.point k ⟶ localSystems X Z)
    {d : (Prestack.QCoh (picardPrestack X).deRham : SSet.{u + 1}) _⦋0⦌}
    (e : hoObj d ≅ hoObj ((Prestack.underlyingPullback (Prestack.prod.lift
      (Prestack.toPoint (picardPrestack X).deRham ≫ σ) (𝟙 (picardPrestack X).deRham))).app _ P)) :
    IsTensorOf (Prestack.qcohProj ((schemePrestack X).prod (picardPrestack X)).deRham)
      ![((Prestack.underlyingPullback (ClassicalPrestack.deRhamMap
          (ClassicalPrestack.fiberProductFst _ _) : _ ⟶ schemeDeRham X)).app (op ⦋0⦌)
            (bundleOfPoint L σ)).1,
        ((Prestack.underlyingPullback (ClassicalPrestack.deRhamMap
          (ClassicalPrestack.fiberProductSnd _ _))).app (op ⦋0⦌) d).1]
      ((Prestack.underlyingPullback (ClassicalPrestack.deRhamMap ((ClassicalPrestack.prodLift
        ((ClassicalPrestack.fiberProductFst _ _).comp a)
          (ClassicalPrestack.fiberProductSnd _ _)).comp m))).app (op ⦋0⦌) d).1 := by
  obtain ⟨i⟩ := hP.2.1
  have hr := Prestack.nonempty_iso_pullback_of_square
    (Prestack.prod.slice_comm σ (ClassicalPrestack.deRhamMap a)) e i
  let W := ((schemePrestack X).prod (picardPrestack X)).deRham
  let x : W ⟶ schemeDeRham X :=
    ClassicalPrestack.deRhamMap (ClassicalPrestack.fiberProductFst _ _)
  let y : W ⟶ (picardPrestack X).deRham :=
    ClassicalPrestack.deRhamMap (ClassicalPrestack.fiberProductSnd _ _)
  let p : W ⟶ (picardSquare X).deRham :=
    ClassicalPrestack.deRhamMap (ClassicalPrestack.prodLift
      ((ClassicalPrestack.fiberProductFst _ _).comp a) (ClassicalPrestack.fiberProductSnd _ _))
  have h₁ : p ≫ ClassicalPrestack.deRhamMap (picardSquareFst X) =
      x ≫ ClassicalPrestack.deRhamMap a :=
    (deRhamMap_prodLift_fst _ _).trans (deRhamMap_comp _ _)
  have h₂ : p ≫ ClassicalPrestack.deRhamMap (picardSquareSnd X) = y :=
    deRhamMap_prodLift_snd _ _
  have h₃ : p ≫ ClassicalPrestack.deRhamMap m = ClassicalPrestack.deRhamMap
      ((ClassicalPrestack.prodLift ((ClassicalPrestack.fiberProductFst _ _).comp a)
        (ClassicalPrestack.fiberProductSnd _ _)).comp m) :=
    (deRhamMap_comp _ _).symm
  have h := hP.isTensorOf_familyValue (Prestack.toPoint W ≫ σ) p
  rw [h₁, h₂, h₃] at h
  have key : ∀ f : W ⟶ (picardPrestack X).deRham,
      Nonempty (hoObj (familyValue (Prestack.toPoint W ≫ σ) P f) ≅
        hoObj ((Prestack.underlyingPullback f).app (op ⦋0⦌) d)) := fun f => by
    obtain ⟨j⟩ := Prestack.ZeroOnPoint.map_iso (Prestack.underlyingPullback f) ⟨e⟩
    have hs : f ≫ Prestack.prod.lift (Prestack.toPoint (picardPrestack X).deRham ≫ σ) (𝟙 _) =
        Prestack.prod.lift (Prestack.toPoint W ≫ σ) f := by
      rw [Prestack.prod.slice_comm σ f, Prestack.prod.lift_map, Category.comp_id, Category.id_comp]
    rw [Prestack.underlyingPullback_underlyingPullback, hs] at j
    exact ⟨j.symm⟩
  refine isTensorOf_pair_congr ?_ (key _) (key _) h
  obtain ⟨j₁⟩ := key (x ≫ ClassicalPrestack.deRhamMap a)
  obtain ⟨j₂⟩ := Prestack.ZeroOnPoint.map_iso (Prestack.underlyingPullback x) hr
  exact ⟨j₁ ≪≫ eqToIso (congrArg hoObj (Prestack.underlyingPullback_underlyingPullback
    x (ClassicalPrestack.deRhamMap a) d).symm) ≪≫ j₂⟩

end AdditionalLemmas
