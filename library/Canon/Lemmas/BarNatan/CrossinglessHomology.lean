/-
The homology of the bracket of a link diagram without crossings under an additive functor.
-/
import Canon.BarNatan.KhovanovHomology
import Canon.Lemmas.BarNatan.BracketDegree
import Canon.Lemmas.BarNatan.CrossinglessBracket

/-!
# Homology of the brackets of link diagrams without crossings

The Khovanov bracket of a link diagram without crossings is one smoothing in degree `0`.  So
under an additive functor `F` to an abelian category its homology vanishes in the other degrees
and carries the value of `F` on the smoothing in degree `0`.

## Main results

* `BarNatan.isZero_homology_of_crossingless`: the homology vanishes in every degree but `0`.
* `BarNatan.exists_retract_homology_of_crossingless`: the value of `F` on the smoothing is a
  retract of the homology in degree `0`.
* `BarNatan.zsmul_id_homology_khovanovTQFT_ne_zero`: under Khovanov's topological field theory
  no nonzero multiple of the identity of the homology in degree `0` is zero.
-/

open CategoryTheory

namespace BarNatan

attribute [local instance] Abelian.hasFiniteBiproducts

variable {A : Type 1} [Category.{0} A] [Abelian A] (F : Cob3l 0 ⥤ A) [F.Additive]
  {X : OrientedTangleDiagram []}

/-- The bracket of a link diagram without crossings, regarded within `Kob`, has no summand in
a degree other than `0`. -/
theorem isEmpty_bracket_X_of_crossingless (hX : X.numCrossings = 0) (lo : LinearOrder X.Crossing)
    (so : LinearOrder X.State) (r : ℤ) (hr : r ≠ 0) :
    IsEmpty (((toKob 0).obj (khovanovBracket X lo so)).obj.X r).ι := by
  refine isEmpty_toKob_khovanovBracket_X X lo so r ?_
  have h0 : (Fintype.card X.Crossing : ℤ) = 0 := by
    have h : Fintype.card X.Crossing = 0 := by
      unfold TangleDiagram.Crossing
      rw [Fintype.card_fin]
      exact hX
    rw [h]
    rfl
  rw [X.numNegative_eq_zero hX, h0]
  push_cast
  omega

/-- The homology of the bracket of a link diagram without crossings, under an additive functor
to an abelian category, vanishes in every degree other than `0`. -/
theorem isZero_homology_of_crossingless (hX : X.numCrossings = 0) (lo : LinearOrder X.Crossing)
    (so : LinearOrder X.State) (r : ℤ) (hr : r ≠ 0) :
    Limits.IsZero ((homology F r).obj ⟨(toKob 0).obj (khovanovBracket X lo so)⟩) :=
  ShortComplex.isZero_homology_of_isZero_X₂ _ ((Mat_.lift F).map_isZero
    (@isZero_of_isEmpty _ _ _ _ (isEmpty_bracket_X_of_crossingless hX lo so r hr)))

/-- The value of an additive functor `F` on the smoothing of a link diagram without crossings
is a retract of the homology in degree `0` of the bracket of the diagram under `F`: the chain
objects next to the degree `0` vanish, so the homology is the chain object, a direct sum of
which the value on the smoothing is a summand. -/
theorem exists_retract_homology_of_crossingless (hX : X.numCrossings = 0)
    (lo : LinearOrder X.Crossing) (so : LinearOrder X.State) :
    ∃ (a : X.State) (i : F.obj (Cob3l.of (X.smoothing a)) ⟶
        (homology F 0).obj ⟨(toKob 0).obj (khovanovBracket X lo so)⟩)
      (p : (homology F 0).obj ⟨(toKob 0).obj (khovanovBracket X lo so)⟩ ⟶
        F.obj (Cob3l.of (X.smoothing a))), i ≫ p = 𝟙 _ := by
  let K := (toKob 0).obj (khovanovBracket X lo so)
  let C := ((Mat_.lift F).mapHomologicalComplex (ComplexShape.up ℤ)).obj K.obj
  have hf : (C.sc 0).f = 0 := by
    refine Limits.IsZero.eq_of_src ?_ _ _
    change Limits.IsZero ((Mat_.lift F).obj (K.obj.X ((ComplexShape.up ℤ).prev 0)))
    rw [CochainComplex.prev]
    exact (Mat_.lift F).map_isZero
      (@isZero_of_isEmpty _ _ _ _ (isEmpty_bracket_X_of_crossingless hX lo so _ (by omega)))
  have hg : (C.sc 0).g = 0 := by
    refine Limits.IsZero.eq_of_tgt ?_ _ _
    change Limits.IsZero ((Mat_.lift F).obj (K.obj.X ((ComplexShape.up ℤ).next 0)))
    rw [CochainComplex.next]
    exact (Mat_.lift F).map_isZero
      (@isZero_of_isEmpty _ _ _ _ (isEmpty_bracket_X_of_crossingless hX lo so _ (by omega)))
  let e : (homology F 0).obj ⟨K⟩ ≅ (Mat_.lift F).obj (K.obj.X 0) :=
    (ShortComplex.HomologyData.ofZeros _ hf hg).left.homologyIso
  have hpos : 0 < (cubeLayer X.Crossing X.numNegative 0).card :=
    Finset.card_pos.2 ⟨crossinglessState hX, (mem_cubeLayer_of_crossingless hX _ 0).2 rfl⟩
  obtain ⟨j⟩ : Nonempty (K.obj.X 0).ι :=
    ⟨(⟨0, hpos⟩ : Fin (cubeLayer X.Crossing X.numNegative 0).card)⟩
  refine ⟨cubeVertex so X.numNegative 0 j,
    Limits.biproduct.ι (fun j : (K.obj.X 0).ι => F.obj ((K.obj.X 0).X j)) j ≫ e.inv,
    e.hom ≫ Limits.biproduct.π (fun j : (K.obj.X 0).ι => F.obj ((K.obj.X 0).X j)) j, ?_⟩
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (e.inv_hom_id_assoc _)).trans
    (Limits.biproduct.ι_π_self _ _))

/-- Under Khovanov's topological field theory, with the degrees forgotten, no nonzero multiple
of the identity of the homology in degree `0` of the bracket of a link diagram without
crossings is zero: the homology has the free abelian group of the smoothing as a retract. -/
theorem zsmul_id_homology_khovanovTQFT_ne_zero (hX : X.numCrossings = 0)
    (lo : LinearOrder X.Crossing) (so : LinearOrder X.State) {n : ℤ} (hn : n ≠ 0) :
    n • 𝟙 ((homology (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) 0).obj
      ⟨(toKob 0).obj (khovanovBracket X lo so)⟩) ≠ 0 := by
  intro h
  obtain ⟨a, i, p, hip⟩ := exists_retract_homology_of_crossingless
    (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) hX lo so
  have h1 : n • 𝟙 (khovanovFunctor.obj (Cob3l.of (X.smoothing a))) = 0 := by
    have h2 := congrArg (fun f => i ≫ f ≫ p) h
    simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.id_comp,
      Limits.zero_comp, Limits.comp_zero] at h2
    rw [hip] at h2
    exact h2
  have h3 : (n • (LinearMap.id : (Finset (X.smoothing a).Loop → ℤ) →ₗ[ℤ]
        (Finset (X.smoothing a).Loop → ℤ))) (Pi.single ∅ 1) ∅ =
      (0 : (Finset (X.smoothing a).Loop → ℤ) →ₗ[ℤ] (Finset (X.smoothing a).Loop → ℤ))
        (Pi.single ∅ 1) ∅ :=
    congrArg (fun f : khovanovFunctor.obj (Cob3l.of (X.smoothing a)) ⟶
      khovanovFunctor.obj (Cob3l.of (X.smoothing a)) =>
        f.hom (Pi.single (∅ : Finset (X.smoothing a).Loop) (1 : ℤ)) ∅) h1
  rw [LinearMap.smul_apply, LinearMap.id_apply, LinearMap.zero_apply, Pi.smul_apply,
    Pi.single_eq_same, Pi.zero_apply, smul_eq_mul, mul_one] at h3
  exact hn h3

end BarNatan
