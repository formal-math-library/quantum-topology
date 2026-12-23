import Canon.Lemmas.DerivedGeometry.SmoothPoints.QuasiSmooth

/-!
# Quasi-smoothness along smooth covers of points

A dg point of a prestack is quasi-smooth and of finite type when smooth maps to other points cover
it and these are smooth over dg points with both properties.  No atlas is asked for, so this serves
for Artin stacks of every level.

## Main results

* `DerivedGeometry.Prestack.finiteType_isQuasiSmooth_of_smooth_cover`
-/

universe u

open CategoryTheory Simplicial Opposite SSet CommDGAlgCat
open InfinityCat (IsEquivalence IsInvertibleEdge)
open SSet.Truncated.HomotopyCategory (homMk)

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] [IsNoetherianRing k] {Y : Prestack k}

/-- **Finite type and quasi-smoothness descend along smooth covers**: a dg point has both if it is
covered by points that are smooth over dg points which have both. -/
theorem finiteType_isQuasiSmooth_of_smooth_cover (hT : IsEquivalence (toAnimated k)) {ι : Type*}
    {x : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} {u : ι → (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    {t : ι → Y.points _⦋0⦌} {e : ∀ i, Edge ((dgPoints.point Y).app _ x) (t i)}
    {f : ∀ i, Edge ((dgPoints.point Y).app _ (u i)) (t i)}
    (he : ∀ i, animatedAlgebras.IsSmooth (Y.proj.app _ (e i).edge))
    (hf : ∀ i, animatedAlgebras.IsSmooth (Y.proj.app _ (f i).edge))
    (hcover : ∀ p, ∃ i, p ∈ Set.range (PrimeSpectrum.comap
      (pointMap (animatedAlgebras.piZero k) Y.proj (e i)).hom.toRingHom))
    (hu : ∀ i, Algebra.FiniteType k (algebraOf ((dgPoints.algebra Y).app _ (u i))).1.zeroHomology ∧
      DG.IsQuasiSmoothAlgebra (algebraOf ((dgPoints.algebra Y).app _ (u i)))) :
    Algebra.FiniteType k (algebraOf ((dgPoints.algebra Y).app _ x)).1.zeroHomology ∧
      DG.IsQuasiSmoothAlgebra (algebraOf ((dgPoints.algebra Y).app _ x)) := by
  obtain ⟨hdq, hYq, -⟩ := id (isEquivalence_dgPoints_fst hT Y)
  have := animatedAlgebras.quasicategory k
  have := quasicategory_dgAlgebra k
  have := InfinityCat.isEquivalence_hoFunctor_map (isEquivalence_dgPoints_fst hT Y)
  let P := (hoFunctor.map (dgPoints.point Y)).toFunctor
  choose w j hj using fun i => (isEquivalence_dgPoints_fst hT Y).exists_invertible_edge_to (t i)
  choose j' hj'i hj' using fun i => exists_inverse_edge (hj i)
  have lift : ∀ {a b : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
      (m : hoObj ((dgPoints.point Y).app _ a) ⟶ hoObj ((dgPoints.point Y).app _ b)),
      ∃ E : Edge a b,
        homMk (V := (truncation 2).obj Y.points) (E.map (dgPoints.point Y)).toTruncated = m :=
    fun {a b} m => by
      obtain ⟨E, hE⟩ := InfinityCat.TwoCells.exists_homMk_eq
        (E := (dgPoints Y : SSet.{u + 1})) (x := a) (y := b)
        (P.preimage (X := hoObj a) (Y := hoObj b) m)
      exact ⟨E, (congrArg P.map hE).trans (P.map_preimage (X := hoObj a) (Y := hoObj b) m)⟩
  -- the cover and the members, lifted to dg points
  choose E hE using fun i => lift (homMk (V := (truncation 2).obj Y.points) (e i).toTruncated ≫
    homMk (V := (truncation 2).obj Y.points) (j' i).toTruncated)
  choose F hF using fun i => lift (homMk (V := (truncation 2).obj Y.points) (f i).toTruncated ≫
    homMk (V := (truncation 2).obj Y.points) (j' i).toTruncated)
  have hEs : ∀ i, animatedAlgebras.IsSmooth (Y.proj.app _ ((E i).map (dgPoints.point Y)).edge) :=
    fun i => isSmooth_of_homMk_comp (e i) (j' i) ((E i).map (dgPoints.point Y)) (hE i).symm (he i)
      (isSmooth_proj_of_isInvertibleEdge (hj'i i))
  have hmem : ∀ i, Algebra.FiniteType k
      (algebraOf ((dgPoints.algebra Y).app _ (w i))).1.zeroHomology ∧
        DG.IsQuasiSmoothAlgebra (algebraOf ((dgPoints.algebra Y).app _ (w i))) := fun i =>
    finiteType_isQuasiSmooth_of_edge (F i) (isSmooth_of_homMk_comp (f i) (j' i)
      ((F i).map (dgPoints.point Y)) (hF i).symm (hf i)
      (isSmooth_proj_of_isInvertibleEdge (hj'i i))) (hu i)
  -- the maps of algebras
  let alg := dgPoints.algebra Y
  choose φ hφ using fun i => exists_algebraEdge_eq (((E i).map alg).ofEq
    (algebraVertex_algebraOf _).symm (algebraVertex_algebraOf _).symm)
  have hmap : ∀ i, IsFlatMap (φ i) ∧ (zeroHomologyMap (φ i)).toRingHom.Smooth := fun i =>
    isFlatMap_and_smooth_of_edge (E i) (hφ i) (hEs i)
  have hsurj : ∀ p, ∃ i,
      p ∈ Set.range (PrimeSpectrum.comap (zeroHomologyMap (φ i)).toRingHom) := fun p => by
    obtain ⟨i, hi⟩ := hcover
      (PrimeSpectrum.comap (dgPoints.piZeroEquiv x).symm.toAlgHom.toRingHom p)
    obtain ⟨T⟩ := (InfinityCat.TwoCells.nonempty_compStruct_iff ((E i).map (dgPoints.point Y))
      (j i) (e i)).2 ((congrArg (· ≫ _) (hE i)).trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (hj' i)).trans (Category.comp_id _))))
    exact ⟨i, mem_range_comap_zeroHomologyMap (E i) (hφ i) T hi⟩
  have (i : ι) : Algebra.FiniteType k
      (algebraOf ((dgPoints.algebra Y).app _ (w i))).1.zeroHomology := (hmem i).1
  have : Algebra.FiniteType k (algebraOf ((dgPoints.algebra Y).app _ x)).1.zeroHomology :=
    RingHom.finiteType_of_smooth_cover (fun i => zeroHomologyMap (φ i)) (fun i => (hmap i).2) hsurj
  refine ⟨this, isQuasiSmoothAlgebra_of_smooth_cover (fun i => (hmap i).1) (fun i => ?_)
    (fun p => ?_) (algebraOf _).2 (fun i => (algebraOf _).2) fun i => (hmem i).2⟩
  · rw [mapZeroHomology_eq_zeroHomologyMap]
    exact (hmap i).2
  · obtain ⟨i, hi⟩ := hsurj p
    exact ⟨i, by rwa [mapZeroHomology_eq_zeroHomologyMap]⟩

end DerivedGeometry.Prestack

end
