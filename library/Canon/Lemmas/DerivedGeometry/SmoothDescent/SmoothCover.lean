import Canon.DerivedGeometry.ArtinStack
import Canon.Lemmas.DerivedGeometry.DG.AlgebraEdges
import Canon.Lemmas.DerivedGeometry.EtaleLift.SmoothInvariance
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ToAnimatedSmooth
import Canon.Lemmas.DerivedGeometry.QCohModel
import Canon.Lemmas.DerivedGeometry.QCohTensorColimits
import Canon.Lemmas.DerivedGeometry.SmoothDescent.AtlasCover
import Canon.Lemmas.DerivedGeometry.SmoothDescent.CoveredDescent
import Canon.Lemmas.DerivedGeometry.ZariskiRestriction.PointRing
import Canon.Lemmas.InfinityCat.ColimitSkeleta.LeftFibrationSlices
import Canon.Lemmas.InfinityCat.EquivalenceSliceVertices
import Canon.Lemmas.InfinityCat.UnitObjects

/-!
# The pullback of a smooth atlas to an affine point, as a cover by maps of algebras

When dg algebras model animated algebras, the pullback of a smooth atlas of a prestack to a dg
point over an algebra `R` is given by a family of maps of semifree algebras out of `R`: they are
flat and of finite presentation on `H₀`, their spectra cover that of `H₀ R`, and an affine over
the point meets the image of the atlas exactly when its map from `R` factors through one of them.

## Main results

* `DerivedGeometry.Prestack.exists_smooth_cover`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open InfinityCat.MappingFamily (toBase)

noncomputable section

namespace DerivedGeometry

section Slice

variable {X : SSet.{u + 1}} {x : X _⦋0⦌}

/-- An object under an object is the object of its edge. -/
theorem edgeVertex_eq {y : X _⦋0⦌} (a : (altSlice (SSet.const x : Δ[0] ⟶ X)) _⦋0⦌)
    (ε : SSet.Edge x y) (h : (slicePointEdge a).edge = ε.edge) :
    altSlice.edgeVertex x ε = a := by
  have hy : y = (altSlice.forget (SSet.const x : Δ[0] ⟶ X)).app _ a :=
    ε.tgt_eq.symm.trans ((congrArg (X.δ 0) h.symm).trans (slicePointEdge a).tgt_eq)
  refine altSlice.obj_ext ?_ (SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_const y).trans hy))
  change (fst (Δ[0] : SSet.{u + 1}) Δ[0] ▷ Δ[1]) ≫ snd _ _ ≫ SSet.yonedaEquiv.symm ε.edge = a.1.1
  rw [whiskerRight_snd_assoc, ← h]
  refine (congrArg (snd _ _ ≫ ·) (SSet.yonedaEquiv.symm_apply_apply _)).trans ?_
  rw [← Category.assoc]
  convert Category.id_comp a.1.1
  refine CartesianMonoidalCategory.hom_ext _ _ (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) ?_
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · simp

end Slice

variable {k : Type u} [CommRing k] [Algebra ℚ k]

omit [Algebra ℚ k] in
/-- A map of dg algebras hits a prime of `H₀` in one presentation when it does in the other. -/
theorem mem_range_comap_homologyZeroMap {A B : CommDGAlgCat.{u} k} (f : A ⟶ B)
    {e : A.zeroHomology ≃+* A.homologyZero}
    (he : ∀ z, e (A.toZeroHomology z) = CommDGAlgCat.zeroCycleClass A z)
    {p : PrimeSpectrum A.homologyZero}
    (hp : PrimeSpectrum.comap e.toRingHom p ∈
      Set.range (PrimeSpectrum.comap (CommDGAlgCat.zeroHomologyMap f).toRingHom)) :
    p ∈ Set.range (PrimeSpectrum.comap (CommDGAlgCat.homologyZeroMap f)) := by
  obtain ⟨eB, heB⟩ := CommDGAlgCat.exists_zeroHomologyEquiv B
  obtain ⟨r, hr⟩ := hp
  have hmap : (CommDGAlgCat.homologyZeroMap f).comp e.toRingHom =
      eB.toRingHom.comp (CommDGAlgCat.zeroHomologyMap f).toRingHom := by
    refine RingHom.ext fun c => ?_
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective (I := A.zeroBoundaries) c
    exact ((congrArg (CommDGAlgCat.homologyZeroMap f) (he c)).trans
      (CommDGAlgCat.homologyZeroMap_zeroCycleClass f c)).trans (heB _).symm
  refine ⟨PrimeSpectrum.comap eB.symm.toRingHom r,
    PrimeSpectrum.comap_injective_of_surjective e.toRingHom e.surjective ?_⟩
  rw [← PrimeSpectrum.comap_comp_apply, hmap, PrimeSpectrum.comap_comp_apply,
    ← PrimeSpectrum.comap_comp_apply (f := eB.toRingHom), RingEquiv.symm_toRingHom_comp_toRingHom,
    PrimeSpectrum.comap_id]
  exact hr

namespace Prestack

-- the comparison of simplices of dg points with those of animated algebras is slow
set_option maxHeartbeats 1000000 in
/-- **The pullback of a smooth atlas to a dg point is a cover by maps of algebras**: flat, of
finite presentation on `H₀`, jointly surjective, and detecting the affines over the point that
meet the image of the atlas. -/
theorem exists_smooth_cover (hT : InfinityCat.IsEquivalence (toAnimated k))
    (Y : Prestack k) {ι : Type (u + 1)} [Small.{u} ι] (v : ι → Y.points _⦋0⦌)
    (hv : Prestack.IsSmoothAtlas Y v) (x : (dgPoints Y : SSet.{u + 1}) _⦋0⦌)
    {R : (semifreeAlgebras k).Obj}
    (hR : SSet.const x ≫ dgPoints.algebra Y = (SSet.const (algebraVertex R) : Δ[0] ⟶ DGAlgebra k)) :
    ∃ (T : ι → (semifreeAlgebras k).Obj) (φ : ∀ i, R.1 ⟶ (T i).1),
      (∀ i, CommDGAlgCat.IsFlatMap (φ i) ∧
        (CommDGAlgCat.homologyZeroMap (φ i)).FinitePresentation) ∧
      (∀ p : PrimeSpectrum R.1.homologyZero,
        ∃ i, p ∈ Set.range (PrimeSpectrum.comap (CommDGAlgCat.homologyZeroMap (φ i)))) ∧
      ∀ a : (altSlice (SSet.const x : Δ[0] ⟶ (dgPoints Y : SSet.{u + 1}))) _⦋0⦌,
        (altSlice.forget _).app _ a ∈
            imageVertices (toBase (sliceUnion.proj v) (dgPoints.point Y)) ↔
          ∃ i, Nonempty (Edge (altSlice.edgeVertex (algebraVertex R) (algebraEdge (φ i)))
            ((altSlice.postcomp (dgPoints.algebra Y) hR).app _ a)) := by
  have hpt := isEquivalence_dgPoints_fst hT Y
  have := hT.2.1
  have := hpt.2.1
  have hleft : SSet.leftFibrations (dgPoints.algebra Y) :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) (isPullback_dgPoints Y) Y.2
  let y : Y.points _⦋0⦌ := (dgPoints.point Y).app _ x
  have hy : (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ _) ≫ dgPoints.point Y = SSet.const y :=
    const_comp _ _
  have hxR : (dgPoints.algebra Y).app _ x = algebraVertex R := by
    rw [← SSet.yonedaEquiv_const (algebraVertex R), ← hR, SSet.yonedaEquiv_comp,
      SSet.yonedaEquiv_const]
  have hmem : ∀ {n : SimplexCategoryᵒᵖ} (w : (dgPoints Y : SSet.{u + 1}).obj n),
      Y.proj.app _ ((dgPoints.point Y).app _ w) =
        (toAnimated k).app _ ((dgPoints.algebra Y).app _ w) := fun w => w.2
  have hyA : Y.proj.app _ y = (toAnimated k).app _ (algebraVertex R) :=
    (hmem x).trans (congrArg _ hxR)
  let P := altSlice.postcomp (dgPoints.point Y) hy
  let A := altSlice.postcomp (dgPoints.algebra Y) hR
  have hA : SSet.trivialFibrations A := altSlice.trivialFibrations_postcomp_vertex hleft x hR
  have hP : ∀ a, (altSlice.forget (SSet.const y : Δ[0] ⟶ Y.points)).app _ (P.app (op ⦋0⦌) a) =
      (dgPoints.point Y).app _ ((altSlice.forget _).app _ a) := fun a =>
    ConcreteCategory.congr_hom
      (NatTrans.congr_app (altSlice.postcomp_forget (dgPoints.point Y) hy) (op ⦋0⦌)) a
  have hv₁ : ∀ i, ∃ c : (pointFibreProduct
      (altSlice.forget (SSet.const (v i) : Δ[0] ⟶ Y.points)) y : SSet.{u + 1}) _⦋0⦌,
      IsStronglyInitial c ∧
        animatedAlgebras.IsSmooth (Y.proj.app _ (pointFibreProduct.edge c)) := fun i =>
    (hv.1 i).4 y
  choose c hc hsm using hv₁
  choose a η hη using fun i => hpt.exists_edge_postcomp hy (c i).1.2
  -- the map of algebras of each member
  have hT' : ∀ i, ∃ (S : (semifreeAlgebras k).Obj) (φ : R.1 ⟶ S.1),
      (algebraEdge φ).edge = (slicePointEdge (A.app (op ⦋0⦌) (a i))).edge := fun i => by
    obtain ⟨S, hS⟩ := exists_algebraVertex_eq
      ((altSlice.forget _).app _ (A.app (op ⦋0⦌) (a i)))
    exact ⟨S, exists_algebraEdge_eq ((slicePointEdge (A.app _ (a i))).ofEq rfl hS.symm)⟩
  choose T φ hφ using hT'
  have hb : ∀ i, altSlice.edgeVertex (algebraVertex R) (algebraEdge (φ i)) = A.app _ (a i) :=
    fun i => edgeVertex_eq _ _ (hφ i).symm
  -- its animated edge is that of the image of the object
  have hedge : ∀ i, Y.proj.app _ (slicePointEdge (P.app (op ⦋0⦌) (a i))).edge =
      (toAnimated k).app _ (algebraEdge (φ i)).edge := fun i => by
    rw [hφ i, slicePointEdge_postcomp, slicePointEdge_postcomp, hmem]
  have htri : ∀ i, Nonempty (SSet.Edge.CompStruct (slicePointEdge (c i).1.2) (forgetEdge (η i))
      (slicePointEdge (P.app _ (a i)))) := fun i => nonempty_compStruct_slicePointEdge (η i)
  refine ⟨T, φ, fun i => ?_, fun p => ?_, fun b => ⟨fun hb' => ?_, fun ⟨i, ⟨ε⟩⟩ => ?_⟩⟩
  · obtain ⟨t⟩ := htri i
    have hc₀ : ((slicePointEdge (c i).1.2).map Y.proj).edge =
        Y.proj.app _ (pointFibreProduct.edge (c i)) := rfl
    have h₀ : animatedAlgebras.IsSmooth ((slicePointEdge (c i).1.2).map Y.proj).edge :=
      hc₀ ▸ hsm i
    have hη' : animatedAlgebras.IsSmooth ((forgetEdge (η i)).map Y.proj).edge :=
      animatedAlgebras.isSmooth_of_isInvertibleEdge _
        (((hη i).map (altSlice.forget (SSet.const y : Δ[0] ⟶ Y.points))).map Y.proj)
    have he : ((slicePointEdge (P.app _ (a i))).map Y.proj).edge =
        (toAnimated k).app _ (algebraEdge (φ i)).edge := hedge i
    have h : animatedAlgebras.IsSmooth ((toAnimated k).app _ (algebraEdge (φ i)).edge) :=
      he ▸ animatedAlgebras.IsSmooth.comp (t.map Y.proj) h₀ hη'
    obtain ⟨h₁, h₂⟩ := (isSmooth_toAnimated_iff _).1 h
    exact ⟨(congrArg CommDGAlgCat.IsFlatMap (simplexMap_algebraEdge (φ i))).mp h₁,
      RingHom.Smooth.finitePresentation ((congrArg (fun f : R.1 ⟶ (T i).1 =>
        (CommDGAlgCat.homologyZeroMap f).Smooth) (simplexMap_algebraEdge (φ i))).mp h₂)⟩
  · obtain ⟨eR, heR⟩ := CommDGAlgCat.exists_zeroHomologyEquiv R.1
    obtain ⟨m, hm⟩ := exists_primeMap hyA
    obtain ⟨i, z, e, e', hz⟩ := hv.2 y (m (PrimeSpectrum.comap eR.toRingHom p))
    refine ⟨i, mem_range_comap_homologyZeroMap (φ i) heR
      (hm _ (φ i) _ ((slicePointEdge (P.app _ (a i))).map Y.proj) (hedge i) _ ?_)⟩
    let d : (pointFibreProduct (altSlice.forget (SSet.const (v i) : Δ[0] ⟶ Y.points)) y :
        SSet.{u + 1}) _⦋0⦌ :=
      ⟨(altSlice.edgeVertex (v i) e', altSlice.edgeVertex y e),
        (forget_app_edgeVertex e').trans (forget_app_edgeVertex e).symm⟩
    obtain ⟨s⟩ := (hc i).nonempty_edge d
    obtain ⟨t₁⟩ := nonempty_compStruct_slicePointEdge
      (s.map ((pointFibreProduct _ y).ι ≫ snd _ _))
    obtain ⟨t₂⟩ := htri i
    refine range_comap_pointMap_subset (animatedAlgebras.piZero k) (𝟙 _) (t₂.map Y.proj)
      (((hη i).map (altSlice.forget (SSet.const y : Δ[0] ⟶ Y.points))).map Y.proj) ?_
    refine seenPrimes_subset_of_comp (animatedAlgebras.piZero k)
      (d := (slicePointEdge (altSlice.edgeVertex y e)).map Y.proj) (t₁.map Y.proj) ?_
    exact (seenPrimes_congr (animatedAlgebras.piZero k) (e.map Y.proj)
      ((slicePointEdge (altSlice.edgeVertex y e)).map Y.proj)
      (congrArg (Y.proj.app _) (slicePointEdge_edgeVertex e).symm)).subset hz
  · obtain ⟨⟨⟨⟨i, w⟩, z⟩, hwz⟩, hz⟩ := hb'
    let e : Edge (v i) ((altSlice.forget _).app _ (P.app _ b)) :=
      (slicePointEdge w).ofEq rfl (hwz.trans ((congrArg _ hz).trans (hP b).symm))
    let d : (pointFibreProduct (altSlice.forget (SSet.const (v i) : Δ[0] ⟶ Y.points)) y :
        SSet.{u + 1}) _⦋0⦌ := ⟨(altSlice.edgeVertex (v i) e, P.app _ b), forget_app_edgeVertex e⟩
    obtain ⟨s⟩ := (hc i).nonempty_edge d
    obtain ⟨J⟩ := (hη i).nonempty_invStruct
    let f₀ : Edge (c i).1.2 (P.app _ b) := s.map ((pointFibreProduct _ y).ι ≫ snd _ _)
    obtain ⟨g, -⟩ := TwoCells.exists_homMk_eq (SSet.Truncated.HomotopyCategory.homMk
      (V := (truncation 2).obj (altSlice (SSet.const y : Δ[0] ⟶ Y.points))) J.inv.toTruncated ≫
      SSet.Truncated.HomotopyCategory.homMk
        (V := (truncation 2).obj (altSlice (SSet.const y : Δ[0] ⟶ Y.points))) f₀.toTruncated)
    obtain ⟨f⟩ := hpt.nonempty_edge_of_postcomp hy g
    exact ⟨i, ⟨(f.map A).ofEq (hb i).symm rfl⟩⟩
  · obtain ⟨f⟩ := SSet.KanHomotopy.nonempty_edge_of_rlp A hA (e₀ := a i) (e₁ := b)
      (ε.ofEq (hb i) rfl)
    let f' := (forgetEdge (η i)).ofEq (c i).2.symm (hP (a i))
    obtain ⟨g, -⟩ := TwoCells.exists_homMk_eq (SSet.Truncated.HomotopyCategory.homMk
      (V := (truncation 2).obj Y.points) (slicePointEdge (c i).1.1).toTruncated ≫
        SSet.Truncated.HomotopyCategory.homMk f'.toTruncated)
    obtain ⟨g', -⟩ := TwoCells.exists_homMk_eq (SSet.Truncated.HomotopyCategory.homMk
      (V := (truncation 2).obj Y.points) g.toTruncated ≫ SSet.Truncated.HomotopyCategory.homMk
        ((f.map (altSlice.forget _)).map (dgPoints.point Y)).toTruncated)
    exact ⟨⟨(⟨i, altSlice.edgeVertex (v i) g'⟩, (altSlice.forget _).app _ b),
      forget_app_edgeVertex g'⟩, rfl⟩

end Prestack

end DerivedGeometry
