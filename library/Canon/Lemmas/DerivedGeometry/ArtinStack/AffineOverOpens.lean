import Canon.Lemmas.DerivedGeometry.ArtinStack.FunctionLoci
import Canon.Lemmas.DerivedGeometry.ArtinStack.LevelIndependence
import Canon.Lemmas.DerivedGeometry.ArtinStack.OpenDiagonal
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.PointLocus

/-!
# Maps that are affine over open parts of their target

Let `f : X ⟶ Z` be a map of prestacks whose base changes to the affines in some open parts of `Z`
are affine, where these parts contain the images of the points with values in fields.  The base
change of `f` to any affine is then covered by affine loci of functions of the affine, so it is an
Artin stack of level `1`.  The diagonal of a prestack with an affine open cover is such a map.

## Main results

* `DerivedGeometry.pointFibreProduct.exists_unitLocus_cover`: the functions.
* `DerivedGeometry.Prestack.isArtinOfLevel_one_of_affine_over_opens`: base changes.
* `DerivedGeometry.Prestack.isArtinOfLevel_one_diagonalFibre`: the diagonal.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
open InfinityCat InfinityCat.LeftLocalization

noncomputable section

namespace DerivedGeometry

section

variable {k : Type u} [CommRing k] {B X Z : SSet.{u + 1}} {π : B ⟶ nerve (CommAlgCat.{u} k)}

/-- Points of a prestack have localisations at the elements of their rings. -/
theorem exists_localisation (hπ : HasLocalisations π) {q : Z ⟶ B} (hq : SSet.leftFibrations q)
    (z : Z _⦋0⦌) (a : pointRing π q z) :
    ∃ (z' : Z _⦋0⦌) (l : Edge z z'), IsLocalisationAt π (l.map q) a := by
  obtain ⟨t, e, he⟩ := hπ (q.app _ z) a
  obtain ⟨g, hg₁, hg₂⟩ := SSet.leftFibrations.exists_lift_edge hq z e.edge e.src_eq
  obtain rfl : q.app _ (Z.δ 0 g) = t :=
    (SSet.δ_naturality_apply q 0 g).trans ((congrArg _ hg₂).trans e.tgt_eq)
  obtain rfl : (Edge.mk g hg₁ rfl : Edge z (Z.δ 0 g)).map q = e := Edge.ext hg₂
  exact ⟨_, _, he⟩

variable [Quasicategory B] [Quasicategory X] {f : X ⟶ Z} {q : Z ⟶ B} {ι : Type*} [Nonempty ι]
  {R : ι → Set (Z _⦋0⦌)} {z : Z _⦋0⦌}

/-- **The base change of a map that is affine over open parts of its target** is covered by affine
loci of functions. -/
theorem pointFibreProduct.exists_unitLocus_cover (hπ : HasLocalisations π)
    (hq : SSet.leftFibrations q) (hR : ∀ i, IsZariskiOpen π q (R i))
    (haff : ∀ i, ∀ w ∈ R i, ∃ c : (pointFibreProduct f w : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial c)
    (hcov : ∀ (w : (pointFibreProduct f z : SSet.{u + 1}) _⦋0⦌)
      (p : PrimeSpectrum (pointRing π (toBase f z q) w)),
      ∃ (w' : (pointFibreProduct f z : SSet.{u + 1}) _⦋0⦌) (e : Edge w w') (i : ι),
        f.app _ w'.1.1 ∈ R i ∧
          p ∈ Set.range (PrimeSpectrum.comap (pointMap π (toBase f z q) e).hom.toRingHom)) :
    ∃ (T : Type u) (_ : Nonempty T) (r : T → ∀ w, pointRing π (toBase f z q) w),
      (∀ t, IsNaturalElement π (toBase f z q) (r t)) ∧
        (∀ t, IsAffineSubprestack (unitLocus π (toBase f z q) (r t))) ∧
          ∀ w, Ideal.span (Set.range fun t => r t w) = ⊤ := by
  have := quasicategory_of_leftFibrations hq
  choose V hV using fun i => hR i z
  let T := {a : pointRing π q z // ∃ i, PrimeSpectrum.basicOpen a ≤ V i}
  refine ⟨T, ⟨⟨0, Classical.arbitrary ι, by simp⟩⟩, fun t => pointValue f z q t.1,
    fun t => isNaturalElement_pointValue t.1, fun ⟨a, i, hi⟩ => ?_, fun w => ?_⟩
  · -- the locus of a function is the base change to the localisation
    obtain ⟨z', l, hl⟩ := exists_localisation hπ hq z a
    obtain ⟨c', hc'⟩ := haff i z' ((hV i z' l).2
      (((range_comap_subset_basicOpen_iff _ _).2 hl.isUnit).trans hi))
    obtain ⟨c, hm, hx, hc, -⟩ := exists_isStronglyInitial_locus hq l hl hc'
    exact ⟨_, hc⟩
  · -- the functions generate the unit ideal
    by_contra hw
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hw
    obtain ⟨w', e, i, hi, p', hp'⟩ := hcov w ⟨m, hm.isPrime⟩
    have hi' : (altSlice.forget (SSet.const z : Δ[0] ⟶ Z)).app _ w'.1.2 ∈ R i :=
      Eq.subst (motive := (· ∈ R i)) w'.2 hi
    obtain ⟨_, ⟨a, rfl⟩, ha, hV'⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
        ((hV i _ (slicePointEdge w'.1.2)).1 hi' ⟨p', rfl⟩) (V i).isOpen
    have hm' : pointValue f z q a w ∈ m := hle (Ideal.subset_span ⟨⟨a, i, hV'⟩, rfl⟩)
    have h : (pointMap π (toBase f z q) e).hom (pointValue f z q a w) ∈ p'.asIdeal :=
      (congrArg PrimeSpectrum.asIdeal hp').ge hm'
    rw [isNaturalElement_pointValue a e] at h
    exact ha h

end

variable {k : Type u} [CommRing k]

/-- The pairs of points of a prestack over one algebra descend along basic covers with it. -/
theorem HasBasicDescent.fibreProduct_self {B Y : SSet.{u + 1}} {π : B ⟶ nerve (CommAlgCat.{u} k)}
    {q : Y ⟶ B} (hq : SSet.leftFibrations q) (hd : HasBasicDescent π q) :
    HasBasicDescent π (((fibreProduct q q).ι ≫ fst _ _) ≫ q) := fun s m g hg => by
  have hB : Restricts (subι (sliceEnd s) (InfinityCat.fullSubcomplex _ (unitArrows π g)))
      (Over.mk (𝟙 B)) := restricts_of_rlp _ (MorphismProperty.rlp_of_isIso _ (𝟙 B))
  have hY := hd s m g hg
  have hD := Restricts.pullback (Over.homMk q (Category.comp_id q) : Over.mk q ⟶ Over.mk (𝟙 B))
    hq hq (MorphismProperty.id_mem SSet.leftHornInclusions.{u + 1}.rlp _) q hY hB
    (by change Restricts _ (Over.mk (q ≫ 𝟙 B)); rw [Category.comp_id]; exact hY)
  change Restricts _ (Over.mk (pullback.snd q q ≫ q ≫ 𝟙 B)) at hD
  rw [Category.comp_id] at hD
  let i := (isPullback_fibreProduct q q).isoPullback
  refine Restricts.of_trivialFibration (W := Over.mk (pullback.snd q q ≫ q))
    (Over.homMk i.hom ?_) ?_ ?_ hD
  · change i.hom ≫ pullback.snd q q ≫ q = ((fibreProduct q q).ι ≫ fst _ _) ≫ q
    rw [← pullback.condition, IsPullback.isoPullback_hom_fst_assoc]
  · exact MorphismProperty.rlp_of_isIso _ i.hom
  · exact MorphismProperty.rlp_of_isIso _ i.hom

/-- The pairs of points of an open part of a prestack form an open part of the pairs. -/
theorem IsZariskiOpen.pairs {B Y : SSet.{u + 1}} {π : B ⟶ nerve (CommAlgCat.{u} k)} {q : Y ⟶ B}
    {P : Set (Y _⦋0⦌)} (hP : IsZariskiOpen π q P) :
    IsZariskiOpen π (((fibreProduct q q).ι ≫ fst _ _) ≫ q) {w | w.1.1 ∈ P ∧ w.1.2 ∈ P} := by
  refine IsZariskiOpen.inter (IsZariskiOpen.preimage π hP ((fibreProduct q q).ι ≫ fst _ _)) ?_
  rw [(isPullback_fibreProduct q q).w]
  exact IsZariskiOpen.preimage π hP ((fibreProduct q q).ι ≫ snd _ _)

namespace Prestack

variable [Algebra ℚ k]

/-- **Base changes of maps that are affine over open parts** of the target have level `1`. -/
theorem isArtinOfLevel_one_of_affine_over_opens {X Z : Prestack k} {f : X.points ⟶ Z.points}
    (hf : f ≫ Z.proj = X.proj) (hX : HasBasicDescent (animatedAlgebras.piZero k) X.proj)
    (hZ : HasBasicDescent (animatedAlgebras.piZero k) Z.proj) {ι : Type*} [Nonempty ι]
    {R : ι → Set (Z.points _⦋0⦌)}
    (hR : ∀ i, IsZariskiOpen (animatedAlgebras.piZero k) Z.proj (R i))
    (haff : ∀ i, ∀ w ∈ R i, ∃ c : (pointFibreProduct f w : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial c)
    (hcov : ∀ x, IsField (pointRing (animatedAlgebras.piZero k) X.proj x) → ∃ i, f.app _ x ∈ R i)
    (z : Z.points _⦋0⦌) :
    IsArtinOfLevel 1 (Over.mk ((pointFibreProduct f z).ι ≫ fst _ _ ≫ X.proj)) := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations X.property
  have := quasicategory_of_leftFibrations Z.property
  have hfX : SSet.leftFibrations (f ≫ Z.proj) := hf ▸ X.property
  have hb : pointFibreProduct.toBase f z Z.proj = (pointFibreProduct f z).ι ≫ fst _ _ ≫ X.proj := by
    rw [← hf]
    exact (Category.assoc _ _ _).trans ((congrArg (· ≫ Z.proj) (isPullback_fibreProduct f
      (altSlice.forget (SSet.const z : Δ[0] ⟶ Z.points))).w.symm).trans (by
        simp only [Category.assoc]
        rfl))
  obtain ⟨T, hT, r, hr, hra, hrs⟩ := pointFibreProduct.exists_unitLocus_cover (f := f) (z := z)
    (hasLocalisations_piZero (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k))
    Z.property hR haff fun w p => by
      obtain ⟨w', e, hw', he⟩ := exists_edge_field_point
        (Y := ⟨Over.mk (pointFibreProduct.toBase f z Z.proj),
          pointFibreProduct.leftFibrations_toBase hfX⟩) w p
      have hx : IsField (pointRing (animatedAlgebras.piZero k)
          (pointFibreProduct.toBase f z Z.proj) w') := hw'
      rw [hb] at hx
      obtain ⟨i, hi⟩ := hcov w'.1.1 hx
      exact ⟨w', e, i, hi, he.ge rfl⟩
  rw [← hb]
  exact isArtinOfLevel_one_of_unitLocus
    (Y := ⟨Over.mk (pointFibreProduct.toBase f z Z.proj),
      pointFibreProduct.leftFibrations_toBase hfX⟩)
    (pointFibreProduct.hasBasicDescent hasBasicDescent_sliceEnd Z.property hZ (hf.symm ▸ hX))
    hr hra hrs

/-- **The diagonal of a prestack covered by affine opens** is representable by Artin stacks of level
`1`. -/
theorem isArtinOfLevel_one_diagonalFibre {Y : Prestack k}
    (hd : HasBasicDescent (animatedAlgebras.piZero k) Y.proj) {ι : Type*} [Nonempty ι]
    {P : ι → Set (Y.points _⦋0⦌)}
    (hP : ∀ i, IsZariskiOpen (animatedAlgebras.piZero k) Y.proj (P i))
    (haff : ∀ i, IsAffineSubprestack (P i))
    (hcov : ∀ x, IsField (pointRing (animatedAlgebras.piZero k) Y.proj x) → ∃ i, x ∈ P i)
    (z : (DerivedGeometry.fibreProduct Y.proj Y.proj : SSet.{u + 1}) _⦋0⦌) :
    IsArtinOfLevel 1 (diagonalFibre Y.obj z) := by
  refine isArtinOfLevel_one_of_affine_over_opens (X := Y) (f := diagonal Y.proj)
    (Z := ⟨Over.mk (((DerivedGeometry.fibreProduct Y.proj Y.proj).ι ≫ fst _ _) ≫ Y.proj),
      leftFibrations_fibreProduct_self Y.property⟩) rfl hd
    (HasBasicDescent.fibreProduct_self Y.property hd)
    (R := fun i => {w | w.1.1 ∈ P i ∧ w.1.2 ∈ P i}) (fun i => IsZariskiOpen.pairs (hP i))
    (fun i w hw => ?_) (fun x hx => ?_) z
  · have hup : ∀ a b : Y.points _⦋0⦌, Edge a b → a ∈ P i → b ∈ P i := fun _ _ e =>
      (hP i).mem_of_edge e
    obtain ⟨v, hv⟩ := haff i
    exact exists_isStronglyInitial_diagonal_of_mem Y.property hup
      (IsArtinOfLevel.hasAffineDiagonal
        (Y := Over.mk ((InfinityCat.fullSubcomplex Y.points (P i)).ι ≫ Y.proj))
        (MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _
          (leftFibrations_fullSubcomplex_ι (P i) hup) Y.property) ⟨v, hv⟩) hw.1 hw.2
  · obtain ⟨i, hi⟩ := hcov x hx
    exact ⟨i, hi, hi⟩

end Prestack

end DerivedGeometry

end
