import Canon.Lemmas.DerivedGeometry.ArtinStack.AffineDiagonal
import Canon.Lemmas.DerivedGeometry.MappingPrestack.DescentTransfer
import Canon.Lemmas.DerivedGeometry.PerfectStacks.AnimatedLocalisation
import Canon.Lemmas.DerivedGeometry.PerfectStacks.GluedAlgebras.Animated
import Canon.Lemmas.DerivedGeometry.SmoothPoints.AffineOpens
import Canon.Lemmas.DerivedGeometry.QCohSmall.BasicOpens
import Canon.Lemmas.DerivedGeometry.ZariskiDescent.BasicCovers
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.SpecSheaves

/-!
# Prestacks covered by affine loci of functions

The loci where functions on a prestack are invertible are open.  If these loci are affine for some
functions that generate the unit ideal at each point, as for an open part of an affine, then the
diagonal of the prestack is affine, as the functions of the two entries of a pair agree on the
diagonal.  So the prestack is an Artin stack of level `1` with these loci as atlas.

## Main results

* `DerivedGeometry.hasAffineDiagonal_of_unitLocus`: the diagonal.
* `DerivedGeometry.Prestack.isJointlySurjective_of_opens`: affine opens that cover the points with
  values in fields are jointly surjective.
* `DerivedGeometry.Prestack.isArtinOfLevel_one_of_unitLocus`: the stack.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
open InfinityCat InfinityCat.LeftLocalization

noncomputable section

namespace DerivedGeometry

/-- Finitely many members of a family with a combination equal to one. -/
theorem exists_fin_sum_eq_one {R T : Type*} [CommRing R] [Nonempty T] {v : T → R}
    (h : Ideal.span (Set.range v) = ⊤) :
    ∃ (n : ℕ) (t : Fin (n + 1) → T) (c : Fin (n + 1) → R), ∑ j, c j * v (t j) = 1 := by
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 ((Ideal.eq_top_iff_one _).1 h)
  let e := c.support.equivFin
  refine ⟨_, Fin.cons (Classical.arbitrary T) fun j => (e.symm j).1,
    Fin.cons 0 fun j => c (e.symm j).1, ?_⟩
  rw [Fin.sum_univ_succ, ← hc]
  simp only [Fin.cons_zero, Fin.cons_succ, zero_mul, zero_add]
  rw [e.symm.sum_comp fun x : c.support => c x.1 * v x.1]
  exact Finset.sum_coe_sort c.support fun x => c x * v x

section

variable {k : Type u} [CommRing k] {B Y : SSet.{u + 1}} {π : B ⟶ nerve (CommAlgCat.{u} k)}
  {q : Y ⟶ B}

/-- The locus where a function is invertible is open. -/
theorem IsNaturalElement.isZariskiOpen {r : ∀ y : Y _⦋0⦌, pointRing π q y}
    (hr : IsNaturalElement π q r) : IsZariskiOpen π q (unitLocus π q r) := fun x =>
  ⟨PrimeSpectrum.basicOpen (r x), fun y e => by
    rw [range_comap_subset_basicOpen_iff]
    exact (congrArg IsUnit (hr e)).symm.to_iff⟩

variable [Quasicategory B] {T : Type*} [Nonempty T] {r : T → ∀ y : Y _⦋0⦌, pointRing π q y}

/-- **A prestack covered by affine loci of functions has affine diagonal.** -/
theorem hasAffineDiagonal_of_unitLocus (hπ : HasLocalisations π) (hq : SSet.leftFibrations q)
    (hd : HasBasicDescent π q) (hrep : ∀ s : B _⦋0⦌, HasBasicDescent π (sliceEnd s))
    (hglue : HasGluedAlgebras π)
    (hpush : InfinityCat.HasColimitsOfShape
      (Limits.pushout InfinityCat.intervalZero.{u + 1} InfinityCat.intervalZero.{u + 1}) B)
    (hinit : ∃ o : B _⦋0⦌, IsStronglyInitial o) (hr : ∀ t, IsNaturalElement π q (r t))
    (haff : ∀ t, IsAffineSubprestack (unitLocus π q (r t)))
    (hspan : ∀ y, Ideal.span (Set.range fun t => r t y) = ⊤) : HasAffineDiagonal q := by
  -- the functions of the two entries of a pair
  have key : ∀ (s : pullback q q ⟶ Y) (d : pullback q q ⟶ B), s ≫ q = d →
      ∃ R : T → ∀ z, pointRing π d z, (∀ t, IsNaturalElement π d (R t)) ∧
        (∀ t z, HEq (R t z) (r t (s.app _ z))) ∧
          (∀ z, Ideal.span (Set.range fun t => R t z) = ⊤) ∧
            ∀ t z, IsUnit (R t z) → s.app _ z ∈ unitLocus π q (r t) := by
    rintro s _ rfl
    exact ⟨fun t z => r t (s.app _ z), fun t _ _ e => hr t (e.map s), fun _ _ => HEq.rfl,
      fun z => hspan _, fun _ _ => id⟩
  obtain ⟨R₁, hR₁, hh₁, hs₁, hu₁⟩ := key (pullback.fst q q) _ pullback.condition
  obtain ⟨R₂, hR₂, hh₂, -, hu₂⟩ := key (pullback.snd q q) _ rfl
  refine hasAffineDiagonal_of_loci hπ hq hd hrep hglue hpush hinit fun z => ?_
  have h2 := Ideal.span_pow_eq_top _ (hs₁ z) 2
  rw [← Set.range_comp] at h2
  obtain ⟨n, t, c, hc⟩ := exists_fin_sum_eq_one h2
  refine ⟨n, fun j => R₁ (t j) z * R₂ (t j) z, c, fun j => ⟨unitLocus π q (r (t j)),
    fun x y e => IsNaturalElement.mem_unitLocus_of_edge (hr _) e, haff _, fun z' e he => ?_⟩,
    fun y e => ?_⟩
  · rw [map_mul, hR₁ _ e, hR₂ _ e, IsUnit.mul_iff] at he
    exact ⟨hu₁ _ _ he.1, hu₂ _ _ he.2⟩
  · have hy : (pullback.fst q q).app _ ((pullback.diagonal q).app _ y) =
        (pullback.snd q q).app _ ((pullback.diagonal q).app _ y) :=
      congrArg (fun m : Y ⟶ Y => m.app (op ⦋0⦌) y)
        ((pullback.diagonal_fst q).trans (pullback.diagonal_snd q).symm)
    have h := congrArg (pointMap π (pullback.snd q q ≫ q) e).hom hc
    rw [map_one, map_sum] at h
    rw [← h, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : R₁ (t j) ((pullback.diagonal q).app _ y) =
        R₂ (t j) ((pullback.diagonal q).app _ y) :=
      eq_of_heq ((hh₁ _ _).trans ((congr_arg_heq (r (t j)) hy).trans (hh₂ _ _).symm))
    rw [map_mul, map_mul, map_mul, hR₁ _ e, hR₂ _ e, ← hj, Function.comp_apply, map_pow, hR₁ _ e,
      pow_two]

end

namespace Prestack

variable {k : Type u} [CommRing k] {Y : Prestack k}

/-- Every prime of `π₀` at a point is seen at a point with values in a field. -/
theorem exists_edge_field_point (y : Y.points _⦋0⦌)
    (p : PrimeSpectrum (pointRing (animatedAlgebras.piZero k) Y.proj y)) :
    ∃ (z : Y.points _⦋0⦌) (e : Edge y z), IsField (pointRing (animatedAlgebras.piZero k) Y.proj z) ∧
      Set.range (PrimeSpectrum.comap
        (pointMap (animatedAlgebras.piZero k) Y.proj e).hom.toRingHom) = {p} := by
  obtain ⟨t, e, ht, he⟩ := exists_edge_field (Y.proj.app _ y) p
  obtain ⟨g, hg₁, hg₂⟩ := SSet.leftFibrations.exists_lift_edge Y.property y e.edge e.src_eq
  let e' : Edge y (Y.points.δ 0 g) := Edge.mk g hg₁ rfl
  obtain rfl : Y.proj.app _ (Y.points.δ 0 g) = t :=
    (SSet.δ_naturality_apply Y.proj 0 g).trans ((congrArg _ hg₂).trans e.tgt_eq)
  obtain rfl : e'.map Y.proj = e := Edge.ext hg₂
  have : Nontrivial (pointRing (animatedAlgebras.piZero k) Y.proj (Y.points.δ 0 g)) :=
    ht.nontrivial
  exact ⟨_, e', ht, (Set.range_nonempty _).subset_singleton_iff.1 he⟩

/-- **Affine opens that cover the points with values in fields** are jointly surjective. -/
theorem isJointlySurjective_of_opens {ι : Type (u + 1)} {P : ι → Set (Y.points _⦋0⦌)}
    {v : ∀ i, (InfinityCat.fullSubcomplex Y.points (P i) : SSet.{u + 1}) _⦋0⦌}
    (hv : ∀ i, IsStronglyInitial (v i))
    (hcov : ∀ x, IsField (pointRing (animatedAlgebras.piZero k) Y.proj x) → ∃ i, x ∈ P i) :
    IsJointlySurjective (animatedAlgebras.piZero k) Y.proj fun i => (v i).1 := fun y p => by
  obtain ⟨z, e, hz, he⟩ := exists_edge_field_point y p
  obtain ⟨i, hi⟩ := hcov z hz
  obtain ⟨d⟩ := (hv i).nonempty_edge ⟨z, (vertex_mem_fullSubcomplex_iff _).2 hi⟩
  exact ⟨i, z, e, d.map (InfinityCat.fullSubcomplex Y.points (P i)).ι, he ▸ rfl⟩

variable [Algebra ℚ k] {T : Type u} [Nonempty T]
  {r : T → ∀ y, pointRing (animatedAlgebras.piZero k) Y.proj y}

/-- Affine prestacks have descent along basic covers. -/
theorem hasBasicDescent_sliceEnd (s : (animatedAlgebras k) _⦋0⦌) :
    HasBasicDescent (animatedAlgebras.piZero k) (sliceEnd s) := fun t n f hf => by
  have := animatedAlgebras.quasicategory k
  obtain ⟨c, hc, -, hci⟩ := exists_isStronglyInitial_slice (animatedAlgebras.piZero k) s
  exact restricts_of_isStronglyInitial (Spec s).property (leftFibrations_sliceEnd s)
    (HomInitial.isStronglyInitial_identity s) hci (hc.trans (SSet.yonedaEquiv_const s).symm) _
    (restricts_unitArrows_of_isDerivedStack
      (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k)
      (SatakeTheory.AnimatedEquivalence.isDerivedStack_spec s) t n f hf)

/-- **A prestack covered by affine loci of functions** has affine diagonal. -/
theorem hasAffineDiagonal_of_unitLocus
    (hd : HasBasicDescent (animatedAlgebras.piZero k) Y.proj)
    (hr : ∀ t, IsNaturalElement (animatedAlgebras.piZero k) Y.proj (r t))
    (haff : ∀ t, IsAffineSubprestack (unitLocus (animatedAlgebras.piZero k) Y.proj (r t)))
    (hspan : ∀ y, Ideal.span (Set.range fun t => r t y) = ⊤) : HasAffineDiagonal Y.proj :=
  have hT := SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k
  have := animatedAlgebras.quasicategory k
  DerivedGeometry.hasAffineDiagonal_of_unitLocus (hasLocalisations_piZero hT) Y.property hd
    hasBasicDescent_sliceEnd (hasGluedAlgebras_piZero hT) FurtherNotions.hasPushouts_animatedAlgebras
    ⟨_, animatedAlgebras.isStronglyInitial_ofAlgebra⟩ hr haff hspan

/-- **A prestack covered by affine loci of functions** is an Artin stack of level `1`. -/
theorem isArtinOfLevel_one_of_unitLocus
    (hd : HasBasicDescent (animatedAlgebras.piZero k) Y.proj)
    (hr : ∀ t, IsNaturalElement (animatedAlgebras.piZero k) Y.proj (r t))
    (haff : ∀ t, IsAffineSubprestack (unitLocus (animatedAlgebras.piZero k) Y.proj (r t)))
    (hspan : ∀ y, Ideal.span (Set.range fun t => r t y) = ⊤) : IsArtinOfLevel 1 Y.obj := by
  have hdiag := hasAffineDiagonal_of_unitLocus hd hr haff hspan
  choose v hv using haff
  refine isArtinOfLevel_one_iff.2 ⟨hdiag, ULift.{u + 1} T, inferInstance, fun t => (v t.down).1,
    fun t => isSmoothPoint_of_isAffineOpenPoint
      (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k) hdiag
      ⟨_, IsNaturalElement.isZariskiOpen (hr t.down), (v t.down).2, hv t.down⟩,
    isJointlySurjective_of_opens (fun t => hv t.down) fun x hx => ?_⟩
  by_contra h
  have := hx.nontrivial
  have h0 : ∀ t, r t x = 0 := fun t => by
    by_contra ht
    obtain ⟨b, hb⟩ := hx.mul_inv_cancel ht
    exact h ⟨⟨t⟩, IsUnit.of_mul_eq_one b hb⟩
  have h1 := hspan x
  simp only [h0, Set.range_const, Ideal.span_singleton_zero] at h1
  exact bot_ne_top h1

end Prestack

end DerivedGeometry

end
