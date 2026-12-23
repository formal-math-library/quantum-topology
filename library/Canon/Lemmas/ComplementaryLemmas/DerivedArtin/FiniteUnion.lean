import Canon.Lemmas.ComplementaryLemmas.DerivedArtin.DisjointDiagonal
import Canon.Lemmas.DerivedGeometry.ArtinStack.FunctionLoci

/-!
# Finite disjoint unions of affine schemes

The parts of a disjoint union of affine schemes are the loci where complementary idempotent
functions are invertible.  So a finite disjoint union of affine schemes is affine, and so is one
that is quasi-compact.

## Main results

* `ComplementaryLemmas.DerivedArtin.IsDisjointAtlas.exists_isNaturalElement`: the functions.
* `ComplementaryLemmas.DerivedArtin.IsDisjointAtlas.exists_isStronglyInitial`: finite disjoint unions.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet DerivedGeometry DerivedGeometry.Prestack
  InfinityCat ComplementaryLemmas.DerivedScheme

namespace ComplementaryLemmas.DerivedArtin

variable {k : Type u} [CommRing k] {Y : Prestack k} {ι : Type u} {y : ι → AffineOver Y.obj}

/-- Idempotents are equal if they are invertible at the same points with values in fields. -/
theorem eq_of_isIdempotentElem {x : AffineOver Y.obj}
    {r s : pointRing (animatedAlgebras.piZero k) Y.proj x} (hr : IsIdempotentElem r)
    (hs : IsIdempotentElem s) (h : ∀ (z : AffineOver Y.obj) (e : Edge x z),
      IsField (pointRing (animatedAlgebras.piZero k) Y.proj z) →
        (IsUnit ((pointMap (animatedAlgebras.piZero k) Y.proj e).hom r) ↔
          IsUnit ((pointMap (animatedAlgebras.piZero k) Y.proj e).hom s))) : r = s := by
  refine PrimeSpectrum.basicOpen_injOn_isIdempotentElem hr hs
    (TopologicalSpace.Opens.ext (Set.ext fun p => ?_))
  obtain ⟨z, e, hz, he⟩ := exists_edge_field_point x p
  have hp : ∀ t, p ∈ (PrimeSpectrum.basicOpen t : Set _) ↔
      IsUnit ((pointMap (animatedAlgebras.piZero k) Y.proj e).hom t) := fun t => by
    rw [← Set.singleton_subset_iff, ← he]
    exact range_comap_subset_basicOpen_iff _ _
  rw [hp, hp, h z e hz]

/-- **The parts of a disjoint union** are the loci where idempotent functions are invertible. -/
theorem IsDisjointAtlas.exists_isNaturalElement (h : IsDisjointAtlas Y y) (i : ι) :
    ∃ a : ∀ x, pointRing (animatedAlgebras.piZero k) Y.proj x,
      IsNaturalElement (animatedAlgebras.piZero k) Y.proj a ∧ (∀ x, IsIdempotentElem (a x)) ∧
        ∀ x, Nonempty (Edge (y i) x) ↔ IsUnit (a x) := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations Y.property
  choose a hi ha using h.exists_isUnit_iff i
  have hn : IsNaturalElement (animatedAlgebras.piZero k) Y.proj a := fun {x z} e =>
    eq_of_isIdempotentElem ((hi x).map _) (hi z) fun w g _ => by
      obtain ⟨c, ⟨t⟩⟩ := InfinityCat.exists_compStruct e g
      rw [← ha z w g, ha x w c,
        ← AffineOpenPoints.pointMap_comp (animatedAlgebras.piZero k) Y.proj t]
      rfl
  exact ⟨a, hn, hi, fun x => hn (Edge.id x) ▸ ha x x (Edge.id x)⟩

variable [Algebra ℚ k]

/-- **A finite disjoint union of affine schemes** is affine. -/
theorem IsDisjointAtlas.exists_isStronglyInitial [Finite ι] (h : IsDisjointAtlas Y y)
    (hY : IsDerivedStack Y.obj) : ∃ x : AffineOver Y.obj, IsStronglyInitial x := by
  have := animatedAlgebras.quasicategory k
  have hT := SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k
  have hd : HasBasicDescent (animatedAlgebras.piZero k) Y.proj :=
    restricts_unitArrows_of_isDerivedStack hT hY
  choose a hn hi ha using h.exists_isNaturalElement
  have := Fintype.ofFinite ι
  have hsum : ∀ x, ∑ i, a i x = 1 := fun x => by
    have ho : OrthogonalIdempotents fun i => a i x := ⟨fun i => hi i x, fun i j hij =>
      eq_of_isIdempotentElem ((hi i x).mul (hi j x)) IsIdempotentElem.zero fun z e hz => by
        have := hz.nontrivial
        rw [map_mul, map_zero, hn i e, hn j e, IsUnit.mul_iff, ← ha, ← ha]
        exact ⟨fun ⟨h₁, h₂⟩ => (not_subsingleton_iff_nontrivial.2 this
          ((h.2 i j z h₁ h₂).resolve_left hij)).elim, fun h0 => (not_isUnit_zero h0).elim⟩⟩
    refine eq_of_isIdempotentElem ho.isIdempotentElem_sum IsIdempotentElem.one fun z e hz => ?_
    have := hz.nontrivial
    obtain ⟨i, hiz⟩ := h.1.2 z hz
    rw [map_sum, map_one, Finset.sum_congr rfl fun j _ => hn j e,
      Finset.sum_eq_single i (fun j _ hj => ?_) fun hn => (hn (Finset.mem_univ i)).elim, ← ha]
    · exact iff_of_true hiz isUnit_one
    · by_contra h0
      obtain ⟨b, hb⟩ := hz.mul_inv_cancel h0
      exact not_subsingleton_iff_nontrivial.2 this
        ((h.2 j i z ((ha j z).2 (.of_mul_eq_one b hb)) hiz).resolve_left hj)
  cases hc : Fintype.card ι with
  | zero =>
    have := Fintype.card_eq_zero_iff.1 hc
    refine exists_isStronglyInitial_of_subsingleton (hasLocalisations_piZero hT) Y.property hd
      ⟨_, animatedAlgebras.isStronglyInitial_ofAlgebra⟩ fun x => subsingleton_of_zero_eq_one ?_
    rw [← hsum x, Finset.univ_eq_empty, Finset.sum_empty]
  | succ n =>
    let e := (Fintype.equivFinOfCardEq hc).symm
    refine exists_isStronglyInitial_of_loci (hasLocalisations_piZero hT) hasBasicDescent_sliceEnd
      (hasGluedAlgebras_piZero hT) n Y.proj Y.property hd (fun j => a (e j)) (fun _ _ => 1)
      (fun j => @hn (e j)) (fun _ _ _ _ => map_one _) (fun x => ?_) fun j => ?_
    · simp only [one_mul]
      rw [e.sum_comp fun i => a i x, hsum]
    · obtain ⟨P, hP, hy, hyi⟩ := h.1.1 (e j)
      have hPa : P = unitLocus (animatedAlgebras.piZero k) Y.proj (a (e j)) :=
        Set.ext fun x => (mem_iff_nonempty_edge hP hyi x).trans (ha (e j) x)
      exact hPa ▸ ⟨_, hyi⟩

/-- **A quasi-compact disjoint union of affine schemes** is affine: finitely many affine schemes are
jointly surjective over it. -/
theorem IsDisjointAtlas.exists_isStronglyInitial_of_isJointlySurjective {κ : Type (u + 1)}
    [Finite κ] (h : IsDisjointAtlas Y y) (hY : IsDerivedStack Y.obj) {v : κ → AffineOver Y.obj}
    (hv : IsJointlySurjective (animatedAlgebras.piZero k) Y.proj v) :
    ∃ x : AffineOver Y.obj, IsStronglyInitial x := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations Y.property
  choose P hP hy using id h.1.1
  have hmem := fun i => mem_iff_nonempty_edge (hP i) (hy i).choose_spec
  -- finitely many parts meet each of the affine schemes
  have hfin : ∀ j, ∃ t : Finset ι, ∀ (z : AffineOver Y.obj), Edge (v j) z →
      IsField (pointRing (animatedAlgebras.piZero k) Y.proj z) → ∃ i ∈ t, z ∈ P i := fun j => by
    choose W hW using fun i => hP i (v j)
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun i => (W i : Set (PrimeSpectrum
      (pointRing (animatedAlgebras.piZero k) Y.proj (v j))))) (fun i => (W i).isOpen) fun p _ => by
        obtain ⟨z, e, hz, he⟩ := exists_edge_field_point (v j) p
        obtain ⟨i, hi⟩ := h.1.2 z hz
        exact Set.mem_iUnion.2 ⟨i, (hW i z e).1 ((hmem i z).2 hi) (he ▸ rfl)⟩
    refine ⟨t, fun z e hz => ?_⟩
    let := hz.toField
    obtain ⟨i, hi, hp⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ (PrimeSpectrum.comap
      (pointMap (animatedAlgebras.piZero k) Y.proj e).hom.toRingHom ⊥)))
    refine ⟨i, hi, (hW i z e).2 ?_⟩
    rintro _ ⟨q, rfl⟩
    rwa [Subsingleton.elim q ⊥]
  choose t ht using hfin
  have := (Set.finite_iUnion fun j => (t j).finite_toSet).to_subtype
  refine IsDisjointAtlas.exists_isStronglyInitial
    (y := fun i : ↥(⋃ j, (t j : Set ι)) => y i) ⟨⟨fun i => h.1.1 i, fun x hx => ?_⟩,
      fun i j x hi hj => (h.2 i j x hi hj).imp_left Subtype.ext⟩ hY
  let := hx.toField
  obtain ⟨j, z, e, d, p, -⟩ := hv x ⊥
  obtain ⟨w, g, hw, -⟩ := exists_edge_field_point z p
  obtain ⟨c, -⟩ := InfinityCat.exists_compStruct d g
  obtain ⟨i, hi, hwi⟩ := ht j w c hw
  obtain ⟨i', hi'⟩ := h.1.2 x hx
  obtain rfl := (h.2 i i' w ((hmem i w).1 hwi) ((hmem i' w).1 ((hP i').mem_of_edge g
    ((hP i').mem_of_edge e ((hmem i' x).2 hi'))))).resolve_right
      (not_subsingleton_iff_nontrivial.2 hw.nontrivial)
  exact ⟨⟨i, Set.mem_iUnion.2 ⟨j, hi⟩⟩, hi'⟩

end ComplementaryLemmas.DerivedArtin
