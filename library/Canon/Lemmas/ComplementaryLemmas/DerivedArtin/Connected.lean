import Canon.Lemmas.ComplementaryLemmas.DerivedArtin.DisjointDiagonal
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.DiscretePoints
import Canon.Lemmas.FurtherNotions.DerivedSchemes.PuncturedPlane

/-!
# Irreducible disjoint unions

A disjoint union of affine schemes that is covered by irreducible affine schemes with a common point
is affine.  So the plane without its origin is no disjoint union of affine schemes.

## Main results

* `ComplementaryLemmas.DerivedArtin.IsDisjointAtlas.exists_isStronglyInitial_of_connected`
* `ComplementaryLemmas.DerivedArtin.not_isArtin_zero_puncturedPlane`
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
open ComplementaryLemmas.DerivedScheme

namespace ComplementaryLemmas.DerivedArtin

variable {k : Type u} [CommRing k] {Y : Prestack k} {ι : Type u} {y : ι → AffineOver Y.obj}

/-- **A disjoint union of affine schemes is affine** if it is covered by affine schemes of domains
that have a point in common. -/
theorem IsDisjointAtlas.exists_isStronglyInitial_of_connected (h : IsDisjointAtlas Y y) {T : Type*}
    {w : T → AffineOver Y.obj}
    (hw : ∀ t, IsDomain (pointRing (animatedAlgebras.piZero k) Y.proj (w t))) {c : AffineOver Y.obj}
    (hc : IsField (pointRing (animatedAlgebras.piZero k) Y.proj c))
    (hwc : ∀ t, Nonempty (Edge (w t) c))
    (hcov : ∀ x, IsField (pointRing (animatedAlgebras.piZero k) Y.proj x) →
      ∃ t x', Nontrivial (pointRing (animatedAlgebras.piZero k) Y.proj x') ∧
        Nonempty (Edge (w t) x') ∧ Nonempty (Edge x x')) : ∃ i, IsStronglyInitial (y i) := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations Y.property
  obtain ⟨i, hi⟩ := h.1.2 c hc
  -- the part of the common point contains all points with values in fields
  have hfield (x : AffineOver Y.obj)
      (hx : IsField (pointRing (animatedAlgebras.piZero k) Y.proj x)) :
      Nonempty (Edge (y i) x) := by
    obtain ⟨t, x', hx', ⟨e⟩, ⟨d⟩⟩ := hcov x hx
    obtain ⟨j, hj⟩ := h.1.2 x hx
    obtain ⟨a, -, ha⟩ := h.exists_isUnit_iff i (w t)
    obtain ⟨b, -, hb⟩ := h.exists_isUnit_iff j (w t)
    have := hw t
    have := hc.nontrivial
    obtain ⟨e'⟩ := hwc t
    obtain ⟨z, f, hz, hf⟩ := Prestack.exists_edge_field_point (w t) ⊥
    let := hz.toField
    have hinj (r : pointRing (animatedAlgebras.piZero k) Y.proj (w t)) (hr : r ≠ 0) :
        IsUnit ((pointMap (animatedAlgebras.piZero k) Y.proj f).hom r) := by
      refine isUnit_iff_ne_zero.2 fun h₀ => hr ?_
      have h₁ := hf.subset ⟨⊥, rfl⟩
      have h₂ : r ∈ (PrimeSpectrum.comap (pointMap (animatedAlgebras.piZero k) Y.proj
        f).hom.toRingHom ⊥).asIdeal := h₀
      rw [h₁] at h₂
      exact h₂
    have ha₀ : a ≠ 0 := by
      rintro rfl
      exact ((ha c e').1 hi).ne_zero (map_zero _)
    have hb₀ : b ≠ 0 := by
      rintro rfl
      exact ((hb x' e).1 (hj.elim fun g =>
        ⟨(InfinityCat.exists_compStruct g d).choose⟩)).ne_zero (map_zero _)
    obtain rfl | hs := h.2 i j z ((ha z f).2 (hinj a ha₀)) ((hb z f).2 (hinj b hb₀))
    · exact hj
    · exact absurd hs (not_subsingleton _)
  have hall (x : AffineOver Y.obj) : Nonempty (Edge (y i) x) := by
    obtain ⟨a, -, ha⟩ := h.exists_isUnit_iff i x
    refine (ha x (Edge.id x)).2 (IsUnit.map _ ?_)
    by_contra hu
    obtain ⟨m, hm, ham⟩ := exists_max_ideal_of_mem_nonunits hu
    obtain ⟨z, f, hz, hf⟩ := Prestack.exists_edge_field_point x ⟨m, hm.isPrime⟩
    let := hz.toField
    have h₁ := hf.subset ⟨⊥, rfl⟩
    have h₂ : a ∈ (PrimeSpectrum.comap (pointMap (animatedAlgebras.piZero k) Y.proj
      f).hom.toRingHom ⊥).asIdeal := by
      rw [h₁]
      exact ham
    exact ((ha z f).1 (hfield z hz)).ne_zero h₂
  obtain ⟨P, hP, hmem, hinit⟩ := h.1.1 i
  refine ⟨i, fun n σ hσ => ?_⟩
  obtain ⟨τ, hτ⟩ := hinit n (Subcomplex.lift σ (range_le_fullSubcomplex _ fun x =>
    hP.mem_of_edge (hall _).some ((vertex_mem_fullSubcomplex_iff _).1 hmem))) (Subtype.ext hσ)
  exact ⟨τ ≫ Subcomplex.ι _, by rw [reassoc_of% hτ, Subcomplex.lift_ι]⟩

/-- **The open subscheme where two coprime elements do not both vanish** is no disjoint union of
affine schemes. -/
theorem not_isArtin_zero_openLocus [IsDomain k] {x y : k} (hx : Prime x) (hxy : ¬ x ∣ y)
    (h : ∀ a b : k, a * x + b * y ≠ 1) :
    ¬ IsArtin 0 (FurtherNotions.openLocus (FurtherNotions.nonvanishing x y)) := by
  rintro ⟨-, ι, v, hv⟩
  have hy : y ≠ 0 := fun h => hxy (h ▸ dvd_zero x)
  let f : Bool → k := fun t => cond t x y
  have hf : ∀ t, f t ≠ 0 := Bool.forall_bool.2 ⟨hy, hx.ne_zero⟩
  have hU : ∀ t, PrimeSpectrum.basicOpen (f t) ≤ FurtherNotions.nonvanishing x y :=
    Bool.forall_bool.2 ⟨le_sup_right, le_sup_left⟩
  let R (t : Bool) := CommAlgCat.of k (Localization.Away (f t))
  have hR (t) :
      Set.range (PrimeSpectrum.comap (algebraMap k (R t))) ⊆ FurtherNotions.nonvanishing x y :=
    (FurtherNotions.range_comap_algebraMap_subset_basicOpen_iff.2
      (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (f t)) (f t))).trans (hU t)
  let edge (t) {S : CommAlgCat.{u} k}
      (hS : Set.range (PrimeSpectrum.comap (algebraMap k S)) ⊆ FurtherNotions.nonvanishing x y)
      (hu : IsUnit (algebraMap k S (f t))) :
      Edge (FurtherNotions.openPoint (hR t)) (FurtherNotions.openPoint hS) :=
    FurtherNotions.openPointEdge _ _ (CommAlgCat.ofHom (IsLocalization.Away.liftAlgHom
      (S := Localization.Away (f t)) (f t) (f := Algebra.ofId k S) hu))
  let K := CommAlgCat.of k (FractionRing k)
  have hu (t) : IsUnit (algebraMap k K (f t)) := isUnit_iff_ne_zero.2 fun h₀ =>
    hf t (IsFractionRing.injective k (FractionRing k) (h₀.trans (map_zero _).symm))
  have hK : Set.range (PrimeSpectrum.comap (algebraMap k K)) ⊆ FurtherNotions.nonvanishing x y :=
    (FurtherNotions.range_comap_algebraMap_subset_basicOpen_iff.2 (hu true)).trans (hU true)
  suffices ∃ i, IsStronglyInitial (v i) from
    this.elim fun i => FurtherNotions.not_isStronglyInitial_openLocus hx hxy h _
  refine hv.exists_isStronglyInitial_of_connected (w := fun t => FurtherNotions.openPoint (hR t))
    (c := FurtherNotions.openPoint hK) (fun t => ?_) ?_ (fun t => ⟨edge t hK (hu t)⟩) fun z hz => ?_
  · have : IsDomain (R t) := IsLocalization.isDomain_localization
      (powers_le_nonZeroDivisors_of_noZeroDivisors (hf t))
    exact (CommAlgCat.algEquivOfIso (FurtherNotions.openPointRing (hR t))).toMulEquiv.isDomain _
  · exact (CommAlgCat.algEquivOfIso (FurtherNotions.openPointRing hK)).toMulEquiv.isField
      (Field.toIsField (FractionRing k))
  · let Y := FurtherNotions.openLocus (FurtherNotions.nonvanishing x y)
    let S := pointRing (animatedAlgebras.piZero k) Y.proj z
    have hS : Set.range (PrimeSpectrum.comap (algebraMap k S)) ⊆ FurtherNotions.nonvanishing x y :=
      (vertex_mem_fullSubcomplex_iff _).1 z.2
    obtain ⟨z', hz', e, -⟩ := exists_edge_discretePoint Y.property z (𝟙 S)
    obtain rfl : z' = FurtherNotions.openPoint hS := Subtype.ext hz'
    have hn : Nontrivial (pointRing (animatedAlgebras.piZero k) Y.proj (FurtherNotions.openPoint hS)) :=
      have := hz.nontrivial
      (CommAlgCat.algEquivOfIso (FurtherNotions.openPointRing hS)).toEquiv.nontrivial
    obtain ⟨t, ht⟩ : ∃ t, IsUnit (algebraMap k S (f t)) := by
      let := hz.toField
      rcases hS ⟨⊥, rfl⟩ with h | h
      · exact ⟨true, isUnit_iff_ne_zero.2 h⟩
      · exact ⟨false, isUnit_iff_ne_zero.2 h⟩
    exact ⟨t, _, hn, ⟨edge t hS ht⟩, ⟨e⟩⟩

/-- **The plane without its origin** is no disjoint union of affine schemes. -/
theorem not_isArtin_zero_puncturedPlane (K : Type u) [CommRing K] [IsDomain K] :
    ¬ IsArtin 0 (FurtherNotions.puncturedPlane K) :=
  not_isArtin_zero_openLocus MvPolynomial.X_prime (by simp)
    fun a b h => by simpa using congrArg MvPolynomial.constantCoeff h

end ComplementaryLemmas.DerivedArtin
