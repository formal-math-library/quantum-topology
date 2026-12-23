/-
Tests for the Vassiliev filtration.
-/
import Canon.Knot.VassilievFiltration
import Canon.Knot.FiniteType.Sanity
import Canon.Lemmas.Knot.VassilievFiltration

/-!
# Tests for the Vassiliev filtration

The chain `RK = F_0 ⊇ F_1 ⊇ ⋯`, the linear maps that vanish on `F_{d + 1}` (the Vassiliev
invariants of order at most `d`), and examples: for links with two components in `ℝ³` the chain
decreases strictly, the Hopf link minus the trivial link lies in `F_1` and not in `F_2`; for
knots in `ℝ³` the term `F_1` consists of the elements whose coefficients add up to zero, and
the trefoil minus the trivial knot does not lie in `F_3`; in `ℝ³` the terms are spanned by the
sums of the source, positive crossing minus negative crossing; the terms of the 3-sphere are the
images of those of `ℝ³`.
-/

namespace Knot

namespace VassilievFiltration

namespace Sanity

open scoped Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {R : Type*} [CommRing R] {n : ℕ}

section General

/-! ### The chain -/

/-- The term `F_0` is the whole free module, `RK = F_0(RK)`: a link is a singular link without
double points. -/
theorem vassilievFiltration_zero [BoundarylessManifold I M] : vassilievFiltration R I M n 0 = ⊤ :=
  Knot.vassilievFiltration_zero

/-- The terms decrease, `F_{d + 1} ⊆ F_d`: a singular link with `d + 1` double points is the
difference of the two singular links with `d` double points in which its first double point is
resolved. -/
theorem vassilievFiltration_succ_le [BoundarylessManifold I M] (d : ℕ) :
    vassilievFiltration R I M n (d + 1) ≤ vassilievFiltration R I M n d :=
  Knot.vassilievFiltration_succ_le d

/-- The terms form a descending chain `F_0 ⊇ F_1 ⊇ F_2 ⊇ ⋯` of submodules. -/
theorem vassilievFiltration_antitone [BoundarylessManifold I M] : Antitone (vassilievFiltration R I M n) :=
  Knot.vassilievFiltration_antitone

/-- A singular link with one double point gives the difference of its two resolutions: for a
complete resolution `T` of it, the class of the link named true minus the class of the link
named false lies in `F_1`. -/
theorem single_sub_single_mem_one (K : MarkedSingularLink I M n 1) {T : (Fin 1 → Bool) → Link I M n}
    (hT : K.IsUnsignedResolution T) :
    Finsupp.single (Quot.mk _ (T fun _ => true)) (1 : R) -
      Finsupp.single (Quot.mk _ (T fun _ => false)) 1 ∈ vassilievFiltration R I M n 1 :=
  single_sub_single_mem_vassilievFiltration_one K hT

/-- Isotopic links give the same basis element, so `F_d` does not depend on the links chosen in
the isotopy classes: the element of a complete resolution `T` of a singular link with `d` double
points lies in `F_d` also when it is written with links `T'` isotopic to those of `T`. -/
theorem sum_single_mem_of_isotopicB {d : ℕ} (K : MarkedSingularLink I M n d)
    {T T' : (Fin d → Bool) → Link I M n} (hT : K.IsUnsignedResolution T)
    (h : ∀ ε, (T ε).IsotopicB (T' ε)) :
    ∑ ε : Fin d → Bool, (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card •
      Finsupp.single (Quot.mk (Link.IsotopicB (I := I) (M := M) (n := n)) (T' ε)) (1 : R) ∈
        vassilievFiltration R I M n d := by
  have h1 := sum_single_mem_vassilievFiltration (R := R) K hT
  have e : ∀ ε, Quot.mk (Link.IsotopicB (I := I) (M := M) (n := n)) (T' ε) = Quot.mk _ (T ε) :=
    fun ε => (Quot.sound (h ε)).symm
  simpa only [e] using h1

end General

section Invariants

/-! ### Vassiliev invariants -/

/-- A linear map on the free module vanishes on `F_{d + 1}` exactly when its values on the
classes of the links form a Vassiliev invariant of order at most `d`
(`Knot.Link.IsVassilievOfOrderLE`). -/
theorem vassilievFiltration_succ_le_ker_iff [BoundarylessManifold I M] {A : Type*} [AddCommGroup A] [Module R A] (d : ℕ)
    (φ : (Quot (Link.IsotopicB (I := I) (M := M) (n := n)) →₀ R) →ₗ[R] A) :
    vassilievFiltration R I M n (d + 1) ≤ LinearMap.ker φ ↔
      Link.IsVassilievOfOrderLE d fun L => φ (Finsupp.single (Quot.mk _ L) 1) :=
  Knot.vassilievFiltration_succ_le_ker_iff d φ

/-- The Vassiliev invariants of order at most `d` with values in an `R`-module `A` are the
restrictions to the links of the linear maps on the free module that vanish on `F_{d + 1}`. -/
theorem isVassilievOfOrderLE_iff_exists_linearMap [BoundarylessManifold I M] {A : Type*} [AddCommGroup A] [Module R A]
    (d : ℕ) (v : Link I M n → A) :
    Link.IsVassilievOfOrderLE d v ↔
      ∃ φ : (Quot (Link.IsotopicB (I := I) (M := M) (n := n)) →₀ R) →ₗ[R] A,
        (∀ L, φ (Finsupp.single (Quot.mk _ L) 1) = v L) ∧
          vassilievFiltration R I M n (d + 1) ≤ LinearMap.ker φ := by
  constructor
  · exact fun hv => hv.exists_linearMap R
  · rintro ⟨φ, hφ, hker⟩
    have h := (Knot.vassilievFiltration_succ_le_ker_iff d φ).1 hker
    simpa only [hφ] using h

/-- The coefficients of an element of `F_{d + 1}` add up to zero: the constant `1` is a
Vassiliev invariant of order `0`. -/
theorem vassilievFiltration_succ_le_ker_linearCombination (d : ℕ) :
    vassilievFiltration R I M n (d + 1) ≤ LinearMap.ker (Finsupp.linearCombination R
      fun _ : Quot (Link.IsotopicB (I := I) (M := M) (n := n)) => (1 : R)) := by
  refine Knot.vassilievFiltration_succ_le_ker d _ ?_
  simpa using Link.isVassilievOfOrderLE_const (I := I) (M := M) (n := n) d (1 : R)

/-- For a ring with `0 ≠ 1` the class of a link does not lie in `F_{d + 1}`; in particular
`F_1` is smaller than `F_0` as soon as `M` contains a link with `n` components. -/
theorem single_notMem_vassilievFiltration_succ [Nontrivial R] (L : Link I M n) (d : ℕ) :
    Finsupp.single (Quot.mk (Link.IsotopicB (I := I) (M := M) (n := n)) L) (1 : R) ∉
      vassilievFiltration R I M n (d + 1) :=
  Knot.single_notMem_vassilievFiltration_succ L d

end Invariants

section TwoComponents

/-! ### Links with two components in `ℝ³` -/

/-- The class of the trivial link with two components lies in `F_0`. -/
theorem single_unlink_mem_zero :
    Finsupp.single (Quot.mk _ (unlink 2)) (1 : ℤ) ∈
      vassilievFiltration ℤ (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2 0 := by
  rw [Knot.vassilievFiltration_zero]
  exact Submodule.mem_top

/-- The coefficients of an element of `F_1` of the links with two components in `ℝ³` add up to
zero. -/
theorem vassilievFiltration_one_le_ker_linearCombination :
    vassilievFiltration ℤ (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2 1 ≤
      LinearMap.ker (Finsupp.linearCombination ℤ fun _ : Quot (Link.IsotopicB (I := 𝓡 3)
        (M := EuclideanSpace ℝ (Fin 3)) (n := 2)) => (1 : ℤ)) :=
  vassilievFiltration_succ_le_ker_linearCombination 0

/-- The Hopf link minus the trivial link with two components lies in `F_1`: the two circles
that meet in one point are a singular link with one double point, whose two resolutions are
the Hopf link and a trivial link. -/
theorem single_hopfLink_sub_single_unlink_mem_one :
    Finsupp.single (Quot.mk _ hopfLink) (1 : ℤ) - Finsupp.single (Quot.mk _ (unlink 2)) 1 ∈
      vassilievFiltration ℤ (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2 1 := by
  have h := single_sub_single_mem_one (R := ℤ) MarkedSingularLink.Sanity.crossing
    MarkedSingularLink.Sanity.isUnsignedResolution_crossing
  rw [MarkedSingularLink.Sanity.crossingResolution_false,
    Quot.sound MarkedSingularLink.Sanity.isotopic_crossingResolution_true] at h
  have h2 := Submodule.neg_mem _ h
  rwa [neg_sub] at h2

/-- The Hopf link minus the trivial link with two components does not lie in `F_2`: the linking
number, a Vassiliev invariant of order at most `1`, has the values `-1` and `0` on them. -/
theorem single_hopfLink_sub_single_unlink_notMem_two :
    Finsupp.single (Quot.mk _ hopfLink) (1 : ℤ) - Finsupp.single (Quot.mk _ (unlink 2)) 1 ∉
      vassilievFiltration ℤ (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2 2 :=
  single_hopfLink_sub_single_unlink_notMem_vassilievFiltration_two

/-- For links with two components in `ℝ³` and real coefficients the chain decreases strictly,
`F_0 ⊋ F_1 ⊋ F_2 ⊋ ⋯`: a polynomial of degree `d` in the linking number vanishes on `F_{d + 1}`
and not on `F_d`. -/
theorem vassilievFiltration_strictAnti :
    StrictAnti (vassilievFiltration ℝ (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2) :=
  Knot.vassilievFiltration_strictAnti

end TwoComponents

section Knots

/-! ### Knots in `ℝ³` -/

/-- For knots in `ℝ³` the class of every knot differs from the class of the trivial knot by an
element of `F_1`: every knot is unknotted by crossing changes. -/
theorem single_sub_single_unknot_mem_one (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    Finsupp.single (Quot.mk _ K) (1 : R) - Finsupp.single (Quot.mk _ unknot) 1 ∈
      vassilievFiltration R (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 1 :=
  single_sub_single_unknot_mem_vassilievFiltration_one K

/-- For knots in `ℝ³` the term `F_1` consists of the elements whose coefficients add up to
zero. -/
theorem vassilievFiltration_one_eq_ker :
    vassilievFiltration R (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 1 =
      LinearMap.ker (Finsupp.linearCombination R fun _ : Quot (Link.IsotopicB
        (I := 𝓡 3) (M := EuclideanSpace ℝ (Fin 3)) (n := 1)) => (1 : R)) :=
  Knot.vassilievFiltration_one_eq_ker

open Polynomial in
/-- The left-handed trefoil minus the trivial knot, the figure-eight knot minus the trivial
knot, and the left-handed trefoil minus the figure-eight knot do not lie in `F_3`: the
coefficient of `z ^ 2` of the Conway polynomial, a Vassiliev invariant of order at most `2`, has
the values `0`, `1` and `-1` on the trivial knot, the left-handed trefoil and the figure-eight
knot. -/
theorem single_sub_single_notMem_three :
    Finsupp.single (Quot.mk _ leftTrefoil) (1 : ℤ) - Finsupp.single (Quot.mk _ unknot) 1 ∉
        vassilievFiltration ℤ (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 3 ∧
      Finsupp.single (Quot.mk _ figureEight) (1 : ℤ) - Finsupp.single (Quot.mk _ unknot) 1 ∉
        vassilievFiltration ℤ (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 3 ∧
      Finsupp.single (Quot.mk _ leftTrefoil) (1 : ℤ) - Finsupp.single (Quot.mk _ figureEight) 1 ∉
        vassilievFiltration ℤ (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 3 := by
  obtain ⟨C, -, hv, hU, hL, hF⟩ := Link.Sanity.exists_isVassilievOfOrderLE_conway
  obtain ⟨φ, hφ, hker⟩ := (hv 2).exists_linearMap ℤ
  have h0 : φ (Finsupp.single (Quot.mk _ unknot) 1) = 0 := by
    rw [hφ, hU]
    simp [coeff_one]
  have h1 : φ (Finsupp.single (Quot.mk _ leftTrefoil) 1) = 1 := by
    rw [hφ, hL]
    simp [coeff_one, coeff_X_pow]
  have h2 : φ (Finsupp.single (Quot.mk _ figureEight) 1) = -1 := by
    rw [hφ, hF]
    simp [coeff_one, coeff_X_pow]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h3 := hker h
    rw [LinearMap.mem_ker, map_sub, h1, h0] at h3
    omega
  · have h3 := hker h
    rw [LinearMap.mem_ker, map_sub, h2, h0] at h3
    omega
  · have h3 := hker h
    rw [LinearMap.mem_ker, map_sub, h1, h2] at h3
    omega

end Knots

section Signed

/-! ### Positive crossing minus negative crossing -/

/-- In `ℝ³` the term `F_d` is spanned by the sums of the source: for a positive unfolding `F` of
a singular link with `d` double points (`Knot.Link.Sanity.IsPositiveUnfolding`), the link at the
corner `ε` has a positive crossing where `ε j` is true and a negative one where it is false, and
the alternating sum is the singular link with every double point replaced by its positive
resolution minus its negative one. -/
theorem vassilievFiltration_eq_span_isPositiveUnfolding (d : ℕ) :
    vassilievFiltration R (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n d =
      Submodule.span R {x | ∃ (K : MarkedSingularLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n d)
        (F : (Fin d → ℝ) → Fin n → ℝ → EuclideanSpace ℝ (Fin 3))
        (T : (Fin d → Bool) → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n),
        Link.Sanity.IsPositiveUnfolding K F ∧
          (∀ ε i t, T ε i t = F (fun j => if ε j then 1 else -1) i t) ∧
          x = ∑ ε : Fin d → Bool, (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card •
            Finsupp.single (Quot.mk _ (T ε)) (1 : R)} := by
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro x ⟨K, T, hT, rfl⟩
    obtain ⟨σ, F, hF, hTF, hsum⟩ := Link.Sanity.exists_xor_isPositiveUnfolding K T hT
      (fun L => Finsupp.single (Quot.mk (Link.IsotopicB (I := 𝓡 3)
        (M := EuclideanSpace ℝ (Fin 3)) (n := n)) L) (1 : R))
    have h2 : (∑ ε : Fin d → Bool, (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card •
        Finsupp.single (Quot.mk (Link.IsotopicB (I := 𝓡 3)
          (M := EuclideanSpace ℝ (Fin 3)) (n := n)) (T ε)) (1 : R)) =
        (-1 : ℤ) ^ (Finset.univ.filter fun j => σ j = true).card •
          ∑ ε : Fin d → Bool, (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card •
            Finsupp.single (Quot.mk (Link.IsotopicB (I := 𝓡 3)
              (M := EuclideanSpace ℝ (Fin 3)) (n := n)) (T fun j => xor (σ j) (ε j))) (1 : R) := by
      rw [hsum, smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]
    rw [SetLike.mem_coe, h2]
    exact Submodule.smul_of_tower_mem _ _
      (Submodule.subset_span ⟨K, F, fun ε => T fun j => xor (σ j) (ε j), hF, hTF, rfl⟩)
  · refine Submodule.span_le.2 ?_
    rintro x ⟨K, F, T, hF, hT, rfl⟩
    exact sum_single_mem_vassilievFiltration K ⟨F, hF.1, hT⟩

end Signed

section Sphere

/-! ### The 3-sphere -/

/-- The setting of the source.  The terms of the Vassiliev filtration of the 3-sphere, the unit
sphere of `ℝ⁴`, are the images of the terms of `ℝ³` under the linear map that takes the class of
a link of `ℝ³` to the class of its image under the inverse stereographic projection; so they
are spanned by the images of the sums of `ℝ³`, positive crossing minus negative crossing. -/
theorem vassilievFiltration_sphere_eq_map (d : ℕ) :
    vassilievFiltration R (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n d =
      (vassilievFiltration R (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n d).map
        (Finsupp.lmapDomain R R (Quot.map Link.toSphere fun _ _ h => h.toSphere)) :=
  Knot.vassilievFiltration_sphere_eq_map R n d

/-- The free modules on the isotopy classes of links of `ℝ³` and of the 3-sphere are identified
by the linear isomorphism that takes the class of a link of `ℝ³` to the class of its image under
the inverse stereographic projection, and this isomorphism takes every term `F_d` of `ℝ³` onto
the term `F_d` of the 3-sphere. -/
theorem exists_linearEquiv_sphere :
    ∃ e : (Quot (Link.IsotopicB (I := 𝓡 3) (M := EuclideanSpace ℝ (Fin 3)) (n := n)) →₀ R) ≃ₗ[R]
        (Quot (Link.IsotopicB (I := 𝓡 3) (M := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
          (n := n)) →₀ R),
      (∀ L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n,
        e (Finsupp.single (Quot.mk _ L) 1) = Finsupp.single (Quot.mk _ L.toSphere) 1) ∧
      ∀ d, (vassilievFiltration R (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n d).map
          (e : (Quot (Link.IsotopicB (I := 𝓡 3) (M := EuclideanSpace ℝ (Fin 3)) (n := n)) →₀ R)
            →ₗ[R] _) =
        vassilievFiltration R (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n d :=
  exists_linearEquiv_vassilievFiltration_sphere R n

/-- In the 3-sphere, for links with two components and real coefficients, the chain decreases
strictly, as in `ℝ³`. -/
theorem vassilievFiltration_sphere_strictAnti :
    StrictAnti
      (vassilievFiltration ℝ (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2) := by
  obtain ⟨e, -, he⟩ := exists_linearEquiv_vassilievFiltration_sphere ℝ 2
  intro d d' h
  rw [← he d, ← he d']
  exact Submodule.map_strictMono_of_injective e.injective (Knot.vassilievFiltration_strictAnti h)

/-- In the 3-sphere the class of a knot does not lie in `F_1`, and there are knots in the
3-sphere: the chain starts with a strict inclusion there. -/
theorem vassilievFiltration_sphere_one_lt_zero :
    vassilievFiltration ℤ (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 1 <
      vassilievFiltration ℤ (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 0 := by
  refine lt_of_le_of_ne (Knot.vassilievFiltration_succ_le 0) fun h => ?_
  refine Knot.single_notMem_vassilievFiltration_succ (R := ℤ) unknot.toSphere 0 ?_
  rw [h, Knot.vassilievFiltration_zero]
  exact Submodule.mem_top

end Sphere

end Sanity

end VassilievFiltration

end Knot
