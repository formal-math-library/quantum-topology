/-
Tests for the Vassiliev–Goussarov skein modules.
-/
import Canon.Knot.VassilievSkeinModule
import Canon.Knot.FiniteType.Sanity
import Canon.Lemmas.Knot.VassilievFiltration
import Canon.Lemmas.Vassiliev.Universal

/-!
# Tests for the Vassiliev–Goussarov skein modules

The class of a link in `W_k(M; R)`, the relations among the classes, the universal property
(the linear maps out of `W_k(M; R)` are the Vassiliev invariants of order at most `k`), the
tower of projections `W_{k + 1} → W_k`, and examples in `ℝ³`: for knots `W_0` is free of rank
one, and the classes of the trivial knot, of the trefoil and of the figure-eight knot are
different in `W_2`; for links with two components the Hopf link and the trivial link have the
same class in `W_0` and different classes in `W_1`, and no projection of the tower is
injective; the skein modules of the 3-sphere are those of `ℝ³`.
-/

namespace Knot

namespace VassilievGoussarovSkeinModule

namespace Sanity

open scoped Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {R : Type*} [CommRing R] {n k : ℕ}

section General

/-! ### The quotient map and the classes of links -/

/-- Every element of `W_k(M; R)` is the class of a formal linear combination of links. -/
theorem mk_surjective : Function.Surjective (mk : (Quot (Link.IsotopicB (I := I) (M := M)
    (n := n)) →₀ R) →ₗ[R] VassilievGoussarovSkeinModule R I M n k) :=
  Submodule.mkQ_surjective _

/-- The class of a formal linear combination of links vanishes in `W_k(M; R)` exactly when it
lies in the term `C_{k + 1}` of the filtration. -/
theorem mk_eq_zero_iff (x : Quot (Link.IsotopicB (I := I) (M := M) (n := n)) →₀ R) :
    (mk x : VassilievGoussarovSkeinModule R I M n k) = 0 ↔
      x ∈ vassilievFiltration R I M n (k + 1) :=
  Submodule.Quotient.mk_eq_zero _

/-- The class in `W_k(M; R)` of a link in `M`. -/
noncomputable def cls (R : Type*) [CommRing R] (k : ℕ) (L : Link I M n) :
    VassilievGoussarovSkeinModule R I M n k :=
  mk (Finsupp.single (Quot.mk _ L) 1)

/-- Isotopic links have the same class. -/
theorem cls_eq_of_isotopicB {L L' : Link I M n} (h : L.IsotopicB L') :
    cls R k L = cls R k L' := by
  unfold cls
  rw [Quot.sound h]

/-- The classes of the links span the skein module. -/
theorem span_range_cls :
    Submodule.span R (Set.range (cls (I := I) (M := M) (n := n) R k)) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  obtain ⟨f, rfl⟩ := mk_surjective x
  induction f using Finsupp.induction_linear with
  | zero =>
    rw [map_zero]
    exact Submodule.zero_mem _
  | add f g hf hg =>
    rw [map_add]
    exact Submodule.add_mem _ hf hg
  | single q r =>
    obtain ⟨L, rfl⟩ := Quot.exists_rep q
    have e : (mk (Finsupp.single (Quot.mk _ L) r) : VassilievGoussarovSkeinModule R I M n k) =
        r • cls R k L := by
      unfold cls
      rw [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨L, rfl⟩)

/-- The defining relations: for a singular link with `k + 1` double points and a complete
resolution `T` of it, the alternating sum of the classes of the `2 ^ (k + 1)` links `T ε`
vanishes in `W_k(M; R)`. -/
theorem sum_cls_eq_zero (K : MarkedSingularLink I M n (k + 1))
    {T : (Fin (k + 1) → Bool) → Link I M n}
    (hT : K.IsUnsignedResolution T) :
    ∑ ε : Fin (k + 1) → Bool,
      (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card • cls R k (T ε) = 0 := by
  have h := (mk_eq_zero_iff (R := R) (k := k) _).2 (sum_single_mem_vassilievFiltration K hT)
  rw [map_sum] at h
  unfold cls
  simpa only [map_zsmul] using h

/-- The class map is a Vassiliev invariant of order at most `k` with values in `W_k(M; R)`. -/
theorem isVassilievOfOrderLE_cls [BoundarylessManifold I M] :
    Link.IsVassilievOfOrderLE k (cls (I := I) (M := M) (n := n) R k) :=
  (vassilievFiltration_succ_le_ker_iff k mk).1 fun _ hx =>
    LinearMap.mem_ker.2 ((mk_eq_zero_iff _).2 hx)

/-- **The universal property.**  Let `A` be an `R`-module.  A function `v` of links in `M` with
values in `A` is a Vassiliev invariant of order at most `k` exactly when it factors through the
class map by an `R`-linear map `W_k(M; R) → A`. -/
theorem isVassilievOfOrderLE_iff_exists_linearMap [BoundarylessManifold I M] {A : Type*} [AddCommGroup A] [Module R A]
    (v : Link I M n → A) :
    Link.IsVassilievOfOrderLE k v ↔
      ∃ φ : VassilievGoussarovSkeinModule R I M n k →ₗ[R] A, ∀ L, φ (cls R k L) = v L := by
  constructor
  · intro hv
    obtain ⟨ψ, hψ, hker⟩ := hv.exists_linearMap R
    exact ⟨Submodule.liftQ _ ψ hker, fun L => hψ L⟩
  · rintro ⟨φ, hφ⟩
    have hc := isVassilievOfOrderLE_cls (I := I) (M := M) (R := R) (n := n) (k := k)
    refine ⟨fun L L' h => by rw [← hφ, ← hφ, hc.1 L L' h], fun m K T hm hT => ?_⟩
    have h0 := congrArg φ (hc.2 m K T hm hT)
    rw [map_sum, map_zero] at h0
    simpa only [map_zsmul, hφ] using h0

/-- A linear map out of the skein module is determined by its values on the classes of links,
so the linear map of the universal property is unique. -/
theorem linearMap_ext {A : Type*} [AddCommGroup A] [Module R A]
    {φ φ' : VassilievGoussarovSkeinModule R I M n k →ₗ[R] A}
    (h : ∀ L : Link I M n, φ (cls R k L) = φ' (cls R k L)) : φ = φ' := by
  refine LinearMap.ext_on_range span_range_cls ?_
  intro L
  exact h L

/-- Vassiliev invariants of order at most `k` tell classes in `W_k(M; R)` apart. -/
theorem cls_ne_of_isVassilievOfOrderLE {A : Type*} [AddCommGroup A] [Module R A]
    {v : Link I M n → A} (hv : Link.IsVassilievOfOrderLE k v) {L L' : Link I M n}
    (h : v L ≠ v L') : cls R k L ≠ cls R k L' := by
  obtain ⟨ψ, hψ, hker⟩ := hv.exists_linearMap R
  obtain ⟨φ, hφ⟩ : ∃ φ : VassilievGoussarovSkeinModule R I M n k →ₗ[R] A,
      ∀ L, φ (cls R k L) = v L := ⟨Submodule.liftQ _ ψ hker, fun L => hψ L⟩
  intro h1
  exact h (by rw [← hφ, ← hφ, h1])

/-- The two resolutions of a double point have the same class in `W_0(M; R)`: for a singular
link with one double point and a complete resolution `T` of it, the links `T true` and
`T false`, which differ by a crossing change, have the same class. -/
theorem cls_true_eq_cls_false {K : MarkedSingularLink I M n 1} {T : (Fin 1 → Bool) → Link I M n}
    (hT : K.IsUnsignedResolution T) :
    cls R 0 (T fun _ => true) = cls R 0 (T fun _ => false) := by
  have h := (mk_eq_zero_iff (R := R) (k := 0) _).2
    (single_sub_single_mem_vassilievFiltration_one K hT)
  rw [map_sub, sub_eq_zero] at h
  exact h

/-- For a ring with `0 ≠ 1` the class of a link in `W_k(M; R)` is not zero: the constant
function `1` is a Vassiliev invariant of order `0`. -/
theorem cls_ne_zero [Nontrivial R] (L : Link I M n) : cls R k L ≠ 0 := fun h =>
  single_notMem_vassilievFiltration_succ L k ((mk_eq_zero_iff _).1 h)

end General

section Tower

/-! ### The tower -/

/-- The skein modules form a tower: there is a surjective linear map `W_{k + 1} → W_k` that
takes the class of every link to its class. -/
theorem exists_surjective_linearMap_succ [BoundarylessManifold I M] :
    ∃ π : VassilievGoussarovSkeinModule R I M n (k + 1) →ₗ[R]
        VassilievGoussarovSkeinModule R I M n k,
      Function.Surjective π ∧ ∀ L, π (cls R (k + 1) L) = cls R k L :=
  ⟨Submodule.factor (vassilievFiltration_succ_le (k + 1)), Submodule.factor_surjective _,
    fun _ => Submodule.factor_mk _ _⟩

/-- For links with two components in `ℝ³` and real coefficients no projection of the tower is
injective: a linear map `W_{k + 1} → W_k` that takes the class of every link to its class has
a nonzero kernel, so `W_{k + 1}` is larger than `W_k`. -/
theorem not_injective_of_apply_cls
    (π : VassilievGoussarovSkeinModule ℝ (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2 (k + 1) →ₗ[ℝ]
      VassilievGoussarovSkeinModule ℝ (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2 k)
    (hπ : ∀ L, π (cls ℝ (k + 1) L) = cls ℝ k L) : ¬ Function.Injective π := by
  intro hinj
  have e : π ∘ₗ mk = mk := by
    refine Finsupp.lhom_ext fun q r => ?_
    obtain ⟨L, rfl⟩ := Quot.exists_rep q
    have e2 : Finsupp.single (Quot.mk (Link.IsotopicB (I := 𝓡 3)
        (M := EuclideanSpace ℝ (Fin 3)) (n := 2)) L) r =
        r • Finsupp.single (Quot.mk _ L) (1 : ℝ) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [e2, map_smul, map_smul, LinearMap.comp_apply]
    exact congrArg (fun x => r • x) (hπ L)
  obtain ⟨x, hx, hx'⟩ :=
    SetLike.exists_of_lt (vassilievFiltration_strictAnti (Nat.lt_succ_self (k + 1)))
  have h1 : π (mk x) = 0 := by
    rw [← LinearMap.comp_apply, e]
    exact (mk_eq_zero_iff _).2 hx
  rw [← map_zero π] at h1
  exact hx' ((mk_eq_zero_iff _).1 (hinj h1))

end Tower

section TwoComponents

/-! ### Links with two components in `ℝ³` -/

/-- The class of the trivial link with two components in `W_0` is not zero. -/
theorem cls_unlink_ne_zero : cls ℤ 0 (unlink 2) ≠ 0 :=
  cls_ne_zero _

/-- The Hopf link and the trivial link with two components have the same class in `W_0`: they
are the two resolutions of the two circles that meet in one point. -/
theorem cls_hopfLink_eq_cls_unlink : cls ℤ 0 hopfLink = cls ℤ 0 (unlink 2) := by
  have h := cls_true_eq_cls_false (R := ℤ) MarkedSingularLink.Sanity.isUnsignedResolution_crossing
  rw [MarkedSingularLink.Sanity.crossingResolution_false,
    cls_eq_of_isotopicB MarkedSingularLink.Sanity.isotopic_crossingResolution_true] at h
  exact h.symm

/-- The Hopf link and the trivial link with two components have different classes in `W_1`:
the linking number is a Vassiliev invariant of order at most `1`, with the values `-1` and `0`
on them. -/
theorem cls_hopfLink_ne_cls_unlink : cls ℤ 1 hopfLink ≠ cls ℤ 1 (unlink 2) := by
  refine cls_ne_of_isVassilievOfOrderLE
    (Link.isVassilievOfOrderLE_one_linkingNumber (n := 2) 0 1) ?_
  rw [Link.linkingNumber_hopfLink (by decide), Link.linkingNumber_unlink]
  omega

/-- The two resolutions of the circle and the wavy circle that meet in one point have different
classes in `W_1`: their linking numbers are `0` and `-1`. -/
theorem cls_wavyResolution_ne :
    cls ℤ 1 (Vassiliev.wavyResolution 0 fun _ => true) ≠
      cls ℤ 1 (Vassiliev.wavyResolution 0 fun _ => false) := by
  refine cls_ne_of_isVassilievOfOrderLE
    (Link.isVassilievOfOrderLE_one_linkingNumber (n := 2) 0 1) ?_
  rw [Vassiliev.linkingNumber_wavyResolution, Vassiliev.linkingNumber_wavyResolution]
  simp

end TwoComponents

section Knots

/-! ### Knots in `ℝ³` -/

/-- In `W_0` of the knots in `ℝ³` every knot has the class of the trivial knot: every knot is
unknotted by crossing changes. -/
theorem cls_eq_cls_unknot (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    cls R 0 K = cls R 0 unknot := by
  have h := (mk_eq_zero_iff (R := R) (k := 0) _).2
    (single_sub_single_unknot_mem_vassilievFiltration_one K)
  rw [map_sub, sub_eq_zero] at h
  exact h

/-- For knots in `ℝ³` the module `W_0` is free of rank one: there is a linear isomorphism of
`W_0(ℝ³; R)` with `R` that takes the class of every knot to `1`. -/
theorem exists_linearEquiv_zero :
    ∃ e : VassilievGoussarovSkeinModule R (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 0 ≃ₗ[R] R,
      ∀ K, e (cls R 0 K) = 1 := by
  have hs : Function.Surjective (Finsupp.linearCombination R fun _ : Quot (Link.IsotopicB
      (I := 𝓡 3) (M := EuclideanSpace ℝ (Fin 3)) (n := 1)) => (1 : R)) := fun r =>
    ⟨Finsupp.single (Quot.mk _ unknot) r, by simp⟩
  refine ⟨(Submodule.quotEquivOfEq _ _ vassilievFiltration_one_eq_ker).trans
    (LinearMap.quotKerEquivOfSurjective _ hs), fun K => ?_⟩
  show (LinearMap.quotKerEquivOfSurjective _ hs) (Submodule.quotEquivOfEq _ _
    vassilievFiltration_one_eq_ker (Submodule.Quotient.mk (Finsupp.single (Quot.mk _ K) 1))) = 1
  rw [Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk]
  simp

/-- For knots in `ℝ³` and rational coefficients the module `W_0` has dimension one. -/
theorem finrank_zero :
    Module.finrank ℚ
      (VassilievGoussarovSkeinModule ℚ (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 0) = 1 := by
  obtain ⟨e, -⟩ := exists_linearEquiv_zero (R := ℚ)
  rw [e.finrank_eq, Module.finrank_self]

/-- In `W_1` of the knots in `ℝ³` every knot still has the class of the trivial knot: a
Vassiliev invariant of knots of order at most one is constant. -/
theorem cls_one_eq_cls_unknot (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    cls R 1 K = cls R 1 unknot := by
  have h := (mk_eq_zero_iff (R := R) (k := 1) _).2
    (vassilievFiltration_two_eq_one (R := R) ▸
      single_sub_single_unknot_mem_vassilievFiltration_one K)
  rw [map_sub, sub_eq_zero] at h
  exact h

open Polynomial in
/-- The coefficient of `z ^ 2` of the Conway polynomial, a Vassiliev invariant of order at most
`2`, gives a linear functional on `W_2(ℝ³; ℚ)` with the values `0`, `1` and `-1` on the classes
of the trivial knot, of the left-handed trefoil and of the figure-eight knot. -/
theorem exists_linearMap_conway :
    ∃ φ : VassilievGoussarovSkeinModule ℚ (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 2 →ₗ[ℚ] ℚ,
      φ (cls ℚ 2 unknot) = 0 ∧ φ (cls ℚ 2 leftTrefoil) = 1 ∧ φ (cls ℚ 2 figureEight) = -1 := by
  obtain ⟨C, -, hv, hU, hL, hF⟩ := Link.Sanity.exists_isVassilievOfOrderLE_conway
  obtain ⟨φ, hφ⟩ := (isVassilievOfOrderLE_iff_exists_linearMap (R := ℚ) _).1
    (Vassiliev.isVassilievOfOrderLE_map (hv 2) (Int.castAddHom ℚ))
  refine ⟨φ, ?_, ?_, ?_⟩
  · rw [hφ, hU]
    simp [coeff_one]
  · rw [hφ, hL]
    simp [coeff_one, coeff_X_pow]
  · rw [hφ, hF]
    simp [coeff_one, coeff_X_pow]

/-- In `W_2(ℝ³; ℚ)` the classes of the trivial knot, of the left-handed trefoil and of the
figure-eight knot are pairwise different, so `W_2` is larger than `W_1` for knots. -/
theorem cls_unknot_leftTrefoil_figureEight_pairwise_ne :
    cls ℚ 2 leftTrefoil ≠ cls ℚ 2 unknot ∧ cls ℚ 2 figureEight ≠ cls ℚ 2 unknot ∧
      cls ℚ 2 leftTrefoil ≠ cls ℚ 2 figureEight := by
  obtain ⟨φ, h0, h1, h2⟩ := exists_linearMap_conway
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [h, h0] at h1
    exact zero_ne_one h1
  · rw [h, h0] at h2
    norm_num at h2
  · rw [h, h2] at h1
    norm_num at h1

end Knots

section Sphere

/-! ### The 3-sphere -/

/-- The skein modules of the 3-sphere, the unit sphere of `ℝ⁴`, are those of `ℝ³`: there is a
linear isomorphism `W_k(ℝ³; R) ≅ W_k(S³; R)` that takes the class of every link of `ℝ³` to the
class of its image under the inverse stereographic projection. -/
theorem exists_linearEquiv_sphere (R : Type*) [CommRing R] (n k : ℕ) :
    ∃ e : VassilievGoussarovSkeinModule R (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n k ≃ₗ[R]
        VassilievGoussarovSkeinModule R (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n k,
      ∀ L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n, e (cls R k L) = cls R k L.toSphere := by
  obtain ⟨f, hf, hmap⟩ := exists_linearEquiv_vassilievFiltration_sphere R n
  refine ⟨Submodule.Quotient.equiv _ _ f (hmap (k + 1)), fun L => ?_⟩
  exact congrArg (fun x => (Submodule.Quotient.mk x : (_ →₀ R) ⧸ vassilievFiltration R (𝓡 3)
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n (k + 1))) (hf L)

/-- In `W_0` of the knots in the 3-sphere every knot has the class of the trivial knot. -/
theorem cls_sphere_eq_cls_unknot
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    cls R 0 K = cls R 0 unknot.toSphere := by
  obtain ⟨e, he⟩ := exists_linearEquiv_sphere R 1 0
  obtain ⟨L, hL⟩ := Link.exists_isotopic_toSphere K
  rw [cls_eq_of_isotopicB hL, ← he, ← he, cls_eq_cls_unknot]

/-- In `W_2(S³; ℚ)` the classes of the trivial knot, of the left-handed trefoil and of the
figure-eight knot, seen in the 3-sphere, are pairwise different. -/
theorem cls_toSphere_pairwise_ne :
    cls ℚ 2 leftTrefoil.toSphere ≠ cls ℚ 2 unknot.toSphere ∧
      cls ℚ 2 figureEight.toSphere ≠ cls ℚ 2 unknot.toSphere ∧
        cls ℚ 2 leftTrefoil.toSphere ≠ cls ℚ 2 figureEight.toSphere := by
  obtain ⟨e, he⟩ := exists_linearEquiv_sphere ℚ 1 2
  obtain ⟨h1, h2, h3⟩ := cls_unknot_leftTrefoil_figureEight_pairwise_ne
  simp only [← he]
  exact ⟨fun h => h1 (e.injective h), fun h => h2 (e.injective h), fun h => h3 (e.injective h)⟩

end Sphere

end Sanity

end VassilievGoussarovSkeinModule

end Knot
