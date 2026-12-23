/-
Base points of a surface, and the torus with base points.
-/
import Canon.Lemmas.AlgebraicTopology.IntervalClass
import Canon.Lemmas.AlgebraicTopology.RelativeForget
import Canon.Lemmas.Bordism.TorusIntersectionForm
import Canon.Lemmas.FundamentalGroup.FlatTorus
import Mathlib.Topology.Connected.Clopen

/-!
# Base points, and the torus with base points

Facts about a family of base points with exactly one point in every connected component of a
space, about the exponential `a ↦ exp(π i a)`, and about the torus `ℝ² / ℤ²`, which give examples
and counter-examples of classes of the first cohomology relative to base points.

## Main results

* `CGP.natCard_connectedComponents_of_existsUnique`: the number of base points is the number of
  connected components.
* `CGP.forget_bijective_of_existsUnique`: for base points one in each connected component of
  `X`, the first cohomology of the complement of a set relative to the base points is the first
  cohomology of the complement.
* `CGP.exp_pi_mul_I_mul_eq_one_iff`: `exp(π i a) = 1` exactly when `a` is an even integer.
* `CGP.not_injective_forget_flatTorus_pair`: relative to two base points, the first cohomology
  of the torus is not its first cohomology.
-/

open AlgebraicTopology BordismB

namespace CGP

section General

variable {X : Type*} [TopologicalSpace X] {n : ℕ}

/-- Base points, exactly one in every connected component, are pairwise distinct. -/
theorem injective_of_existsUnique_mem_connectedComponent {base : Fin n → X}
    (h : ∀ x : X, ∃! i, base i ∈ connectedComponent x) : Function.Injective base := by
  intro i j hij
  refine (h (base i)).unique mem_connectedComponent ?_
  rw [hij]
  exact mem_connectedComponent

/-- If every connected component contains exactly one of the base points, the number of base
points is the number of connected components. -/
theorem natCard_connectedComponents_of_existsUnique {base : Fin n → X}
    (h : ∀ x : X, ∃! i, base i ∈ connectedComponent x) :
    Nat.card (ConnectedComponents X) = n := by
  rw [← Nat.card_fin n]
  refine (Nat.card_eq_of_bijective (fun i => (base i : ConnectedComponents X)) ⟨?_, ?_⟩).symm
  · intro i j hij
    exact (h (base j)).unique (ConnectedComponents.coe_eq_coe'.1 hij) mem_connectedComponent
  · intro c
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨i, hi, -⟩ := h x
    exact ⟨i, ConnectedComponents.coe_eq_coe'.2 hi⟩

omit [TopologicalSpace X] in
/-- The base points that are not removed are as many points of the complement of the removed
points as there are base points. -/
theorem ncard_preimage_range_of_injective {base : Fin n → X} (hbase : Function.Injective base)
    {P : Set X} (hP : ∀ i, base i ∉ P) :
    (Subtype.val ⁻¹' Set.range base : Set ↥Pᶜ).ncard = n := by
  have h : (Subtype.val ⁻¹' Set.range base : Set ↥Pᶜ) =
      Set.range fun i => (⟨base i, hP i⟩ : ↥Pᶜ) := by
    ext x
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨i, Subtype.ext hi⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i, rfl⟩
  rw [h, Set.ncard_range_of_injective fun i j hij => hbase (congrArg Subtype.val hij),
    Nat.card_fin]

/-- For base points one in each connected component of `X`, two base points of the complement of
a set `P` that are joined by a path of the complement are equal. -/
theorem eq_of_joined_of_existsUnique {base : Fin n → X}
    (h : ∀ x : X, ∃! i, base i ∈ connectedComponent x) (P : Set X) :
    ∀ x ∈ (Subtype.val ⁻¹' Set.range base : Set ↥Pᶜ),
      ∀ y ∈ (Subtype.val ⁻¹' Set.range base : Set ↥Pᶜ), Joined x y → x = y := by
  rintro x ⟨i, hi⟩ y ⟨j, hj⟩ ⟨γ⟩
  refine Subtype.ext ?_
  have hy : (y : X) ∈ connectedComponent (x : X) :=
    (isPreconnected_range (continuous_subtype_val.comp γ.continuous)).subset_connectedComponent
      ⟨0, by simp⟩ ⟨1, by simp⟩
  have hij : i = j := (h x).unique (hi ▸ mem_connectedComponent) (hj ▸ hy)
  rw [← hi, ← hj, hij]

/-- For base points one in each connected component of `X`, the forgetful homomorphism from the
first cohomology of the complement of a set `P` relative to the base points to the first
cohomology of the complement is bijective. -/
theorem forget_bijective_of_existsUnique [T1Space X] {base : Fin n → X}
    (h : ∀ x : X, ∃! i, base i ∈ connectedComponent x) (P : Set X) (A : Type*) [AddCommGroup A] :
    Function.Bijective
      (relativeCohomology.forget ℤ ↥Pᶜ A (Subtype.val ⁻¹' Set.range base) 1) :=
  ⟨relativeCohomology.forget_injective ℤ A _ (eq_of_joined_of_existsUnique h P),
    relativeCohomology.forget_surjective ℤ A _ (eq_of_joined_of_finite
      ((Set.finite_range base).preimage Subtype.val_injective.injOn))⟩

end General

/-! ### The exponential `a ↦ exp(π i a)` -/

/-- The complex number `exp(π i a)` is `1` exactly when `a` is an even integer. -/
theorem exp_pi_mul_I_mul_eq_one_iff {a : ℂ} :
    Complex.exp (Real.pi * Complex.I * a) = 1 ↔ a ∈ AddSubgroup.zmultiples (2 : ℂ) := by
  have hπ : (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero) Complex.I_ne_zero
  rw [Complex.exp_eq_one_iff, AddSubgroup.mem_zmultiples_iff]
  refine exists_congr fun k => ?_
  rw [zsmul_eq_mul]
  constructor
  · intro h
    refine mul_left_cancel₀ hπ ?_
    rw [h]
    ring
  · intro h
    rw [← h]
    ring

/-- Every non-zero complex number is `exp(π i a)` for some `a`. -/
theorem exists_exp_pi_mul_I_mul_eq {z : ℂ} (hz : z ≠ 0) :
    ∃ a : ℂ, Complex.exp (Real.pi * Complex.I * a) = z := by
  have hπ : (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero) Complex.I_ne_zero
  exact ⟨Complex.log z / (Real.pi * Complex.I), by rw [mul_div_cancel₀ _ hπ, Complex.exp_log hz]⟩

/-- The group `ℂ / 2ℤ` is not zero: the class of `1` is not zero. -/
theorem nontrivial_complex_mod_two : Nontrivial (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :=
  ⟨⟨((1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)), 0, fun h => by
    have h1 := exp_pi_mul_I_mul_eq_one_iff.2 ((QuotientAddGroup.eq_zero_iff _).1 h)
    rw [mul_one, Complex.exp_pi_mul_I] at h1
    norm_num at h1⟩⟩

/-! ### The torus -/

/-- The torus is connected. -/
theorem connectedSpace_flatTorus : ConnectedSpace flatTorus.carrier :=
  (inferInstance : ConnectedSpace (UnitAddTorus (Fin 2)))

/-- The torus has one connected component. -/
theorem natCard_connectedComponents_flatTorus :
    Nat.card (ConnectedComponents flatTorus.carrier) = 1 :=
  have := connectedSpace_flatTorus
  Nat.card_eq_one_iff_unique.2 ⟨inferInstance, inferInstance⟩

/-- A single point of the torus is a family of base points with exactly one point in the
connected component of every point. -/
theorem existsUnique_mem_connectedComponent_flatTorus (base : Fin 1 → flatTorus.carrier)
    (x : flatTorus.carrier) : ∃! i, base i ∈ connectedComponent x := by
  have := connectedSpace_flatTorus
  exact ⟨0, by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial,
    fun j _ => Subsingleton.elim j 0⟩

/-- The torus has a point other than its neutral element: the point `(1/2, 0)`. -/
theorem exists_ne_zero_flatTorus : ∃ x : Manifold.FlatTorus 2, x ≠ 0 := by
  refine ⟨(![((1 / 2 : ℝ) : AddCircle (1 : ℝ)), 0] : UnitAddTorus (Fin 2)), fun h => ?_⟩
  have h0 : (((1 / 2 : ℝ) : AddCircle (1 : ℝ))) = 0 := congrFun h 0
  rw [AddCircle.coe_eq_zero_iff] at h0
  obtain ⟨k, hk⟩ := h0
  have h2 : (2 * k : ℝ) = 1 := by
    rw [zsmul_eq_mul, mul_one] at hk
    linarith
  have h3 : (2 * k : ℤ) = 1 := by exact_mod_cast h2
  omega

/-- No point of the torus is open. -/
theorem not_isOpen_singleton_flatTorus (x : flatTorus.carrier) :
    ¬ IsOpen ({x} : Set flatTorus.carrier) := by
  intro h
  have := connectedSpace_flatTorus
  have huniv : ({x} : Set flatTorus.carrier) = Set.univ :=
    IsClopen.eq_univ ⟨isClosed_singleton, h⟩ (Set.singleton_nonempty x)
  obtain ⟨y, hy⟩ := exists_ne_zero_flatTorus
  have h1 : y ∈ ({x} : Set flatTorus.carrier) := huniv ▸ Set.mem_univ _
  have h0 : (0 : Manifold.FlatTorus 2) ∈ ({x} : Set flatTorus.carrier) := huniv ▸ Set.mem_univ _
  exact hy (h1.trans h0.symm)

/-- Relative to two different base points, the neutral element and a point `x`, the first
cohomology of the torus with no point removed is not its first cohomology. -/
theorem not_injective_forget_flatTorus_pair {A : Type*} [AddCommGroup A] [Nontrivial A]
    {x : Manifold.FlatTorus 2} (hx : x ≠ 0) :
    ¬ Function.Injective (relativeCohomology.forget ℤ ↥(∅ : Set flatTorus.carrier)ᶜ A
      (Subtype.val ⁻¹' Set.range ![(0 : Manifold.FlatTorus 2), x]) 1) := by
  have := Manifold.FlatTorus.pathConnectedSpace 2
  obtain ⟨γ⟩ : Joined (0 : Manifold.FlatTorus 2) x := PathConnectedSpace.joined _ _
  refine relativeCohomology.not_injective_forget_of_joined ℤ A
    (eq_of_joined_of_finite ((Set.finite_range _).preimage Subtype.val_injective.injOn))
    (a := ⟨(0 : Manifold.FlatTorus 2), fun h => h⟩) (b := ⟨x, fun h => h⟩) ⟨0, rfl⟩ ⟨1, rfl⟩
    (fun h => hx (congrArg Subtype.val h).symm) ⟨?_⟩
  exact
    { toFun := fun t => ⟨γ t, fun h => h⟩
      continuous_toFun := γ.continuous.subtype_mk _
      source' := Subtype.ext γ.source
      target' := Subtype.ext γ.target }

end CGP
