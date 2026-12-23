import Canon.Cluster.FeedXVariety
import Canon.Cluster.SymplecticDouble
import Canon.Lemmas.Cluster.SymplecticDouble
import Canon.Lemmas.Cluster.SymplecticDoubleTorus
import Canon.Skein.Cluster.Double.Basic
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the symplectic double, its positive part and its unitary part

The symplectic double of the feed on one index is the torus with the coordinates `B` and `X`:
its complex points are the pairs of nonzero complex numbers, its positive part is the set of
pairs of positive real numbers, and its unitary part is the set of points with `|B| = 1` and
`X` real.  For a feed of type `C₂` the coordinates of a point in the tori reached by one and by
two mutations are computed.  For every feed, a positive point lies in every torus, with
coordinates given by the mutation formulas, and the tori at the ends of the walks without
backtracking, the vertices of the tree of mutations, suffice to define the symplectic double.
-/

namespace Cluster.Feed

open MvPolynomial AlgebraicGeometry CategoryTheory

/-- The feed on one index: the exchange matrix is zero and the multiplier is `1`. -/
def unitFeed : Feed Unit where
  ε := 0
  d := fun _ => 1
  d_pos _ := one_pos
  skew _ _ := by simp

/-- The feed of type `C₂`: `ε = (0 1; -2 0)`, `d = (2, 1)`. -/
def c2 : Feed (Fin 2) where
  ε := !![0, 1; -2, 0]
  d := ![2, 1]
  d_pos := by decide
  skew i j := by fin_cases i <;> fin_cases j <;> norm_num

/-- The real point of the symplectic double of a feed at which a real point `ψ` of the torus
at the end of a walk `w` lies: the morphism from the spectrum of `ℝ` given by the restriction
of `ψ` to the functions on the double. -/
noncomputable def realPoint {I : Type} [Fintype I] [DecidableEq I] (f : Feed I) (w : List I)
    (ψ : chartRing (doubleChart f w).2 →+* ℝ) : Spec (CommRingCat.of ℝ) ⟶ symplecticDouble f :=
  Spec.map (CommRingCat.ofHom (doublePoint f w ψ))

section UnitFeed

/-! ### The feed on one index: the double is a torus of dimension two -/

/-- The complex points of the symplectic double of the feed on one index that lie in its torus
are given by their coordinates: for nonzero complex numbers `b` and `x` there is exactly one
complex point of the double lying in the torus at a point with `B = b` and `X = x`. -/
theorem symplecticDouble_unit_existsUnique (b x : ℂ) (hb : b ≠ 0) (hx : x ≠ 0) :
    ∃! g : Spec (CommRingCat.of ℂ) ⟶ symplecticDouble unitFeed,
      ∃ ψ : chartRing (doubleChart unitFeed []).2 →+* ℂ,
        ψ (chartRing.coordB _ ()) = b ∧ ψ (chartRing.coordX _ ()) = x ∧
          g = Spec.map (CommRingCat.ofHom (doublePoint unitFeed [] ψ)) := by
  obtain ⟨ψ, hB, hX⟩ := exists_base_point unitFeed (fun _ => b) (fun _ => x) (fun _ => hb)
    fun _ => hx
  refine ⟨_, ⟨ψ, hB (), hX (), rfl⟩, ?_⟩
  rintro g ⟨ψ', hB', hX', rfl⟩
  have e : ψ' = ψ := chartRing_hom_ext ψ' ψ (fun i => (hB'.trans (hB ()).symm))
    fun i => (hX'.trans (hX ()).symm)
  rw [e]

/-- The torus of the feed on one index is a split torus: there is a complex point of the
symplectic double lying in the torus at a point with `B = b` and `X = x` if and only if
neither `b` nor `x` is zero. -/
theorem symplecticDouble_unit_point_iff (b x : ℂ) :
    (∃ (g : Spec (CommRingCat.of ℂ) ⟶ symplecticDouble unitFeed)
      (ψ : chartRing (doubleChart unitFeed []).2 →+* ℂ),
        ψ (chartRing.coordB _ ()) = b ∧ ψ (chartRing.coordX _ ()) = x ∧
          g = Spec.map (CommRingCat.ofHom (doublePoint unitFeed [] ψ))) ↔ b ≠ 0 ∧ x ≠ 0 := by
  constructor
  · rintro ⟨g, ψ, rfl, rfl, -⟩
    exact base_coord_ne_zero unitFeed ψ ()
  · rintro ⟨hb, hx⟩
    obtain ⟨ψ, hB, hX⟩ := exists_base_point unitFeed (fun _ => b) (fun _ => x) (fun _ => hb)
      fun _ => hx
    exact ⟨_, ψ, hB (), hX (), rfl⟩

/-- Every complex point of the symplectic double of the feed on one index lies in its torus,
at a point whose two coordinates are not zero: the complex points of this double are the pairs
of nonzero complex numbers. -/
theorem symplecticDouble_unit_exists_base
    (g : Spec (CommRingCat.of ℂ) ⟶ symplecticDouble unitFeed) :
    ∃ ψ : chartRing (doubleChart unitFeed []).2 →+* ℂ,
      g = Spec.map (CommRingCat.ofHom (doublePoint unitFeed [] ψ)) ∧
        ψ (chartRing.coordB _ ()) ≠ 0 ∧ ψ (chartRing.coordX _ ()) ≠ 0 := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective g
  obtain ⟨ψ, hψ⟩ := exists_base_of_ε_eq_zero unitFeed rfl φ.hom
  refine ⟨ψ, ?_, (base_coord_ne_zero unitFeed ψ ()).1, (base_coord_ne_zero unitFeed ψ ()).2⟩
  rw [← hψ]
  rfl

/-- Two points of the torus of the feed on one index that give the same complex point of its
symplectic double are equal: the torus is not glued to itself. -/
theorem symplecticDouble_unit_injective (ψ₁ ψ₂ : chartRing (doubleChart unitFeed []).2 →+* ℂ)
    (x : Spec (CommRingCat.of ℂ) ⟶ symplecticDouble unitFeed)
    (h₁ : x = Spec.map (CommRingCat.ofHom (doublePoint unitFeed [] ψ₁)))
    (h₂ : x = Spec.map (CommRingCat.ofHom (doublePoint unitFeed [] ψ₂))) : ψ₁ = ψ₂ := by
  have h1 := Spec.map_injective (h₁.symm.trans h₂)
  have h2 : doublePoint unitFeed [] ψ₁ = doublePoint unitFeed [] ψ₂ :=
    congrArg CommRingCat.Hom.hom h1
  exact doublePoint_nil_injective_of_ε_eq_zero unitFeed rfl h2

/-- The positive part of the symplectic double of the feed on one index, in its torus: the
points with `B > 0` and `X > 0`. -/
theorem positive_unit_iff (ψ : chartRing (doubleChart unitFeed []).2 →+* ℝ) :
    doublePoint unitFeed [] ψ ∈ (doublePositiveUnitaryParts unitFeed).1 ↔
      0 < ψ (chartRing.coordB _ ()) ∧ 0 < ψ (chartRing.coordX _ ()) := by
  rw [mem_positivePart_of_ε_eq_zero unitFeed rfl]
  exact ⟨fun h => h (), fun h _ => h⟩

/-- Every point of the positive part of the symplectic double of the feed on one index lies in
its torus, at exactly one point: with `positive_unit_iff` and `positive_unit_example`, the
positive part is in bijection with the pairs of positive real numbers, a copy of `ℝ²`. -/
theorem positive_unit_existsUnique (φ : doubleRing unitFeed →+* ℝ)
    (h : φ ∈ (doublePositiveUnitaryParts unitFeed).1) :
    ∃! ψ : chartRing (doubleChart unitFeed []).2 →+* ℝ, φ = doublePoint unitFeed [] ψ ∧
      0 < ψ (chartRing.coordB _ ()) ∧ 0 < ψ (chartRing.coordX _ ()) := by
  obtain ⟨ψ, rfl⟩ := exists_base_of_ε_eq_zero unitFeed rfl φ
  exact ⟨ψ, ⟨rfl, (positive_unit_iff ψ).1 h⟩, fun ψ' hψ' =>
    doublePoint_nil_injective_of_ε_eq_zero unitFeed rfl hψ'.1.symm⟩

/-- A point of the positive part of the symplectic double of the feed on one index: the point
of the torus with `B = 2` and `X = 3`. -/
theorem positive_unit_example :
    ∃ ψ : chartRing (doubleChart unitFeed []).2 →+* ℝ,
      ψ (chartRing.coordB _ ()) = 2 ∧ ψ (chartRing.coordX _ ()) = 3 ∧
        doublePoint unitFeed [] ψ ∈ (doublePositiveUnitaryParts unitFeed).1 := by
  obtain ⟨ψ, hB, hX⟩ := exists_base_point unitFeed (fun _ => (2 : ℝ)) (fun _ => 3)
    (fun _ => two_ne_zero) fun _ => three_ne_zero
  refine ⟨ψ, hB (), hX (), (positive_unit_iff ψ).2 ?_⟩
  rw [hB (), hX ()]
  exact ⟨two_pos, three_pos⟩

/-- The unitary part of the symplectic double of the feed on one index, in its torus: the
points with `|B| = 1` and `X` real. -/
theorem unitary_unit_iff (ψ : chartRing (doubleChart unitFeed []).2 →+* ℂ) :
    doublePoint unitFeed [] ψ ∈ doubleUnitaryPart unitFeed ↔
      ‖ψ (chartRing.coordB _ ())‖ = 1 ∧ (ψ (chartRing.coordX _ ())).im = 0 := by
  rw [mem_doubleUnitaryPart_of_ε_eq_zero unitFeed rfl]
  exact ⟨fun h => h (), fun h _ => h⟩

/-- The unitary part of the pair of parts is the unitary part: for the feed on one index, the
points of the torus with `|B| = 1` and `X` real. -/
theorem parts_unit_snd_iff (ψ : chartRing (doubleChart unitFeed []).2 →+* ℂ) :
    doublePoint unitFeed [] ψ ∈ (doublePositiveUnitaryParts unitFeed).2 ↔
      ‖ψ (chartRing.coordB _ ())‖ = 1 ∧ (ψ (chartRing.coordX _ ())).im = 0 :=
  unitary_unit_iff ψ

/-- Every point of the unitary part of the symplectic double of the feed on one index lies in
its torus, at exactly one point: the unitary part is in bijection with the product of the unit
circle and the nonzero real numbers. -/
theorem unitary_unit_existsUnique (φ : doubleRing unitFeed →+* ℂ)
    (h : φ ∈ doubleUnitaryPart unitFeed) :
    ∃! ψ : chartRing (doubleChart unitFeed []).2 →+* ℂ, φ = doublePoint unitFeed [] ψ ∧
      ‖ψ (chartRing.coordB _ ())‖ = 1 ∧ (ψ (chartRing.coordX _ ())).im = 0 := by
  obtain ⟨ψ, rfl⟩ := exists_base_of_ε_eq_zero unitFeed rfl φ
  exact ⟨ψ, ⟨rfl, (unitary_unit_iff ψ).1 h⟩, fun ψ' hψ' =>
    doublePoint_nil_injective_of_ε_eq_zero unitFeed rfl hψ'.1.symm⟩

/-- A point of the unitary part of the symplectic double of the feed on one index: the point
of the torus with `B = i` and `X = -3`. -/
theorem unitary_unit_example :
    ∃ ψ : chartRing (doubleChart unitFeed []).2 →+* ℂ,
      ψ (chartRing.coordB _ ()) = Complex.I ∧ ψ (chartRing.coordX _ ()) = -3 ∧
        doublePoint unitFeed [] ψ ∈ doubleUnitaryPart unitFeed := by
  obtain ⟨ψ, hB, hX⟩ := exists_base_point unitFeed (fun _ => Complex.I) (fun _ => (-3 : ℂ))
    (fun _ => Complex.I_ne_zero) fun _ => by norm_num
  refine ⟨ψ, hB (), hX (), (unitary_unit_iff ψ).2 ?_⟩
  rw [hB (), hX ()]
  norm_num

/-- A point of the torus of the feed on one index with `B = 2` does not lie in the unitary
part: `B` is not on the unit circle. -/
theorem unitary_unit_not_of_two (ψ : chartRing (doubleChart unitFeed []).2 →+* ℂ)
    (h : ψ (chartRing.coordB _ ()) = 2) :
    doublePoint unitFeed [] ψ ∉ doubleUnitaryPart unitFeed := by
  rw [unitary_unit_iff, h]
  norm_num

/-- A point of the torus of the feed on one index with `X = i` does not lie in the unitary
part: `X` is not real. -/
theorem unitary_unit_not_of_I (ψ : chartRing (doubleChart unitFeed []).2 →+* ℂ)
    (h : ψ (chartRing.coordX _ ()) = Complex.I) :
    doublePoint unitFeed [] ψ ∉ doubleUnitaryPart unitFeed := by
  rw [unitary_unit_iff, h]
  norm_num

/-- A point of the torus of the feed on one index with `B = -1` does not lie in the positive
part. -/
theorem positive_unit_not_of_neg (ψ : chartRing (doubleChart unitFeed []).2 →+* ℝ)
    (h : ψ (chartRing.coordB _ ()) = -1) :
    doublePoint unitFeed [] ψ ∉ (doublePositiveUnitaryParts unitFeed).1 := by
  rw [positive_unit_iff, h]
  norm_num

end UnitFeed

section B2

/-! ### The feed of type `C₂`: mutations and gluing at explicit points -/

/-- The exchange matrix of the torus reached from the feed of type `C₂` by the mutation in the
direction `0`. -/
theorem c2_chart_zero_matrix : (doubleChart c2 [0]).1 = !![0, -1; 2, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- The exchange matrix of the torus reached from the feed of type `C₂` by the mutation in the
direction `1`. -/
theorem c2_chart_one_matrix : (doubleChart c2 [1]).1 = !![0, -1; 2, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

variable {K : Type*} [Field K]

/-- The mutation in the direction `0` for the exchange matrix of type `C₂`:
`B_0' = (1 + X_0 B_1) / (B_0 (1 + X_0))` and `X_1' = X_1 (1 + X_0)²`. -/
theorem doubleMutation_c2_zero (p : (Fin 2 → K) × (Fin 2 → K)) :
    doubleMutation !![0, 1; -2, 0] 0 p =
      (![(1 + p.2 0 * p.1 1) / (p.1 0 * (1 + p.2 0)), p.1 1],
        ![(p.2 0)⁻¹, p.2 1 * (1 + p.2 0) ^ 2]) := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · fin_cases i
    · simp [doubleMutation, Fin.prod_univ_two]
    · simp [doubleMutation]
  · fin_cases i
    · simp [doubleMutation]
    · simp [doubleMutation, show Int.sign 2 = 1 from rfl]

/-- The mutation in the direction `1` for the exchange matrix of type `C₂`:
`B_1' = (B_0² + X_1) / (B_1 (1 + X_1))` and `X_0' = X_0 (1 + X_1⁻¹)⁻¹`. -/
theorem doubleMutation_c2_one (p : (Fin 2 → K) × (Fin 2 → K)) :
    doubleMutation !![0, 1; -2, 0] 1 p =
      (![p.1 0, (p.1 0 ^ 2 + p.2 1) / (p.1 1 * (1 + p.2 1))],
        ![p.2 0 * (1 + (p.2 1)⁻¹)⁻¹, (p.2 1)⁻¹]) := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · fin_cases i
    · simp [doubleMutation]
    · simp [doubleMutation, Fin.prod_univ_two]
  · fin_cases i
    · simp [doubleMutation]
    · simp [doubleMutation]

/-- The mutation in the direction `1` for the mutated exchange matrix of type `C₂`:
`B_1' = (1 + X_1 B_0²) / (B_1 (1 + X_1))` and `X_0' = X_0 (1 + X_1)`. -/
theorem doubleMutation_c2_neg_one (p : (Fin 2 → K) × (Fin 2 → K)) :
    doubleMutation !![0, -1; 2, 0] 1 p =
      (![p.1 0, (1 + p.2 1 * p.1 0 ^ 2) / (p.1 1 * (1 + p.2 1))],
        ![p.2 0 * (1 + p.2 1), (p.2 1)⁻¹]) := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · fin_cases i
    · simp [doubleMutation]
    · simp [doubleMutation, Fin.prod_univ_two]
  · fin_cases i
    · simp [doubleMutation]
    · simp [doubleMutation]

/-- The real point `B = (2, 3)`, `X = (5, 7)` of the torus of the feed of type `C₂`, after the
mutation in the direction `0`. -/
theorem chartPoint_c2_zero :
    chartPoint c2 ((![2, 3], ![5, 7]) : (Fin 2 → ℝ) × (Fin 2 → ℝ)) [0] =
      (![4 / 3, 3], ![1 / 5, 252]) := by
  show doubleMutation !![0, 1; -2, 0] 0 (![2, 3], ![5, 7]) = _
  rw [doubleMutation_c2_zero]
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> fin_cases i <;> norm_num

/-- The same point after the mutation in the direction `1`. -/
theorem chartPoint_c2_one :
    chartPoint c2 ((![2, 3], ![5, 7]) : (Fin 2 → ℝ) × (Fin 2 → ℝ)) [1] =
      (![2, 11 / 24], ![35 / 8, 1 / 7]) := by
  show doubleMutation !![0, 1; -2, 0] 1 (![2, 3], ![5, 7]) = _
  rw [doubleMutation_c2_one]
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> fin_cases i <;> norm_num

/-- The same point after the mutations in the directions `0` and then `1`. -/
theorem chartPoint_c2_one_zero :
    chartPoint c2 ((![2, 3], ![5, 7]) : (Fin 2 → ℝ) × (Fin 2 → ℝ)) [1, 0] =
      (![4 / 3, 449 / 759], ![253 / 5, 1 / 252]) := by
  rw [chartPoint_cons, chartPoint_c2_zero, c2_chart_zero_matrix, doubleMutation_c2_neg_one]
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> fin_cases i <;> norm_num

/-- The gluing of the tori of the feed of type `C₂`, at a positive point.  One evaluation of
rational functions is defined on the rings of functions of the torus of the feed and of the
tori reached by the mutation in the direction `0`, by the mutation in the direction `1`, and
by the mutations in the directions `0` and then `1`; the coordinates `(B_0, B_1)` and
`(X_0, X_1)` of the four points of the tori are `(2, 3)` and `(5, 7)`, then `(4/3, 3)` and
`(1/5, 252)`, then `(2, 11/24)` and `(35/8, 1/7)`, then `(4/3, 449/759)` and `(253/5, 1/252)`,
and the point of the symplectic double at which they lie is in the positive part. -/
theorem positive_c2_glue :
    ∃ (S : Subring (DoubleField (Fin 2))) (θ : S →+* ℝ)
      (h₀ : chartRing (doubleChart c2 []).2 ≤ S) (h₁ : chartRing (doubleChart c2 [0]).2 ≤ S)
      (h₂ : chartRing (doubleChart c2 [1]).2 ≤ S) (h₃ : chartRing (doubleChart c2 [1, 0]).2 ≤ S),
      (fun i => θ (Subring.inclusion h₀ (chartRing.coordB _ i))) = ![2, 3] ∧
      (fun i => θ (Subring.inclusion h₀ (chartRing.coordX _ i))) = ![5, 7] ∧
      (fun i => θ (Subring.inclusion h₁ (chartRing.coordB _ i))) = ![4 / 3, 3] ∧
      (fun i => θ (Subring.inclusion h₁ (chartRing.coordX _ i))) = ![1 / 5, 252] ∧
      (fun i => θ (Subring.inclusion h₂ (chartRing.coordB _ i))) = ![2, 11 / 24] ∧
      (fun i => θ (Subring.inclusion h₂ (chartRing.coordX _ i))) = ![35 / 8, 1 / 7] ∧
      (fun i => θ (Subring.inclusion h₃ (chartRing.coordB _ i))) = ![4 / 3, 449 / 759] ∧
      (fun i => θ (Subring.inclusion h₃ (chartRing.coordX _ i))) = ![253 / 5, 1 / 252] ∧
      doublePoint c2 [] (θ.comp (Subring.inclusion h₀)) ∈ (doublePositiveUnitaryParts c2).1 := by
  have hB : ∀ i, 0 < (![2, 3] : Fin 2 → ℝ) i := by
    intro i
    fin_cases i <;> norm_num
  have hX : ∀ i, 0 < (![5, 7] : Fin 2 → ℝ) i := by
    intro i
    fin_cases i <;> norm_num
  obtain ⟨S, θ, h⟩ := exists_positive_point c2 (![2, 3], ![5, 7]) hB hX
  obtain ⟨h₀, hB₀, hX₀⟩ := h []
  obtain ⟨h₁, hB₁, hX₁⟩ := h [0]
  obtain ⟨h₂, hB₂, hX₂⟩ := h [1]
  obtain ⟨h₃, hB₃, hX₃⟩ := h [1, 0]
  rw [chartPoint_c2_zero] at hB₁ hX₁
  rw [chartPoint_c2_one] at hB₂ hX₂
  rw [chartPoint_c2_one_zero] at hB₃ hX₃
  refine ⟨S, θ, h₀, h₁, h₂, h₃, funext hB₀, funext hX₀, funext hB₁, funext hX₁, funext hB₂,
    funext hX₂, funext hB₃, funext hX₃, [], θ.comp (Subring.inclusion h₀), fun k => ?_, rfl⟩
  exact ⟨(hB₀ k).symm ▸ hB k, (hX₀ k).symm ▸ hX k⟩

/-- The same gluing in the symplectic double of the feed of type `C₂`: the four points of the
tori, with the coordinates of `positive_c2_glue`, define the same real point of the double. -/
theorem symplecticDouble_c2_glue :
    ∃ (S : Subring (DoubleField (Fin 2))) (θ : S →+* ℝ)
      (h₀ : chartRing (doubleChart c2 []).2 ≤ S) (h₁ : chartRing (doubleChart c2 [0]).2 ≤ S)
      (h₂ : chartRing (doubleChart c2 [1]).2 ≤ S) (h₃ : chartRing (doubleChart c2 [1, 0]).2 ≤ S)
      (x : Spec (CommRingCat.of ℝ) ⟶ symplecticDouble c2),
      (fun i => θ (Subring.inclusion h₀ (chartRing.coordB _ i))) = ![2, 3] ∧
      (fun i => θ (Subring.inclusion h₀ (chartRing.coordX _ i))) = ![5, 7] ∧
      (fun i => θ (Subring.inclusion h₁ (chartRing.coordB _ i))) = ![4 / 3, 3] ∧
      (fun i => θ (Subring.inclusion h₁ (chartRing.coordX _ i))) = ![1 / 5, 252] ∧
      (fun i => θ (Subring.inclusion h₂ (chartRing.coordB _ i))) = ![2, 11 / 24] ∧
      (fun i => θ (Subring.inclusion h₂ (chartRing.coordX _ i))) = ![35 / 8, 1 / 7] ∧
      (fun i => θ (Subring.inclusion h₃ (chartRing.coordB _ i))) = ![4 / 3, 449 / 759] ∧
      (fun i => θ (Subring.inclusion h₃ (chartRing.coordX _ i))) = ![253 / 5, 1 / 252] ∧
      x = Spec.map (CommRingCat.ofHom (doublePoint c2 [] (θ.comp (Subring.inclusion h₀)))) ∧
      x = Spec.map (CommRingCat.ofHom (doublePoint c2 [0] (θ.comp (Subring.inclusion h₁)))) ∧
      x = Spec.map (CommRingCat.ofHom (doublePoint c2 [1] (θ.comp (Subring.inclusion h₂)))) ∧
      x = Spec.map (CommRingCat.ofHom (doublePoint c2 [1, 0] (θ.comp (Subring.inclusion h₃)))) := by
  obtain ⟨S, θ, h₀, h₁, h₂, h₃, e1, e2, e3, e4, e5, e6, e7, e8, -⟩ := positive_c2_glue
  have key : ∀ (w : List (Fin 2)) (h : chartRing (doubleChart c2 w).2 ≤ S),
      doublePoint c2 [] (θ.comp (Subring.inclusion h₀)) =
        doublePoint c2 w (θ.comp (Subring.inclusion h)) := fun w h =>
    (doublePoint_comp_inclusion c2 [] θ h₀).trans (doublePoint_comp_inclusion c2 w θ h).symm
  refine ⟨S, θ, h₀, h₁, h₂, h₃, _, e1, e2, e3, e4, e5, e6, e7, e8, rfl, ?_, ?_, ?_⟩
  · rw [key [0] h₁]
  · rw [key [1] h₂]
  · rw [key [1, 0] h₃]

/-- One mutation in the symplectic double of the feed of type `C₂`.  The real point of the torus
of the feed with the coordinates `(B_0, B_1) = (2, 3)` and `(X_0, X_1) = (5, 7)` and the point
of the torus reached by the mutation in the direction `0` with the coordinates `(4/3, 3)` and
`(1/5, 252)` are values of one evaluation of rational functions, and they lie at the same point
of the double. -/
theorem symplecticDouble_c2_step :
    ∃ (S : Subring (DoubleField (Fin 2))) (θ : S →+* ℝ)
      (h₀ : chartRing (doubleChart c2 []).2 ≤ S) (h₁ : chartRing (doubleChart c2 [0]).2 ≤ S),
      (fun i => θ (Subring.inclusion h₀ (chartRing.coordB _ i))) = ![2, 3] ∧
      (fun i => θ (Subring.inclusion h₀ (chartRing.coordX _ i))) = ![5, 7] ∧
      (fun i => θ (Subring.inclusion h₁ (chartRing.coordB _ i))) = ![4 / 3, 3] ∧
      (fun i => θ (Subring.inclusion h₁ (chartRing.coordX _ i))) = ![1 / 5, 252] ∧
      realPoint c2 [] (θ.comp (Subring.inclusion h₀)) =
        realPoint c2 [0] (θ.comp (Subring.inclusion h₁)) := by
  obtain ⟨S, θ, h₀, h₁, -, -, x, e1, e2, e3, e4, -, -, -, -, hx₀, hx₁, -, -⟩ :=
    symplecticDouble_c2_glue
  exact ⟨S, θ, h₀, h₁, e1, e2, e3, e4, hx₀.symm.trans hx₁⟩

/-- A second mutation in the symplectic double of the feed of type `C₂`.  The point with the
coordinates `(4/3, 3)` and `(1/5, 252)` of the torus reached by the mutation in the direction
`0`, whose exchange matrix is `(0 -1; 2 0)`, and the point with the coordinates `(4/3, 449/759)`
and `(253/5, 1/252)` of the torus reached by the further mutation in the direction `1` lie at
the same point of the double: a torus two mutations away from the torus of the feed is glued
by the formulas for the mutated exchange matrix. -/
theorem symplecticDouble_c2_second_step :
    ∃ (S : Subring (DoubleField (Fin 2))) (θ : S →+* ℝ)
      (h₁ : chartRing (doubleChart c2 [0]).2 ≤ S) (h₃ : chartRing (doubleChart c2 [1, 0]).2 ≤ S),
      (fun i => θ (Subring.inclusion h₁ (chartRing.coordB _ i))) = ![4 / 3, 3] ∧
      (fun i => θ (Subring.inclusion h₁ (chartRing.coordX _ i))) = ![1 / 5, 252] ∧
      (fun i => θ (Subring.inclusion h₃ (chartRing.coordB _ i))) = ![4 / 3, 449 / 759] ∧
      (fun i => θ (Subring.inclusion h₃ (chartRing.coordX _ i))) = ![253 / 5, 1 / 252] ∧
      realPoint c2 [0] (θ.comp (Subring.inclusion h₁)) =
        realPoint c2 [1, 0] (θ.comp (Subring.inclusion h₃)) := by
  obtain ⟨S, θ, -, h₁, -, h₃, x, -, -, e3, e4, -, -, e7, e8, -, hx₁, -, hx₃⟩ :=
    symplecticDouble_c2_glue
  exact ⟨S, θ, h₁, h₃, e3, e4, e7, e8, hx₁.symm.trans hx₃⟩

/-- The torus of the feed of type `C₂` is not the whole symplectic double: the morphism from
the torus to the double given by the restriction of functions is not an isomorphism.  The
coordinate `B_0` of the torus is not a function on the double, since in the torus reached by
the mutation in the direction `0` it is `(X_0 + B_1) / (B_0 (X_0 + 1))`, which is not a Laurent
polynomial. -/
theorem symplecticDouble_c2_torus_not_isIso
    (j : Spec (CommRingCat.of (chartRing (doubleChart c2 []).2)) ⟶ symplecticDouble c2)
    (hj : j = Spec.map (CommRingCat.ofHom (Subring.inclusion
      (iInf_le (fun w : List (Fin 2) => chartRing (doubleChart c2 w).2) [])))) : ¬ IsIso j := by
  subst hj
  intro hiso
  have hiso' : IsIso (Scheme.Spec.map (CommRingCat.ofHom (Subring.inclusion
      (iInf_le (fun w : List (Fin 2) => chartRing (doubleChart c2 w).2) []))).op) := hiso
  have h1 : IsIso (CommRingCat.ofHom (Subring.inclusion
      (iInf_le (fun w : List (Fin 2) => chartRing (doubleChart c2 w).2) []))).op :=
    isIso_of_fully_faithful Scheme.Spec _
  have h2 := (ConcreteCategory.isIso_iff_bijective _).1
    (isIso_of_op (CommRingCat.ofHom (Subring.inclusion
      (iInf_le (fun w : List (Fin 2) => chartRing (doubleChart c2 w).2) []))))
  obtain ⟨z, hz⟩ := h2.2 (chartRing.coordB _ 0)
  refine coordB_not_mem_doubleRing c2 (k := 0) (j := 1) (by simp [c2]) ?_
  have h3 : (z : DoubleField (Fin 2)) = (doubleChart c2 []).2.1 0 := congrArg Subtype.val hz
  rw [← h3]
  exact z.2

/-- One mutation of the feed of type `C₂`, at a positive point.  A positive point of the torus
of the feed with the coordinates `(B_0, B_1) = (2, 3)` and `(X_0, X_1) = (5, 7)` lies in the
torus reached by the mutation in the direction `0` with the coordinates `(4/3, 3)` and
`(1/5, 252)`: `(1 + 5 * 3) / (2 * 6) = 4/3` and `7 * (1 + 5)² = 252`. -/
theorem positive_c2_step :
    ∃ (S : Subring (DoubleField (Fin 2))) (θ : S →+* ℝ)
      (h₀ : chartRing (doubleChart c2 []).2 ≤ S) (h₁ : chartRing (doubleChart c2 [0]).2 ≤ S),
      (fun i => θ (Subring.inclusion h₀ (chartRing.coordB _ i))) = ![2, 3] ∧
      (fun i => θ (Subring.inclusion h₀ (chartRing.coordX _ i))) = ![5, 7] ∧
      (fun i => θ (Subring.inclusion h₁ (chartRing.coordB _ i))) = ![4 / 3, 3] ∧
      (fun i => θ (Subring.inclusion h₁ (chartRing.coordX _ i))) = ![1 / 5, 252] ∧
      doublePoint c2 [] (θ.comp (Subring.inclusion h₀)) ∈ (doublePositiveUnitaryParts c2).1 := by
  obtain ⟨S, θ, h₀, h₁, -, -, e1, e2, e3, e4, -, -, -, -, hm⟩ := positive_c2_glue
  exact ⟨S, θ, h₀, h₁, e1, e2, e3, e4, hm⟩

/-- A second mutation of the feed of type `C₂`, at a positive point.  The point with the
coordinates `(B_0, B_1) = (4/3, 3)` and `(X_0, X_1) = (1/5, 252)` in the torus reached by the
mutation in the direction `0`, whose exchange matrix is `(0 -1; 2 0)`, lies in the torus reached
by the further mutation in the direction `1` with the coordinates `(4/3, 449/759)` and
`(253/5, 1/252)`: `(1 + 252 * (4/3)²) / (3 * 253) = 449/759`. -/
theorem positive_c2_second_step :
    ∃ (S : Subring (DoubleField (Fin 2))) (θ : S →+* ℝ)
      (h₁ : chartRing (doubleChart c2 [0]).2 ≤ S) (h₃ : chartRing (doubleChart c2 [1, 0]).2 ≤ S),
      (fun i => θ (Subring.inclusion h₁ (chartRing.coordB _ i))) = ![4 / 3, 3] ∧
      (fun i => θ (Subring.inclusion h₁ (chartRing.coordX _ i))) = ![1 / 5, 252] ∧
      (fun i => θ (Subring.inclusion h₃ (chartRing.coordB _ i))) = ![4 / 3, 449 / 759] ∧
      (fun i => θ (Subring.inclusion h₃ (chartRing.coordX _ i))) = ![253 / 5, 1 / 252] ∧
      doublePoint c2 [0] (θ.comp (Subring.inclusion h₁)) ∈ (doublePositiveUnitaryParts c2).1 := by
  obtain ⟨S, θ, -, h₁, -, h₃, -, -, e3, e4, -, -, e7, e8, -⟩ := positive_c2_glue
  have hB : ∀ i, 0 < (![4 / 3, 3] : Fin 2 → ℝ) i := by
    intro i
    fin_cases i <;> norm_num
  have hX : ∀ i, 0 < (![1 / 5, 252] : Fin 2 → ℝ) i := by
    intro i
    fin_cases i <;> norm_num
  exact ⟨S, θ, h₁, h₃, e3, e4, e7, e8, [0], θ.comp (Subring.inclusion h₁),
    fun k => ⟨lt_of_lt_of_eq (hB k) (congrFun e3 k).symm,
      lt_of_lt_of_eq (hX k) (congrFun e4 k).symm⟩, rfl⟩

/-- The exchange matrix of the torus reached from the feed of type `C₂` by the mutations in the
directions `0` and then `1`. -/
theorem c2_chart_one_zero_matrix : (doubleChart c2 [1, 0]).1 = !![0, 1; -2, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- The complex point `B = (i, -1)`, `X = (2i, i)` of the torus of the feed of type `C₂`, after
the mutation in the direction `0`. -/
theorem chartPoint_c2_zero_complex :
    chartPoint c2 ((![Complex.I, -1], ![2 * Complex.I, Complex.I]) :
        (Fin 2 → ℂ) × (Fin 2 → ℂ)) [0] =
      (![(-4 + 3 * Complex.I) / 5, -1], ![-Complex.I / 2, -4 - 3 * Complex.I]) := by
  show doubleMutation !![0, 1; -2, 0] 0 (![Complex.I, -1], ![2 * Complex.I, Complex.I]) = _
  rw [doubleMutation_c2_zero]
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> fin_cases i
  · show ((1 : ℂ) + 2 * Complex.I * (-1)) / (Complex.I * (1 + 2 * Complex.I)) =
      (-4 + 3 * Complex.I) / 5
    rw [div_eq_div_iff (by simp [Complex.ext_iff]) (by norm_num)]
    apply Complex.ext <;> simp <;> norm_num
  · rfl
  · show (2 * Complex.I)⁻¹ = -Complex.I / 2
    refine inv_eq_of_mul_eq_one_right ?_
    apply Complex.ext <;> simp
    norm_num
  · show Complex.I * (1 + 2 * Complex.I) ^ 2 = -4 - 3 * Complex.I
    apply Complex.ext <;> simp [pow_two] <;> norm_num

/-- The same point after the mutations in the directions `0` and then `1`. -/
theorem chartPoint_c2_one_zero_complex :
    chartPoint c2 ((![Complex.I, -1], ![2 * Complex.I, Complex.I]) :
        (Fin 2 → ℂ) × (Fin 2 → ℂ)) [1, 0] =
      (![(-4 + 3 * Complex.I) / 5, Complex.I],
        ![(-3 + 3 * Complex.I) / 2, (-4 + 3 * Complex.I) / 25]) := by
  rw [chartPoint_cons, chartPoint_c2_zero_complex, c2_chart_zero_matrix,
    doubleMutation_c2_neg_one]
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> fin_cases i
  · rfl
  · show ((1 : ℂ) + (-4 - 3 * Complex.I) * ((-4 + 3 * Complex.I) / 5) ^ 2) /
      (-1 * (1 + (-4 - 3 * Complex.I))) = Complex.I
    rw [div_eq_iff (by simp [Complex.ext_iff])]
    apply Complex.ext <;> simp [pow_two] <;> norm_num
  · show -Complex.I / 2 * (1 + (-4 - 3 * Complex.I)) = (-3 + 3 * Complex.I) / 2
    apply Complex.ext <;> simp <;> norm_num
  · show (-4 - 3 * Complex.I)⁻¹ = (-4 + 3 * Complex.I) / 25
    exact inv_eq_of_mul_eq_one_right (by apply Complex.ext <;> simp <;> norm_num)

/-- A complex number with `re² + im² = 1` has absolute value `1`. -/
theorem norm_eq_one_of_normSq {z : ℂ} (h : Complex.normSq z = 1) : ‖z‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, h, one_pow]

/-- The equations of the unitary part for the exchange matrix of type `C₂` hold at
`B = (i, -1)`, `X = (2i, i)`: `conj (2i) / (2i) = -1` and `conj i / i = i⁻²`. -/
theorem isUnitaryAt_c2_base :
    IsUnitaryAt !![0, 1; -2, 0] ![Complex.I, -1] ![2 * Complex.I, Complex.I] := by
  intro k
  fin_cases k
  · refine ⟨by simp, ?_⟩
    simp [Fin.prod_univ_two, Complex.conj_ofNat]
  · refine ⟨by simp, ?_⟩
    simp [Fin.prod_univ_two]

/-- The equations of the unitary part for the mutated exchange matrix of type `C₂` hold at the
image `B = ((-4 + 3i)/5, -1)`, `X = (-i/2, -4 - 3i)` of that point under the mutation in the
direction `0`. -/
theorem isUnitaryAt_c2_zero :
    IsUnitaryAt !![0, -1; 2, 0] ![(-4 + 3 * Complex.I) / 5, -1]
      ![-Complex.I / 2, -4 - 3 * Complex.I] := by
  have h1 : (-4 - 3 * Complex.I : ℂ) ≠ 0 := by simp [Complex.ext_iff]
  intro k
  fin_cases k
  · refine ⟨norm_eq_one_of_normSq (by simp [Complex.normSq_apply]; norm_num), ?_⟩
    simp [Fin.prod_univ_two, Complex.conj_ofNat]
    field_simp
  · refine ⟨by simp, ?_⟩
    simp [Fin.prod_univ_two, Complex.conj_ofNat]
    field_simp
    apply Complex.ext <;> simp [pow_two] <;> norm_num

/-- The equations of the unitary part for the exchange matrix of type `C₂` hold at the image
`B = ((-4 + 3i)/5, i)`, `X = ((-3 + 3i)/2, (-4 + 3i)/25)` of that point under the mutations in
the directions `0` and then `1`. -/
theorem isUnitaryAt_c2_one_zero :
    IsUnitaryAt !![0, 1; -2, 0] ![(-4 + 3 * Complex.I) / 5, Complex.I]
      ![(-3 + 3 * Complex.I) / 2, (-4 + 3 * Complex.I) / 25] := by
  have h1 : (-4 + 3 * Complex.I : ℂ) ≠ 0 := by simp [Complex.ext_iff]
  have h2 : (-1 + Complex.I : ℂ) ≠ 0 := by simp [Complex.ext_iff]
  intro k
  fin_cases k
  · refine ⟨norm_eq_one_of_normSq (by simp [Complex.normSq_apply]; norm_num), ?_⟩
    simp [Fin.prod_univ_two, Complex.conj_ofNat]
    field_simp
    apply Complex.ext <;> simp
  · refine ⟨by simp, ?_⟩
    simp [Fin.prod_univ_two, Complex.conj_ofNat]
    field_simp
    apply Complex.ext <;> simp [pow_two] <;> norm_num

/-- The gluing of the tori of the feed of type `C₂` respects the equations of the unitary part,
at a point.  One evaluation of rational functions is defined on the rings of functions of the
torus of the feed, of the torus reached by the mutation in the direction `0`, and of the torus
reached by the mutations in the directions `0` and then `1`; the coordinates `(B_0, B_1)` and
`(X_0, X_1)` of the three points of the tori are `(i, -1)` and `(2i, i)`, then
`((-4 + 3i)/5, -1)` and `(-i/2, -4 - 3i)`, then `((-4 + 3i)/5, i)` and
`((-3 + 3i)/2, (-4 + 3i)/25)`; each of the three points satisfies the equations of the unitary
part for the exchange matrix of its torus, and the point of the symplectic double at which
they lie is in the unitary part. -/
theorem unitary_c2_glue :
    ∃ (S : Subring (DoubleField (Fin 2))) (θ : S →+* ℂ)
      (h₀ : chartRing (doubleChart c2 []).2 ≤ S) (h₁ : chartRing (doubleChart c2 [0]).2 ≤ S)
      (h₂ : chartRing (doubleChart c2 [1, 0]).2 ≤ S),
      (fun i => θ (Subring.inclusion h₀ (chartRing.coordB _ i))) = ![Complex.I, -1] ∧
      (fun i => θ (Subring.inclusion h₀ (chartRing.coordX _ i))) =
        ![2 * Complex.I, Complex.I] ∧
      (fun i => θ (Subring.inclusion h₁ (chartRing.coordB _ i))) =
        ![(-4 + 3 * Complex.I) / 5, -1] ∧
      (fun i => θ (Subring.inclusion h₁ (chartRing.coordX _ i))) =
        ![-Complex.I / 2, -4 - 3 * Complex.I] ∧
      (fun i => θ (Subring.inclusion h₂ (chartRing.coordB _ i))) =
        ![(-4 + 3 * Complex.I) / 5, Complex.I] ∧
      (fun i => θ (Subring.inclusion h₂ (chartRing.coordX _ i))) =
        ![(-3 + 3 * Complex.I) / 2, (-4 + 3 * Complex.I) / 25] ∧
      IsUnitaryAt (doubleChart c2 []).1
        (fun i => θ (Subring.inclusion h₀ (chartRing.coordB _ i)))
        (fun i => θ (Subring.inclusion h₀ (chartRing.coordX _ i))) ∧
      IsUnitaryAt (doubleChart c2 [0]).1
        (fun i => θ (Subring.inclusion h₁ (chartRing.coordB _ i)))
        (fun i => θ (Subring.inclusion h₁ (chartRing.coordX _ i))) ∧
      IsUnitaryAt (doubleChart c2 [1, 0]).1
        (fun i => θ (Subring.inclusion h₂ (chartRing.coordB _ i)))
        (fun i => θ (Subring.inclusion h₂ (chartRing.coordX _ i))) ∧
      doublePoint c2 [] (θ.comp (Subring.inclusion h₀)) ∈ doubleUnitaryPart c2 := by
  obtain ⟨S, θ, h⟩ := exists_point_along c2 (![Complex.I, -1], ![2 * Complex.I, Complex.I])
  -- the conditions along the walk: no `1 + X_k` vanishes and no coordinate vanishes
  have n1 : ∀ u k, (k :: u) <:+ [(1 : Fin 2), 0] →
      1 + (chartPoint c2 ((![Complex.I, -1], ![2 * Complex.I, Complex.I]) :
        (Fin 2 → ℂ) × (Fin 2 → ℂ)) u).2 k ≠ 0 := by
    intro u k hu
    rcases List.suffix_cons_iff.1 hu with e | e
    · obtain ⟨rfl, rfl⟩ := List.cons.inj e
      rw [chartPoint_c2_zero_complex]
      show (1 : ℂ) + (-4 - 3 * Complex.I) ≠ 0
      simp [Complex.ext_iff]
    · rcases List.suffix_cons_iff.1 e with e | e
      · obtain ⟨rfl, rfl⟩ := List.cons.inj e
        show (1 : ℂ) + 2 * Complex.I ≠ 0
        simp [Complex.ext_iff]
      · exact absurd (List.suffix_nil.1 e) (List.cons_ne_nil k u)
  have n2 : ∀ u, u <:+ [(1 : Fin 2), 0] → ∀ i,
      (chartPoint c2 ((![Complex.I, -1], ![2 * Complex.I, Complex.I]) :
        (Fin 2 → ℂ) × (Fin 2 → ℂ)) u).1 i ≠ 0 ∧
      (chartPoint c2 ((![Complex.I, -1], ![2 * Complex.I, Complex.I]) :
        (Fin 2 → ℂ) × (Fin 2 → ℂ)) u).2 i ≠ 0 := by
    intro u hu i
    rcases List.suffix_cons_iff.1 hu with rfl | e
    · rw [chartPoint_c2_one_zero_complex]
      fin_cases i <;> simp [Complex.ext_iff]
    · rcases List.suffix_cons_iff.1 e with rfl | e
      · rw [chartPoint_c2_zero_complex]
        fin_cases i <;> simp [Complex.ext_iff]
      · rw [List.suffix_nil.1 e]
        fin_cases i <;> simp [chartPoint]
  have s1 : [(0 : Fin 2)] <:+ [1, 0] := List.suffix_cons 1 [0]
  have s0 : ([] : List (Fin 2)) <:+ [1, 0] := List.nil_suffix
  obtain ⟨h₀, hB₀, hX₀⟩ := h [] (fun u k hu => n1 u k (hu.trans s0))
    fun u hu => n2 u (hu.trans s0)
  obtain ⟨h₁, hB₁, hX₁⟩ := h [0] (fun u k hu => n1 u k (hu.trans s1))
    fun u hu => n2 u (hu.trans s1)
  obtain ⟨h₂, hB₂, hX₂⟩ := h [1, 0] n1 n2
  rw [chartPoint_c2_zero_complex] at hB₁ hX₁
  rw [chartPoint_c2_one_zero_complex] at hB₂ hX₂
  have u0 : IsUnitaryAt (doubleChart c2 []).1
      (fun i => θ (Subring.inclusion h₀ (chartRing.coordB _ i)))
      fun i => θ (Subring.inclusion h₀ (chartRing.coordX _ i)) := by
    rw [funext hB₀, funext hX₀]
    exact isUnitaryAt_c2_base
  have u1 : IsUnitaryAt (doubleChart c2 [0]).1
      (fun i => θ (Subring.inclusion h₁ (chartRing.coordB _ i)))
      fun i => θ (Subring.inclusion h₁ (chartRing.coordX _ i)) := by
    rw [funext hB₁, funext hX₁, c2_chart_zero_matrix]
    exact isUnitaryAt_c2_zero
  have u2 : IsUnitaryAt (doubleChart c2 [1, 0]).1
      (fun i => θ (Subring.inclusion h₂ (chartRing.coordB _ i)))
      fun i => θ (Subring.inclusion h₂ (chartRing.coordX _ i)) := by
    rw [funext hB₂, funext hX₂, c2_chart_one_zero_matrix]
    exact isUnitaryAt_c2_one_zero
  exact ⟨S, θ, h₀, h₁, h₂, funext hB₀, funext hX₀, funext hB₁, funext hX₁, funext hB₂,
    funext hX₂, u0, u1, u2, [], θ.comp (Subring.inclusion h₀), u0, rfl⟩

/-- A point of the unitary part of the symplectic double of the feed of type `C₂` in the torus
reached by the mutation in the direction `0`, whose exchange matrix is `(0 -1; 2 0)`: the point
with the coordinates `(B_0, B_1) = ((-4 + 3i)/5, -1)` and `(X_0, X_1) = (-i/2, -4 - 3i)`
satisfies the equations of the unitary part, `conj X_0 / X_0 = -1 = B_1⁻¹` and
`conj X_1 / X_1 = (7 - 24i)/25 = B_0²`. -/
theorem unitary_c2_zero :
    ∃ ψ : chartRing (doubleChart c2 [0]).2 →+* ℂ,
      (fun i => ψ (chartRing.coordB _ i)) = ![(-4 + 3 * Complex.I) / 5, -1] ∧
      (fun i => ψ (chartRing.coordX _ i)) = ![-Complex.I / 2, -4 - 3 * Complex.I] ∧
      IsUnitaryAt (doubleChart c2 [0]).1 (fun i => ψ (chartRing.coordB _ i))
        (fun i => ψ (chartRing.coordX _ i)) ∧
      doublePoint c2 [0] ψ ∈ doubleUnitaryPart c2 := by
  obtain ⟨S, θ, -, h₁, -, -, -, e3, e4, -, -, -, u1, -, -⟩ := unitary_c2_glue
  exact ⟨θ.comp (Subring.inclusion h₁), e3, e4, u1, [0], θ.comp (Subring.inclusion h₁), u1, rfl⟩

/-- The same gluing for the unitary part as a component of the pair of parts: the three
points of the tori of the feed of type `C₂`, with the coordinates of `unitary_c2_glue`, satisfy
the equations of their tori, and the point of the symplectic double at which they lie is in
the second part of the pair. -/
theorem parts_c2_snd_glue :
    ∃ (S : Subring (DoubleField (Fin 2))) (θ : S →+* ℂ)
      (h₀ : chartRing (doubleChart c2 []).2 ≤ S) (h₁ : chartRing (doubleChart c2 [0]).2 ≤ S)
      (h₂ : chartRing (doubleChart c2 [1, 0]).2 ≤ S),
      (fun i => θ (Subring.inclusion h₀ (chartRing.coordB _ i))) = ![Complex.I, -1] ∧
      (fun i => θ (Subring.inclusion h₀ (chartRing.coordX _ i))) =
        ![2 * Complex.I, Complex.I] ∧
      (fun i => θ (Subring.inclusion h₁ (chartRing.coordB _ i))) =
        ![(-4 + 3 * Complex.I) / 5, -1] ∧
      (fun i => θ (Subring.inclusion h₁ (chartRing.coordX _ i))) =
        ![-Complex.I / 2, -4 - 3 * Complex.I] ∧
      (fun i => θ (Subring.inclusion h₂ (chartRing.coordB _ i))) =
        ![(-4 + 3 * Complex.I) / 5, Complex.I] ∧
      (fun i => θ (Subring.inclusion h₂ (chartRing.coordX _ i))) =
        ![(-3 + 3 * Complex.I) / 2, (-4 + 3 * Complex.I) / 25] ∧
      IsUnitaryAt (doubleChart c2 []).1
        (fun i => θ (Subring.inclusion h₀ (chartRing.coordB _ i)))
        (fun i => θ (Subring.inclusion h₀ (chartRing.coordX _ i))) ∧
      IsUnitaryAt (doubleChart c2 [0]).1
        (fun i => θ (Subring.inclusion h₁ (chartRing.coordB _ i)))
        (fun i => θ (Subring.inclusion h₁ (chartRing.coordX _ i))) ∧
      IsUnitaryAt (doubleChart c2 [1, 0]).1
        (fun i => θ (Subring.inclusion h₂ (chartRing.coordB _ i)))
        (fun i => θ (Subring.inclusion h₂ (chartRing.coordX _ i))) ∧
      doublePoint c2 [] (θ.comp (Subring.inclusion h₀)) ∈ (doublePositiveUnitaryParts c2).2 :=
  unitary_c2_glue

/-- The unitary part of the symplectic double of the feed of type `C₂`, in its torus: a point
with `|B_0| = |B_1| = 1`, `conj X_0 / X_0 = B_1` and `conj X_1 / X_1 = B_0⁻²` lies in the
unitary part. -/
theorem unitary_c2_base (ψ : chartRing (doubleChart c2 []).2 →+* ℂ)
    (h0 : ‖ψ (chartRing.coordB _ 0)‖ = 1) (h1 : ‖ψ (chartRing.coordB _ 1)‖ = 1)
    (h2 : starRingEnd ℂ (ψ (chartRing.coordX _ 0)) / ψ (chartRing.coordX _ 0) =
      ψ (chartRing.coordB _ 1))
    (h3 : starRingEnd ℂ (ψ (chartRing.coordX _ 1)) / ψ (chartRing.coordX _ 1) =
      (ψ (chartRing.coordB _ 0) ^ 2)⁻¹) :
    doublePoint c2 [] ψ ∈ doubleUnitaryPart c2 := by
  refine ⟨[], ψ, fun k => ?_, rfl⟩
  show _ ∧ _ = ∏ j, _ ^ (!![0, 1; -2, 0] : Matrix (Fin 2) (Fin 2) ℤ) k j
  fin_cases k
  · refine ⟨h0, ?_⟩
    simp only [Fin.prod_univ_two]
    simpa using h2
  · refine ⟨h1, ?_⟩
    simp only [Fin.prod_univ_two]
    simpa using h3

end B2

section General

/-! ### All feeds -/

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Positivity does not depend on the torus.  A point of the torus of a feed with positive
coordinates `b` and `x` is a point of the torus at the end of every walk; its coordinates there
are positive and are obtained from those in the torus one step before by the mutation formulas;
all these points of the tori give the same point of the symplectic double, which lies in the
positive part. -/
theorem positive_family (f : Feed I) (b x : I → ℝ) (hb : ∀ i, 0 < b i) (hx : ∀ i, 0 < x i) :
    ∃ ψ : ∀ w : List I, chartRing (doubleChart f w).2 →+* ℝ,
      (∀ i, ψ [] (chartRing.coordB _ i) = b i) ∧ (∀ i, ψ [] (chartRing.coordX _ i) = x i) ∧
      (∀ w k, ((fun i => ψ (k :: w) (chartRing.coordB _ i),
          fun i => ψ (k :: w) (chartRing.coordX _ i)) : (I → ℝ) × (I → ℝ)) =
        doubleMutation (doubleChart f w).1 k
          (fun i => ψ w (chartRing.coordB _ i), fun i => ψ w (chartRing.coordX _ i))) ∧
      (∀ w i, 0 < ψ w (chartRing.coordB _ i) ∧ 0 < ψ w (chartRing.coordX _ i)) ∧
      ∀ w, doublePoint f w (ψ w) = doublePoint f [] (ψ []) ∧
        doublePoint f w (ψ w) ∈ (doublePositiveUnitaryParts f).1 := by
  obtain ⟨ψ, hB, hX, he, hm, hp⟩ := exists_positive_family f b x hb hx
  exact ⟨ψ, hB, hX, hm, hp, fun w => ⟨he w, w, ψ w, hp w, rfl⟩⟩

/-- The symplectic double in the indexing of the tori by the vertices of the tree of
mutations: a vertex is the end of exactly one walk without backtracking from the base vertex,
and the tori of these walks alone give the same scheme. -/
theorem symplecticDouble_eq_spec_vertices (f : Feed I) :
    symplecticDouble f = Spec (CommRingCat.of
      (⨅ w : {w : List I // w.IsChain (· ≠ ·)}, chartRing (doubleChart f w.1).2 :
        Subring (DoubleField I))) :=
  congrArg (fun R : Subring (DoubleField I) => Spec (CommRingCat.of R))
    (doubleRing_eq_iInf_isChain f)

/-- The symplectic double is an integral scheme. -/
theorem symplecticDouble_isIntegral (f : Feed I) : IsIntegral (symplecticDouble f) := by
  unfold symplecticDouble
  infer_instance

/-- The symplectic double is an affine scheme. -/
theorem symplecticDouble_isAffine (f : Feed I) : IsAffine (symplecticDouble f) := by
  unfold symplecticDouble
  infer_instance

/-- The `X`-coordinates of the symplectic double mutate like the coordinates of the cluster
`X`-variety. -/
theorem doubleMutation_snd_eq_mutateX (g : RationalFeed I) (k : I) {K : Type*} [Field K]
    (p : (I → K) × (I → K)) : (doubleMutation g.ε k p).2 = g.mutateX k p.2 := by
  funext i
  by_cases hi : i = k
  · rw [RationalFeed.mutateX, if_pos hi]
    subst hi
    exact doubleMutation_snd_self _ _ _
  · rw [RationalFeed.mutateX, if_neg hi]
    exact doubleMutation_snd_of_ne _ hi _

/-- The mutation of the tori of the symplectic double is the mutation of the symplectic double
in coordinates `ClusterAlgebra.Feed.mutateD`. -/
theorem doubleMutation_eq_mutateD {J : Type} [Fintype J] [DecidableEq J]
    (i : ClusterAlgebra.Feed J) (k : J) {K : Type*} [Field K] (p : (J → K) × (J → K)) :
    doubleMutation i.ε k p = i.mutateD k p :=
  rfl

end General

end Cluster.Feed
