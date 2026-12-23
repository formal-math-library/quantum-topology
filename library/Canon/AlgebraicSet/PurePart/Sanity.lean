import Canon.AlgebraicSet.PurePart
import Canon.Lemmas.AlgebraicSet.PurePart
import Canon.Lemmas.Checks.AlgebraicSet.PlaneDecomposition
import Mathlib.Analysis.Complex.Polynomial.Basic
import Canon.Lemmas.AlgebraicSet.PlaneAndLine

/-!
# Tests for the part of pure dimension `d` of an affine algebraic set

Points and finite sets, the plane, plane curves, curves with an isolated point, a set that is not
closed, and the decomposition of a plane algebraic set into its disjoint parts of dimension `0`,
`1` and `2`, the middle one being a curve with one equation; this decomposition is unique. In affine
space of any dimension over an algebraically closed field, the parts consist of the irreducible
components of the Zariski closure.
-/

namespace MvPolynomial

namespace PurePartTest

variable {σ : Type*} {K : Type*} [Field K]

/-- The part of pure dimension `d` lies in the Zariski closure. -/
theorem purePart_subset_closure (d : ℕ) (V : Set (σ → K)) :
    purePart K d V ⊆ zeroLocus K (vanishingIdeal K V) :=
  purePart_subset_zeroLocus_vanishingIdeal d V

/-- A set and its Zariski closure have the same part of pure dimension `d`. -/
theorem purePart_closure (d : ℕ) (V : Set (σ → K)) :
    purePart K d (zeroLocus K (vanishingIdeal K V)) = purePart K d V :=
  purePart_zeroLocus_vanishingIdeal d V

/-- The empty set has no part of any dimension. -/
theorem purePart_of_empty (d : ℕ) : purePart K d (∅ : Set (σ → K)) = ∅ :=
  purePart_empty d

/-- A point is its own part of dimension zero. -/
theorem purePart_zero_point (x : σ → K) : purePart K 0 {x} = {x} :=
  purePart_zero_singleton x

/-- A point has no part of positive dimension; in particular no part of dimension one. -/
theorem purePart_point_of_ne_zero (x : σ → K) {d : ℕ} (hd : d ≠ 0) : purePart K d {x} = ∅ :=
  purePart_singleton_of_ne_zero x hd

/-- Finitely many points added to a set do not change its part of dimension one. -/
theorem purePart_one_union_finite (V : Set (σ → K)) {F : Set (σ → K)} (hF : F.Finite) :
    purePart K 1 (V ∪ F) = purePart K 1 V :=
  purePart_union_finite one_ne_zero V hF

/-- A finite set has no part of positive dimension. -/
theorem purePart_of_finite {d : ℕ} (hd : d ≠ 0) {F : Set (σ → K)} (hF : F.Finite) :
    purePart K d F = ∅ :=
  purePart_finite hd hF

/-- The affine plane over an infinite field is its own part of dimension two. -/
theorem purePart_two_plane [Infinite K] :
    purePart K 2 (Set.univ : Set (Fin 2 → K)) = Set.univ :=
  purePart_two_univ

/-- The affine plane has no part of dimension other than two; in particular its part of
dimension one is empty. -/
theorem purePart_plane_of_ne_two [Infinite K] {d : ℕ} (hd : d ≠ 2) :
    purePart K d (Set.univ : Set (Fin 2 → K)) = ∅ :=
  purePart_univ_of_ne_two hd

/-- Every plane algebraic set is the union of its parts of dimension zero, one and two. -/
theorem closure_eq_union_purePart (V : Set (Fin 2 → K)) :
    zeroLocus K (vanishingIdeal K V) = purePart K 0 V ∪ purePart K 1 V ∪ purePart K 2 V :=
  zeroLocus_vanishingIdeal_eq_union_purePart V

/-- The parts of different pure dimensions of a plane set are disjoint: with the previous test,
the Zariski closure is the disjoint union `V₀ ⊔ V₁ ⊔ V₂`. -/
theorem disjoint_purePart_plane (V : Set (Fin 2 → K)) {d e : ℕ} (hde : d ≠ e) :
    Disjoint (purePart K d V) (purePart K e V) :=
  disjoint_purePart_fin_two V hde

private theorem zeroLocus_vanishingIdeal_of_isAlgebraicSet {V : Set (σ → K)}
    (hV : AffineVariety.IsAlgebraicSet V) : zeroLocus K (vanishingIdeal K V) = V := by
  obtain ⟨S, rfl⟩ := hV
  exact (zeroLocus_vanishingIdeal_le _).antisymm' fun x hx p hp => hx p fun y hy => hy p hp

/-- **The decomposition `V = V₀ ⊔ V₁ ⊔ V₂` is unique.** An algebraic subset of the plane over an
algebraically closed field is in exactly one way the disjoint union of a finite set, a plane curve
and a set that is empty or the whole plane, and these are its parts of dimension `0`, `1` and
`2`. -/
theorem eq_purePart_iff_disjoint_union [IsAlgClosed K] {V : Set (Fin 2 → K)}
    (hV : AffineVariety.IsAlgebraicSet V) (V₀ V₁ V₂ : Set (Fin 2 → K)) :
    (V₀ = purePart K 0 V ∧ V₁ = purePart K 1 V ∧ V₂ = purePart K 2 V) ↔
      V₀.Finite ∧ (∃ f : MvPolynomial (Fin 2) K, f ≠ 0 ∧ V₁ = {x | eval x f = 0}) ∧
        (V₂ = ∅ ∨ V₂ = Set.univ) ∧ Disjoint V₀ V₁ ∧ Disjoint V₀ V₂ ∧ Disjoint V₁ V₂ ∧
        V = V₀ ∪ V₁ ∪ V₂ := by
  simpa [zeroLocus_span] using (Checks.PurePart.disjoint_union_iff_eq_purePart
    (zeroLocus_vanishingIdeal_of_isAlgebraicSet hV) V₀ V₁ V₂).symm

/-- **Irreducible components.** Over an algebraically closed field the part of pure dimension `d` is
the union of the irreducible components of dimension `d` of the closure, for the Zariski topology of
affine space and its topological dimension. -/
theorem mem_purePart_iff_component [IsAlgClosed K] [Finite σ] (d : ℕ) (V : Set (σ → K))
    (x : σ → K) :
    letI := AffineVariety.zariskiTopology K σ
    x ∈ purePart K d V ↔ ∃ Z, Maximal (fun W => IsIrreducible W ∧ W ⊆ closure V) Z ∧
      topologicalKrullDim Z = d ∧ x ∈ Z := by
  have h : AffineVariety.zariskiTopology K σ = Checks.PureParts.zariski K σ := by
    refine TopologicalSpace.ext_isClosed fun W => ?_
    rw [AffineVariety.isClosed_iff_isAlgebraicSet,
      Checks.PureParts.isClosed_iff_zeroLocus_vanishingIdeal]
    exact ⟨zeroLocus_vanishingIdeal_of_isAlgebraicSet, fun h => ⟨vanishingIdeal K W, h.symm⟩⟩
  rw [h]
  exact Checks.PureParts.mem_purePart_iff

/-- The union of the one-dimensional components of a subset of the plane is defined by a single
polynomial: it is the zero set of one non-zero polynomial in two variables. -/
theorem exists_purePart_one_eq_curve (V : Set (Fin 2 → K)) :
    ∃ f : MvPolynomial (Fin 2) K, f ≠ 0 ∧ purePart K 1 V = zeroLocus K (Ideal.span {f}) :=
  exists_purePart_one_eq_zeroLocus_span_singleton V

/-- The part of dimension one of a plane set is pure of dimension one: it is its own part of
dimension one and has no part of another dimension. -/
theorem purePart_purePart_one [IsAlgClosed K] (V : Set (Fin 2 → K)) :
    purePart K 1 (purePart K 1 V) = purePart K 1 V ∧
      ∀ d : ℕ, d ≠ 1 → purePart K d (purePart K 1 V) = ∅ := by
  obtain ⟨f, hf, h⟩ := exists_purePart_one_eq_zeroLocus_span_singleton V
  rw [h]
  exact ⟨purePart_one_zeroLocus_span_singleton hf,
    fun d hd => purePart_zeroLocus_span_singleton_of_ne_one hf hd⟩

/-- A plane curve is pure of dimension one: the zero set of a non-zero polynomial in two
variables over an algebraically closed field is its own part of dimension one. -/
theorem purePart_one_curve [IsAlgClosed K] {f : MvPolynomial (Fin 2) K} (hf : f ≠ 0) :
    purePart K 1 (zeroLocus K (Ideal.span {f})) = zeroLocus K (Ideal.span {f}) :=
  purePart_one_zeroLocus_span_singleton hf

/-- A plane curve has no part of dimension zero or two. -/
theorem purePart_curve_of_ne_one [IsAlgClosed K] {f : MvPolynomial (Fin 2) K} (hf : f ≠ 0)
    {d : ℕ} (hd : d ≠ 1) : purePart K d (zeroLocus K (Ideal.span {f})) = ∅ :=
  purePart_zeroLocus_span_singleton_of_ne_one hf hd

/-- The line `M = a` of the complex plane, with coordinates `(L, M) = (x 0, x 1)`, is pure of
dimension one. -/
theorem purePart_one_line (a : ℂ) :
    purePart ℂ 1 {x : Fin 2 → ℂ | x 1 = a} = {x : Fin 2 → ℂ | x 1 = a} := by
  have hset : {x : Fin 2 → ℂ | x 1 = a} =
      zeroLocus ℂ (Ideal.span {(X 1 - C a : MvPolynomial (Fin 2) ℂ)}) := by
    ext x
    simp [zeroLocus_span, sub_eq_zero]
  have hne : (X 1 - C a : MvPolynomial (Fin 2) ℂ) ≠ 0 := by
    intro h
    have h1 := congrArg (eval (fun _ => a + 1)) h
    simp at h1
  rw [hset]
  exact purePart_one_zeroLocus_span_singleton hne

/-- The plane curve `(L - 1)(L M ^ 6 + 1) = 0`, the zero set of the polynomial that Lê's paper
gives for the right-handed trefoil at `t = -1` up to the factor `M ^ 4 - 1`, is pure of
dimension one. -/
theorem purePart_one_trefoil_curve :
    purePart ℂ 1 {x : Fin 2 → ℂ | (x 0 - 1) * (x 0 * x 1 ^ 6 + 1) = 0} =
      {x : Fin 2 → ℂ | (x 0 - 1) * (x 0 * x 1 ^ 6 + 1) = 0} := by
  have hset : {x : Fin 2 → ℂ | (x 0 - 1) * (x 0 * x 1 ^ 6 + 1) = 0} =
      zeroLocus ℂ (Ideal.span {((X 0 - 1) * (X 0 * X 1 ^ 6 + 1) : MvPolynomial (Fin 2) ℂ)}) := by
    ext x
    simp [zeroLocus_span]
  have hne : ((X 0 - 1) * (X 0 * X 1 ^ 6 + 1) : MvPolynomial (Fin 2) ℂ) ≠ 0 := by
    intro h
    have h1 := congrArg (eval (fun _ => (2 : ℂ))) h
    norm_num at h1
  rw [hset]
  exact purePart_one_zeroLocus_span_singleton hne

/-- The line `M = 0` with the isolated point `(1, 1)` added: the part of dimension one is the
line and the part of dimension zero is the point. -/
theorem purePart_line_union_point :
    purePart ℂ 1 ({x : Fin 2 → ℂ | x 1 = 0} ∪ {fun _ => 1}) = {x : Fin 2 → ℂ | x 1 = 0} ∧
      purePart ℂ 0 ({x : Fin 2 → ℂ | x 1 = 0} ∪ {fun _ => 1}) = {fun _ => 1} := by
  have hset : {x : Fin 2 → ℂ | x 1 = 0} =
      zeroLocus ℂ (Ideal.span {(X 1 : MvPolynomial (Fin 2) ℂ)}) := by
    ext x
    simp [zeroLocus_span]
  have hne : (X 1 : MvPolynomial (Fin 2) ℂ) ≠ 0 := X_ne_zero 1
  have hx : aeval (fun _ : Fin 2 => (1 : ℂ)) (X 1 : MvPolynomial (Fin 2) ℂ) ≠ 0 := by simp
  rw [hset]
  exact ⟨by rw [purePart_union_singleton one_ne_zero, purePart_one_zeroLocus_span_singleton hne],
    purePart_zero_curve_union_singleton hne hx⟩

/-- The line `M = 0` without the origin is not closed: its part of dimension one is the whole
line, the component of its closure. -/
theorem purePart_one_punctured_line :
    purePart ℂ 1 ({x : Fin 2 → ℂ | x 1 = 0} \ {fun _ => 0}) = {x : Fin 2 → ℂ | x 1 = 0} := by
  rw [← purePart_union_singleton one_ne_zero _ (fun _ : Fin 2 => (0 : ℂ)),
    Set.sdiff_union_of_subset (Set.singleton_subset_iff.2 (by simp))]
  exact purePart_one_line 0

/-- In space, components of different dimensions can meet. The union of the plane `x₂ = 0` and the
line `x₀ = x₁ = 0` has the whole line as its part of dimension one and the whole plane as its part
of dimension two; the origin lies in both. -/
theorem purePart_plane_union_line [Infinite K] :
    purePart K 1 ({x : Fin 3 → K | x 2 = 0} ∪ {x | x 0 = 0 ∧ x 1 = 0}) =
        {x | x 0 = 0 ∧ x 1 = 0} ∧
      purePart K 2 ({x : Fin 3 → K | x 2 = 0} ∪ {x | x 0 = 0 ∧ x 1 = 0}) = {x | x 2 = 0} :=
  AdditionalLemmas.PureParts.purePart_plane_union_line

end PurePartTest

end MvPolynomial
